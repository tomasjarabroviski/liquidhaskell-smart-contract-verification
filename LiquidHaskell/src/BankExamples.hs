{-@ LIQUID "--reflection"      @-}
{-@ LIQUID "--ple"             @-}
{-@ LIQUID "--no-termination"  @-}
{-# OPTIONS_GHC -Wno-incomplete-patterns #-}
{-# OPTIONS_GHC -Wno-unused-imports #-}
 
-- Ejemplos "estilo tesis" (contrato Solidity -> Haskell + Liquid Haskell)
-- usando MapWithBalance para representar un mapping(address => uint) de Solidity.
--
-- La idea es la misma que en la tesis: cada `require` se convierte en una
-- precondición del tipo refinado, y cada `assert` en una postcondición.
-- Las versiones "Bad"/"Bug" tienen `{-@ fail nombre @-}` porque a propósito
-- NO deberían tipar.
--
-- Para VER el mensaje de error crudo de Liquid Haskell
-- en vez de que quede "confirmado como fail", simplemente hay que comentar la línea
-- `{-@ fail ... @-}` de ese ejemplo puntual y volver a compilar.
 
module BankExamples where
 
import qualified Data.Set as S
import Map
import MapWithBalance 

 
------------------------------------------------------------
-- Tipos base (mismo patrón que usa la tesis: Message, Block, Address)
------------------------------------------------------------
 
type Address = Int
 
data Message = Message
  { sender :: Address
  , value  :: Int
  } deriving (Show, Eq)
 
{-@ data Message = Message { sender :: Address, value :: {v:Int | v >= 0} } @-}
 
data Block = Block { number :: Int }
 
{-@ revert :: {v:String | False} -> a @-}
revert :: String -> a
revert = error

------------------------------------------------------------
-- Helper: balance actual de una dirección, 0 si no está en el mapping
-- (equivalente a leer balances[addr] en Solidity, que da 0 por default)
------------------------------------------------------------
 
{-@ reflect currentBalance @-}
{-@ currentBalance :: (Ord k) => m:BalancedMap k -> key:k -> {v:Int | v >= 0} @-}
currentBalance :: (Ord k) => BalancedMap k -> k -> Int
currentBalance m key
  | S.member key (keys (mMap m)) = getWB m key
  | otherwise = 0      


{-@ reflect lemma_currentBalance_get @-}
{-@ lemma_currentBalance_get :: m:BalancedMap k -> key:k ->
      {b:Bool | (Set_mem key (keys (mMap m)) => currentBalance m key == get (mMap m) key)
              && (not (Set_mem key (keys (mMap m))) => currentBalance m key == 0)}
@-}
lemma_currentBalance_get :: (Ord k) => BalancedMap k -> k -> Bool
lemma_currentBalance_get m key
  | S.member key (keys (mMap m)) = currentBalance m key == getWB m key
  | otherwise                    = currentBalance m key == 0
 

------------------------------------------------------------
-- CONTRATO: Bank
--
-- contract Bank {
--     mapping(address => uint) public balances;
--
--     function deposit() public payable {
--         balances[msg.sender] += msg.value;
--     }
--
--     function withdraw(uint amount) public {
--         require(balances[msg.sender] >= amount, "Insufficient balance");
--         balances[msg.sender] -= amount;
--     }
--
--     function transfer(address to, uint amount) public {
--         require(balances[msg.sender] >= amount, "Insufficient balance");
--         balances[msg.sender] -= amount;
--         balances[to] += amount;
--     }
-- }
------------------------------------------------------------


{-@ data BankState = BankState {
      msgBank   :: Message,
      blockBank :: Block,
      balances  :: BalancedMap Address
    }
@-}
data BankState = BankState
  { msgBank   :: Message
  , blockBank :: Block
  , balances  :: BalancedMap Address
  }
 
initialBank :: BankState
initialBank = BankState (Message 0 0) (Block 0) empWB

------------------------------------------------------------
-- deposit: no tiene require, solo suma. mBal debe crecer exactamente
-- en msg.value, tal como en la tesis con las postcondiciones de assert.
------------------------------------------------------------

{-@ deposit :: st:BankState ->
      {v:BankState | mBal (balances v) == mBal (balances st) + value (msgBank st)}
@-}
deposit :: BankState -> BankState
deposit st =
  let m    = balances st
      addr = sender (msgBank st)
      amt  = value (msgBank st)
  in
    if S.member addr (keys (mMap m))
      then
        let old = getWB m addr
            m'  = setWB m addr (old + amt)
        in st { balances = m' }
      else
        let m' = setWB m addr amt
        in st { balances = m' }


------------------------------------------------------------
-- deposit (con currentBalance):
------------------------------------------------------------
{-@ reflect depositWithCB @-}
{-@ depositWithCB :: st:BankState ->
      {v:BankState | mBal (balances v) == mBal (balances st) + value (msgBank st)
                  && currentBalance (balances v) (sender (msgBank st))
                     == currentBalance (balances st) (sender (msgBank st)) + value (msgBank st)
                  && msgBank v == msgBank st }
@-}
depositWithCB :: BankState -> BankState
depositWithCB st =
  let m    = balances st
      addr = sender (msgBank st)
      amt  = value (msgBank st)
      old  = currentBalance m addr
      m'   = setWB m addr (old + amt)
  in
    assert (lemma_currentBalance_get m addr) $
    assert (lemma_currentBalance_get m' addr) $
    st { balances = m' }


------------------------------------------------------------
-- withdraw:
------------------------------------------------------------

{-@ withdraw :: st:BankState ->
      amt:{Int | amt >= 0 && amt <= currentBalance (balances st) (sender (msgBank st))} ->
      {v:BankState | mBal (balances v) == mBal (balances st) - amt}
@-}
withdraw :: BankState -> Int -> BankState
withdraw st amt =
  let m    = balances st
      addr = sender (msgBank st)
  in
    if S.member addr (keys (mMap m))
      then
        let old = getWB m addr
            m'  = setWB m addr (old - amt)
        in st { balances = m' }
      else
        -- currentBalance m addr == 0, y 0 <= amt <= 0 fuerza amt == 0
        st { balances = setWB m addr (0 - amt) }



------------------------------------------------------------
-- withdraw (con currentBalance):
------------------------------------------------------------
{-@ withdrawWithCB :: st:BankState ->
      amt:{Int | amt >= 0 && amt <= currentBalance (balances st) (sender (msgBank st))} ->
      {v:BankState | mBal (balances v) == mBal (balances st) - amt
                  && currentBalance (balances v) (sender (msgBank st))
                     == currentBalance (balances st) (sender (msgBank st)) - amt
                  && msgBank v == msgBank st }
@-}
withdrawWithCB :: BankState -> Int -> BankState
withdrawWithCB st amt =
  let m    = balances st
      addr = sender (msgBank st)
      old  = currentBalance m addr
      m'   = setWB m addr (old - amt)
  in
    assert (lemma_currentBalance_get m addr) $
    assert (lemma_currentBalance_get m' addr) $
    st { balances = m' }


    ------------------------------------------------------------
-- transfer (con currentBalance):: invariante de "conservación de fondos": mover plata
-- entre dos direcciones no debe cambiar el total (mBal) del mapping.
------------------------------------------------------------
{-@ reflect lemma_currentBalance_setWB_other @-}
{-@ lemma_currentBalance_setWB_other :: m:BalancedMap k -> key:k -> value:{Int | value >= 0}
      -> key':{k | key' /= key}
      -> {b:Bool | currentBalance (setWB m key value) key' == currentBalance m key'} @-}
lemma_currentBalance_setWB_other :: (Ord k) => BalancedMap k -> k -> Int -> k -> Bool
lemma_currentBalance_setWB_other m key value key'
  | S.member key' (keys (mMap m)) =
      assert (lemma_getWB_setWB_other m key value key') $
      assert (lemma_currentBalance_get m key') $
      assert (lemma_currentBalance_get (setWB m key value) key') $
      True
  | otherwise =
      assert (lemma_currentBalance_get m key') $
      assert (lemma_currentBalance_get (setWB m key value) key') $
      True


{-@ transfer :: st:BankState -> to:Address ->
      amt:{Int | amt >= 0
              && to /= sender (msgBank st)
              && amt <= currentBalance (balances st) (sender (msgBank st))} ->
      {v:BankState | mBal (balances v) == mBal (balances st)
                  && currentBalance (balances v) (sender (msgBank st))
                     == currentBalance (balances st) (sender (msgBank st)) - amt
                  && currentBalance (balances v) to
                     == currentBalance (balances st) to + amt
                  && msgBank v == msgBank st }
@-}
transfer :: BankState -> Address -> Int -> BankState
transfer st to amt =
  let m       = balances st
      from    = sender (msgBank st)
      oldF    = currentBalance m from
      mAfterF = setWB m from (oldF - amt)
      oldT    = currentBalance mAfterF to
      mAfterT = setWB mAfterF to (oldT + amt)
  in
    assert (lemma_currentBalance_get m from) $
    assert (lemma_currentBalance_get mAfterF from) $
    assert (lemma_currentBalance_setWB_other m from (oldF - amt) to) $      -- to no cambia con el 1er setWB
    assert (lemma_currentBalance_get mAfterF to) $
    assert (lemma_currentBalance_setWB_other mAfterF to (oldT + amt) from) $ -- from no cambia con el 2do setWB
    assert (lemma_currentBalance_get mAfterT to) $
    st { balances = mAfterT }

 ------------------------------------------------------------
-- transfer sin currentBalance:
------------------------------------------------------------

{-@ transferSinCB :: st:BankState -> to:Address ->
      amt:{Int | amt >= 0
              && to /= sender (msgBank st)
              && amt <= currentBalance (balances st) (sender (msgBank st))} ->
      {v:BankState | mBal (balances v) == mBal (balances st)}
@-}
transferSinCB :: BankState -> Address -> Int -> BankState
transferSinCB st to amt =
  let m    = balances st
      from = sender (msgBank st)
  in
    if S.member from (keys (mMap m))
      then
        let oldF       = getWB m from
            mAfterFrom = setWB m from (oldF - amt)
        in
          if S.member to (keys (mMap mAfterFrom))
            then
              let oldT = getWB mAfterFrom to
              in st { balances = setWB mAfterFrom to (oldT + amt) }
            else
              st { balances = setWB mAfterFrom to amt }
      else
        let mAfterFrom = setWB m from (0 - amt)
        in
          if S.member to (keys (mMap mAfterFrom))
            then
              let oldT = getWB mAfterFrom to
              in st { balances = setWB mAfterFrom to (oldT + amt) }
            else
              st { balances = setWB mAfterFrom to amt }


------------------------------------------------------------
-- withdrawBugCB (MAL):Falra el require de Solidity
--   require(balances[msg.sender] >= amount)
-- así que 'amt' solo pide amt >= 0, sin relacionarlo con el balance
-- real. El lema nos permite conectar 'old' con get (mMap m) addr,
-- pero eso no salva el bug: si amt > old, 'old - amt' da negativo y
-- setWB exige val >= 0 -> no tipa.
------------------------------------------------------------

{-@ fail withdrawBugCB @-}
{-@ withdrawBugCB :: st:BankState -> amt:{Int | amt >= 0} ->
      {v:BankState | mBal (balances v) == mBal (balances st) - amt}
@-}
withdrawBugCB :: BankState -> Int -> BankState
withdrawBugCB st amt =
  let m    = balances st
      addr = sender (msgBank st)
      old  = currentBalance m addr
      m'   = setWB m addr (old - amt)
  in
    assert (lemma_currentBalance_get m addr) $
    st { balances = m' }

------------------------------------------------------------
-- depositTwiceBad (MAL): usar addWB en vez de setWB para acreditar un
-- depósito. addWB pide explícitamente que la clave NO exista todavía
-- ({k | not (Set_mem key (keys (mMap m)))}), así que ni siquiera
-- podemos escribir una función genérica `st -> BankState` que use
-- addWB para "depositar", porque no hay forma de probar en general que
-- el remitente no esté ya en el mapping.
------------------------------------------------------------

{-@ fail depositTwiceBad @-}
{-@ depositTwiceBad :: st:BankState -> {v:BankState | True} @-}
depositTwiceBad :: BankState -> BankState
depositTwiceBad st =
  let addr = sender (msgBank st)
      amt  = value (msgBank st)
      m'   = addWB (balances st) addr amt   -- BUG: debería ser setWB, no addWB
  in st { balances = m' }


  ------------------------------------------------------------
-- transferBugCB (MAL):
-- No le restamos nada a 'from', así que se duplica plata de la
-- nada. El lema te da el valor exacto de oldT, pero eso no salva el
-- bug: nunca tocás el balance de quien envía.
------------------------------------------------------------

{-@ fail transferBugCB @-}
{-@ transferBugCB :: st:BankState -> to:Address -> amt:{Int | amt >= 0} ->
      {v:BankState | mBal (balances v) == mBal (balances st)}
@-}
transferBugCB :: BankState -> Address -> Int -> BankState
transferBugCB st to amt =
  let m       = balances st
      oldT    = currentBalance m to
      mBugged = setWB m to (oldT + amt)   -- BUG: falta restarle a 'from'
  in
    assert (lemma_currentBalance_get m to) $
    st { balances = mBugged }

------------------------------------------------------------
-- Ejemplos concretos con las versiones "WithCB" (currentBalance +
-- lema), mismos valores esperados que los ex_* originales, para
-- mostrar que ambas implementaciones (con y sin currentBalance)
-- se comportan igual.
------------------------------------------------------------

{-@ ex_depositCB_1 :: {v:Int | v == 10} @-}
ex_depositCB_1 :: Int
ex_depositCB_1 =
  mBal (balances (depositWithCB (BankState (Message 1 10) (Block 0) empWB)))

{-@ fail ex_depositCB_1_fail @-}
{-@ ex_depositCB_1_fail :: {v:Int | v == 999} @-}
ex_depositCB_1_fail :: Int
ex_depositCB_1_fail =
  mBal (balances (depositWithCB (BankState (Message 1 10) (Block 0) empWB)))

-- Dos depósitos del mismo sender deben acumularse: 10 + 5 = 15
{-@ ex_depositCB_twice :: {v:Int | v == 15} @-}
ex_depositCB_twice :: Int
ex_depositCB_twice =
  let st0 = BankState (Message 1 10) (Block 0) empWB
      st1 = depositWithCB st0
      st2 = depositWithCB (st1 { msgBank = Message 1 5 })
  in mBal (balances st2)

  -- Depósito de 100, retiro de 40 -> queda balance total 60
{-@ ex_withdrawCB_1 :: {v:Int | v == 60} @-}
ex_withdrawCB_1 :: Int
ex_withdrawCB_1 =
  let st0 = depositWithCB (BankState (Message 1 100) (Block 0) empWB)
      st1 = withdrawWithCB st0 40
  in mBal (balances st1)

-- Depositar 100 en la dirección 1 y luego transferir 40 a la dirección 2.
-- El total debe seguir siendo 100.
{-@ ex_transferCB_1 :: {v:Int | v == 100} @-}
ex_transferCB_1 :: Int
ex_transferCB_1 =
  let st0 = BankState (Message 1 100) (Block 0) empWB
      st1 = depositWithCB st0
      st2 = transfer st1 2 40
  in mBal (balances st2)

-- Depósito de 50 en addr 1, transfer de 20 a addr 2 -> el total sigue en 50
{-@ ex_transferCB_2 :: {v:Int | v == 50} @-}
ex_transferCB_2 :: Int
ex_transferCB_2 =
  let st0 = BankState (Message 1 50) (Block 0) empWB
      st1 = depositWithCB st0
      st2 = transfer st1 2 20
  in mBal (balances st2)


{-@ reflect lemma_depositWithCB_other @-}
{-@ lemma_depositWithCB_other :: st:BankState -> addr:{Address | addr /= sender (msgBank st)}
      -> {b:Bool | currentBalance (balances (depositWithCB st)) addr == currentBalance (balances st) addr} @-}
lemma_depositWithCB_other :: BankState -> Address -> Bool
lemma_depositWithCB_other st addr =
  let m   = balances st
      s   = sender (msgBank st)
      amt = value (msgBank st)
      old = currentBalance m s
  in assert (lemma_currentBalance_setWB_other m s (old + amt) addr) True

  {-@ ex_transferCB_3 :: {v:Int | v == 100} @-}
ex_transferCB_3 :: Int
ex_transferCB_3 =
  let st0 = BankState (Message 1 100) (Block 0) empWB
      st1 = depositWithCB st0                                          -- addr1: 100
      st2 = transfer st1 2 30                                          -- 1 -> 2
      st3 = assert (lemma_depositWithCB_other st0 2) $                 -- currentBalance st1 2 == currentBalance st0 2 (== 0, mapa vacío)
            transfer (st2 { msgBank = Message 2 0 }) 3 10              -- 2 -> 3 (30 >= 10, ok)
  in mBal (balances st3)


{-@ ex_transferCB_individual :: {v:Int | v == 40} @-}
ex_transferCB_individual :: Int
ex_transferCB_individual =
  let st0 = BankState (Message 1 100) (Block 0) empWB
      st1 = depositWithCB st0
      st2 = transfer st1 2 40
  in currentBalance (balances st2) 2


{-@ ex_transferCB_from_balance :: {v:Int | v == 60} @-}
ex_transferCB_from_balance :: Int
ex_transferCB_from_balance =
  let st0 = BankState (Message 1 100) (Block 0) empWB
      st1 = depositWithCB st0
      st2 = transfer st1 2 40
  in currentBalance (balances st2) 1


-- Después del transfer: addr 1 se quedó con 60, addr 2 quedó con 40
{-@ ex_transferCB_both :: {v:BankState | currentBalance (balances v) 1 == 60
                                       && currentBalance (balances v) 2 == 40} @-}
ex_transferCB_both :: BankState
ex_transferCB_both =
  let st0 = BankState (Message 1 100) (Block 0) empWB
      st1 = depositWithCB st0
      st2 = transfer st1 2 40
  in st2