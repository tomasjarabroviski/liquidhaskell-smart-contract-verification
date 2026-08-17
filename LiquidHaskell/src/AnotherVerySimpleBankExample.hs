{-@ LIQUID "--reflection"      @-}
{-@ LIQUID "--ple"             @-}
{-@ LIQUID "--no-termination"  @-}
{-# OPTIONS_GHC -Wno-incomplete-patterns #-}
{-# OPTIONS_GHC -Wno-unused-imports #-}
 
-- Ejemplo minimo "estilo tesis" (contrato Solidity -> Haskell + Liquid Haskell)
-- usando MapWithBalance para representar mapping(address => uint) de Solidity.
--
-- Contrato Solidity original:
--
-- contract Bank {
--     mapping(address => uint) public balances;
--
--     function setBalance(uint v) public {
--         require(v >= 0, "must be non-negative");
--         balances[msg.sender] = v;
--         assert(balances[msg.sender] == v);
--     }
-- }
--
-- Traducción (mismo patrón que en el resto de la tesis):
--   - cada `require` se convierte en PRECONDICIÓN del tipo refinado
--   - cada `assert`  se convierte en POSCONDICIÓN del tipo refinado
--
-- La versión "Bug" tiene `{-@ fail ... @-}` porque a propósito NO debería
-- tipar. Para ver el error crudo de Liquid Haskell, alcanza con comentar esa
-- línea `{-@ fail ... @-}` y volver a compilar.
 
module AnotherVerySimpleBankExample where
 
import qualified Data.Set as S
import Map
import MapWithBalance
 
------------------------------------------------------------
-- Tipos base
------------------------------------------------------------
 
type Address = Int
 
data Message = Message
  { sender :: Address
  , value  :: Int
  } deriving (Show, Eq)
 
{-@ data Message = Message { sender :: Address, value :: {v:Int | v >= 0} } @-}
 
{-@ revert :: {v:String | False} -> a @-}
revert :: String -> a
revert = error
 
------------------------------------------------------------
-- Estado del contrato: balances es un BalancedMap (de MapWithBalance)
------------------------------------------------------------
 
{-@ data BankState = BankState {
      msgBank  :: Message,
      balances :: BalancedMap Address
    }
@-}
data BankState = BankState
  { msgBank  :: Message
  , balances :: BalancedMap Address
  }
 
initialBank :: BankState
initialBank = BankState (Message 0 0) empWB
 
------------------------------------------------------------
-- setBalance (BIEN):
--   require(v >= 0)                          -> precondición
--   balances[msg.sender] = v                 -> efecto
--   assert(balances[msg.sender] == v)        -> poscondición
--
-- getWB/setWB/empWB van siempre directo sobre el BalancedMap (balances r),
-- sin pasar por mMap. mMap solo hace falta cuando necesitamos algo de
-- Map.hs, como `keys`, para la cláusula de membership.
------------------------------------------------------------
 
{-@ setBalance :: st:BankState -> v:{Int | v >= 0} ->
      {r:BankState | getWB (balances r) (sender (msgBank st)) == v
                   && Set_mem (sender (msgBank st)) (keys (mMap (balances r)))}
@-}
setBalance :: BankState -> Int -> BankState
setBalance st v = st { balances = setWB (balances st) (sender (msgBank st)) v }
 
-- Ejemplo concreto: guardo 42 para la dirección 1, y lo leo de vuelta.
{-@ ex_setBalance_1 :: {r:Int | r == 42} @-}
ex_setBalance_1 :: Int
ex_setBalance_1 =
  getWB (balances (setBalance (BankState (Message 1 0) empWB) 42)) 1
 
------------------------------------------------------------
-- setBalanceBug (MAL): typo clásico -- en vez de guardar `v`, guarda `0`.
-- La precondición (v >= 0) sigue pidiéndose igual, pero el efecto real no
-- coincide con lo que promete la poscondición del tipo: Liquid Haskell sabe
-- que `setWB` guardó 0 (lo que realmente escribió el código), pero el tipo
-- prometía que iba a quedar guardado `v`. Si v /= 0, "0 == v" es falso, y
-- por lo tanto no tipa.
------------------------------------------------------------
 
{-@ fail setBalanceBug @-}
{-@ setBalanceBug :: st:BankState -> v:{Int | v >= 0} ->
      {r:BankState | getWB (balances r) (sender (msgBank st)) == v
                   && Set_mem (sender (msgBank st)) (keys (mMap (balances r)))}
@-}
setBalanceBug :: BankState -> Int -> BankState
setBalanceBug st _ = st { balances = setWB (balances st) (sender (msgBank st)) 0 }  -- BUG: debería ser v, no 0
 