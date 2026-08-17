{-@ LIQUID "--reflection"      @-}
{-@ LIQUID "--ple"    	@-}
{-@ LIQUID "--no-termination"    	@-}
{-# OPTIONS_GHC -Wno-incomplete-patterns #-}
{-# OPTIONS_GHC -Wno-unused-imports #-}

module Map where
import qualified Data.Set  as S --( Set, member, empty, singleton, union )
import Data.Maybe (fromJust)


{-@ reflect notIn @-}
notIn :: Eq k => k -> [(k, v)]  -> Bool
notIn _ ([]) = True
notIn x ((x', _) :xs) = x /= x' && notIn x xs 

{-@ reflect isUniq @-}
isUniq :: (Eq k) => [(k, v)] -> Bool
isUniq ([]) = True
isUniq ((x, _) :xs) = notIn x xs && isUniq xs

{-@ type Map k v =  {m : [(k,v)] | isUniq m} @-}
type Map k v = [(k , v)] 

{-@ m0 :: Map Int Int @-}
m0 :: Map Int Int
m0 = []

{-@ m1 :: Map Int Int @-}
m1 :: Map Int Int
m1 = [(1,1)]

{-@ m2 :: Map Int Int @-}
m2 :: Map Int Int
m2 = [(1,1),(2,1)]

{-@ measure keys @-}
keys ::(Ord k) => [(k, v)] -> S.Set k
keys []  = S.empty
keys ((x, _) : xs) =  S.singleton x `S.union` keys xs

{-@ measure toSet @-}
toSet::(Ord t) => [t] -> S.Set t
toSet []  = S.empty
toSet (x : xs) =  S.singleton x `S.union` toSet xs

{-@ reflect emp @-}
{-@ emp ::  {m: Map k v | Set_emp (toSet m) && Set_emp (keys m)} @-}
emp :: Map k v 
emp = []

{-@ reflect singleton @-}
{-@ singleton :: key: k -> value: v -> 
      {m : Map k v | 
                keys m  == S.singleton key 
                && toSet m == S.singleton (key,value) } @-}
singleton :: k  -> v -> Map k v
singleton key value = [(key, value)] 

{-@ ex1 :: {m : Map Int Int |  keys m == S.singleton 1 && toSet m = S.singleton (1, 10) }  @-} 
ex1 :: Map Int Int
ex1 = singleton 1 10 

--OK

{-@ reflect add @-}
{-@ add :: m: Map k v -> key: {k | not (Set_mem key (keys m))} -> value : v -> 
            {n : Map k v | keys n  == S.union (Set_sng key) (keys m)
                      && toSet n == S.union (S.singleton (key,value)) (toSet m)
                      && get n key == value
            } 
@-}

add :: Eq k =>  Map k v -> k -> v -> Map k v
add ps key value = assert (lemma_mem ps key) $ (key, value) : ps  

{-@reflect assert @-}
assert :: a -> b -> b
assert _ x = x


{-@ reflect lemma_mem @-}
{-@ lemma_mem ::  m : Map k v -> key : { k | not (Set_mem key (keys m))} ->  {v : Bool | notIn key m} @-}
lemma_mem :: Eq k => Map k v -> k -> Bool
lemma_mem [] _ = True
lemma_mem m@((x, _) : xs) k =  assert (lemma_mem2 m k) $ assert (lemma_mem3 m) $ x /= k && lemma_mem xs k

{-@ reflect lemma_mem2 @-}
{-@ lemma_mem2 ::  {m : Map k v | len m > 0} -> key : { k | not (Set_mem key (keys m))} ->  {v : Bool | not (Set_mem key (keys (tail m)))} @-}
lemma_mem2 :: Eq k => Map k v -> k -> Bool
lemma_mem2 [_] _ = True
lemma_mem2 (_ : xs ) k = lemma_mem2 xs k
lemma_mem2 [] _ = True  -- caso imposible, pero satisface a GHC

{-@ reflect lemma_mem3 @-}
{-@ lemma_mem3 ::  {m : Map k v | len m > 0} ->  {v : Bool | isUniq (tail m)} @-}
lemma_mem3 :: Eq k => Map k v -> Bool
lemma_mem3 [_] = True
lemma_mem3 (_ : xs )= lemma_mem3 xs
lemma_mem3 [] = True  -- caso imposible, pero satisface a GHC


{-@ ex2 :: {m : Map Int Int | toSet m = S.union (S.singleton (2, 10)) (S.singleton (1, 10))&& keys m = Set_cup (S.singleton 1) (S.singleton 2)}  @-}
ex2 :: Map Int Int
ex2 = add ex1 2 10

{-@ ex3 :: {m : Map Int Int | toSet m = S.union (S.singleton (2, 10)) (S.singleton (1, 10)) && keys m = Set_cup (S.singleton 1) (S.singleton 2)}  @-}
ex3 :: Map Int Int
ex3 = add (add emp 1 10) 2 10

--OK

{-@reflect get @-}
{-@ get :: (Eq k) => m : Map k v ->  key : {k | Set_mem key (keys m)}  -> 
        {r :  v | Set_mem (key, r)(toSet m)}
@-}
get :: (Eq k) => Map k v -> k ->  v
get ((k, v) : xs) k' 
  | k == k' = v
  | otherwise = get xs k'

{-@ ex_get_2 :: {r: Int | r ==  10 }@-}
ex_get_2 ::  Int
ex_get_2 = get (singleton (1:: Int) 10) 1

--OK

{-@ reflect remove @-}
{-@ remove :: m: Map k v -> key: {k | Set_mem key (keys m)} -> 
            {n : Map k v |  (keys n == Set_dif (keys m) (Set_sng key))  
                        &&  toSet m = Set_cup (toSet n) (Set_sng (key, get m key))     
                        &&  Set_dif (toSet m) (toSet n) = Set_sng (key, get m key)
            } 
@-}

remove :: (Ord k) =>  Map k v -> k -> Map k v
remove [] _ = []
remove m@((k, v) : xs) k'
  | k == k' = assert (lemma_not_mem_tail m k) $ 
              assert (lemma_not_mem_not_dif xs k k') $
              assert (lemma_notIn_same_set xs k v) $
              xs
  | otherwise =
    assert (lemma_not_mem xs k' k) $
    assert (lemma_not_mem2 (remove xs k') k' k) $
    (k,v) : remove xs k'

-- Lemmas for removing the head
{-@ reflect lemma_notIn_not_mem_keys @-}
{-@ lemma_notIn_not_mem_keys :: m : Map k v -> key : {k | notIn key m} -> {v : Bool | not (Set_mem key (keys m)) } @-}
lemma_notIn_not_mem_keys :: Eq k => Map k v -> k -> Bool
lemma_notIn_not_mem_keys [] _ = True
lemma_notIn_not_mem_keys (_:xs) k =  lemma_notIn_not_mem_keys xs k

{-@ reflect lemma_notIn_same_set @-}
{-@ lemma_notIn_same_set :: m : Map k v -> key : {k | notIn key m} -> value : v 
      -> {r : Bool | toSet m == Set_dif (toSet m) (Set_sng (key, value)) } @-}
lemma_notIn_same_set :: Eq k => Map k v -> k -> v -> Bool
lemma_notIn_same_set [] _ _  = True
lemma_notIn_same_set (_:xs) k v =  lemma_notIn_same_set xs k v

{-@ reflect lemma_not_mem_tail @-}
{-@ lemma_not_mem_tail :: {m : Map k v | len m > 0 } -> key : {k | key = fst (head m)}  
        -> {v : Bool | not (Set_mem key (keys (tail m))) }@-}
lemma_not_mem_tail :: Eq k => Map k v -> k -> Bool
lemma_not_mem_tail [_] _ = True
lemma_not_mem_tail ((x,_) : xs) k | x == k = lemma_notIn_not_mem_keys xs k
                                  | otherwise = False

{-@ reflect lemma_not_mem_not_dif @-}
{-@ lemma_not_mem_not_dif :: m : Map k v -> key : {k | not (Set_mem key (keys m))}  -> key' : {k | key = key'}
      -> {v : Bool | not (Set_mem key (Set_dif (keys m) (Set_sng key))) }@-}
lemma_not_mem_not_dif :: Map k v -> k -> k -> Bool
lemma_not_mem_not_dif [] _ _ = True
lemma_not_mem_not_dif (_ : xs) k k' = lemma_not_mem_not_dif xs k k'

{-@ reflect lemma_set_dif @-}
{-@ lemma_set_dif :: s : S.Set k  -> s' : S.Set k -> e : {k | not (Set_mem e s)} -> {v : Bool | not (Set_mem e (Set_dif s s'))} @-}
lemma_set_dif :: S.Set k  -> S.Set k -> k -> Bool
lemma_set_dif _ _ _ = True

---- Lemmas for removing on the tail
{-@ reflect lemma_not_mem @-}
{-@ lemma_not_mem :: m : Map k v ->  key' : k -> key: {k | notIn key m } -> {v : Bool | not (Set_mem key (Set_dif (keys m) (Set_sng key')))} @-}
lemma_not_mem :: Eq k =>  Map k v  -> k -> k -> Bool
lemma_not_mem [] _ _  = True
lemma_not_mem (_ : xs) k' k = lemma_not_mem xs k' k

{-@ reflect lemma_not_mem2 @-}
{-@ lemma_not_mem2 :: m : Map k v -> key' : k -> key : { k | key' /= key && not (Set_mem key (Set_dif (keys m) (Set_sng key')))} -> {v : Bool | notIn key m} @-}
lemma_not_mem2 :: Ord k => Map k v ->  k -> k ->  Bool
lemma_not_mem2 [] _ _  = True
lemma_not_mem2 m@((_, _) : xs) k' k  =  
    assert (lemma_set_dif (keys m) (S.singleton k') k) $ 
    assert (lemma_not_mem3 xs k) $ lemma_not_mem2 xs k' k

{-@ reflect lemma_not_mem3 @-}
{-@ lemma_not_mem3 :: m : Map k v -> key : { k | not (Set_mem key (keys m))} -> {v : Bool | notIn key m} @-}
lemma_not_mem3 :: Eq k => Map k v -> k ->  Bool
lemma_not_mem3 [] _   = True
lemma_not_mem3 (_ : xs) k = lemma_not_mem3 xs k


{-@ ex4 :: {m : Map Int Int | keys m = S.singleton 2 && toSet m = S.singleton (2, 10)}  @-}
ex4 :: Map Int Int
ex4 = remove ex3 1

{-@ ex5 :: {m : Map Int Int | keys m = S.singleton 1 &&  (toSet m) = (S.singleton (1, 10))}  @-} 
ex5 :: Map Int Int
ex5 = remove ex3 2

{-@reflect getM @-}
{-@ getM :: (Eq k) => m : Map k v -> key : k -> 
        {r : Maybe v | ((not (Set_mem key (keys m))) => r == Nothing) 
                    && (Set_mem key (keys m) => r == Just (get m key))
                    }
@-}
getM :: (Eq k) => Map k v -> k ->  Maybe v
getM [] _ = Nothing
getM ((k, v) : xs) k' 
  | k == k'   = Just v
  | otherwise = getM xs k'

{-@reflect removeIf @-}
{-@ removeIf :: (Eq k) => m : Map k v -> key : k -> 
        {n : Map k v | ((not (Set_mem key (keys m))) => 
                           keys n == keys m  && toSet m = toSet n) 
                    && (Set_mem key (keys m) => 
                          (keys n == Set_dif (keys m) (Set_sng key))  
                        &&  toSet m = Set_cup (toSet n) (Set_sng (key, get m key))     
                        &&  toSet n = Set_dif (toSet m) (Set_sng (key, get m key))     
                        &&  Set_dif (toSet m) (toSet n) = Set_sng (key, get m key)
                        )
                    }
@-}
removeIf :: (Ord k) => Map k v -> k ->  Map k v
removeIf m k 
  | S.member k (keys m) = remove m k
  | otherwise = m



{-@ reflect lemma_key_notin_toSet @-}
{-@ lemma_key_notin_toSet :: m : Map k v -> key : {k | not (Set_mem key (keys m))} -> value : v 
      -> {b : Bool | not (Set_mem (key, value) (toSet m))} @-}
lemma_key_notin_toSet :: Eq k => Map k v -> k -> v -> Bool
lemma_key_notin_toSet [] _ _ = True
lemma_key_notin_toSet (_ : xs) k v = lemma_key_notin_toSet xs k v

--Lema Matematico assume: si x ∉ s, entonces ({x} ∪ s) \ {x} = s. 
{-@ reflect lemma_dif_cup_self @-}
{-@ assume lemma_dif_cup_self :: s : S.Set t -> x : {t | not (Set_mem x s)} 
      -> {b : Bool | Set_dif (Set_cup (Set_sng x) s) (Set_sng x) == s} @-}
lemma_dif_cup_self :: S.Set t -> t -> Bool
lemma_dif_cup_self _ _ = True

--Lema Matematico assume: (s ∪ t) \ u = (s \ u) ∪ (t \ u). 
{-@ reflect lemma_set_dist_r_dif_union @-}
{-@ assume lemma_set_dist_r_dif_union :: s: S.Set k -> t : S.Set k -> u: S.Set k -> {v : Bool | Set_dif (Set_cup s t) u == Set_cup (Set_dif s u)  (Set_dif t u) } @-}
lemma_set_dist_r_dif_union :: S.Set k  -> S.Set k -> S.Set k ->  Bool 
lemma_set_dist_r_dif_union _ _ _ = True


{-@reflect set @-}
{-@ set :: (Ord k, Ord v) => m: Map k v -> key: k -> value: v -> 
      {n : Map k v | 
            keys n == Set_cup (S.singleton key) (keys m)
         && ( Set_mem key (keys m) 
              => (keys n == keys m) && toSet n == Set_cup (Set_dif (toSet m) (Set_sng (key, get m key))) (Set_sng (key, value)) )
         && ( not (Set_mem key (keys m))
              =>  keys n == Set_cup (keys m) (Set_sng key)  && 
                  toSet n = Set_cup (toSet m) (Set_sng (key,value))) 
         && get n key == value
      } 
@-}
set :: (Ord k, Ord v) => Map k v -> k -> v ->  Map k v
set m k v
  | S.member k (keys m) = 
      assert (lemma_set_dist_r_dif_union (toSet m) (S.singleton (k, v)) (S.singleton (k, v))) $
      assert (lemma_key_notin_toSet (remove m k) k v) $
      assert (lemma_dif_cup_self (toSet (remove m k)) (k, v)) $
      add (remove m k) k v
  | otherwise = add m k v


{-@ ex_set :: {m:Int | m==3} @-}
ex_set :: Int
ex_set = get ( set emp (1::Int) 3) 1

{-@ fail ex_set2 @-}
{-@ ex_set2 :: {m:Int | m==5} @-}
ex_set2 :: Int
ex_set2 = get ( set emp (1::Int) 3) 1

{-@ reflect sumBids @-}
sumBids ::  Map k Int -> Int
sumBids [] = 0
sumBids ((_, x) : xs) = x + sumBids xs

-- AGREGO TESTS
-------------------------------------------------------------------------
-- Tests para add + sumBids
-------------------------------------------------------------------------
-- Mapa base de 3 elementos: [(3,30),(2,20),(1,10)]
{-@ m3 :: {m : Map Int Int | sumBids m == 60} @-}
m3 :: Map Int Int
m3 = add (add (add emp (1::Int) 10) 2 20) 3 30

{-@ fail m3_fail @-}
{-@ m3_fail :: {m : Map Int Int | sumBids m == 100} @-}
m3_fail :: Map Int Int
m3_fail = add (add (add emp (1::Int) 10) 2 20) 3 30

{-@ ex_sumBids :: {r : Int | r == 60} @-}
ex_sumBids :: Int
ex_sumBids = sumBids (add (add (add emp (1::Int) 10) 2 20) 3 30)

{-@ fail ex_sumBids_fail @-}
{-@ ex_sumBids_fail :: {r : Int | r == 61} @-}
ex_sumBids_fail :: Int
ex_sumBids_fail = sumBids (add (add (add emp (1::Int) 10) 2 20) 3 30)

----------------------------------------------------------
-- Tests para get
----------------------------------------------------------

{-@ ex_get_ok :: {r : Int | r == 20} @-}
ex_get_ok :: Int
ex_get_ok = get (add (add emp (1::Int) 10) 2 20) 2

{-@ fail ex_get_fail @-}
{-@ ex_get_fail :: {r : Int | r == 999} @-}
ex_get_fail :: Int
ex_get_fail = get (add (add emp (1::Int) 10) 2 20) 2

----------------------------------------------------------
-- Tests para getM
----------------------------------------------------------

{-@ ex_getM_present :: {r : Maybe Int | r == Just 10} @-}
ex_getM_present :: Maybe Int
ex_getM_present = getM (singleton (1::Int) 10) 1

{-@ fail ex_getM_present_fail @-}
{-@ ex_getM_present_fail :: {r : Maybe Int | r == Just 999} @-}
ex_getM_present_fail :: Maybe Int
ex_getM_present_fail = getM (singleton (1::Int) 10) 1

{-@ ex_getM_absent :: {r : Maybe Int | r == Nothing} @-}
ex_getM_absent :: Maybe Int
ex_getM_absent = getM (singleton (1::Int) 10) 2

{-@ fail ex_getM_absent_fail @-}
{-@ ex_getM_absent_fail :: {r : Maybe Int | r == Just 10} @-}
ex_getM_absent_fail :: Maybe Int
ex_getM_absent_fail = getM (singleton (1::Int) 10) 2

----------------------------------------------------------
-- Tests para remove
----------------------------------------------------------

-- Mapa [(3,30),(2,20),(1,10)], remove 3 -> queda [(2,20),(1,10)]
{-@ ex_remove_get :: {r : Int | r == 20} @-}
ex_remove_get :: Int
ex_remove_get = get (remove (add (add (add emp (1::Int) 10) 2 20) 3 30) 3) 2

{-@ fail ex_remove_get_fail @-}
{-@ ex_remove_get_fail :: {r : Int | r == 30} @-}
ex_remove_get_fail :: Int
ex_remove_get_fail = get (remove (add (add (add emp (1::Int) 10) 2 20) 3 30) 3) 2

-- Después de sacar 3, la suma tiene que quedar en 30 (20+10)
{-@ ex_remove_sum :: {m : Map Int Int | sumBids m == 30} @-}
ex_remove_sum :: Map Int Int
ex_remove_sum = remove (add (add (add emp (1::Int) 10) 2 20) 3 30) 3

{-@ fail ex_remove_sum_fail @-}
{-@ ex_remove_sum_fail :: {m : Map Int Int | sumBids m == 60} @-}
ex_remove_sum_fail :: Map Int Int
ex_remove_sum_fail = remove (add (add (add emp (1::Int) 10) 2 20) 3 30) 3


----------------------------------------------------------
-- Tests para removeIf (rama clave presente y rama clave ausente)
----------------------------------------------------------

-- clave presente: se saca de verdad
{-@ ex_removeIf_present :: {m : Map Int Int | sumBids m == 20} @-}
ex_removeIf_present :: Map Int Int
ex_removeIf_present = removeIf (add (add emp (1::Int) 10) 2 20) 1

{-@ fail ex_removeIf_present_fail @-}
{-@ ex_removeIf_present_fail :: {m : Map Int Int | sumBids m == 30} @-}
ex_removeIf_present_fail :: Map Int Int
ex_removeIf_present_fail = removeIf (add (add emp (1::Int) 10) 2 20) 1

-- clave ausente: el mapa queda igual
{-@ ex_removeIf_absent :: {m : Map Int Int | sumBids m == 30} @-}
ex_removeIf_absent :: Map Int Int
ex_removeIf_absent = removeIf (add (add emp (1::Int) 10) 2 20) 5

{-@ fail ex_removeIf_absent_fail @-}
{-@ ex_removeIf_absent_fail :: {m : Map Int Int | sumBids m == 20} @-}
ex_removeIf_absent_fail :: Map Int Int
ex_removeIf_absent_fail = removeIf (add (add emp (1::Int) 10) 2 20) 5

----------------------------------------------------------
-- Tests para set: actualizar varias veces la misma clave
----------------------------------------------------------

{-@ ex_set_multi :: {r : Int | r == 99} @-}
ex_set_multi :: Int
ex_set_multi = get (set (set (set emp (1::Int) 3) 1 50) 1 99) 1

{-@ fail ex_set_multi_fail @-}
{-@ ex_set_multi_fail :: {r : Int | r == 50} @-}
ex_set_multi_fail :: Int
ex_set_multi_fail = get (set (set (set emp (1::Int) 3) 1 50) 1 99) 1

-- set sobre una clave no debe tocar el valor de otra clave
{-@ ex_set_other :: {r : Int | r == 20} @-}
ex_set_other :: Int
ex_set_other = get (set (add (add emp (1::Int) 10) 2 20) 1 999) 2

{-@ fail ex_set_other_fail @-}
{-@ ex_set_other_fail :: {r : Int | r == 999} @-}
ex_set_other_fail :: Int
ex_set_other_fail = get (set (add (add emp (1::Int) 10) 2 20) 1 999) 2

-- set actualizando una clave existente no cambia la suma "de más":
-- mapa [(2,20),(1,10)] (suma 30) -> set 1 -> 100 => suma debe quedar en 120
{-@ ex_set_sum :: {m : Map Int Int | sumBids m == 120} @-}
ex_set_sum :: Map Int Int
ex_set_sum = set (add (add emp (1::Int) 10) 2 20) 1 100

{-@ fail ex_set_sum_fail @-}
{-@ ex_set_sum_fail :: {m : Map Int Int | sumBids m == 30} @-}
ex_set_sum_fail :: Map Int Int
ex_set_sum_fail = set (add (add emp (1::Int) 10) 2 20) 1 100

-- set insertando una clave nueva (rama otherwise), la suma sube
{-@ ex_set_new :: {m : Map Int Int | sumBids m == 50} @-}
ex_set_new :: Map Int Int
ex_set_new = set (add (add emp (1::Int) 10) 2 20) 3 20

{-@ fail ex_set_new_fail @-}
{-@ ex_set_new_fail :: {m : Map Int Int | sumBids m == 30} @-}
ex_set_new_fail :: Map Int Int
ex_set_new_fail = set (add (add emp (1::Int) 10) 2 20) 3 20

{-@ reflect lemma_get_add_other @-}
{-@ lemma_get_add_other :: m:Map k v -> key:{k | not (Set_mem key (keys m))} -> value:v
      -> key':{k | key' /= key && Set_mem key' (keys m)}
      -> {b:Bool | get (add m key value) key' == get m key'} @-}
lemma_get_add_other :: Eq k => Map k v -> k -> v -> k -> Bool
lemma_get_add_other _ _ _ _ = True

{-@ reflect lemma_get_remove_other @-}
{-@ lemma_get_remove_other :: m:Map k v -> key:{k | Set_mem key (keys m)}
      -> key':{k | key' /= key && Set_mem key' (keys m)}
      -> {b:Bool | get (remove m key) key' == get m key'} @-}
lemma_get_remove_other :: Eq k => Map k v -> k -> k -> Bool
lemma_get_remove_other ((k,_):xs) key key'
  | k == key  = True
  | k == key' = True   -- <- caso que faltaba: key' es justo la cabeza,
                        --    se resuelve con un solo unfold, no hace falta recursar
  | otherwise = lemma_get_remove_other xs key key'

{-@ reflect lemma_get_set_other @-}
{-@ lemma_get_set_other :: m:Map k v -> key:k -> value:v
      -> key':{k | key' /= key && Set_mem key' (keys m)}
      -> {b:Bool | get (set m key value) key' == get m key'} @-}
lemma_get_set_other :: (Ord k, Ord v) => Map k v -> k -> v -> k -> Bool
lemma_get_set_other m key value key'
  | S.member key (keys m) =
      assert (lemma_get_remove_other m key key') $
      assert (lemma_get_add_other (remove m key) key value key') $
      True
  | otherwise =
      assert (lemma_get_add_other m key value key') $
      True