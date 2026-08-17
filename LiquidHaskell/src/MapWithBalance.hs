{-@ LIQUID "--reflection"      @-}
{-@ LIQUID "--ple"    	@-}
{-@ LIQUID "--no-termination"    	@-}
{-# OPTIONS_GHC -Wno-incomplete-patterns #-}
{-# OPTIONS_GHC -Wno-unused-imports #-}

module MapWithBalance where
import qualified Data.Set  as S --( Set, member, empty, singleton, union )
import Map
--import Data.List (lookup)
--import Data.Maybe (fromJust)

{-@ data MapWithBalance k = MB {mMap :: (Map k {v : Int | v >= 0}), mBal :: {v : Int | v >= 0}} @-}
data MapWithBalance k = MB {mMap :: (Map k Int), mBal :: Int }

{-@ type BalancedMap k = { m : MapWithBalance k | sumBids (mMap m) == mBal m} @-}
type BalancedMap k =  MapWithBalance k 

{-@ reflect empWB @-}
{-@empWB :: b :{ BalancedMap k | Set_emp (keys(mMap b)) && Set_emp (toSet (mMap b)) && mBal b == 0} @-}
empWB :: BalancedMap k 
empWB = MB [] 0

ex1B :: BalancedMap Int
ex1B = MB [(1, 1), (3, 2)] 3

{-@reflect getWB @-}
{-@ getWB :: (Eq k) => m : BalancedMap k -> key : {k | Set_mem key (keys (mMap m)) } -> 
        {r : Int |  Set_mem (key, r) (toSet (mMap m)) && r >= 0
                    }
@-}
getWB :: (Eq k) => BalancedMap k -> k -> Int
getWB (MB m _) k = get m k


{-@ predicate AddWB_pred N M Key V = 
        keys (mMap N) == S.union (Set_sng Key) (keys (mMap M))
        && toSet (mMap N) == S.union (S.singleton (Key,V)) (toSet (mMap M))
        && mBal N == (mBal M) + V
        && sumBids (mMap N) = sumBids (mMap M) + V
        && get (mMap N) Key == V @-}

{-@ reflect lemma_balance_add @-}
{-@ lemma_balance_add :: m : Map k Int -> key : {k | not (Set_mem key (keys m))} -> value : Int 
      -> {b : Bool | sumBids (add m key value) == value + sumBids m} @-}
lemma_balance_add :: Eq k => Map k Int -> k -> Int -> Bool
lemma_balance_add _ _ _ = True

{-@ reflect addWB @-}
{-@ addWB :: m: BalancedMap k -> key: {k | not (Set_mem key (keys (mMap m)))} -> value : {v : Int | v >= 0} -> 
            {n : BalancedMap k | AddWB_pred n m key value}
      @-}
addWB :: Eq k =>  BalancedMap k -> k -> Int -> BalancedMap k 
addWB (MB xs b) key value = 
    assert (lemma_balance_add xs key value) $ MB (add xs key value) (b + value)

{-@ addWB_ex_1 :: { m : BalancedMap Int | mBal m == 13 } @-}
addWB_ex_1 :: BalancedMap Int
addWB_ex_1 = addWB (MB [(1, 1), (3, 2)] 3) 4 10

{-@ addWB_ex_2 :: {v : Int | v == 13} @-}
addWB_ex_2 :: Int
addWB_ex_2 = mBal addWB_ex_1

{-@ addWB_ex_3 :: {v : Int | v == 13} @-}
addWB_ex_3 :: Int
addWB_ex_3 = mBal (addWB (MB [(1, 1), (3, 2)] 3 :: BalancedMap Int) 4 10)

{-@ reflect removeWB @-}
{-@ removeWB :: m: BalancedMap k -> key: {k | Set_mem key (keys (mMap m))} -> 
            {n : BalancedMap k |  keys (mMap n) == Set_dif (keys (mMap m)) (Set_sng key) 
                        && toSet (mMap m) = Set_cup (toSet (mMap n)) (Set_sng (key, getWB m key))    
                        && Set_dif (toSet (mMap m)) (toSet (mMap n)) = Set_sng (key, getWB m key)
                        && mBal n = mBal m - getWB m key 
            } 
@-}
removeWB :: (Ord k) =>  BalancedMap k -> k -> BalancedMap k 
removeWB (MB xs b) key = 
    assert (lemma_balance_remove xs key) $ assert (lemma_sumBids_nonneg (remove xs key)) $ MB (remove xs key) (b - get xs key)

{-@ reflect lemma_balance_remove @-}
{-@ lemma_balance_remove :: m : Map k Int -> key : {k | Set_mem key (keys m)} -> 
      {b : Bool | sumBids (remove m key) == sumBids m - get m key} @-}
lemma_balance_remove :: (Ord k) => Map k Int -> k -> Bool
lemma_balance_remove ((k, _) : xs) key
  | k == key  = True
  | otherwise = lemma_balance_remove xs key

{-@ reflect lemma_sumBids_nonneg @-}
{-@ lemma_sumBids_nonneg :: m : Map k {v:Int | v >= 0} -> {b:Bool | sumBids m >= 0} @-}
lemma_sumBids_nonneg :: Map k Int -> Bool
lemma_sumBids_nonneg [] = True
lemma_sumBids_nonneg ((_, _) : xs) = lemma_sumBids_nonneg xs


{-@ removeWB_ex_1 :: {v : Int | v == 12} @-}
removeWB_ex_1 :: Int
removeWB_ex_1 = mBal (addWB(addWB (removeWB (addWB (empWB :: BalancedMap Int) 1 10) 1) 2 1) 4 11)

{-@ predicate SetWB_pred N M Key Val = 
                  ((Set_mem Key (keys (mMap M))) => 
                    (keys (mMap N) == keys (mMap M) && 
                     mBal N == mBal M - get (mMap M) Key + Val &&
                     sumBids (mMap M) == sumBids (mMap N) - Val + get (mMap M) Key &&
                     toSet (mMap M) == Set_cup (Set_dif (toSet (mMap N)) (Set_sng (Key, Val))) (Set_sng (Key, get (mMap M) Key)) &&    
                     toSet (mMap N) == Set_cup (Set_dif (toSet (mMap M)) (Set_sng (Key, get (mMap M) Key))) (Set_sng (Key, Val)) &&
                     get (mMap N) Key == Val
                      )) &&
                  ((not (Set_mem Key (keys (mMap M)))) => 
                    (keys (mMap N) == Set_cup (keys (mMap M)) (Set_sng Key) && 
                     mBal N == mBal M + Val &&
                     sumBids (mMap N) == sumBids (mMap M) + Val  &&
                     toSet (mMap N) == Set_cup (Set_sng (Key,Val)) (toSet (mMap M)) &&
                     get (mMap N) Key == Val
                      )) 
@-}
{-@ reflect setWB @-}
{-@ setWB :: m:BalancedMap k -> key:k -> val:{Int | val >= 0} -> 
            {n : BalancedMap k | SetWB_pred n m key val}
@-}
setWB :: (Ord k) => BalancedMap k -> k -> Int -> BalancedMap k
setWB m key val
  | S.member key (keys (mMap m)) =
      assert (lemma_set_dist_r_dif_union (toSet (mMap m))
                                          (S.singleton (key, get (mMap m) key))
                                          (S.singleton (key, get (mMap m) key))) $
      assert (lemma_key_notin_toSet (mMap (removeWB m key)) key val) $
      assert (lemma_dif_cup_self (toSet (mMap (removeWB m key))) (key, val)) $
      addWB (removeWB m key) key val
  | otherwise = addWB m key val

{-@ ex_setWB_1 :: {m : BalancedMap Int | mBal m == 3 && keys (mMap m) == Set_sng 1 && toSet (mMap m) == Set_sng (1,3)} @-}
ex_setWB_1 :: BalancedMap Int
ex_setWB_1 = setWB empWB 1 3

{-@ fail ex_setWB_2 @-}
{-@ ex_setWB_2 :: {m : BalancedMap Int | keys (mMap m) = Set_sng 2} @-}
ex_setWB_2 :: BalancedMap Int
ex_setWB_2 = setWB empWB 1 3

{-@ fail ex_setWB_3 @-}
{-@ ex_setWB_3 :: {m : BalancedMap Int | toSet (mMap m) == Set_sng (1, 4)} @-}
ex_setWB_3 :: BalancedMap Int
ex_setWB_3 = setWB empWB 1 3

{-@ ex_setWB_4 :: {m : BalancedMap Int | toSet (mMap m) == Set_cup (Set_sng (1, 3)) (Set_sng (2, 4))} @-}
ex_setWB_4 :: BalancedMap Int
ex_setWB_4 = setWB (setWB empWB 1 3) 2 4

-- Cases for set with present key

{-@ ex_setWB_5 :: {m : BalancedMap Int | toSet (mMap m) == Set_sng (1, 4)} @-}
ex_setWB_5 :: BalancedMap Int
ex_setWB_5 = setWB (setWB empWB 1 3) 1 4

{-{-@ ex_setWB_6 :: {m : BalancedMap Int | toSet (mMap m) ==  Set_cup (Set_sng (0, 5)) (Set_sng (1, 4)) && mBal m == 9} @-}
ex_setWB_6 :: BalancedMap Int
ex_setWB_6 = setWB (setWB (setWB (setWB empWB 0 2) 1 3) 1 4) 0 5

{-@ fail ex_setWB_7 @-}
{-@ ex_setWB_7 :: {m : BalancedMap Int | mBal m == 10} @-}
ex_setWB_7 :: BalancedMap Int
ex_setWB_7 = setWB (setWB (setWB (setWB empWB 0 2) 1 3) 1 4) 0 5

{-@ fail ex_setWB_8 @-}
{-@ ex_setWB_8 :: {m : BalancedMap Int | keys (mMap m) = Set_sng 1} @-}
ex_setWB_8 :: BalancedMap Int
ex_setWB_8 = setWB (setWB (setWB (setWB empWB 0 2) 1 3) 1 4) 0 5

{-@ ex_setWB_9 :: {m : BalancedMap Int | keys (mMap m) = Set_sng 1} @-}
ex_setWB_9 :: BalancedMap Int
ex_setWB_9 = removeWB (setWB (setWB (setWB empWB 0 2) 1 3) 1 4) 0

{-@ fail ex_setWB_10 @-}
{-@ ex_setWB_10 :: {m : BalancedMap Int | keys (mMap m) = Set_sng 1} @-}
ex_setWB_10 :: BalancedMap Int
ex_setWB_10 = removeWB (setWB (setWB (setWB empWB 0 2) 1 3) 1 4) 1 
-}

{-@ ex_getWB_1 :: {m :Int | m == 3} @-}
ex_getWB_1 :: Int
ex_getWB_1 = getWB (MB [(1,3)] 3 :: BalancedMap Int) 1

{-@ fail ex_getWB_2 @-}
{-@ ex_getWB_2 :: {m :Int | m == 5} @-}
ex_getWB_2 :: Int
ex_getWB_2 = getWB (MB [(1,3)] 3 :: BalancedMap Int) 1

{-@ fail ex_getWB_3 @-}
{-@ ex_getWB_3 :: {m :Int | m == 5} @-}
ex_getWB_3 :: Int
ex_getWB_3 = getWB (MB (set emp 1 3) 3 :: BalancedMap Int) 1

{-@ ex_getWB_4 :: {m :Int | m == 3} @-}
ex_getWB_4 :: Int
ex_getWB_4 = getWB (MB (add emp 1 3) 3 :: BalancedMap Int) 1

--Agrego mas Tests

{-@ fail addWB_ex_fail @-}
{-@ addWB_ex_fail :: { m : BalancedMap Int | mBal m == 999 } @-}
addWB_ex_fail :: BalancedMap Int
addWB_ex_fail = addWB (MB [(1, 1), (3, 2)] 3) 4 10

-- también estaría bueno chequear keys/toSet, no solo mBal:
{-@ fail addWB_ex_fail_keys @-}
{-@ addWB_ex_fail_keys :: { m : BalancedMap Int | keys (mMap m) == Set_sng 99 } @-}
addWB_ex_fail_keys :: BalancedMap Int
addWB_ex_fail_keys = addWB (MB [(1, 1), (3, 2)] 3) 4 10

{-@ removeWB_ex_simple :: {m : BalancedMap Int | mBal m == 2 && keys (mMap m) == Set_sng 3} @-}
removeWB_ex_simple :: BalancedMap Int
removeWB_ex_simple = removeWB (MB [(1,1),(3,2)] 3 :: BalancedMap Int) 1

{-@ fail removeWB_ex_fail @-}
{-@ removeWB_ex_fail :: {m : BalancedMap Int | mBal m == 500} @-}
removeWB_ex_fail :: BalancedMap Int
removeWB_ex_fail = removeWB (MB [(1,1),(3,2)] 3 :: BalancedMap Int) 1

-- caso borde: remover el último elemento, el mapa queda vacío
{-@ removeWB_ex_empty :: {m : BalancedMap Int | mBal m == 0 && Set_emp (keys (mMap m))} @-}
removeWB_ex_empty :: BalancedMap Int
removeWB_ex_empty = removeWB (MB [(1,5)] 5 :: BalancedMap Int) 1

{-@ ex_getWB_multi :: {m :Int | m == 20} @-}
ex_getWB_multi :: Int
ex_getWB_multi = getWB (MB [(1,10),(2,20)] 30 :: BalancedMap Int) 2

{-@ fail ex_getWB_multi_fail @-}
{-@ ex_getWB_multi_fail :: {m :Int | m == 10} @-}
ex_getWB_multi_fail :: Int
ex_getWB_multi_fail = getWB (MB [(1,10),(2,20)] 30 :: BalancedMap Int) 2

{-@ ex_empWB :: {m : BalancedMap Int | mBal m == 0 && Set_emp (keys (mMap m)) && Set_emp (toSet (mMap m))} @-}
ex_empWB :: BalancedMap Int
ex_empWB = empWB

{-@ ex_setWB_MB_1 :: {m : BalancedMap Int | mBal m == 6 && keys (mMap m) == Set_cup (Set_sng 1) (Set_sng 2) && toSet (mMap m) == Set_cup (Set_sng (1,4)) (Set_sng (2,2)) } @-}
ex_setWB_MB_1 :: BalancedMap Int
ex_setWB_MB_1 = setWB (MB [(1,3),(2,2)] 5) 1 4

{-@ reflect lemma_getWB_setWB_other @-}
{-@ lemma_getWB_setWB_other :: m:BalancedMap k -> key:k -> value:{Int | value >= 0}
      -> key':{k | key' /= key && Set_mem key' (keys (mMap m))}
      -> {b:Bool | get (mMap (setWB m key value)) key' == get (mMap m) key'} @-}
lemma_getWB_setWB_other :: (Ord k) => BalancedMap k -> k -> Int -> k -> Bool
lemma_getWB_setWB_other (MB xs _) key value key'
  | S.member key (keys xs) =
      assert (lemma_get_remove_other xs key key') $
      assert (lemma_get_add_other (remove xs key) key value key') $
      True
  | otherwise =
      assert (lemma_get_add_other xs key value key') $
      True