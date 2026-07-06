module MyLib where

{-@ divide :: Int -> {v:Int | v /= 0} -> Int @-}
divide :: Int -> Int -> Int
divide x y = x `div` y

{-@ inline maxValue @-}
maxValue :: Int
maxValue = 10

{-@ safeSum :: x:{v:Integer | v >= 0 && v < maxValue}
            -> y:{v:Integer | v >= 0 && v < maxValue - x}
            ->   {v:Integer | v >= 0 && v < maxValue} @-}
safeSum :: Integer -> Integer -> Integer
safeSum x y = x + y

bad :: Integer
bad = safeSum 8 1
