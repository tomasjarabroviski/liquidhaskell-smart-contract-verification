module Main where

import qualified MyLib (bad)

main :: IO ()
main = do
  putStrLn "Hello, Haskell!"
  print MyLib.bad
