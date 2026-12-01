{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Examples.Cosets where

open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using (map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.Vector.CSS
open import Coding.Vector.QuotientCover
import Coding.Vector.Examples.Steane as S
import Coding.Vector.Examples.RL13 as R

-- The logical X representative and the zero representative are distinct.
steane-representative-in-kernel : kernelZ S.steane (map xBit S.logicalX) ≡ true
steane-representative-in-kernel = refl

steane-representative-outside : inSpan S.h (map xBit S.logicalX) ≡ false
steane-representative-outside = refl

-- Every bit string in ker HZ lies in exactly one represented class.
steane-partition : partition2 S.steane (map xBit S.logicalX) ≡ true
steane-partition = refl

rl-representative-in-kernel : kernelZ R.rl13 (map xBit R.logicalX) ≡ true
rl-representative-in-kernel = refl

rl-representative-outside : inSpan R.hx13 (map xBit R.logicalX) ≡ false
rl-representative-outside = refl

rl-partition : partition2 R.rl13 (map xBit R.logicalX) ≡ true
rl-partition = refl

-- Both represented classes actually have kernel members (zero and rep).
steane-zero-in-kernel : kernelZ S.steane (zeros 7) ≡ true
steane-zero-in-kernel = refl
steane-zero-in-first-class : inSpan S.h (zeros 7) ≡ true
steane-zero-in-first-class = refl
steane-representative-in-second-class :
  inSpan S.h (add (map xBit S.logicalX) (map xBit S.logicalX)) ≡ true
steane-representative-in-second-class = refl

rl-zero-in-kernel : kernelZ R.rl13 (zeros 13) ≡ true
rl-zero-in-kernel = refl
rl-zero-in-first-class : inSpan R.hx13 (zeros 13) ≡ true
rl-zero-in-first-class = refl
rl-representative-in-second-class :
  inSpan R.hx13 (add (map xBit R.logicalX) (map xBit R.logicalX)) ≡ true
rl-representative-in-second-class = refl
