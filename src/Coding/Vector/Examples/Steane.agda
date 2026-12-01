{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Examples.Steane where

open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Vec.Base using (Vec; _∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate

-- IBM's standard check rows 1111000, 1100110, 1010101.
h : Matrix 3 7
h = (true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ []) ∷
    (true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ false ∷ []) ∷
    (true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ []) ∷ []

steane : Code 7 3 3
steane = css h h

logicalX : Vec Pauli 7
logicalX = X ∷ X ∷ I ∷ I ∷ I ∷ I ∷ X ∷ []

rank-h : rank h ≡ 3
rank-h = refl

-- The all-pairs test includes the identity and all 21 weight-one Paulis.
steane-check : check steane 1 3 logicalX ≡ true
steane-check = refl

steane-verified : Verified steane 1 3 logicalX
steane-verified = check-sound steane 1 3 logicalX steane-check
