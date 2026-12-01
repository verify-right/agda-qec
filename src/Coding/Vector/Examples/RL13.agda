{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Examples.RL13 where

open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using (Vec; _∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate

-- Su et al., accepted manuscript, Appendix E, DM 13, PDF page 18 (counting from one).
-- Keep this version separate from the earlier arXiv v2 matrix.
hx13 : Matrix 6 13
hx13 = (true ∷ false ∷ false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ false ∷ false ∷ true ∷ true ∷ []) ∷
    (false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷
    (false ∷ false ∷ true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ false ∷ false ∷ false ∷ true ∷ true ∷ []) ∷
    (false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷
    (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ []) ∷
    (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ []) ∷ []

hz13 : Matrix 6 13
hz13 = (true ∷ false ∷ false ∷ true ∷ false ∷ false ∷ true ∷ true ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) ∷
    (false ∷ true ∷ false ∷ true ∷ false ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷
    (false ∷ false ∷ true ∷ true ∷ false ∷ true ∷ false ∷ true ∷ false ∷ false ∷ true ∷ false ∷ true ∷ []) ∷
    (false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []) ∷
    (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ true ∷ true ∷ []) ∷
    (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ []) ∷ []

rl13 : Code 13 6 6
rl13 = css hx13 hz13

-- Four X operators, at zero-based positions 0, 1, 4 and 6.
logicalX : Vec Pauli 13
logicalX = X ∷ X ∷ I ∷ I ∷ X ∷ I ∷ X ∷ I ∷ I ∷ I ∷ I ∷ I ∷ I ∷ []

rl-commutes : commutes rl13 ≡ true
rl-commutes = refl

rl-rank-x : rank hx13 ≡ 6
rl-rank-x = refl

rl-rank-z : rank hz13 ≡ 6
rl-rank-z = refl

rl-witness : logical rl13 logicalX ≡ true
rl-witness = refl

-- All Pauli strings of weight at most three are checked.
rl-lower : distanceLower rl13 4 ≡ true
rl-lower = refl

-- All pairs of Pauli strings of weight at most one are checked.
rl-correction : correction rl13 1 ≡ true
rl-correction = refl

rl-check : check rl13 1 4 logicalX ≡ true
rl-check = refl

rl-verified : Verified rl13 1 4 logicalX
rl-verified = check-sound rl13 1 4 logicalX rl-check
