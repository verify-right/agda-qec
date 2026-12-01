{-# OPTIONS --safe --without-K #-}
module Sat.Examples.Resolution where

open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.Vector.CSS using (Bits)
open import Sat.Resolution

-- (p ∨ q) ∧ (¬p ∨ q) ∧ ¬q is unsatisfiable.
formula : List (Clause 2)
formula = (pos zero ∷ pos (suc zero) ∷ []) ∷
          (neg zero ∷ pos (suc zero) ∷ []) ∷
          (neg (suc zero) ∷ []) ∷ []

refutation : Proof formula
refutation = resolve (suc zero) (resolve zero (input zero) (input (suc zero))) (input (suc (suc zero)))

checked-refutation : check refutation ≡ true
checked-refutation = refl

formula-unsatisfiable : (a : Bits 2) → formulaValue a formula ≡ true → ⊥
formula-unsatisfiable = unsat refutation checked-refutation

incomplete-proof : Proof formula
incomplete-proof = resolve zero (input zero) (input (suc zero))

reject-incomplete : check incomplete-proof ≡ false
reject-incomplete = refl
