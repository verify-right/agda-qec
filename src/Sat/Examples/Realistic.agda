{-# OPTIONS --safe --without-K #-}
module Sat.Examples.Realistic where

open import Data.Bool.Base using (true)
import Data.Nat.Properties as Nat
open import Data.Product using (Σ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.Vector.CSS
open import Sat.CircuitCNF
open import Sat.CircuitExpr
open import Sat.CSSCNF
import Sat.Resolution as Sat
import Coding.Vector.Examples.Steane as S
import Coding.Vector.Examples.RL13 as R

steane-logical : logical S.steane S.logicalX ≡ true
steane-logical = refl

-- The compiler parameter prevents Agda from normalizing the whole large
-- circuit during elaboration. It is instantiated by `compile` constructively.
steane-model : (b : Compiled (expression S.steane 4) (λ i → i)) →
  Σ (Bits (variables b)) (λ a → Sat.formulaValue a (formula (program b) (output b)) ≡ true)
steane-model b = For.low-error⇒satisfiable S.steane 4 b S.logicalX Nat.≤-refl steane-logical

dm13-model : (b : Compiled (expression R.rl13 5) (λ i → i)) →
  Σ (Bits (variables b)) (λ a → Sat.formulaValue a (formula (program b) (output b)) ≡ true)
dm13-model b = For.low-error⇒satisfiable R.rl13 5 b R.logicalX Nat.≤-refl R.rl-witness


-- Produce a closed existence proof using the checked compiler. This is a
-- proof-level specialization; it does not normalize or export the large CNF.
compiled-model : ∀ {n} (e : Expr n) →
  ((b : Compiled e (λ i → i)) →
    Σ (Bits (variables b)) (λ a → Sat.formulaValue a (formula (program b) (output b)) ≡ true)) →
  Σ (Compiled e (λ i → i)) (λ b →
    Σ (Bits (variables b)) (λ a → Sat.formulaValue a (formula (program b) (output b)) ≡ true))
compiled-model e make = compile e Data.Product., make (compile e)

steane-compiled-model : Σ (Compiled (expression S.steane 4) (λ i → i)) (λ b →
  Σ (Bits (variables b)) (λ a → Sat.formulaValue a (formula (program b) (output b)) ≡ true))
steane-compiled-model = compiled-model (expression S.steane 4) steane-model

dm13-compiled-model : Σ (Compiled (expression R.rl13 5) (λ i → i)) (λ b →
  Σ (Bits (variables b)) (λ a → Sat.formulaValue a (formula (program b) (output b)) ≡ true))
dm13-compiled-model = compiled-model (expression R.rl13 5) dm13-model
