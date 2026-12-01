{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Distance where

open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (ℕ; _≤_; _<_; pred)
import Data.Nat.Properties as Nat
open import Data.Vec.Base using (Vec)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate

-- Semantic lower bound: a small undetectable error is a stabilizer.
-- Exact distance additionally requires a logical witness of weight d.
DistanceAtLeast : ∀ {n rx rz} → Code n rx rz → ℕ → Set
DistanceAtLeast {n} {rx} {rz} c d =
  (e : Vec Pauli n) → weight e < d → synX c e ≡ zeros rx → synZ c e ≡ zeros rz →
  StabilizerWitness c e

-- No nontrivial logical error of weight below d. Membership is decidable.
NoLogicalBelow : ∀ {n rx rz} → Code n rx rz → ℕ → Set
NoLogicalBelow {n} {rx} {rz} c d =
  (e : Vec Pauli n) → weight e < d → synX c e ≡ zeros rx → synZ c e ≡ zeros rz →
  (StabilizerWitness c e → ⊥) → ⊥

noLogical⇒distance : ∀ {n rx rz} (c : Code n rx rz) (d : ℕ) →
  NoLogicalBelow c d → DistanceAtLeast c d
noLogical⇒distance c d noLogical e w sx sz with stabilizer c e in isStabilizer
... | true = stabilizer-sound c e isStabilizer
... | false = ⊥-elim (noLogical e w sx sz (λ st → false≠true
  (trans (sym isStabilizer) (stabilizer-complete c e st))))

distance⇒noLogical : ∀ {n rx rz} (c : Code n rx rz) (d : ℕ) →
  DistanceAtLeast c d → NoLogicalBelow c d
distance⇒noLogical c d lower e w sx sz notStabilizer = notStabilizer (lower e w sx sz)

-- The old exhaustive distance checker supplies the semantic lower bound;
-- no pair-of-errors correction check is used.
distanceLower-sound : ∀ {n rx rz} (c : Code n rx rz) (d : ℕ) →
  distanceLower c d ≡ true → DistanceAtLeast c d
distanceLower-sound c d lower e w sx sz with stabilizer c e in isStabilizer
... | true = stabilizer-sound c e isStabilizer
... | false = ⊥-elim (false≠true (trans
  (sym (distance-lower-sound c d lower e (Nat.<⇒≤pred w)))
  (and-intro (and-intro (vecEq-complete (synX c e) (zeros _) sx)
    (vecEq-complete (synZ c e) (zeros _) sz)) (not-false isStabilizer))))
