{-# OPTIONS --safe --without-K #-}
module Coding.Vector.DistanceCorrection where

open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (ℕ; _+_; _*_; _≤_; _<_; pred)
import Data.Nat.Properties as Nat
open import Data.Vec.Base using (Vec)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate
open import Coding.Vector.PauliAlgebra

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

twice-as-sum : ∀ {t d} → 2 * t < d → t + t < d
twice-as-sum {t} h rewrite Nat.+-identityʳ t = h

-- Valid for all d,t satisfying 2*t < d, not only the maximum radius.
distance⇒correction : ∀ {n rx rz} (c : Code n rx rz) (d t : ℕ) →
  DistanceAtLeast c d → 2 * t < d →
  (a b : Vec Pauli n) → weight a ≤ t → weight b ≤ t →
  synX c a ≡ synX c b → synZ c a ≡ synZ c b →
  StabilizerWitness c (difference a b)
distance⇒correction c d t lower two-t<d a b wa wb sx sz =
  lower (difference a b)
    (Nat.≤-<-trans (Nat.≤-trans (weight-difference a b) (Nat.+-mono-≤ wa wb))
      (twice-as-sum {t = t} {d = d} two-t<d))
    (same-synX-zero c a b sx) (same-synZ-zero c a b sz)

-- An exact-distance specification supplies this lower-bound premise,
-- plus a witness at d (which is not needed for the correction theorem).
noLogical⇒correction : ∀ {n rx rz} (c : Code n rx rz) (d t : ℕ) →
  NoLogicalBelow c d → 2 * t < d →
  (a b : Vec Pauli n) → weight a ≤ t → weight b ≤ t →
  synX c a ≡ synX c b → synZ c a ≡ synZ c b →
  StabilizerWitness c (difference a b)
noLogical⇒correction c d t noLogical = distance⇒correction c d t (noLogical⇒distance c d noLogical)
