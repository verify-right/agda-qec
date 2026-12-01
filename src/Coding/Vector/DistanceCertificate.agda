{-# OPTIONS --safe --without-K #-}
module Coding.Vector.DistanceCertificate where

open import Data.Bool.Base using (true; _∧_; not)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s; pred)
import Data.Nat.Properties as Nat
open import Data.Vec.Base using (Vec)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate
open import Coding.Vector.DistanceCorrection

double-half≤ : (n : ℕ) → half n + half n ≤ n
double-half≤ zero = z≤n
double-half≤ (suc zero) = z≤n
double-half≤ (suc (suc n)) rewrite Nat.+-suc (half n) (half n) =
  s≤s (s≤s (double-half≤ n))

half-radius : (d : ℕ) → (d ≡ zero → ⊥) → 2 * half (pred d) < d
half-radius zero nz = ⊥-elim (nz refl)
half-radius (suc n) nz rewrite Nat.+-identityʳ (half n) = s≤s (double-half≤ n)

-- Same checks as reference, except no correction-pair enumeration.
checkDistance : ∀ {n rx rz} → Code n rx rz → (k d : ℕ) → Vec Pauli n → Data.Bool.Base.Bool
checkDistance {n} c k d witness = commutes c ∧
  (natLe (rank (hx c) + rank (hz c)) n ∧
  (natEq (n ∸ (rank (hx c) + rank (hz c))) k ∧
  (not (natEq d zero) ∧
  (distanceLower c d ∧
  (logical c witness ∧ (natEq (weight witness) d ∧ true))))))

-- The original full certificate; correction is derived from distance.
checkDistance-sound : ∀ {n rx rz} (c : Code n rx rz) (k d : ℕ) (w : Vec Pauli n) →
  checkDistance c k d w ≡ true → Verified c k d w
checkDistance-sound {n} c k d w h with unpack8
  (commutes c) (natLe (rank (hx c) + rank (hz c)) n)
  (natEq (n ∸ (rank (hx c) + rank (hz c))) k) (not (natEq d zero))
  (distanceLower c d) (logical c w) (natEq (weight w) d) true h
... | all8 cm fit keq pos low logw weq _ = record
  { commute = commutes-sound c cm
  ; ranks-fit = natLe-sound fit
  ; k-formula = natEq-sound keq
  ; d-positive = positive d pos
  ; lower-bound = distance-lower-sound c d low
  ; witness-undetectable = and-left logw
  ; witness-nontrivial = λ st → false≠true
      (trans (sym (not-true (and-right logw))) (stabilizer-complete c w st))
  ; witness-weight = natEq-sound weq
  ; correct = distance⇒correction c d (half (pred d)) (distanceLower-sound c d low)
      (half-radius d (positive d pos))
  }
