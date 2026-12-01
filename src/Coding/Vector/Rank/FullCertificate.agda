{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Rank.FullCertificate where

open import Data.Bool.Base using (Bool; true; _∧_; not)
open import Data.Nat.Base using (ℕ; zero; _+_; _∸_)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate
open import Coding.Vector.DistanceCertificate
open import Coding.Vector.Rank.Full

checkByRowCount : ∀ {n rx rz} → Code n rx rz → ℕ → ℕ → Vec Pauli n → Bool
checkByRowCount {n} {rx} {rz} c k d w = commutes c ∧
  (natLe (rx + rz) n ∧
  (natEq (n ∸ (rx + rz)) k ∧
  (not (natEq d zero) ∧
  (distanceLower c d ∧ (logical c w ∧ (natEq (weight w) d ∧ true))))))

checkFullRows : ∀ {n rx rz} → Code n rx rz → ℕ → ℕ → Vec Pauli n → Bool
checkFullRows {rx = rx} {rz} c k d w = independent (hx c) (ones rx) ∧
  (independent (hz c) (ones rz) ∧ checkByRowCount c k d w)

row-count-correct : ∀ {n rx rz} (c : Code n rx rz) (k d : ℕ) (w : Vec Pauli n) →
  rank (hx c) ≡ rx → rank (hz c) ≡ rz → checkByRowCount c k d w ≡ checkDistance c k d w
row-count-correct c k d w xrank zrank rewrite xrank | zrank = refl

checkFullRows-sound : ∀ {n rx rz} (c : Code n rx rz) (k d : ℕ) (w : Vec Pauli n) →
  checkFullRows c k d w ≡ true → Verified c k d w
checkFullRows-sound {rx = rx} {rz} c k d w h =
  let x = independent (hx c) (ones rx)
      z = independent (hz c) (ones rz)
      rowCheck = checkByRowCount c k d w
      hx-ok = and-left {a = x} {b = z ∧ rowCheck} h
      tail-ok = and-right {a = x} {b = z ∧ rowCheck} h
      hz-ok = and-left {a = z} {b = rowCheck} tail-ok
      rows-ok = and-right {a = z} {b = rowCheck} tail-ok
  in checkDistance-sound c k d w
    (trans (sym (row-count-correct c k d w (full-rank (hx c) hx-ok)
      (full-rank (hz c) hz-ok))) rows-ok)
