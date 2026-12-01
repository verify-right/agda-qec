{-# OPTIONS --safe --without-K #-}
module Coding.Vector.DistanceDecoder where

open import Data.Bool.Base using (true)
open import Data.Nat.Base using (ℕ; _≤_; _<_; _*_)
open import Data.Vec.Base using (Vec)
open import Data.Product using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate
open import Coding.Vector.DecoderSearch
open import Coding.Vector.Decoder
open import Coding.Vector.DistanceCorrection

-- Arbitrary bounded syndrome decoder succeeds whenever 2*t < d.
decode?-from-distance : ∀ {n rx rz} (c : Code n rx rz) (d t : ℕ) →
  DistanceAtLeast c d → 2 * t < d →
  (e : Vec Pauli n) → weight e ≤ t →
  Σ (Vec Pauli n) (λ r → (decode? c t (synX c e) (synZ c e) ≡ just r) ×
    StabilizerWitness c (difference r e))
decode?-from-distance {n} c d t lower two-t<d e bound =
  let sx = synX c e
      sz = synZ c e
      p = anyWithin-complete (matches c sx sz) e bound
        (and-intro (vecEq-refl sx) (vecEq-refl sz))
      result = decode c t sx sz p
      r = proj₁ result
      rbound = proj₁ (proj₂ result)
      x-same = proj₁ (proj₂ (proj₂ result))
      z-same = proj₂ (proj₂ (proj₂ result))
  in r , (choose-true (anyWithin n t (matches c sx sz)) (λ h → proj₁ (decode c t sx sz h)) p ,
    distance⇒correction c d t lower two-t<d r e rbound bound x-same z-same)
