{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Decoder where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Nat.Base using (ℕ; _≤_; pred)
open import Data.Vec.Base using (Vec)
open import Data.Product using (Σ; _,_; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate
open import Coding.Vector.DecoderSearch

matches : ∀ {n rx rz} → Code n rx rz → Bits rx → Bits rz → Vec Pauli n → Bool
matches c sx sz e = vecEq (synX c e) sx ∧ vecEq (synZ c e) sz

-- The search result is computationally selected; the equality supplied here
-- certifies that this particular syndrome has a bounded-weight preimage.
decode : ∀ {n rx rz} (c : Code n rx rz) (t : ℕ) (sx : Bits rx) (sz : Bits rz) →
  anyWithin n t (matches c sx sz) ≡ true →
  Σ (Vec Pauli n) (λ r → (weight r ≤ t) × (synX c r ≡ sx) × (synZ c r ≡ sz))
decode c t sx sz h with anyWithin-sound (matches c sx sz) h
... | r , (bound , good) = r , (bound ,
  vecEq-sound (synX c r) sx (and-left good) , vecEq-sound (synZ c r) sz (and-right good))

-- Whenever the observed syndrome comes from an actual bounded error, the
-- search succeeds and returns a correction in the same stabilizer class.
correct-decode : ∀ {n rx rz} {c : Code n rx rz} {k d : ℕ} {w : Vec Pauli n} →
  Verified c k d w → (e : Vec Pauli n) → weight e ≤ half (pred d) →
  Σ (Vec Pauli n) (λ r → (weight r ≤ half (pred d)) × StabilizerWitness c (difference r e))
correct-decode {n} {c = c} {d = d} cert e bound with
  decode c (half (pred d)) (synX c e) (synZ c e)
    (anyWithin-complete (matches c (synX c e) (synZ c e)) e bound
      (and-intro (vecEq-refl (synX c e)) (vecEq-refl (synZ c e))))
... | r , (rbound , sx , sz) = r , (rbound , Verified.correct cert r e rbound bound sx sz)

-- A total executable interface needs only the syndrome and the bound.  The
-- equality proof used in the successful branch is reconstructed by matching
-- on the computed Boolean; callers do not supply a witness error.
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl)

choose : ∀ {A : Set} (b : Bool) → (b ≡ true → A) → Maybe A
choose false f = nothing
choose true f = just (f refl)

choose-true : ∀ {A : Set} (b : Bool) (f : b ≡ true → A) (p : b ≡ true) →
  choose b f ≡ just (f p)
choose-true .true f refl = refl

decode? : ∀ {n rx rz} → Code n rx rz → ℕ → Bits rx → Bits rz → Maybe (Vec Pauli n)
decode? {n} c t sx sz = choose (anyWithin n t (matches c sx sz))
  (λ p → proj₁ (decode c t sx sz p))

-- For every bounded actual error, the computed decoder succeeds; its output
-- differs from that error by explicit combinations of stabilizer rows.
decode?-correct : ∀ {n rx rz} {c : Code n rx rz} {k d : ℕ} {w : Vec Pauli n} →
  Verified c k d w → (e : Vec Pauli n) → weight e ≤ half (pred d) →
  Σ (Vec Pauli n) (λ r → (decode? c (half (pred d)) (synX c e) (synZ c e) ≡ just r) ×
    StabilizerWitness c (difference r e))
decode?-correct {n} {c = c} {d = d} cert e bound =
  let t = half (pred d)
      sx = synX c e
      sz = synZ c e
      p = anyWithin-complete (matches c sx sz) e bound
        (and-intro (vecEq-refl sx) (vecEq-refl sz))
      result = decode c t sx sz p
      r = proj₁ result
      rbound = proj₁ (proj₂ result)
      x-same = proj₁ (proj₂ (proj₂ result))
      z-same = proj₂ (proj₂ (proj₂ result))
  in r , (choose-true (anyWithin n t (matches c sx sz)) (λ h → proj₁ (decode c t sx sz h)) p ,
    Verified.correct cert r e rbound bound x-same z-same)
