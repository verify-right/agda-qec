{-# OPTIONS --safe --without-K #-}
module Coding.Vector.DecoderSearch where

open import Data.Bool.Base using (Bool; true; _∨_)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product using (Σ; _,_; _×_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Coding.Vector.Finite

anyWithin : (n t : ℕ) → (Vec Pauli n → Bool) → Bool
anyWithin zero t p = p []
anyWithin (suc n) zero p = anyWithin n zero (λ xs → p (I ∷ xs))
anyWithin (suc n) (suc t) p =
  anyWithin n (suc t) (λ xs → p (I ∷ xs)) ∨
  (anyWithin n t (λ xs → p (X ∷ xs)) ∨
  (anyWithin n t (λ xs → p (Y ∷ xs)) ∨ anyWithin n t (λ xs → p (Z ∷ xs))))

or4-second : (a b c d : Bool) → b ≡ true → a ∨ (b ∨ (c ∨ d)) ≡ true
or4-second a b c d h = or-right {a = a} {b = b ∨ (c ∨ d)} (or-left {a = b} {b = c ∨ d} h)

or4-third : (a b c d : Bool) → c ≡ true → a ∨ (b ∨ (c ∨ d)) ≡ true
or4-third a b c d h = or-right {a = a} {b = b ∨ (c ∨ d)}
  (or-right {a = b} {b = c ∨ d} (or-left {a = c} {b = d} h))

or4-fourth : (a b c d : Bool) → d ≡ true → a ∨ (b ∨ (c ∨ d)) ≡ true
or4-fourth a b c d h = or-right {a = a} {b = b ∨ (c ∨ d)}
  (or-right {a = b} {b = c ∨ d} (or-right {a = c} {b = d} h))

anyWithin-complete : ∀ {n t} (p : Vec Pauli n → Bool) (xs : Vec Pauli n) →
  weight xs ≤ t → p xs ≡ true → anyWithin n t p ≡ true
anyWithin-complete {zero} p [] bound h = h
anyWithin-complete {suc n} {zero} p (I ∷ xs) bound h =
  anyWithin-complete (λ ys → p (I ∷ ys)) xs bound h
anyWithin-complete {suc n} {zero} p (X ∷ xs) () h
anyWithin-complete {suc n} {zero} p (Y ∷ xs) () h
anyWithin-complete {suc n} {zero} p (Z ∷ xs) () h
anyWithin-complete {suc n} {suc t} p (I ∷ xs) bound h =
  or-left (anyWithin-complete (λ ys → p (I ∷ ys)) xs bound h)
anyWithin-complete {suc n} {suc t} p (X ∷ xs) (s≤s bound) h =
  or4-second (anyWithin n (suc t) (λ ys → p (I ∷ ys))) (anyWithin n t (λ ys → p (X ∷ ys)))
    (anyWithin n t (λ ys → p (Y ∷ ys))) (anyWithin n t (λ ys → p (Z ∷ ys)))
    (anyWithin-complete (λ ys → p (X ∷ ys)) xs bound h)
anyWithin-complete {suc n} {suc t} p (Y ∷ xs) (s≤s bound) h =
  or4-third (anyWithin n (suc t) (λ ys → p (I ∷ ys))) (anyWithin n t (λ ys → p (X ∷ ys)))
    (anyWithin n t (λ ys → p (Y ∷ ys))) (anyWithin n t (λ ys → p (Z ∷ ys)))
    (anyWithin-complete (λ ys → p (Y ∷ ys)) xs bound h)
anyWithin-complete {suc n} {suc t} p (Z ∷ xs) (s≤s bound) h =
  or4-fourth (anyWithin n (suc t) (λ ys → p (I ∷ ys))) (anyWithin n t (λ ys → p (X ∷ ys)))
    (anyWithin n t (λ ys → p (Y ∷ ys))) (anyWithin n t (λ ys → p (Z ∷ ys)))
    (anyWithin-complete (λ ys → p (Z ∷ ys)) xs bound h)

anyWithin-sound : ∀ {n t} (p : Vec Pauli n → Bool) → anyWithin n t p ≡ true →
  Σ (Vec Pauli n) (λ xs → (weight xs ≤ t) × (p xs ≡ true))
anyWithin-sound {zero} p h = [] , (z≤n , h)
anyWithin-sound {suc n} {zero} p h with anyWithin-sound (λ xs → p (I ∷ xs)) h
... | xs , (bound , proof) = (I ∷ xs) , (bound , proof)
anyWithin-sound {suc n} {suc t} p h with or-split
  {a = anyWithin n (suc t) (λ xs → p (I ∷ xs))}
  {b = anyWithin n t (λ xs → p (X ∷ xs)) ∨
    (anyWithin n t (λ xs → p (Y ∷ xs)) ∨ anyWithin n t (λ xs → p (Z ∷ xs)))} h
... | inj₁ i with anyWithin-sound (λ xs → p (I ∷ xs)) i
... | xs , (bound , proof) = (I ∷ xs) , (bound , proof)
anyWithin-sound {suc n} {suc t} p h | inj₂ rest with or-split
  {a = anyWithin n t (λ xs → p (X ∷ xs))}
  {b = anyWithin n t (λ xs → p (Y ∷ xs)) ∨ anyWithin n t (λ xs → p (Z ∷ xs))} rest
... | inj₁ x with anyWithin-sound (λ xs → p (X ∷ xs)) x
... | xs , (bound , proof) = (X ∷ xs) , (s≤s bound , proof)
anyWithin-sound {suc n} {suc t} p h | inj₂ rest | inj₂ rest₂ with or-split
  {a = anyWithin n t (λ xs → p (Y ∷ xs))} {b = anyWithin n t (λ xs → p (Z ∷ xs))} rest₂
... | inj₁ y with anyWithin-sound (λ xs → p (Y ∷ xs)) y
... | xs , (bound , proof) = (Y ∷ xs) , (s≤s bound , proof)
anyWithin-sound {suc n} {suc t} p h | inj₂ rest | inj₂ rest₂ | inj₂ z with anyWithin-sound (λ xs → p (Z ∷ xs)) z
... | xs , (bound , proof) = (Z ∷ xs) , (s≤s bound , proof)
