{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Finite where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.Bool.Properties using (∧-conicalˡ; ∧-conicalʳ)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
import Data.Fin.Base as Fin
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (Σ; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂)

and-left : ∀ {a b} → a ∧ b ≡ true → a ≡ true
and-left {a} {b} = ∧-conicalˡ a b

and-right : ∀ {a b} → a ∧ b ≡ true → b ≡ true
and-right {a} {b} = ∧-conicalʳ a b

both-true : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
both-true refl refl = refl

and4-second : (a b c d : Bool) → a ∧ (b ∧ (c ∧ d)) ≡ true → b ≡ true
and4-second a b c d h = and-left {a = b} {b = c ∧ d} (and-right {a = a} {b = b ∧ (c ∧ d)} h)

and4-third : (a b c d : Bool) → a ∧ (b ∧ (c ∧ d)) ≡ true → c ≡ true
and4-third a b c d h = and-left {a = c} {b = d}
  (and-right {a = b} {b = c ∧ d} (and-right {a = a} {b = b ∧ (c ∧ d)} h))

and4-fourth : (a b c d : Bool) → a ∧ (b ∧ (c ∧ d)) ≡ true → d ≡ true
and4-fourth a b c d h = and-right {a = c} {b = d}
  (and-right {a = b} {b = c ∧ d} (and-right {a = a} {b = b ∧ (c ∧ d)} h))

or-split : ∀ {a b} → a ∨ b ≡ true → (a ≡ true) ⊎ (b ≡ true)
or-split {true} h = inj₁ refl
or-split {false} h = inj₂ h

or-left : ∀ {a b} → a ≡ true → a ∨ b ≡ true
or-left refl = refl

or-right : ∀ {a b} → b ≡ true → a ∨ b ≡ true
or-right {true} h = refl
or-right {false} h = h

not-true : ∀ {a} → not a ≡ true → a ≡ false
not-true {true} ()
not-true {false} h = refl

every : ∀ {A : Set} {n} → (A → Bool) → Vec A n → Bool
every p [] = true
every p (x ∷ xs) = p x ∧ every p xs

every-sound : ∀ {A : Set} {n} (p : A → Bool) (xs : Vec A n) →
  every p xs ≡ true → (i : Fin.Fin n) → p (lookup xs i) ≡ true
every-sound p (x ∷ xs) h Fin.zero = and-left h
every-sound p (x ∷ xs) h (Fin.suc i) = every-sound p xs (and-right h) i

allBits : (n : ℕ) → (Vec Bool n → Bool) → Bool
allBits zero p = p []
allBits (suc n) p = allBits n (λ xs → p (false ∷ xs)) ∧ allBits n (λ xs → p (true ∷ xs))

allBits-sound : ∀ {n} (p : Vec Bool n → Bool) → allBits n p ≡ true →
  (xs : Vec Bool n) → p xs ≡ true
allBits-sound p h [] = h
allBits-sound p h (false ∷ xs) = allBits-sound (λ ys → p (false ∷ ys)) (and-left h) xs
allBits-sound p h (true ∷ xs) = allBits-sound (λ ys → p (true ∷ ys)) (and-right h) xs

allBits-complete : ∀ {n} (p : Vec Bool n → Bool) →
  ((xs : Vec Bool n) → p xs ≡ true) → allBits n p ≡ true
allBits-complete {zero} p h = h []
allBits-complete {suc n} p h = both-true
  (allBits-complete (λ xs → p (false ∷ xs)) (λ xs → h (false ∷ xs)))
  (allBits-complete (λ xs → p (true ∷ xs)) (λ xs → h (true ∷ xs)))

anyBits : (n : ℕ) → (Vec Bool n → Bool) → Bool
anyBits zero p = p []
anyBits (suc n) p = anyBits n (λ xs → p (false ∷ xs)) ∨ anyBits n (λ xs → p (true ∷ xs))

anyBits-sound : ∀ {n} (p : Vec Bool n → Bool) → anyBits n p ≡ true →
  Σ (Vec Bool n) (λ xs → p xs ≡ true)
anyBits-sound {zero} p h = [] , h
anyBits-sound {suc n} p h with or-split h
... | inj₁ left with anyBits-sound (λ xs → p (false ∷ xs)) left
... | xs , proof = (false ∷ xs) , proof
anyBits-sound {suc n} p h | inj₂ right with anyBits-sound (λ xs → p (true ∷ xs)) right
... | xs , proof = (true ∷ xs) , proof

anyBits-complete : ∀ {n} (p : Vec Bool n → Bool) (xs : Vec Bool n) →
  p xs ≡ true → anyBits n p ≡ true
anyBits-complete p [] h = h
anyBits-complete p (false ∷ xs) h = or-left (anyBits-complete (λ ys → p (false ∷ ys)) xs h)
anyBits-complete p (true ∷ xs) h = or-right (anyBits-complete (λ ys → p (true ∷ ys)) xs h)

data Pauli : Set where
  I X Y Z : Pauli

weight : ∀ {n} → Vec Pauli n → ℕ
weight [] = zero
weight (I ∷ xs) = weight xs
weight (X ∷ xs) = suc (weight xs)
weight (Y ∷ xs) = suc (weight xs)
weight (Z ∷ xs) = suc (weight xs)

-- Enumerates each n-qubit Pauli string of weight at most the budget.
allWithin : (n budget : ℕ) → (Vec Pauli n → Bool) → Bool
allWithin zero t p = p []
allWithin (suc n) zero p = allWithin n zero (λ xs → p (I ∷ xs))
allWithin (suc n) (suc t) p =
  allWithin n (suc t) (λ xs → p (I ∷ xs)) ∧
  (allWithin n t (λ xs → p (X ∷ xs)) ∧
   (allWithin n t (λ xs → p (Y ∷ xs)) ∧ allWithin n t (λ xs → p (Z ∷ xs))))

allWithin-sound : ∀ {n t} (p : Vec Pauli n → Bool) → allWithin n t p ≡ true →
  (xs : Vec Pauli n) → weight xs ≤ t → p xs ≡ true
allWithin-sound {zero} p h [] bound = h
allWithin-sound {suc n} {zero} p h (I ∷ xs) bound =
  allWithin-sound (λ ys → p (I ∷ ys)) h xs bound
allWithin-sound {suc n} {zero} p h (X ∷ xs) ()
allWithin-sound {suc n} {zero} p h (Y ∷ xs) ()
allWithin-sound {suc n} {zero} p h (Z ∷ xs) ()
allWithin-sound {suc n} {suc t} p h (I ∷ xs) bound =
  allWithin-sound (λ ys → p (I ∷ ys)) (and-left h) xs bound
allWithin-sound {suc n} {suc t} p h (X ∷ xs) (s≤s bound) =
  allWithin-sound (λ ys → p (X ∷ ys))
    (and4-second (allWithin n (suc t) (λ ys → p (I ∷ ys))) (allWithin n t (λ ys → p (X ∷ ys)))
      (allWithin n t (λ ys → p (Y ∷ ys))) (allWithin n t (λ ys → p (Z ∷ ys))) h) xs bound
allWithin-sound {suc n} {suc t} p h (Y ∷ xs) (s≤s bound) =
  allWithin-sound (λ ys → p (Y ∷ ys))
    (and4-third (allWithin n (suc t) (λ ys → p (I ∷ ys))) (allWithin n t (λ ys → p (X ∷ ys)))
      (allWithin n t (λ ys → p (Y ∷ ys))) (allWithin n t (λ ys → p (Z ∷ ys))) h) xs bound
allWithin-sound {suc n} {suc t} p h (Z ∷ xs) (s≤s bound) =
  allWithin-sound (λ ys → p (Z ∷ ys))
    (and4-fourth (allWithin n (suc t) (λ ys → p (I ∷ ys))) (allWithin n t (λ ys → p (X ∷ ys)))
      (allWithin n t (λ ys → p (Y ∷ ys))) (allWithin n t (λ ys → p (Z ∷ ys))) h) xs bound
