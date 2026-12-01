{-# OPTIONS --safe --without-K #-}
module Sat.Resolution where

open import Data.Bool.Base using (Bool; true; false; _∨_; _∧_; not)
import Data.Bool.Properties as Bool
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
import Data.Fin.Properties as Fin
open import Data.List.Base using (List; []; _∷_; _++_; length)
import Data.List.Base as List
open import Data.Vec.Base using (lookup)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Coding.Vector.Finite using (or-split; or-left; or-right; and-left; and-right)
open import Coding.Vector.CSS using (Bits)
open import Coding.Vector.Certificate using (false≠true)

data Lit (n : ℕ) : Set where
  pos neg : Fin n → Lit n

Clause : ℕ → Set
Clause n = List (Lit n)

litEq : ∀ {n} → Lit n → Lit n → Bool
litEq (pos i) (pos j) with i Fin.≟ j
... | yes _ = true
... | no _ = false
litEq (neg i) (neg j) with i Fin.≟ j
... | yes _ = true
... | no _ = false
litEq (pos _) (neg _) = false
litEq (neg _) (pos _) = false

litEq-sound : ∀ {n} (x y : Lit n) → litEq x y ≡ true → x ≡ y
litEq-sound (pos i) (pos j) h with i Fin.≟ j
... | yes refl = refl
... | no _ = ⊥-elim (false≠true h)
litEq-sound (neg i) (neg j) h with i Fin.≟ j
... | yes refl = refl
... | no _ = ⊥-elim (false≠true h)
litEq-sound (pos i) (neg j) ()
litEq-sound (neg i) (pos j) ()

remove : ∀ {n} → Lit n → Clause n → Clause n
remove p [] = []
remove p (x ∷ xs) with litEq p x
... | true = remove p xs
... | false = x ∷ remove p xs

value : ∀ {n} → Bits n → Lit n → Bool
value a (pos i) = lookup a i
value a (neg i) = not (lookup a i)

clauseValue : ∀ {n} → Bits n → Clause n → Bool
clauseValue a [] = false
clauseValue a (x ∷ xs) = value a x ∨ clauseValue a xs

formulaValue : ∀ {n} → Bits n → List (Clause n) → Bool
formulaValue a [] = true
formulaValue a (c ∷ cs) = clauseValue a c ∧ formulaValue a cs

appendValue : ∀ {n} (a : Bits n) (xs ys : Clause n) →
  clauseValue a (xs ++ ys) ≡ clauseValue a xs ∨ clauseValue a ys
appendValue a [] ys = refl
appendValue a (x ∷ xs) ys rewrite appendValue a xs ys =
  sym (Bool.∨-assoc (value a x) (clauseValue a xs) (clauseValue a ys))

-- When a literal is false, removing it from a true clause leaves it true.
remove-false : ∀ {n} (a : Bits n) (p : Lit n) (xs : Clause n) →
  value a p ≡ false → clauseValue a xs ≡ true → clauseValue a (remove p xs) ≡ true
remove-false a p [] pv ()
remove-false a p (x ∷ xs) pv h with litEq p x in eq
... | true with litEq-sound p x eq
... | refl rewrite pv = remove-false a p xs pv h
remove-false a p (x ∷ xs) pv h | false with or-split {a = value a x} {b = clauseValue a xs} h
... | inj₁ hx = or-left hx
... | inj₂ hxs = or-right (remove-false a p xs pv hxs)

-- Resolution: keeping all non-pivot literals is sound even if a pivot is
-- absent, so no solver-provided side condition needs to be trusted.
resolvent : ∀ {n} → Fin n → Clause n → Clause n → Clause n
resolvent i left right = remove (pos i) left ++ remove (neg i) right

resolve-sound : ∀ {n} (a : Bits n) (i : Fin n) (left right : Clause n) →
  clauseValue a left ≡ true → clauseValue a right ≡ true →
  clauseValue a (resolvent i left right) ≡ true
resolve-sound a i left right hl hr with lookup a i in bit
... | false = trans (appendValue a (remove (pos i) left) (remove (neg i) right))
  (or-left {a = clauseValue a (remove (pos i) left)} {b = clauseValue a (remove (neg i) right)}
    (remove-false a (pos i) left bit hl))
... | true = trans (appendValue a (remove (pos i) left) (remove (neg i) right))
  (or-right {a = clauseValue a (remove (pos i) left)} {b = clauseValue a (remove (neg i) right)}
    (remove-false a (neg i) right (cong not bit) hr))

-- An indexed proof tree prevents references to nonexistent input clauses.
data Proof {n : ℕ} (axioms : List (Clause n)) : Set where
  input : Fin (length axioms) → Proof axioms
  resolve : Fin n → Proof axioms → Proof axioms → Proof axioms

derived : ∀ {n} {axioms : List (Clause n)} → Proof axioms → Clause n
derived {axioms = axioms} (input i) = List.lookup axioms i
derived (resolve i left right) = resolvent i (derived left) (derived right)

input-sound : ∀ {n} (a : Bits n) (axioms : List (Clause n)) (i : Fin (length axioms)) →
  formulaValue a axioms ≡ true → clauseValue a (List.lookup axioms i) ≡ true
input-sound a [] () h
input-sound a (c ∷ cs) zero h = and-left h
input-sound a (c ∷ cs) (suc i) h = input-sound a cs i (and-right h)

proof-sound : ∀ {n} (a : Bits n) {axioms : List (Clause n)} (p : Proof axioms) →
  formulaValue a axioms ≡ true → clauseValue a (derived p) ≡ true
proof-sound a {axioms} (input i) h = input-sound a axioms i h
proof-sound a (resolve i left right) h =
  resolve-sound a i (derived left) (derived right) (proof-sound a left h) (proof-sound a right h)

empty : ∀ {n} → Clause n → Bool
empty [] = true
empty (_ ∷ _) = false

empty-sound : ∀ {n} (c : Clause n) → empty c ≡ true → c ≡ []
empty-sound [] h = refl
empty-sound (_ ∷ _) ()

check : ∀ {n} {axioms : List (Clause n)} → Proof axioms → Bool
check p = empty (derived p)

open import Relation.Binary.PropositionalEquality using (subst)

unsat : ∀ {n} {axioms : List (Clause n)} (p : Proof axioms) → check p ≡ true →
  (a : Bits n) → formulaValue a axioms ≡ true → ⊥
unsat p checked a satisfied = false≠true
  (subst (λ c → clauseValue a c ≡ true) (empty-sound (derived p) checked) (proof-sound a p satisfied))
