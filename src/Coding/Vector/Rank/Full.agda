{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Rank.Full where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s)
import Data.Nat.Properties as Nat
open import Data.Vec.Base using ([]; _∷_; replicate)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst)
open import Coding.Vector.CSS
open import Coding.Vector.Rank.Base as Rank

ones : (m : ℕ) → Bits m
ones m = replicate m true

ones-weight : (m : ℕ) → bitWeight (ones m) ≡ m
ones-weight zero = refl
ones-weight (suc m) = cong suc (ones-weight m)

weight≤length : ∀ {m} (s : Bits m) → bitWeight s ≤ m
weight≤length [] = z≤n
weight≤length (false ∷ s) = Nat.m≤n⇒m≤1+n (weight≤length s)
weight≤length (true ∷ s) = s≤s (weight≤length s)

candidate≤rows : ∀ {m n} (rows : Matrix m n) (s : Bits m) →
  (if independent rows s then bitWeight s else zero) ≤ m
candidate≤rows rows s with independent rows s
... | false = z≤n
... | true = weight≤length s

rank≤rows : ∀ {m n} (rows : Matrix m n) → rank rows ≤ m
rank≤rows {m} rows with maxBits-attains (λ s → if independent rows s then bitWeight s else zero)
... | s , eq = subst (_≤ m) eq (candidate≤rows rows s)

-- A single independence test certifies rank for full-row-rank matrices.
full-rank : ∀ {m n} (rows : Matrix m n) → independent rows (ones m) ≡ true → rank rows ≡ m
full-rank {m} rows independent-all = Nat.≤-antisym (rank≤rows rows)
  (subst (_≤ rank rows) (ones-weight m) (rank-upper rows (ones m) independent-all))
