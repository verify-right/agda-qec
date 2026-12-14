{-# OPTIONS --safe --without-K #-}
module Coding.LowWeight where

open import Coding.Binary using (Bool; true; false; _∧_)
open import Data.Bool.Base using (T)
open import Data.Nat.Base as N using (ℕ; _≤_; s≤s)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Unit.Base using (tt)

weight : ∀ {n} → Vec Bool n → ℕ
weight [] = 0
weight (false ∷ xs) = weight xs
weight (true ∷ xs) = N.suc (weight xs)

-- Branch on a bit. A one consumes one unit of the remaining budget.
all-small : ∀ n → ℕ → (Vec Bool n → Bool) → Bool
all-small N.zero k p = p []
all-small (N.suc n) N.zero p = all-small n 0 (λ xs → p (false ∷ xs))
all-small (N.suc n) (N.suc k) p =
  all-small n (N.suc k) (λ xs → p (false ∷ xs)) ∧ all-small n k (λ xs → p (true ∷ xs))

left : ∀ a b → T (a ∧ b) → T a
left true b _ = tt
left false b ()
right : ∀ a b → T (a ∧ b) → T b
right true b h = h
right false b ()

sound : ∀ n k p → T (all-small n k p) → ∀ xs → weight xs ≤ k → T (p xs)
sound N.zero k p any [] bound = any
sound (N.suc n) N.zero p any (false ∷ xs) bound = sound n 0 _ any xs bound
sound (N.suc n) N.zero p any (true ∷ xs) ()
sound (N.suc n) (N.suc k) p any (false ∷ xs) bound =
  sound n (N.suc k) (λ ys → p (false ∷ ys)) (left _ (all-small n k (λ ys → p (true ∷ ys))) any) xs bound
sound (N.suc n) (N.suc k) p any (true ∷ xs) (s≤s bound) =
  sound n k (λ ys → p (true ∷ ys)) (right (all-small n (N.suc k) (λ ys → p (false ∷ ys))) _ any) xs bound
