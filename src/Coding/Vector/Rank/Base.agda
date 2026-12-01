{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Rank.Base where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_)
import Data.Nat.Properties as Nat
open import Data.Vec.Base using ([]; _∷_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product using (Σ; _,_; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Coding.Vector.CSS

-- Every possible bit mask is bounded by the computed exhaustive maximum.
maxBits-upper : ∀ {n} (f : Bits n → ℕ) (xs : Bits n) → f xs ≤ maxBits n f
maxBits-upper f [] = Nat.≤-refl
maxBits-upper {suc n} f (false ∷ xs) =
  Nat.m≤n⇒m≤n⊔o (maxBits n (λ ys → f (true ∷ ys)))
    (maxBits-upper (λ ys → f (false ∷ ys)) xs)
maxBits-upper {suc n} f (true ∷ xs) =
  Nat.m≤n⇒m≤o⊔n (maxBits n (λ ys → f (false ∷ ys)))
    (maxBits-upper (λ ys → f (true ∷ ys)) xs)

-- The maximum is attained by an actual selection mask.
maxBits-attains : ∀ {n} (f : Bits n → ℕ) → Σ (Bits n) (λ xs → f xs ≡ maxBits n f)
maxBits-attains {zero} f = [] , refl
maxBits-attains {suc n} f with Nat.≤-total (maxBits n (λ xs → f (false ∷ xs))) (maxBits n (λ xs → f (true ∷ xs)))
... | inj₁ left≤right with maxBits-attains (λ xs → f (true ∷ xs))
... | xs , h = (true ∷ xs) , trans h (sym (Nat.m≤n⇒m⊔n≡n left≤right))
maxBits-attains {suc n} f | inj₂ right≤left with maxBits-attains (λ xs → f (false ∷ xs))
... | xs , h = (false ∷ xs) , trans h (sym (Nat.m≥n⇒m⊔n≡m right≤left))

rank-upper : ∀ {m n} (rows : Matrix m n) (selected : Bits m) →
  independent rows selected ≡ true → bitWeight selected ≤ rank rows
rank-upper rows selected h with maxBits-upper (λ chosen → if independent rows chosen then bitWeight chosen else zero) selected
... | bound rewrite h = bound

-- A positive computed rank is achieved by a genuinely independent subset.
rank-positive-attained : ∀ {m n} (rows : Matrix m n) (r : ℕ) → rank rows ≡ suc r →
  Σ (Bits m) (λ selected → (independent rows selected ≡ true) × (bitWeight selected ≡ suc r))
rank-positive-attained rows r h with maxBits-attains (λ selected → if independent rows selected then bitWeight selected else zero)
... | selected , attained with independent rows selected in isIndependent
... | false with trans attained h
... | ()
rank-positive-attained rows r h | selected , attained | true = selected , (isIndependent , trans attained h)
