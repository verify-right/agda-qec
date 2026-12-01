{-# OPTIONS --safe --without-K #-}
module Coding.HypergraphProduct where

open import Coding.Binary
open import Data.Product.Base using (_×_; _,_)
open import Data.Bool.Properties using (xor-same)
open import Relation.Binary.PropositionalEquality as E using (_≡_; trans; cong)

-- Product of two binary checks, with variables indexed by pairs.
-- The two middle blocks are variable-variable and check-check.
module Product {m n p q} (A : Matrix m n) (B : Matrix p q) where
  Faces = Matrix n p
  Edges = Matrix n q × Matrix m p
  vertex = Matrix m q

  boundary₂ : Faces → Edges
  boundary₂ c = (λ i → apply (tr B) (c i)) , (λ i j → apply A (tr c j) i)

  boundary₁ : Edges → vertex
  boundary₁ (u , v) i j = dot (A i) (tr u j) xor dot (tr B j) (v i)

  chain : ∀ c i j → boundary₁ (boundary₂ c) i j ≡ false
  chain c i j = trans (cong (_xor right) reorder) (xor-same right)
    where
    right = dot (tr B j) (λ t → dot (A i) (tr c t))
    reorder = trans (dot-cong (A i) (λ k → dot-comm (tr B j) (c k)))
      (trans (adjoint c (A i) (tr B j)) (trans (dot-comm (apply (tr c) (A i)) (tr B j))
        (dot-cong (tr B j) (λ k → dot-comm (tr c k) (A i)))))
