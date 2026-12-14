{-# OPTIONS --safe --without-K #-}
-- The flattened boundary matrices satisfy ∂₁∂₂ = 0, by `Product.chain`.
module Coding.HypergraphProduct.Commutation where

open import Data.Nat.Base using (_+_; _*_)
open import Data.Fin.Base using (Fin; remQuot)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; sym; cong)
open import Algebra.Bundles using (CommutativeRing)
import Coding.Binary as B
import Coding.HypergraphProduct as HP
open import Coding.Vector.Rank.Generic using (𝔽₂; bit)
import Matrix.KroneckerVec (CommutativeRing.commutativeSemiring 𝔽₂) as KV
open import Coding.HypergraphProduct.Dimension

private
  iso₂ = CommutativeRing.isCommutativeRing 𝔽₂
open import Coding.Vector.Rank.Generic using (inverse₂; nontrivial₂)
open import LinearAlgebra.HypergraphDimension iso₂ inverse₂ nontrivial₂ using (∂₁; ∂₂)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid 𝔽₂) using (sum-cong-≋)
open CommutativeRing 𝔽₂ using () renaming (_*_ to _⋆_; 0# to 𝟎)

module _ {m n p q} (A : B.Matrix m n) (Bm : B.Matrix p q) where
  commutes : (c : HP.Product.Faces A Bm) (r : Fin (q * m)) →
    KV.mulVec (∂₁ (Ag A Bm) (Bg A Bm)) (KV.mulVec (∂₂ (Ag A Bm) (Bg A Bm)) (face A Bm c)) r ≡ 𝟎
  commutes c r = trans (sum-cong-≋ {p * m + q * n}
      (λ y → cong (λ z → ∂₁ (Ag A Bm) (Bg A Bm) r y ⋆ z) (sym (agree₂ A Bm c y))))
    (trans (sym (agree₁ A Bm (HP.Product.boundary₂ A Bm c) r))
      (cong bit (HP.Product.chain A Bm c (proj₂ (remQuot {q} m r)) (proj₁ (remQuot {q} m r)))))
