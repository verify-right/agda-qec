{-# OPTIONS --safe --without-K #-}
-- Logical dimension of the hypergraph-product CSS code.
module Coding.HypergraphProduct.Dimension where

open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_)
open import Data.Fin.Base as Fin using (Fin; splitAt; _↑ˡ_; _↑ʳ_; combine; remQuot)
open import Data.Fin.Properties using (_≟_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Vec.Base using (tabulate; lookup)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)

import Coding.Binary as B
import Coding.HypergraphProduct as HP
import Coding.Vector.CSS as V
import Coding.Vector.Bridge as Bridge
open import Coding.Vector.Rank.Generic
  using (𝔽₂; inverse₂; nontrivial₂; bit; bit-xor; bit-and; bit-dot; module G)
import Matrix.KroneckerVec (CommutativeRing.commutativeSemiring 𝔽₂) as KV

private
  iso₂ = CommutativeRing.isCommutativeRing 𝔽₂

open import LinearAlgebra.TensorKernelNullity iso₂ inverse₂ nontrivial₂ using (stack; I-∙; ∙-Iᵀ)
open import LinearAlgebra.TensorKernel iso₂ inverse₂ nontrivial₂ using (_≈_; ≈-trans; ∙-congˡ)
open import LinearAlgebra.RankTranspose iso₂ inverse₂ nontrivial₂ using (dot-sym)
open import LinearAlgebra.ImageCount iso₂ inverse₂ nontrivial₂ using (_∙_)
import Matrix.Kronecker (CommutativeRing.commutativeSemiring 𝔽₂) as KR
open import LinearAlgebra.HypergraphDimension iso₂ inverse₂ nontrivial₂ using (∂₁; ∂₂; ∂₁ᵀ; hypergraph-dimension)

import Algebra.FiniteSums B.R as S
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid 𝔽₂) using (sum-cong-≋)

-- The Boolean dot product of `Coding.Binary` is the 𝔽₂ dot product.
dot-cong₂ : ∀ {n} {a a′ b b′ : B.Word n} → a B.≐ a′ → b B.≐ b′ → B.dot a b ≡ B.dot a′ b′
dot-cong₂ {n} ea eb = S.sum-cong n _ _ (λ i → cong₂ _∧_ (ea i) (eb i))

bit-dot′ : ∀ {n} (a b : B.Word n) → bit (B.dot a b) ≡ G.dot (λ j → bit (a j)) (λ j → bit (b j))
bit-dot′ {n} a b = trans
  (cong bit (trans (dot-cong₂ (λ i → sym (Bridge.word-bits a i)) (λ i → sym (Bridge.word-bits b i)))
                   (sym (Bridge.dot-word (Bridge.bits a) (Bridge.bits b)))))
  (trans (bit-dot (Bridge.bits a) (Bridge.bits b))
    (sum-cong-≋ {n} (λ j → cong₂ _⋆_ (cong bit (lookup∘tabulate a j)) (cong bit (lookup∘tabulate b j)))))
  where open CommutativeRing 𝔽₂ using () renaming (_*_ to _⋆_)

-- vec respects entrywise equality.
vec-cong : ∀ {a b} {X Y : G.Matrix a b} → X ≈ Y → KV.vec X KV.≐ KV.vec Y
vec-cong {a} {b} e y = e (proj₂ (remQuot {b} a y)) (proj₁ (remQuot {b} a y))

module _ {m n p q} (A : B.Matrix m n) (Bm : B.Matrix p q) where
  open HP.Product A Bm

  Ag : G.Matrix m n
  Ag i j = bit (A i j)

  Bg : G.Matrix p q
  Bg i j = bit (Bm i j)

  -- Flattenings (columns first, as in `Matrix.KroneckerVec.vec`).
  face : Faces → KV.Vector (p * n)
  face c = KV.vec {n} {p} (λ i j → bit (c i j))

  edge : Edges → KV.Vector (p * m + q * n)
  edge (u , v) y = [_,_]′ (KV.vec {m} {p} (λ i j → bit (v i j))) (KV.vec {n} {q} (λ k l → bit (u k l))) (splitAt (p * m) y)

  vertexVec : vertex → KV.Vector (q * m)
  vertexVec w = KV.vec {m} {q} (λ i j → bit (w i j))

  -- ∂₂ of `Coding.HypergraphProduct` is the matrix `∂₂ Ag Bg`.
  agree₂ : ∀ c y → edge (boundary₂ c) y ≡ KV.mulVec (∂₂ Ag Bg) (face c) y
  agree₂ c y = go (splitAt (p * m) y)
    where
    Cg : G.Matrix n p
    Cg i j = bit (c i j)

    -- Entries of the two components.
    F1 : (Ag ∙ Cg) ≈ (λ i j → bit (B.apply A (B.tr c j) i))
    F1 i j = sym (bit-dot′ (A i) (B.tr c j))

    F2 : (Cg ∙ Bg) ≈ (λ k l → bit (B.apply (B.tr Bm) (c k) l))
    F2 k l = trans (dot-sym (λ j → Cg k j) (λ j → Bg j l)) (sym (bit-dot′ (B.tr Bm l) (c k)))

    go : ∀ s → [_,_]′ (KV.vec {m} {p} (λ i j → bit (B.apply A (B.tr c j) i))) (KV.vec {n} {q} (λ k l → bit (B.apply (B.tr Bm) (c k) l))) s
               ≡ G.dot ([_,_]′ (KR.I {p} KR.⊗ Ag) ((Bg KR.ᵀ) KR.⊗ KR.I {n}) s) (face c)
    go (inj₁ j) = sym (trans (KV.kronecker-mulVec-vec Ag Cg (KR.I {p}) j)
      (vec-cong (≈-trans (∙-Iᵀ (Ag ∙ Cg)) F1) j))
    go (inj₂ j) = sym (trans (KV.kronecker-mulVec-vec (KR.I {n}) Cg (Bg KR.ᵀ) j)
      (vec-cong (≈-trans (∙-congˡ ((Bg KR.ᵀ) KR.ᵀ) (I-∙ Cg)) F2) j))
