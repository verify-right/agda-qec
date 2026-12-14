{-# OPTIONS --safe --without-K #-}
-- Logical dimension of the hypergraph-product CSS code.
module Coding.HypergraphProduct.Dimension where

open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_)
open import Data.Fin.Base as Fin using (Fin; splitAt; _↑ˡ_; _↑ʳ_; combine; remQuot)
open import Data.Fin.Properties using (_≟_; splitAt-↑ˡ; splitAt-↑ʳ)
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

open import LinearAlgebra.TensorKernelNullity iso₂ inverse₂ nontrivial₂ using (stack; I-∙; ∙-Iᵀ; I-sym)
open import LinearAlgebra.TensorKernel iso₂ inverse₂ nontrivial₂ using (_≈_; ≈-trans; ∙-congˡ)
open import LinearAlgebra.RankTranspose iso₂ inverse₂ nontrivial₂ using (dot-sym)
open import LinearAlgebra.ImageCount iso₂ inverse₂ nontrivial₂ using (_∙_)
import Matrix.Kronecker (CommutativeRing.commutativeSemiring 𝔽₂) as KR
open import LinearAlgebra.HypergraphDimension iso₂ inverse₂ nontrivial₂ using (∂₁; ∂₂; ∂₁ᵀ; hypergraph-dimension)
open CommutativeRing 𝔽₂ using () renaming (_*_ to _⋆_)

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

------------------------------------------------------------------------
-- Sums over Fin (a + b)

open CommutativeRing 𝔽₂ using (+-identityˡ; +-assoc; +-comm) renaming (_+_ to _⊕_; 0# to 𝟎)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid 𝔽₂) using (sum)

sum-split : ∀ a b (f : Fin (a + b) → Fin 2) →
  sum {a + b} f ≡ sum {a} (λ j → f (j ↑ˡ b)) ⊕ sum {b} (λ j → f (a ↑ʳ j))
sum-split zero b f = sym (+-identityˡ (sum {b} (λ j → f (zero ↑ʳ j))))
sum-split (suc a) b f = trans (cong (f Fin.zero ⊕_) (sum-split a b (λ j → f (Fin.suc j))))
  (sym (+-assoc (f Fin.zero) (sum {a} (λ j → f (Fin.suc (j ↑ˡ b)))) (sum {b} (λ j → f (Fin.suc (a ↑ʳ j))))))

module _ {m n p q} (A : B.Matrix m n) (Bm : B.Matrix p q) where
  open HP.Product A Bm
  private
    Ag′ = Ag A Bm
    Bg′ = Bg A Bm
    H₁′ : G.Matrix (p * m) (q * m)
    H₁′ = ((Bg′ KR.ᵀ) KR.ᵀ) KR.⊗ KR.I {m}
    H₂′ : G.Matrix (q * n) (q * m)
    H₂′ = KR.I {q} KR.⊗ (Ag′ KR.ᵀ)

    -- mulVec of ∂₁ splits over the two blocks of edges.
    mul-split : ∀ e r → KV.mulVec (∂₁ Ag′ Bg′) (edge A Bm e) r
      ≡ G.dot (λ j → H₁′ j r) (KV.vec {m} {p} (λ i j → bit (proj₂ e i j)))
        ⊕ G.dot (λ j → H₂′ j r) (KV.vec {n} {q} (λ k l → bit (proj₁ e k l)))
    mul-split (u , v) r = trans
      (sum-split (p * m) (q * n) (λ y → ∂₁ᵀ Ag′ Bg′ y r ⋆ edge A Bm (u , v) y))
      (cong₂ _⊕_ (sum-cong-≋ {p * m} (λ j → cong₂ _⋆_
                    (cong (λ s → [_,_]′ H₁′ H₂′ s r) (splitAt-↑ˡ (p * m) j (q * n)))
                    (cong (λ s → [_,_]′ (KV.vec {m} {p} (λ i j → bit (v i j))) (KV.vec {n} {q} (λ k l → bit (u k l))) s)
                          (splitAt-↑ˡ (p * m) j (q * n)))))
                 (sum-cong-≋ {q * n} (λ j → cong₂ _⋆_
                    (cong (λ s → [_,_]′ H₁′ H₂′ s r) (splitAt-↑ʳ (p * m) (q * n) j))
                    (cong (λ s → [_,_]′ (KV.vec {m} {p} (λ i j → bit (v i j))) (KV.vec {n} {q} (λ k l → bit (u k l))) s)
                          (splitAt-↑ʳ (p * m) (q * n) j)))))

    -- Entries of the transposed Kronecker blocks.
    T₁ : ∀ r j → H₁′ j r ≡ ((Bg′ KR.ᵀ) KR.⊗ KR.I {m}) r j
    T₁ r j = trans (KR.⊗-cong {A = (Bg′ KR.ᵀ) KR.ᵀ} {A′ = (Bg′ KR.ᵀ) KR.ᵀ} {B = KR.I {m}} {B′ = KR.I {m} KR.ᵀ}
                      (λ _ _ → refl) (λ a b → sym (I-sym m a b)) j r)
                   (sym (KR.transpose (Bg′ KR.ᵀ) (KR.I {m}) j r))

    T₂ : ∀ r j → H₂′ j r ≡ (KR.I {q} KR.⊗ Ag′) r j
    T₂ r j = trans (KR.⊗-cong {A = KR.I {q}} {A′ = KR.I {q} KR.ᵀ} {B = Ag′ KR.ᵀ} {B′ = Ag′ KR.ᵀ}
                      (λ a b → sym (I-sym q a b)) (λ _ _ → refl) j r)
                   (sym (KR.transpose (KR.I {q}) Ag′ j r))

  agree₁ : ∀ e → vertexVec A Bm (boundary₁ e) KV.≐ KV.mulVec (∂₁ Ag′ Bg′) (edge A Bm e)
  agree₁ (u , v) = KV.by-pairs-vec {q} {m} body
    where
    Ug : G.Matrix n q
    Ug k l = bit (u k l)
    Vg : G.Matrix m p
    Vg i j = bit (v i j)

    body : ∀ j i → vertexVec A Bm (boundary₁ (u , v)) (combine j i)
                 ≡ KV.mulVec (∂₁ Ag′ Bg′) (edge A Bm (u , v)) (combine j i)
    body j i = trans (KV.vec-entry {m} {q} (λ i j → bit (boundary₁ (u , v) i j)) i j)
      (trans (bit-xor (B.dot (A i) (B.tr u j)) (B.dot (B.tr Bm j) (v i)))
      (trans (+-comm (bit (B.dot (A i) (B.tr u j))) (bit (B.dot (B.tr Bm j) (v i))))
      (sym (trans (mul-split (u , v) (combine j i)) (cong₂ _⊕_ Vterm Uterm)))))
      where
      r = combine j i
      Uterm : G.dot (λ j′ → H₂′ j′ r) (KV.vec {n} {q} Ug) ≡ bit (B.dot (A i) (B.tr u j))
      Uterm = trans (sum-cong-≋ {q * n} (λ j′ → cong (_⋆ _) (T₂ r j′)))
        (trans (KV.kronecker-mulVec-vec Ag′ Ug (KR.I {q}) r)
        (trans (KV.vec-entry {m} {q} (Ag′ KR.· Ug KR.· (KR.I {q} KR.ᵀ)) i j)
        (trans (∙-Iᵀ (Ag′ ∙ Ug) i j) (sym (bit-dot′ (A i) (B.tr u j))))))
      Vterm : G.dot (λ j′ → H₁′ j′ r) (KV.vec {m} {p} Vg) ≡ bit (B.dot (B.tr Bm j) (v i))
      Vterm = trans (sum-cong-≋ {p * m} (λ j′ → cong (_⋆ _) (T₁ r j′)))
        (trans (KV.kronecker-mulVec-vec (KR.I {m}) Vg (Bg′ KR.ᵀ) r)
        (trans (KV.vec-entry {m} {q} (KR.I {m} KR.· Vg KR.· ((Bg′ KR.ᵀ) KR.ᵀ)) i j)
        (trans (∙-congˡ ((Bg′ KR.ᵀ) KR.ᵀ) (I-∙ Vg) i j)
               (trans (dot-sym (λ l → Vg i l) (λ l → Bg′ l j)) (sym (bit-dot′ (B.tr Bm j) (v i)))))))
