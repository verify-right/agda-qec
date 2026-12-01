{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Coding.SpectralCheck (R : CommutativeRing 0ℓ 0ℓ) where

open CommutativeRing R
open import Fourier.Enumeration
open import Fourier.Characters R using (order)
open import Fourier.Pairing R
open import Fourier.Algebra R
open import Fourier.Duality R using (Linear; matrix-linear)
open import Fourier.Inversion R using (transform)
import Algebra.FiniteSums R as S
import Fourier.Convolution R as C

module Checks {n} (D G : Group n) (B : Bicharacter D G) (a b : Split.A D G B) where
  open Table D G B
  open Split D G B
  syndrome : A → A → A
  syndrome p q = (a ⋆ p) ⊞ (b ⋆ q)
  F = transform K
  at-frequency : ∀ p q i → F (syndrome p q) i ≈ F a i * F p i + F b i * F q i
  at-frequency p q i = trans (Linear.adds (matrix-linear K) (a ⋆ p) (b ⋆ q) i)
    (+-cong (diagonalizes a p i) (diagonalizes b q i))
  kernel⇒frequency : ∀ p q → syndrome p q ∼ O → ∀ i → F a i * F p i + F b i * F q i ≈ 0#
  kernel⇒frequency p q zero i = trans (sym (at-frequency p q i))
    (trans (Linear.respects (matrix-linear K) _ O zero i)
      (trans (S.sum-cong n _ _ (λ j → zeroʳ (K i j))) (S.sum-zero n)))
  module Fourier (cs : Columns) (rs : Rows) (u : Carrier) (unit : u * order n ≈ 1#) where
    open Iso cs rs u unit
    frequency⇒kernel : ∀ p q → (∀ i → F a i * F p i + F b i * F q i ≈ 0#) → syndrome p q ∼ O
    frequency⇒kernel p q zero = reflect _ O (λ i → trans (at-frequency p q i) (trans (zero i) (sym (forward-zero i))))

-- The trivial character exists over every coefficient ring.
module Augment {n} (G : Group n) where
  op = Group._∙_ G
  aug = S.sum n
  constant-row : ∀ f → transform (λ _ _ → 1#) f (Group.e G) ≈ aug f
  constant-row f = S.sum-cong n _ _ (λ j → *-identityˡ (f j))
  product : ∀ a f → aug (C.convolution op a f) ≈ aug a * aug f
  product a f = trans (sym (constant-row (C.convolution op a f)))
    (trans (C.convolution-hom op (λ _ _ → 1#) (λ _ _ _ → sym (*-identityˡ 1#)) a f (Group.e G))
      (*-cong (constant-row a) (constant-row f)))
