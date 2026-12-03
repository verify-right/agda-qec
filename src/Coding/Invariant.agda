{-# OPTIONS --safe --without-K #-}
-- A code ker H that is invariant under an operator A is invariant under
-- every polynomial p(A), with p(A) computed by Fourier.Diagonal.apply.
module Coding.Invariant where

open import Coding.Binary
open import Data.Bool.Properties using (xor-same)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Fourier.Diagonal R using (Op) renaming (apply to poly)

-- The zero word is a codeword: dot a 0 = dot a (0 + 0) = dot a 0 xor dot a 0 = 0.
zero-codeword : ∀ {m n} (H : Matrix m n) → Kernel H zero
zero-codeword H i = E.trans (dot-cong (H i) {zero} {zero ⊞ zero} (λ _ → E.refl))
  (E.trans (dot-add (H i) zero zero) (xor-same (dot (H i) zero)))

module _ {m n} (H : Matrix m n) (A : Op n) (closed : ∀ f → Kernel H f → Kernel H (A f)) where

  -- p(A) f = c f + q(A)(A f) for p = c + Xq; both summands are codewords.
  polynomial-closed : ∀ {k} (p : Vec Bool k) f → Kernel H f → Kernel H (poly p A f)
  polynomial-closed [] f ker = zero-codeword H
  polynomial-closed (c ∷ cs) f ker i =
    E.trans (syndrome-add H (λ j → c ∧ f j) (poly cs A (A f)) i)
      (E.cong₂ _xor_ (scaled c i) (polynomial-closed cs (A f) (closed f ker) i))
    where
    scaled : ∀ c → Kernel H (λ j → c ∧ f j)
    scaled false = zero-codeword H
    scaled true = ker
