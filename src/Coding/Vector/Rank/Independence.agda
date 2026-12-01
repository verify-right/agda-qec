{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Rank.Independence where

open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Coding.Vector.CSS
open import Coding.Vector.Finite
open import Coding.Vector.Certificate using (false≠true; vecEq-complete)
open import Coding.Vector.LinearAlgebra using (lincomb-add; add-self; add-zero-equal)

nonzero-false-zero : ∀ {m} (x : Bits m) → nonzero x ≡ false → x ≡ zeros m
nonzero-false-zero [] h = refl
nonzero-false-zero (false ∷ xs) h = cong (false ∷_) (nonzero-false-zero xs h)
nonzero-false-zero (true ∷ xs) ()

subset-add : ∀ {m} (mask x y : Bits m) →
  subset mask x ≡ true → subset mask y ≡ true → subset mask (add x y) ≡ true
subset-add [] [] [] hx hy = refl
subset-add (false ∷ ms) (false ∷ xs) (false ∷ ys) hx hy = subset-add ms xs ys hx hy
subset-add (false ∷ ms) (false ∷ xs) (true ∷ ys) hx ()
subset-add (false ∷ ms) (true ∷ xs) ys () hy
subset-add (true ∷ ms) (false ∷ xs) (false ∷ ys) hx hy = subset-add ms xs ys hx hy
subset-add (true ∷ ms) (false ∷ xs) (true ∷ ys) hx hy = subset-add ms xs ys hx hy
subset-add (true ∷ ms) (true ∷ xs) (false ∷ ys) hx hy = subset-add ms xs ys hx hy
subset-add (true ∷ ms) (true ∷ xs) (true ∷ ys) hx hy = subset-add ms xs ys hx hy

-- A selected independent family has injective row-combination coefficients.
independent-combinations-injective : ∀ {m n} (rows : Matrix m n) (mask : Bits m) →
  independent rows mask ≡ true → (x y : Bits m) →
  subset mask x ≡ true → subset mask y ≡ true → lincomb rows x ≡ lincomb rows y → x ≡ y
independent-combinations-injective {n = n} rows mask independent-mask x y hx hy same
  with nonzero (add x y) in nz
... | false = add-zero-equal x y (nonzero-false-zero (add x y) nz)
... | true =
  let v = add x y
      zero-combination = trans (lincomb-add rows x y)
        (trans (cong (add (lincomb rows x)) (sym same)) (add-self (lincomb rows x)))
      absent = independent-sound rows mask independent-mask v (subset-add mask x y hx hy) nz
      present = vecEq-complete (lincomb rows v) (zeros n) zero-combination
  in ⊥-elim (false≠true (trans (sym absent) present))
