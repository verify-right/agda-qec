{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Rank.DualIndependence where

open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_; not)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate using (false≠true)
open import Coding.Vector.PauliAlgebra using (dot-add)

-- A dual vector is orthogonal to each selected row in the suffix.
orthogonal : ∀ {m n} → Bits n → Matrix m n → Bits m → Bool
orthogonal dual [] [] = true
orthogonal dual (row ∷ rows) (false ∷ mask) = orthogonal dual rows mask
orthogonal dual (row ∷ rows) (true ∷ mask) = not (dot dual row) ∧ orthogonal dual rows mask

-- Each selected row has a vector detecting it and annihilating all later
-- selected rows. Only a triangular pairing matrix is needed.
dualCheck : ∀ {m n} → Matrix m n → Bits m → Matrix m n → Bool
dualCheck [] [] [] = true
dualCheck (row ∷ rows) (false ∷ mask) (dual ∷ duals) = dualCheck rows mask duals
dualCheck (row ∷ rows) (true ∷ mask) (dual ∷ duals) =
  (dot dual row ∧ orthogonal dual rows mask) ∧ dualCheck rows mask duals

dot-zero : ∀ {n} (dual : Bits n) → dot dual (zeros n) ≡ false
dot-zero [] = refl
dot-zero (false ∷ ds) = dot-zero ds
dot-zero (true ∷ ds) = dot-zero ds

-- The dot product of a dual vector with any supported combination of its
-- orthogonal rows is zero.
orthogonal-combination : ∀ {m n} (dual : Bits n) (rows : Matrix m n) (mask coeffs : Bits m) →
  orthogonal dual rows mask ≡ true → subset mask coeffs ≡ true →
  dot dual (lincomb rows coeffs) ≡ false
orthogonal-combination dual [] [] [] orth support = dot-zero dual
orthogonal-combination dual (row ∷ rows) (false ∷ mask) (false ∷ coeffs) orth support =
  orthogonal-combination dual rows mask coeffs orth (and-right support)
orthogonal-combination dual (row ∷ rows) (false ∷ mask) (true ∷ coeffs) orth ()
orthogonal-combination dual (row ∷ rows) (true ∷ mask) (false ∷ coeffs) orth support =
  orthogonal-combination dual rows mask coeffs (and-right orth) (and-right support)
orthogonal-combination dual (row ∷ rows) (true ∷ mask) (true ∷ coeffs) orth support =
  trans (dot-add dual row (lincomb rows coeffs))
    (trans (cong₂ _xor_ (not-true {a = dot dual row} (and-left {a = not (dot dual row)} {b = orthogonal dual rows mask} orth))
      (orthogonal-combination dual rows mask coeffs (and-right orth) (and-right support))) refl)

-- The first nonzero supported coefficient is detected by its own dual.
no-supported-zero : ∀ {m n} (rows : Matrix m n) (mask : Bits m) (duals : Matrix m n) →
  dualCheck rows mask duals ≡ true → (coeffs : Bits m) → subset mask coeffs ≡ true →
  nonzero coeffs ≡ true → vecEq (lincomb rows coeffs) (zeros n) ≡ true → ⊥
no-supported-zero [] [] [] cert [] support () zero-proof
no-supported-zero (row ∷ rows) (false ∷ mask) (dual ∷ duals) cert (false ∷ coeffs) support nz zero-proof =
  no-supported-zero rows mask duals cert coeffs (and-right support) nz zero-proof
no-supported-zero (row ∷ rows) (false ∷ mask) (dual ∷ duals) cert (true ∷ coeffs) () nz zero-proof
no-supported-zero (row ∷ rows) (true ∷ mask) (dual ∷ duals) cert (false ∷ coeffs) support nz zero-proof =
  no-supported-zero rows mask duals (and-right cert) coeffs (and-right support) nz zero-proof
no-supported-zero {n = n} (row ∷ rows) (true ∷ mask) (dual ∷ duals) cert (true ∷ coeffs) support nz zero-proof =
  let headCert = and-left {a = dot dual row ∧ orthogonal dual rows mask} {b = dualCheck rows mask duals} cert
      headOne = and-left {a = dot dual row} {b = orthogonal dual rows mask} headCert
      tailOrth = and-right {a = dot dual row} {b = orthogonal dual rows mask} headCert
      tailSupport = and-right support
      tailZero = orthogonal-combination dual rows mask coeffs tailOrth tailSupport
      dotOne = trans (dot-add dual row (lincomb rows coeffs))
        (trans (cong₂ _xor_ headOne tailZero) refl)
      dotZero = trans (cong (dot dual) (vecEq-sound (add row (lincomb rows coeffs)) (zeros n) zero-proof))
        (dot-zero dual)
  in false≠true (trans (sym dotZero) dotOne)

-- A polynomially checkable matrix of duals produces the original Boolean
-- independence proposition. The proof does not enumerate coefficient masks.
dual-independent : ∀ {m n} (rows : Matrix m n) (mask : Bits m) (duals : Matrix m n) →
  dualCheck rows mask duals ≡ true → independent rows mask ≡ true
dual-independent {n = n} rows mask duals cert = independent-complete rows mask go
  where
  go : (coeffs : Bits _) → subset mask coeffs ≡ true → nonzero coeffs ≡ true →
    vecEq (lincomb rows coeffs) (zeros n) ≡ false
  go coeffs support nz with vecEq (lincomb rows coeffs) (zeros n) in eq
  ... | false = refl
  ... | true = ⊥-elim (no-supported-zero rows mask duals cert coeffs support nz eq)
