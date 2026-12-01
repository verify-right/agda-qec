{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Rank.SelectedBits where

open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Coding.Vector.CSS

-- Expand a bit vector into precisely the selected positions of a mask.
expand : ∀ {m} (mask : Bits m) → Bits (bitWeight mask) → Bits m
expand [] [] = []
expand (false ∷ mask) xs = false ∷ expand mask xs
expand (true ∷ mask) (x ∷ xs) = x ∷ expand mask xs

compress : ∀ {m} (mask : Bits m) → Bits m → Bits (bitWeight mask)
compress [] [] = []
compress (false ∷ mask) (x ∷ xs) = compress mask xs
compress (true ∷ mask) (x ∷ xs) = x ∷ compress mask xs

compress-expand : ∀ {m} (mask : Bits m) (xs : Bits (bitWeight mask)) →
  compress mask (expand mask xs) ≡ xs
compress-expand [] [] = refl
compress-expand (false ∷ mask) xs = compress-expand mask xs
compress-expand (true ∷ mask) (x ∷ xs) = cong (x ∷_) (compress-expand mask xs)

expand-injective : ∀ {m} (mask : Bits m) {xs ys : Bits (bitWeight mask)} →
  expand mask xs ≡ expand mask ys → xs ≡ ys
expand-injective mask {xs} {ys} eq = trans (sym (compress-expand mask xs))
  (trans (cong (compress mask) eq) (compress-expand mask ys))

expand-supported : ∀ {m} (mask : Bits m) (xs : Bits (bitWeight mask)) →
  subset mask (expand mask xs) ≡ true
expand-supported [] [] = refl
expand-supported (false ∷ mask) xs = expand-supported mask xs
expand-supported (true ∷ mask) (false ∷ xs) = expand-supported mask xs
expand-supported (true ∷ mask) (true ∷ xs) = expand-supported mask xs
