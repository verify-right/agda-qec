{-# OPTIONS --safe --without-K #-}
module Coding.BB18Basis where

open import Coding.Binary
import Coding.BB18 as BB
open import Coding.Distance using (RowSpan)
open import LinearAlgebra.Binary.Kernel
open import LinearAlgebra.Binary.InformationSet
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (lookup; _∷_; [])
open import Data.Bool.Properties using (_≟_)
open import Data.Fin.Properties using (all?)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; trans; sym; cong)
import Data.Nat.Base as N

H : Matrix 9 18
H i j = bit (lookup (35339 ∷ 67094 ∷ 134181 ∷ 21080 ∷ 13488 ∷ 26920 ∷ 168129 ∷ 106882 ∷ 213316 ∷ []) i) (F.toℕ j)
K : Matrix 11 18
K i j = bit (lookup (238 ∷ 371 ∷ 581 ∷ 1133 ∷ 2165 ∷ 4137 ∷ 8218 ∷ 16436 ∷ 32827 ∷ 65598 ∷ 131133 ∷ []) i) (F.toℕ j)

packedK : Matrix 11 18
packedK i j = bit 0x2003d400f8803b100d0201a040a40875011b40245005cc00ee (F.toℕ i N.* 18 N.+ F.toℕ j)
kernel-mask : ∀ i j → K i j ≡ packedK i j
kernel-mask = from-yes (all? λ i → all? λ j → K i j ≟ packedK i j)
entries : ∀ i j → H i j ≡ BB.raw i j
entries = from-yes (all? λ i → all? λ j → H i j ≟ BB.raw i j)

module Solution = Solve H
eleven : Solution.nullity ≡ 11
eleven = refl
seven : pivots Solution.e ≡ 7
seven = refl
orth : Orthogonal H K
orth = from-yes (all? λ i → all? λ j → dot (H i) (K j) ≟ false)
identity-columns : ∀ i j → K i (position Solution.e j) ≡ delta j i
identity-columns = from-yes (all? λ i → all? λ j → K i (position Solution.e j) ≟ delta j i)
module Certificate = Basis.Check H K orth identity-columns

transfer : ∀ (M : Matrix 9 18) → (∀ i j → M i j ≡ BB.raw i j) →
  ∀ x → Kernel M x → RowSpan K x
transfer M same x ker = Certificate.spans x λ i → trans
  (apply-congˡ H M (λ i j → trans (entries i j) (sym (same i j))) x i) (ker i)
x-spans = transfer BB.X BB.x-entries
z-spans = transfer BB.Z BB.z-entries
