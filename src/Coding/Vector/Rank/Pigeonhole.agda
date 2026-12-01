{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Rank.Pigeonhole where

open import Data.Nat.Base using (ℕ; _^_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as Nat
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as Fin
import Data.Vec.Recursive as RV
import Data.Vec.Recursive.Properties as RVP
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong)
open import Function.Bundles using (_↔_; Inverse)
open import Function.Properties.Inverse using (↔-trans)
open import Coding.Vector.CSS using (Bits)

-- The library supplies finite enumeration as an actual bijection, without
-- function extensionality or enumeration assumptions.
bits↔fin : (n : ℕ) → Fin (2 ^ n) ↔ Bits n
bits↔fin n = ↔-trans (RV.Fin[m^n]↔Fin[m]^n 2 n)
  (↔-trans (RV.lift↔ n Fin.2↔Bool) (RVP.↔Vec n))

toBits : (n : ℕ) → Fin (2 ^ n) → Bits n
toBits n = Inverse.to (bits↔fin n)

toIndex : (n : ℕ) → Bits n → Fin (2 ^ n)
toIndex n = Inverse.from (bits↔fin n)

toBits-toIndex : (n : ℕ) (v : Bits n) → toBits n (toIndex n v) ≡ v
toBits-toIndex n = Inverse.strictlyInverseˡ (bits↔fin n)

toIndex-toBits : (n : ℕ) (i : Fin (2 ^ n)) → toIndex n (toBits n i) ≡ i
toIndex-toBits n = Inverse.strictlyInverseʳ (bits↔fin n)

-- No injective map from longer binary vectors to shorter ones exists.
bits-injection-bound : ∀ {k r} (f : Bits k → Bits r) →
  (∀ {x y} → f x ≡ f y → x ≡ y) → k ≤ r
bits-injection-bound {k} {r} f injective with k Nat.≤? r
... | yes bound = bound
... | no not≤ = ⊥-elim (Nat.≤⇒≯ size≤ (Nat.^-monoʳ-< 2 (s≤s (s≤s z≤n)) (Nat.≰⇒> not≤)))
  where
  indexMap : Fin (2 ^ k) → Fin (2 ^ r)
  indexMap i = toIndex r (f (toBits k i))

  index-injective : ∀ {i j} → indexMap i ≡ indexMap j → i ≡ j
  index-injective {i} {j} h = trans (sym (toIndex-toBits k i))
    (trans (cong (toIndex k) (injective
      (trans (sym (toBits-toIndex r (f (toBits k i))))
        (trans (cong (toBits r) h) (toBits-toIndex r (f (toBits k j)))))))
      (toIndex-toBits k j))

  size≤ : 2 ^ k ≤ 2 ^ r
  size≤ = Fin.injective⇒≤ index-injective
