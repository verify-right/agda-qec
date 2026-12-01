{-# OPTIONS --safe --without-K #-}
module Coding.Distance where

open import Coding.Binary
open import Coding.LowWeight using (weight)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup)
open import Data.Nat.Base as N using (ℕ; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (_∨_)
open import Data.Empty using (⊥)
import Relation.Binary.PropositionalEquality as E
import Algebra.FiniteSums R as S

RowSpan : ∀ {m n} → Matrix m n → Word n → Set
RowSpan H v = Σ _ (λ s → apply (tr H) s ≐ v)

span-zero : ∀ {m n} (H : Matrix m n) v → v ≐ zero → RowSpan H v
span-zero {m} H v eq = zero , λ j → E.trans (S.sum-cong m _ _ (λ i → Law.zeroʳ (H i j)))
  (E.trans (S.sum-zero m) (E.sym (eq j)))

-- A kernel vector pairing to one is a constructive witness of nonmembership.
outside : ∀ {m n} (H : Matrix m n) v w → Kernel H w → dot w v E.≡ true → RowSpan H v → ⊥
outside {m} {n} H v w ker odd (s , eq) = bad (E.trans (E.sym odd)
  (E.trans (dot-cong w (λ j → E.sym (eq j))) (E.trans (adjoint (tr H) w s)
  (E.trans (S.sum-cong m _ _ (λ j → E.cong (_∧ s j) (ker j))) (S.sum-zero m)))))
  where bad : true E.≡ false → ⊥
        bad ()

support : ∀ {n} → Vec Bool n → Vec Bool n → Vec Bool n
support = V.zipWith _∨_
left≤ : ∀ {n} (x z : Vec Bool n) → weight x ≤ weight (support x z)
left≤ [] [] = z≤n
left≤ (true ∷ x) (b ∷ z) = s≤s (left≤ x z)
left≤ (false ∷ x) (true ∷ z) = NP.m≤n⇒m≤1+n (left≤ x z)
left≤ (false ∷ x) (false ∷ z) = left≤ x z
right≤ : ∀ {n} (x z : Vec Bool n) → weight z ≤ weight (support x z)
right≤ [] [] = z≤n
right≤ (false ∷ x) (false ∷ z) = right≤ x z
right≤ (true ∷ x) (false ∷ z) = NP.m≤n⇒m≤1+n (right≤ x z)
right≤ (true ∷ x) (true ∷ z) = s≤s (right≤ x z)
right≤ (false ∷ x) (true ∷ z) = s≤s (right≤ x z)

module CSS {m k n} (X : Matrix m n) (Z : Matrix k n) where
  record Logical (x z : Vec Bool n) : Set where
    field
      x-cycle : Kernel Z (lookup x)
      z-cycle : Kernel X (lookup z)
      nontrivial : RowSpan X (lookup x) × RowSpan Z (lookup z) → ⊥
  -- A short undetected component must be a stabilizer.
  lower : ∀ d →
    (∀ v → weight v ≤ d → Kernel Z (lookup v) → RowSpan X (lookup v)) →
    (∀ v → weight v ≤ d → Kernel X (lookup v) → RowSpan Z (lookup v)) →
    ∀ x z → Logical x z → N.suc d ≤ weight (support x z)
  lower d shortX shortZ x z l = NP.≰⇒> λ small → Logical.nontrivial l
    (shortX x (NP.≤-trans (left≤ x z) small) (Logical.x-cycle l) ,
     shortZ z (NP.≤-trans (right≤ x z) small) (Logical.z-cycle l))
  -- Special case: no nonzero short cycles at all.
  lower-nondegenerate : ∀ d →
    (∀ v → weight v ≤ d → Kernel Z (lookup v) → lookup v ≐ zero) →
    (∀ v → weight v ≤ d → Kernel X (lookup v) → lookup v ≐ zero) →
    ∀ x z → Logical x z → N.suc d ≤ weight (support x z)
  lower-nondegenerate d lowX lowZ = lower d
    (λ v b k → span-zero X _ (lowX v b k)) (λ v b k → span-zero Z _ (lowZ v b k))
