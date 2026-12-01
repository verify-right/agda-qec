{-# OPTIONS --safe --without-K #-}
module Coding.Correction where

open import Coding.Binary
open import Coding.Distance
open import Coding.LowWeight using (weight)
open import Coding.Logical using (span?)
open import Data.Bool.Base using (_∨_)
open import Data.Bool.Properties using (xor-same)
open import Data.Product.Base using (_×_; _,_)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup)
open import Data.Nat.Base as N using (ℕ; _≤_; _<_; _+_)
import Data.Nat.Properties as P
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; cong; trans; sym; subst)
import Algebra.Properties.CommutativeSemigroup P.+-commutativeSemigroup as Add
import Data.Fin.Base

difference : ∀ {n} → Vec Bool n → Vec Bool n → Vec Bool n
difference = V.zipWith _xor_
open import Data.Vec.Properties using (lookup-zipWith)

same-syndrome : ∀ {m n} (H : Matrix m n) (a b : Vec Bool n) →
  apply H (lookup a) ≐ apply H (lookup b) → Kernel H (lookup (difference a b))
same-syndrome {n = n} H a b eq i = trans
  (apply-cong H _ _ (λ j → lookup-zipWith _xor_ j a b) i)
  (trans (syndrome-add H (lookup a) (lookup b) i)
    (trans (cong (_xor apply H (lookup b) i) (eq i)) (xor-same (apply H (lookup b) i))))

bit-size : Bool → ℕ
bit-size true = 1
bit-size false = 0

head-weight : ∀ {n} b (v : Vec Bool n) → weight (b ∷ v) ≡ bit-size b + weight v
head-weight false v = refl
head-weight true v = refl

local-bound : ∀ a b c d → bit-size ((a xor c) ∨ (b xor d)) ≤ bit-size (a ∨ b) + bit-size (c ∨ d)
local-bound false false false false = N.z≤n
local-bound false false false true = N.s≤s N.z≤n
local-bound false false true false = N.s≤s N.z≤n
local-bound false false true true = N.s≤s N.z≤n
local-bound false true false false = N.s≤s N.z≤n
local-bound false true false true = N.z≤n
local-bound false true true false = N.s≤s N.z≤n
local-bound false true true true = N.s≤s N.z≤n
local-bound true false false false = N.s≤s N.z≤n
local-bound true false false true = N.s≤s N.z≤n
local-bound true false true false = N.z≤n
local-bound true false true true = N.s≤s N.z≤n
local-bound true true false false = N.s≤s N.z≤n
local-bound true true false true = N.s≤s N.z≤n
local-bound true true true false = N.s≤s N.z≤n
local-bound true true true true = N.z≤n

w : ∀ {n} → Vec Bool n → Vec Bool n → ℕ
w x z = weight (support x z)

triangle : ∀ {n} (x z y t : Vec Bool n) → w (difference x y) (difference z t) ≤ w x z + w y t
triangle [] [] [] [] = N.z≤n
triangle (a ∷ x) (b ∷ z) (c ∷ y) (d ∷ t)
  rewrite head-weight ((a xor c) ∨ (b xor d)) (support (difference x y) (difference z t))
        | head-weight (a ∨ b) (support x z) | head-weight (c ∨ d) (support y t) =
  subst ((bit-size ((a xor c) ∨ (b xor d)) + w (difference x y) (difference z t)) ≤_) (Add.interchange (bit-size (a ∨ b)) (bit-size (c ∨ d)) (w x z) (w y t))
    (P.+-mono-≤ (local-bound a b c d) (triangle x z y t))

module Checks {m k n} (X : Matrix m n) (Z : Matrix k n) where
  open CSS X Z using (Logical)
  correct-mod-stabilizers : ∀ d → (∀ x z → Logical x z → d ≤ w x z) →
    ∀ x z y t → apply Z (lookup x) ≐ apply Z (lookup y) →
    apply X (lookup z) ≐ apply X (lookup t) → w x z + w y t < d →
    RowSpan X (lookup (difference x y)) × RowSpan Z (lookup (difference z t))
  correct-mod-stabilizers d lower x z y t sx sz small = decide
    where
    dx = difference x y
    dz = difference z t
    impossible : (RowSpan X (lookup dx) × RowSpan Z (lookup dz) → Data.Empty.⊥) → Data.Empty.⊥
    impossible outside = P.<-irrefl refl (P.≤-<-trans (P.≤-trans (lower dx dz
      record { x-cycle = same-syndrome Z x y sx ; z-cycle = same-syndrome X z t sz ; nontrivial = outside })
      (triangle x z y t)) small)
    decide : RowSpan X (lookup dx) × RowSpan Z (lookup dz)
    decide with span? X (lookup dx) | span? Z (lookup dz)
    ... | yes a | yes b = a , b
    ... | no na | _ = ⊥-elim (impossible λ { (a , b) → na a })
    ... | yes _ | no nb = ⊥-elim (impossible λ { (a , b) → nb b })
