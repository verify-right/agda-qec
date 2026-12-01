{-# OPTIONS --safe --without-K #-}
module Coding.Logical where

open import Coding.Binary
open import Coding.LowWeight using (weight)
open import Coding.Distance
import LinearAlgebra.Binary.Affine as Affine
open import Data.Fin.Properties using (all?)
open import Data.Bool.Properties using (_≟_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Empty using (⊥)
open import Data.Nat.Base as N using (_≤_)
import Data.Nat.Properties as NP
open import Relation.Nullary.Decidable using (Dec; yes; no)

span? : ∀ {m n} (H : Matrix m n) v → Dec (RowSpan H v)
span? H = Affine.System.solve? (tr H)

module Checks {m k n} (X : Matrix m n) (Z : Matrix k n) where
  open CSS X Z public using (Logical; lower)
  logical? : ∀ x z → Dec (Logical x z)
  logical? x z with all? (λ i → apply Z (lookup x) i ≟ false)
  ... | no miss = no (λ l → miss (Logical.x-cycle l))
  ... | yes cx with all? (λ i → apply X (lookup z) i ≟ false)
  ...   | no miss = no (λ l → miss (Logical.z-cycle l))
  ...   | yes cz with span? X (lookup x) | span? Z (lookup z)
  ...     | yes sx | yes sz = no (λ l → Logical.nontrivial l (sx , sz))
  ...     | no nx | _ = yes record { x-cycle = cx ; z-cycle = cz ; nontrivial = λ p → nx (proj₁ p) }
  ...     | yes _ | no nz = yes record { x-cycle = cx ; z-cycle = cz ; nontrivial = λ p → nz (proj₂ p) }

  outside-weight : ∀ d →
    (∀ v → Kernel Z (lookup v) → (RowSpan X (lookup v) → ⊥) → d ≤ weight v) →
    (∀ v → Kernel X (lookup v) → (RowSpan Z (lookup v) → ⊥) → d ≤ weight v) →
    ∀ x z → Logical x z → d ≤ weight (support x z)
  outside-weight d bx bz x z l with span? X (lookup x)
  ... | no nx = NP.≤-trans (bx x (Logical.x-cycle l) nx) (left≤ x z)
  ... | yes sx = NP.≤-trans (bz z (Logical.z-cycle l) (λ sz → Logical.nontrivial l (sx , sz))) (right≤ x z)
