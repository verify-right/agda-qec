{-# OPTIONS --safe --without-K #-}
-- Over GF(2), v ∉ row(H) iff some u ∈ ker H has u · v = 1.
-- The forward direction is transported from Coding.Vector.Separation.
module Coding.Separation where

open import Coding.Binary
open import Coding.Distance using (RowSpan; outside)
import Coding.Vector.CSS as V
import Coding.Vector.Separation as VS
open import Coding.Vector.Bridge using (word; bits; word-bits; matrix; dot-word; span-to)
open import Data.Vec.Base using (lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong)

module _ {m n} (H : Matrix m n) where
  private
    rows : V.Matrix m n
    rows = tabulate (λ i → bits (H i))
    entries : ∀ i j → matrix rows i j ≡ H i j
    entries i j = trans (cong (λ r → lookup r j) (lookup∘tabulate (λ i → bits (H i)) i))
      (word-bits (H i) j)

  Separator : Word n → Set
  Separator v = Σ (Word n) (λ u → Kernel H u × dot u v ≡ true)

  separate : ∀ v → (RowSpan H v → ⊥) → Separator v
  separate v out with V.inSpan rows (bits v) in member
  ... | true = ⊥-elim (out (s , λ j → trans
        (apply-congˡ (tr H) (tr (matrix rows)) (λ j i → sym (entries i j)) s j)
        (trans (eq j) (word-bits v j))))
    where
    spans = span-to rows (bits v) (V.span-sound rows (bits v) member)
    s = proj₁ spans
    eq = proj₂ spans
  ... | false with VS.separate rows (bits v) member
  ...   | w , orth , hit = word w , kernel , odd
    where
    kernel : Kernel H (word w)
    kernel i = trans (dot-comm (H i) (word w)) (trans
      (dot-cong (word w) (λ j → sym (entries i j)))
      (trans (sym (dot-word w (lookup rows i))) (orth i)))
    odd : dot (word w) v ≡ true
    odd = trans (dot-cong (word w) (λ j → sym (word-bits v j)))
      (trans (sym (dot-word w (bits v))) hit)

  -- Together with Coding.Distance.outside: a characterization of nonmembership.
  separated : ∀ v → Separator v → RowSpan H v → ⊥
  separated v (u , ker , odd) = outside H v u ker odd
