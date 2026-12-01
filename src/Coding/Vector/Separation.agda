{-# OPTIONS --safe --without-K #-}
module Coding.Vector.Separation where

open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_)
import Data.Bool.Properties as Bool
open import Data.Vec.Base using ([]; _∷_; lookup)
import Data.Fin.Base as Fin
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (Σ; _,_; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate using (false≠true)
open import Coding.Vector.PauliAlgebra using (dot-add)
import Coding.Binary as Bin
import Coding.Vector.Bridge as B
open import Coding.Vector.LinearAlgebra using (add-assoc; add-self; add-zero-left)

-- A dual vector that vanishes on all rows but detects v.
Orthogonal : ∀ {m n} → Matrix m n → Bits n → Set
Orthogonal rows w = (i : Fin.Fin _) → dot w (lookup rows i) ≡ false

Separator : ∀ {m n} → Matrix m n → Bits n → Set
Separator {n = n} rows v = Σ (Bits n) (λ w → Orthogonal rows w × (dot w v ≡ true))

-- Dot product laws, transported from Coding.Binary.
dot-comm : ∀ {n} (x y : Bits n) → dot x y ≡ dot y x
dot-comm x y = trans (B.dot-word x y)
  (trans (Bin.dot-comm (B.word x) (B.word y)) (sym (B.dot-word y x)))

dot-add-left : ∀ {n} (x y z : Bits n) → dot (add x y) z ≡ (dot x z xor dot y z)
dot-add-left x y z = trans (B.dot-word (add x y) z)
  (trans (Bin.dot-comm (B.word (add x y)) (B.word z))
  (trans (Bin.dot-cong (B.word z) (B.add x y))
  (trans (Bin.dot-add (B.word z) (B.word x) (B.word y))
  (cong₂ _xor_ (trans (Bin.dot-comm (B.word z) (B.word x)) (sym (B.dot-word x z)))
               (trans (Bin.dot-comm (B.word z) (B.word y)) (sym (B.dot-word y z)))))))

dot-zeros : ∀ {n} (x : Bits n) → dot (zeros n) x ≡ false
dot-zeros [] = refl
dot-zeros (x ∷ xs) = dot-zeros xs

-- A nonzero vector is detected by a standard basis vector.
nonzero-detected : ∀ {n} (v : Bits n) → vecEq (zeros n) v ≡ false →
  Σ (Bits n) (λ w → dot w v ≡ true)
nonzero-detected [] ()
nonzero-detected (false ∷ vs) h with nonzero-detected vs h
... | w , hw = (false ∷ w) , hw
nonzero-detected (true ∷ vs) h = (true ∷ zeros _) , cong (true xor_) (dot-zeros vs)

add-cancel : ∀ {n} (a b : Bits n) → add a (add a b) ≡ b
add-cancel a b = trans (sym (add-assoc a a b))
  (trans (cong (λ x → add x b) (add-self a)) (add-zero-left b))

outside-tail : ∀ {m n} (row : Bits n) (rows : Matrix m n) (v : Bits n) →
  inSpan (row ∷ rows) v ≡ false → inSpan rows v ≡ false
outside-tail row rows v outside with inSpan rows v in h
... | false = refl
... | true = ⊥-elim (false≠true (sym outside))

outside-shift : ∀ {m n} (row : Bits n) (rows : Matrix m n) (v : Bits n) →
  inSpan (row ∷ rows) v ≡ false → inSpan rows (add row v) ≡ false
outside-shift row rows v outside with inSpan rows (add row v) in h
... | false = refl
... | true with span-sound rows (add row v) h
... | cs , eq = ⊥-elim (false≠true (trans (sym outside)
  (span-complete (row ∷ rows) v (true ∷ cs)
    (trans (cong (add row) eq) (add-cancel row v)))))

xor-one : (a b : Bool) → a xor b ≡ true →
  ((a ≡ false) × (b ≡ true)) ⊎ ((a ≡ true) × (b ≡ false))
xor-one false false ()
xor-one false true h = inj₁ (refl , refl)
xor-one true false h = inj₂ (refl , refl)
xor-one true true ()

orthogonal-add : ∀ {m n} (rows : Matrix m n) (w u : Bits n) →
  Orthogonal rows w → Orthogonal rows u → Orthogonal rows (add w u)
orthogonal-add rows w u hw hu i = trans (dot-add-left w u (lookup rows i))
  (trans (cong₂ _xor_ (hw i) (hu i)) refl)

-- Constructive finite-field separation, without rank assumptions or postulates.
-- Its proof computes witnesses via finite span tests; no runtime bound is claimed.
separate : ∀ {m n} (rows : Matrix m n) (v : Bits n) →
  inSpan rows v ≡ false → Separator rows v
separate [] v outside with nonzero-detected v outside
... | w , hw = w , ((λ ()) , hw)
separate (row ∷ rows) v outside with separate rows v (outside-tail row rows v outside)
... | w , (w-orth , w-v) with dot w row in w-row
... | false = w , ((λ { Fin.zero → w-row ; (Fin.suc i) → w-orth i }) , w-v)
... | true with separate rows (add row v) (outside-shift row rows v outside)
... | u , (u-orth , u-shift) with xor-one (dot u row) (dot u v)
  (trans (sym (dot-add u row v)) u-shift)
... | inj₁ (u-row , u-v) = u , ((λ { Fin.zero → u-row ; (Fin.suc i) → u-orth i }) , u-v)
... | inj₂ (u-row , u-v) = add w u ,
  ((λ { Fin.zero → trans (dot-add-left w u row) (trans (cong₂ _xor_ w-row u-row) refl)
      ; (Fin.suc i) → orthogonal-add rows w u w-orth u-orth i }) ,
   trans (dot-add-left w u v) (trans (cong₂ _xor_ w-v u-v) refl))

-- Conversely, any such witness rules out row-span membership.
dot-zeros-right : ∀ {n} (w : Bits n) → dot w (zeros n) ≡ false
dot-zeros-right w = trans (dot-comm w (zeros _)) (dot-zeros w)

dot-lincomb-zero : ∀ {m n} (rows : Matrix m n) (w : Bits n) →
  Orthogonal rows w → (coeffs : Bits m) → dot w (lincomb rows coeffs) ≡ false
dot-lincomb-zero [] w orth [] = dot-zeros-right w
dot-lincomb-zero (row ∷ rows) w orth (false ∷ cs) =
  dot-lincomb-zero rows w (λ i → orth (Fin.suc i)) cs
dot-lincomb-zero (row ∷ rows) w orth (true ∷ cs) =
  trans (dot-add w row (lincomb rows cs))
    (trans (cong₂ _xor_ (orth Fin.zero)
      (dot-lincomb-zero rows w (λ i → orth (Fin.suc i)) cs)) refl)

separator-outside : ∀ {m n} (rows : Matrix m n) (v : Bits n) →
  Separator rows v → inSpan rows v ≡ false
separator-outside rows v (w , (orth , hit)) with inSpan rows v in h
... | false = refl
... | true with span-sound rows v h
... | cs , eq = ⊥-elim (false≠true (trans
  (sym (trans (sym (cong (dot w) eq)) (dot-lincomb-zero rows w orth cs))) hit))
