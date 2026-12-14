{-# OPTIONS --safe --without-K #-}
-- Rows selected by an index vector, with a biorthogonal family of dual
-- vectors, are independent: r ≤ rank rows.
--
-- The dual vectors u₀,…,u_{r-1} and indices t₀,…,t_{r-1} satisfy
--   u_i · h_{t_i} = 1   and   u_i · h_{t_j} = 0  (i ≠ j).
-- Pairing a vanishing combination Σ c_k h_k supported on the t_j with u_i
-- gives c_{t_i} = 0. The order of the indices is irrelevant, unlike the
-- triangular duals of `Coding.Vector.Rank.DualIndependence`.
module Coding.Vector.Rank.Selected where

open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_; suc-injective)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; updateAt)
open import Data.Vec.Properties using (lookup∘updateAt; lookup∘updateAt′; lookup-replicate)
open import Data.Product.Base using (Σ; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Certificate using (false≠true; vecEq-complete)
open import Coding.Vector.PauliAlgebra using (dot-add)
open import Coding.Vector.Rank.Base using (rank-upper)
open import Coding.Vector.Rank.DualIndependence using (dot-zero)

------------------------------------------------------------------------
-- The mask of an index vector

mark : ∀ {m} → Fin m → Bits m → Bits m
mark t b = updateAt b t (λ _ → true)

mask : ∀ {m r} → Vec (Fin m) r → Bits m
mask {m} [] = zeros m
mask (t ∷ T) = mark t (mask T)

mark-here : ∀ {m} (t : Fin m) (b : Bits m) → lookup (mark t b) t ≡ true
mark-here t b = lookup∘updateAt t b

mark-there : ∀ {m} (t k : Fin m) (b : Bits m) → k ≢ t → lookup (mark t b) k ≡ lookup b k
mark-there t k b k≢t = lookup∘updateAt′ k t k≢t b

mask-complete : ∀ {m r} (T : Vec (Fin m) r) (j : Fin r) → lookup (mask T) (lookup T j) ≡ true
mask-complete (t ∷ T) zero = mark-here t (mask T)
mask-complete (t ∷ T) (suc j) with lookup T j ≟ t
... | yes refl = mark-here _ (mask T)
... | no ne = trans (mark-there t (lookup T j) (mask T) ne) (mask-complete T j)

mask-sound : ∀ {m r} (T : Vec (Fin m) r) (k : Fin m) →
  lookup (mask T) k ≡ true → Σ (Fin r) (λ j → lookup T j ≡ k)
mask-sound [] k h = ⊥-elim (false≠true (trans (sym (lookup-replicate k false)) h))
mask-sound (t ∷ T) k h with k ≟ t
... | yes refl = zero , refl
... | no ne with mask-sound T k (trans (sym (mark-there t k (mask T) ne)) h)
...   | j , eq = suc j , eq

weight-mark : ∀ {m} (t : Fin m) (b : Bits m) → lookup b t ≡ false →
  bitWeight (mark t b) ≡ suc (bitWeight b)
weight-mark zero (false ∷ b) refl = refl
weight-mark (suc t) (false ∷ b) h = weight-mark t b h
weight-mark (suc t) (true ∷ b) h = cong suc (weight-mark t b h)

private
  zero≢suc : ∀ {n} {j : Fin n} → zero ≡ suc j → ⊥
  zero≢suc ()

weight-zeros : ∀ m → bitWeight (zeros m) ≡ 0
weight-zeros zero = refl
weight-zeros (suc m) = weight-zeros m

-- Distinct indices give a mask of weight r.
mask-weight : ∀ {m r} (T : Vec (Fin m) r) →
  (∀ i j → lookup T i ≡ lookup T j → i ≡ j) → bitWeight (mask T) ≡ r
mask-weight {m} [] inj = weight-zeros m
mask-weight (t ∷ T) inj with lookup (mask T) t in eq
... | false = trans (weight-mark t (mask T) eq)
  (cong suc (mask-weight T (λ i j e → suc-injective (inj (suc i) (suc j) e))))
... | true with mask-sound T t eq
...   | j , e = ⊥-elim (zero≢suc (inj zero (suc j) (sym e)))

------------------------------------------------------------------------
-- Pairing a combination with a dual vector

-- If every term of the combination pairs to zero, so does the combination.
dot-lincomb-zero : ∀ {m n} (rows : Matrix m n) (c : Bits m) (u : Bits n) →
  (∀ k → lookup c k ∧ dot u (lookup rows k) ≡ false) → dot u (lincomb rows c) ≡ false
dot-lincomb-zero [] [] u h = dot-zero u
dot-lincomb-zero (row ∷ rows) (false ∷ c) u h =
  dot-lincomb-zero rows c u (λ k → h (suc k))
dot-lincomb-zero (row ∷ rows) (true ∷ c) u h =
  trans (dot-add u row (lincomb rows c))
    (cong₂ _xor_ (h zero) (dot-lincomb-zero rows c u (λ k → h (suc k))))

-- If only term k can pair to one, the combination pairs to its coefficient.
dot-lincomb-pick : ∀ {m n} (rows : Matrix m n) (c : Bits m) (u : Bits n) (k : Fin m) →
  (∀ k′ → k′ ≢ k → lookup c k′ ∧ dot u (lookup rows k′) ≡ false) →
  dot u (lookup rows k) ≡ true → dot u (lincomb rows c) ≡ lookup c k
dot-lincomb-pick (row ∷ rows) (b ∷ c) u zero h one with b
... | false = dot-lincomb-zero rows c u (λ k → h (suc k) (λ ()))
... | true = trans (dot-add u row (lincomb rows c))
  (cong₂ _xor_ one (dot-lincomb-zero rows c u (λ k → h (suc k) (λ ()))))
dot-lincomb-pick (row ∷ rows) (b ∷ c) u (suc k) h one with b
... | false = dot-lincomb-pick rows c u k (λ k′ ne → h (suc k′) (λ e → ne (suc-injective e))) one
... | true = trans (dot-add u row (lincomb rows c))
  (cong₂ _xor_ (h zero (λ ()))
    (dot-lincomb-pick rows c u k (λ k′ ne → h (suc k′) (λ e → ne (suc-injective e))) one))

------------------------------------------------------------------------
-- Independence of the selected rows

nonzero-sound : ∀ {m} (c : Bits m) → nonzero c ≡ true → Σ (Fin m) (λ k → lookup c k ≡ true)
nonzero-sound (true ∷ c) h = zero , refl
nonzero-sound (false ∷ c) h with nonzero-sound c h
... | k , e = suc k , e

subset-sound : ∀ {m} (s c : Bits m) → subset s c ≡ true → ∀ k →
  lookup c k ≡ true → lookup s k ≡ true
subset-sound (s ∷ ss) (false ∷ cs) h zero ()
subset-sound (s ∷ ss) (true ∷ cs) h zero e = and-left {a = s} {b = subset ss cs} h
subset-sound (s ∷ ss) (c ∷ cs) h (suc k) e = subset-sound ss cs (and-right h) k e

-- Biorthogonal duals for the rows indexed by T.
record Biorthogonal {m n r} (rows : Matrix m n) (T : Vec (Fin m) r) (U : Matrix r n) : Set where
  field
    diag : ∀ i → dot (lookup U i) (lookup rows (lookup T i)) ≡ true
    off : ∀ i j → i ≢ j → dot (lookup U i) (lookup rows (lookup T j)) ≡ false

module _ {m n r} {rows : Matrix m n} {T : Vec (Fin m) r} {U : Matrix r n}
  (bio : Biorthogonal rows T U) where
  open Biorthogonal bio

  indices-distinct : ∀ i j → lookup T i ≡ lookup T j → i ≡ j
  indices-distinct i j e = dec-eq (i ≟ j)
    where
    dec-eq : Dec (i ≡ j) → i ≡ j
    dec-eq (yes p) = p
    dec-eq (no ne) = ⊥-elim (false≠true (trans (sym (off i j ne))
      (trans (cong (λ x → dot (lookup U i) (lookup rows x)) (sym e)) (diag i))))

  -- A supported combination that vanishes has all coefficients zero.
  supported-vanishing : (c : Bits m) → subset (mask T) c ≡ true →
    lincomb rows c ≡ zeros n → ∀ k → lookup c k ≡ false
  supported-vanishing c support zero-comb k with lookup c k in eq
  ... | false = refl
  ... | true with mask-sound T k (subset-sound (mask T) c support k eq)
  ...   | j , refl = ⊥-elim (false≠true (trans (sym zero-pair) (trans pick eq)))
    where
    zero-pair : dot (lookup U j) (lincomb rows c) ≡ false
    zero-pair = trans (cong (dot (lookup U j)) zero-comb) (dot-zero (lookup U j))
    pick : dot (lookup U j) (lincomb rows c) ≡ lookup c (lookup T j)
    pick = dot-lincomb-pick rows c (lookup U j) (lookup T j) others (diag j)
      where
      others : ∀ k′ → k′ ≢ lookup T j → lookup c k′ ∧ dot (lookup U j) (lookup rows k′) ≡ false
      others k′ ne with lookup c k′ in eq′
      ... | false = refl
      ... | true with mask-sound T k′ (subset-sound (mask T) c support k′ eq′)
      ...   | l , refl = off j l (λ e → ne (cong (lookup T) (sym e)))

  selected-independent : independent rows (mask T) ≡ true
  selected-independent = independent-complete rows (mask T) go
    where
    go : (c : Bits m) → subset (mask T) c ≡ true → nonzero c ≡ true →
      vecEq (lincomb rows c) (zeros n) ≡ false
    go c support nz with vecEq (lincomb rows c) (zeros n) in eq
    ... | false = refl
    ... | true with nonzero-sound c nz
    ...   | k , ck = ⊥-elim (false≠true (trans (sym (supported-vanishing c support (vecEq-sound _ _ eq) k)) ck))

  -- r biorthogonal pairs bound the rank from below.
  biorthogonal-rank : r ≤ rank rows
  biorthogonal-rank = subst (_≤ rank rows) (mask-weight T indices-distinct)
    (rank-upper rows (mask T) selected-independent)
