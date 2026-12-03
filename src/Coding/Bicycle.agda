{-# OPTIONS --safe --without-K #-}
module Coding.Bicycle where

open import Coding.Binary
import Data.Nat.Base as N
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Data.Bool.Properties using (xor-same)
import Algebra.FiniteSums R as S
open import Fourier.Enumeration using (Group)
import Coding.CommutingShifts R as Shifts
import Coding.Invariant as Invariant
open import Data.Vec.Base using (Vec)
open import Fourier.Diagonal R using () renaming (apply to poly)

module Blocks {n} (A B : Matrix n n) where
  X Z : Matrix n (n N.+ n)
  X i = cat (A i) (B i)
  Z j = cat (tr B j) (tr A j)
  Commute = ∀ f → apply A (apply B f) ≐ apply B (apply A f)

  -- The column of B is B applied to the corresponding basis word.
  column : ∀ (M : Matrix n n) j → apply M (delta j) ≐ tr M j
  column M j i = dot-unit (M i) j
  orthogonal : Commute → Orthogonal X Z
  orthogonal comm i j = E.trans (dot-cat (A i) (tr B j) (B i) (tr A j))
    (E.trans (E.cong (_xor dot (B i) (tr A j)) entries) (xor-same (dot (B i) (tr A j))))
    where
    entries : dot (A i) (tr B j) ≡ dot (B i) (tr A j)
    entries = E.trans (E.sym (apply-cong A _ _ (column B j) i))
      (E.trans (comm (delta j) i) (apply-cong B _ _ (column A j) i))
  chain : Commute → ∀ s → Kernel X (apply (tr Z) s)
  chain comm = boundary-cycle X Z (orthogonal comm)
  syndrome-stable : Commute → ∀ e s → apply X (e ⊞ apply (tr Z) s) ≐ apply X e
  syndrome-stable comm e s = syndrome-coset X e _ (chain comm s)

module ShiftCode {m n} (s : Fin m → Fin n → Fin n)
  (swap : ∀ t u i → s u (s t i) ≡ s t (s u i)) (a b : Word m) where
  module F = Shifts.Family s
  module Checks = Blocks (F.entry a) (F.entry b)
  compose : ∀ a b f i → apply (F.entry a) (apply (F.entry b) f) i ≡ F.act a (F.act b f) i
  compose a b f i = E.trans (apply-cong (F.entry a) _ _ (F.matrix-action b f) i)
    (F.matrix-action a (F.act b f) i)
  commutes : Checks.Commute
  commutes f i = E.trans (compose a b f i) (E.trans (F.commute swap a b f i) (E.sym (compose b a f i)))
  css = Checks.orthogonal commutes
  boundary = Checks.chain commutes
  stable = Checks.syndrome-stable commutes

module GroupCode {n} (G : Group n) (a b : Word n) where
  module G₀ = Shifts.GroupAction G
  open ShiftCode G₀.shift G₀.swap a b public
  open import Fourier.Convolution R as P using (convolution)
  matrix-is-convolution : ∀ f i → apply (F.entry a) f i ≡ convolution (Group._∙_ G) a f i
  matrix-is-convolution f i = E.trans (F.matrix-action a f i) (E.sym (G₀.convolution-action a f i))

  -- Kernel of a convolution check is closed under every convolution multiplier.
  ideal-closed : ∀ f → Kernel (F.entry a) f → Kernel (F.entry a) (apply (F.entry b) f)
  ideal-closed f ker i = E.trans (commutes f i) (E.trans
    (apply-cong (F.entry b) _ zero ker i)
    (E.trans (S.sum-cong n _ _ (λ j → Law.zeroʳ (F.entry b i j))) (S.sum-zero n)))

  -- Hence it is closed under every polynomial in that multiplier.
  polynomial-closed : ∀ {k} (p : Vec Bool k) f → Kernel (F.entry a) f →
    Kernel (F.entry a) (poly p (apply (F.entry b)) f)
  polynomial-closed = Invariant.polynomial-closed (F.entry a) (apply (F.entry b)) ideal-closed
