{-# OPTIONS --safe --without-K #-}
module LinearAlgebra.Binary.Kernel where

open import Coding.Binary
open import LinearAlgebra.Binary.Elimination
open import Data.Nat.Base as N using (ℕ; _+_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as F using (Fin)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; cong; trans; sym)

free-count pivots : ∀ {n} → Echelon n → ℕ
free-count end = 0
free-count (free e) = N.suc (free-count e)
free-count (pivot r e) = free-count e
pivots end = 0
pivots (free e) = pivots e
pivots (pivot r e) = N.suc (pivots e)

count-columns : ∀ {n} (e : Echelon n) → pivots e + free-count e ≡ n
count-columns end = refl
count-columns (free e) = trans (NP.+-suc _ _) (cong N.suc (count-columns e))
count-columns (pivot r e) = cong N.suc (count-columns e)

encode : ∀ {n} (e : Echelon n) → Word (free-count e) → Word n
encode end u ()
encode (free e) u = cons (u F.zero) (encode e (tail u))
encode (pivot r e) u = cons (dot r x) x where x = encode e u

project : ∀ {n} (e : Echelon n) → Word n → Word (free-count e)
project end x ()
project (free e) x = cons (x F.zero) (project e (tail x))
project (pivot r e) x = project e (tail x)

valid : ∀ {n} (e : Echelon n) u → Fits e (encode e u)
valid end u = tt
valid (free e) u = valid e (tail u)
valid (pivot r e) u = refl , valid e u

recover : ∀ {n} (e : Echelon n) u → project e (encode e u) ≐ u
recover end u ()
recover (free e) u F.zero = refl
recover (free e) u (F.suc i) = recover e (tail u) i
recover (pivot r e) u i = recover e u i

complete : ∀ {n} (e : Echelon n) x → Fits e x → encode e (project e x) ≐ x
complete end x fit ()
complete (free e) x fit F.zero = refl
complete (free e) x fit (F.suc i) = complete e (tail x) fit i
complete (pivot r e) x (eq , fit) F.zero = trans (dot-cong r (complete e (tail x) fit)) (sym eq)
complete (pivot r e) x (eq , fit) (F.suc i) = complete e (tail x) fit i

additive : ∀ {n} (e : Echelon n) u v → encode e (u ⊞ v) ≐ (encode e u ⊞ encode e v)
additive end u v ()
additive (free e) u v F.zero = refl
additive (free e) u v (F.suc i) = additive e (tail u) (tail v) i
additive (pivot r e) u v F.zero = trans (dot-cong r (additive e u v)) (dot-add r (encode e u) (encode e v))
additive (pivot r e) u v (F.suc i) = additive e u v i

module Solve {m n} (H : Matrix m n) where
  reduction = eliminate H
  e = shape reduction
  nullity = free-count e
  generate = encode e
  coordinates = project e
  sound : ∀ u → Kernel H (generate u)
  sound u = backward reduction _ (valid e u)
  reconstruct : ∀ x → Kernel H x → generate (coordinates x) ≐ x
  reconstruct x k = complete e x (forward reduction x k)
  unique : ∀ u → coordinates (generate u) ≐ u
  unique = recover e
