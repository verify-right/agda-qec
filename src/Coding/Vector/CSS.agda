{-# OPTIONS --safe --without-K #-}
module Coding.Vector.CSS where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; _xor_; not; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _⊔_; _≤_; z≤n; s≤s; pred)
open import Data.Vec.Base using (Vec; []; _∷_; map; replicate; lookup)
import Data.Fin.Base as Fin
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (Σ; _,_; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; subst)
open import Coding.Vector.Finite

Bits : ℕ → Set
Bits n = Vec Bool n

Matrix : ℕ → ℕ → Set
Matrix rows columns = Vec (Bits columns) rows

bitEq : Bool → Bool → Bool
bitEq false false = true
bitEq true true = true
bitEq _ _ = false

bitEq-sound : ∀ {a b} → bitEq a b ≡ true → a ≡ b
bitEq-sound {false} {false} h = refl
bitEq-sound {false} {true} ()
bitEq-sound {true} {false} ()
bitEq-sound {true} {true} h = refl

vecEq : ∀ {n} → Bits n → Bits n → Bool
vecEq [] [] = true
vecEq (a ∷ as) (b ∷ bs) = bitEq a b ∧ vecEq as bs

vecEq-sound : ∀ {n} (a b : Bits n) → vecEq a b ≡ true → a ≡ b
vecEq-sound [] [] h = refl
vecEq-sound (a ∷ as) (b ∷ bs) h = cong₂ _∷_ (bitEq-sound (and-left h)) (vecEq-sound as bs (and-right h))

vecEq-refl : ∀ {n} (xs : Bits n) → vecEq xs xs ≡ true
vecEq-refl [] = refl
vecEq-refl (false ∷ xs) = vecEq-refl xs
vecEq-refl (true ∷ xs) = vecEq-refl xs

natEq : ℕ → ℕ → Bool
natEq zero zero = true
natEq (suc a) (suc b) = natEq a b
natEq _ _ = false

natEq-sound : ∀ {a b} → natEq a b ≡ true → a ≡ b
natEq-sound {zero} {zero} h = refl
natEq-sound {zero} {suc b} ()
natEq-sound {suc a} {zero} ()
natEq-sound {suc a} {suc b} h = cong suc (natEq-sound h)

natLe : ℕ → ℕ → Bool
natLe zero n = true
natLe (suc n) zero = false
natLe (suc n) (suc m) = natLe n m

natLe-sound : ∀ {a b} → natLe a b ≡ true → a ≤ b
natLe-sound {zero} h = z≤n
natLe-sound {suc a} {zero} ()
natLe-sound {suc a} {suc b} h = s≤s (natLe-sound h)

zeros : (n : ℕ) → Bits n
zeros n = replicate n false

add : ∀ {n} → Bits n → Bits n → Bits n
add [] [] = []
add (x ∷ xs) (y ∷ ys) = (x xor y) ∷ add xs ys

dot : ∀ {n} → Bits n → Bits n → Bool
dot [] [] = false
dot (x ∷ xs) (y ∷ ys) = (x ∧ y) xor dot xs ys

lincomb : ∀ {m n} → Matrix m n → Bits m → Bits n
lincomb {n = n} [] [] = zeros n
lincomb (row ∷ rows) (false ∷ cs) = lincomb rows cs
lincomb (row ∷ rows) (true ∷ cs) = add row (lincomb rows cs)

inSpan : ∀ {m n} → Matrix m n → Bits n → Bool
inSpan {m} rows v = anyBits m (λ cs → vecEq (lincomb rows cs) v)

-- A positive span check returns an actual linear-combination witness.
span-sound : ∀ {m n} (rows : Matrix m n) (v : Bits n) → inSpan rows v ≡ true →
  Σ (Bits m) (λ cs → lincomb rows cs ≡ v)
span-sound rows v h with anyBits-sound (λ cs → vecEq (lincomb rows cs) v) h
... | cs , equal = cs , vecEq-sound (lincomb rows cs) v equal

span-complete : ∀ {m n} (rows : Matrix m n) (v : Bits n) (cs : Bits m) →
  lincomb rows cs ≡ v → inSpan rows v ≡ true
span-complete rows v cs refl = anyBits-complete (λ ds → vecEq (lincomb rows ds) (lincomb rows cs)) cs
  (vecEq-refl (lincomb rows cs))

nonzero : ∀ {n} → Bits n → Bool
nonzero [] = false
nonzero (x ∷ xs) = x ∨ nonzero xs

subset : ∀ {n} → Bits n → Bits n → Bool
subset [] [] = true
subset (selected ∷ ss) (coefficient ∷ cs) = (not coefficient ∨ selected) ∧ subset ss cs

bitWeight : ∀ {n} → Bits n → ℕ
bitWeight [] = zero
bitWeight (false ∷ xs) = bitWeight xs
bitWeight (true ∷ xs) = suc (bitWeight xs)

independent : ∀ {m n} → Matrix m n → Bits m → Bool
independent {m} {n} rows selected = allBits m (λ cs →
  not (subset selected cs ∧ (nonzero cs ∧ vecEq (lincomb rows cs) (zeros n))))

-- For a selected independent family, no nonzero supported combination is zero.
dependency-elim : ∀ {a b c} → not (a ∧ (b ∧ c)) ≡ true → a ≡ true → b ≡ true → c ≡ false
dependency-elim h refl refl = not-true h

dependency-free : (a b c : Bool) → (a ≡ true → b ≡ true → c ≡ false) → not (a ∧ (b ∧ c)) ≡ true
dependency-free false b c h = refl
dependency-free true false c h = refl
dependency-free true true false h = refl
dependency-free true true true h with h refl refl
... | ()

independent-sound : ∀ {m n} (rows : Matrix m n) (selected : Bits m) →
  independent rows selected ≡ true → (cs : Bits m) → subset selected cs ≡ true →
  nonzero cs ≡ true → vecEq (lincomb rows cs) (zeros n) ≡ false
independent-sound {m} {n} rows selected h cs support nz =
  dependency-elim (allBits-sound (λ ds → not (subset selected ds ∧ (nonzero ds ∧ vecEq (lincomb rows ds) (zeros n)))) h cs)
    support nz

independent-complete : ∀ {m n} (rows : Matrix m n) (selected : Bits m) →
  ((cs : Bits m) → subset selected cs ≡ true → nonzero cs ≡ true →
    vecEq (lincomb rows cs) (zeros n) ≡ false) → independent rows selected ≡ true
independent-complete {m} {n} rows selected noDependency = allBits-complete
  (λ cs → not (subset selected cs ∧ (nonzero cs ∧ vecEq (lincomb rows cs) (zeros n))))
  (λ cs → dependency-free (subset selected cs) (nonzero cs) (vecEq (lincomb rows cs) (zeros n)) (noDependency cs))

maxBits : (n : ℕ) → (Bits n → ℕ) → ℕ
maxBits zero f = f []
maxBits (suc n) f = maxBits n (λ xs → f (false ∷ xs)) ⊔ maxBits n (λ xs → f (true ∷ xs))

-- Finite-dimensional row rank: maximum cardinality of an independent row subset.
rank : ∀ {m n} → Matrix m n → ℕ
rank {m} rows = maxBits m (λ selected → if independent rows selected then bitWeight selected else zero)

record Code (n rx rz : ℕ) : Set where
  constructor css
  field
    hx : Matrix rx n
    hz : Matrix rz n
open Code public

commutes : ∀ {n rx rz} → Code n rx rz → Bool
commutes c = every (λ x → every (λ z → not (dot x z)) (hz c)) (hx c)

commutes-sound : ∀ {n rx rz} (c : Code n rx rz) → commutes c ≡ true →
  (i : Fin.Fin rx) (j : Fin.Fin rz) → dot (lookup (hx c) i) (lookup (hz c) j) ≡ false
commutes-sound c h i j = not-true
  (every-sound (λ z → not (dot (lookup (hx c) i) z)) (hz c)
    (every-sound (λ x → every (λ z → not (dot x z)) (hz c)) (hx c) h i) j)

xBit : Pauli → Bool
xBit I = false
xBit X = true
xBit Y = true
xBit Z = false

zBit : Pauli → Bool
zBit I = false
zBit X = false
zBit Y = true
zBit Z = true

fromBits : Bool → Bool → Pauli
fromBits false false = I
fromBits true false = X
fromBits true true = Y
fromBits false true = Z

pauliAdd : Pauli → Pauli → Pauli
pauliAdd a b = fromBits (xBit a xor xBit b) (zBit a xor zBit b)

difference : ∀ {n} → Vec Pauli n → Vec Pauli n → Vec Pauli n
difference [] [] = []
difference (a ∷ as) (b ∷ bs) = pauliAdd a b ∷ difference as bs

synX : ∀ {n rx rz} → Code n rx rz → Vec Pauli n → Bits rx
synX c e = map (λ row → dot row (map zBit e)) (hx c)

synZ : ∀ {n rx rz} → Code n rx rz → Vec Pauli n → Bits rz
synZ c e = map (λ row → dot row (map xBit e)) (hz c)

undetectable : ∀ {n rx rz} → Code n rx rz → Vec Pauli n → Bool
undetectable {rx = rx} {rz} c e = vecEq (synX c e) (zeros rx) ∧ vecEq (synZ c e) (zeros rz)

stabilizer : ∀ {n rx rz} → Code n rx rz → Vec Pauli n → Bool
stabilizer c e = inSpan (hx c) (map xBit e) ∧ inSpan (hz c) (map zBit e)

logical : ∀ {n rx rz} → Code n rx rz → Vec Pauli n → Bool
logical c e = undetectable c e ∧ not (stabilizer c e)

syndromeEq : ∀ {n rx rz} → Code n rx rz → Vec Pauli n → Vec Pauli n → Bool
syndromeEq c a b = vecEq (synX c a) (synX c b) ∧ vecEq (synZ c a) (synZ c b)

distanceLower : ∀ {n rx rz} → Code n rx rz → ℕ → Bool
distanceLower {n} c d = allWithin n (pred d) (λ e → not (logical c e))

distance-lower-sound : ∀ {n rx rz} (c : Code n rx rz) (d : ℕ) →
  distanceLower c d ≡ true → (e : Vec Pauli n) → weight e ≤ pred d → logical c e ≡ false
distance-lower-sound c d h e bound = not-true (allWithin-sound (λ x → not (logical c x)) h e bound)

half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

correction : ∀ {n rx rz} → Code n rx rz → ℕ → Bool
correction {n} c t = allWithin n t (λ a → allWithin n t (λ b →
  if syndromeEq c a b then stabilizer c (difference a b) else true))

if-true : ∀ {b r} → b ≡ true → (if b then r else true) ≡ true → r ≡ true
if-true refl h = h

correction-sound : ∀ {n rx rz} (c : Code n rx rz) (t : ℕ) → correction c t ≡ true →
  (a b : Vec Pauli n) → weight a ≤ t → weight b ≤ t → syndromeEq c a b ≡ true →
  stabilizer c (difference a b) ≡ true
correction-sound c t h a b wa wb same = if-true same
  (allWithin-sound (λ x → if syndromeEq c a x then stabilizer c (difference a x) else true)
    (allWithin-sound (λ y → allWithin _ t (λ x → if syndromeEq c y x then stabilizer c (difference y x) else true)) h a wa)
    b wb)

check : ∀ {n rx rz} → Code n rx rz → (k d : ℕ) → Vec Pauli n → Bool
check {n} c k d witness = commutes c ∧
  (natLe (rank (hx c) + rank (hz c)) n ∧
  (natEq (n ∸ (rank (hx c) + rank (hz c))) k ∧
  (not (natEq d zero) ∧
  (distanceLower c d ∧
  (logical c witness ∧ (natEq (weight witness) d ∧ correction c (half (pred d))))))))
