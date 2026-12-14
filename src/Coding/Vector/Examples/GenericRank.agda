{-# OPTIONS --safe --without-K #-}
-- Ranks of Boolean matrices obtained from generic elimination over 𝔽₂.
-- Each `refl` evaluates the elimination; `rank≡elimination` turns the result
-- into a statement about the reference rank.
module Coding.Vector.Examples.GenericRank where

open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Coding.Vector.CSS
open import Coding.Vector.Certificate using (Verified)
open import Coding.Vector.Rank.Generic using (rank≡elimination)
open import Coding.Vector.Rank.GenericCSS using (checkEliminated-sound)
import Coding.Vector.Examples.Steane as S
import Coding.Vector.Examples.RL13 as R
import Coding.Vector.Examples.Distance as D
import Coding.Vector.Examples.Rank as X

-- Rank zero.
zero-rows : Matrix 2 3
zero-rows = (false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ false ∷ []) ∷ []

zero-rank : rank zero-rows ≡ 0
zero-rank = trans (rank≡elimination zero-rows) refl

-- Full row rank.
steane-rank : rank S.h ≡ 3
steane-rank = trans (rank≡elimination S.h) refl

-- Rank deficiency: a repeated row, and two dependencies among five rows.
repeated-row-rank : rank (hx D.redundantSteane) ≡ 3
repeated-row-rank = trans (rank≡elimination (hx D.redundantSteane)) refl

two-dependencies-rank : rank X.twoDependencyRows ≡ 3
two-dependencies-rank = trans (rank≡elimination X.twoDependencyRows) refl

-- CSS parameters of the Steane and DM13 codes from elimination ranks.
steane-verified : Verified S.steane 1 3 S.logicalX
steane-verified = checkEliminated-sound S.steane 3 3 1 3 S.logicalX refl refl refl

dm13-verified : Verified R.rl13 1 4 R.logicalX
dm13-verified = checkEliminated-sound R.rl13 6 6 1 4 R.logicalX refl refl refl
