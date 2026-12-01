{-# OPTIONS --safe --without-K #-}
module Sat.Examples.OneRefutation where

open import Data.Bool.Base using (true)
open import Data.Vec.Base using ([]; _∷_)
open import Data.List.Base using (length)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Data.Fin.Base as Fin
open import Coding.Vector.Finite
open import Coding.Vector.CSS
open import Coding.Vector.Rank.Dual
open import Sat.CircuitExpr using (compile)
open import Sat.CSSCNF
open import Sat.RankedCSS
open import Coding.Vector.DistanceCorrection using (DistanceAtLeast)
open import Coding.Vector.Certificate using (Verified)
import Sat.Examples.Small as Small
import Sat.Resolution as Sat

module One1 = Actual Small.one 1

variable-count : One1.numVars ≡ 24
variable-count = refl
clause-count : length One1.cssCNF ≡ 48
clause-count = refl

p0 : Sat.Proof One1.cssCNF
p0 = Sat.input (Fin.zero)

p1 : Sat.Proof One1.cssCNF
p1 = Sat.input (Fin.suc (Fin.zero))

p2 : Sat.Proof One1.cssCNF
p2 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))

p3 : Sat.Proof One1.cssCNF
p3 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))

p4 : Sat.Proof One1.cssCNF
p4 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))))))

p5 : Sat.Proof One1.cssCNF
p5 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))))))))))))))

p6 : Sat.Proof One1.cssCNF
p6 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))))))))))))))))))

p7 : Sat.Proof One1.cssCNF
p7 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))))))))))))))))))))))))))))))))))))))

p8 : Sat.Proof One1.cssCNF
p8 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))))))))))))))))))))))))))))))))))))

p9 : Sat.Proof One1.cssCNF
p9 = Sat.resolve (Fin.zero) p7 p8

p10 : Sat.Proof One1.cssCNF
p10 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))))))))))))))))))))))))))))))))))))))))))

p11 : Sat.Proof One1.cssCNF
p11 = Sat.resolve (Fin.suc (Fin.zero)) p9 p10

p12 : Sat.Proof One1.cssCNF
p12 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))))))))))))))))))))))))))))))))))))))

p13 : Sat.Proof One1.cssCNF
p13 = Sat.resolve (Fin.suc (Fin.suc (Fin.zero))) p11 p12

p14 : Sat.Proof One1.cssCNF
p14 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))))))))))))))))))))))))))))))

p15 : Sat.Proof One1.cssCNF
p15 = Sat.resolve (Fin.suc (Fin.suc (Fin.zero))) p11 p14

p16 : Sat.Proof One1.cssCNF
p16 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))))))))

p17 : Sat.Proof One1.cssCNF
p17 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))))) p13 p16

p18 : Sat.Proof One1.cssCNF
p18 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))

p19 : Sat.Proof One1.cssCNF
p19 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))))))) p17 p18

p20 : Sat.Proof One1.cssCNF
p20 = Sat.input (Fin.suc (Fin.suc (Fin.zero)))

p21 : Sat.Proof One1.cssCNF
p21 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))))))))))))))))) p20 p19

p22 : Sat.Proof One1.cssCNF
p22 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))

p23 : Sat.Proof One1.cssCNF
p23 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))))))))))))))))) p22 p19

p24 : Sat.Proof One1.cssCNF
p24 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))))

p25 : Sat.Proof One1.cssCNF
p25 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))))))))))) p24 p21

p26 : Sat.Proof One1.cssCNF
p26 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))))))))))))))))

p27 : Sat.Proof One1.cssCNF
p27 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))) p26 p25

p28 : Sat.Proof One1.cssCNF
p28 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))))))))))) p27 p4

p29 : Sat.Proof One1.cssCNF
p29 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))))))))))))

p30 : Sat.Proof One1.cssCNF
p30 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))) p29 p28

p31 : Sat.Proof One1.cssCNF
p31 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))))))))))))))))

p32 : Sat.Proof One1.cssCNF
p32 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))))))))))))))))))))) p31 p23

p33 : Sat.Proof One1.cssCNF
p33 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))))))))))))))))))))))))))))

p34 : Sat.Proof One1.cssCNF
p34 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))))))) p33 p32

p35 : Sat.Proof One1.cssCNF
p35 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))) p34 p6

p36 : Sat.Proof One1.cssCNF
p36 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))))))))))))))))))))))))

p37 : Sat.Proof One1.cssCNF
p37 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))))) p36 p35

p38 : Sat.Proof One1.cssCNF
p38 = Sat.input (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))))))))))))))))))))))))))))))))))))

p39 : Sat.Proof One1.cssCNF
p39 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))) p15 p38

p40 : Sat.Proof One1.cssCNF
p40 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero)))))))))) p39 p30

p41 : Sat.Proof One1.cssCNF
p41 = Sat.resolve (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.zero))))) p40 p37

refutation : Sat.Proof One1.cssCNF
refutation = p41
checked-refutation : Sat.check refutation ≡ true
checked-refutation = refl
distance-lower : DistanceAtLeast Small.one 1
distance-lower = One1.resolution⇒distance refutation checked-refutation

empty-rank : RankCertificate 1 0 0
empty-rank = factored [] [] [] []

claims : checkWithRanks Small.one empty-rank empty-rank 1 1 (X ∷ []) ≡ true
claims = refl

verified-one : Verified Small.one 1 1 (X ∷ [])
verified-one = checked-refutation⇒verified Small.one empty-rank empty-rank 1 1 (X ∷ [])
  (compile (expression Small.one 1)) refutation checked-refutation claims
