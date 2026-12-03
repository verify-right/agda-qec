# Quantum error correction in Agda

Constructive proofs of binary linear algebra, quantum error-correcting codes and decoding algorithms.

Depends on the Agda standard library 2.4.1 and
[agda-finite-fourier](https://github.com/verify-right/agda-finite-fourier),
which in turn depends on
[agda-polynomial-algebra](https://github.com/verify-right/agda-polynomial-algebra);
register all three in `~/.agda/libraries`. CI pins agda-finite-fourier at
revision `bfab5e9` and agda-polynomial-algebra at `51becae` in
[agda.yml](.github/workflows/agda.yml).

## Results

### Binary linear algebra

`Coding.Binary` from [agda-coding-theory](https://github.com/verify-right/agda-coding-theory/blob/b627749/src/Coding/Binary.agda) represents binary vectors
as functions `Fin n → Bool` and matrices as functions
`Fin m → Fin n → Bool`. Arithmetic uses the Boolean ring
from Agda stdlib.

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `dot-comm : ∀ {n} (a b : Word n) → dot a b ≡ dot b a` | Symmetry | The binary dot product is symmetric. |
| `dot-add : ∀ {n} (a b c : Word n) → dot a (b ⊞ c) ≡ dot a b xor dot a c` | Linearity | The dot product distributes over addition. |
| `dot-unit : ∀ {n} (a : Word n) j → dot a (delta j) ≡ a j` | Coordinate selection | The dot product with a basis vector selects one coordinate. |
| `syndrome-add : ∀ {m n} (H : Matrix m n) e f → apply H (e ⊞ f) ≐ (apply H e ⊞ apply H f)` | $H(e+f)=He+Hf$ | Syndromes preserve addition. |
| `syndrome-coset : ∀ {m n} (H : Matrix m n) e c → Kernel H c → apply H (e ⊞ c) ≐ apply H e` | $Hc=0\implies H(e+c)=He$ | Adding a kernel word preserves the syndrome. |
| `adjoint : ∀ {m n} (H : Matrix m n) (a : Word m) (b : Word n) → dot a (apply H b) ≡ dot (apply (tr H) a) b` | $\langle a,Hb\rangle=\langle H^Ta,b\rangle$ | Moving a matrix across the dot product transposes it. |
| `dot-cat : ∀ {m n} (a c : Word m) (b d : Word n) → dot (cat a b) (cat c d) ≡ dot a c xor dot b d` | Dot product of concatenated vectors | The total dot product is the sum of the two block products. |

See: [Agda FiniteSums.agda], [Agda Bool Properties.agda].

### CSS codes and chain complexes

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `boundary-cycle : ∀ {m k n} (X : Matrix m n) (Z : Matrix k n) → Orthogonal X Z → ∀ s → Kernel X (apply (tr Z) s)` | $H_XH_Z^T=0\implies\mathrm{im}(H_Z^T)\subseteq\ker(H_X)$ | Every Z-stabilizer combination has zero X syndrome. |
| `cycle-rows : ∀ {m k n} (X : Matrix m n) (Z : Matrix k n) → (∀ s → Kernel X (apply (tr Z) s)) → Orthogonal X Z` | Converse of `boundary-cycle` | The chain condition implies row orthogonality. |

See: [Calderbank–Shor], [Steane]; [Lean-QEC CSS.lean]
`CSS_pair.of_matrices`; [QECLean BBChainComplex.lean].

### Binary symplectic representation

[Symplectic.agda](src/Coding/Symplectic.agda) models Pauli
representatives acting on signed computational basis labels.

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `swap-label : ∀ {n} (p q : Pauli n) t → proj₁ (run p (run q t)) ≐ proj₁ (run q (run p t))` | Equality of basis labels | Exchanging two Pauli operators preserves the resulting basis label. |
| `swap-sign : ∀ {n} (p q : Pauli n) t → proj₂ (run p (run q t)) ≡ form p q xor proj₂ (run q (run p t))` | Symplectic commutation law | The binary symplectic product determines the sign change. |
| `pure-check : ∀ {n} (a b : Word n) → form (pauli a zero) (pauli zero b) ≡ dot a b` | Pure X/Z symplectic product | Commutation of pure X and Z operators depends on their binary overlap. |
| `css-sign : ∀ {m k n} (X : Matrix m n) (Z : Matrix k n) → Orthogonal X Z → ∀ i j t → proj₂ (run (pauli (X i) zero) (run (pauli zero (Z j)) t)) ≡ proj₂ (run (pauli zero (Z j)) (run (pauli (X i) zero) t))` | CSS commutation | Orthogonal X and Z checks preserve the sign when exchanged. |
| `x-syndrome : ∀ {m n} (X : Matrix m n) (p : Pauli n) i → form (pauli (X i) zero) p ≡ apply X (z p) i` | X-check syndrome | X checks detect the Z component of an error. |
| `z-syndrome : ∀ {k n} (Z : Matrix k n) (p : Pauli n) i → form (pauli zero (Z i)) p ≡ apply Z (x p) i` | Z-check syndrome | Z checks detect the X component of an error. |

The model captures binary Pauli commutation, not arbitrary
complex quantum states or measurement channels.

See: [Gottesman]; [QECLean SymplecticInner.lean]
`commutes_iff_symplectic_inner_zero`;
[Lean-QEC BinSymp.lean]
`BinSympPauli_toPauli_commute_iff_symplecticProd_zero`;
[Lean-QEC SyndromeAction.lean].

### Certified single-bit decoding

[Decoder.agda](src/Coding/Decoder.agda) implements syndrome
decoding for arbitrary binary parity-check matrices.

The module `Single` is parameterized by `H : Matrix m n`.

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `search : (s : Word m) → Dec (Σ (Fin n) (λ j → Column j ≐ s))` | Decidable column search | Find a coordinate matching the syndrome or prove that none exists. |
| `flip-syndrome : ∀ c → Kernel H c → ∀ j → apply H (c ⊞ delta j) ≐ Column j` | $H(c+e_j)=He_j$ | The syndrome of a single-bit error is the corresponding column. |
| `one-error : (∀ j k → Column j ≐ Column k → j E.≡ k) → ∀ c → Kernel H c → ∀ j → correct (c ⊞ delta j) ≐ c` | Single-error correction | Distinct columns suffice to correct every single-bit corruption of a codeword. |
| `clean : (∀ j → Column j ≐ zero → ⊥) → ∀ c → Kernel H c → correct c ≐ c` | Preservation of codewords | Nonzero columns ensure that uncorrupted codewords remain unchanged. |

### Hamming code

[Hamming.agda](src/Coding/Hamming.agda) instantiates the
decoder with the seven nonzero binary columns of length three.

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `column-value : ∀ j → number (D.Column j) E.≡ N.suc (F.toℕ j)` | Column enumeration | Column `j` represents the integer `j + 1`. |
| `distinct : ∀ j k → D.Column j ≐ D.Column k → j E.≡ k` | Injectivity | Different coordinates have different syndromes. |
| `nonzero : ∀ j → D.Column j ≐ zero → Data.Empty.⊥` | Nonzero columns | Every single-bit error has a nonzero syndrome. |
| `recover-one : ∀ c → Kernel H c → ∀ j → D.correct (c ⊞ delta j) ≐ c` | Single-error correction | Every single-bit corruption of every codeword is corrected. |
| `recover-clean : ∀ c → Kernel H c → D.correct c ≐ c` | Preservation of codewords | Decoding an uncorrupted codeword leaves it unchanged. |

See: [Hamming]; [Agda Fin Properties.agda] `any?`, `all?`.

The correction guarantees concern classical binary errors,
not arbitrary quantum errors or multiple-bit corruption.

### Bicycle codes

`Coding.CommutingShifts` from [agda-coding-theory](https://github.com/verify-right/agda-coding-theory/blob/b627749/src/Coding/CommutingShifts.agda) works over
an arbitrary commutative ring. [Bicycle.agda](src/Coding/Bicycle.agda)
specializes to binary matrices.

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `Family.matrix-action : ∀ a f i → sum n (λ j → entry a i j * f j) ≈ act a f i` | Matrix of a weighted shift | The matrix $\sum_t a_t S_t$ acts as the weighted sum of the coordinate maps $S_t$. |
| `Family.commute : (∀ t u i → s u (s t i) ≡ s t (s u i)) → ∀ a b f i → act a (act b f) i ≈ act b (act a f) i` | $S_tS_u=S_uS_t\implies AB=BA$ | Linear combinations of commuting coordinate maps commute. |
| `GroupAction.convolution-action : ∀ a f i → convolution _∙_ a f i ≈ F.act a f i` | $(a*f)(i)=\sum_t a(t)f(t^{-1}i)$ | Group convolution is a weighted sum of translations. |
| `Blocks.orthogonal : Commute → Orthogonal X Z` | $AB=BA\implies [A\;B][B^T\;A^T]^T=0$ | Commuting square matrices give CSS-orthogonal checks. |
| `GroupCode.matrix-is-convolution : ∀ f i → apply (F.entry a) f i ≡ convolution (Group._∙_ G) a f i` | Group-algebra checks | The check blocks multiply by $a$ in the group algebra $\mathbb{F}_2[G]$. |
| `GroupCode.ideal-closed : ∀ f → Kernel (F.entry a) f → Kernel (F.entry a) (apply (F.entry b) f)` | $\ker(a)$ is an ideal | The kernel of a group-algebra check is closed under multiplication by $b$. |
| `GroupCode.polynomial-closed : ∀ {k} (p : Vec Bool k) f → Kernel (F.entry a) f → Kernel (F.entry a) (poly p (apply (F.entry b)) f)` | $\ker(a)$ is a $\mathbb F_2[b]$-module | The kernel is closed under $p(b)$ for every polynomial $p$; an instance of `Invariant.polynomial-closed`. |

[Invariant.agda](src/Coding/Invariant.agda): if $\ker H$ is invariant under an operator $A$, it is invariant under $p(A)$ for every polynomial $p$ (`polynomial-closed`). Here $p(A)$ is agda-finite-fourier's `Fourier.Diagonal.apply`, the Horner form $c\,f+q(A)(Af)$. Over $\mathbb F_2$ a scalar is $0$ or $1$, so each Horner step adds a codeword or nothing. The selector identities of agda-finite-fourier's `Algebra.Selectors` degenerate over $\mathbb F_2$: $\sigma^2+\sigma=2E_+=0$. Newton selectors (`Fourier.Diagonal.Select`) only allow the nodes $0,1$, where the selector of $1$ is $X$ itself.

[ProductGroup.agda](src/Coding/ProductGroup.agda) enumerates
$G\times H$ by `Fin (m * n)` and proves the abelian group laws.
[BB18.agda](src/Coding/BB18.agda) instantiates the construction on
$\mathbb{Z}_3\times\mathbb{Z}_3$ with $A=1+x+y$, $B=1+x^2+y^2$.

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `orthogonal : Orthogonal X Z` | $H_XH_Z^T=0$ | BB18 is a CSS code. |
| `x-entries : ∀ i j → X i j ≡ raw i j` | Agreement with Lean-QEC | All 162 entries of $H_X$ equal the packed constant `BB18_X`. |
| `z-entries : ∀ i j → Z i j ≡ raw i j` | Agreement with Lean-QEC | All 162 entries of $H_Z$ equal the packed constant `BB18_Z`. |

See: [MacKay–Mitchison–McFadden], [Kovalev–Pryadko], [Bravyi et al.];
[QECLean BBChainComplex.lean] `bbBoundary_comp`;
[Lean-QEC BB.lean] `BB3_matrix`; [Lean-QEC BB18.lean] `BB18_XZ_orth`;
[Agda GroupConvolution.agda] `On.fiber-sum`.

### Certified Gaussian elimination

[Elimination.agda](src/LinearAlgebra/Binary/Elimination.agda)
reduces any binary matrix to an echelon shape with the same
solutions. [Kernel.agda](src/LinearAlgebra/Binary/Kernel.agda)
parametrizes the kernel by the free coordinates.

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `eliminate : ∀ {m n} (H : Matrix m n) → Reduction H` | $Hx=0\iff x$ fits an echelon shape | Elimination preserves the solution set, in both directions. |
| `count-columns : ∀ {n} (e : Echelon n) → pivots e + free-count e ≡ n` | Rank–nullity | Pivot and free columns partition the columns. |
| `additive : ∀ {n} (e : Echelon n) u v → encode e (u ⊞ v) ≐ (encode e u ⊞ encode e v)` | Linearity | Back-substitution is linear. |
| `Solve.sound : ∀ u → Kernel H (generate u)` | $\mathrm{im}(\mathrm{encode})\subseteq\ker H$ | Every choice of free bits gives a kernel word. |
| `Solve.reconstruct : ∀ x → Kernel H x → generate (coordinates x) ≐ x` | Surjectivity | Every kernel word is generated by its free bits. |
| `Solve.unique : ∀ u → coordinates (generate u) ≐ u` | Injectivity | Free bits are recovered from the generated word. |
| `System.solve? : Dec Solutions` | Decidability of $Hx=s$ | Return a solution, or refute every candidate. |

[InformationSet.agda](src/LinearAlgebra/Binary/InformationSet.agda)
checks a supplied kernel basis `K` with `Orthogonal H K` and identity
entries on the free columns.

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `Basis.Check.independent : ∀ u v → combine u ≐ combine v → u ≐ v` | Linear independence | Distinct coefficients give distinct combinations of rows of `K`. |
| `Basis.Check.spans : ∀ x → Kernel H x → Σ _ (λ u → combine u ≐ x)` | Spanning | Every kernel word is a combination of rows of `K`. |

[Examples.agda](src/LinearAlgebra/Binary/Examples.agda) computes
rank 3 and nullity 4 for the Hamming check.

See: [Prange]; [Mathlib RankNullity.lean]
`LinearMap.finrank_range_add_finrank_ker`;
[Lean-QEC RowspaceKernel.lean] `Matrix.is_ker_for_of_rank_sum_mutually_orth`.

### Distance of CSS codes

[Distance.agda](src/Coding/Distance.agda) defines row-span
membership, the support of a Pauli operator and logical operators.
[LowWeight.agda](src/Coding/LowWeight.agda) enumerates binary words
of bounded weight.

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `outside : ∀ {m n} (H : Matrix m n) v w → Kernel H w → dot w v ≡ true → RowSpan H v → ⊥` | $Hw=0,\ w\cdot v=1\implies v\notin\mathrm{row}(H)$ | An odd-pairing kernel word refutes row-span membership. |
| `sound : ∀ n k p → T (all-small n k p) → ∀ xs → weight xs ≤ k → T (p xs)` | Bounded-weight enumeration | A successful check covers every word of weight at most `k`. |
| `CSS.lower : ∀ d → (∀ v → weight v ≤ d → Kernel Z (lookup v) → RowSpan X (lookup v)) → (∀ v → weight v ≤ d → Kernel X (lookup v) → RowSpan Z (lookup v)) → ∀ x z → Logical x z → N.suc d ≤ weight (support x z)` | Distance lower bound | If every short cycle is a stabilizer, every logical operator is long. |

### BB18 distance and kernel basis

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `lower-four : ∀ x z → Code.Logical x z → 4 N.≤ weight (D.support x z)` ([BB18Distance.agda](src/Coding/BB18Distance.agda)) | $d\ge 4$ | Every logical operator of BB18 has weight at least four. |
| `logical-four : Code.Logical u zeros` | Logical witness | A pure-X operator of weight four is logical. |
| `attains-four : weight (D.support u zeros) ≡ 4` | $d\le 4$ | The witness has weight four. |
| `seven : pivots Solution.e ≡ 7` ([BB18Basis.agda](src/Coding/BB18Basis.agda)) | Rank 7 | Elimination finds seven pivots. |
| `eleven : Solution.nullity ≡ 11` | Nullity 11 | Elimination finds eleven free columns. |
| `kernel-mask : ∀ i j → K i j ≡ packedK i j` | Agreement with Lean-QEC | `K` is the packed constant `BB18_X_ker`. |
| `identity-columns : ∀ i j → K i (position Solution.e j) ≡ delta j i` | Identity minor | `K` restricts to the identity on the free columns. |
| `transfer : ∀ (M : Matrix 9 18) → (∀ i j → M i j ≡ BB.raw i j) → ∀ x → Kernel M x → RowSpan K x` | $\ker H_X=\ker H_Z=\mathrm{row}(K)$ | The rows of `K` span the kernel of each check matrix. |

See: [Gottesman]; [Lean-QEC BB18.lean] `BB18_dist_4`, `BB18_X_ker_rank`,
`BB18_X_ker_is_ker`; [QECLean DistanceX.lean]
`middleColChain_not_mem_boundaries`.

At the pinned Lean-QEC revision `BB18_X_ker_rank` and `BB18_Z_ker_rank`
end in `sorry`. The identity minor `identity-columns` gives the
missing rank bound $11\le\mathrm{rank}(K)$.

### Bounded-distance decoding

[Logical.agda](src/Coding/Logical.agda) decides row-span membership
and logical operators.
[Correction.agda](src/Coding/Correction.agda) and
[BoundedDecoder.agda](src/Coding/BoundedDecoder.agda) prove that
decoding within half the distance recovers the error up to
stabilizers. Here `w x z` is the weight of the support of $X^xZ^z$.

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `span? : ∀ {m n} (H : Matrix m n) v → Dec (RowSpan H v)` | Decidability of $v\in\mathrm{row}(H)$ | Return coefficients, or refute membership. |
| `Checks.logical? : ∀ x z → Dec (Logical x z)` | Decidability of logical operators | Decide whether $X^xZ^z$ is a nontrivial logical operator. |
| `Checks.outside-weight : ∀ d → (∀ v → Kernel Z (lookup v) → (RowSpan X (lookup v) → ⊥) → d ≤ weight v) → (∀ v → Kernel X (lookup v) → (RowSpan Z (lookup v) → ⊥) → d ≤ weight v) → ∀ x z → Logical x z → d ≤ weight (support x z)` | Distance from X and Z distances | Separate bounds for the two sides bound every logical operator. |
| `same-syndrome : ∀ {m n} (H : Matrix m n) (a b : Vec Bool n) → apply H (lookup a) ≐ apply H (lookup b) → Kernel H (lookup (difference a b))` | $Ha=Hb\implies a+b\in\ker H$ | Equal syndromes differ by a cycle. |
| `triangle : ∀ {n} (x z y t : Vec Bool n) → w (difference x y) (difference z t) ≤ w x z + w y t` | Triangle inequality | Pauli weight is subadditive. |
| `Checks.correct-mod-stabilizers : ∀ d → (∀ x z → Logical x z → d ≤ w x z) → ∀ x z y t → apply Z (lookup x) ≐ apply Z (lookup y) → apply X (lookup z) ≐ apply X (lookup t) → w x z + w y t < d → RowSpan X (lookup (difference x y)) × RowSpan Z (lookup (difference z t))` | Correction below the distance | Two errors with equal syndromes and total weight below $d$ differ by a stabilizer. |
| `bounded? : ∀ n k (P : Vec Bool n → Vec Bool n → Set) → (∀ x z → Dec (P x z)) → Dec (Bits P k)` | Bounded search | Decide a property for some Pauli of weight at most `k`. |
| `Decode.correct : ∀ d → (∀ x z → CSS.Logical X Z x z → d ≤ w x z) → ∀ r → r N.+ r N.< d → ∀ x z → w x z ≤ r → Outcome r x z (recover? r (apply Z (lookup x)) (apply X (lookup z)))` | $2r<d\implies$ correction | The decoder succeeds and is correct up to stabilizers. |
| `single-error : BB.Guarantee 1` ([BB18Decoder.agda](src/Coding/BB18Decoder.agda)) | BB18 corrects one error | Every single-qubit Pauli error on BB18 is corrected. |

The guarantees concern binary Pauli errors and syndromes, not
quantum states, noisy measurements or decoding thresholds.

See: [Gottesman]; [Nielsen–Chuang] Section 10.3;
[QECLean CodeDistance.lean] `HasCodeDistance.min_weight`;
[Lean-QEC MLD.lean] (maximum-likelihood decoding of quantum channels).

### Spectral description of bicycle checks

[SpectralCheck.agda](src/Coding/SpectralCheck.agda) works over an
arbitrary commutative ring with a bicharacter table from
agda-finite-fourier.

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `Checks.at-frequency : ∀ p q i → F (syndrome p q) i ≈ F a i * F p i + F b i * F q i` | $\widehat{a*p+b*q}=\hat a\hat p+\hat b\hat q$ | The Fourier transform diagonalizes the checks. |
| `Checks.kernel⇒frequency : ∀ p q → syndrome p q ∼ O → ∀ i → F a i * F p i + F b i * F q i ≈ 0#` | Kernel ⇒ spectral equations | Kernel words satisfy one equation per frequency. |
| `Checks.Fourier.frequency⇒kernel : ∀ p q → (∀ i → F a i * F p i + F b i * F q i ≈ 0#) → syndrome p q ∼ O` | Converse, for invertible $\lvert G\rvert$ | Spectral equations determine the kernel. |
| `Augment.product : ∀ a f → aug (C.convolution op a f) ≈ aug a * aug f` | $\varepsilon(a*f)=\varepsilon(a)\varepsilon(f)$ | Augmentation is multiplicative. |
| `Check.even-cycle : A.aug a ≡ true → A.aug b ≡ true → ∀ p q → Kernel AB.Checks.X (cat p q) → A.aug p xor A.aug q ≡ false` ([Parity.agda](src/Coding/Parity.agda)) | Odd-weight checks ⇒ even cycles | Every X-cycle has even weight. |
| `trivial-character : ∀ {n} (G : Group n) (c : Character G) i → value c i ≡ true` ([CyclicSpectrum.agda](src/Coding/CyclicSpectrum.agda)) | $\mathbb{F}_2^\times=\{1\}$ | Binary characters are trivial. |
| `nilpotent : C.On.difference C2.cyclic epsilon epsilon ≐ zero` | $(1+x)^2=0$ in $\mathbb{F}_2[C_2]$ | The group algebra of an even group is not semisimple. |
| `multiplicative : ∀ a b → encode (cyclic-product a b) ≡ product (encode a) (encode b)` | $\mathbb{F}_2[C_3]\cong\mathbb{F}_2\times\mathbb{F}_4$ | Evaluation at $1$ and $\omega$ is a ring isomorphism (with `left`, `right`, `additive`). |
| `square-zero : A.F.act a a ≐ zero` ([EvenGrid.agda](src/Coding/EvenGrid.agda)) | $a*a=0$ | A nonzero check on the $2\times2$ grid squares to zero. |

See: [Kovalev–Pryadko]; [QECLean BBChainComplex.lean]
`cycle_support_even`; [Agda Pairing.agda] `Table.diagonalizes`.

### Hypergraph products and larger bicycle codes

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `Product.chain : ∀ c i j → boundary₁ (boundary₂ c) i j ≡ false` ([HypergraphProduct.agda](src/Coding/HypergraphProduct.agda)) | $\partial_1\partial_2=0$ | The hypergraph product of any two binary checks is a chain complex. |
| `Torus.boundary-squared` ([BicycleGrid.agda](src/Coding/BicycleGrid.agda)) | Toric code | Products of cyclic incidence matrices give periodic toric checks. |
| `Grid.Code.css` | $H_XH_Z^T=0$ | BB72 ($6\times6$) and BB144 ($12\times6$) are CSS codes. |
| `logical : Code.Logical u zeros` ([BB72Logical.agda](src/Coding/BB72Logical.agda)) | Logical witness | A pure-X operator on BB72 is logical. |
| `six : weight (support u zeros) ≡ 6` | $d\le 6$ | The witness has weight six. |

The BB72 matrices here are not compared entrywise with the Lean-QEC
constants. Lean-QEC proves the lower bound `BB72_dist_6`; the
two bounds are not composed formally.

See: [Tillich–Zémor], [Kitaev], [Bravyi et al.];
[Lean-QEC BB72.lean] `BB72_dist_6`.

### Vector representation and its bridge

`Coding.Vector.*` represents words as `Vec Bool n`, check matrices as
lists of rows and Pauli strings over `{I, X, Y, Z}`, with Boolean
checkers that are evaluated by normalization. The SAT encoding and the
rank certificates below are stated in this representation.
[Bridge.agda](src/Coding/Vector/Bridge.agda) relates it to the
Fin-indexed definitions used elsewhere.

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `word-bits`, `bits-word` | $\mathrm{Vec}\,\mathrm{Bool}\,n\cong(\mathrm{Fin}\,n\to\mathrm{Bool})$ | `lookup` and `tabulate` are inverse. |
| `dot-word : ∀ {n} (a b : V.Bits n) → V.dot a b ≡ dot (word a) (word b)` | Same dot product | The recursive dot product is the finite sum. |
| `lincomb : ∀ {m n} (H : V.Matrix m n) cs → word (V.lincomb H cs) ≐ apply (tr (matrix H)) (word cs)` | $\sum_i c_iH_i=H^Tc$ | A combination of rows is multiplication by the transpose. |
| `weight : ∀ {n} (e : Vec Pauli n) → VF.weight e ≡ w (xs e) (zs e)` | Same Pauli weight | Pauli weight is the weight of the union of the X and Z supports. |
| `Code.distance-to : ∀ d → VD.DistanceAtLeast c d → ∀ x z → Logical x z → d ≤ w x z` | Same distance | The vector distance predicate implies the bound on logical operators. |
| `Code.distance-from : ∀ d → (∀ x z → Logical x z → d ≤ w x z) → VD.DistanceAtLeast c d` | Converse | The two distance predicates are equivalent. |

`Coding.Vector.DistanceCorrection.distance⇒correction` is obtained
from `correct-mod-stabilizers` through this bridge.

### Rank certificates

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `dual-independent : ∀ {m n} (rows : Matrix m n) (mask : Bits m) (duals : Matrix m n) → dualCheck rows mask duals ≡ true → independent rows mask ≡ true` ([DualIndependence.agda](src/Coding/Vector/Rank/DualIndependence.agda)) | Triangular duals ⇒ independence | Dual vectors certify independence without enumeration. |
| `bits-injection-bound` ([Pigeonhole.agda](src/Coding/Vector/Rank/Pigeonhole.agda)) | No injection $\mathbb{F}_2^k\to\mathbb{F}_2^r$ for $k>r$ | Pigeonhole principle for binary vectors. |
| `factorized-upper : ∀ {m n r} (rows : Matrix m n) (basis : Matrix r n) (coefficients : Matrix m r) → ((i : Fin.Fin m) → lookup rows i ≡ lincomb basis (lookup coefficients i)) → rank rows ≤ r` ([Factorization.agda](src/Coding/Vector/Rank/Factorization.agda)) | $H=CB\implies\mathrm{rank}\,H\le r$ | A factorization bounds the rank. |
| `rankCheck-sound : ∀ {m n r} (rows : Matrix m n) (cert : RankCertificate n m r) → rankCheck rows cert ≡ true → rank rows ≡ r` ([Dual.agda](src/Coding/Vector/Rank/Dual.agda)) | Exact rank | A checked certificate determines the rank. |
| `checkDistance-sound : ∀ {n rx rz} (c : Code n rx rz) (k d : ℕ) (w : Vec Pauli n) → checkDistance c k d w ≡ true → Verified c k d w` ([DistanceCertificate.agda](src/Coding/Vector/DistanceCertificate.agda)) | $[[n,k,d]]$ certificate | Commutation, $k$, distance and correction from one check. |
| `steane-verified : Verified steane 1 3 logicalX` ([Steane.agda](src/Coding/Vector/Examples/Steane.agda)) | $[[7,1,3]]$ | The Steane code. |
| `rl-rank-x`, `rl-lower`, `rl-witness` ([RL13.agda](src/Coding/Vector/Examples/RL13.agda)) | $[[13,1,4]]$ | DM13 of Su et al. |
| `preprint-rejected : commutes preprint ≡ false` ([RL13Preprint.agda](src/Coding/Vector/Examples/RL13Preprint.agda)) | Non-commuting checks | The arXiv v2 matrices of DM13 do not define a CSS code. |

See: [Steane]; [Su et al.]; [Lean-QEC RowspaceKernel.lean]
`Matrix.rank_le_of_submatrix_independent`.

### Separation and SAT-based distance bounds

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `separate : ∀ v → (RowSpan H v → ⊥) → Separator v` ([Separation.agda](src/Coding/Separation.agda)) | $v\notin\mathrm{row}(H)\implies\exists u\in\ker H,\ u\cdot v=1$ | Nonmembership has a separating kernel vector. |
| `unsat : ∀ {n} {axioms : List (Clause n)} (p : Proof axioms) → check p ≡ true → (a : Bits n) → formulaValue a axioms ≡ true → ⊥` ([Resolution.agda](src/Sat/Resolution.agda)) | Soundness of resolution | A checked refutation leaves no satisfying assignment. |
| `For.low-error⇒satisfiable : (e : Vec Pauli n) → weight e < d → logical c e ≡ true → Σ (Bits numVars) (λ a → Sat.formulaValue a cssCNF ≡ true)` ([CSSCNF.agda](src/Sat/CSSCNF.agda)) | Encoding soundness | Every logical operator of weight below $d$ satisfies the generated CNF. |
| `For.resolution⇒distance : (p : Sat.Proof cssCNF) → Sat.check p ≡ true → DistanceAtLeast c d` | Refutation ⇒ $d$ lower bound | A checked refutation proves the distance bound. |
| `checked-refutation⇒verified` ([RankedCSS.agda](src/Sat/RankedCSS.agda)) | $[[n,k,d]]$ certificate | Rank certificates, a refutation and a witness give `Verified`. |

See: [Robinson], [Tseitin]; [Lean-QEC BitVecSATToDist.lean]
`lt_dist_sat_sound`, `bitvec_sat_translation_correct`.

### Vector decoders and logical cosets

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `decode?-from-distance : ∀ {n rx rz} (c : Code n rx rz) (d t : ℕ) → DistanceAtLeast c d → 2 * t < d → (e : Vec Pauli n) → weight e ≤ t → Σ (Vec Pauli n) (λ r → (decode? c t (synX c e) (synZ c e) ≡ just r) × StabilizerWitness c (difference r e))` ([DistanceDecoder.agda](src/Coding/Vector/DistanceDecoder.agda)) | $2t<d\implies$ correction | The search decoder corrects every error of weight at most $t$ up to stabilizers. |
| `steane-decodes-X`, `steane-decodes-Y`, `steane-decodes-Z` ([Decoder.agda](src/Coding/Vector/Examples/Decoder.agda)) | Executable decoding | Single-qubit errors on the Steane code are recovered exactly. |
| `cover2-sound` ([QuotientCover.agda](src/Coding/Vector/QuotientCover.agda)) | $\ker H_Z\subseteq\mathrm{row}(H_X)\cup(\ell+\mathrm{row}(H_X))$ | For $k=1$, every X-cycle is a stabilizer or lies in the coset of $\ell$. |
| `steane-partition`, `rl-partition` ([Cosets.agda](src/Coding/Vector/Examples/Cosets.agda)) | Two logical classes | Checked for the Steane code and DM13. |
| `reject-wrong-k`, `reject-wrong-distance` ([Reject.agda](src/Coding/Vector/Examples/Reject.agda)) | Rejected claims | The checker rejects wrong parameters. |

This decoder and `Coding.BoundedDecoder` implement the same
specification over the two representations; see [DECISIONS.md](DECISIONS.md).

## Tutorials

See [TUTORIALS.md](TUTORIALS.md).

## References

### Mathematical literature

- A. R. [Calderbank–Shor], *Good Quantum Error-Correcting Codes Exist* (1996).
- A. M. [Steane], *Multiple-Particle Interference and Quantum Error Correction* (1996).
- D. [Gottesman], *Stabilizer Codes and Quantum Error Correction* (1997).
- M. A. Nielsen, I. L. Chuang, [Nielsen–Chuang], *Quantum Computation and Quantum Information* (2010).
- R. W. [Hamming], *Error Detecting and Error Correcting Codes* (1950).
- D. J. C. MacKay, G. Mitchison, P. L. McFadden, [MacKay–Mitchison–McFadden], *Sparse-Graph Codes for Quantum Error Correction* (2004).
- A. A. Kovalev, L. P. Pryadko, [Kovalev–Pryadko], *Quantum Kronecker Sum-Product Low-Density Parity-Check Codes with Finite Rate* (2013).
- E. [Prange], *The Use of Information Sets in Decoding Cyclic Codes* (1962).
- J.-P. Tillich, G. Zémor, [Tillich–Zémor], *Quantum LDPC Codes with Positive Rate and Minimum Distance Proportional to the Square Root of the Blocklength* (2014).
- A. Yu. [Kitaev], *Fault-Tolerant Quantum Computation by Anyons* (2003).
- J. A. [Robinson], *A Machine-Oriented Logic Based on the Resolution Principle* (1965).
- G. S. [Tseitin], *On the Complexity of Derivation in Propositional Calculus* (1968; English translation 1983).
- Su et al., [Su et al.], *Discovery of Optimal Quantum Codes via Reinforcement Learning* (2025).
- S. Bravyi et al., [Bravyi et al.], *High-Threshold and Low-Overhead Fault-Tolerant Quantum Memory* (2024).

### Related formalizations

- [QECLean SymplecticInner.lean] - binary symplectic commutation.
- [QECLean BBChainComplex.lean] - bicycle codes as chain complexes.
- [Lean-QEC CSS.lean] - CSS codes from orthogonal matrices.
- [Lean-QEC BinSymp.lean] - binary symplectic representation of Pauli operators.
- [Lean-QEC SyndromeAction.lean] - syndrome and Pauli action.
- [Lean-QEC RowspaceKernel.lean] - kernel bases from rank and orthogonality.
- [Mathlib RankNullity.lean] - the rank–nullity theorem.
- [QECLean DistanceX.lean] - nonmembership in a boundary space by an odd pairing.
- [QECLean CodeDistance.lean] - code distance of stabilizer codes.
- [Lean-QEC MLD.lean] - maximum-likelihood decoders.
- [Lean-QEC BB72.lean] - the BB72 instance and its distance lower bound.
- [Lean-QEC BitVecSATToDist.lean] - distance bounds from bit-vector SAT queries.
- [Lean-QEC BB.lean] - bivariate bicycle matrices from cyclic shifts.
- [Lean-QEC BB18.lean] - the BB18 instance with packed check matrices.

### Reused mathematics

- [Agda Pairing.agda] - Fourier diagonalization of group-algebra convolution. Imported from agda-finite-fourier.
- [Agda GroupConvolution.agda] - group convolution as a sum over translations. Imported from agda-finite-fourier.
- [Agda FiniteSums.agda] - finite sums, linearity, exchange of summation and Kronecker delta. Imported from agda-finite-fourier.
- [Agda Bool Properties.agda] - Boolean ring structure.
- [Agda Fin Properties.agda] - constructive finite existential and universal decision procedures.

[Calderbank–Shor]: https://doi.org/10.1103/PhysRevA.54.1098
[Steane]: https://arxiv.org/abs/quant-ph/9601029
[Gottesman]: https://arxiv.org/abs/quant-ph/9705052
[QECLean SymplecticInner.lean]: https://github.com/Stavan-Jain/QECLean/blob/47876ae4e0e204e850ae30993d12a3c22c6e4511/QEC/Stabilizer/Foundations/BinarySymplectic/SymplecticInner.lean
[QECLean BBChainComplex.lean]: https://github.com/Stavan-Jain/QECLean/blob/47876ae4e0e204e850ae30993d12a3c22c6e4511/QEC/Stabilizer/Framework/Homological/BBChainComplex.lean
[Lean-QEC CSS.lean]: https://github.com/VerifiedQC/Lean-QEC/blob/3ecc50283caaa257c9da3a000ab57c5401039e2e/LeanQEC/Stabilizer/CSS.lean
[Lean-QEC BinSymp.lean]: https://github.com/VerifiedQC/Lean-QEC/blob/3ecc50283caaa257c9da3a000ab57c5401039e2e/LeanQEC/Stabilizer/BinSymp.lean
[Lean-QEC SyndromeAction.lean]: https://github.com/VerifiedQC/Lean-QEC/blob/3ecc50283caaa257c9da3a000ab57c5401039e2e/LeanQEC/Decoding/SyndromeAction.lean
[Agda FiniteSums.agda]: https://github.com/verify-right/agda-finite-fourier/blob/bfab5e9732f0129e5152ee2810161a280a9d5dfa/src/Algebra/FiniteSums.agda
[Agda Bool Properties.agda]: https://github.com/agda/agda-stdlib/blob/v2.4.1/src/Data/Bool/Properties.agda
[Hamming]: https://doi.org/10.1002/j.1538-7305.1950.tb00463.x
[Agda Fin Properties.agda]: https://github.com/agda/agda-stdlib/blob/v2.4.1/src/Data/Fin/Properties.agda
[MacKay–Mitchison–McFadden]: https://doi.org/10.1109/TIT.2004.834737
[Kovalev–Pryadko]: https://doi.org/10.1103/PhysRevA.88.012311
[Bravyi et al.]: https://doi.org/10.1038/s41586-024-07107-7
[Lean-QEC BB.lean]: https://github.com/VerifiedQC/Lean-QEC/blob/3ecc50283caaa257c9da3a000ab57c5401039e2e/LeanQEC/Stabilizer/BB.lean
[Lean-QEC BB18.lean]: https://github.com/VerifiedQC/Lean-QEC/blob/3ecc50283caaa257c9da3a000ab57c5401039e2e/LeanQEC/Stabilizer/Examples/BB/BB18.lean
[Agda GroupConvolution.agda]: https://github.com/verify-right/agda-finite-fourier/blob/bfab5e9732f0129e5152ee2810161a280a9d5dfa/src/Fourier/GroupConvolution.agda
[Prange]: https://doi.org/10.1109/TIT.1962.1057777
[Lean-QEC RowspaceKernel.lean]: https://github.com/VerifiedQC/Lean-QEC/blob/3ecc50283caaa257c9da3a000ab57c5401039e2e/LeanQEC/LinearAlgebra/RowspaceKernel.lean
[Mathlib RankNullity.lean]: https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean
[QECLean DistanceX.lean]: https://github.com/Stavan-Jain/QECLean/blob/47876ae4e0e204e850ae30993d12a3c22c6e4511/QEC/Stabilizer/Codes/RotatedSurface/DistanceX.lean
[Nielsen–Chuang]: https://doi.org/10.1017/CBO9780511976667
[QECLean CodeDistance.lean]: https://github.com/Stavan-Jain/QECLean/blob/47876ae4e0e204e850ae30993d12a3c22c6e4511/QEC/Stabilizer/Framework/Core/Logical/CodeDistance.lean
[Lean-QEC MLD.lean]: https://github.com/VerifiedQC/Lean-QEC/blob/3ecc50283caaa257c9da3a000ab57c5401039e2e/LeanQEC/Decoding/MLD.lean
[Agda Pairing.agda]: https://github.com/verify-right/agda-finite-fourier/blob/bfab5e9732f0129e5152ee2810161a280a9d5dfa/src/Fourier/Pairing.agda
[Tillich–Zémor]: https://doi.org/10.1109/TIT.2013.2292061
[Kitaev]: https://doi.org/10.1016/S0003-4916(02)00018-0
[Lean-QEC BB72.lean]: https://github.com/VerifiedQC/Lean-QEC/blob/3ecc50283caaa257c9da3a000ab57c5401039e2e/LeanQEC/Stabilizer/Examples/BB/BB72.lean
[Su et al.]: https://doi.org/10.1103/PhysRevApplied.23.034048
[Robinson]: https://doi.org/10.1145/321250.321253
[Tseitin]: https://doi.org/10.1007/978-3-642-81955-1_28
[Lean-QEC BitVecSATToDist.lean]: https://github.com/VerifiedQC/Lean-QEC/blob/3ecc50283caaa257c9da3a000ab57c5401039e2e/LeanQEC/Stabilizer/BitVecSATToDist.lean
