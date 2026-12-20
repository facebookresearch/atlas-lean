/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Probability.PMF
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.ReduceModChar

/-!
# Oil-and-vinegar quadratic maps and the UOV trapdoor

Fix a field $F$ and natural numbers $v$ and $o$, and index the coordinates of $F^{v+o}$ and the
variables of the polynomial ring by the disjoint union of $\{0, \dots, v - 1\}$, the vinegar
indices (`Sum.inl i`), and $\{0, \dots, o - 1\}$, the oil indices (`Sum.inr j`); write
$x = (x_V, x_O)$. An oil-and-vinegar polynomial is a homogeneous quadratic polynomial with no
monomial in two oil variables. The UOV central map $\mathcal{F} = (f_1, \dots, f_o)$ consists of
$o$ such polynomials, and the public map is $\mathcal{P} = \mathcal{F} \circ T$ for an invertible
matrix $T$. Each $f_k$ vanishes on the oil subspace $\{x_V = 0\}$, so $\mathcal{P}$ vanishes on the
secret subspace $\mathcal{O} = T^{-1}(\{x_V = 0\})$, of dimension $o$.

UOV version 3.0 describes the secret subspace as the column space of $\binom{O}{I_o}$ for a matrix
$O \in F^{v \times o}$ (`oilSpace O`), and each public polynomial by an upper-triangular block
matrix: $p(x) = x^T \begin{pmatrix} P^{(1)} & P^{(2)} \\ 0 & P^{(3)} \end{pmatrix} x$. Given
$P^{(1)}$ and $P^{(2)}$, exactly one upper-triangular $P^{(3)}$ makes $p$ vanish on that column
space. The fields of UOV 3.0 are $\mathbb{F}_{16} = \mathbb{F}_2[X]/(X^4 + X + 1)$ and
$\mathbb{F}_{256} = \mathbb{F}_2[X]/(X^8 + X^4 + X^3 + X + 1)$.

## Main definitions

* `IsOilVinegar f`: `f` is an oil-and-vinegar polynomial.
* `oilSubspace v o F`: the oil subspace $\{x_V = 0\}$.
* `centralMap f` and `publicMap f T`: the central map $\mathcal{F}$ of a family
  $f = (f_1, \dots, f_o)$ and the public map $\mathcal{F} \circ T$.
* `secretSubspace T`: the secret subspace $T^{-1}(\{x_V = 0\})$.
* `keyGen`: UOV key generation over a finite field, as a distribution on key pairs.
* `oilSpace O`: the column space of $\binom{O}{I_o}$.
* `F16` and `F256`: the quotients $\mathbb{F}_2[X]/(X^4 + X + 1)$ and
  $\mathbb{F}_2[X]/(X^8 + X^4 + X^3 + X + 1)$.

## Main results

* `isOilVinegar_iff`: oil-and-vinegar polynomials are the polynomials
  $\sum_{i, j < v} \alpha_{ij} x_i x_j + \sum_{i < v, j < o} \beta_{ij} x_i x_{v+j}$.
* `eval_eq_zero_of_mem_oilSubspace`: every oil-and-vinegar polynomial vanishes on the oil subspace.
* `publicMap_eq_zero_and_finrank_secretSubspace`: the public map vanishes on the secret subspace,
  which has dimension $o$.
* `oilSpace_eq_secretSubspace_and_finrank`: the column space of $\binom{O}{I_o}$ is the secret
  subspace of $\begin{pmatrix} I_v & -O \\ 0 & I_o \end{pmatrix}$, so it has dimension $o$.
* `existsUnique_blockTriangular_eq_zero_on_oilSpace`: exactly one upper-triangular $P^{(3)}$ makes
  $p$ vanish on the column space of $\binom{O}{I_o}$.
* `eq_zero_on_oilSpace_iff_eq_upper`: it is $\mathrm{Upper}(-O^T P^{(1)} O - O^T P^{(2)})$.
* `irreducible_and_natCard_F16_F256`: the two moduli are irreducible, so $\mathbb{F}_{16}$ and
  $\mathbb{F}_{256}$ are fields with $16$ and $256$ elements.

## Implementation notes

The specification numbers the variables $x_1, \dots, x_n$, $n = v + m$, with $x_1, \dots, x_v$
the vinegar variables and $x_{v+1}, \dots, x_n$ the oil variables, and works over a finite field
$\mathbb{F}_q$ (Section 2.1, p. 7) with $m$ polynomials; its original UOV scheme takes $n > 2m$
(Section 2.3, p. 9). Here the variables are indexed by `Fin v ⊕ Fin o`, numbered from $0$ in each
block, the number of polynomials is $o = m$, the definitions and the algebraic results hold over
any field, and $v$ and $o$ are arbitrary. It writes each OV-polynomial as
$f(x_1, \dots, x_n) = \sum_{i=1}^{v} \sum_{j=i}^{n} \alpha_{ij} x_i x_j$ (Section 2.3, p. 10);
`IsOilVinegar` asks for homogeneity of degree $2$ and no monomial in two oil variables, and
`isOilVinegar_iff` shows that these are the same polynomials. Its oil space is
$\mathcal{O} = \mathrm{span}(T^{-1}(e_{v+1}), \dots, T^{-1}(e_n))$ (Section 3.1, p. 11), the
preimage under $T$ of the span of $e_{v+1}, \dots, e_n$, which is $\{x_V = 0\}$.

The specification takes $T$ to be an invertible linear transformation of $\mathbb{F}_q^n$ chosen
uniformly at random, and the $m$ OV-polynomials uniformly at random (Figure 1, p. 9); `keyGen`
draws $T$ uniformly from the invertible matrices and the family $(f_1, \dots, f_o)$ uniformly from
the finite set of families of oil-and-vinegar polynomials, so the $f_k$ are independent and
uniform. Maps are functions on $F^{v+o}$: $\mathcal{F}(x) = (f_1(x), \dots, f_o(x))$ and
$T x$ is the matrix-vector product.

For a square matrix $M$ over $F$, $\mathrm{Upper}(M)$ (`upper`) is the upper-triangular matrix with
$\mathrm{Upper}(M)_{ii} = M_{ii}$ and $\mathrm{Upper}(M)_{ij} = M_{ij} + M_{ji}$ for $i < j$; the
specification defines it as the unique upper-triangular $M'$ with $M' - M$ alternating
(Section 3.1, p. 12). Upper-triangular means `Matrix.BlockTriangular` with respect to the identity
of `Fin o`. The specification writes the public polynomials of UOV 3.0 as $x^T P_i x$ with
$P^{(1)}_i$ and $P^{(3)}_i$ upper-triangular; the uniqueness of $P^{(3)}$ holds for every
$P^{(1)}$.

## References

* W. Beullens, M.-S. Chen, J. Ding, B. Gong, M. J. Kannwischer, J. Patarin, B.-Y. Peng,
  D. Schmidt, C.-J. Shih, C. Tao and B.-Y. Yang, *UOV: Unbalanced Oil and Vinegar, Algorithm
  Specifications and Supporting Documentation*, Version 3.0, 30 August 2026: Section 2.1
  (p. 7), Section 2.3 (pp. 8–10, Figure 1), Section 3.1 (pp. 11–13) and Section 3.3 (p. 19).
-/

@[expose] public section

namespace Cslib.Crypto.Signatures.UOV

open Matrix

variable {F : Type*} [Field F] {v o : ℕ}

section Maps

open MvPolynomial

/-! ### Oil-and-vinegar polynomials -/

/-- **Oil-and-vinegar polynomial.** Let $F$ be a field and $v, o$ natural numbers, and index the
variables by the vinegar indices $i < v$ (`Sum.inl i`) and the oil indices $j < o$
(`Sum.inr j`). A polynomial $f$ over $F$ is an oil-and-vinegar polynomial if it is homogeneous of
degree $2$ and has no oil–oil monomial: every monomial with a nonzero coefficient contains a
vinegar variable.

Source: introduced here, for the oil-vinegar polynomials (OV-polynomials) of W. Beullens et al.,
*UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting Documentation*,
Version 3.0, 2026 (Section 2.3, p. 10), which are stated there over a finite field
$\mathbb{F}_q$, with $v = n - m$ vinegar and $m$ oil variables and $n > 2m$ (Section 2.1, p. 7;
Section 2.3, pp. 9–10). -/
def IsOilVinegar (f : MvPolynomial (Fin v ⊕ Fin o) F) : Prop :=
  f.IsHomogeneous 2 ∧ ∀ m ∈ f.support, ∃ i : Fin v, m (Sum.inl i) ≠ 0

-- The products `x_i x_w` of a vinegar variable `x_i` and any variable `x_w`.
private noncomputable def ovGen (p : Fin v × (Fin v ⊕ Fin o)) : MvPolynomial (Fin v ⊕ Fin o) F :=
  X (Sum.inl p.1) * X p.2

-- The oil-and-vinegar polynomials, as a submodule.
private noncomputable def ovSubmodule (v o : ℕ) (F : Type*) [Field F] :
    Submodule F (MvPolynomial (Fin v ⊕ Fin o) F) :=
  homogeneousSubmodule (Fin v ⊕ Fin o) F 2 ⊓
    restrictSupport F {m : Fin v ⊕ Fin o →₀ ℕ | ∃ i : Fin v, m (Sum.inl i) ≠ 0}

private theorem mem_ovSubmodule {f : MvPolynomial (Fin v ⊕ Fin o) F} :
    f ∈ ovSubmodule v o F ↔ IsOilVinegar f := by
  simp only [ovSubmodule, Submodule.mem_inf, mem_homogeneousSubmodule, mem_restrictSupport_iff,
    IsOilVinegar, Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq]

private theorem X_mul_X_eq_monomial (a b : Fin v ⊕ Fin o) :
    (X a * X b : MvPolynomial (Fin v ⊕ Fin o) F) =
      monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  simp [X]

private theorem span_ovGen_le :
    Submodule.span F (Set.range (ovGen (F := F) (v := v) (o := o))) ≤ ovSubmodule v o F := by
  rw [Submodule.span_le]
  rintro _ ⟨⟨i, w⟩, rfl⟩
  rw [SetLike.mem_coe, mem_ovSubmodule]
  refine ⟨by simpa [ovGen] using (isHomogeneous_X F (Sum.inl i)).mul (isHomogeneous_X F w), ?_⟩
  intro m hm
  rw [ovGen, X_mul_X_eq_monomial] at hm
  rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
  exact ⟨i, by simp⟩

-- Oil-and-vinegar polynomials are the linear combinations of the products `x_i x_w`, `i < v`.
private theorem isOilVinegar_iff_mem_span (f : MvPolynomial (Fin v ⊕ Fin o) F) :
    IsOilVinegar f ↔ f ∈ Submodule.span F (Set.range (ovGen (F := F) (v := v) (o := o))) := by
  refine ⟨fun hf => ?_, fun hf => mem_ovSubmodule.mp (span_ovGen_le hf)⟩
  obtain ⟨hh, hs⟩ := hf
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  obtain ⟨i, hi⟩ := hs m hm
  have hdeg : m.degree = 2 := by
    rw [Finsupp.degree_eq_weight_one]
    exact hh (mem_support_iff.mp hm)
  have hle : Finsupp.single (Sum.inl i) 1 ≤ m := by
    intro w
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact Nat.one_le_iff_ne_zero.mpr hi
    · exact Nat.zero_le _
  obtain ⟨w, hw⟩ : ∃ w, Finsupp.single w 1 = m - Finsupp.single (Sum.inl i) 1 := by
    have h1 : (m - Finsupp.single (Sum.inl i) 1).degree = 1 := by
      have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
      rw [map_add, Finsupp.degree_single, hdeg] at h
      omega
    have : m - Finsupp.single (Sum.inl i) 1 ∈ Set.range fun a => Finsupp.single a 1 := by
      rw [Finsupp.range_single_one]
      exact h1
    exact this
  have hm' : m = Finsupp.single (Sum.inl i) 1 + Finsupp.single w 1 := by
    rw [hw, add_tsub_cancel_of_le hle]
  have : monomial m (f.coeff m) = f.coeff m • ovGen (i, w) := by
    rw [ovGen, X_mul_X_eq_monomial, smul_monomial, smul_eq_mul, mul_one, ← hm']
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, w), rfl⟩)

/-- **Oil-and-vinegar polynomials in coordinates.** Let $F$ be a field, and write $x_i$ for the
vinegar variable `X (Sum.inl i)`, $i < v$, and $x_{v+j}$ for the oil variable `X (Sum.inr j)`,
$j < o$. A polynomial $f$ over $F$ is an oil-and-vinegar polynomial, homogeneous of degree $2$
with no oil–oil monomial, if and only if there are $\alpha \in F^{v \times v}$ and
$\beta \in F^{v \times o}$ with
$$f = \sum_{i, j < v} \alpha_{ij} x_i x_j + \sum_{i < v,\, j < o} \beta_{ij} x_i x_{v+j}.$$

Source: W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and
Supporting Documentation*, Version 3.0, 2026, Section 2.3, p. 10, which writes each OV-polynomial
over $\mathbb{F}_q$ as $\sum_{i=1}^{v} \sum_{j=i}^{n} \alpha_{ij} x_i x_j$ and notes that the oil
variables never mix with oil variables. -/
theorem isOilVinegar_iff (f : MvPolynomial (Fin v ⊕ Fin o) F) :
    IsOilVinegar f ↔ ∃ (α : Fin v → Fin v → F) (β : Fin v → Fin o → F),
      f = ∑ i, ∑ j, C (α i j) * X (Sum.inl i) * X (Sum.inl j) +
        ∑ i, ∑ j, C (β i j) * X (Sum.inl i) * X (Sum.inr j) := by
  rw [isOilVinegar_iff_mem_span, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun i j => c (i, Sum.inl j), fun i j => c (i, Sum.inr j), ?_⟩
    simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, ovGen, smul_eq_C_mul, mul_assoc,
      Finset.sum_add_distrib]
  · rintro ⟨α, β, rfl⟩
    refine ⟨fun p => Sum.elim (α p.1) (β p.1) p.2, ?_⟩
    simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, ovGen, smul_eq_C_mul, mul_assoc,
      Finset.sum_add_distrib, Sum.elim_inl, Sum.elim_inr]

private theorem isOilVinegar_zero : IsOilVinegar (0 : MvPolynomial (Fin v ⊕ Fin o) F) :=
  ⟨isHomogeneous_zero _ _ _, by simp⟩

instance : Nonempty {f : MvPolynomial (Fin v ⊕ Fin o) F // IsOilVinegar f} :=
  ⟨⟨0, isOilVinegar_zero⟩⟩

-- Over a finite field there are finitely many oil-and-vinegar polynomials.
instance [Finite F] : Finite {f : MvPolynomial (Fin v ⊕ Fin o) F // IsOilVinegar f} := by
  have : Module.Finite F (Submodule.span F (Set.range (ovGen (F := F) (v := v) (o := o)))) :=
    Module.Finite.span_of_finite F (Set.finite_range _)
  have : Finite (Submodule.span F (Set.range (ovGen (F := F) (v := v) (o := o)))) :=
    Module.finite_of_finite F
  exact Finite.of_equiv _ (Equiv.subtypeEquivRight fun f => (isOilVinegar_iff_mem_span f).symm)

/-! ### The oil subspace -/

/-- **Oil subspace.** For a field $F$ and natural numbers $v$ and $o$, the oil subspace of
$F^{v+o}$, whose coordinates $x = (x_V, x_O)$ are indexed by the vinegar indices $i < v$
(`Sum.inl i`) and the oil indices $j < o$ (`Sum.inr j`), is $\{x : x_V = 0\}$.

Source: introduced here, for the case $\mathcal{T} = I$ of the oil space of the original UOV
scheme in W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and
Supporting Documentation*, Version 3.0, 2026 (Section 3.1, p. 11), the span of the inverse images
$\mathcal{T}^{-1}(e_{v+1}), \dots, \mathcal{T}^{-1}(e_n)$ of the oil basis vectors, which is stated
there over a finite field $\mathbb{F}_q$, with $n > 2m$ (Section 2.1, p. 7; Section 2.3, p. 9;
Section 3.1, p. 11). -/
def oilSubspace (v o : ℕ) (F : Type*) [Field F] : Submodule F (Fin v ⊕ Fin o → F) :=
  LinearMap.ker (LinearMap.funLeft F F (Sum.inl : Fin v → Fin v ⊕ Fin o))

theorem mem_oilSubspace {x : Fin v ⊕ Fin o → F} :
    x ∈ oilSubspace v o F ↔ ∀ i, x (Sum.inl i) = 0 := by
  simp [oilSubspace, funext_iff, LinearMap.funLeft]

private theorem finrank_oilSubspace : Module.finrank F (oilSubspace v o F) = o := by
  have hs : Function.Surjective (LinearMap.funLeft F F (Sum.inl : Fin v → Fin v ⊕ Fin o)) :=
    LinearMap.funLeft_surjective_of_injective _ _ _ Sum.inl_injective
  have h := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.funLeft F F (Sum.inl : Fin v → Fin v ⊕ Fin o))
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h
  unfold oilSubspace
  omega

/-- **Oil-and-vinegar polynomials vanish on the oil subspace.** Let $F$ be a field and $f$ an
oil-and-vinegar polynomial over $F$ in the vinegar variables $x_V$ and the oil variables $x_O$.
Then $f(x) = 0$ for every $x \in F^{v+o}$ with $x_V = 0$.

Source: derived here. W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm
Specifications and Supporting Documentation*, Version 3.0, 2026, Section 2.3, p. 10, defines the
OV-polynomials, in which oil variables never mix with oil variables. -/
theorem eval_eq_zero_of_mem_oilSubspace {f : MvPolynomial (Fin v ⊕ Fin o) F}
    (hf : IsOilVinegar f) {x : Fin v ⊕ Fin o → F} (hx : x ∈ oilSubspace v o F) :
    eval x f = 0 := by
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨i, hi⟩ := hf.2 m hm
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) ?_)
  rw [mem_oilSubspace.mp hx i, zero_pow hi]

/-! ### The central map, the public map and the secret subspace -/

/-- **UOV central map.** For a field $F$ and polynomials $f_1, \dots, f_o$ over $F$ in the
variables $x = (x_V, x_O)$, indexed by `Fin v ⊕ Fin o`, the central map is
$\mathcal{F} : F^{v+o} \to F^o$, $\mathcal{F}(x) = (f_1(x), \dots, f_o(x))$.

Source: introduced here, for the central map $\mathcal{F}$ of the original UOV scheme in
W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting
Documentation*, Version 3.0, 2026 (Section 2.3, pp. 9–10, Figure 1), which is stated there over a
finite field $\mathbb{F}_q$, for $m$ oil-vinegar polynomials in $n > 2m$ variables (Section 2.1,
p. 7; Section 2.3, pp. 9–10). -/
def centralMap (f : Fin o → MvPolynomial (Fin v ⊕ Fin o) F) (x : Fin v ⊕ Fin o → F) :
    Fin o → F :=
  fun k => eval x (f k)

/-- **UOV public map.** For a field $F$, polynomials $f_1, \dots, f_o$ over $F$ in the variables
$x = (x_V, x_O)$, indexed by `Fin v ⊕ Fin o`, and an invertible matrix $T$ over $F$ with rows and
columns indexed by `Fin v ⊕ Fin o`, the public map is
$\mathcal{P} = \mathcal{F} \circ T : F^{v+o} \to F^o$, $x \mapsto \mathcal{F}(T x)$, where
$\mathcal{F}$ is the central map of $f_1, \dots, f_o$.

Source: introduced here, for the public map $\mathcal{P} = \mathcal{F} \circ \mathcal{T}$ of the
original UOV scheme in W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm
Specifications and Supporting Documentation*, Version 3.0, 2026 (Section 2.3, p. 9, Figure 1),
which is stated there over a finite field $\mathbb{F}_q$, for the central map $\mathcal{F}$ of
$m$ oil-vinegar polynomials in $n > 2m$ variables and an invertible linear transformation
$\mathcal{T}$ of $\mathbb{F}_q^n$ (Section 2.1, p. 7; Section 2.3, pp. 9–10). -/
def publicMap (f : Fin o → MvPolynomial (Fin v ⊕ Fin o) F) (T : GL (Fin v ⊕ Fin o) F) :
    (Fin v ⊕ Fin o → F) → Fin o → F :=
  centralMap f ∘ fun x => (T : Matrix (Fin v ⊕ Fin o) (Fin v ⊕ Fin o) F) *ᵥ x

/-- **Secret subspace of UOV.** For a field $F$ and an invertible matrix $T$ over $F$ with rows and
columns indexed by `Fin v ⊕ Fin o`, the secret subspace is the preimage under $T$ of the oil
subspace, $\mathcal{O} = T^{-1}(\{x_V = 0\}) = \{x \in F^{v+o} : (T x)_V = 0\}$.

Source: introduced here, for the oil space of the original UOV scheme in W. Beullens et al.,
*UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting Documentation*,
Version 3.0, 2026 (Section 3.1, p. 11), the span of the inverse images
$\mathcal{T}^{-1}(e_{v+1}), \dots, \mathcal{T}^{-1}(e_n)$ of the oil basis vectors, which is stated
there over a finite field $\mathbb{F}_q$, for an invertible linear transformation $\mathcal{T}$ of
$\mathbb{F}_q^n$ with $n > 2m$ (Section 2.1, p. 7; Section 2.3, pp. 9–10; Section 3.1, p. 11). -/
def secretSubspace (T : GL (Fin v ⊕ Fin o) F) : Submodule F (Fin v ⊕ Fin o → F) :=
  (oilSubspace v o F).comap (Matrix.toLin' (T : Matrix (Fin v ⊕ Fin o) (Fin v ⊕ Fin o) F))

private theorem finrank_secretSubspace (T : GL (Fin v ⊕ Fin o) F) :
    Module.finrank F (secretSubspace T) = o := by
  let e : (Fin v ⊕ Fin o → F) ≃ₗ[F] (Fin v ⊕ Fin o → F) :=
    Matrix.toLinearEquiv' (T : Matrix (Fin v ⊕ Fin o) (Fin v ⊕ Fin o) F) (Units.invertible T)
  have : secretSubspace T = (oilSubspace v o F).comap (e : _ →ₗ[F] _) := rfl
  rw [this, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, finrank_oilSubspace]

/-- **The UOV public map vanishes on its secret subspace.** Let $F$ be a field,
$f_1, \dots, f_o$ oil-and-vinegar polynomials over $F$ in the variables $x = (x_V, x_O)$, and $T$
an invertible matrix over $F$ with rows and columns indexed by `Fin v ⊕ Fin o`. Then the public map
$\mathcal{P} = \mathcal{F} \circ T$ vanishes on the secret subspace
$\mathcal{O} = T^{-1}(\{x_V = 0\})$, and $\mathcal{O}$ has dimension $o$.

Source: derived here. W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm
Specifications and Supporting Documentation*, Version 3.0, 2026, Section 3.1, p. 11, calls
$\mathrm{span}(T^{-1}(e_{v+1}), \dots, T^{-1}(e_n))$ the oil space, and p. 12 describes the
public polynomials of UOV 3.0 as polynomials that vanish on it. -/
theorem publicMap_eq_zero_and_finrank_secretSubspace (f : Fin o → MvPolynomial (Fin v ⊕ Fin o) F)
    (hf : ∀ k, IsOilVinegar (f k)) (T : GL (Fin v ⊕ Fin o) F) :
    (∀ x ∈ secretSubspace T, publicMap f T x = 0) ∧
      Module.finrank F (secretSubspace T) = o := by
  refine ⟨fun x hx => funext fun k => ?_, finrank_secretSubspace T⟩
  exact eval_eq_zero_of_mem_oilSubspace (hf k) (by simpa [secretSubspace] using hx)

/-! ### Key generation -/

/-- **UOV key generation.** For a finite field $F$ and natural numbers $v$ and $o$, key generation
draws $o$ oil-and-vinegar polynomials $f_1, \dots, f_o$ over $F$, in the variables indexed by
`Fin v ⊕ Fin o`, independently and uniformly (a uniform family among the $o$-tuples of
oil-and-vinegar polynomials), and, independently of them, an invertible matrix $T$ over $F$ with
rows and columns indexed by `Fin v ⊕ Fin o` uniformly. It outputs the public map
$\mathcal{P} = \mathcal{F} \circ T$, where $\mathcal{F}$ is the central map of
$f_1, \dots, f_o$, together with the secret key $((f_1, \dots, f_o), T)$.

Source: introduced here, for the key generation algorithm KeyGen of the original UOV scheme in
W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting
Documentation*, Version 3.0, 2026 (Section 2.3, p. 9, Figure 1), which is stated there over a
finite field $\mathbb{F}_q$, for the parameters $(n, m, q)$ with $n > 2m$: more vinegar variables,
$v = n - m$, than oil variables, $m$ (Section 2.1, p. 7; Section 2.3, pp. 9–10). -/
noncomputable def keyGen [Fintype F] [DecidableEq F] :
    PMF (((Fin v ⊕ Fin o → F) → Fin o → F) ×
      ((Fin o → {f : MvPolynomial (Fin v ⊕ Fin o) F // IsOilVinegar f}) ×
        GL (Fin v ⊕ Fin o) F)) :=
  letI := Fintype.ofFinite {f : MvPolynomial (Fin v ⊕ Fin o) F // IsOilVinegar f}
  (Cslib.Probability.PMF.uniformOfFintype
    ((Fin o → {f : MvPolynomial (Fin v ⊕ Fin o) F // IsOilVinegar f}) ×
      GL (Fin v ⊕ Fin o) F)).map fun sk => (publicMap (fun k => (sk.1 k).1) sk.2, sk)

-- Every key pair that `keyGen` outputs has a public map that vanishes on its secret subspace.
theorem eq_zero_of_mem_support_keyGen [Fintype F] [DecidableEq F] (k)
    (hk : k ∈ (keyGen (F := F) (v := v) (o := o)).support) :
    ∀ x ∈ secretSubspace k.2.2, k.1 x = 0 := by
  rw [keyGen, PMF.support_map] at hk
  obtain ⟨sk, -, rfl⟩ := hk
  exact (publicMap_eq_zero_and_finrank_secretSubspace _ (fun k => (sk.1 k).2) sk.2).1

end Maps

/-! ### UOV version 3.0 -/

/-- **Oil space of UOV 3.0.** For a field $F$, natural numbers $v$ and $o$ and a matrix
$O \in F^{v \times o}$, the oil space is the column space of the $(v + o) \times o$ matrix
$\binom{O}{I_o}$: the subspace of $F^{v+o}$ of the vectors $\binom{O y}{y}$, $y \in F^o$.

Source: introduced here, for the oil space determined by a matrix $\mathbf{O}$, the column space
of $\binom{\mathbf{O}}{I_m}$, in W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm
Specifications and Supporting Documentation*, Version 3.0, 2026 (Section 3.1, p. 12), which is
stated there for $\mathbf{O} \in \mathbb{F}_q^{v \times m}$, $\mathbb{F}_q$ a finite field and
$v = n - m$ (Section 2.1, p. 7; Section 3.1, pp. 11–12). -/
def oilSpace (O : Matrix (Fin v) (Fin o) F) : Submodule F (Fin v ⊕ Fin o → F) :=
  LinearMap.range (Matrix.fromRows O (1 : Matrix (Fin o) (Fin o) F)).mulVecLin

theorem mem_oilSpace {O : Matrix (Fin v) (Fin o) F} {x : Fin v ⊕ Fin o → F} :
    x ∈ oilSpace O ↔ ∃ y : Fin o → F, x = Sum.elim (O *ᵥ y) y := by
  simp only [oilSpace, LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec,
    Matrix.one_mulVec]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩

-- The invertible matrix `[[I, -O], [0, I]]`, whose secret subspace is `oilSpace O`.
def oilTransform (O : Matrix (Fin v) (Fin o) F) : GL (Fin v ⊕ Fin o) F :=
  ⟨Matrix.fromBlocks 1 (-O) 0 1, Matrix.fromBlocks 1 O 0 1,
    by simp [Matrix.fromBlocks_multiply], by simp [Matrix.fromBlocks_multiply]⟩

private theorem coe_oilTransform (O : Matrix (Fin v) (Fin o) F) :
    (oilTransform O : Matrix (Fin v ⊕ Fin o) (Fin v ⊕ Fin o) F) = Matrix.fromBlocks 1 (-O) 0 1 :=
  rfl

/-- **The UOV 3.0 oil space is a secret subspace.** Let $F$ be a field and
$O \in F^{v \times o}$. The column space of $\binom{O}{I_o}$ is the secret subspace
$T^{-1}(\{x_V = 0\})$ of the invertible matrix
$T = \begin{pmatrix} I_v & -O \\ 0 & I_o \end{pmatrix}$ (`oilTransform O`), and it has
dimension $o$.

Source: derived here. W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm
Specifications and Supporting Documentation*, Version 3.0, 2026, Section 3.1, p. 12, redefines
the trapdoor as $O$, the oil space being the column space of $\binom{O}{I_m}$. -/
theorem oilSpace_eq_secretSubspace_and_finrank (O : Matrix (Fin v) (Fin o) F) :
    oilSpace O = secretSubspace (oilTransform O) ∧ Module.finrank F (oilSpace O) = o := by
  have h : oilSpace O = secretSubspace (oilTransform O) := by
    ext x
    rw [mem_oilSpace]
    simp only [secretSubspace, Submodule.mem_comap, Matrix.toLin'_apply, mem_oilSubspace,
      coe_oilTransform]
    constructor
    · rintro ⟨y, rfl⟩ i
      simp [Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]
    · intro h
      refine ⟨fun j => x (Sum.inr j), funext fun w => ?_⟩
      rcases w with i | j
      · have := h i
        rw [← Sum.elim_comp_inl_inr x] at this
        simp [Matrix.fromBlocks_mulVec, Matrix.neg_mulVec] at this
        simpa [Function.comp_def] using add_neg_eq_zero.mp this
      · rfl
  exact ⟨h, h ▸ finrank_secretSubspace _⟩

-- `xᵀ P x` at the point `(O y, y)` of the oil space, for a block matrix `P`.
private theorem dotProduct_fromBlocks_mulVec_oil (O : Matrix (Fin v) (Fin o) F)
    (P₁ : Matrix (Fin v) (Fin v) F) (P₂ : Matrix (Fin v) (Fin o) F)
    (P₃ : Matrix (Fin o) (Fin o) F) (y : Fin o → F) :
    Sum.elim (O *ᵥ y) y ⬝ᵥ (Matrix.fromBlocks P₁ P₂ 0 P₃ *ᵥ Sum.elim (O *ᵥ y) y) =
      y ⬝ᵥ ((Oᵀ * P₁ * O + Oᵀ * P₂ + P₃) *ᵥ y) := by
  rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add,
    Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec]
  simp only [Matrix.dotProduct_mulVec y Oᵀ, Matrix.vecMul_transpose]

-- The upper-triangular matrix `Upper(M)` with the same quadratic form as `M`: `Upper(M)_ii = M_ii`
-- and `Upper(M)_ij = M_ij + M_ji` for `i < j`.
def upper (M : Matrix (Fin o) (Fin o) F) : Matrix (Fin o) (Fin o) F :=
  Matrix.of fun i j => if i < j then M i j + M j i else if i = j then M i i else 0

private theorem upper_blockTriangular (M : Matrix (Fin o) (Fin o) F) :
    (upper M).BlockTriangular id := by
  intro i j hij
  simp only [id] at hij
  simp [upper, not_lt.mpr hij.le, hij.ne']

private theorem dotProduct_upper_mulVec (M : Matrix (Fin o) (Fin o) F) (y : Fin o → F) :
    y ⬝ᵥ (upper M *ᵥ y) = y ⬝ᵥ (M *ᵥ y) := by
  let L : Matrix (Fin o) (Fin o) F := Matrix.of fun i j => if i < j then M i j else 0
  let S : Matrix (Fin o) (Fin o) F := Matrix.of fun i j => if j < i then M i j else 0
  let D : Matrix (Fin o) (Fin o) F := Matrix.of fun i j => if i = j then M i j else 0
  have hM : M = L + D + S := by
    ext i j
    simp only [L, S, D, Matrix.add_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h.ne', not_lt.mpr h.le, not_le.mpr h]
  have hU : upper M = L + Sᵀ + D := by
    ext i j
    simp only [upper, L, S, D, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · simp [h.ne', not_lt.mpr h.le]
  have hT : ∀ A : Matrix (Fin o) (Fin o) F, y ⬝ᵥ (Aᵀ *ᵥ y) = y ⬝ᵥ (A *ᵥ y) := fun A => by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [hU]
  conv_rhs => rw [hM]
  simp only [Matrix.add_mulVec, dotProduct_add, hT]
  abel

-- An upper-triangular matrix whose quadratic form vanishes is zero.
private theorem eq_zero_of_blockTriangular_of_dotProduct_mulVec_eq_zero
    (D : Matrix (Fin o) (Fin o) F) (hD : D.BlockTriangular id)
    (h : ∀ y : Fin o → F, y ⬝ᵥ (D *ᵥ y) = 0) : D = 0 := by
  have hs : ∀ i j, Pi.single i (1 : F) ⬝ᵥ (D *ᵥ Pi.single j 1) = D i j := by
    intro i j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hdiag : ∀ i, D i i = 0 := fun i => by rw [← hs, h]
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h2 := h (Pi.single i 1 + Pi.single j 1)
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hs, hdiag, hD hij] at h2
    simpa using h2
  · simpa using hdiag i
  · simpa using hD hij

/-- **The UOV 3.0 matrix $P^{(3)}$.** Let $F$ be a field, $O \in F^{v \times o}$,
$P^{(1)} \in F^{v \times v}$ and $P^{(2)} \in F^{v \times o}$, and let $P^{(3)} \in F^{o \times o}$
be upper-triangular. Then the quadratic polynomial
$p(x) = x^T \begin{pmatrix} P^{(1)} & P^{(2)} \\ 0 & P^{(3)} \end{pmatrix} x$ vanishes on the
column space of $\binom{O}{I_o}$ if and only if
$P^{(3)} = \mathrm{Upper}(-O^T P^{(1)} O - O^T P^{(2)})$, where for $M \in F^{o \times o}$,
$\mathrm{Upper}(M)$ is the upper-triangular matrix with $\mathrm{Upper}(M)_{ii} = M_{ii}$ and
$\mathrm{Upper}(M)_{ij} = M_{ij} + M_{ji}$ for $i < j$.

Source: W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and
Supporting Documentation*, Version 3.0, 2026, Section 3.1, p. 12, which states that $p$ vanishes on
the oil space if and only if $O^T P^{(1)} O + O^T P^{(2)} + P^{(3)}$ is alternating, sets
$P^{(3)} := \mathrm{Upper}(-O^T P^{(1)} O - O^T P^{(2)})$, and defines $\mathrm{Upper}(M)$ as the
unique upper-triangular $M'$ with $M' - M$ alternating, over $\mathbb{F}_q$, for upper-triangular
$P^{(1)}$ and $P^{(3)}$. -/
theorem eq_zero_on_oilSpace_iff_eq_upper (O : Matrix (Fin v) (Fin o) F)
    (P₁ : Matrix (Fin v) (Fin v) F) (P₂ : Matrix (Fin v) (Fin o) F)
    {P₃ : Matrix (Fin o) (Fin o) F} (hP₃ : P₃.BlockTriangular id) :
    (∀ x ∈ oilSpace O, x ⬝ᵥ (Matrix.fromBlocks P₁ P₂ 0 P₃ *ᵥ x) = 0) ↔
      P₃ = upper (-(Oᵀ * P₁ * O) - Oᵀ * P₂) := by
  set K := Oᵀ * P₁ * O + Oᵀ * P₂ with hK
  have hval : ∀ Q : Matrix (Fin o) (Fin o) F,
      (∀ x ∈ oilSpace O, x ⬝ᵥ (Matrix.fromBlocks P₁ P₂ 0 Q *ᵥ x) = 0) ↔
        ∀ y : Fin o → F, y ⬝ᵥ ((K + Q) *ᵥ y) = 0 := by
    intro Q
    constructor
    · intro h y
      have := h _ (mem_oilSpace.mpr ⟨y, rfl⟩)
      rwa [dotProduct_fromBlocks_mulVec_oil] at this
    · intro h x hx
      obtain ⟨y, rfl⟩ := mem_oilSpace.mp hx
      rw [dotProduct_fromBlocks_mulVec_oil]
      exact h y
  have hup : ∀ y : Fin o → F, y ⬝ᵥ ((K + upper (-(Oᵀ * P₁ * O) - Oᵀ * P₂)) *ᵥ y) = 0 := by
    intro y
    rw [Matrix.add_mulVec, dotProduct_add, dotProduct_upper_mulVec]
    have : -(Oᵀ * P₁ * O) - Oᵀ * P₂ = -K := by
      rw [hK]
      abel
    rw [this, Matrix.neg_mulVec, dotProduct_neg, add_neg_cancel]
  rw [hval]
  constructor
  · intro h
    have hD := eq_zero_of_blockTriangular_of_dotProduct_mulVec_eq_zero
      (P₃ - upper (-(Oᵀ * P₁ * O) - Oᵀ * P₂)) (hP₃.sub (upper_blockTriangular _)) fun y => by
        have h1 := h y
        have h2 := hup y
        rw [Matrix.add_mulVec, dotProduct_add] at h1 h2
        rw [Matrix.sub_mulVec, dotProduct_sub]
        linear_combination h1 - h2
    exact sub_eq_zero.mp hD
  · rintro rfl
    exact hup

/-- **Uniqueness of the UOV 3.0 matrix $P^{(3)}$.** Let $F$ be a field. For every
$O \in F^{v \times o}$, $P^{(1)} \in F^{v \times v}$ and $P^{(2)} \in F^{v \times o}$ there is
exactly one upper-triangular $P^{(3)} \in F^{o \times o}$ such that the quadratic polynomial
$p(x) = x^T \begin{pmatrix} P^{(1)} & P^{(2)} \\ 0 & P^{(3)} \end{pmatrix} x$ vanishes on the
column space of $\binom{O}{I_o}$.

Source: W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and
Supporting Documentation*, Version 3.0, 2026, Section 3.1, p. 12, over $\mathbb{F}_q$, with
$P^{(1)}$ upper-triangular. -/
theorem existsUnique_blockTriangular_eq_zero_on_oilSpace (O : Matrix (Fin v) (Fin o) F)
    (P₁ : Matrix (Fin v) (Fin v) F) (P₂ : Matrix (Fin v) (Fin o) F) :
    ∃! P₃ : Matrix (Fin o) (Fin o) F, P₃.BlockTriangular id ∧
      ∀ x ∈ oilSpace O, x ⬝ᵥ (Matrix.fromBlocks P₁ P₂ 0 P₃ *ᵥ x) = 0 := by
  refine ⟨upper (-(Oᵀ * P₁ * O) - Oᵀ * P₂), ⟨upper_blockTriangular _,
    (eq_zero_on_oilSpace_iff_eq_upper O P₁ P₂ (upper_blockTriangular _)).mpr rfl⟩, ?_⟩
  rintro P₃ ⟨hP₃, hv⟩
  exact (eq_zero_on_oilSpace_iff_eq_upper O P₁ P₂ hP₃).mp hv

/-! ### The fields $\mathbb{F}_{16}$ and $\mathbb{F}_{256}$ -/

section Fields

open Polynomial

-- Repeated squaring modulo `f`: from `X ^ 2 ^ k ≡ r` and `r ^ 2 ≡ r'`, `X ^ 2 ^ (k + 1) ≡ r'`.
private theorem dvd_X_pow_two_pow_succ_sub {R : Type*} [CommRing R] {f r r' : R[X]} {k : ℕ}
    (h : f ∣ X ^ 2 ^ k - r) (h' : f ∣ r ^ 2 - r') : f ∣ X ^ 2 ^ (k + 1) - r' := by
  have : X ^ 2 ^ (k + 1) - r' = (X ^ 2 ^ k - r) * (X ^ 2 ^ k + r) + (r ^ 2 - r') := by
    rw [pow_succ, pow_mul]
    ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_left h _) h'

private theorem natDegree_quartic : (X ^ 4 + X + 1 : (ZMod 2)[X]).natDegree = 4 := by
  compute_degree!

private theorem natDegree_octic : (X ^ 8 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 8 := by
  compute_degree!

-- Rabin's test: `X ^ 4 + X + 1` divides `X ^ 16 - X` and is coprime to `X ^ 2 - X` and `X ^ 4 - X`.
private theorem irreducible_quartic : Irreducible (X ^ 4 + X + 1 : (ZMod 2)[X]) := by
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (by rw [natDegree_quartic]; norm_num),
    natDegree_quartic, Nat.card_zmod]
  refine ⟨⟨X ^ 12 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + X, by
    ring_nf
    reduce_mod_char⟩, ?_⟩
  intro m hm hne
  have hm4 : m ≤ 4 := Nat.le_of_dvd (by norm_num) hm
  interval_cases m
  · simp at hm
  · exact ⟨1, X ^ 2 + X + 1, by ring_nf; reduce_mod_char⟩
  · exact ⟨1, 1, by ring_nf; reduce_mod_char⟩
  · norm_num at hm
  · exact absurd rfl hne

-- Rabin's test: `X ^ 8 + X ^ 4 + X ^ 3 + X + 1` divides `X ^ 256 - X`, by repeated squaring, and is
-- coprime to `X ^ 2 - X`, `X ^ 4 - X` and `X ^ 16 - X`.
private theorem irreducible_octic : Irreducible (X ^ 8 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]) := by
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (by rw [natDegree_octic]; norm_num),
    natDegree_octic, Nat.card_zmod]
  set f : (ZMod 2)[X] := X ^ 8 + X ^ 4 + X ^ 3 + X + 1 with hf
  have h0 : f ∣ X ^ 2 ^ 0 - X := by simp
  have h1 := dvd_X_pow_two_pow_succ_sub (r' := X ^ 2) h0 ⟨0, by ring⟩
  have h2 := dvd_X_pow_two_pow_succ_sub (r' := X ^ 4) h1 ⟨0, by ring⟩
  have h3 := dvd_X_pow_two_pow_succ_sub (r' := X ^ 4 + X ^ 3 + X + 1) h2
    ⟨1, by rw [hf]; ring_nf; reduce_mod_char⟩
  have h4 := dvd_X_pow_two_pow_succ_sub (r' := X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + X) h3
    ⟨1, by rw [hf]; ring_nf; reduce_mod_char⟩
  have h5 := dvd_X_pow_two_pow_succ_sub (r' := X ^ 7 + X ^ 6 + X ^ 5 + X ^ 2) h4
    ⟨X ^ 4, by rw [hf]; ring_nf; reduce_mod_char⟩
  have h6 := dvd_X_pow_two_pow_succ_sub (r' := X ^ 6 + X ^ 3 + X ^ 2 + 1) h5
    ⟨X ^ 6 + X ^ 4 + X + 1, by rw [hf]; ring_nf; reduce_mod_char⟩
  have h7 := dvd_X_pow_two_pow_succ_sub (r' := X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X) h6
    ⟨X ^ 4 + 1, by rw [hf]; ring_nf; reduce_mod_char⟩
  have h8 := dvd_X_pow_two_pow_succ_sub (r' := X) h7
    ⟨X ^ 6 + X ^ 4 + X, by rw [hf]; ring_nf; reduce_mod_char⟩
  refine ⟨h8, ?_⟩
  intro m hm hne
  have hm8 : m ≤ 8 := Nat.le_of_dvd (by norm_num) hm
  interval_cases m
  · simp at hm
  · exact ⟨1, X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X + 1, by rw [hf]; ring_nf; reduce_mod_char⟩
  · exact ⟨X ^ 3 + X + 1, X ^ 7 + X ^ 5 + X ^ 3 + X, by rw [hf]; ring_nf; reduce_mod_char⟩
  · norm_num at hm
  · exact ⟨X ^ 14 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 5 + X ^ 3 + 1, X ^ 6 + X ^ 4 + 1,
      by rw [hf]; ring_nf; reduce_mod_char⟩
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact absurd rfl hne

instance : Fact (Irreducible (X ^ 4 + X + 1 : (ZMod 2)[X])) :=
  ⟨irreducible_quartic⟩

instance : Fact (Irreducible (X ^ 8 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X])) :=
  ⟨irreducible_octic⟩

/-- **The field $\mathbb{F}_{16}$ of UOV.** The quotient $\mathbb{F}_2[X]/(X^4 + X + 1)$ of the
polynomial ring over the field $\mathbb{F}_2$ with two elements.

Source: W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and
Supporting Documentation*, Version 3.0, 2026, Section 3.3, p. 19. -/
abbrev F16 : Type := AdjoinRoot (X ^ 4 + X + 1 : (ZMod 2)[X])

/-- **The field $\mathbb{F}_{256}$ of UOV.** The quotient
$\mathbb{F}_2[X]/(X^8 + X^4 + X^3 + X + 1)$ of the polynomial ring over the field $\mathbb{F}_2$
with two elements.

Source: W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and
Supporting Documentation*, Version 3.0, 2026, Section 3.3, p. 19. -/
abbrev F256 : Type := AdjoinRoot (X ^ 8 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X])

/-- **The fields of UOV 3.0.** The polynomials $X^4 + X + 1$ and $X^8 + X^4 + X^3 + X + 1$ are
irreducible over the field $\mathbb{F}_2$ with two elements, so the quotients
$\mathbb{F}_{16} = \mathbb{F}_2[X]/(X^4 + X + 1)$ and
$\mathbb{F}_{256} = \mathbb{F}_2[X]/(X^8 + X^4 + X^3 + X + 1)$ are fields, with $16$ and $256$
elements.

Source: W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and
Supporting Documentation*, Version 3.0, 2026, Section 3.3, p. 19, which uses these two quotients
as the finite fields $\mathbb{F}_{16}$ and $\mathbb{F}_{256}$. -/
theorem irreducible_and_natCard_F16_F256 :
    Irreducible (X ^ 4 + X + 1 : (ZMod 2)[X]) ∧ Nat.card F16 = 16 ∧
      Irreducible (X ^ 8 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]) ∧ Nat.card F256 = 256 := by
  have h16 : Irreducible (X ^ 4 + X + 1 : (ZMod 2)[X]) := irreducible_quartic
  have h256 : Irreducible (X ^ 8 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]) := irreducible_octic
  refine ⟨h16, ?_, h256, ?_⟩
  · have := (AdjoinRoot.powerBasis h16.ne_zero).finite
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
      (AdjoinRoot.powerBasis h16.ne_zero).finrank, AdjoinRoot.powerBasis_dim, natDegree_quartic]
    norm_num
  · have := (AdjoinRoot.powerBasis h256.ne_zero).finite
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
      (AdjoinRoot.powerBasis h256.ne_zero).finrank, AdjoinRoot.powerBasis_dim, natDegree_octic]
    norm_num

end Fields

end Cslib.Crypto.Signatures.UOV
