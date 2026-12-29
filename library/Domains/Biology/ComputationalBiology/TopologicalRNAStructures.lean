/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.Combinatorics.Enumerative.TopologicalChordDiagrams

/-!
# Genus-filtered topological RNA structures

Li and Reidys (2016) count RNA contact structures by the topological genus of their
fatgraphs. A diagram on `n` nucleotides is a partial chord diagram
`σ : MetaMathlibExt.PartialChordDiagram n`, an involution of the backbone vertices
`Fin n = {0, …, n - 1}` whose genus `σ.genus` is defined there. A topological RNA structure with
minimum arc-length `λ` and minimum stack-length `r` is a diagram all of whose arcs have length at
least `λ` and all of whose stacks (maximal runs `(i, j), (i + 1, j - 1), …` of parallel arcs)
have length at least `r`. Here:

* `structureCount g λ r n l` is the number `d_g(n, l)` of such structures of genus `g` on `n`
  nucleotides with `l` arcs, and `genFun g λ r` is the bivariate generating function
  `𝐃_g(x, y) = ∑ d_g(n, l) xⁿ yˡ` in `ℚ⟦x, y⟧` (`x = X 0`, `y = X 1`);
* `shapeSeries g` is the generating function `𝐒_g`, by number of arcs, of shapes (linear chord
  diagrams with no `1`-arc and every stack of length one) of genus `g`, and `shapeFormula g` its
  closed form in terms of the coefficients `MetaMathlibExt.HarerZagier.kappa g n`;
* `polyA`, `polyB` and `discriminant` are the polynomials `𝐀 = 1 - x²y + (x²y)^r`,
  `𝐁 = (1 - x)𝐀 + (x²y)^r ∑_{i=0}^{λ-2} xⁱ` and `𝐁² - 4(x²y)^r 𝐀`, and `shapeArgument` and
  `chordArgument` are the two substitution arguments of the shape decomposition;
* `rho`, `theta`, `arcMean` and `arcVariance` are the least positive root `ρ(y)` of the
  discriminant (the source's dominant singularity), `θ(s) = ρ(eˢ)` and the constants `μ`, `σ²` of
  the central limit theorem, and `coeffAt`, `genFunValue` and `normalizedArcCDF` evaluate
  `[xⁿ] 𝐃_g(x, y)`, `𝐃_g(x, y)` and the distribution function of the normalized number of arcs.

The chord-diagram series `𝐂_g` and its Harer–Zagier form are
`MetaMathlibExt.HarerZagier.chordSeries` and `MetaMathlibExt.HarerZagier.chordFormula`. The
genus-`0` functional equation of the source is proved in
`Domains.Biology.ComputationalBiology.TopologicalRNAStructuresGenusZero` and the shape decomposition
in `Domains.Biology.ComputationalBiology.TopologicalRNAStructuresShapeDecomposition`. The singular
expansion is proved in
`Domains.Biology.ComputationalBiology.TopologicalRNAStructuresSingularExpansion`. The other
theorems on RNA structures (the closed form of `𝐒_g` and the
central limit theorem) are stated in
`WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted`.

## Main results

* `structureCount_eq_zero_of_lt`: `d_g(n, l) = 0` for `n < l`.
* `structureCount_zero_zero` and `constantCoeff_genFun`: `d_g(0, 0)` and the constant
  coefficient of `𝐃_g` are `1` for `g = 0` and `0` for `g ≥ 1`.
* `constantCoeff_shapeArgument`, `constantCoeff_chordArgument`, `hasSubst_shapeArgument` and
  `hasSubst_chordArgument`: for `r ≥ 1` both substitution arguments have constant coefficient
  `0`, so `PowerSeries.subst` into them is defined.

## References

* T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*, arXiv:1606.06956
  (2016), Sections 2–4.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures

open Finset MetaMathlibExt

variable {n : ℕ}

/-- **Minimum arc-length `λ`** (Li–Reidys 2016, Section 2): every arc `(i, σ i)` of the diagram
`σ` has length `σ i - i ≥ λ`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
abbrev HasMinArcLength (lam : ℕ) (σ : PartialChordDiagram n) : Prop :=
  ∀ i, i < σ.1 i → lam ≤ (σ.1 i : ℕ) - i

/-- **Arc at given positions**: `(i, j)` is an arc of the diagram `σ`, that is `i < j < n` and
`σ i = j`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
abbrev IsArcAt (σ : PartialChordDiagram n) (i j : ℕ) : Prop :=
  ∃ (hi : i < n) (hj : j < n), i < j ∧ σ.1 ⟨i, hi⟩ = ⟨j, hj⟩

/-- **Minimum stack-length `r`** (Li–Reidys 2016, Section 2): a stack is a maximal sequence
`(i, j), (i + 1, j - 1), …` of parallel arcs. For every arc `(i, j)` of the diagram `σ` such that
`(i - 1, j + 1)` is not an arc (with `i = 0` allowed), the pairs `(i + t, j - t)` for `t < r` are
all arcs. For `r = 0` the condition is empty.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
abbrev HasMinStackLength (r : ℕ) (σ : PartialChordDiagram n) : Prop :=
  ∀ i, i < σ.1 i → ¬ (1 ≤ (i : ℕ) ∧ IsArcAt σ (i - 1) (σ.1 i + 1)) →
    ∀ t < r, IsArcAt σ (i + t) (σ.1 i - t)

/-- **Topological RNA structure with minimum arc-length `λ` and minimum stack-length `r`**
(Li–Reidys 2016, Section 2, the `r`-canonical structures): `HasMinArcLength λ σ` and
`HasMinStackLength r σ`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
abbrev IsStructure (lam r : ℕ) (σ : PartialChordDiagram n) : Prop :=
  HasMinArcLength lam σ ∧ HasMinStackLength r σ

/-- **Shape: chord diagram without `1`-arcs or stacked pairs** (Li–Reidys 2016, Section 2): a
diagram `σ` on `2m` vertices that is a linear chord diagram
(`MetaMathlibExt.IsLinearChordDiagram m σ`, no unpaired vertex), has no `1`-arc
(`HasMinArcLength 2 σ`), and in which every stack has length one: for no arc `(i, j)` is
`(i + 1, j - 1)` an arc.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
abbrev IsShape {m : ℕ} (σ : PartialChordDiagram (2 * m)) : Prop :=
  IsLinearChordDiagram m σ.1 ∧ HasMinArcLength 2 σ ∧
    ∀ i, i < σ.1 i → ¬ IsArcAt σ (i + 1) (σ.1 i - 1)

/-- **Number `d_g(n, l)` of genus-`g` structures** (Li–Reidys 2016, Section 2): the number of
diagrams `σ` on `n` nucleotides with `σ.genus = g`, `IsStructure λ r σ` and `l` arcs.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2 (the numbers `d^{[r]}_{g,λ}(n, l)`). -/
def structureCount (g lam r n l : ℕ) : ℕ :=
  (univ.filter fun σ : PartialChordDiagram n =>
    σ.genus = g ∧ IsStructure lam r σ ∧ σ.arcCount = l).card

/-- **Bivariate generating function `𝐃_g(x, y)`** (Li–Reidys 2016, Section 2):
`∑_{n, l} d_g(n, l) xⁿ yˡ` in `ℚ⟦x, y⟧`, with `x = X 0` and `y = X 1`: the coefficient at the
exponent `e` is `structureCount g λ r (e 0) (e 1)`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2 (the series `𝐃^{[r]}_{g,λ}(x, y)`). -/
def genFun (g lam r : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun e => (structureCount g lam r (e 0) (e 1) : ℚ)

/-- **Number `s_g(m)` of shapes of genus `g` with `m` arcs** (Li–Reidys 2016, Section 2): the
number of shapes `σ` on `2m` vertices with `σ.genus = g`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
def shapeCount (g m : ℕ) : ℕ :=
  (univ.filter fun σ : PartialChordDiagram (2 * m) => IsShape σ ∧ σ.genus = g).card

/-- **Shape generating function `𝐒_g(x)`** (Li–Reidys 2016, Section 2): `∑_m s_g(m) xᵐ`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
def shapeSeries (g : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => (shapeCount g m : ℚ)

/-- **Arc monomial `x²y`**: `X 0 ^ 2 * X 1` in `ℚ[x, y]`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 5. -/
noncomputable def arcMonomial : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1

/-- **First genus-zero polynomial `𝐀(x, y)`** (Li–Reidys 2016, Theorem 5): `1 - x²y + (x²y)^r`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 5. -/
noncomputable def polyA (r : ℕ) : MvPolynomial (Fin 2) ℚ :=
  1 - arcMonomial + arcMonomial ^ r

/-- **Second genus-zero polynomial `𝐁(x, y)`** (Li–Reidys 2016, Theorem 5):
`(1 - x) 𝐀(x, y) + (x²y)^r ∑_{i=0}^{λ-2} xⁱ`, where the sum is empty for `λ ≤ 1`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 5. -/
noncomputable def polyB (lam r : ℕ) : MvPolynomial (Fin 2) ℚ :=
  (1 - MvPolynomial.X 0) * polyA r +
    arcMonomial ^ r * ∑ i ∈ range (lam - 1), MvPolynomial.X 0 ^ i

/-- **Discriminant `𝐁² - 4(x²y)^r 𝐀`** (Li–Reidys 2016, Theorems 5 and 8).

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorems 5 and 8. -/
noncomputable def discriminant (lam r : ℕ) : MvPolynomial (Fin 2) ℚ :=
  polyB lam r ^ 2 - 4 * arcMonomial ^ r * polyA r

/-- **Shape-inflation argument** (Li–Reidys 2016, Theorem 7):
`(x²y)^r 𝐃_0² / (1 - x²y - (x²y)^r (𝐃_0² - 1))` in `ℚ⟦x, y⟧`, with `𝐃_0 = genFun 0 λ r` and
`⁻¹` the power-series inverse (which is `0` for a series with constant coefficient `0`).

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 7, equation (7). -/
noncomputable def shapeArgument (lam r : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  ((arcMonomial ^ r : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) * genFun 0 lam r ^ 2 *
    (1 - (arcMonomial : MvPowerSeries (Fin 2) ℚ) -
      ((arcMonomial ^ r : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) *
        (genFun 0 lam r ^ 2 - 1))⁻¹

/-- **Chord-diagram argument** (Li–Reidys 2016, Corollary 2): `(x²y)^r 𝐀 / 𝐁²` in `ℚ⟦x, y⟧`,
with `⁻¹` the power-series inverse.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Corollary 2, equation (9). -/
noncomputable def chordArgument (lam r : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  ((arcMonomial ^ r * polyA r : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) *
    ((polyB lam r ^ 2 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ)⁻¹

/-- **Huang–Reidys shape polynomial** (Li–Reidys 2016, Theorem 4):
`∑_{n=2g}^{3g-1} κ_g(n) xⁿ (1 + x)^{n+1}`, with `κ_g(n) = MetaMathlibExt.HarerZagier.kappa g n`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 4. -/
noncomputable def shapeFormula (g : ℕ) : Polynomial ℚ :=
  ∑ n ∈ Ico (2 * g) (3 * g),
    Polynomial.C (HarerZagier.kappa g n) * Polynomial.X ^ n * (1 + Polynomial.X) ^ (n + 1)

/-- **Coefficient `[xⁿ] 𝐃_g(x, y)` at complex `y`**: `∑_{l=0}^{n} d_g(n, l) yˡ`; the terms with
`l > n` are `0` by `structureCount_eq_zero_of_lt`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 8, equation (11). -/
def coeffAt (g lam r n : ℕ) (y : ℂ) : ℂ :=
  ∑ l ∈ range (n + 1), (structureCount g lam r n l : ℂ) * y ^ l

/-- **Value `𝐃_g(x, y)` at complex arguments**: `∑' n, coeffAt g λ r n y * xⁿ` (Lean's `tsum`,
which is `0` when the series is not summable).

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 8, equation (10). -/
noncomputable def genFunValue (g lam r : ℕ) (x y : ℂ) : ℂ :=
  ∑' n, coeffAt g lam r n y * x ^ n

/-- **Least positive root `ρ(y)` of the discriminant** (Li–Reidys 2016, Theorem 8): for real
`y`, the infimum of the positive real `x` with `𝐁(x, y)² - 4(x²y)^r 𝐀(x, y) = 0` (Lean's
`sInf`, which is `0` when there is no such `x`).

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorems 6 and 8. -/
noncomputable def rho (lam r : ℕ) (y : ℝ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ MvPolynomial.aeval ![x, y] (discriminant lam r) = 0}

/-- **Reparametrized root `θ(s) = ρ(eˢ)`** (Li–Reidys 2016, Theorem 9).

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 9. -/
noncomputable def theta (lam r : ℕ) (s : ℝ) : ℝ :=
  rho lam r (Real.exp s)

/-- **Arc density `μ`** (Li–Reidys 2016, Theorem 9, equation (13)): `μ = -θ'(0) / θ(0)`, with
`θ'` Lean's `deriv` (which is `0` where `θ` is not differentiable).

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 9, equation (13). -/
noncomputable def arcMean (lam r : ℕ) : ℝ :=
  -deriv (theta lam r) 0 / theta lam r 0

/-- **Arc variance constant `σ²`** (Li–Reidys 2016, Theorem 9, equation (13)):
`σ² = (θ'(0) / θ(0))² - θ''(0) / θ(0)`, with `θ'` and `θ''` iterated `deriv`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 9, equation (13). -/
noncomputable def arcVariance (lam r : ℕ) : ℝ :=
  (deriv (theta lam r) 0 / theta lam r 0) ^ 2 - deriv (deriv (theta lam r)) 0 / theta lam r 0

/-- **Distribution function of the normalized number of arcs** (Li–Reidys 2016, Section 4): for a
uniformly random genus-`g` structure on `n` nucleotides, so that the number `𝕐_{g,n}` of arcs
has `P(𝕐_{g,n} = l) = d_g(n, l) / d_g(n)`, the probability
`P((𝕐_{g,n} - μ n) / √(n v) < t)`, that is

  `(∑_{l ≤ n, (l - μ n) / √(n v) < t} d_g(n, l)) / ∑_{l ≤ n} d_g(n, l)`

(Lean's division, `0` when there is no structure).

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 4 and Theorem 9, equation (12). -/
noncomputable def normalizedArcCDF (g lam r n : ℕ) (μ v t : ℝ) : ℝ :=
  (∑ l ∈ (range (n + 1)).filter (fun l : ℕ => ((l : ℝ) - μ * n) / Real.sqrt (n * v) < t),
      (structureCount g lam r n l : ℝ)) /
    ∑ l ∈ range (n + 1), (structureCount g lam r n l : ℝ)

/-- **No structure has more arcs than nucleotides**: `d_g(n, l) = 0` for `n < l`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 4. -/
theorem structureCount_eq_zero_of_lt {g lam r n l : ℕ} (h : n < l) :
    structureCount g lam r n l = 0 := by
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun σ _ hσ => ?_)
  have := σ.arcCount_le
  omega

/-- **Coefficients of `𝐃_g`**: the coefficient of `genFun g λ r` at the exponent `e` is
`d_g(e 0, e 1)`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
theorem coeff_genFun (g lam r : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (genFun g lam r) = (structureCount g lam r (e 0) (e 1) : ℚ) :=
  rfl

/-- **Structures on no nucleotides**: for all `λ` and `r`, `d_g(0, 0)` is `1` for `g = 0` and `0`
otherwise.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
theorem structureCount_zero_zero (g lam r : ℕ) :
    structureCount g lam r 0 0 = if g = 0 then 1 else 0 := by
  have hg : ∀ σ : PartialChordDiagram 0, σ.genus = 0 := fun σ => by
    simp [PartialChordDiagram.genus, PartialChordDiagram.arcCount,
      PartialChordDiagram.boundaryCount]
  have ha : ∀ σ : PartialChordDiagram 0, σ.arcCount = 0 := fun σ => by
    simp [PartialChordDiagram.arcCount]
  have key : ∀ σ : PartialChordDiagram 0,
      (σ.genus = g ∧ IsStructure lam r σ ∧ σ.arcCount = 0) ↔ g = 0 := fun σ =>
    ⟨fun h => h.1 ▸ hg σ, fun h => ⟨h ▸ hg σ, ⟨fun i => i.elim0, fun i => i.elim0⟩, ha σ⟩⟩
  unfold structureCount
  simp_rw [key]
  split_ifs with h
  · simp only [h, filter_true]
    rfl
  · simp [h]

/-- **Constant coefficient of `𝐃_g`**: for all `λ` and `r`, `𝐃_g(0, 0)` is `1` for `g = 0` and
`0` otherwise.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2. -/
theorem constantCoeff_genFun (g lam r : ℕ) :
    MvPowerSeries.constantCoeff (genFun g lam r) = if g = 0 then 1 else 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genFun]
  simp [structureCount_zero_zero]

private theorem constantCoeff_arcMonomial_pow {r : ℕ} (hr : 1 ≤ r) :
    MvPowerSeries.constantCoeff
      ((arcMonomial ^ r : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) = 0 := by
  rw [MvPolynomial.coe_pow, map_pow, arcMonomial, MvPolynomial.coe_mul, MvPolynomial.coe_pow,
    MvPolynomial.coe_X, MvPolynomial.coe_X, map_mul, map_pow, MvPowerSeries.constantCoeff_X]
  simp [zero_pow (by omega : r ≠ 0)]

/-- **Constant coefficient of the shape-inflation argument**: for every `λ` and every `r ≥ 1`,
the constant coefficient of `shapeArgument λ r` is `0`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 7. -/
theorem constantCoeff_shapeArgument (lam : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    MvPowerSeries.constantCoeff (shapeArgument lam r) = 0 := by
  rw [shapeArgument, map_mul, map_mul, constantCoeff_arcMonomial_pow hr, zero_mul, zero_mul]

/-- **Constant coefficient of the chord-diagram argument**: for every `λ` and every `r ≥ 1`, the
constant coefficient of `chordArgument λ r` is `0`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Corollary 2. -/
theorem constantCoeff_chordArgument (lam : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    MvPowerSeries.constantCoeff (chordArgument lam r) = 0 := by
  rw [chordArgument, MvPolynomial.coe_mul, map_mul, map_mul, constantCoeff_arcMonomial_pow hr,
    zero_mul, zero_mul]

/-- **The shape-inflation argument can be substituted**: for every `λ` and every `r ≥ 1`,
`PowerSeries.HasSubst (shapeArgument λ r)`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 7. -/
theorem hasSubst_shapeArgument (lam : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    PowerSeries.HasSubst (shapeArgument lam r) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_shapeArgument lam hr)

/-- **The chord-diagram argument can be substituted**: for every `λ` and every `r ≥ 1`,
`PowerSeries.HasSubst (chordArgument λ r)`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Corollary 2. -/
theorem hasSubst_chordArgument (lam : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    PowerSeries.HasSubst (chordArgument lam r) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_chordArgument lam hr)

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures
