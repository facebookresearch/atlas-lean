/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Actual cyclic charts and character modules of weighted projective space

The projective scheme is the actual Proj of the weighted polynomial
grading. Its chart algebra is the actual degree-zero homogeneous
localization. The comparison target is the actual fixed subring of the
cyclic root-of-unity action on the remaining polynomial coordinates.
Integer-character polynomials and degree-t localized pieces fix the
graded twisting-module comparison, including its formula on every entry.

Source: Dolgachev, *Weighted projective varieties*, Lecture Notes in
Mathematics 956 (1982), §1.1 (graded localization), §1.3.3 (cyclic charts)
and §1.5.1 (twisting modules need not be invertible);
Cadman, *Using stacks to impose tangency conditions on curves*,
Amer. J. Math. 129 (2007), §2 (root charts and character line bundles).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WeightedProjectiveCharts

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry
open scoped TensorProduct

universe u

section Diagonal

variable {σ : Type} (k : Type u) [Field k] (w : σ → ℕ)

/-- The actual polynomial homomorphism rescaling a coordinate by its weight. -/
def diagonalHom (a : kˣ) : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  MvPolynomial.aeval (fun j ↦ MvPolynomial.C ((a : k) ^ w j) * MvPolynomial.X j)

@[simp] theorem diagonalHom_X (a : kˣ) (j : σ) :
    diagonalHom k w a (MvPolynomial.X j) =
      MvPolynomial.C ((a : k) ^ w j) * MvPolynomial.X j := MvPolynomial.aeval_X ..

theorem diagonalHom_mul (a b : kˣ) :
    diagonalHom k w (a * b) = (diagonalHom k w a).comp (diagonalHom k w b) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [diagonalHom, mul_pow, MvPolynomial.C_mul, mul_assoc, mul_left_comm]

@[simp] theorem diagonalHom_one : diagonalHom k w 1 = AlgHom.id k (MvPolynomial σ k) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [diagonalHom]

/-- Actual inverse rescaling produces the polynomial algebra automorphism. -/
def diagonalEquiv (a : kˣ) : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k :=
  AlgEquiv.ofAlgHom (diagonalHom k w a) (diagonalHom k w a⁻¹)
    (by rw [← diagonalHom_mul, mul_inv_cancel, diagonalHom_one])
    (by rw [← diagonalHom_mul, inv_mul_cancel, diagonalHom_one])

/-- The actual diagonal action homomorphism on the polynomial algebra. -/
def diagonalAction : kˣ →* RingAut (MvPolynomial σ k) where
  toFun a := (diagonalEquiv k w a).toRingEquiv
  map_one' := by
    apply RingEquiv.toRingHom_injective
    exact congrArg AlgHom.toRingHom (diagonalHom_one k w)
  map_mul' a b := by
    apply RingEquiv.toRingHom_injective
    exact congrArg AlgHom.toRingHom (diagonalHom_mul k w a b)

/-- Restrict to the actual cyclic root-of-unity subgroup. -/
@[instance_reducible]
def cyclicAction (m : ℕ) : MulSemiringAction (rootsOfUnity m k) (MvPolynomial σ k) :=
  MulSemiringAction.compHom _ ((diagonalAction k w).comp (rootsOfUnity m k).subtype)

end Diagonal

variable (k : Type u) [Field k] (n : ℕ) (w : Fin (n + 1) → ℕ)

/-- The actual weighted polynomial grading. -/
def grading : ℕ → Submodule k (MvPolynomial (Fin (n + 1)) k) :=
  MvPolynomial.weightedHomogeneousSubmodule k w

instance weightedGrading : GradedAlgebra (grading k n w) := MvPolynomial.weightedGradedAlgebra k w

/-- The actual weighted projective scheme. -/
abbrev weightedProjective : Scheme.{u} := Proj (grading k n w)

/-- The actual principal chart and its degree-zero homogeneous localization. -/
abbrev chart (i : Fin (n + 1)) := Proj.basicOpen (grading k n w) (MvPolynomial.X i)

abbrev chartRing (i : Fin (n + 1)) :=
  HomogeneousLocalization.Away (grading k n w) (MvPolynomial.X i)

/-- Coordinates remaining after normalizing the chosen projective coordinate. -/
abbrev OtherCoordinate (i : Fin (n + 1)) := {j : Fin (n + 1) // j ≠ i}

abbrev cyclicPolynomialRing (i : Fin (n + 1)) := MvPolynomial (OtherCoordinate n i) k

instance chartCyclicAction (i : Fin (n + 1)) :
    MulSemiringAction (rootsOfUnity (w i) k) (cyclicPolynomialRing k n i) :=
  cyclicAction k (fun j : OtherCoordinate n i ↦ w j.1) (w i)

/-- The actual cyclic invariant algebra, not an arbitrary quotient ring. -/
abbrev invariantChartRing (i : Fin (n + 1)) :=
  FixedPoints.subring (cyclicPolynomialRing k n i) (rootsOfUnity (w i) k)

/-- The actual character acting on a remaining coordinate. -/
def coordinateCharacter (i : Fin (n + 1)) (j : OtherCoordinate n i) :
    rootsOfUnity (w i) k →* kˣ where
  toFun a := a.1 ^ w j.1
  map_one' := by simp
  map_mul' := by intro a b; simp [mul_pow]

/-- The geometric stabilizer of a chart point is the actual intersection
of the coordinate-character kernels on its nonzero coordinates. -/
def geometricStabilizer (i : Fin (n + 1)) (z : OtherCoordinate n i → k) :
    Subgroup (rootsOfUnity (w i) k) :=
  ⨅ j : {j : OtherCoordinate n i // z j ≠ 0}, (coordinateCharacter k n w i j.1).ker

/-- The actual ordinary localization in which all comparison formulas live. -/
abbrev ordinaryChart (i : Fin (n + 1)) :=
  Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) k)

/-- The actual localized projective coordinate, as a unit. -/
def coordinateUnit (i : Fin (n + 1)) : (ordinaryChart k n i)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit
    (S := ordinaryChart k n i) (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) k)).unit

/-- Weighted degree of a monomial in the remaining coordinates. -/
def monomialWeight (i : Fin (n + 1)) (a : OtherCoordinate n i →₀ ℕ) : ℕ :=
  a.sum (fun j e ↦ w j.1 * e)

/-- The value in the localization $k[x_0, \dots, x_n][x_i^{-1}]$ of a polynomial
$p = \sum_a c_a x^a$ in the coordinates other than $x_i$, at an integer character $t$: the sum
$\sum_a c_a x^a x_i^{e(a)}$, where $\mathrm{wt}(a) = \sum_{j \ne i} w_j a_j$ is the weighted degree
of $x^a$ and $e(a) = (t - \mathrm{wt}(a)) / w_i$ is integer division rounded down ($0$ when
$w_i = 0$). If $k$ has $w_i$ distinct $w_i$-th roots of unity and $p$ has character $t$ for their
action $x_j \mapsto \zeta^{w_j} x_j$, then $w_i$ divides $t - \mathrm{wt}(a)$ whenever $c_a \ne 0$,
so the division is exact. -/
def chartValue (i : Fin (n + 1)) (t : ℤ) (p : cyclicPolynomialRing k n i) :
    ordinaryChart k n i :=
  ∑ a ∈ p.support, algebraMap k (ordinaryChart k n i) (p.coeff a) *
    (∏ j : OtherCoordinate n i,
      algebraMap (MvPolynomial (Fin (n + 1)) k) (ordinaryChart k n i)
        (MvPolynomial.X j.1) ^ (a j)) *
      ((coordinateUnit k n i) ^ ((t - (monomialWeight n w i a : ℤ)) / (w i : ℤ)) :
        (ordinaryChart k n i)ˣ)

/-- The actual character-t polynomial space of the cyclic action. -/
def characterSpace (i : Fin (n + 1)) (t : ℤ) : Submodule k (cyclicPolynomialRing k n i) where
  carrier := {p | ∀ a : rootsOfUnity (w i) k,
    diagonalHom k (fun j : OtherCoordinate n i ↦ w j.1) a.1 p =
      MvPolynomial.C ((a.1 ^ t : kˣ) : k) * p}
  zero_mem' := by intro a; simp
  add_mem' := by intro p q hp hq a; simp [hp a, hq a, mul_add]
  smul_mem' := by
    intro c p hp a
    simp [hp a, Algebra.smul_def, mul_left_comm]

/-- The actual degree-t localized piece, generated by homogeneous fractions
whose numerator/denominator weighted degrees differ by t. -/
def shiftedPiece (i : Fin (n + 1)) (t : ℤ) : Submodule k (ordinaryChart k n i) :=
  Submodule.span k {x | ∃ m d : ℕ, ∃ p : MvPolynomial (Fin (n + 1)) k,
    p ∈ grading k n w d ∧ (d : ℤ) - m * (w i : ℤ) = t ∧
      x = algebraMap (MvPolynomial (Fin (n + 1)) k) (ordinaryChart k n i) p *
        ((coordinateUnit k n i) ^ (-(m : ℤ)) : (ordinaryChart k n i)ˣ)}

/-- All comparison maps are pinned by the actual localization formulas. -/
structure WeightedChartComparison (i : Fin (n + 1)) where
  invariantIso : invariantChartRing k n w i ≃+* chartRing k n w i
  invariant_normalization : ∀ p : invariantChartRing k n w i,
    HomogeneousLocalization.val (invariantIso p) = chartValue k n w i 0 p.1
  twistingIso : ∀ t : ℤ, characterSpace k n w i t ≃ₗ[k] shiftedPiece k n w i t
  twisting_normalization : ∀ (t : ℤ) (p : characterSpace k n w i t),
    (twistingIso t p).1 = chartValue k n w i t p.1
  twisting_module_law : ∀ (t : ℤ) (a : invariantChartRing k n w i)
      (p : characterSpace k n w i t),
    chartValue k n w i t (a.1 * p.1) =
      HomogeneousLocalization.val (invariantIso a) * chartValue k n w i t p.1

/-! ### Comparing the invariants and characters with the localized pieces -/

section Diagonal

variable {σ : Type} {F : Type u} [Field F] (v : σ → ℕ)

theorem diagonalHom_monomial (a : Fˣ) (s : σ →₀ ℕ) (c : F) :
    diagonalHom F v a (MvPolynomial.monomial s c) =
      MvPolynomial.monomial s ((a : F) ^ (s.sum fun j e => v j * e) * c) := by
  change MvPolynomial.aeval (fun j ↦ MvPolynomial.C ((a : F) ^ v j) * MvPolynomial.X j)
    (MvPolynomial.monomial s c) = _
  rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq (s := s)]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    ← pow_mul, Finset.prod_pow_eq_pow_sum, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul]
  ring

theorem coeff_diagonalHom (a : Fˣ) (p : MvPolynomial σ F) (s : σ →₀ ℕ) :
    (diagonalHom F v a p).coeff s = (a : F) ^ (s.sum fun j e => v j * e) * p.coeff s := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial t c =>
    rw [diagonalHom_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p q hp hq => simp [hp, hq, mul_add]

end Diagonal

section Membership

variable (i : Fin (n + 1))

private theorem mem_invariantChartRing_iff_diagonalHom (p : cyclicPolynomialRing k n i) :
    p ∈ invariantChartRing k n w i ↔
      ∀ g : rootsOfUnity (w i) k,
        diagonalHom k (fun j : OtherCoordinate n i ↦ w j.1) (g : kˣ) p = p :=
  Iff.rfl

private theorem mem_characterSpace_iff_diagonalHom (t : ℤ) (p : cyclicPolynomialRing k n i) :
    p ∈ characterSpace k n w i t ↔
      ∀ g : rootsOfUnity (w i) k,
        diagonalHom k (fun j : OtherCoordinate n i ↦ w j.1) (g : kˣ) p =
          MvPolynomial.C ((((g : kˣ) ^ t : kˣ)) : k) * p :=
  Iff.rfl

private theorem monomialWeight_eq (a : OtherCoordinate n i →₀ ℕ) :
    monomialWeight n w i a = a.sum fun j e => w j.1 * e := rfl

theorem monomialWeight_add (a b : OtherCoordinate n i →₀ ℕ) :
    monomialWeight n w i (a + b) = monomialWeight n w i a + monomialWeight n w i b :=
  Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

private theorem exists_isPrimitiveRoot [IsAlgClosed k] [CharZero k] (hwi : 0 < w i) :
    ∃ ζ : rootsOfUnity (w i) k, IsPrimitiveRoot ((ζ : kˣ) : k) (w i) := by
  have : NeZero (w i) := ⟨hwi.ne'⟩
  have : NeZero ((w i : ℕ) : k) := ⟨by exact_mod_cast hwi.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.prim (M := k) (n := w i)
  exact ⟨hζ.toRootsOfUnity, by simpa using hζ⟩

theorem mem_invariantChartRing_iff [IsAlgClosed k] [CharZero k] (hwi : 0 < w i)
    (p : cyclicPolynomialRing k n i) :
    p ∈ invariantChartRing k n w i ↔ ∀ s, p.coeff s ≠ 0 → w i ∣ monomialWeight n w i s := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot k n w i hwi
  rw [mem_invariantChartRing_iff_diagonalHom]
  constructor
  · intro hp s hs
    have h := congrArg (fun q : cyclicPolynomialRing k n i => q.coeff s) (hp ζ)
    simp only [coeff_diagonalHom] at h
    rw [← hζ.pow_eq_one_iff_dvd, monomialWeight_eq]
    exact mul_right_cancel₀ hs (h.trans (one_mul _).symm)
  · intro h g
    ext s
    rw [coeff_diagonalHom]
    by_cases hs : p.coeff s = 0
    · rw [hs, mul_zero]
    · obtain ⟨m, hm⟩ := h s hs
      have hg : ((g : kˣ) : k) ^ w i = 1 := by
        have h1 : (g : kˣ) ^ w i = 1 := (mem_rootsOfUnity (w i) (g : kˣ)).mp g.2
        rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
      rw [← monomialWeight_eq, hm, pow_mul, hg, one_pow, one_mul]

theorem mem_characterSpace_iff [IsAlgClosed k] [CharZero k] (hwi : 0 < w i) (t : ℤ)
    (p : cyclicPolynomialRing k n i) :
    p ∈ characterSpace k n w i t ↔
      ∀ s, p.coeff s ≠ 0 → (w i : ℤ) ∣ (monomialWeight n w i s : ℤ) - t := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot k n w i hwi
  have hζu : IsPrimitiveRoot (ζ : kˣ) (w i) := IsPrimitiveRoot.coe_units_iff.mp hζ
  rw [mem_characterSpace_iff_diagonalHom]
  constructor
  · intro hp s hs
    have h := congrArg (fun q : cyclicPolynomialRing k n i => q.coeff s) (hp ζ)
    simp only [coeff_diagonalHom, MvPolynomial.coeff_C_mul] at h
    have h2 : ((ζ : kˣ) : k) ^ (monomialWeight n w i s) = (((ζ : kˣ) ^ t : kˣ) : k) :=
      mul_right_cancel₀ hs h
    have h3 : (ζ : kˣ) ^ ((monomialWeight n w i s : ℤ)) = (ζ : kˣ) ^ t := by
      apply Units.val_injective
      rw [zpow_natCast, Units.val_pow_eq_pow_val, h2]
    rw [← hζu.zpow_eq_one_iff_dvd, zpow_sub, h3, mul_inv_cancel]
  · intro h g
    ext s
    rw [coeff_diagonalHom, MvPolynomial.coeff_C_mul]
    by_cases hs : p.coeff s = 0
    · rw [hs, mul_zero, mul_zero]
    · obtain ⟨m, hm⟩ := h s hs
      have hg : (g : kˣ) ^ w i = 1 := (mem_rootsOfUnity (w i) (g : kˣ)).mp g.2
      have h4 : (g : kˣ) ^ ((monomialWeight n w i s : ℤ)) = (g : kˣ) ^ t := by
        have : (monomialWeight n w i s : ℤ) = t + (w i : ℤ) * m := by omega
        rw [this, zpow_add, zpow_mul, zpow_natCast, hg, one_zpow, mul_one]
      congr 1
      rw [← h4, zpow_natCast, Units.val_pow_eq_pow_val, monomialWeight_eq]

theorem mem_characterSpace_zero (p : cyclicPolynomialRing k n i) :
    p ∈ characterSpace k n w i 0 ↔ p ∈ invariantChartRing k n w i := by
  rw [mem_characterSpace_iff_diagonalHom, mem_invariantChartRing_iff_diagonalHom]
  simp

end Membership

section ChartValue

variable (i : Fin (n + 1))

-- The localized monomial `x^a * x_i^((t - wt a) / w_i)`, the value of `chartValue t` at `x^a`.
private noncomputable def chartMonomial (t : ℤ) (a : OtherCoordinate n i →₀ ℕ) :
    ordinaryChart k n i :=
  (∏ j : OtherCoordinate n i,
      algebraMap (MvPolynomial (Fin (n + 1)) k) (ordinaryChart k n i)
        (MvPolynomial.X j.1) ^ (a j)) *
    ((coordinateUnit k n i ^ ((t - (monomialWeight n w i a : ℤ)) / (w i : ℤ)) :
      (ordinaryChart k n i)ˣ) : ordinaryChart k n i)

private theorem chartValue_eq_sum (t : ℤ) (p : cyclicPolynomialRing k n i) :
    chartValue k n w i t p =
      ∑ a ∈ p.support,
        algebraMap k (ordinaryChart k n i) (p.coeff a) * chartMonomial k n w i t a := by
  simp only [chartValue, chartMonomial, mul_assoc]

private theorem chartValue_eq_sum_of_subset (t : ℤ) (p : cyclicPolynomialRing k n i)
    {S : Finset (OtherCoordinate n i →₀ ℕ)} (hS : p.support ⊆ S) :
    chartValue k n w i t p =
      ∑ a ∈ S, algebraMap k (ordinaryChart k n i) (p.coeff a) * chartMonomial k n w i t a := by
  rw [chartValue_eq_sum]
  refine Finset.sum_subset hS fun a _ ha => ?_
  rw [MvPolynomial.notMem_support_iff.mp ha, map_zero, zero_mul]

theorem chartValue_add (t : ℤ) (p q : cyclicPolynomialRing k n i) :
    chartValue k n w i t (p + q) = chartValue k n w i t p + chartValue k n w i t q := by
  classical
  rw [chartValue_eq_sum_of_subset k n w i t (p + q) MvPolynomial.support_add,
    chartValue_eq_sum_of_subset k n w i t p Finset.subset_union_left,
    chartValue_eq_sum_of_subset k n w i t q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [add_mul]

theorem chartValue_smul (t : ℤ) (c : k) (p : cyclicPolynomialRing k n i) :
    chartValue k n w i t (c • p) = c • chartValue k n w i t p := by
  rw [chartValue_eq_sum_of_subset k n w i t (c • p) MvPolynomial.support_smul, chartValue_eq_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Algebra.smul_def, mul_assoc]

private theorem chartValue_monomial (t : ℤ) (s : OtherCoordinate n i →₀ ℕ) (c : k) :
    chartValue k n w i t (MvPolynomial.monomial s c) =
      algebraMap k (ordinaryChart k n i) c * chartMonomial k n w i t s := by
  classical
  rw [chartValue_eq_sum_of_subset k n w i t _ MvPolynomial.support_monomial_subset,
    Finset.sum_singleton]
  simp [MvPolynomial.coeff_monomial]

-- `chartValue t` as a `k`-linear map.
private noncomputable def chartValueLinear (t : ℤ) :
    cyclicPolynomialRing k n i →ₗ[k] ordinaryChart k n i where
  toFun := chartValue k n w i t
  map_add' := chartValue_add k n w i t
  map_smul' := chartValue_smul k n w i t

theorem chartValue_one : chartValue k n w i 0 (1 : cyclicPolynomialRing k n i) = 1 := by
  rw [← MvPolynomial.C_1, ← MvPolynomial.monomial_zero', chartValue_monomial]
  simp [chartMonomial, monomialWeight_eq]

private theorem chartMonomial_mul (t : ℤ) (a b : OtherCoordinate n i →₀ ℕ)
    (ha : w i ∣ monomialWeight n w i a) :
    chartMonomial k n w i 0 a * chartMonomial k n w i t b = chartMonomial k n w i t (a + b) := by
  have hexp : ((0 : ℤ) - monomialWeight n w i a) / (w i : ℤ) +
      (t - monomialWeight n w i b) / (w i : ℤ) =
        (t - monomialWeight n w i (a + b)) / (w i : ℤ) := by
    rw [monomialWeight_add, Nat.cast_add,
      show t - ((monomialWeight n w i a : ℤ) + monomialWeight n w i b) =
        ((0 : ℤ) - monomialWeight n w i a) + (t - monomialWeight n w i b) by ring,
      Int.add_ediv_of_dvd_left]
    exact (Int.dvd_neg.mpr (Int.natCast_dvd_natCast.mpr ha)).trans (by simp)
  simp only [chartMonomial, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, ← hexp, zpow_add,
    Units.val_mul]
  ring

-- `chartValue t` is linear over polynomials whose supported monomials have weight divisible
-- by `w i`, acting through `chartValue 0`. These are precisely the invariants under the
-- hypotheses of `mem_invariantChartRing_iff`. At `t = 0` this gives multiplicativity.
theorem chartValue_mul (t : ℤ) (a p : cyclicPolynomialRing k n i)
    (ha : ∀ s ∈ a.support, w i ∣ monomialWeight n w i s) :
    chartValue k n w i t (a * p) = chartValue k n w i 0 a * chartValue k n w i t p := by
  classical
  have hexp : a * p = ∑ α ∈ a.support, ∑ β ∈ p.support,
      MvPolynomial.monomial (α + β) (a.coeff α * p.coeff β) := by
    conv_lhs => rw [a.as_sum, p.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  have hL : chartValue k n w i t (a * p) = ∑ α ∈ a.support, ∑ β ∈ p.support,
      algebraMap k (ordinaryChart k n i) (a.coeff α * p.coeff β) *
        chartMonomial k n w i t (α + β) := by
    rw [hexp]
    change chartValueLinear k n w i t _ = _
    simp only [map_sum]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      chartValue_monomial k n w i t _ _
  rw [hL, chartValue_eq_sum, chartValue_eq_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β _ => ?_
  rw [← chartMonomial_mul k n w i t α β (ha α hα), map_mul]
  ring

end ChartValue

section Injective

variable (i : Fin (n + 1))

-- Setting `x_i = 1`, a retraction of the inclusion of the other coordinates.
private noncomputable def retractOther :
    MvPolynomial (Fin (n + 1)) k →ₐ[k] cyclicPolynomialRing k n i :=
  MvPolynomial.aeval fun j => if h : j = i then 1 else MvPolynomial.X ⟨j, h⟩

private theorem retractOther_X_self : retractOther k n i (MvPolynomial.X i) = 1 := by
  simp [retractOther]

private theorem retractOther_rename (p : cyclicPolynomialRing k n i) :
    retractOther k n i (MvPolynomial.rename Subtype.val p) = p := by
  have : (retractOther k n i).comp
      (MvPolynomial.rename (R := k) (Subtype.val : OtherCoordinate n i → Fin (n + 1))) =
      AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [retractOther, j.2]
  exact congrArg (fun f : cyclicPolynomialRing k n i →ₐ[k] cyclicPolynomialRing k n i => f p) this

private theorem coordinateUnit_val :
    ((coordinateUnit k n i : (ordinaryChart k n i)ˣ) : ordinaryChart k n i) =
      algebraMap (MvPolynomial (Fin (n + 1)) k) (ordinaryChart k n i) (MvPolynomial.X i) :=
  IsUnit.unit_spec _

private theorem coordinateUnit_zpow_of_nonneg {e : ℤ} (he : 0 ≤ e) :
    (((coordinateUnit k n i) ^ e : (ordinaryChart k n i)ˣ) : ordinaryChart k n i) =
      algebraMap (MvPolynomial (Fin (n + 1)) k) (ordinaryChart k n i)
        (MvPolynomial.X i ^ e.toNat) := by
  rw [← Int.toNat_of_nonneg he, zpow_natCast, Units.val_pow_eq_pow_val, coordinateUnit_val,
    map_pow, Int.toNat_natCast]

private theorem algebraMap_ordinaryChart_injective :
    Function.Injective (algebraMap (MvPolynomial (Fin (n + 1)) k) (ordinaryChart k n i)) :=
  IsLocalization.injective (ordinaryChart k n i)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero i))

private theorem rename_monomial_one (a : OtherCoordinate n i →₀ ℕ) :
    MvPolynomial.rename Subtype.val (MvPolynomial.monomial a (1 : k)) =
      ∏ j : OtherCoordinate n i, MvPolynomial.X j.1 ^ a j := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod, map_prod]
  simp only [map_pow, MvPolynomial.rename_X]
  exact Finset.prod_subset (Finset.subset_univ _)
    (fun j _ hj => by rw [Finsupp.notMem_support_iff.mp hj, pow_zero])

private theorem prod_algebraMap_X (a : OtherCoordinate n i →₀ ℕ) :
    (∏ j : OtherCoordinate n i,
      algebraMap (MvPolynomial (Fin (n + 1)) k) (ordinaryChart k n i)
        (MvPolynomial.X j.1) ^ (a j)) =
      algebraMap (MvPolynomial (Fin (n + 1)) k) (ordinaryChart k n i)
        (MvPolynomial.rename Subtype.val (MvPolynomial.monomial a (1 : k))) := by
  rw [rename_monomial_one, map_prod]
  simp only [map_pow]

theorem chartValue_injective (t : ℤ) : Function.Injective (chartValue k n w i t) := by
  classical
  intro p q hpq
  have h0 : chartValue k n w i t (p - q) = 0 := by
    change chartValueLinear k n w i t (p - q) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hpq
  rw [← sub_eq_zero]
  generalize p - q = r at h0 ⊢
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ a ∈ r.support,
      0 ≤ (N : ℤ) + (t - (monomialWeight n w i a : ℤ)) / (w i : ℤ) := by
    refine ⟨∑ a ∈ r.support, (-((t - (monomialWeight n w i a : ℤ)) / (w i : ℤ))).toNat,
      fun a ha => ?_⟩
    have h1 : (((-((t - (monomialWeight n w i a : ℤ)) / (w i : ℤ))).toNat : ℕ) : ℤ) ≤
        ((∑ a ∈ r.support, (-((t - (monomialWeight n w i a : ℤ)) / (w i : ℤ))).toNat : ℕ) : ℤ) := by
      exact_mod_cast Finset.single_le_sum
        (f := fun a => (-((t - (monomialWeight n w i a : ℤ)) / (w i : ℤ))).toNat)
        (fun _ _ => Nat.zero_le _) ha
    have h2 := Int.self_le_toNat (-((t - (monomialWeight n w i a : ℤ)) / (w i : ℤ)))
    omega
  let F : MvPolynomial (Fin (n + 1)) k := ∑ a ∈ r.support,
    MvPolynomial.C (r.coeff a) * MvPolynomial.rename Subtype.val (MvPolynomial.monomial a (1 : k)) *
      MvPolynomial.X i ^ ((N : ℤ) + (t - (monomialWeight n w i a : ℤ)) / (w i : ℤ)).toNat
  have hF : algebraMap (MvPolynomial (Fin (n + 1)) k) (ordinaryChart k n i) F =
      ((coordinateUnit k n i ^ (N : ℤ) : (ordinaryChart k n i)ˣ) : ordinaryChart k n i) *
        chartValue k n w i t r := by
    rw [chartValue_eq_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_mul, map_mul, ← coordinateUnit_zpow_of_nonneg k n i (hN a ha), zpow_add,
      Units.val_mul, chartMonomial, prod_algebraMap_X, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
    ring
  rw [h0, mul_zero] at hF
  have h1 := congrArg (retractOther k n i)
    (algebraMap_ordinaryChart_injective k n i (hF.trans (map_zero _).symm))
  rw [map_zero] at h1
  rw [← h1]
  simp only [F, map_sum, map_mul, MvPolynomial.algHom_C, retractOther_rename, map_pow,
    retractOther_X_self, one_pow, mul_one]
  conv_lhs => rw [r.as_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]

end Injective

section Images

variable (i : Fin (n + 1))

-- The exponents of the coordinates other than `x_i`.
private noncomputable abbrev otherExponents (b : Fin (n + 1) →₀ ℕ) : OtherCoordinate n i →₀ ℕ :=
  b.subtypeDomain (· ≠ i)

private theorem exponents_split (b : Fin (n + 1) →₀ ℕ) :
    b = (otherExponents n i b).mapDomain Subtype.val + Finsupp.single i (b i) := by
  ext j
  by_cases hj : j = i
  · subst hj
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.mapDomain_of_notMem_range, zero_add]
    rintro ⟨j', hj'⟩
    exact j'.2 hj'
  · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, add_zero]
    have : j = Subtype.val (⟨j, hj⟩ : OtherCoordinate n i) := rfl
    rw [this, Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
    rfl

private theorem monomial_split (b : Fin (n + 1) →₀ ℕ) (c : k) :
    MvPolynomial.monomial b c =
      MvPolynomial.rename Subtype.val (MvPolynomial.monomial (otherExponents n i b) c) *
        MvPolynomial.X i ^ (b i) := by
  conv_lhs => rw [exponents_split n i b]
  rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]

private theorem weight_split (b : Fin (n + 1) →₀ ℕ) :
    Finsupp.weight w b = monomialWeight n w i (otherExponents n i b) + w i * b i := by
  conv_lhs => rw [exponents_split n i b]
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun j c => c • w j) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _),
    Finsupp.sum_single_index (h := fun j c => c • w j) (zero_smul _ _), monomialWeight_eq]
  simp only [smul_eq_mul, mul_comm]

private theorem retractOther_monomial (b : Fin (n + 1) →₀ ℕ) (c : k) :
    retractOther k n i (MvPolynomial.monomial b c) =
      MvPolynomial.monomial (otherExponents n i b) c := by
  rw [monomial_split, map_mul, retractOther_rename, map_pow, retractOther_X_self, one_pow, mul_one]

private theorem rename_monomial_mem (a : OtherCoordinate n i →₀ ℕ) (c : k) :
    MvPolynomial.rename Subtype.val (MvPolynomial.monomial a c) ∈
      grading k n w (monomialWeight n w i a) := by
  rw [grading, MvPolynomial.mem_weightedHomogeneousSubmodule, MvPolynomial.rename_monomial]
  apply MvPolynomial.isWeightedHomogeneous_monomial
  rw [Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun j c => c • w j) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _), monomialWeight_eq]
  simp only [smul_eq_mul, mul_comm]

private theorem X_mem_grading :
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) k) ∈ grading k n w (w i) := by
  rw [grading, MvPolynomial.mem_weightedHomogeneousSubmodule]
  exact MvPolynomial.isWeightedHomogeneous_X k w i

private theorem X_pow_mem_grading (e : ℕ) :
    (MvPolynomial.X i ^ e : MvPolynomial (Fin (n + 1)) k) ∈ grading k n w (w i * e) := by
  rw [grading, MvPolynomial.mem_weightedHomogeneousSubmodule, mul_comm]
  exact (MvPolynomial.isWeightedHomogeneous_X k w i).pow e

private theorem localization_mk_eq (m : ℕ) (x : MvPolynomial (Fin (n + 1)) k)
    (h : MvPolynomial.X i ^ m ∈ Submonoid.powers (MvPolynomial.X i)) :
    (Localization.mk x ⟨MvPolynomial.X i ^ m, h⟩ : ordinaryChart k n i) =
      algebraMap (MvPolynomial (Fin (n + 1)) k) (ordinaryChart k n i) x *
        ((coordinateUnit k n i ^ (-(m : ℤ)) : (ordinaryChart k n i)ˣ) : ordinaryChart k n i) := by
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
  have hm := coordinateUnit_zpow_of_nonneg k n i (Int.natCast_nonneg m)
  rw [Int.toNat_natCast] at hm
  change _ = _ * algebraMap (MvPolynomial (Fin (n + 1)) k) (ordinaryChart k n i)
    (MvPolynomial.X i ^ m)
  rw [← hm, mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    mul_one]

-- The value at `x_i = 1` of a homogeneous `x` of degree `d` is sent to `x / x_i^m` when
-- `d - m * w_i = t`.
private theorem chartValue_retractOther (hwi : 0 < w i) (t : ℤ) (m d : ℕ)
    (x : MvPolynomial (Fin (n + 1)) k) (hx : x ∈ grading k n w d) (hdt : (d : ℤ) - m * w i = t) :
    chartValue k n w i t (retractOther k n i x) =
      algebraMap (MvPolynomial (Fin (n + 1)) k) (ordinaryChart k n i) x *
        ((coordinateUnit k n i ^ (-(m : ℤ)) : (ordinaryChart k n i)ˣ) : ordinaryChart k n i) := by
  classical
  have hxs : ∀ b ∈ x.support, Finsupp.weight w b = d := fun b hb =>
    ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mp hx)
      (MvPolynomial.mem_support_iff.mp hb)
  conv_lhs => rw [x.as_sum]
  conv_rhs => rw [x.as_sum]
  rw [map_sum, map_sum, Finset.sum_mul]
  change chartValueLinear k n w i t _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  change chartValue k n w i t _ = _
  have hw := weight_split n w i b
  rw [hxs b hb] at hw
  have hexp : (t - (monomialWeight n w i (otherExponents n i b) : ℤ)) / (w i : ℤ) =
      (b i : ℤ) + (-(m : ℤ)) := by
    have h1 : t - (monomialWeight n w i (otherExponents n i b) : ℤ) =
        (w i : ℤ) * ((b i : ℤ) - m) := by
      rw [← hdt, hw]
      push_cast
      ring
    rw [h1, Int.mul_ediv_cancel_left _ (by exact_mod_cast hwi.ne')]
    ring
  have hb' := coordinateUnit_zpow_of_nonneg k n i (Int.natCast_nonneg (b i))
  rw [Int.toNat_natCast] at hb'
  have hc : MvPolynomial.monomial (otherExponents n i b) (x.coeff b) =
      MvPolynomial.C (x.coeff b) * MvPolynomial.monomial (otherExponents n i b) (1 : k) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [retractOther_monomial, chartValue_monomial, chartMonomial, hexp, zpow_add, Units.val_mul, hb',
    prod_algebraMap_X, monomial_split k n i b, map_mul, hc, map_mul, MvPolynomial.algHom_C,
    map_mul, ← IsScalarTower.algebraMap_apply]
  ring

private theorem retractOther_mem_characterSpace [IsAlgClosed k] [CharZero k] (hwi : 0 < w i)
    (t : ℤ) (m d : ℕ) (x : MvPolynomial (Fin (n + 1)) k) (hx : x ∈ grading k n w d)
    (hdt : (d : ℤ) - m * w i = t) :
    retractOther k n i x ∈ characterSpace k n w i t := by
  classical
  have hxs : ∀ b ∈ x.support, Finsupp.weight w b = d := fun b hb =>
    ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mp hx)
      (MvPolynomial.mem_support_iff.mp hb)
  rw [x.as_sum, map_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [retractOther_monomial, mem_characterSpace_iff k n w i hwi]
  intro s hs
  have hsb : otherExponents n i b = s := by
    by_contra hne
    exact hs (by simp [MvPolynomial.coeff_monomial, hne])
  rw [← hsb]
  have hw := weight_split n w i b
  rw [hxs b hb] at hw
  refine ⟨(m : ℤ) - b i, ?_⟩
  rw [← hdt, hw]
  push_cast
  ring

theorem chartValue_mem_shiftedPiece [IsAlgClosed k] [CharZero k] (hwi : 0 < w i) (t : ℤ)
    (p : cyclicPolynomialRing k n i) (hp : p ∈ characterSpace k n w i t) :
    chartValue k n w i t p ∈ shiftedPiece k n w i t := by
  classical
  rw [chartValue_eq_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  obtain ⟨e, he⟩ := (mem_characterSpace_iff k n w i hwi t p).mp hp a
    (MvPolynomial.mem_support_iff.mp ha)
  have hexp : (t - (monomialWeight n w i a : ℤ)) / (w i : ℤ) = (-e).toNat + (-(e.toNat : ℤ)) := by
    rw [show t - (monomialWeight n w i a : ℤ) = (w i : ℤ) * (-e) by rw [mul_neg, ← he]; ring,
      Int.mul_ediv_cancel_left _ (by exact_mod_cast hwi.ne')]
    have := Int.toNat_sub_toNat_neg (-e)
    rw [neg_neg] at this
    omega
  have hu := coordinateUnit_zpow_of_nonneg k n i (Int.natCast_nonneg (-e).toNat)
  rw [Int.toNat_natCast] at hu
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨e.toNat, monomialWeight n w i a + w i * (-e).toNat,
    MvPolynomial.rename Subtype.val (MvPolynomial.monomial a (1 : k)) *
      MvPolynomial.X i ^ (-e).toNat,
    SetLike.mul_mem_graded (rename_monomial_mem k n w i a 1) (X_pow_mem_grading k n w i _), ?_, ?_⟩
  · have h1 := Int.toNat_sub_toNat_neg e
    push_cast
    nlinarith [h1, he]
  · rw [chartMonomial, hexp, zpow_add, Units.val_mul, hu, prod_algebraMap_X, map_mul]
    ring

theorem exists_chartValue_eq [IsAlgClosed k] [CharZero k] (hwi : 0 < w i) (t : ℤ)
    (y : ordinaryChart k n i) (hy : y ∈ shiftedPiece k n w i t) :
    ∃ p ∈ characterSpace k n w i t, chartValue k n w i t p = y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, d, x, hx, hdt, rfl⟩ := hy
    exact ⟨retractOther k n i x, retractOther_mem_characterSpace k n w i hwi t m d x hx hdt,
      chartValue_retractOther k n w i hwi t m d x hx hdt⟩
  | zero => exact ⟨0, zero_mem _, (chartValueLinear k n w i t).map_zero⟩
  | add y z _ _ hy hz =>
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨q, hq, rfl⟩ := hz
    exact ⟨p + q, add_mem hp hq, chartValue_add k n w i t p q⟩
  | smul c y _ hy =>
    obtain ⟨p, hp, rfl⟩ := hy
    exact ⟨c • p, Submodule.smul_mem _ c hp, chartValue_smul k n w i t c p⟩

theorem val_mem_shiftedPiece (z : chartRing k n w i) :
    HomogeneousLocalization.val z ∈ shiftedPiece k n w i 0 := by
  obtain ⟨m, x, hx, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (grading k n w)
    (X_mem_grading k n w i) z
  rw [HomogeneousLocalization.Away.val_mk, localization_mk_eq]
  exact Submodule.subset_span ⟨m, m • w i, x, hx, by push_cast [smul_eq_mul]; ring, rfl⟩

theorem exists_val_eq (y : ordinaryChart k n i) (hy : y ∈ shiftedPiece k n w i 0) :
    ∃ z : chartRing k n w i, HomogeneousLocalization.val z = y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, d, x, hx, hdt, rfl⟩ := hy
    have hd : d = m • w i := by
      rw [smul_eq_mul]
      exact_mod_cast (sub_eq_zero.mp hdt : (d : ℤ) = m * w i)
    subst hd
    exact ⟨HomogeneousLocalization.Away.mk (grading k n w) (X_mem_grading k n w i) m x hx, by
      rw [HomogeneousLocalization.Away.val_mk, localization_mk_eq]⟩
  | zero => exact ⟨0, HomogeneousLocalization.val_zero⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hz
    exact ⟨a + b, HomogeneousLocalization.val_add a b⟩
  | smul c y _ hy =>
    obtain ⟨a, rfl⟩ := hy
    exact ⟨c • a, HomogeneousLocalization.val_smul _ c a⟩

end Images

section Comparison

variable [IsAlgClosed k] [CharZero k] (i : Fin (n + 1))

private theorem support_dvd_of_mem (hwi : 0 < w i) (a : invariantChartRing k n w i) :
    ∀ s ∈ (a : cyclicPolynomialRing k n i).support, w i ∣ monomialWeight n w i s :=
  fun s hs => (mem_invariantChartRing_iff k n w i hwi a).mp a.2 s
    (MvPolynomial.mem_support_iff.mp hs)

-- `chartValue 0` on the invariants, as a ring homomorphism.
private noncomputable def invariantChartValue (hwi : 0 < w i) :
    invariantChartRing k n w i →+* ordinaryChart k n i where
  toFun p := chartValue k n w i 0 p
  map_one' := chartValue_one k n w i
  map_mul' a b := chartValue_mul k n w i 0 a b (support_dvd_of_mem k n w i hwi a)
  map_zero' := (chartValueLinear k n w i 0).map_zero
  map_add' a b := chartValue_add k n w i 0 a b

private theorem invariantChartValue_mem_range (hwi : 0 < w i) (p : invariantChartRing k n w i) :
    invariantChartValue k n w i hwi p ∈
      (algebraMap (chartRing k n w i) (ordinaryChart k n i)).range := by
  obtain ⟨z, hz⟩ := exists_val_eq k n w i _ (chartValue_mem_shiftedPiece k n w i hwi 0 p
    ((mem_characterSpace_zero k n w i p).mpr p.2))
  exact ⟨z, hz⟩

-- `chartValue 0` on the invariants, onto the image of the degree-zero localization.
private noncomputable def toValRange (hwi : 0 < w i) :
    invariantChartRing k n w i →+* (algebraMap (chartRing k n w i) (ordinaryChart k n i)).range :=
  (invariantChartValue k n w i hwi).codRestrict _ (invariantChartValue_mem_range k n w i hwi)

private theorem toValRange_bijective (hwi : 0 < w i) :
    Function.Bijective (toValRange k n w i hwi) := by
  refine ⟨fun a b h => Subtype.ext (chartValue_injective k n w i 0 (congrArg Subtype.val h)), ?_⟩
  rintro ⟨y, z, rfl⟩
  obtain ⟨p, hp, hpy⟩ := exists_chartValue_eq k n w i hwi 0 _ (val_mem_shiftedPiece k n w i z)
  exact ⟨⟨p, (mem_characterSpace_zero k n w i p).mp hp⟩, Subtype.ext hpy⟩

-- The degree-zero localization, identified with its image in the ordinary localization.
private noncomputable def valRangeEquiv :
    chartRing k n w i ≃+* (algebraMap (chartRing k n w i) (ordinaryChart k n i)).range :=
  RingEquiv.ofBijective (algebraMap (chartRing k n w i) (ordinaryChart k n i)).rangeRestrict
    ⟨fun _ _ h => HomogeneousLocalization.val_injective _ (congrArg Subtype.val h),
      (algebraMap (chartRing k n w i) (ordinaryChart k n i)).rangeRestrict_surjective⟩

-- `chartValue t` from the character-`t` polynomials to the degree-`t` piece.
private noncomputable def twistingMap (hwi : 0 < w i) (t : ℤ) :
    characterSpace k n w i t →ₗ[k] shiftedPiece k n w i t :=
  ((chartValueLinear k n w i t).comp (characterSpace k n w i t).subtype).codRestrict _
    fun p => chartValue_mem_shiftedPiece k n w i hwi t p p.2

private theorem twistingMap_bijective (hwi : 0 < w i) (t : ℤ) :
    Function.Bijective (twistingMap k n w i hwi t) := by
  refine ⟨fun a b h => Subtype.ext (chartValue_injective k n w i t (congrArg Subtype.val h)), ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨p, hp, hpy⟩ := exists_chartValue_eq k n w i hwi t y hy
  exact ⟨⟨p, hp⟩, Subtype.ext hpy⟩

-- The ring isomorphism from the invariants to the degree-zero localization.
private noncomputable def invariantIsoOf (hwi : 0 < w i) :
    invariantChartRing k n w i ≃+* chartRing k n w i :=
  (RingEquiv.ofBijective _ (toValRange_bijective k n w i hwi)).trans (valRangeEquiv k n w i).symm

private theorem val_invariantIsoOf (hwi : 0 < w i) (p : invariantChartRing k n w i) :
    HomogeneousLocalization.val (invariantIsoOf k n w i hwi p) = chartValue k n w i 0 p :=
  congrArg Subtype.val ((valRangeEquiv k n w i).apply_symm_apply (toValRange k n w i hwi p))

-- The comparison for the chart of `x_i`.
private noncomputable def comparisonOf (hwi : 0 < w i) : WeightedChartComparison k n w i where
  invariantIso := invariantIsoOf k n w i hwi
  invariant_normalization := val_invariantIsoOf k n w i hwi
  twistingIso t := LinearEquiv.ofBijective _ (twistingMap_bijective k n w i hwi t)
  twisting_normalization _ _ := rfl
  twisting_module_law t a p := by
    rw [val_invariantIsoOf]
    exact chartValue_mul k n w i t a p (support_dvd_of_mem k n w i hwi a)

end Comparison

end MathlibExt.AlgebraicGeometry.WeightedProjectiveCharts

end

public noncomputable section

namespace WantedExt.AlgebraicGeometry.WeightedProjectiveChartsWanted

open MathlibExt.AlgebraicGeometry.WeightedProjectiveCharts

-- The name is fixed by the page's statement.
/-- **Cyclic quotient charts of weighted projective space.** For an algebraically closed field $k$
of characteristic zero, positive weights $w_0, …, w_n$ and an index $i$, the ring of invariants of
$k[x_j : j ≠ i]$ under $μ_{w_i}$, acting by $ζ · x_j = ζ^{w_j} x_j$, is isomorphic to the
degree-zero homogeneous localization of $k[x_0, …, x_n]$ at $x_i$ (the chart $D_+(x_i)$ of
$\mathbb P(w_0, …, w_n)$; Dolgachev, §1.3.3), and for every $t ∈ ℤ$ the polynomials of character $t$
are isomorphic to the degree-$t$ part of $k[x_0, …, x_n][x_i^{-1}]$, compatibly with the module
structures; all these maps are given by $x^a ↦ x^a x_i^{(t - \mathrm{wt}(a))/w_i}$
(`WeightedChartComparison`). -/
@[nolint defsWithUnderscore]
public def weighted_chart_comparison (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (n : ℕ) (w : Fin (n + 1) → ℕ) (hw : ∀ j, 0 < w j) (i : Fin (n + 1)) :
    WeightedChartComparison k n w i :=
  comparisonOf k n w i (hw i)

end WantedExt.AlgebraicGeometry.WeightedProjectiveChartsWanted

end
