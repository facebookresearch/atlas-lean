/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.NonarchimedeanBanachAlgebra
public import Mathlib.Analysis.Normed.Unbundled.SmoothingSeminorm
public import Mathlib.RingTheory.Nilpotent.Basic
import MathlibExt.Analysis.SpecificLimits.RootTest

/-!
# Spectral seminorms on non-Archimedean Banach algebras

The spectral seminorm is Mathlib's `smoothingFun` applied to the given Banach norm.
`UniformSpectral.spectral` relates it to power-boundedness, topological nilpotence and
reducedness. The algebra may be the zero ring.
-/

@[expose] public noncomputable section

namespace UniformSpectral

open Filter WantedExt.AlgebraicGeometry.NonarchimedeanBanachAlgebraWanted
open scoped Topology

variable {K A : Type} [NormedField K] [CommRing A] [Algebra K A]

/-- The given non-Archimedean Banach norm `v` as a ring seminorm, with the same values. -/
def ring (v : A → ℝ) (h : BanachNormConds K A v) : RingSeminorm A where
  toFun := v
  map_zero' := (h.2.1 _).mpr rfl
  add_le' x y := (h.2.2.1 x y).trans
    (max_le (le_add_of_nonneg_right (h.1 _)) (le_add_of_nonneg_left (h.1 _)))
  neg' x := by simpa using h.2.2.2.2.2.1 (-1 : K) x
  mul_le' := h.2.2.2.1

/-- Power-boundedness for `v`: a single real upper bound works for the values of all
nonnegative powers, including the zeroth power. -/
def bounded (v : A → ℝ) (x : A) : Prop := ∃ C : ℝ, ∀ n : ℕ, v (x ^ n) ≤ C

/-- For an algebra norm `v` and its spectral seminorm `ρ`, uniformity means that `ρ`
vanishes exactly at zero and is equivalent to `v` by two positive comparison constants. -/
def uniform (v ρ : A → ℝ) : Prop :=
  (∀ x, ρ x = 0 ↔ x = 0) ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x, c * v x ≤ ρ x ∧ ρ x ≤ C * v x

private lemma comparison (μ ν : RingSeminorm A) (hn : IsPowMul ν) (le : ∀ x, ν x ≤ μ x)
    (x : A) : ν x ≤ smoothingFun μ x := by
  apply le_ciInf
  intro n
  have h := Real.rpow_le_rpow (apply_nonneg ν (x ^ (n : ℕ))) (le _) (by positivity :
    0 ≤ 1 / (n : ℝ))
  rw [hn x n.pos, one_div, Real.pow_rpow_inv_natCast (apply_nonneg ν x) n.pos.ne'] at h
  simpa only [one_div] using h

private lemma powerBound (μ : RingSeminorm A) (h : μ 1 ≤ 1) (x : A) (hb : bounded μ x) :
    smoothingFun μ x ≤ 1 := by
  obtain ⟨C, ub⟩ := hb
  by_contra! hx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max 1 C) hx
  cases n with
  | zero => exact hn.not_ge (by rw [pow_zero]; exact le_max_left _ _)
  | succ n =>
    rw [← isPowMul_smoothingFun μ h x (Nat.succ_pos n)] at hn
    exact hn.not_ge ((smoothingFun_le_self μ _).trans ((ub _).trans (le_max_right _ _)))

private lemma vanishes (μ : RingSeminorm A) (h : μ 1 ≤ 1) (x : A) :
    Tendsto (fun n : ℕ => μ (x ^ n)) atTop (𝓝 0) ↔ smoothingFun μ x < 1 := by
  constructor
  · intro lim
    obtain ⟨n, hn, hx⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (lim.eventually_lt_const zero_lt_one)).exists
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    exact (smoothingFun_le μ x ⟨n, hn⟩).trans_lt
      (Real.rpow_lt_one (apply_nonneg μ (x ^ n)) hx (one_div_pos.mpr hn'))
  · intro lt
    apply Summable.tendsto_atTop_zero
    apply summable_of_root_test_tendsto_lt_one lt
    simpa only [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg μ _)] using
      tendsto_smoothingFun_of_map_one_le_one μ h x

/-- **Spectral seminorm and uniform Banach algebra.** Let `K` be a complete
non-Archimedean normed field and `A` a commutative unital `K`-algebra. Let `v` be a complete
ultrametric norm on `A`, submultiplicative, homogeneous for the norm on `K` and normalized
by `v 1 = 1` if `A` is nontrivial, as in `BanachNormConds`.

For every `x`, the spectral seminorm `ρ x` is the limit of the $n$th roots of $v(x^n)$
and their infimum over positive integers. It lies between zero and `v x`. The function `ρ`
is a non-Archimedean ring seminorm, submultiplicative and homogeneous over `K`, normalized
on a nonzero algebra. It is multiplicative on positive powers and dominates every
power-multiplicative ring seminorm bounded above pointwise by `v`.

If the norms of all nonnegative powers of `x` are bounded, then `ρ x ≤ 1`. An element `x`
is topologically nilpotent, meaning $v(x^n)$ tends to zero, exactly when `ρ x < 1`.
If `A` is uniform, meaning `ρ` is a norm equivalent to `v`, then `A` is reduced.

The root limit, ultrametric inequality and power law use Mathlib's
`tendsto_smoothingFun_of_map_one_le_one`, `isNonarchimedean_smoothingFun` and
`isPowMul_smoothingFun`.

Source: Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean
Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990,
https://doi.org/10.1090/surv/033, Section 1.3, pp. 17–19 (not read; unverified).

Source: Siegfried Bosch, Ulrich Güntzer, and Reinhold Remmert, *Non-Archimedean Analysis*,
Grundlehren der mathematischen Wissenschaften 261, Springer, 1984,
https://doi.org/10.1007/978-3-642-52229-1, Section 1.3.2 (Proposition 1)
and Section 6.2.1 (not read; unverified). -/
theorem spectral [_complete : CompleteSpace K] [_ultra : IsUltrametricDist K]
    (v : A → ℝ) (h : BanachNormConds K A v) :
    let ρ := smoothingFun (ring v h)
    (∀ x : A, Tendsto (fun n : ℕ => v (x ^ n) ^ (1 / (n : ℝ))) atTop (𝓝 (ρ x)) ∧
      ρ x = ⨅ n : ℕ+, v (x ^ (n : ℕ)) ^ (1 / (n : ℝ)) ∧ 0 ≤ ρ x ∧ ρ x ≤ v x) ∧
    (∃ N : RingSeminorm A, (N : A → ℝ) = ρ) ∧ IsNonarchimedean ρ ∧
    (∀ x y, ρ (x * y) ≤ ρ x * ρ y) ∧ IsPowMul ρ ∧ (Nontrivial A → ρ 1 = 1) ∧
    (∀ (a : K) (x : A), ρ (a • x) = ‖a‖ * ρ x) ∧
    (∀ N : RingSeminorm A, IsPowMul N → (∀ x, N x ≤ v x) → ∀ x, N x ≤ ρ x) ∧
    (∀ x, bounded v x → ρ x ≤ 1) ∧
    (∀ x, Tendsto (fun n : ℕ => v (x ^ n)) atTop (𝓝 0) ↔ ρ x < 1) ∧
    (uniform v ρ → IsReduced A) := by
  intro ρ
  let μ := ring v h
  have h1 : μ 1 ≤ 1 := by
    cases subsingleton_or_nontrivial A with
    | inl _ => rw [Subsingleton.elim (1 : A) 0, map_zero]; exact zero_le_one
    | inr ht => exact (h.2.2.2.2.1 ht).le
  have na : IsNonarchimedean μ := h.2.2.1
  let N := smoothingSeminorm μ h1 na
  have power := isPowMul_smoothingFun μ h1
  refine ⟨fun x => ⟨tendsto_smoothingFun_of_map_one_le_one μ h1 x, rfl,
    smoothingFun_nonneg μ h1 x, smoothingFun_le_self μ x⟩, ⟨N, rfl⟩,
    isNonarchimedean_smoothingFun μ h1 na, map_mul_le_mul N, power, ?_, ?_, comparison μ,
    powerBound μ h1, vanishes μ h1, ?_⟩
  · intro ht
    have e : μ 1 = 1 := h.2.2.2.2.1 ht
    exact (smoothingFun_of_powMul μ h1 (x := 1) (by simp [e])).trans e
  · intro a x
    cases subsingleton_or_nontrivial A with
    | inl _ =>
      have e (y : A) : ρ y = 0 := by change N y = 0; rw [Subsingleton.elim y 0, map_zero]
      rw [e, e, mul_zero]
    | inr ht =>
      have sc := h.2.2.2.2.2.1
      have norm : μ (algebraMap K A a) = ‖a‖ := by
        change v (algebraMap K A a) = ‖a‖
        simpa [Algebra.smul_def, h.2.2.2.2.1 ht] using sc a 1
      have mul (y : A) : μ (algebraMap K A a * y) = μ (algebraMap K A a) * μ y := by
        rw [norm, ← Algebra.smul_def]
        exact sc a y
      change smoothingFun μ (a • x) = ‖a‖ * smoothingFun μ x
      rw [Algebra.smul_def, smoothingFun_of_map_mul_eq_mul μ h1 mul,
        smoothingFun_apply_of_map_mul_eq_mul μ h1 mul, norm]
  · intro hu
    apply (isReduced_iff_pow_one_lt 2 one_lt_two).mpr
    intro x hx
    apply (hu.1 x).mp
    apply eq_zero_of_pow_eq_zero (n := 2)
    exact (power x (show 1 ≤ 2 by decide)).symm.trans ((congrArg ρ hx).trans (map_zero N))

end UniformSpectral
