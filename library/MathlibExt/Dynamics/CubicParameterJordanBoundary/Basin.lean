/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic
import Mathlib.Topology.Connected.LocallyPathConnected
import MathlibExt.Analysis.Complex.InjectiveHolomorphic

/-!
# The cubic family and the immediate basin
-/

@[expose] public section

/-!
## The right half-plane for the cubic family

For `0 < re lam`, the polynomial `lam * z ^ 2 + z ^ 3` takes each value of the open right
half-plane at exactly one point of the open right half-plane. The inverse branch is a holomorphic
self-map of this half-plane.
-/

section

open Set

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- The cubic polynomial `lam * z ^ 2 + z ^ 3`. -/
def cub (lam z : ℂ) : ℂ := lam * z ^ 2 + z ^ 3

/- The open right half-plane. -/
def rhp : Set ℂ := {z | 0 < z.re}

theorem isOpen_rhp : IsOpen rhp := isOpen_lt continuous_const Complex.continuous_re

/- The imaginary axis is mapped outside the open right half-plane. -/
theorem cub_notMem_rhp_of_re_eq_zero {lam z : ℂ} (hlam : 0 ≤ lam.re) (hz : z.re = 0) :
    cub lam z ∉ rhp := by
  simp only [cub, rhp, mem_ofPred_eq, not_lt, Complex.add_re, Complex.mul_re, pow_succ, pow_zero,
    one_mul, Complex.mul_im, hz]
  nlinarith [mul_nonneg hlam (mul_self_nonneg z.im)]

/- `cub lam` is injective on the part of the right half-plane mapped into the right half-plane. -/
theorem cub_injOn_rhp {lam z₁ z₂ : ℂ} (hlam : 0 < lam.re) (h₁ : z₁ ∈ rhp) (h₂ : z₂ ∈ rhp)
    (hw : cub lam z₁ ∈ rhp) (h : cub lam z₁ = cub lam z₂) : z₁ = z₂ := by
  by_contra hne
  have hS : 0 < (z₁ + z₂).re := by
    simp only [rhp, mem_ofPred_eq] at h₁ h₂; simp; linarith
  have hS0 : z₁ + z₂ ≠ 0 := fun h0 => by rw [h0] at hS; simp at hS
  have hfac : z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + lam * (z₁ + z₂) = 0 := by
    have : (z₁ - z₂) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + lam * (z₁ + z₂)) = 0 := by
      unfold cub at h; linear_combination h
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  obtain ⟨q, hq⟩ : ∃ q, q = z₁ * z₂ / (z₁ + z₂) := ⟨_, rfl⟩
  have hqS : q * (z₁ + z₂) = z₁ * z₂ := by rw [hq, div_mul_cancel₀ _ hS0]
  have hlamq : lam = q - (z₁ + z₂) := by
    apply mul_right_cancel₀ hS0
    linear_combination hfac - hqS
  have hwq : cub lam z₁ = -(q ^ 2 * (z₁ + z₂)) := by
    unfold cub; rw [hlamq]
    linear_combination (z₁ + q) * hqS
  -- real inequalities
  obtain ⟨p, r⟩ := q
  obtain ⟨a, b⟩ := z₁
  obtain ⟨c, d⟩ := z₂
  simp only [rhp, mem_ofPred_eq] at h₁ h₂ hw
  have e1 := congrArg Complex.re hqS
  have e2 := congrArg Complex.im hqS
  have e3 := congrArg Complex.re hlamq
  have e4 := congrArg Complex.re hwq
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.neg_re, pow_two] at e1 e2 e3 e4
  rw [e3] at hlam
  rw [e4] at hw
  have hs : 0 < a + c := by linarith
  have hp : 0 < p := by linarith
  have C1 : 0 < p * (a + c) * ((a + c) ^ 2 + (b + d) ^ 2) - (p * (b + d) + r * (a + c)) ^ 2 := by
    have h5 : p * (a + c) * ((a + c) ^ 2 + (b + d) ^ 2) - (p * (b + d) + r * (a + c)) ^ 2 =
        a * c * ((a + c) ^ 2 + (b - d) ^ 2) := by
      have h6 : p * (a + c) * ((a + c) ^ 2 + (b + d) ^ 2) - (p * (b + d) + r * (a + c)) ^ 2 =
          (a + c) ^ 2 * (p * (a + c) - r * (b + d)) + (a + c) * (b + d) *
            (p * (b + d) + r * (a + c)) - (p * (b + d) + r * (a + c)) ^ 2 := by ring
      rw [h6, e1, e2]; ring
    rw [h5]
    have := mul_pos h₁ h₂
    positivity
  have hps : 0 < p - (a + c) := hlam
  have h7 : 0 < (a + c) * -((p * p - r * r) * (a + c) - (p * r + r * p) * (b + d)) :=
    mul_pos hs hw
  have h8 : 0 < (p - (a + c)) * p * ((a + c) ^ 2 + (b + d) ^ 2) := by positivity
  nlinarith [h7, h8, C1]

/- Each point of the right half-plane has a preimage in the right half-plane. -/
theorem exists_cub_eq {lam w : ℂ} (hlam : 0 < lam.re) (hw : w ∈ rhp) :
    ∃ z ∈ rhp, cub lam z = w := by
  have hw0 : w ≠ 0 := by rintro rfl; simp [rhp] at hw
  -- the three roots
  obtain ⟨z₁, h₁⟩ : ∃ z, cub lam z = w := by
    have hdeg : 0 < (Polynomial.X ^ 3 + (Polynomial.C lam * Polynomial.X ^ 2 -
        Polynomial.C w)).degree := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · simp
      · rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by norm_num)
        · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    obtain ⟨z, hz⟩ := Complex.exists_root hdeg
    refine ⟨z, ?_⟩
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hz
    unfold cub; linear_combination hz
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    ((lam + z₁) ^ 2 - 4 * (z₁ ^ 2 + lam * z₁)) two_pos
  obtain ⟨z₂, hz₂⟩ : ∃ z, z = (-(lam + z₁) + s) / 2 := ⟨_, rfl⟩
  obtain ⟨z₃, hz₃⟩ : ∃ z, z = -lam - z₁ - z₂ := ⟨_, rfl⟩
  have hq : z₂ ^ 2 + (lam + z₁) * z₂ + (z₁ ^ 2 + lam * z₁) = 0 := by
    rw [hz₂]; linear_combination hs / 4
  have he2 : z₁ * z₂ + z₁ * z₃ + z₂ * z₃ = 0 := by
    rw [hz₃]; linear_combination -hq
  have h₂ : cub lam z₂ = w := by
    rw [← h₁]; unfold cub; linear_combination (z₂ - z₁) * hq
  have h₃ : cub lam z₃ = w := by
    have h4 : z₃ ^ 2 + (lam + z₁) * z₃ + (z₁ ^ 2 + lam * z₁) = 0 := by
      rw [hz₃]; linear_combination hq
    rw [← h₁]; unfold cub; linear_combination (z₃ - z₁) * h4
  by_contra hcon
  push Not at hcon
  have hneg : ∀ z, cub lam z = w → z ≠ 0 ∧ (z⁻¹).re < 0 := by
    intro z hz
    have hz0 : z ≠ 0 := by rintro rfl; apply hw0; rw [← hz]; simp [cub]
    refine ⟨hz0, ?_⟩
    have h5 : ¬ 0 < z.re := fun h => hcon z h hz
    have h6 : z.re ≠ 0 := fun h =>
      cub_notMem_rhp_of_re_eq_zero hlam.le h (hz ▸ hw)
    have h7 : z.re < 0 := lt_of_le_of_ne (not_lt.1 h5) h6
    rw [Complex.inv_re]
    exact div_neg_of_neg_of_pos h7 (Complex.normSq_pos.2 hz0)
  obtain ⟨n1, r1⟩ := hneg z₁ h₁
  obtain ⟨n2, r2⟩ := hneg z₂ h₂
  obtain ⟨n3, r3⟩ := hneg z₃ h₃
  have hsum : z₁⁻¹ + z₂⁻¹ + z₃⁻¹ = 0 := by
    field_simp
    linear_combination he2
  have := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.zero_re] at this
  linarith

/- The inverse branch of `cub lam` on the right half-plane. -/
noncomputable def invBranch (lam : ℂ) : ℂ → ℂ := Function.invFunOn (cub lam) (rhp ∩ cub lam ⁻¹' rhp)

theorem invBranch_mem {lam w : ℂ} (hlam : 0 < lam.re) (hw : w ∈ rhp) :
    invBranch lam w ∈ rhp ∧ cub lam (invBranch lam w) = w := by
  obtain ⟨z, hz, hzw⟩ := exists_cub_eq hlam hw
  have hex : ∃ z ∈ rhp ∩ cub lam ⁻¹' rhp, cub lam z = w := ⟨z, ⟨hz, by simpa [hzw] using hw⟩, hzw⟩
  exact ⟨(Function.invFunOn_mem hex).1, Function.invFunOn_eq hex⟩

theorem invBranch_cub {lam z : ℂ} (hlam : 0 < lam.re) (hz : z ∈ rhp) (hw : cub lam z ∈ rhp) :
    invBranch lam (cub lam z) = z := by
  obtain ⟨h1, h2⟩ := invBranch_mem hlam hw
  exact cub_injOn_rhp hlam h1 hz (by rw [h2]; exact hw) h2

theorem differentiable_cub (lam : ℂ) : Differentiable ℂ (cub lam) := by
  unfold cub; fun_prop

theorem continuous_cub (lam : ℂ) : Continuous (cub lam) := (differentiable_cub lam).continuous

theorem differentiableOn_invBranch {lam : ℂ} (hlam : 0 < lam.re) :
    DifferentiableOn ℂ (invBranch lam) rhp := by
  have hO : IsOpen (rhp ∩ cub lam ⁻¹' rhp) :=
    isOpen_rhp.inter (isOpen_rhp.preimage (continuous_cub lam))
  have hinj : InjOn (cub lam) (rhp ∩ cub lam ⁻¹' rhp) := fun a ha b hb h =>
    cub_injOn_rhp hlam ha.1 hb.1 ha.2 h
  intro w hw
  obtain ⟨h1, h2⟩ := invBranch_mem hlam hw
  have h3 := Complex.hasDerivAt_invFunOn hO (differentiable_cub lam).differentiableOn hinj
    (z := invBranch lam w) ⟨h1, by simpa [h2] using hw⟩
  rw [h2] at h3
  exact h3.differentiableAt.differentiableWithinAt

/- The nonzero fixed points of `cub lam` are the roots of `z ^ 2 + lam * z - 1`; exactly one of
them lies in the right half-plane. -/
theorem existsUnique_fixedPoint_rhp {lam : ℂ} (hlam : 0 < lam.re) :
    ∃! b, b ∈ rhp ∧ cub lam b = b := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (lam ^ 2 + 4) two_pos
  obtain ⟨b, hb⟩ : ∃ b, b = (-lam + s) / 2 := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b, b = (-lam - s) / 2 := ⟨_, rfl⟩
  have hprod : b * b' = -1 := by rw [hb, hb']; linear_combination -hs / 4
  have hsum : b + b' = -lam := by rw [hb, hb']; ring
  have hfix : ∀ z, z ^ 2 + lam * z = 1 → cub lam z = z := fun z hz => by
    unfold cub; linear_combination z * hz
  have h1 : b ^ 2 + lam * b = 1 := by linear_combination b * hsum - hprod
  have h2 : b' ^ 2 + lam * b' = 1 := by linear_combination b' * hsum - hprod
  have hb0 : b ≠ 0 := by rintro h; rw [h] at hprod; simp at hprod
  have hinv : b' = -b⁻¹ := by field_simp; linear_combination hprod
  have hre : b'.re = -(b.re / Complex.normSq b) := by rw [hinv, Complex.neg_re, Complex.inv_re]
  have hn : 0 < Complex.normSq b := Complex.normSq_pos.2 hb0
  have hbre : b.re ≠ 0 := by
    intro h0
    have h3 := congrArg Complex.re h1
    have h4 := congrArg Complex.im h1
    simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, h0,
      Complex.one_re, Complex.one_im] at h3 h4
    have h5 : b.im = 0 := by
      have : lam.re * b.im = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hlam.ne'
    rw [h5] at h3; norm_num at h3
  have hex : ∃ b, b ∈ rhp ∧ cub lam b = b := by
    rcases lt_or_gt_of_ne hbre with h | h
    · refine ⟨b', ?_, hfix _ h2⟩
      simp only [rhp, mem_ofPred_eq, hre]
      have := div_neg_of_neg_of_pos h hn
      linarith
    · exact ⟨b, h, hfix _ h1⟩
  obtain ⟨β, hβ, hβf⟩ := hex
  refine ⟨β, ⟨hβ, hβf⟩, ?_⟩
  rintro γ ⟨hγ, hγf⟩
  -- two fixed points in the right half-plane would have product `-1`
  by_contra hne
  have hne0 : ∀ z ∈ rhp, z ≠ 0 := by rintro z hz rfl; simp [rhp] at hz
  have q1 : β ^ 2 + lam * β = 1 := by
    apply mul_right_cancel₀ (hne0 β hβ); unfold cub at hβf; linear_combination hβf
  have q2 : γ ^ 2 + lam * γ = 1 := by
    apply mul_right_cancel₀ (hne0 γ hγ); unfold cub at hγf; linear_combination hγf
  have q3 : γ + β + lam = 0 := by
    have : (γ - β) * (γ + β + lam) = 0 := by linear_combination q2 - q1
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have h6 := congrArg Complex.re q3
  simp only [rhp, mem_ofPred_eq] at hβ hγ
  simp only [Complex.add_re, Complex.zero_re] at h6
  linarith

/- The fixed point of `cub lam` in the right half-plane, for `0 < re lam`. -/
noncomputable def betaPt (lam : ℂ) : ℂ :=
  if h : 0 < lam.re then (existsUnique_fixedPoint_rhp h).choose else 0

theorem betaPt_mem {lam : ℂ} (h : 0 < lam.re) : betaPt lam ∈ rhp := by
  rw [betaPt, dite_eq_left h]
  exact (existsUnique_fixedPoint_rhp h).choose_spec.1.1

theorem cub_betaPt {lam : ℂ} (h : 0 < lam.re) : cub lam (betaPt lam) = betaPt lam := by
  rw [betaPt, dite_eq_left h]
  exact (existsUnique_fixedPoint_rhp h).choose_spec.1.2

theorem invBranch_betaPt {lam : ℂ} (h : 0 < lam.re) : invBranch lam (betaPt lam) = betaPt lam := by
  have := invBranch_cub h (betaPt_mem h) (by rw [cub_betaPt h]; exact betaPt_mem h)
  rwa [cub_betaPt h] at this

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## The basin of `0` and the parameters with both critical points in its immediate component
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- The basin of `0` of `cub lam`. -/
def basin (lam : ℂ) : Set ℂ := {z | Tendsto (fun n : ℕ => (cub lam)^[n] z) atTop (𝓝 0)}

/- A joint trapping region at `0`. -/
def trap : Set (ℂ × ℂ) := {q | ‖q.2‖ < 1 / 2 ∧ ‖q.1‖ * ‖q.2‖ < 1 / 4}

/- The free critical point. -/
noncomputable def crit (lam : ℂ) : ℂ := -2 * lam / 3

/- The component of the basin which contains `0`. -/
noncomputable def immBasin (lam : ℂ) : Set ℂ := connectedComponentIn (basin lam) 0

/- The parameters whose free critical point lies in the immediate basin. -/
def paramSet : Set ℂ := {lam | crit lam ∈ immBasin lam}

theorem continuous_uncurry_cub : Continuous fun q : ℂ × ℂ => cub q.1 q.2 := by
  unfold cub; fun_prop

theorem differentiable_uncurry_iterate (n : ℕ) :
    Differentiable ℂ fun q : ℂ × ℂ => (cub q.1)^[n] q.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', cub]
    exact (differentiable_fst.mul (ih.pow 2)).add (ih.pow 3)

@[simp] theorem cub_zero (lam : ℂ) : cub lam 0 = 0 := by simp [cub]

theorem isOpen_trap : IsOpen trap :=
  (isOpen_lt continuous_snd.norm continuous_const).inter
    (isOpen_lt (continuous_fst.norm.mul continuous_snd.norm) continuous_const)

theorem zero_mem_trap (lam : ℂ) : (lam, (0 : ℂ)) ∈ trap := by constructor <;> simp

theorem norm_cub_le_of_mem_trap {lam z : ℂ} (h : (lam, z) ∈ trap) : ‖cub lam z‖ ≤ ‖z‖ / 2 := by
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  have h3 : cub lam z = z * (lam * z + z ^ 2) := by unfold cub; ring
  rw [h3, norm_mul]
  have h4 : ‖lam * z + z ^ 2‖ ≤ 1 / 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow]
    nlinarith [norm_nonneg z]
  nlinarith [norm_nonneg z]

theorem cub_mem_trap {lam z : ℂ} (h : (lam, z) ∈ trap) : (lam, cub lam z) ∈ trap := by
  have h3 := norm_cub_le_of_mem_trap h
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  refine ⟨by have := norm_nonneg z; simp only; linarith, ?_⟩
  simp only
  have h4 : ‖lam‖ * ‖cub lam z‖ ≤ ‖lam‖ * ‖z‖ := by
    gcongr; have := norm_nonneg z; linarith
  linarith

theorem iterate_mem_trap {lam z : ℂ} (h : (lam, z) ∈ trap) (n : ℕ) :
    (lam, (cub lam)^[n] z) ∈ trap ∧ ‖(cub lam)^[n] z‖ ≤ ‖z‖ * (1 / 2) ^ n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨cub_mem_trap ih.1, (norm_cub_le_of_mem_trap ih.1).trans ?_⟩
    rw [pow_succ]; linarith [ih.2]

theorem mem_basin_of_mem_trap {lam z : ℂ} (h : (lam, z) ∈ trap) : z ∈ basin lam := by
  refine squeeze_zero_norm (fun n => (iterate_mem_trap h n).2) ?_
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2) (by norm_num)
    (by norm_num)).const_mul ‖z‖
  simpa using this

theorem iterate_mem_basin_iff {lam z : ℂ} (n : ℕ) :
    (cub lam)^[n] z ∈ basin lam ↔ z ∈ basin lam := by
  simp only [basin, mem_ofPred_eq, ← Function.iterate_add_apply]
  exact tendsto_add_atTop_iff_nat (f := fun k => (cub lam)^[k] z) n

theorem cub_mem_basin_iff {lam z : ℂ} : cub lam z ∈ basin lam ↔ z ∈ basin lam :=
  iterate_mem_basin_iff (lam := lam) (z := z) 1

theorem mem_basin_iff {lam z : ℂ} : z ∈ basin lam ↔ ∃ n, (lam, (cub lam)^[n] z) ∈ trap := by
  constructor
  · intro h
    have h1 : {w | (lam, w) ∈ trap} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_trap.preimage (Continuous.prodMk_right lam)).mem_nhds (zero_mem_trap lam)
    exact (h.eventually h1).exists
  · rintro ⟨n, hn⟩
    exact (iterate_mem_basin_iff n).1 (mem_basin_of_mem_trap hn)

/- The basins form an open set of pairs. -/
theorem isOpen_basin_pairs : IsOpen {q : ℂ × ℂ | q.2 ∈ basin q.1} := by
  have : {q : ℂ × ℂ | q.2 ∈ basin q.1} =
      ⋃ n : ℕ, (fun q : ℂ × ℂ => (q.1, (cub q.1)^[n] q.2)) ⁻¹' trap := by
    ext q; simp [mem_basin_iff]
  rw [this]
  exact isOpen_iUnion fun n =>
    isOpen_trap.preimage (continuous_fst.prodMk (differentiable_uncurry_iterate n).continuous)

theorem isOpen_basin (lam : ℂ) : IsOpen (basin lam) :=
  isOpen_basin_pairs.preimage (Continuous.prodMk_right lam)

theorem zero_mem_basin (lam : ℂ) : (0 : ℂ) ∈ basin lam := mem_basin_of_mem_trap (zero_mem_trap lam)

theorem isOpen_immBasin (lam : ℂ) : IsOpen (immBasin lam) := (isOpen_basin lam).connectedComponentIn

theorem zero_mem_immBasin (lam : ℂ) : (0 : ℂ) ∈ immBasin lam :=
  mem_connectedComponentIn (zero_mem_basin lam)

theorem immBasin_subset (lam : ℂ) : immBasin lam ⊆ basin lam := connectedComponentIn_subset _ _

theorem isConnected_immBasin (lam : ℂ) : IsConnected (immBasin lam) :=
  isConnected_connectedComponentIn_iff.2 (zero_mem_basin lam)

theorem subset_immBasin {lam : ℂ} {W : Set ℂ} (hW : IsPreconnected W) (h0 : (0 : ℂ) ∈ W)
    (hs : W ⊆ basin lam) : W ⊆ immBasin lam := hW.subset_connectedComponentIn h0 hs

theorem continuous_crit : Continuous crit := by unfold crit; fun_prop

/- The set of parameters whose free critical point lies in the immediate basin is open. -/
theorem isOpen_paramSet : IsOpen paramSet := by
  rw [isOpen_iff_mem_nhds]
  intro lam hlam
  -- a path in the immediate basin
  have hpc : IsPathConnected (immBasin lam) :=
    (isOpen_immBasin lam).isConnected_iff_isPathConnected.1 (isConnected_immBasin lam)
  obtain ⟨γ, hγ⟩ := hpc.joinedIn 0 (zero_mem_immBasin lam) _ hlam
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_basin lam) _ (immBasin_subset lam hlam)
  set K : Set ℂ := range γ ∪ closedBall (crit lam) (ε / 2) with hK
  have hKc : IsCompact K := (isCompact_range γ.continuous).union (isCompact_closedBall _ _)
  have hKb : K ⊆ basin lam := by
    rintro x (⟨s, rfl⟩ | hx)
    · exact immBasin_subset lam (hγ s)
    · exact hball (closedBall_subset_ball (by linarith) hx)
  have hKp : IsPreconnected K := by
    refine (isPreconnected_range γ.continuous).union (crit lam) ⟨1, by simp⟩
      (mem_closedBall_self (by linarith)) (convex_closedBall _ _).isPreconnected
  have h0 : (0 : ℂ) ∈ K := Or.inl ⟨0, by simp⟩
  -- the tube lemma
  have htube : ∀ᶠ μ in 𝓝 lam, ∀ x ∈ K, x ∈ basin μ := by
    have hprod : ({lam} : Set ℂ) ×ˢ K ⊆ {q : ℂ × ℂ | q.2 ∈ basin q.1} := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      have ha' : a = lam := ha
      subst ha'
      exact hKb hb
    obtain ⟨u, v, hu, -, hlu, hKv, huv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := lam)) hKc isOpen_basin_pairs hprod
    filter_upwards [hu.mem_nhds (hlu rfl)] with μ hμ x hx
    exact huv (mk_mem_prod hμ (hKv hx))
  have hcr : ∀ᶠ μ in 𝓝 lam, crit μ ∈ closedBall (crit lam) (ε / 2) :=
    continuous_crit.continuousAt.eventually (closedBall_mem_nhds _ (by linarith))
  filter_upwards [htube, hcr] with μ h1 h2
  exact subset_immBasin hKp h0 h1 (Or.inr h2)

theorem two_mul_norm_le_norm_cub {lam z : ℂ} (hz : ‖lam‖ + 2 ≤ ‖z‖) : 2 * ‖z‖ ≤ ‖cub lam z‖ := by
  have h1 : cub lam z = z ^ 2 * (z + lam) := by unfold cub; ring
  have h2 : 2 ≤ ‖z + lam‖ := by
    have := norm_sub_norm_le z (-lam)
    rw [norm_neg, sub_neg_eq_add] at this; linarith
  rw [h1, norm_mul, norm_pow]
  have h3 : 2 ≤ ‖z‖ := by linarith [norm_nonneg lam]
  nlinarith [mul_le_mul h3 h2 (by norm_num) (norm_nonneg z), norm_nonneg z]

/- Points of large modulus are not in the basin of `0`. -/
theorem notMem_basin_of_le {lam z : ℂ} (hz : ‖lam‖ + 2 ≤ ‖z‖) : z ∉ basin lam := by
  have h : ∀ n : ℕ, ‖lam‖ + 2 ≤ ‖(cub lam)^[n] z‖ := by
    intro n
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := two_mul_norm_le_norm_cub ih
      linarith [norm_nonneg lam]
  intro hb
  have h1 := (hb.norm).eventually
    (isOpen_Iio.mem_nhds (show ‖(0 : ℂ)‖ ∈ Iio (2 : ℝ) by simp))
  obtain ⟨n, hn⟩ := h1.exists
  linarith [h n, norm_nonneg lam]

theorem cub_crit (lam : ℂ) : cub lam (crit lam) = 4 * lam ^ 3 / 27 := by
  unfold cub crit; ring

/- The parameter set is bounded. -/
theorem paramSet_subset : paramSet ⊆ ball 0 (7 / 2) := by
  intro lam hlam
  rw [mem_ball_zero_iff]
  by_contra hcon
  push Not at hcon
  refine notMem_basin_of_le (lam := lam) (z := cub lam (crit lam)) ?_
    (cub_mem_basin_iff.2 (immBasin_subset lam hlam))
  rw [cub_crit]
  have h1 : ‖4 * lam ^ 3 / 27‖ = 4 * ‖lam‖ ^ 3 / 27 := by simp
  rw [h1]
  nlinarith [mul_self_nonneg (‖lam‖ - 7 / 2), norm_nonneg lam, mul_nonneg (norm_nonneg lam)
    (mul_self_nonneg (‖lam‖ - 7 / 2))]

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
