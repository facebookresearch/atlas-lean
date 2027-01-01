/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal.Comparison
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Matrix

/-!
# Equilibria and limits of the abstract SIS system

On a finite nonempty index set, the limiting system is `q' = A₀ q - diag(q) C₀ q`, with `C₀ ≥ 0`, a
positive diagonal of `C₀`, `C₀ ≤ A₀` off the diagonal and `A₀ 1 ≤ C₀ 1`. If `A₀` has an eigenvector
with entries in `(0, 1]`, the sign of its eigenvalue decides whether the system has a positive
equilibrium. Perturbed solutions satisfy `IsPerturbed`. If their matrices converge to `A₀` and `C₀`
and their input tends to `0`, they tend to `0` when that eigenvalue is nonpositive. When it is
positive, they tend to the equilibrium if the solution is strictly positive in every coordinate for
every `t > 0`.

## Main results

* `exists_equilibrium`, `pos_of_equilibrium`: a positive equilibrium exists exactly when the
  eigenvalue of a positive eigenvector is positive.
* `tendsto_zero`, `tendsto_equilibrium`: the limits of perturbed solutions.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal

open Set Filter Matrix
open scoped Topology

variable {S : Type*} [Fintype S] {A₀ C₀ : Matrix S S ℝ}

/-- On a finite nonempty index set, let `A₀` be nonnegative off the diagonal and let `C₀ ≥ 0` have a
positive diagonal. If some positive `p` has `A₀ p = diag(p) C₀ p`, every eigenvalue of `A₀` with a
positive eigenvector is positive. -/
theorem pos_of_equilibrium [Nonempty S] (hoff : ∀ a b, a ≠ b → 0 ≤ A₀ a b)
    (hC₀ : ∀ a b, 0 ≤ C₀ a b) (hCd : ∀ a, 0 < C₀ a a) {μ : ℝ} {v p : S → ℝ}
    (hv : ∀ a, 0 < v a) (hAv : ∀ a, (A₀ *ᵥ v) a = μ * v a) (hp : ∀ a, 0 < p a)
    (heq : ∀ a, (A₀ *ᵥ p) a = p a * (C₀ *ᵥ p) a) : 0 < μ := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => p a / v a)
    Finset.univ_nonempty
  set s := p a / v a with hs
  have hs0 : 0 < s := div_pos (hp a) (hv a)
  have hle : ∀ b, p b ≤ s * v b := fun b =>
    (div_le_iff₀ (hv b)).1 (ha b (Finset.mem_univ b))
  have hpa : p a = s * v a := by rw [hs]; field_simp [(hv a).ne']
  have h1 : (A₀ *ᵥ p) a ≤ s * (A₀ *ᵥ v) a := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : a = b
    · subst hb
      rw [hpa]
      exact le_of_eq (by ring)
    · calc A₀ a b * p b ≤ A₀ a b * (s * v b) :=
            mul_le_mul_of_nonneg_left (hle b) (hoff a b hb)
        _ = s * (A₀ a b * v b) := by ring
  have h2 : 0 < (C₀ *ᵥ p) a :=
    Finset.sum_pos' (fun b _ => mul_nonneg (hC₀ a b) (hp b).le)
      ⟨a, Finset.mem_univ a, mul_pos (hCd a) (hp a)⟩
  have h3 : 0 < s * (μ * v a) := by
    rw [← hAv a]
    refine lt_of_lt_of_le ?_ h1
    rw [heq a]
    exact mul_pos (hp a) h2
  have h4 : 0 < μ * v a := pos_of_mul_pos_right h3 hs0.le
  exact pos_of_mul_pos_left h4 (hv a).le

-- The set of subsolutions above a fixed vector is compact.
private theorem isCompact_subsolutions (A₀ C₀ : Matrix S S ℝ) (l : S → ℝ) :
    IsCompact {p : S → ℝ | p ∈ Icc l 1 ∧ ∀ a, p a * (C₀ *ᵥ p) a ≤ (A₀ *ᵥ p) a} := by
  refine (isCompact_Icc (a := l) (b := (1 : S → ℝ))).inter_right
    (t := {p | ∀ a, p a * (C₀ *ᵥ p) a ≤ (A₀ *ᵥ p) a}) ?_
  have : {p : S → ℝ | ∀ a, p a * (C₀ *ᵥ p) a ≤ (A₀ *ᵥ p) a} =
      ⋂ a, {p : S → ℝ | p a * (C₀ *ᵥ p) a ≤ (A₀ *ᵥ p) a} := by
    ext p; simp
  rw [this]
  have hc : ∀ (M : Matrix S S ℝ) (a : S), Continuous fun p : S → ℝ => (M *ᵥ p) a := fun M a =>
    (continuous_apply a).comp (Continuous.matrix_mulVec continuous_const continuous_id)
  exact isClosed_iInter fun a => isClosed_le ((continuous_apply a).mul (hc C₀ a)) (hc A₀ a)

/-- On a finite index set, let `C₀ ≥ 0` be at most `A₀` off the diagonal, with row sums at least
those of `A₀`. If `A₀` has an eigenvector with entries in `(0, 1]` and a positive eigenvalue, some
`p` with entries in `(0, 1]` has `A₀ p = diag(p) C₀ p`. -/
theorem exists_equilibrium (hC₀ : ∀ a b, 0 ≤ C₀ a b)
    (hoff : ∀ a b, a ≠ b → C₀ a b ≤ A₀ a b) (hrow : ∀ a, ∑ b, A₀ a b ≤ ∑ b, C₀ a b)
    {μ : ℝ} (hμ : 0 < μ) {v : S → ℝ} (hv : ∀ a, 0 < v a) (hv1 : ∀ a, v a ≤ 1)
    (hAv : ∀ a, (A₀ *ᵥ v) a = μ * v a) :
    ∃ p : S → ℝ, (∀ a, 0 < p a) ∧ (∀ a, p a ≤ 1) ∧ ∀ a, (A₀ *ᵥ p) a = p a * (C₀ *ᵥ p) a := by
  classical
  -- a small multiple of the eigenvector is a subsolution
  have hCv : ∀ a, 0 ≤ (C₀ *ᵥ v) a := fun a =>
    Finset.sum_nonneg fun b _ => mul_nonneg (hC₀ a b) (hv b).le
  set Q := ∑ a, (C₀ *ᵥ v) a with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun a _ => hCv a
  set ε := min 1 (μ / (Q + 1)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεQ : ∀ a, ε * (C₀ *ᵥ v) a ≤ μ := fun a => by
    have h1 : (C₀ *ᵥ v) a ≤ Q := Finset.single_le_sum (fun b _ => hCv b) (Finset.mem_univ a)
    have h2 : ε ≤ μ / (Q + 1) := min_le_right _ _
    have h3 : ε * (Q + 1) ≤ μ := (le_div_iff₀ (by positivity)).1 h2
    nlinarith
  set K := {p : S → ℝ | p ∈ Icc (ε • v) 1 ∧ ∀ a, p a * (C₀ *ᵥ p) a ≤ (A₀ *ᵥ p) a} with hK
  have hne : (ε • v) ∈ K := by
    refine ⟨⟨le_rfl, fun a => ?_⟩, fun a => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      nlinarith [hv a, hv1 a]
    · rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hAv a]
      have := mul_le_mul_of_nonneg_left (hεQ a) (mul_pos hε0 (hv a)).le
      linarith
  obtain ⟨p, ⟨hpI, hpsub⟩, hmax⟩ := (isCompact_subsolutions A₀ C₀ (ε • v)).exists_isMaxOn
    ⟨_, hne⟩ (f := fun p : S → ℝ => ∑ a, p a)
    (continuous_finsetSum _ fun a _ => continuous_apply a).continuousOn
  have hp0 : ∀ a, 0 < p a := fun a =>
    lt_of_lt_of_le (by simpa using mul_pos hε0 (hv a)) (hpI.1 a)
  have hp1 : ∀ a, p a ≤ 1 := fun a => hpI.2 a
  refine ⟨p, hp0, hp1, fun a => le_antisymm ?_ (hpsub a)⟩
  by_contra hlt
  push Not at hlt
  -- a strict inequality leaves room to increase the coordinate `a`
  have hpa : p a < 1 := by
    refine lt_of_le_of_ne (hp1 a) fun h1 => ?_
    rw [h1, one_mul] at hlt
    have h2 : (A₀ *ᵥ p) a - (C₀ *ᵥ p) a ≤ ∑ b, A₀ a b - ∑ b, C₀ a b := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hb : a = b
      · subst hb
        rw [h1]; simp
      · have h3 := hoff a b hb
        have h4 := hp1 b
        nlinarith [(hp0 b).le]
    linarith [hrow a]
  have hmv : ∀ (M : Matrix S S ℝ) (s : ℝ) (b : S),
      (M *ᵥ (p + Pi.single a s)) b = (M *ᵥ p) b + M b a * s := fun M s b => by
    rw [Matrix.mulVec_add, Matrix.mulVec_single]
    simp [mul_comm]
  have hcont : Continuous fun s : ℝ =>
      ((A₀ *ᵥ p) a + A₀ a a * s) - (p a + s) * ((C₀ *ᵥ p) a + C₀ a a * s) := by fun_prop
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      0 < ((A₀ *ᵥ p) a + A₀ a a * s) - (p a + s) * ((C₀ *ᵥ p) a + C₀ a a * s) := by
    refine (hcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds ?_)
    simpa using hlt
  have hev2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), p a + s < 1 := by
    refine ((continuous_const.add continuous_id).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      |>.eventually (gt_mem_nhds ?_)
    simpa using hpa
  obtain ⟨s, hs1, hs2, hs0⟩ := (hev.and (hev2.and self_mem_nhdsWithin)).exists
  have hs0' : 0 < s := hs0
  have hmem : p + Pi.single a s ∈ K := by
    have hge : p ≤ p + Pi.single a s := by
      intro b
      by_cases hb : b = a
      · subst hb; simp [hs0'.le]
      · simp [hb]
    refine ⟨⟨hpI.1.trans hge, fun b => ?_⟩, fun b => ?_⟩
    · by_cases hb : b = a
      · subst hb; simpa using hs2.le
      · simpa [hb] using hp1 b
    · rw [hmv, hmv]
      by_cases hb : b = a
      · subst hb
        simp only [Pi.add_apply, Pi.single_eq_same]
        linarith
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hb, add_zero]
        have h1 := hpsub b
        have h2 := hoff b a hb
        have h3 : p b * C₀ b a ≤ A₀ b a := by nlinarith [hp1 b, hC₀ b a, (hp0 b).le]
        nlinarith
  have hcontra := hmax hmem
  simp only [mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
    Finset.mem_univ, ite_true] at hcontra
  linarith

/-! ### Limits of perturbed solutions -/

variable {A C : ℝ → Matrix S S ℝ} {e : ℝ → S → ℝ} {q q' : ℝ → S → ℝ}

private theorem tendsto_exp_barrier {κ : ℝ} (hκ : 0 < κ) (T R : ℝ) :
    Tendsto (fun t => R * Real.exp (-(κ * (t - T)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => κ * (t - T)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop hκ
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul R

-- Eventually the solution lies below any multiple of `w` larger than the critical one.
private theorem eventually_le [Nonempty S] (h : IsPerturbed A C e q q')
    (hclose : ∀ ε > 0, ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → Close A₀ C₀ (A t) (C t) (e t) ε)
    {w : S → ℝ} (hw : ∀ a, 0 < w a) (hw1 : ∀ a, w a ≤ 1) (hC₀ : ∀ a b, 0 ≤ C₀ a b)
    (hCd : ∀ a, 0 < C₀ a a) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hA : ∀ a, (A₀ *ᵥ w) a ≤ ρ * (w a * (C₀ *ᵥ w) a)) {θ : ℝ} (hθ : 0 < θ) (a : S) :
    ∀ᶠ t in atTop, q t a ≤ ρ * w a + θ := by
  obtain ⟨b, -, hb⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have hR : 0 ≤ (w b)⁻¹ := (inv_pos.2 (hw b)).le
  obtain ⟨ε, hε, κ, hκ, hbar⟩ := exists_upper_barrier hw hw1 hC₀ hCd hρ hA (half_pos hθ) hR
  obtain ⟨T, hT, hT'⟩ := hclose ε hε
  have hbd := hbar h T hT hT' fun c => by
    have h1 : 1 ≤ (w b)⁻¹ * w c := by
      rw [inv_mul_eq_div, le_div_iff₀ (hw b), one_mul]
      exact hb c (Finset.mem_univ c)
    have h2 := (h.box T hT c).2
    have h3 : 0 ≤ (ρ + θ / 2) * w c := mul_nonneg (by positivity) (hw c).le
    linarith
  filter_upwards [eventually_ge_atTop T,
    (tendsto_exp_barrier hκ T (w b)⁻¹).eventually (gt_mem_nhds (half_pos hθ))] with t ht hsmall
  have h1 := hbd t ht a
  have h2 : 0 ≤ (w b)⁻¹ * Real.exp (-(κ * (t - T))) := by positivity
  nlinarith [hw a, hw1 a]

/-- On a finite nonempty index set, let `C₀ ≥ 0` have a positive diagonal. If some `w` with entries
in `(0, 1]` has `A₀ w ≤ 0`, every perturbed solution whose matrices converge to `A₀`, `C₀` and whose
input tends to `0` tends to zero. -/
theorem tendsto_zero [Nonempty S] (h : IsPerturbed A C e q q')
    (hclose : ∀ ε > 0, ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → Close A₀ C₀ (A t) (C t) (e t) ε)
    {w : S → ℝ} (hw : ∀ a, 0 < w a) (hw1 : ∀ a, w a ≤ 1) (hC₀ : ∀ a b, 0 ≤ C₀ a b)
    (hCd : ∀ a, 0 < C₀ a a) (hA : ∀ a, (A₀ *ᵥ w) a ≤ 0) (a : S) :
    Tendsto (fun t => q t a) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact hl.trans_le (h.box t ht a).1
  · filter_upwards [eventually_le h hclose hw hw1 hC₀ hCd le_rfl (fun a => by simpa using hA a)
      (half_pos hu) a] with t ht
    linarith

/-- On a finite nonempty index set, let `C₀ ≥ 0` have a positive diagonal, and let `w` have entries
in `(0, 1]` and `A₀ w = diag(w) C₀ w`. Every perturbed solution that is strictly positive in every
coordinate for every `t > 0`, whose matrices converge to `A₀`, `C₀` and whose input tends to `0`,
tends to `w`. -/
theorem tendsto_equilibrium [Nonempty S] (h : IsPerturbed A C e q q')
    (hclose : ∀ ε > 0, ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → Close A₀ C₀ (A t) (C t) (e t) ε)
    {w : S → ℝ} (hw : ∀ a, 0 < w a) (hw1 : ∀ a, w a ≤ 1) (hC₀ : ∀ a b, 0 ≤ C₀ a b)
    (hCd : ∀ a, 0 < C₀ a a) (hA : ∀ a, (A₀ *ᵥ w) a = w a * (C₀ *ᵥ w) a)
    (hpos : ∀ t, 0 < t → ∀ a, 0 < q t a) (a : S) :
    Tendsto (fun t => q t a) atTop (𝓝 (w a)) := by
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · -- the lower barrier
    set θ := min (1 / 2) ((w a - l) / 2) with hθ
    have hθ0 : 0 < θ := lt_min (by norm_num) (by linarith)
    have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hθl : θ ≤ (w a - l) / 2 := min_le_right _ _
    obtain ⟨ε, hε, hbar⟩ := exists_lower_barrier hw hw1 hC₀ hCd (fun a => (hA a).ge) hθ0
    obtain ⟨T, hT, hT'⟩ := hclose ε hε
    set T₁ := T + 1 with hT₁
    have hT₁0 : 0 < T₁ := by linarith
    obtain ⟨b, -, hb⟩ := Finset.exists_min_image Finset.univ (q T₁) Finset.univ_nonempty
    set r₀ := min (1 - θ) (q T₁ b) with hr₀
    have hr₀0 : 0 < r₀ := lt_min (by linarith) (hpos T₁ hT₁0 b)
    obtain ⟨κ, hκ, hbar⟩ := hbar r₀ hr₀0 (min_le_left _ _)
    have hbd := hbar h T₁ hT₁0.le (fun t ht => hT' t (by linarith)) fun c => by
      have h1 : r₀ ≤ q T₁ c := (min_le_right _ _).trans (hb c (Finset.mem_univ c))
      nlinarith [hw c, hw1 c]
    have hlim := (tendsto_exp_barrier hκ T₁ (1 - θ - r₀)).eventually
      (gt_mem_nhds (show (0 : ℝ) < (w a - l) / 2 by linarith))
    filter_upwards [eventually_ge_atTop T₁, hlim] with t ht hsmall
    have h1 := hbd t ht a
    have h2 : 0 ≤ (1 - θ - r₀) * Real.exp (-(κ * (t - T₁))) :=
      mul_nonneg (by linarith [min_le_left (1 - θ) (q T₁ b)]) (Real.exp_pos _).le
    nlinarith [hw a, hw1 a]
  · filter_upwards [eventually_le h hclose hw hw1 hC₀ hCd zero_le_one
      (fun a => by rw [one_mul]; exact (hA a).le) (show 0 < (u - w a) / 2 by linarith) a] with t ht
    linarith

end Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal
