/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.Uniform.ResidueBound
import MathlibExt.NumberTheory.DirichletAbelSeries
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# A power bound for the gap of an exceptional real zero

Fix one quadratic character with a real zero sufficiently near one, if such
a character exists. The residue estimate for its product with each other
quadratic character yields a common bound for all levels. Characters that
agree after passage to a common level have the same zeros in the right
half-plane, so continuity at one handles those separately.
-/

open Complex Metric Filter
open scoped Topology
noncomputable section

namespace DirichletCharacter

variable {m q : ℕ} [NeZero m] [NeZero q]

/-- For positive levels $m ∣ q$ and a character $χ$ modulo $m$, changing the level to $q$
preserves the zeros at $\Re s>0$ provided $χ ≠ 1$ or $s ≠ 1$. The extra factors in
`LFunction_changeLevel` are nonzero there. -/
public theorem LFunction_changeLevel_eq_zero_iff (hmq : m ∣ q)
    (χ : DirichletCharacter ℂ m) {s : ℂ} (hs : 0 < s.re) (h : χ ≠ 1 ∨ s ≠ 1) :
    LFunction (changeLevel hmq χ) s = 0 ↔ χ.LFunction s = 0 := by
  rw [LFunction_changeLevel hmq χ h, mul_eq_zero, or_iff_left_iff_imp]
  intro hz
  exfalso
  refine (Finset.prod_ne_zero_iff.mpr ?_) hz
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  apply sub_ne_zero.mpr
  have hlt : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, norm_natCast_cpow_of_pos pp.pos, neg_re]
    refine (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)).trans_lt ?_
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast pp.one_lt) (by linarith)
  intro he
  rw [← he, norm_one] at hlt
  exact lt_irrefl _ hlt

private lemma same_zeros {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ q}
    (hχ : χ ^ 2 = 1) (he : χ.mul ψ = 1) {s : ℂ} (hs : 0 < s.re) (hs' : s ≠ 1)
    (hz : ψ.LFunction s = 0) : χ.LFunction s = 0 := by
  let _ : NeZero (m.lcm q) := ⟨Nat.lcm_ne_zero (NeZero.ne m) (NeZero.ne q)⟩
  have eq : changeLevel (Nat.dvd_lcm_left m q) χ = changeLevel (Nat.dvd_lcm_right m q) ψ := by
    have hsq : (changeLevel (Nat.dvd_lcm_left m q) χ)^2 = 1 := by rw [← map_pow, hχ, map_one]
    unfold DirichletCharacter.mul at he
    rw [sq] at hsq
    exact mul_left_cancel (hsq.trans he.symm)
  rw [← LFunction_changeLevel_eq_zero_iff (Nat.dvd_lcm_left m q) χ hs (.inr hs'), eq,
    LFunction_changeLevel_eq_zero_iff (Nat.dvd_lcm_right m q) ψ hs (.inr hs')]
  exact hz

section Product
variable [NeZero (m.lcm q)]

private def normalized (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  LFunctionTrivChar₁ 1 s * χ.LFunction s * ψ.LFunction s * (χ.mul ψ).LFunction s /
    fourProduct χ ψ (9 / 8)

private lemma normalized_diff {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ q}
    (hc : χ ≠ 1) (hp : ψ ≠ 1) (hm : χ.mul ψ ≠ 1) :
    Differentiable ℂ (normalized χ ψ) :=
  ((((differentiable_LFunctionTrivChar₁ 1).mul (χ.differentiable_LFunction hc)).mul
    (ψ.differentiable_LFunction hp)).mul ((χ.mul ψ).differentiable_LFunction hm)).div_const _

private lemma normalized_eventually (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ q) :
    normalized χ ψ =ᶠ[𝓝 (9 / 8 : ℂ)]
      fun s ↦ (s - 1) * (fourProduct χ ψ s / fourProduct χ ψ (9 / 8)) := by
  filter_upwards [isOpen_ne.mem_nhds (by norm_num : (9 / 8 : ℂ) ≠ 1)] with s hs
  rw [normalized, LFunctionTrivChar₁, Function.update_of_ne (show s ≠ 1 from hs),
    LFunctionTrivChar, LFunction_modOne_eq]
  simp only [fourProduct, Pi.mul_apply]
  ring

private lemma product_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ {a b : ℕ} [NeZero a] [NeZero b] [NeZero (a.lcm b)]
      (χ : DirichletCharacter ℂ a) (ψ : DirichletCharacter ℂ b),
      c ≤ ‖fourProduct χ ψ (9 / 8)‖ := by
  obtain ⟨c, hc, h⟩ := exists_le_norm_LFunction (x := 9/8) (by norm_num)
  refine ⟨c*c*c*c, by positivity, ?_⟩
  intro a b _ _ _ χ ψ
  have hζ := h (1 : DirichletCharacter ℂ 1) (9/8) (by norm_num)
  rw [LFunction_modOne_eq] at hζ
  simp only [fourProduct, Pi.mul_apply, norm_mul]
  gcongr
  · exact h _ _ (by norm_num)
  · exact h _ _ (by norm_num)
  · exact h _ _ (by norm_num)

private lemma normalized_bound (m : ℕ) [NeZero m] {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : ℕ} [NeZero b] [NeZero (m.lcm b)]
      {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ b},
      χ ≠ 1 → ψ ≠ 1 → χ.mul ψ ≠ 1 → ∀ s : ℂ, 1 - u / 2 ≤ s.re → ‖s‖ ≤ 2 →
        ‖normalized χ ψ s‖ ≤ C * (b : ℝ) ^ (2 * u) := by
  obtain ⟨c, hc, h⟩ := product_lower
  obtain ⟨A, ha, hz⟩ := exists_norm_regularL_le
  obtain ⟨B, hb, hl⟩ := MathlibExt.NumberTheory.norm_LFunction_le_rpow_mul hu hu'
  have hmp : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨A * 9 * (B * (m : ℝ)^u * 2) * (B * 2) * (B * (m : ℝ)^u * 2) / c,
    by positivity, ?_⟩
  intro b _ _ χ ψ hχ hψ hm s hs hs'
  have hbp : 0 < (b : ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  have hz' := hz (1 : DirichletCharacter ℂ 1) s (by linarith)
  rw [regularL_one, Nat.cast_one, mul_one] at hz'
  have hz'' : ‖LFunctionTrivChar₁ 1 s‖ ≤ A * 9 :=
    hz'.trans (mul_le_mul_of_nonneg_left
      (by nlinarith [norm_nonneg s]) ha.le)
  have hmb : (m.lcm b : ℝ) ≤ (m : ℝ) * b := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (NeZero.pos m) (NeZero.pos b)) (Nat.lcm_dvd_mul m b)
  rw [normalized, norm_div, norm_mul, norm_mul, norm_mul]
  calc
    _ ≤ A * 9 * (B * (m : ℝ)^u * 2) * (B * (b : ℝ)^u * 2) *
          (B * ((m : ℝ) * b)^u * 2) / c := by
      have h₁ := hl χ hχ s hs
      have h₂ := hl ψ hψ s hs
      have h₃ := hl (χ.mul ψ) hm s hs
      refine div_le_div₀ (by positivity) ?_ hc (h χ ψ)
      apply mul_le_mul _ (h₃.trans (by gcongr)) (by positivity) (by positivity)
      apply mul_le_mul _ (h₂.trans (by gcongr)) (by positivity) (by positivity)
      exact mul_le_mul hz'' (h₁.trans (by gcongr)) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), two_mul,
        Real.rpow_add (by positivity)]
      ring

private lemma norm_near_point {s w : ℂ} {r : ℝ} (h : s ∈ sphere w r) :
    w.re - r ≤ s.re ∧ ‖s‖ ≤ ‖w‖ + r := by
  rw [mem_sphere, dist_eq] at h
  have h₁ := (neg_le_abs (s - w).re).trans (abs_re_le_norm _)
  rw [sub_re] at h₁
  exact ⟨by linarith, by linarith [norm_sub_norm_le s w]⟩

private lemma normalized_lower {χ : DirichletCharacter ℂ m} {d : ℝ}
    (hc : χ ≠ 1) (hχ : χ ^ 2 = 1) (hd : 0 < d) (hd' : d ≤ 1 / 16)
    (hz : χ.LFunction (1 - d) = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {b : ℕ} [NeZero b] [NeZero (m.lcm b)]
      {ψ : DirichletCharacter ℂ b}, ψ ≠ 1 → ψ ^ 2 = 1 → χ.mul ψ ≠ 1 →
        c ≤ (b : ℝ) ^ (64 * d) * ‖normalized χ ψ 1‖ := by
  obtain ⟨M, hm, h⟩ := normalized_bound m zero_lt_one le_rfl
  obtain ⟨c, hc', hlow⟩ := exists_le_residue_of_zero hd hd' hm
  refine ⟨c, hc', ?_⟩
  intro b _ _ ψ hp hψ he
  have hb : 1 ≤ (b : ℝ) := by exact_mod_cast NeZero.one_le
  have hne := fourProduct_ne_zero χ ψ (s := 9/8) (by norm_num)
  refine hlow b hb _ _ (normalized_diff hc hp he)
    (analyticAt_fourProduct χ ψ (s := 9/8) (by norm_num)).div_const
    (normalized_eventually χ ψ) (div_self hne) ?_ ?_ ?_
  · intro k
    rw [iteratedDeriv_div_const, ← mul_div_assoc]
    simpa only [ofReal_div, ofReal_ofNat] using
      fourProduct_alternating hχ hψ (x := 9/8) (by norm_num) k
  · intro s hs
    have ⟨h₁, h₂⟩ := norm_near_point hs
    norm_num [norm_div] at h₁ h₂
    simpa using h hc hp he s (by linarith) (by linarith)
  · simp [normalized, hz]

end Product

private lemma near_zero_bound {G : ℂ → ℂ} (hg : Differentiable ℂ G)
    {M u v : ℝ} (hm : 0 ≤ M) (hu : 0 < u) (hv : 0 < v) (hv' : v ≤ u / 4)
    (hb : ∀ s ∈ sphere (1 : ℂ) (u / 2), ‖G s‖ ≤ M) (hz : G (1 - v) = 0) :
    ‖G 1‖ ≤ (4 * M / u) * v := by
  let z : ℂ := 1 - v
  have hd : ‖(1 : ℂ) - z‖ = v := by simp [z, hv.le]
  have ha : Differentiable ℂ (dslope G z) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem]
    exact hg.differentiableOn
  have hb' : ∀ s ∈ frontier (ball (1 : ℂ) (u / 2)), ‖dslope G z s‖ ≤ 4 * M / u := by
    rw [frontier_ball _ (by positivity : u / 2 ≠ 0)]
    intro s hs
    have ht := hb s hs
    rw [mem_sphere, dist_eq] at hs
    have hl : u / 4 ≤ ‖s - z‖ := by
      have h := norm_sub_norm_le (s - 1) (z - 1)
      rw [sub_sub_sub_cancel_right, norm_sub_rev z 1] at h
      linarith
    have hsz : s ≠ z := by intro he; rw [he, sub_self, norm_zero] at hl; linarith
    rw [dslope_of_ne _ hsz, slope_def_field, show G z = 0 from hz, sub_zero, norm_div,
      div_le_div_iff₀ (by linarith : 0 < ‖s - z‖) hu]
    nlinarith [mul_le_mul_of_nonneg_left ht hu.le, mul_le_mul_of_nonneg_left hl hm]
  have h₁ := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ha.differentiableOn.diffContOnCl hb' (subset_closure (mem_ball_self (by positivity)))
  have hne : (1 : ℂ) ≠ z := by intro he; rw [he, sub_self, norm_zero] at hd; linarith
  rw [dslope_of_ne _ hne, slope_def_field, show G z = 0 from hz, sub_zero, norm_div, hd,
    div_le_iff₀ hv] at h₁
  exact h₁

private lemma fixed_gap {χ : DirichletCharacter ℂ m} (hc : χ ≠ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ v : ℝ, 0 < v → v < η → χ.LFunction (1 - v) ≠ 0 := by
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.mp
    ((χ.differentiable_LFunction hc).continuous.continuousAt.eventually_ne
      (LFunction_apply_one_ne_zero hc))
  refine ⟨η, hη, fun v hv hv' ↦ h ?_⟩
  simpa [dist_eq, abs_of_pos hv] using hv'

private lemma gap_from_fixed {ε u d : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1 / 16) (he : 64 * d + 2 * u ≤ ε)
    {χ : DirichletCharacter ℂ m} (hc : χ ≠ 1) (hχ : χ ^ 2 = 1)
    (hz : χ.LFunction (1 - d) = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {b : ℕ} [NeZero b] {ψ : DirichletCharacter ℂ b},
      ψ ≠ 1 → ψ ^ 2 = 1 → ∀ v : ℝ, 0 < v → ψ.LFunction (1 - v) = 0 →
        c ≤ (b : ℝ)^ε * v := by
  obtain ⟨η, hη, hfixed⟩ := fixed_gap hc
  obtain ⟨C, hC, hupper⟩ := normalized_bound m hu hu'
  obtain ⟨A, hA, hlower⟩ := normalized_lower hc hχ hd hd' hz
  refine ⟨min (min (u / 4) η) (A / (4 * C / u)), by positivity, ?_⟩
  intro b _ ψ hp hψ v hv hvz
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast NeZero.one_le
  have hb' : 0 < (b : ℝ) := lt_of_lt_of_le zero_lt_one hb
  have hv' : v ≤ (b : ℝ)^ε * v :=
    le_mul_of_one_le_left hv.le (Real.one_le_rpow hb (by linarith))
  by_cases hsmall : v < min (u / 4) η
  · obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hsmall
    let _ : NeZero (m.lcm b) := ⟨Nat.lcm_ne_zero (NeZero.ne m) (NeZero.ne b)⟩
    have hne : χ.mul ψ ≠ 1 := by
      intro h
      refine hfixed v hv h₂ (same_zeros hχ h ?_ ?_ hvz)
      · simp only [sub_re, one_re, ofReal_re]; linarith
      · simp [hv.ne']
    have hbv : ‖normalized χ ψ 1‖ ≤ (4 * (C * (b : ℝ)^(2 * u)) / u) * v := by
      refine near_zero_bound (normalized_diff hc hp hne) (by positivity) hu hv h₁.le ?_
        (by simp [normalized, hvz])
      intro s hs
      obtain ⟨hr, hn⟩ := norm_near_point hs
      rw [one_re] at hr
      rw [norm_one] at hn
      exact hupper hc hp hne s hr (by linarith)
    refine (min_le_right _ _).trans ((div_le_iff₀ (by positivity)).mpr ?_)
    calc
      _ ≤ (b : ℝ)^(64 * d) * ‖normalized χ ψ 1‖ := hlower hp hψ hne
      _ ≤ (b : ℝ)^(64 * d) * ((4 * (C * (b : ℝ)^(2 * u)) / u) * v) :=
        mul_le_mul_of_nonneg_left hbv (by positivity)
      _ = (b : ℝ)^(64 * d + 2 * u) * v * (4 * C / u) := by rw [Real.rpow_add hb']; ring
      _ ≤ _ := by gcongr
  · exact (min_le_left _ _).trans ((le_of_not_gt hsmall).trans hv')

/-- **Power gap for real zeros of quadratic Dirichlet L-functions.** For every real $ε>0$
there is a constant $c>0$ such that for any character $ψ$ of positive modulus $q$ with $ψ ≠ 1$
and $ψ^2=1$, every real zero $β<1$ of its $L$-function satisfies $c ≤ q^ε (1-β)$. The constant
need not be effective. -/
public theorem exists_real_zero_gap {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {b : ℕ} [NeZero b] {ψ : DirichletCharacter ℂ b},
      ψ ≠ 1 → ψ ^ 2 = 1 → ∀ β : ℝ, β < 1 → ψ.LFunction β = 0 →
        c ≤ (b : ℝ)^ε * (1 - β) := by
  let u := min (ε / 4) 1
  have hu : 0 < u := lt_min (by positivity) zero_lt_one
  have hu' : u ≤ 1 := min_le_right _ _
  have huε : u ≤ ε / 4 := min_le_left _ _
  by_cases hex : ∃ (a : ℕ) (_ : NeZero a) (χ : DirichletCharacter ℂ a),
      χ ≠ 1 ∧ χ ^ 2 = 1 ∧ ∃ d : ℝ, 0 < d ∧ d < u / 128 ∧ χ.LFunction (1 - d) = 0
  · obtain ⟨a, ha, χ, hc, hχ, d, hd, hd', hz⟩ := hex
    obtain ⟨c, hpos, h⟩ := gap_from_fixed (ε := ε) hu hu' hd (by linarith)
      (by linarith) hc hχ hz
    refine ⟨c, hpos, ?_⟩
    intro b _ ψ hp hψ β hβ hz'
    refine h hp hψ (1 - β) (by linarith) ?_
    simpa using hz'
  · refine ⟨u / 128, by positivity, ?_⟩
    intro b h ψ hp hψ β hβ hz
    have hb : (1 : ℝ) ≤ b := by exact_mod_cast NeZero.one_le
    refine le_trans ?_ (le_mul_of_one_le_left (sub_nonneg.mpr hβ.le)
      (Real.one_le_rpow hb hε.le))
    exact le_of_not_gt fun ht ↦ hex ⟨b, h, ψ, hp, hψ, 1 - β, sub_pos.mpr hβ, ht, by simpa using hz⟩

end DirichletCharacter
