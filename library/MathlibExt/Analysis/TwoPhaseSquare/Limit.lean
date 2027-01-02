/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TwoPhaseSquare.Binary
public import MathlibExt.Analysis.TwoPhaseSquare.Level
import MathlibExt.Analysis.TwoPhaseSquare.Equality
import MathlibExt.Analysis.TwoPhaseSquare.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Small contrast on the square

Compare each minimizing pair with the sine pair on the fixed high-gradient phase. As the
conductivities coalesce, a subsequence of the normalized minimizing gradients converges in
`L²` to a nonzero multiple of the sine gradient. Along a further subsequence, the selected
fields converge to that multiple restricted to the high-gradient phase.
-/

open MeasureTheory Set Filter Topology Function Real InnerProductSpace
open MathlibExt.Analysis.TwoPhaseEigenvalueOptimalDesignOWR12180Problem001Wanted
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open scoped ContDiff RealInnerProductSpace

noncomputable section
namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => Lp ℝ 2 (volume : Measure E)
local notation "V" => Lp E 2 (volume : Measure E)
local notation "hH" => high_open.measurableSet

variable {a : ℝ} {u f : H} {g G : V} {A : Set E}

private lemma choose_phase (hex : twoPhaseOptimalDesignExists) (ha : 0 < a) (ha' : a < 1) :
    ∃ (A : Set E) (hA : MeasurableSet A) (u : H) (g : V), A ⊆ square ∧
      volume.real A ≤ volume.real high ∧ (u, g) ∈ dirichlet square ∧ ‖u‖ = 1 ∧
      ⟪flux a hA g, g⟫ ≤ firstEigenvalue square (twoPhase a 1 high) ∧
      ∀ φ, IsTestFunctionOn square φ → curlTest φ (part hA g) = 0 := by
  obtain ⟨A, hs, hA, hv, hmin⟩ := hex 2 (by decide) square square_open square_connected
    square_bounded (volume.real high) a 1 high_area.1 high_area.2 ha ha'
  obtain ⟨u, g, h, hn, he⟩ := exists_minimizer square_open square_connected.nonempty
    square_bounded ha ha'.le hA
  refine ⟨A, hA, u, g, hs, hv, h, hn,
    he.trans_le (hmin high inter_subset_left hH le_rfl), fun φ hφ => ?_⟩
  exact selected_curl square_open square_bounded ha ha' hA hs h hn he
    (fun B hB hm hl => hmin B hB hm (hl.trans hv)) hφ

private lemma compare (ha : 0 < a) (ha' : a < 1) (hA : MeasurableSet A)
    (hu : (u, g) ∈ dirichlet square) (hn : ‖u‖ = 1)
    (h : ⟪flux a hA g, g⟫ ≤ firstEigenvalue square (twoPhase a 1 high))
    (hf : (f, G) ∈ dirichlet square) (hn' : ‖f‖ = 1) (hg : ‖G‖ ^ 2 = 2) :
    ‖g‖ ^ 2 ≤ 2 / a ∧ ‖part hH G‖ ^ 2 ≤ ‖part hA g‖ ^ 2 := by
  have he := rayleigh_le ha ha'.le hH hf
  rw [hn', one_pow, mul_one, flux_energy, hg] at he
  have hl := ground_lower hu
  rw [hn, one_pow, mul_one] at hl
  have hh := h.trans he
  constructor
  · rw [le_div_iff₀ ha, mul_comm]
    exact (flux_lower ha'.le hA g).trans (hh.trans
      (sub_le_self _ (mul_nonneg (sub_nonneg.mpr ha'.le) (sq_nonneg _))))
  · rw [flux_energy] at hh
    exact le_of_mul_le_mul_left (by linarith only [hh, hl]) (sub_pos.mpr ha')

private lemma level_multiple (hG : G =ᵐ[volume] square.indicator (gradient sine))
    {c : ℝ} (hc : c ≠ 0) : ∀ᵐ x ∂volume,
      (x ∈ high ↔ c ^ 2 * (1 / 2) < ‖(c • G : V) x‖ ^ 2) ∧
      ‖(c • G : V) x‖ ^ 2 ≠ c ^ 2 * (1 / 2) := by
  filter_upwards [hG, Lp.coeFn_smul c G, level_null] with x hx hx' hn
  rw [hx', Pi.smul_apply, hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    mul_lt_mul_iff_right₀ (sq_pos_of_ne_zero hc)]
  refine ⟨?_, fun he => hn (mul_left_cancel₀ (pow_ne_zero 2 hc) he)⟩
  by_cases h : x ∈ square
  · simp [high, h]
  · simp [high, h]

private lemma compact_limit (α : ℕ → ℝ) (ht : Tendsto α atTop (𝓝 1))
    (u : ℕ → H) (g : ℕ → V) (h : ∀ n, (u n, g n) ∈ dirichlet square)
    (hn : ∀ n, ‖u n‖ = 1) (hg : ∀ n, ‖g n‖ ^ 2 ≤ 2 / α n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (f : H) (G : V), (f, G) ∈ dirichlet square ∧
      ‖f‖ = 1 ∧ ‖G‖ ^ 2 = 2 ∧ Tendsto (g ∘ σ) atTop (𝓝 G) := by
  have ht' : Tendsto (fun n => ‖g n‖ ^ 2) atTop (𝓝 2) := by
    have h₁ (n) : 2 ≤ ‖g n‖ ^ 2 := by simpa [hn] using ground_lower (h n)
    have h₂ : Tendsto (fun n => 2 / α n) atTop (𝓝 2) := by
      simpa only [Pi.div_def, div_one] using (tendsto_const_nhds (x := (2 : ℝ))).div ht one_ne_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ h₁ hg
  have ee (v : V) : ⟪flux 1 hH v, v⟫ = ‖v‖ ^ 2 := by simp [flux_energy]
  have ht'' : Tendsto (fun n => ⟪flux 1 hH (g n), g n⟫) atTop (𝓝 2) := by
    simp_rw [ee]
    exact ht'
  obtain ⟨σ, hσ, f, G, hf, hn', he, -, hG⟩ := minimizing_limit square_bounded one_pos le_rfl hH
    (fun _ _ hv => (ground_lower hv).trans_eq (ee _).symm) u g h hn ht''
  exact ⟨σ, hσ, f, G, hf, hn', (ee G).symm.trans he, hG⟩

private lemma normalized (hf : f =ᵐ[volume] square.indicator sine)
    (hG : G =ᵐ[volume] square.indicator (gradient sine)) (hfg : (f, G) ∈ dirichlet square) :
    ∃ (v : H) (k : V), (v, k) ∈ dirichlet square ∧ ‖v‖ = 1 ∧ ‖k‖ ^ 2 = 2 := by
  have hf0 : f ≠ 0 := by
    intro h
    rw [h] at hf
    have e := (Lp.coeFn_zero ℝ 2 (volume : Measure E)).symm.trans hf
    obtain ⟨x, hx, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (square_open.measure_pos volume square_connected.nonempty).ne' (ae_restrict_of_ae e)
    rw [Pi.zero_apply, indicator_of_mem hx] at he
    exact (sine_pos hx).ne he
  have hp := norm_pos_iff.mpr hf0
  have he := sine_weak hf hG hfg
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
  refine ⟨‖f‖⁻¹ • f, ‖f‖⁻¹ • G, (dirichlet square).smul_mem _ hfg, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_cancel₀ hp.ne']
  · rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, mul_pow, he]
    field_simp

/-- Universal existence would force the zero-extended sine gradient restricted to the high
region to have zero curl against every smooth test supported compactly in the square. -/
public theorem high_curl (hex : twoPhaseOptimalDesignExists)
    (hf : f =ᵐ[volume] square.indicator sine)
    (hG : G =ᵐ[volume] square.indicator (gradient sine)) (hfg : (f, G) ∈ dirichlet square)
    (φ : E → ℝ) (hφ : IsTestFunctionOn square φ) : curlTest φ (part hH G) = 0 := by
  let α (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1 + 1)
  have hα (n) : 0 < α n := by
    apply sub_pos.mpr
    apply (div_lt_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hα' (n) : α n < 1 := sub_lt_self _ (by positivity)
  have ht : Tendsto α atTop (𝓝 1) := by
    have ht' := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [α, comp_def] using ht'.const_sub (1 : ℝ)
  choose A hA u g hs hv hp hn he hc using fun n => choose_phase hex (hα n) (hα' n)
  obtain ⟨v, k, hvk, hnv, hnk⟩ := normalized hf hG hfg
  have hb (n) := (compare (hα n) (hα' n) (hA n) (hp n) (hn n) (he n) hvk hnv hnk).1
  obtain ⟨σ, -, z, Z, hz, hnz, hnZ, hlim⟩ := compact_limit α ht u g hp hn hb
  obtain ⟨c, hcz, hcZ⟩ := ground_unique hf hG hfg hz (by rw [hnZ, hnz]; norm_num)
  have hc0 : c ≠ 0 := by intro h; simp [hcz, h] at hnz
  have hsel (n) := (compare (hα n) (hα' n) (hA n) (hp n) (hn n) (he n) hz hnz hnZ).2
  have hl : ∀ᵐ x ∂volume, (x ∈ high ↔ c ^ 2 * (1 / 2) < ‖Z x‖ ^ 2) ∧
      ‖Z x‖ ^ 2 ≠ c ^ 2 * (1 / 2) := hcZ.symm ▸ level_multiple hG hc0
  have hfin : volume square ≠ ⊤ := square_bounded.measure_lt_top.ne
  obtain ⟨τ, -, heq⟩ := selected_limit hH (measure_ne_top_of_subset inter_subset_left hfin)
    (by positivity : 0 ≤ c ^ 2 * (1 / 2)) hl (A ∘ σ) (fun n => hA (σ n))
    (fun n => measure_ne_top_of_subset (hs (σ n)) hfin) (fun n => hv (σ n)) (g ∘ σ) hlim
    (fun n => hsel (σ n))
  obtain ⟨L, hL⟩ := curl_repr hφ.1 hφ.2.1
  have e : L (part hH Z) = 0 := by
    refine tendsto_nhds_unique ((L.continuous.tendsto _).comp heq)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
    change 0 = L (part (hA (σ (τ n))) (g (σ (τ n))))
    rw [← hL]
    exact (hc (σ (τ n)) φ hφ).symm
  rw [hcZ, map_smul, map_smul, smul_eq_mul] at e
  rw [hL]
  exact (mul_eq_zero.mp e).resolve_left hc0

end MathlibExt.Analysis.TwoPhaseSquare
