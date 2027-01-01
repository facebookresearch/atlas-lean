/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ZetaBasics
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.ZetaValues
import MathlibExt.Analysis.Ramanujan.Part1Ch7Entry1Powersum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Horizontal segments avoiding zeta zeros

There is `C > 0` such that for every `T ≥ 2` some height `T' ∈ [T, T + 1]` satisfies
`ζ(σ + i T') ≠ 0` and `‖ζ'/ζ(σ + i T')‖ ≤ C (log T) ^ 2` for all `σ ∈ [-3/2, 2]`
(`exists_good_height`).
-/

noncomputable section

namespace MetaMathlibExt

open Metric Set Filter Topology Real MeasureTheory

private def centre (T : ℝ) : ℂ := 2 + T * Complex.I

private def Good (f : ℂ → ℂ) (t B : ℝ) : Prop :=
  ∀ σ ∈ Set.Icc (-3 / 2 : ℝ) 2, f (σ + t * Complex.I) ≠ 0 ∧
    ‖deriv f (σ + t * Complex.I) / f (σ + t * Complex.I)‖ ≤ B

open MathlibExt.Analysis.Ramanujan.Part1Ch7.Entry1Powersum

private def Controlled (f : ℂ → ℂ) : Prop :=
  ∃ k : ℕ, ∀ T : ℝ, 2 ≤ T → ∀ z ∈ sphere (centre T) 30, z ≠ 1 → ‖f z‖ ≤ T ^ k

private lemma Controlled.bounded {f : ℂ → ℂ} (B : ℝ)
    (h : ∀ T : ℝ, 2 ≤ T → ∀ z ∈ sphere (centre T) 30, ‖f z‖ ≤ B) : Controlled f := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  exact ⟨k, fun T hT z hz _ => (h T hT z hz).trans
    (hk.le.trans (pow_le_pow_left₀ (by norm_num) hT k))⟩

private lemma Controlled.const (c : ℂ) : Controlled (fun _ => c) :=
  Controlled.bounded ‖c‖ (fun _ _ _ _ => le_rfl)

private lemma Controlled.mul {f g : ℂ → ℂ} (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun z => f z * g z) := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  refine ⟨k + l, fun T hT z hz h1 => ?_⟩
  have hT0 : 0 < T := by linarith
  rw [norm_mul, pow_add]
  exact mul_le_mul (hk T hT z hz h1) (hl T hT z hz h1) (norm_nonneg _) (by positivity)

private lemma Controlled.add {f g : ℂ → ℂ} (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun z => f z + g z) := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  refine ⟨max k l + 1, fun T hT z hz h1 => ?_⟩
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have h₁ := (hk T hT z hz h1).trans (pow_le_pow_right₀ hT1 (le_max_left k l))
  have h₂ := (hl T hT z hz h1).trans (pow_le_pow_right₀ hT1 (le_max_right k l))
  rw [pow_succ]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (by
    linarith only [mul_le_mul_of_nonneg_left hT (pow_nonneg hT0.le (max k l))]))

private lemma Controlled.neg {f : ℂ → ℂ} (hf : Controlled f) : Controlled (fun z => -f z) := by
  simpa using (Controlled.const (-1)).mul hf

private lemma Controlled.sub {f g : ℂ → ℂ} (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private lemma Controlled.sum (I : Finset ℕ) (f : ℕ → ℂ → ℂ) (hf : ∀ i, Controlled (f i)) :
    Controlled (fun z => ∑ i ∈ I, f i z) := by
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Controlled.const 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

private lemma Controlled.prod (I : Finset ℕ) (f : ℕ → ℂ → ℂ) (hf : ∀ i, Controlled (f i)) :
    Controlled (fun z => ∏ i ∈ I, f i z) := by
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using Controlled.const 1
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (hf i).mul ih

private lemma controlled_id : Controlled (fun z => z) := by
  refine ⟨6, fun T hT z hz _ => ?_⟩
  have hT0 : 0 < T := by linarith
  have hc : ‖centre T‖ ≤ 2 + T := by
    simpa [centre, norm_mul, abs_of_pos hT0] using norm_add_le (2 : ℂ) (T * Complex.I)
  rw [mem_sphere, dist_eq_norm] at hz
  have hpow := pow_le_pow_left₀ (by norm_num) hT 5
  rw [pow_succ]
  linarith only [hc, hz, norm_sub_norm_le z (centre T), hT, mul_le_mul_of_nonneg_right hpow hT0.le]

private lemma sphere_re {T : ℝ} {z : ℂ} (hz : z ∈ sphere (centre T) 30) : -28 ≤ z.re := by
  rw [mem_sphere, dist_eq_norm] at hz
  have h := Complex.abs_re_le_norm (z - centre T)
  rw [hz] at h
  simp [centre] at h
  linarith [(abs_le.mp h).1]

private lemma controlled_two (g : ℂ → ℂ) (hg : ∀ z, -28 ≤ z.re → (g z).re ≤ 29) :
    Controlled (fun z => chapter7NatCpow 2 (g z)) := by
  refine Controlled.bounded ((2 : ℝ) ^ (29 : ℝ)) fun T _ z hz => ?_
  change ‖(↑(2 : ℕ) : ℂ) ^ g z‖ ≤ _
  rw [Complex.norm_natCast_cpow_of_pos (by decide : 0 < 2)]
  push_cast
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hg z (sphere_re hz))

private lemma controlled_falling (k : ℕ) :
    Controlled (fun z => chapter7FallingGammaRatio (-z) k) :=
  Controlled.prod (Finset.range k) (fun j z => -z - j)
    (fun j => controlled_id.neg.sub (Controlled.const j))

private lemma controlled_term (j : ℕ) :
    Controlled (fun z => chapter7Entry1Term (-z) 2 j) := by
  unfold chapter7Entry1Term
  dsimp only
  refine ((Controlled.const _).mul (controlled_falling _)).mul (controlled_two _ ?_)
  intro z hz
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) (2 * (j + 1))]

private lemma controlled_tail : Controlled (fun z => powerSumTail 15 (-z) 2) := by
  obtain ⟨C, hC⟩ := bernoulliKernel_norm_le 15 (by decide)
  have hC0 := (norm_nonneg _).trans (hC 0)
  let major (x : ℝ) := x ^ (-3 : ℝ) * C
  refine Controlled.bounded (∫ x in Set.Ioi (2 : ℝ), major x) ?_
  intro T _ z hz
  have hi : IntegrableOn major (Set.Ioi (2 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 2)).mul_const C
  rw [powerSumTail_eq_integral, Nat.cast_ofNat]
  refine norm_integral_le_of_norm_le hi ((ae_restrict_mem measurableSet_Ioi).mono ?_)
  intro x hx
  have hx2 : 2 < x := hx
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_real]
  refine mul_le_mul ?_ (hC x) (norm_nonneg _) (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  rw [Complex.sub_re, Complex.neg_re, Complex.natCast_re]
  norm_num
  linarith [sphere_re hz]

private lemma controlled_regular : Controlled riemannZeta₁ := by
  have hsum : Controlled (fun z => chapter7PowerSum (-z) 2) := by
    have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    have he : (fun z : ℂ => chapter7PowerSum (-z) 2) = fun z => 1 + chapter7NatCpow 2 (-z) := by
      funext z
      rw [chapter7PowerSum, hI, Finset.sum_pair (by decide)]
      simp [chapter7NatCpow]
    rw [he]
    exact (Controlled.const 1).add (controlled_two _ (fun z hz => by simp; linarith))
  have hhalf : Controlled (fun z => chapter7NatCpow 2 (-z) / 2) := by
    simp only [div_eq_mul_inv]
    exact (controlled_two _ (fun z hz => by simp; linarith)).mul (Controlled.const _)
  have hrem : Controlled (fun z => powerSumRemainderFactor 15 (-z)) := by
    simp only [powerSumRemainderFactor, div_eq_mul_inv]
    exact (controlled_falling _).mul (Controlled.const _)
  have hcorr := Controlled.sum (Finset.range 15) (fun j z => chapter7Entry1Term (-z) 2 j)
    controlled_term
  have hp := controlled_two (fun z => -z + 1) (by intro z hz; simp; linarith)
  have H := ((controlled_id.sub (Controlled.const 1)).mul
    (((hsum.sub hhalf).sub hcorr).add (hrem.mul controlled_tail))).add hp
  obtain ⟨k, hk⟩ := H
  refine ⟨k, fun T hT z hz h1 => ?_⟩
  refine le_trans (le_of_eq (congrArg norm ?_)) (hk T hT z hz h1)
  have he := chapter7PowerSum_exact_expansion (-z) 15 2 (by simpa using h1) (by decide)
    (by norm_num; linarith [sphere_re hz]) (by decide)
  have hn := sub_ne_zero.mpr h1
  rw [neg_neg, show -z + 1 = -(z - 1) by ring] at he
  have hreg : riemannZeta₁ z = (z - 1) * riemannZeta z := by
    rw [riemannZeta_eq_inv_sub_mul h1, mul_inv_cancel_left₀ hn]
  dsimp only
  rw [hreg, show -z + 1 = -(z - 1) by ring]
  have hterm : ∀ a b c d e p : ℂ, p ≠ 0 → a = b + c / (-p) + d - e →
      p * b = p * (a - d + e) + c := by
    intro a b c d e p hp' hh
    rw [hh]
    field_simp
    ring
  rw [add_assoc (riemannZeta z + _)] at he
  rw [show ∀ a b c d : ℂ, a - b - c + d = a - (b + c) + d from fun _ _ _ _ => by ring]
  exact hterm _ _ _ _ _ _ hn he

private lemma regular_growth : ∃ K : ℝ, 2 ≤ K ∧ ∀ T : ℝ, 2 ≤ T →
    riemannZeta₁ (centre T) ≠ 0 ∧ ∀ z ∈ sphere (centre T) 30,
      ‖riemannZeta₁ z‖ ≤ exp (K * log T) * ‖riemannZeta₁ (centre T)‖ := by
  obtain ⟨k, hk⟩ := controlled_regular
  refine ⟨↑(k + 2 : ℕ), by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
  intro T hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hl := one_div_four_le_norm_riemannZeta₁ (z := centre T) (by simp [centre])
  refine ⟨norm_pos_iff.mp (by linarith), ?_⟩
  intro z hz
  have hbound : ‖riemannZeta₁ z‖ ≤ T ^ k := by
    by_cases h1 : z = 1
    · rw [h1, riemannZeta₁_one, norm_one]
      exact one_le_pow₀ hT1
    exact hk T hT z hz h1
  rw [exp_nat_mul, exp_log hT0, pow_add, mul_assoc]
  refine hbound.trans (le_mul_of_one_le_right (by positivity) ?_)
  exact (show (1 : ℝ) ≤ 2 ^ 2 * (1 / 4) by norm_num).trans
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) hT 2) hl (by norm_num) (by positivity))

private lemma segment_mem {T t σ : ℝ} (ht : t ∈ Set.Icc T (T + 1))
    (hσ : σ ∈ Set.Icc (-3 / 2 : ℝ) 2) :
    (σ + t * Complex.I : ℂ) ∈ closedBall (centre T) 5 := by
  rw [mem_closedBall, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [centre, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add, Complex.re_ofNat, Complex.im_ofNat]
  rw [abs_of_nonpos (by linarith [hσ.2] : σ - 2 ≤ 0), abs_of_nonneg (sub_nonneg.mpr ht.1)]
  linarith [hσ.1, ht.2]

private lemma boundary_bound {f : ℂ → ℂ} {c : ℂ} {B : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ z ∈ sphere c 30, ‖f z‖ ≤ B) {s : ℂ} (hs : s ∈ closedBall c 30) : ‖f s‖ ≤ B := by
  have hu : DiffContOnCl ℂ f (ball c 30) := hf.differentiableOn.diffContOnCl
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hu
  · rwa [frontier_ball _ (by norm_num)]
  · rwa [closure_ball _ (by norm_num)]

private lemma zero_free_derivative {c : ℂ} {M : ℝ} (hM : 1 ≤ M) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hzero : ∀ z ∈ closedBall c 10, f z ≠ 0)
    (hb : ∀ z ∈ sphere c 30, ‖f z‖ ≤ exp M * ‖f c‖)
    {s : ℂ} (hs : s ∈ closedBall c 5) : ‖deriv f s / f s‖ ≤ 3 * M := by
  have hM0 : 0 < M := by linarith
  have hn (z : ℂ) (hz : z ∈ ball c 10) := hzero z (ball_subset_closedBall hz)
  have hc : c ∈ ball c 10 := mem_ball_self (by norm_num)
  have hq : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball c 10) :=
    hf.deriv.differentiableOn.div hf.differentiableOn hn
  obtain ⟨F, hF⟩ := hq.isExactOn_ball
  let L (z : ℂ) := F z - F c
  have hd (z : ℂ) (hz : z ∈ ball c 10) : HasDerivAt L (deriv f z / f z) z :=
    (hF z hz).sub_const _
  have hL : DifferentiableOn ℂ L (ball c 10) :=
    fun z hz => (hd z hz).differentiableAt.differentiableWithinAt
  have hconst (z : ℂ) (hz : z ∈ ball c 10) :
      HasDerivAt (fun w => f w * Complex.exp (-L w)) 0 z := by
    have hz0 := hn z hz
    convert (hf z).hasDerivAt.mul (hd z hz).neg.cexp using 1
    field_simp
    ring
  have hre (z : ℂ) (hz : z ∈ ball c 10) : (L z).re ≤ M := by
    have hdiff : DifferentiableOn ℂ (fun w => f w * Complex.exp (-L w)) (ball c 10) :=
      fun x hx => (hconst x hx).differentiableAt.differentiableWithinAt
    have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c 10).isPreconnected
      hdiff (fun x hx => (hconst x hx).deriv) hz hc
    have h0 : L c = 0 := sub_self _
    simp only [h0, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg, ← div_eq_mul_inv] at he
    have hmul := (div_eq_iff (Complex.exp_ne_zero (L z))).mp he
    have hle := boundary_bound hf hb
      (closedBall_subset_closedBall (by norm_num : (10 : ℝ) ≤ 30) (ball_subset_closedBall hz))
    rw [hmul, norm_mul, Complex.norm_exp, mul_comm (exp M)] at hle
    exact exp_le_exp.mp (le_of_mul_le_mul_left hle (norm_pos_iff.mpr (hn c hc)))
  have hcauchy (z : ℂ) (hz : z ∈ sphere s 2) : ‖L z‖ ≤ 6 * M := by
    have hdist : dist z c ≤ 7 := by
      have hh := dist_triangle z s c
      rw [mem_sphere.mp hz] at hh
      linarith [mem_closedBall.mp hs]
    let J (w : ℂ) := L (c + w)
    have hmaps : MapsTo (fun w : ℂ => c + w) (ball 0 10) (ball c 10) := by
      intro w hw
      simpa [mem_ball, dist_eq_norm] using hw
    have hJ : DifferentiableOn ℂ J (ball 0 10) :=
      hL.comp ((differentiable_const c).add differentiable_id).differentiableOn hmaps
    have hr : MapsTo J (ball 0 10) {w | w.re ≤ M} := fun w hw => hre _ (hmaps hw)
    have hz' : z - c ∈ ball (0 : ℂ) 10 := by
      rw [mem_ball, dist_zero_right, ← dist_eq_norm]
      linarith
    have h := Complex.borelCaratheodory_zero hM0 hJ hr (by norm_num) hz'
      (by simp [J, L])
    have h' : ‖L z‖ ≤ 2 * M * ‖z - c‖ / (10 - ‖z - c‖) := by simpa [J] using h
    rw [dist_eq_norm] at hdist
    refine h'.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hcl : DiffContOnCl ℂ L (ball s 2) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    refine hL.mono fun z hz => mem_ball.mpr ?_
    linarith [dist_triangle z s c, mem_closedBall.mp hz, mem_closedBall.mp hs]
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hcl hcauchy
  have hs' : s ∈ ball c 10 := closedBall_subset_ball (by norm_num) hs
  rw [(hd s hs').deriv] at h
  linarith

private lemma choose_grid {T M : ℝ} (hM : 1 ≤ M) {n : ℕ} (hn : (n : ℝ) ≤ 3 * M) :
    ∃ G : Finset ℝ, n ≤ G.card ∧ (∀ t ∈ G, t ∈ Set.Icc T (T + 1)) ∧
      ∀ t ∈ G, ∀ u ∈ G, t ≠ u → 1 / (3 * M) ≤ |t - u| := by
  have h0 : 0 < M := by linarith
  let f (i : ℕ) := T + i / (3 * M)
  have hinj : Function.Injective f := by
    intro i j he
    unfold f at he
    have hh := (div_left_inj₀ (by positivity : 3 * M ≠ 0)).mp (add_left_cancel he)
    exact_mod_cast hh
  refine ⟨(Finset.range n).image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    have hi' : (i : ℝ) < n := by exact_mod_cast Finset.mem_range.mp hi
    unfold f
    exact ⟨le_add_of_nonneg_right (by positivity), add_le_add_right
      ((div_le_one (by positivity)).mpr (hi'.le.trans hn)) _⟩
  · intro t ht u hu hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    have hij : i ≠ j := fun he => hne (congrArg f he)
    unfold f
    rw [add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 3 * M)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rcases lt_or_gt_of_ne hij with h | h
    · have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [neg_le_abs ((i : ℝ) - j)]
    · have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [le_abs_self ((i : ℝ) - j)]

private lemma thin_grid {M : ℝ} (G : Finset ℝ) (v : ℝ)
    (hsep : ∀ t ∈ G, ∀ u ∈ G, t ≠ u → 1 / (3 * M) ≤ |t - u|) :
    ∃ F : Finset ℝ, F ⊆ G ∧ G.card ≤ F.card + 1 ∧ ∀ t ∈ F, 1 / (6 * M) ≤ |t - v| := by
  by_cases h : ∀ t ∈ G, 1 / (6 * M) ≤ |t - v|
  · exact ⟨G, Finset.Subset.refl _, by omega, h⟩
  push Not at h
  obtain ⟨u, hu, hv⟩ := h
  refine ⟨G.erase u, Finset.erase_subset _ _, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hu]; omega
  · intro t ht
    obtain ⟨hne, ht'⟩ := Finset.mem_erase.mp ht
    have hdist := (hsep t ht' u hu hne).trans (abs_sub_le t v u)
    rw [abs_sub_comm v u] at hdist
    have hdiv : (1 : ℝ) / (3 * M) = 2 * (1 / (6 * M)) := by
      by_cases hm : M = 0
      · simp [hm]
      field_simp
      ring
    linarith only [hdiv, hv, hdist]

private lemma remove_zero {c ρ : ℂ} {A : ℝ} (hA : 0 ≤ A) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : f c ≠ 0)
    (hb : ∀ z ∈ sphere c 30, ‖f z‖ ≤ A * ‖f c‖)
    (hρ : ρ ∈ closedBall c 10) (hz : f ρ = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g c ≠ 0 ∧
      (∀ z ∈ sphere c 30, ‖g z‖ ≤ A / 2 * ‖g c‖) ∧ ∀ z, f z = (z - ρ) * g z := by
  let g := dslope f ρ
  have he (z : ℂ) : f z = (z - ρ) * g z := by
    simpa [g, hz, smul_eq_mul] using (sub_smul_dslope f ρ z).symm
  have hg : Differentiable ℂ g := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ 𝓝 ρ)).2 hf.differentiableOn
  refine ⟨g, hg, fun h => hf0 (by rw [he c, h, mul_zero]), ?_, he⟩
  intro z hz'
  have hb' := hb z hz'
  rw [he z, he c, norm_mul, norm_mul] at hb'
  rw [mem_sphere, dist_eq_norm] at hz'
  rw [mem_closedBall, dist_eq_norm] at hρ
  have hmin : 20 ≤ ‖z - ρ‖ := by
    have h := dist_triangle z ρ c
    simp only [dist_eq_norm] at h
    linarith
  rw [norm_sub_rev] at hρ
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 20)
  refine (mul_le_mul_of_nonneg_right hmin (norm_nonneg _)).trans (hb'.trans ?_)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ (norm_nonneg _)) hA).trans
    (by apply le_of_eq; ring)

private lemma replace_zero {f g : ℂ → ℂ} {ρ : ℂ} (hg : Differentiable ℂ g)
    (he : ∀ z, f z = (z - ρ) * g z) {M t B : ℝ} (hM : 1 ≤ M)
    (ht : 1 / (6 * M) ≤ |t - ρ.im|) (hgood : Good g t B) : Good f t (B + 6 * M) := by
  intro σ hσ
  let s : ℂ := σ + t * Complex.I
  obtain ⟨hg0, hgb⟩ := hgood σ hσ
  have hM0 : 0 < M := by linarith
  have hs : 1 / (6 * M) ≤ ‖s - ρ‖ := ht.trans (by simpa [s] using Complex.abs_im_le_norm (s - ρ))
  have hs0 : s - ρ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hs)
  change f s ≠ 0 ∧ ‖deriv f s / f s‖ ≤ _
  change g s ≠ 0 at hg0
  have hd : deriv f s = 1 * g s + (s - ρ) * deriv g s := by
    rw [show f = fun z => (z - ρ) * g z from funext he]
    exact (((hasDerivAt_id s).sub_const ρ).mul (hg s).hasDerivAt).deriv
  rw [hd, he s]
  refine ⟨mul_ne_zero hs0 hg0, ?_⟩
  rw [show (1 * g s + (s - ρ) * deriv g s) / ((s - ρ) * g s) =
    deriv g s / g s + 1 / (s - ρ) by field_simp; ring]
  refine (norm_add_le _ _).trans (add_le_add hgb ?_)
  rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr hs0), mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hs

private lemma good_grid_point {T M : ℝ} (hM : 1 ≤ M) (n : ℕ)
    (G : Finset ℝ) (hcard : n ≤ G.card) (hG : ∀ t ∈ G, t ∈ Set.Icc T (T + 1))
    (hsep : ∀ t ∈ G, ∀ u ∈ G, t ≠ u → 1 / (3 * M) ≤ |t - u|)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hf0 : f (centre T) ≠ 0)
    (A : ℝ) (hA : A < 2 ^ n) (hAM : A ≤ exp M)
    (hb : ∀ z ∈ sphere (centre T) 30, ‖f z‖ ≤ A * ‖f (centre T)‖) :
    ∃ t ∈ G, Good f t (3 * M + n * (6 * M)) := by
  induction n generalizing G f A with
  | zero =>
    have h := boundary_bound hf hb (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 30))
    rw [pow_zero] at hA
    exact False.elim ((mul_lt_of_lt_one_left (norm_pos_iff.mpr hf0) hA).not_ge h)
  | succ n ih =>
    by_cases hfree : ∀ z ∈ closedBall (centre T) 10, f z ≠ 0
    · obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < G.card)
      refine ⟨t, ht, ?_⟩
      intro σ hσ
      have hmem := segment_mem (hG t ht) hσ
      have hM0 : 0 < M := by linarith
      exact ⟨hfree _ (closedBall_subset_closedBall (by norm_num) hmem),
        (zero_free_derivative hM hf hfree (fun z hz => (hb z hz).trans
          (mul_le_mul_of_nonneg_right hAM (norm_nonneg _))) hmem).trans
            (le_add_of_nonneg_right (by positivity))⟩
    · push Not at hfree
      obtain ⟨ρ, hρ, hzero⟩ := hfree
      have h := boundary_bound hf hb (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 30))
      have ha0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h)
        (norm_pos_iff.mpr hf0)
      obtain ⟨g, hg, hg0, hgb, he⟩ := remove_zero ha0 hf hf0 hb hρ hzero
      obtain ⟨F, hFG, hcardF, hdist⟩ := thin_grid G ρ.im hsep
      obtain ⟨t, ht, hgood⟩ := ih F (by omega) (fun t ht => hG t (hFG ht))
        (fun t ht u hu => hsep t (hFG ht) u (hFG hu)) g hg hg0 (A / 2)
        (by rw [pow_succ] at hA; linarith) (by linarith) hgb
      refine ⟨t, hFG ht, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact replace_zero hg he hM (hdist t ht) hgood

private lemma regular_good {T M : ℝ} (hM : 1 ≤ M) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (hf0 : f (centre T) ≠ 0)
    (hb : ∀ z ∈ sphere (centre T) 30, ‖f z‖ ≤ exp M * ‖f (centre T)‖) :
    ∃ t ∈ Set.Icc T (T + 1), Good f t (21 * M ^ 2) := by
  let n := ⌊2 * M⌋₊ + 1
  have hn : (n : ℝ) ≤ 3 * M := by
    unfold n
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ 2 * M)]
  have hpow : exp M < 2 ^ n := by
    have hl : 2 * M < (n : ℝ) := by
      unfold n
      push_cast
      exact Nat.lt_floor_add_one _
    rw [← exp_log (by positivity : (0 : ℝ) < 2 ^ n), log_pow]
    apply exp_lt_exp.mpr
    nlinarith only [hl, mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] : 1 / 2 ≤ log 2)
      (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨G, hcard, hG, hsep⟩ := choose_grid (T := T) hM hn
  obtain ⟨t, ht, h⟩ := good_grid_point hM n G hcard hG hsep f hf hf0 _ hpow le_rfl hb
  refine ⟨t, hG t ht, ?_⟩
  intro σ hσ
  obtain ⟨hne, hder⟩ := h σ hσ
  exact ⟨hne, hder.trans (by nlinarith [mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ M)])⟩

private lemma zeta_of_regular {t B : ℝ} (ht : 2 ≤ t) (h : Good riemannZeta₁ t B) :
    Good riemannZeta t (B + 1) := by
  intro σ hσ
  let s : ℂ := σ + t * Complex.I
  obtain ⟨hne, hder⟩ := h σ hσ
  change riemannZeta₁ s ≠ 0 at hne
  have hs : 1 ≤ ‖s - 1‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp [s]
    linarith [le_abs_self t]
  have hs' : s ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp (by linarith : 0 < ‖s - 1‖))
  have he : riemannZeta₁ =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
    filter_upwards [eventually_ne_nhds hs'] with z hz
    rw [riemannZeta_eq_inv_sub_mul hz, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz)]
  have hz : riemannZeta s ≠ 0 := fun h => hne (by rw [he.eq_of_nhds, h, mul_zero])
  have hd : deriv riemannZeta₁ s = 1 * riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [he.deriv_eq]
    exact (((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs').hasDerivAt).deriv
  have hd' : deriv riemannZeta s / riemannZeta s =
      deriv riemannZeta₁ s / riemannZeta₁ s - 1 / (s - 1) := by
    have hs0 := sub_ne_zero.mpr hs'
    rw [hd, he.eq_of_nhds]
    field_simp
    ring
  change riemannZeta s ≠ 0 ∧ ‖deriv riemannZeta s / riemannZeta s‖ ≤ _
  rw [hd']
  refine ⟨hz, (norm_sub_le _ _).trans (add_le_add hder ?_)⟩
  rw [norm_div, norm_one]
  exact div_le_one_of_le₀ hs (norm_nonneg _)

/-- There is an absolute positive constant `C` such that every interval `[T,T+1]`, for `T ≥ 2`,
contains a height at which zeta is nonzero and the norm of its logarithmic derivative is at
most `C * log T ^ 2` on the entire horizontal segment from real part `-3/2` to `2`. -/
public theorem exists_good_height : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ∃ T' ∈ Set.Icc T (T + 1), ∀ σ ∈ Set.Icc (-3/2 : ℝ) 2,
      riemannZeta (σ + T' * Complex.I) ≠ 0 ∧
      ‖deriv riemannZeta (σ + T' * Complex.I) / riemannZeta (σ + T' * Complex.I)‖ ≤
        C * Real.log T ^ 2 := by
  obtain ⟨K, hK, hg⟩ := regular_growth
  have hK0 : 0 < K := by linarith
  refine ⟨22 * K ^ 2, by positivity, ?_⟩
  intro T hT
  have hlog : 1 / 2 ≤ log T := by
    linarith [log_le_log (by norm_num : (0 : ℝ) < 2) hT, log_two_gt_d9]
  have hm : 1 ≤ K * log T := by nlinarith
  obtain ⟨t, ht, h⟩ := regular_good hm riemannZeta₁ differentiable_riemannZeta₁
    (hg T hT).1 (hg T hT).2
  refine ⟨t, ht, fun σ hσ => ?_⟩
  obtain ⟨hne, hb⟩ := zeta_of_regular (hT.trans ht.1) h σ hσ
  exact ⟨hne, hb.trans (by nlinarith only [one_le_pow₀ (n := 2) hm])⟩

end MetaMathlibExt
