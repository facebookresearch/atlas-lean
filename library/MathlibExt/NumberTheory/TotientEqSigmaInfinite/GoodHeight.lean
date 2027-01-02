/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.LFunctionLeft
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.LocalZeros

/-!
# Horizontal segments avoiding zeros of Dirichlet L-functions
-/

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite
open Finset Metric Real ComplexZeroCounts

private theorem nearby_centre {f : ℂ → ℂ} (hf : Differentiable ℂ f) {b w : ℂ}
    (hw : dist w b ≤ 2) (hl : 1 / 4 ≤ ‖f w‖) (n : ℕ)
    (hu : ∀ z ∈ closedBall b (5 / 2), ‖f z‖ ≤ (9 / 8 : ℝ) ^ n / 8) :
    ∃ a : ℂ, dist a b ≤ 1 / 64 ∧ a ∈ closedBall b (5 / 2) ∧
      1 / 4 ≤ ‖f a‖ * (128 : ℝ) ^ n := by
  by_cases h : dist w b ≤ 1 / 64
  · exact ⟨w, h, mem_closedBall.mpr (by linarith), hl.trans (le_mul_of_one_le_right
      (norm_nonneg _) (one_le_pow₀ (by norm_num)))⟩
  let V := closedBall b (9 / 4) ∩ (ball b (1 / 64))ᶜ
  let g (z : ℂ) := f z * ((2 : ℂ) / (z - b)) ^ n
  have hc : IsClosed V := isClosed_closedBall.inter isOpen_ball.isClosed_compl
  have hwV : w ∈ V := ⟨mem_closedBall.mpr (by linarith), fun h' => h (mem_ball.mp h').le⟩
  have hd : DifferentiableOn ℂ g (closure V) := by
    rw [hc.closure_eq]
    intro z hz
    have hn : z ≠ b := by rintro rfl; exact hz.2 (mem_ball_self (by norm_num))
    exact ((hf z).mul ((differentiableAt_const _).div
      (differentiableAt_id.sub_const b) (sub_ne_zero.mpr hn) |>.pow n)).differentiableWithinAt
  obtain ⟨a, ha, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (isBounded_closedBall.subset (show V ⊆ closedBall b (9 / 4) from fun _ hz => hz.1))
      ⟨w, hwV⟩ hd.diffContOnCl
  have he (z : ℂ) : ‖g z‖ = ‖f z‖ * (2 / dist z b) ^ n := by
    simp [g, norm_pow, dist_eq_norm]
  have hga : (1 : ℝ) / 4 ≤ ‖g a‖ := by
    refine le_trans ?_ (show ‖g w‖ ≤ ‖g a‖ from hmax (subset_closure hwV))
    rw [he]
    exact hl.trans (le_mul_of_one_le_right (norm_nonneg _)
      (one_le_pow₀ ((one_le_div (by linarith : 0 < dist w b)).mpr hw)))
  rw [he] at hga
  rcases frontier_inter_subset _ _ ha with houter | hinner
  · have heq := mem_sphere.mp (frontier_closedBall_subset_sphere houter.1)
    rw [heq] at hga
    have hhi := hu a (mem_closedBall.mpr (by linarith))
    have hh := hga.trans (mul_le_mul_of_nonneg_right hhi (by positivity))
    rw [div_mul_eq_mul_div, ← mul_pow] at hh
    norm_num at hh
  · have hm := hinner.2
    rw [frontier_compl] at hm
    have heq := mem_sphere.mp (frontier_ball_subset_sphere hm)
    refine ⟨a, heq.le, mem_closedBall.mpr (by linarith), ?_⟩
    rw [heq, show (2 : ℝ) / (1 / 64) = 128 by norm_num] at hga
    exact hga

private theorem avoiding_grid (S : Finset ℝ) (U : ℝ) :
    ∃ T : ℝ, U ≤ T ∧ T ≤ U + 1 / 64 ∧
      ∀ t ∈ S, 1 ≤ 128 * (S.card + 1 : ℝ) * |T - t| := by
  let D := 128 * (S.card + 1 : ℝ)
  have hd : 0 < D := by unfold D; positivity
  let f (i : ℕ) := U + 2 * i / D
  by_contra! h
  have hbad (i : Fin (S.card + 1)) : ∃ t ∈ S, D * |f i - t| < 1 := by
    apply h
    · exact le_add_of_nonneg_right (by positivity)
    · apply add_le_add_right
      rw [div_le_iff₀ hd]
      have hi : (i.val : ℝ) < S.card + 1 := by exact_mod_cast i.isLt
      unfold D
      linarith
  choose t ht ht' using hbad
  obtain ⟨i, -, j, -, hij, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := univ) (t := S) (f := t) (by simp) (fun i _ => ht i)
  have hi := ht' i
  rw [he] at hi
  have hj := ht' j
  have hdist := mul_le_mul_of_nonneg_left (abs_sub_le (f i) (t j) (f j)) hd.le
  rw [abs_sub_comm (t j), mul_add] at hdist
  have hb : |f i - f j| < 2 / D := (lt_div_iff₀' hd).mpr (by linarith)
  unfold f at hb
  rw [add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos hd,
    div_lt_div_iff_of_pos_right hd, abs_lt] at hb
  have hi' : (i.val : ℝ) < j.val + 1 := by linarith
  have hj' : (j.val : ℝ) < i.val + 1 := by linarith
  norm_cast at hi' hj'
  exact hij (Fin.ext (by omega))

private theorem disc_estimate : ∃ H : ℝ, 0 < H ∧ ∀ f : ℂ → ℂ, Differentiable ℂ f →
    ∀ b w : ℂ, dist w b ≤ 2 → 1 / 4 ≤ ‖f w‖ → ∀ n : ℕ,
    (∀ z ∈ closedBall b (5 / 2), ‖f z‖ ≤ (9 / 8 : ℝ) ^ n / 8) →
    ∃ S : Finset ℝ, (S.card : ℝ) ≤ H * n ∧ ∀ s : ℂ, dist s b ≤ 17 / 32 →
      ∀ D : ℝ, 0 ≤ D → (∀ t ∈ S, 1 ≤ D * |(|s.im|) - t|) →
        f s ≠ 0 ∧ ‖deriv f s / f s‖ ≤ (1 + D) * (H * n) := by
  classical
  obtain ⟨C, hC, hlandau⟩ := logDeriv_sub_sum_zeros_le
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h144 : 0 < log 144 := log_pos (by norm_num)
  let H := log 144 / log 2 + C * log 144
  refine ⟨H, by unfold H; positivity, ?_⟩
  intro f hf b w hw hl n hu
  obtain ⟨a, hab, -, ha⟩ := nearby_centre hf hw hl n hu
  have h0 : f a ≠ 0 := by intro h; rw [h, norm_zero, zero_mul] at ha; norm_num at ha
  have hM : ∀ z ∈ closedBall a (9 / 4), ‖f z‖ ≤ (144 : ℝ) ^ n * ‖f a‖ := by
    intro z hz
    have hzb : dist z b ≤ 5 / 2 :=
      (dist_triangle z a b).trans (by linarith [mem_closedBall.mp hz])
    refine (hu z (mem_closedBall.mpr hzb)).trans ?_
    have hh := mul_le_mul_of_nonneg_left ha (show 0 ≤ (9 / 8 : ℝ) ^ n by positivity)
    rw [show (144 : ℝ) = 9 / 8 * 128 by norm_num, mul_pow]
    linarith [show 0 ≤ (9 / 8 : ℝ) ^ n by positivity]
  have han : AnalyticOnNhd ℂ f (closedBall a (9 / 4)) := fun z _ => hf.analyticAt z
  let K := closedBall a (9 / 4 / 2)
  let Z := {z | z ∈ K ∧ f z = 0}
  have hak : a ∈ K := mem_closedBall_self (by norm_num)
  have hk : AnalyticOnNhd ℂ f K := fun z _ => hf.analyticAt z
  have hc : IsPreconnected K := (convex_closedBall _ _).isPreconnected
  have hfin : Z.Finite := zeros_closedBall_finite (by norm_num : (0 : ℝ) < 9 / 4) han h0
  let F := hfin.toFinset
  let m (z) := (analyticOrderAt f z).toNat
  have hcount : ∑ z ∈ F, (m z : ℝ) ≤ H * n := by
    have h := zeroCount_closedBall_le f a (9 / 4) (144 ^ n) (by norm_num) han h0 hM
    rw [countWithMultiplicity, finsum_mem_eq_finite_toFinset_sum _ hfin, Nat.cast_sum,
      Real.log_pow] at h
    refine h.trans ?_
    unfold H
    have hh : 0 ≤ C * log 144 * n := by positivity
    rw [mul_div_assoc, mul_comm (n : ℝ), add_mul]
    exact le_add_of_nonneg_right hh
  let S := F.image (fun z => |z.im|)
  refine ⟨S, ?_, ?_⟩
  · have hh : (F.card : ℝ) ≤ ∑ z ∈ F, (m z : ℝ) := by
      rw [show (F.card : ℝ) = ∑ _z ∈ F, (1 : ℝ) by simp]
      apply sum_le_sum
      intro z hz
      obtain ⟨hzk, hz0⟩ := hfin.mem_toFinset.mp hz
      have hm : 0 < m z := by
        apply ENat.toNat_pos (analyticOrderAt_ne_zero.mpr ⟨hk z hzk, hz0⟩)
        intro ht
        exact h0 (hk.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hzk
          (analyticOrderAt_eq_top.mp ht) hak)
      exact_mod_cast hm
    exact (Nat.cast_le.mpr (show S.card ≤ F.card from card_image_le)).trans (hh.trans hcount)
  intro s hs D hD hsep
  have hsa := (dist_triangle s b a).trans
    (show dist s b + dist b a ≤ 9 / 4 / 4 by rw [dist_comm b]; linarith)
  have hdist (z) (hz : z ∈ F) : 1 ≤ D * ‖s - z‖ := by
    apply (hsep _ (mem_image_of_mem _ hz)).trans
    apply mul_le_mul_of_nonneg_left _ hD
    exact (abs_abs_sub_abs_le _ _).trans (by simpa using Complex.abs_im_le_norm (s - z))
  have hfs : f s ≠ 0 := by
    intro he
    have h := hdist s (hfin.mem_toFinset.mpr ⟨mem_closedBall.mpr (by linarith), he⟩)
    norm_num at h
  refine ⟨hfs, ?_⟩
  have h := hlandau f a (9 / 4) (144 ^ n) (by norm_num) han h0 hM s (mem_closedBall.mpr hsa) hfs
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Real.log_pow] at h
  have hh : ‖∑ z ∈ F, (m z : ℂ) / (s - z)‖ ≤ D * (H * n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcount hD)
    rw [mul_sum]
    apply norm_sum_le_of_le
    intro z hz
    have hd := hdist z hz
    have hp : 0 < ‖s - z‖ := by
      apply lt_of_le_of_ne (norm_nonneg _)
      intro he
      rw [← he, mul_zero] at hd
      norm_num at hd
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (m z))]
  have hmain := (norm_le_norm_sub_add _ _).trans (add_le_add h hh)
  refine hmain.trans ?_
  rw [add_mul 1 D, one_mul]
  apply add_le_add_left
  unfold H
  linarith [show 0 ≤ log 144 / log 2 * n by positivity, show 0 ≤ C * log 144 * n by positivity]

private theorem log_ge_one {X : ℝ} (hx : 4 ≤ X) : 1 ≤ log X :=
  (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans (by linarith))

private theorem poly_envelope {C : ℝ} (hC : 0 < C) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℝ, 4 ≤ X → ∃ n : ℕ, (n : ℝ) ≤ B * log X ∧
      C * (4 * X) ^ k ≤ (9 / 8 : ℝ) ^ n / 8 := by
  let M := (|log (8 * C)| + k * (log 4 + 1) + 1) / log (9 / 8)
  have h9 : 0 < log (9 / 8) := log_pos (by norm_num)
  have h4 : 0 < log 4 := log_pos (by norm_num)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M + 1, by positivity, ?_⟩
  intro X hx
  have hx0 : 0 < X := by linarith
  have hl := log_ge_one hx
  have hl0 : 0 < log X := by linarith
  let n := ⌈M * log X⌉₊
  refine ⟨n, ?_, ?_⟩
  · have h : (n : ℝ) < M * log X + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  rw [le_div_iff₀ (by norm_num), mul_comm _ (8 : ℝ), ← mul_assoc,
    ← Real.log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_mul (by norm_num) hx0.ne']
  have hn : M * log X ≤ (n : ℝ) := Nat.le_ceil _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn h9.le)
  rw [mul_right_comm, show M * log (9 / 8) = _ from div_mul_cancel₀ _ h9.ne']
  have h1 := le_mul_of_one_le_right (abs_nonneg (log (8 * C))) hl
  have h2 := le_mul_of_one_le_right (show 0 ≤ (k : ℝ) * log 4 by positivity) hl
  linarith [le_abs_self (log (8 * C))]

private theorem nearest_column {σ : ℝ} (hσ : -1 / 2 ≤ σ) (hσ' : σ ≤ 3) :
    ∃ i : Fin 4, |σ - i.val| ≤ 1 / 2 := by
  by_cases h : σ ≤ 1 / 2
  · exact ⟨0, by norm_num [abs_le]; constructor <;> linarith⟩
  by_cases h' : σ ≤ 3 / 2
  · exact ⟨1, by norm_num [abs_le]; constructor <;> linarith⟩
  by_cases h'' : σ ≤ 5 / 2
  · exact ⟨2, by norm_num [abs_le]; constructor <;> linarith⟩
  exact ⟨3, by norm_num [abs_le]; constructor <;> linarith⟩

/-- **A good height.** There is `C > 0` such that for every prime `r`, every nontrivial
character `χ` modulo `r` and every real `U ≥ 2`, some `T ∈ [U, U + 1]` keeps `L(σ ± i T, χ) ≠ 0`
and `|L'/L(σ ± i T, χ)| ≤ C (log (r U)) ^ 2` for `-1/2 ≤ σ ≤ 3`. -/
public theorem exists_good_height : ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) [NeZero r], r.Prime →
    ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ U : ℝ, 2 ≤ U →
      ∃ T : ℝ, U ≤ T ∧ T ≤ U + 1 ∧ ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ 3 →
        χ.LFunction (σ + T * Complex.I) ≠ 0 ∧ χ.LFunction (σ - T * Complex.I) ≠ 0 ∧
        ‖deriv χ.LFunction (σ + T * Complex.I) / χ.LFunction (σ + T * Complex.I)‖ ≤
          C * Real.log (r * U) ^ 2 ∧
        ‖deriv χ.LFunction (σ - T * Complex.I) / χ.LFunction (σ - T * Complex.I)‖ ≤
          C * Real.log (r * U) ^ 2 := by
  classical
  obtain ⟨C, hC, k, hbound⟩ := norm_LFunction_le_left
  obtain ⟨B, hB, hpoly⟩ := poly_envelope hC k
  obtain ⟨H, hH, hdisc⟩ := disc_estimate
  let A := H * B
  have hA : 0 < A := by unfold A; positivity
  refine ⟨(129 + 1024 * A) * A, by positivity, ?_⟩
  intro r _ hr χ hχ U hU
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hX : 4 ≤ (r : ℝ) * U := by nlinarith
  let L := log (r * U)
  have hL : 1 ≤ L := log_ge_one hX
  obtain ⟨n, hn, hn'⟩ := hpoly _ hX
  -- Eight discs, four for each sign, cover the horizontal segments after shrinking by four.
  let y (i : Bool) := if i then U else -U
  let b (i : Fin 4 × Bool) : ℂ := i.1.val + y i.2 * Complex.I
  have hpatch (i : Fin 4 × Bool) : ∃ S : Finset ℝ, (S.card : ℝ) ≤ H * n ∧
      ∀ s : ℂ, dist s (b i) ≤ 17 / 32 → ∀ D : ℝ, 0 ≤ D →
        (∀ t ∈ S, 1 ≤ D * |(|s.im|) - t|) → χ.LFunction s ≠ 0 ∧
          ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ (1 + D) * (H * n) := by
    let w : ℂ := 2 + y i.2 * Complex.I
    refine hdisc χ.LFunction (DirichletCharacter.differentiable_LFunction hχ) (b i) w ?_
      (quarter_le_norm_LFunction χ (by simp [w])) n ?_
    · rw [dist_eq_norm, show w - b i = ((2 - (i.1.val : ℝ) : ℝ) : ℂ) by simp [w, b],
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      have hi : (i.1.val : ℝ) < 4 := by exact_mod_cast i.1.isLt
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.1.val]
    · intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have hre := (Complex.abs_re_le_norm _).trans hz
      have him := (Complex.abs_im_le_norm _).trans hz
      simp only [Complex.sub_re, Complex.sub_im, b, Complex.add_re, Complex.add_im,
        Complex.natCast_re, Complex.natCast_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.ofReal_im, Complex.ofReal_re, neg_zero, add_zero, zero_add] at hre him
      have hy : |y i.2| = U := by unfold y; split <;> simp [abs_of_nonneg (by linarith : 0 ≤ U)]
      have hleft : -5 / 2 ≤ z.re := by
        linarith [(abs_le.mp hre).1, Nat.cast_nonneg (α := ℝ) i.1.val]
      have hright : |z.im| + 2 ≤ 4 * U := by
        linarith [abs_sub_abs_le_abs_sub z.im (y i.2)]
      refine (hbound r hr χ hχ z hleft).trans (le_trans ?_ hn')
      rw [mul_left_comm (4 : ℝ)]
      gcongr
  choose S hcard hsafe using hpatch
  let F := univ.biUnion S
  have hnL : H * n ≤ A * L := by
    rw [show A = H * B by rfl, mul_assoc]
    exact mul_le_mul_of_nonneg_left hn hH.le
  have hF : (F.card : ℝ) ≤ 8 * (A * L) := by
    calc
      _ ≤ ((∑ i, (S i).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ _i : Fin 4 × Bool, A * L := by
        rw [Nat.cast_sum]
        exact sum_le_sum fun i _ => (hcard i).trans hnL
      _ = _ := by simp [nsmul_eq_mul]
  obtain ⟨T, hT, hT', hsep⟩ := avoiding_grid F U
  let D := 128 * (F.card + 1 : ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  have hfinal : (1 + D) * (H * n) ≤ (129 + 1024 * A) * A * L ^ 2 := by
    have h1 : 1 + D ≤ (129 + 1024 * A) * L := by unfold D; linarith
    exact (mul_le_mul h1 hnL (by positivity) (by linarith)).trans_eq (by ring)
  refine ⟨T, hT, by linarith, ?_⟩
  intro σ hσ hσ'
  obtain ⟨i, hi⟩ := nearest_column hσ hσ'
  have hor (sign : Bool) :
      let s : ℂ := σ + (if sign then T else -T : ℝ) * Complex.I
      χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤
        (129 + 1024 * A) * A * L ^ 2 := by
    intro s
    have hs : dist s (b (i, sign)) ≤ 17 / 32 := by
      rw [dist_eq_norm]
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      have hh : |(if sign then T else -T) - y sign| ≤ 1 / 64 := by
        unfold y
        split <;> rw [abs_le] <;> constructor <;> linarith
      simp [s, b]
      linarith
    have him : |s.im| = T := by
      simp only [s, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
        Complex.ofReal_re, zero_add]
      split <;> simp [abs_of_nonneg (by linarith : 0 ≤ T)]
    obtain ⟨hz, hlog⟩ := hsafe (i, sign) s hs D hD (by
      intro t ht
      rw [him]
      exact hsep t (mem_biUnion.mpr ⟨(i, sign), mem_univ _, ht⟩))
    exact ⟨hz, hlog.trans hfinal⟩
  have hp := hor true
  have hm := hor false
  simp only [ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_neg, neg_mul,
    ← sub_eq_add_neg] at hp hm
  exact ⟨hp.1, hm.1, hp.2, hm.2⟩

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
