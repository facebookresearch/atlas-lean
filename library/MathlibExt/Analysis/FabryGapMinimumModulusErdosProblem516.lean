/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import MathlibExt.Analysis.Complex.Wiman.MaximumTermLeModulus
import MathlibExt.Analysis.PDE.LaplaceHarnack

/-!
# Minimum modulus of entire functions with Fabry gaps (Erdős Problem 516)

Erdős Problem 516 (Pólya): if `f(z) = ∑ aₖ z ^ (nₖ)` is entire of finite order with `nₖ / k → ∞`, is
`limsup_{r → ∞} log m(r) / log M(r) = 1`? `fabryGapMinModulusLimsup_holds` proves that it is. The
stronger form recorded on the problem's page, for all `r` outside a set of logarithmic density `0`,
is not formalized.

Source: T. F. Bloom, Erdős Problems, Problem #516, https://www.erdosproblems.com/516 (status PROVED
(LEAN)). UnsolvedMath record UM-30006913 (`EP-516`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Exponents are strictly increasing and coefficients nonzero (so `f` is transcendental and `M(r) →
∞`). Finite order: `|f(z)| ≤ C exp(|z| ^ ρ)`. Since `m(r) ≤ M(r)`, the ratio is at most `1` once
`M(r) > 1`, so the limsup statement is "for every `0 < ε < 1` there are arbitrarily large `r` with
`M(r) ^ (1 - ε) ≤ m(r)`", stated without `log` or `limsup`. Compared with the formal-conjectures
statement `ErdosProblems/516.lean` (equivalent; it uses `limsup` of a `log` ratio; no code
imported).
-/

namespace MathlibExt.Analysis.FabryGapMinimumModulusErdosProblem516Wanted

@[expose] public section

/-- Erdős Problem 516 (Pólya): if `f(z) = ∑ₖ aₖ z ^ nₖ` is entire of finite order, with strictly
increasing exponents `nₖ`, nonzero coefficients and `nₖ / k → ∞`, then
`limsup_{r → ∞} log m(r) / log M(r) = 1`, where `m(r)` and `M(r)` are the minimum and maximum of
`|f|` on `|z| = r`. Unfolded: for every `0 < ε < 1` there are arbitrarily large `r` with
`M(r) ^ (1 - ε) ≤ m(r)`; the ratio is at most `1` once `M(r) > 1`. -/
def fabryGapMinModulusLimsup : Prop :=
  ∀ (f : ℂ → ℂ) (a : ℕ → ℂ) (n : ℕ → ℕ), StrictMono n → (∀ k, a k ≠ 0) →
    Filter.Tendsto (fun k => (n k : ℝ) / k) Filter.atTop Filter.atTop →
    (∀ z, HasSum (fun k => a k * z ^ n k) (f z)) →
    (∃ C ρ : ℝ, ∀ z, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ ρ)) →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ R : ℝ, ∃ r : ℝ, R ≤ r ∧
      ∀ z w : ℂ, ‖z‖ = r → ‖w‖ = r → ‖f w‖ ^ (1 - ε) ≤ ‖f z‖

end

open Filter Finset MeasureTheory Metric
open scoped Topology

/-! ### Sums of few powers on arcs of a circle -/

-- A power sum of `#s` unimodular numbers at the exponent `0` is bounded by its values at `#s`
-- consecutive exponents.
private lemma norm_sum_le_of_window {ι : Type*} (s : Finset ι) {z : ι → ℂ}
    (hz : ∀ i ∈ s, ‖z i‖ = 1) (b : ι → ℂ) (d : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ l, d ≤ l → l < d + #s → ‖∑ i ∈ s, b i * z i ^ l‖ ≤ M) :
    ‖∑ i ∈ s, b i‖ ≤ 5 ^ #s * 2 ^ d * M := by
  classical
  induction s using Finset.induction_on generalizing b d M with
  | empty => simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ d) hM
  | insert j s hj ih =>
    have hzj : ‖z j‖ = 1 := hz j (mem_insert_self j s)
    rw [card_insert_of_notMem hj] at h ⊢
    -- one step of the recurrence removes the term with index `j`
    have hstep (l : ℕ) : ∑ i ∈ s, b i * (z i - z j) * z i ^ l =
        ∑ i ∈ insert j s, b i * z i ^ (l + 1) - z j * ∑ i ∈ insert j s, b i * z i ^ l := by
      have : ∑ i ∈ s, b i * (z i - z j) * z i ^ l =
          ∑ i ∈ s, b i * z i ^ (l + 1) - ∑ i ∈ s, z j * (b i * z i ^ l) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [this, sum_insert hj, sum_insert hj, mul_add, mul_sum]
      ring
    have hback : ∀ e ≤ d, ‖∑ i ∈ insert j s, b i * z i ^ (d - e)‖ ≤ 5 ^ (#s + 1) * 2 ^ e * M := by
      intro e
      induction e with
      | zero =>
        intro _
        refine (h d le_rfl (by omega)).trans ?_
        simpa using le_mul_of_one_le_left hM (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5))
      | succ e he =>
        intro hed
        have h₁ : ‖∑ i ∈ s, b i * (z i - z j) * z i ^ (d - (e + 1))‖ ≤
            5 ^ #s * 2 ^ (e + 1) * (2 * M) := by
          refine ih (fun i hi => hz i (mem_insert_of_mem hi)) _ (e + 1) (by positivity)
            fun l hl hl' => ?_
          have : ∑ i ∈ s, b i * (z i - z j) * z i ^ (d - (e + 1)) * z i ^ l =
              ∑ i ∈ s, b i * (z i - z j) * z i ^ (d - (e + 1) + l) :=
            sum_congr rfl fun i _ => by ring
          rw [this, hstep]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, hzj, one_mul, two_mul]
          exact add_le_add (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
        have h₂ := hstep (d - (e + 1))
        rw [show d - (e + 1) + 1 = d - e by omega] at h₂
        calc ‖∑ i ∈ insert j s, b i * z i ^ (d - (e + 1))‖
            = ‖z j * ∑ i ∈ insert j s, b i * z i ^ (d - (e + 1))‖ := by
              rw [norm_mul, hzj, one_mul]
          _ = ‖∑ i ∈ insert j s, b i * z i ^ (d - e) -
                ∑ i ∈ s, b i * (z i - z j) * z i ^ (d - (e + 1))‖ := by rw [h₂, sub_sub_cancel]
          _ ≤ 5 ^ (#s + 1) * 2 ^ e * M + 5 ^ #s * 2 ^ (e + 1) * (2 * M) :=
              (norm_sub_le _ _).trans (add_le_add (he (by omega)) h₁)
          _ ≤ 5 ^ (#s + 1) * 2 ^ (e + 1) * M := by
              have : 0 ≤ 5 ^ #s * 2 ^ e * M := by positivity
              rw [pow_succ, pow_succ]
              nlinarith
    simpa using hback d le_rfl

-- A polynomial with `N` terms is not much smaller at some point of each of `T` arcs of a circle
-- than at a given point of that circle.
private lemma exists_large_points {N T : ℕ} (hN : 0 < N) (hT : 0 < T) (a : ℕ → ℂ) (n : ℕ → ℕ)
    (w : ℂ) : ∃ Z : Fin T → ℂ,
      (∀ i, ‖Z i‖ = ‖w‖ ∧ ‖∑ k ∈ range N, a k * w ^ n k‖ ≤
        (5 * 2 ^ T) ^ N * ‖∑ k ∈ range N, a k * Z i ^ n k‖) ∧
      ∀ z, ‖z‖ = ‖w‖ → ∃ i, ‖z - Z i‖ ≤ 7 * ‖w‖ / T := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let h : ℝ := 2 * Real.pi / (T * N)
  let u (l : ℕ) : ℂ := Circle.exp (h * l)
  have hu (l : ℕ) : ‖u l‖ = 1 := Circle.norm_coe _
  let p (z : ℂ) : ℂ := ∑ k ∈ range N, a k * z ^ n k
  -- the arc with index `i` consists of the angles `h * l` with `i * N ≤ l < i * N + N`
  have hw (i : Fin T) : ∃ l ∈ Ico (i * N : ℕ) (i * N + N), ∀ l' ∈ Ico (i * N : ℕ) (i * N + N),
      ‖p (w * u l')‖ ≤ ‖p (w * u l)‖ :=
    exists_max_image _ _ (nonempty_Ico.mpr (by omega))
  choose l hl hmax using hw
  refine ⟨fun i => w * u (l i), fun i => ⟨by simp [hu], ?_⟩, fun z hz => ?_⟩
  · have key := norm_sum_le_of_window (range N) (z := fun k => u 1 ^ n k)
      (fun k _ => by simp [hu]) (fun k => a k * w ^ n k) (i * N) (norm_nonneg (p (w * u (l i))))
      (fun l' h₁ h₂ => by
        rw [card_range] at h₂
        refine le_of_eq_of_le (congrArg norm (sum_congr rfl fun k _ => ?_))
          (hmax i l' (mem_Ico.mpr ⟨h₁, h₂⟩))
        have : u l' = u 1 ^ l' := by
          simp only [u, Circle.coe_exp, ← Complex.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [this]
        ring)
    rw [card_range] at key
    refine key.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [mul_pow, ← pow_mul]
    gcongr
    · norm_num
    · exact i.2.le
  · rcases eq_or_ne w 0 with rfl | hw0
    · exact ⟨⟨0, hT⟩, by simp_all⟩
    -- write `z = w * exp (θ * I)` with `0 ≤ θ < 2 * π`
    obtain ⟨t, ht⟩ := (Complex.norm_eq_one_iff (z / w)).mp
      (by rw [norm_div, hz, div_self (norm_ne_zero_iff.mpr hw0)])
    obtain ⟨θ, ⟨hθ₀, hθ₁⟩, hθ⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos t
    have hzθ : z = w * Circle.exp θ := by
      rw [← hθ, Circle.coe_exp, ht, mul_div_cancel₀ _ hw0]
    have hπ := Real.two_pi_pos
    have hlt : θ * T / (2 * Real.pi) < T := by
      rw [div_lt_iff₀ hπ]
      nlinarith
    refine ⟨⟨_, (Nat.floor_lt (by positivity)).mpr hlt⟩, ?_⟩
    generalize hj : (⟨_, (Nat.floor_lt (by positivity)).mpr hlt⟩ : Fin T) = j
    have hj₁ : (j : ℝ) ≤ θ * T / (2 * Real.pi) := by
      rw [← hj]
      exact Nat.floor_le (by positivity)
    have hj₂ : θ * T / (2 * Real.pi) < j + 1 := by
      rw [← hj]
      exact Nat.lt_floor_add_one _
    rw [le_div_iff₀ hπ] at hj₁
    rw [div_lt_iff₀ hπ] at hj₂
    have hl₁ : (j * N : ℝ) ≤ l j := by exact_mod_cast (mem_Ico.mp (hl j)).1
    have hl₂ : (l j : ℝ) ≤ (j + 1) * N := by
      rw [add_one_mul]
      exact_mod_cast (mem_Ico.mp (hl j)).2.le
    have hθj : |θ - h * l j| ≤ 2 * Real.pi / T := by
      have h₁ : h * l j ≤ (j + 1) * (2 * Real.pi) / T := by
        calc h * l j ≤ h * ((j + 1) * N) := by gcongr
          _ = _ := by simp only [h]; field_simp
      have h₂ : j * (2 * Real.pi) / T ≤ h * l j := by
        calc j * (2 * Real.pi) / T = h * (j * N) := by simp only [h]; field_simp
          _ ≤ _ := by gcongr
      have h₃ : θ ≤ (j + 1) * (2 * Real.pi) / T := by rw [le_div_iff₀ hT']; exact hj₂.le
      have h₄ : j * (2 * Real.pi) / T ≤ θ := by rwa [div_le_iff₀ hT']
      have h₅ : (j + 1) * (2 * Real.pi) / T = j * (2 * Real.pi) / T + 2 * Real.pi / T := by ring
      rw [abs_le]
      constructor <;> linarith
    calc ‖z - w * u (l j)‖ = ‖w‖ * ‖(Circle.exp θ : ℂ) - Circle.exp (h * l j)‖ := by
          rw [hzθ, ← mul_sub, norm_mul]
      _ ≤ ‖w‖ * |θ - h * l j| := by
          gcongr
          rw [show θ = h * l j + (θ - h * l j) by ring, Circle.exp_add, Circle.coe_mul,
            ← mul_sub_one, norm_mul, Circle.norm_coe, one_mul, Circle.coe_exp, mul_comm,
            add_sub_cancel_left]
          exact Real.norm_exp_I_mul_ofReal_sub_one_le
      _ ≤ ‖w‖ * (7 / T) := by
          gcongr
          refine hθj.trans ?_
          gcongr
          linarith [Real.pi_lt_d2]
      _ = 7 * ‖w‖ / T := by ring

/-! ### Lower bounds near a point where the modulus is large -/

private lemma exp_le_norm_of_ne_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g) {c : ℂ} {s : ℝ}
    (hs : 0 < s) (hg0 : ∀ z ∈ ball c s, g z ≠ 0) {A B : ℝ}
    (hB : ∀ z ∈ ball c s, ‖g z‖ ≤ Real.exp B) (hc : Real.exp (B - A) ≤ ‖g c‖) {z : ℂ}
    (hz : ‖z - c‖ ≤ 3 * s / 8) : Real.exp (B - 4 * A) ≤ ‖g z‖ := by
  have hz' : z ∈ ball c s := mem_ball_iff_norm.mpr (by linarith)
  have hharm : InnerProductSpace.HarmonicOnNhd (fun z => B - Real.log ‖g z‖) (ball c s) :=
    (InnerProductSpace.harmonicOnNhd_const B).sub fun w hw =>
      (hg.analyticAt w).harmonicAt_log_norm (hg0 w hw)
  have key := PDE.LaplaceMeanValueWanted.harmonic_le_mul_of_closedBall_subset
    isOpen_ball hharm (fun w hw => sub_nonneg.mpr ((Real.log_le_iff_le_exp
      (norm_pos_iff.mpr (hg0 w hw))).mpr (hB w hw))) (x := z) (y := c) (r := 3 * s / 8)
      (R := 3 * s / 4) (by positivity) (by positivity)
      (closedBall_subset_closedBall' (by rw [dist_eq_norm]; linarith))
      (closedBall_subset_ball (by linarith))
  have hratio : volume.real (closedBall (0 : ℂ) (3 * s / 4)) /
      volume.real (closedBall (0 : ℂ) (3 * s / 8)) = 4 := by
    simp only [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow]
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have : (0 : ℝ) < (NNReal.pi : ENNReal).toReal := by simpa using Real.pi_pos
    field_simp
    norm_num
  rw [hratio] at key
  have h₁ : B - A ≤ Real.log ‖g c‖ :=
    (Real.le_log_iff_exp_le (norm_pos_iff.mpr (hg0 c (mem_ball_self hs)))).mpr hc
  rw [← Real.le_log_iff_exp_le (norm_pos_iff.mpr (hg0 z hz'))]
  linarith

-- If `|g| ≤ exp B` on a disc and `|g| ≥ exp (B - A)` at its centre, then near the centre `|g|` is
-- at least `exp (B - 4 * A)` times the product of the relative distances to at most `A / log 2`
-- points.
private lemma exists_local_lower_bound {g : ℂ → ℂ} (hg : Differentiable ℂ g) {c : ℂ} {s : ℝ}
    (hs : 0 < s) {A B : ℝ} (hB : ∀ z, ‖z - c‖ ≤ 3 * s → ‖g z‖ ≤ Real.exp B)
    (hc : Real.exp (B - A) ≤ ‖g c‖) :
    ∃ (m : ℕ) (ζ : Fin m → ℂ), m * Real.log 2 ≤ A ∧
      ∀ z, ‖z - c‖ ≤ 3 * s / 8 →
        Real.exp (B - 4 * A) * ∏ j, (‖z - ζ j‖ / (2 * s)) ≤ ‖g z‖ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨N, hA⟩ : ∃ N : ℕ, A < N * Real.log 2 :=
    (exists_nat_gt (A / Real.log 2)).imp fun N => (div_lt_iff₀ hlog2).mp
  induction N generalizing g A with
  | zero =>
    have := Real.exp_le_exp.mp (hc.trans (hB c (by rw [sub_self, norm_zero]; positivity)))
    rw [Nat.cast_zero, zero_mul] at hA
    linarith
  | succ N ih =>
    by_cases hg0 : ∀ z ∈ ball c s, g z ≠ 0
    · have := Real.exp_le_exp.mp (hc.trans (hB c (by rw [sub_self, norm_zero]; positivity)))
      refine ⟨0, Fin.elim0, by rw [Nat.cast_zero, zero_mul]; linarith, fun z hz => ?_⟩
      simpa using exp_le_norm_of_ne_zero hg hs hg0
        (fun w hw => hB w (by have := mem_ball_iff_norm.mp hw; linarith)) hc hz
    · push Not at hg0
      obtain ⟨ζ₀, hζ₀, hgζ⟩ := hg0
      rw [mem_ball_iff_norm] at hζ₀
      -- divide out the zero `ζ₀`
      let g₁ (z : ℂ) : ℂ := 2 * s * dslope g ζ₀ z
      have hg₁ : Differentiable ℂ g₁ :=
        (differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
          hg.differentiableOn)).const_mul _
      have hgg (z : ℂ) : ‖g z‖ = ‖z - ζ₀‖ / (2 * s) * ‖g₁ z‖ := by
        rw [← sub_smul_dslope_of_zero hgζ z, norm_smul, norm_mul, norm_mul, Complex.norm_two,
          Complex.norm_of_nonneg hs.le]
        field_simp
      have hB₁ : ∀ z, ‖z - c‖ ≤ 3 * s → ‖g₁ z‖ ≤ Real.exp B := by
        intro z hz
        refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball c (3 * s)) isBounded_ball
          hg₁.diffContOnCl (fun w hw => ?_)
          (by rwa [closure_ball c (by positivity), mem_closedBall_iff_norm])
        rw [frontier_ball c (by positivity), mem_sphere_iff_norm] at hw
        refine le_trans ?_ (hB w hw.le)
        rw [hgg]
        refine le_mul_of_one_le_left (norm_nonneg _) ((one_le_div (by positivity)).mpr ?_)
        have := norm_sub_le_norm_sub_add_norm_sub w ζ₀ c
        linarith
      have hc₁ : Real.exp (B - (A - Real.log 2)) ≤ ‖g₁ c‖ := by
        have h₁ : ‖c - ζ₀‖ / (2 * s) ≤ 1 / 2 := by
          rw [norm_sub_rev, div_le_div_iff₀ (by positivity) two_pos]
          linarith
        have h₂ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg (g₁ c))
        rw [← hgg] at h₂
        rw [show B - (A - Real.log 2) = B - A + Real.log 2 by ring, Real.exp_add,
          Real.exp_log two_pos]
        linarith
      obtain ⟨m, ζ, hm, hζ⟩ := ih hg₁ hB₁ hc₁ (by push_cast at hA; linarith)
      refine ⟨m + 1, Fin.cons ζ₀ ζ, by push_cast; linarith, fun z hz => ?_⟩
      rw [Fin.prod_univ_succ, hgg]
      simp only [Fin.cons_zero, Fin.cons_succ]
      calc Real.exp (B - 4 * A) * (‖z - ζ₀‖ / (2 * s) * ∏ j, (‖z - ζ j‖ / (2 * s)))
          = ‖z - ζ₀‖ / (2 * s) * (Real.exp (B - 4 * A) * ∏ j, (‖z - ζ j‖ / (2 * s))) := by ring
        _ ≤ ‖z - ζ₀‖ / (2 * s) *
            (Real.exp (B - 4 * (A - Real.log 2)) * ∏ j, (‖z - ζ j‖ / (2 * s))) := by
          have := prod_nonneg fun j (_ : j ∈ univ) =>
            (by positivity : 0 ≤ ‖z - ζ j‖ / (2 * s))
          gcongr
          exact sub_le_self A (Real.log_nonneg one_le_two)
        _ ≤ _ := by
          gcongr
          exact hζ z hz

/-! ### Choice of a radius far from finitely many given ones -/

-- `t ^ (-1 / 2)` vanishes for `t < 0`, so one of the two summands is `|x - y| ^ (-1 / 2)` and the
-- other is zero.
private noncomputable def bump (y x : ℝ) : ℝ := (x - y) ^ (-1 / 2 : ℝ) + (y - x) ^ (-1 / 2 : ℝ)

private lemma bump_eq {x y : ℝ} (h : x ≠ y) : bump y x = (√|x - y|)⁻¹ := by
  have aux {t : ℝ} (ht : 0 < t) : t ^ (-1 / 2 : ℝ) + (-t) ^ (-1 / 2 : ℝ) = (√|t|)⁻¹ := by
    rw [Real.rpow_def_of_neg (neg_lt_zero.mpr ht), show (-1 / 2 : ℝ) * Real.pi = -(Real.pi / 2) by
      ring, Real.cos_neg, Real.cos_pi_div_two, mul_zero, add_zero, abs_of_pos ht,
      Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le]
    norm_num
  rcases h.lt_or_gt with h | h
  · have := aux (sub_pos.mpr h)
    rwa [neg_sub, add_comm, abs_sub_comm] at this
  · simpa [bump] using aux (sub_pos.mpr h)

private lemma intervalIntegrable_bump_parts (y a b : ℝ) :
    IntervalIntegrable (fun x => (x - y) ^ (-1 / 2 : ℝ)) volume a b ∧
      IntervalIntegrable (fun x => (y - x) ^ (-1 / 2 : ℝ)) volume a b := by
  have h (a b : ℝ) := intervalIntegral.intervalIntegrable_rpow' (a := a) (b := b)
    (show (-1 : ℝ) < -1 / 2 by norm_num)
  exact ⟨by simpa using (h (a - y) (b - y)).comp_sub_right y,
    by simpa using (h (y - a) (y - b)).comp_sub_left y⟩

private lemma integral_bump_le (y r : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∫ x in r..r + ℓ, bump y x ≤ 4 * √ℓ := by
  have key (u : ℝ) : ∫ t in u..u + ℓ, t ^ (-1 / 2 : ℝ) ≤ 2 * √ℓ := by
    rw [integral_rpow (Or.inl (by norm_num)), show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have : √(u + ℓ) ≤ √u + √ℓ := by
      have hu : u ≤ √u ^ 2 := (le_total 0 u).elim (fun h => (Real.sq_sqrt h).ge)
        fun h => h.trans (sq_nonneg _)
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hℓ, mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg ℓ)]
    linarith
  obtain ⟨h₁, h₂⟩ := intervalIntegrable_bump_parts y r (r + ℓ)
  simp only [bump]
  rw [intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_comp_sub_right (fun t => t ^ (-1 / 2 : ℝ)) y,
    intervalIntegral.integral_comp_sub_left (fun t => t ^ (-1 / 2 : ℝ)) y]
  have k₁ := key (r - y)
  have k₂ := key (y - (r + ℓ))
  rw [show r - y + ℓ = r + ℓ - y by ring] at k₁
  rw [show y - (r + ℓ) + ℓ = y - r by ring] at k₂
  linarith

-- Given `T` families of at most `μ` real numbers each, some `x` in a given interval makes the
-- product of the relative distances to every family at least `(16 * T) ^ (-2 * μ)`.
private lemma exists_radius {T : ℕ} (hT : 0 < T) {m : Fin T → ℕ} (y : ∀ i, Fin (m i) → ℝ)
    {μ : ℝ} (hμ : ∀ i, (m i : ℝ) ≤ μ) (r : ℝ) {ℓ D : ℝ} (hℓ : 0 < ℓ) (hD : 0 < D)
    (hDℓ : D ≤ 16 * ℓ) :
    ∃ x ∈ Set.Icc r (r + ℓ), ∀ i, Real.exp (-(2 * μ * Real.log (16 * T))) ≤
      ∏ j, (|x - y i j| / D) := by
  have hT' : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  let S (x : ℝ) : ℝ := ∑ i, ∑ j, √D * bump (y i j) x
  have hint (i : Fin T) (j : Fin (m i)) :
      IntegrableOn (fun x => √D * bump (y i j) x) (Set.Ioc r (r + ℓ)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      ((intervalIntegrable_bump_parts (y i j) r (r + ℓ)).1.add
        (intervalIntegrable_bump_parts (y i j) r (r + ℓ)).2)).const_mul _
  have hS : IntegrableOn S (Set.Ioc r (r + ℓ)) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j
  have hSle : ∫ x in Set.Ioc r (r + ℓ), S x ≤ ℓ * (16 * T * μ) := by
    have h₁ (i : Fin T) (j : Fin (m i)) :
        ∫ x in Set.Ioc r (r + ℓ), √D * bump (y i j) x ≤ 16 * ℓ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith)]
      have h₂ : √D ≤ 4 * √ℓ := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt hℓ.le]
        linarith
      calc √D * ∫ x in r..r + ℓ, bump (y i j) x ≤ √D * (4 * √ℓ) := by
            gcongr
            exact integral_bump_le _ _ hℓ.le
        _ ≤ 4 * √ℓ * (4 * √ℓ) := by gcongr
        _ = 16 * ℓ := by nlinarith [Real.mul_self_sqrt hℓ.le]
    calc ∫ x in Set.Ioc r (r + ℓ), S x
        = ∑ i, ∑ j, ∫ x in Set.Ioc r (r + ℓ), √D * bump (y i j) x := by
          rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
          exact sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hint i j
      _ ≤ ∑ i : Fin T, ∑ _j : Fin (m i), 16 * ℓ :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => h₁ i j
      _ ≤ ∑ _i : Fin T, μ * (16 * ℓ) := by
          refine sum_le_sum fun i _ => ?_
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr
          exact hμ i
      _ = ℓ * (16 * T * μ) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- choose `x` with `S x` at most its mean, off the finitely many points `y i j`
  have hvol : (volume.restrict (Set.Ioc r (r + ℓ))) Set.univ = ENNReal.ofReal ℓ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, add_sub_cancel_left]
  obtain ⟨x, hxN, hx⟩ := exists_notMem_null_le_average (μ := volume.restrict (Set.Ioc r (r + ℓ)))
    (N := (Set.Ioc r (r + ℓ))ᶜ ∪ ⋃ i, Set.range (y i)) (f := S)
    (by rw [Ne, ← Measure.measure_univ_eq_zero, hvol]; simpa using hℓ) hS
    (measure_union_null (by simp [Measure.restrict_apply measurableSet_Ioc.compl])
      ((Set.finite_iUnion fun i => Set.finite_range (y i)).measure_zero _))
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_range, not_or, not_not,
    not_exists] at hxN
  obtain ⟨hxI, hxy⟩ := hxN
  have hSx : S x ≤ 16 * T * μ := by
    refine hx.trans ?_
    rw [average_eq, Measure.real, hvol, ENNReal.toReal_ofReal hℓ.le, smul_eq_mul,
      inv_mul_le_iff₀ hℓ]
    exact hSle
  refine ⟨x, ⟨hxI.1.le, hxI.2⟩, fun i => ?_⟩
  have hpos (i : Fin T) (j : Fin (m i)) : 0 < |x - y i j| :=
    abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (hxy i j)))
  have hterm (i : Fin T) (j : Fin (m i)) : √D * bump (y i j) x = √(D / |x - y i j|) := by
    rw [bump_eq (Ne.symm (hxy i j)), Real.sqrt_div hD.le, div_eq_mul_inv]
  have hSi : ∑ j, √(D / |x - y i j|) ≤ 16 * T * μ := by
    refine le_trans ?_ hSx
    simp only [S, hterm]
    exact single_le_sum (f := fun i => ∑ j, √(D / |x - y i j|))
      (fun i _ => sum_nonneg fun j _ => Real.sqrt_nonneg _) (mem_univ i)
  have hlog1 : 1 ≤ Real.log (16 * T) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hfac (j : Fin (m i)) :
      Real.exp (-2 * (√(D / |x - y i j|) / (16 * T) + (Real.log (16 * T) - 1))) ≤
        |x - y i j| / D := by
    have hψ : 0 < D / |x - y i j| := div_pos hD (hpos i j)
    rw [← Real.le_log_iff_exp_le (div_pos (hpos i j) hD), ← inv_div D, Real.log_inv]
    have h₁ := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr hψ)
      (by positivity : (0 : ℝ) < 16 * T))
    rw [Real.log_div (Real.sqrt_pos.mpr hψ).ne' (by positivity), Real.log_sqrt hψ.le] at h₁
    linarith
  refine le_trans ?_ (prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j _ => hfac j)
  rw [← Real.exp_sum, Real.exp_le_exp, ← mul_sum, sum_add_distrib, ← sum_div, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h₁ : (∑ j, √(D / |x - y i j|)) / (16 * T) ≤ μ := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h₂ : (m i : ℝ) * (Real.log (16 * T) - 1) ≤ μ * (Real.log (16 * T) - 1) :=
    mul_le_mul_of_nonneg_right (hμ i) (by linarith)
  linarith

-- If `|f| ≤ exp B` on the disc of radius `(1 + 1 / Q) * r` and `|f| ≥ exp (B - A)` at `T` points
-- that are dense enough in the circle of radius `r`, then `|f|` is large on a circle of slightly
-- larger radius.
private lemma exists_circle_lower_bound {f : ℂ → ℂ} (hd : Differentiable ℂ f) {Q T : ℕ}
    (hQ : 0 < Q) (hT : 0 < T) {r A B : ℝ} (hr : 0 < r)
    (hB : ∀ z, ‖z‖ ≤ (1 + 1 / Q) * r → ‖f z‖ ≤ Real.exp B) {Z : Fin T → ℂ}
    (hZ : ∀ i, ‖Z i‖ = r ∧ Real.exp (B - A) ≤ ‖f (Z i)‖)
    (hcover : ∀ z, ‖z‖ = r → ∃ i, ‖z - Z i‖ ≤ r / (16 * Q)) :
    ∃ r' ∈ Set.Icc r ((1 + 1 / Q) * r), ∀ z, ‖z‖ = r' →
      Real.exp (B - A * (4 + 2 * Real.log (16 * T) / Real.log 2)) ≤ ‖f z‖ := by
  have hQ1 : (1 : ℝ) ≤ Q := Nat.one_le_cast.mpr hQ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hQr : (1 + 1 / Q) * r = r + r / Q := by ring
  let s : ℝ := r / (3 * Q)
  have hs : 0 < s := by positivity
  have h3s : 3 * s = r / Q := by simp only [s]; field_simp
  choose m ζ hm hζ using fun i => exists_local_lower_bound hd hs
    (fun z hz => hB z (by linarith [norm_le_norm_sub_add z (Z i), (hZ i).1])) (hZ i).2
  obtain ⟨r', ⟨hr'₁, hr'₂⟩, hr'⟩ := exists_radius hT (fun i j => ‖ζ i j‖) (μ := A / Real.log 2)
    (fun i => by rw [le_div_iff₀ hlog2]; exact hm i) r (ℓ := r / (16 * Q)) (D := 2 * s)
    (by positivity) (by positivity)
    (by
      have : 16 * (r / (16 * Q)) = 3 * s := by rw [h3s]; field_simp
      linarith)
  have h16 : r / (16 * Q) = 3 * s / 16 := by rw [h3s]; field_simp
  refine ⟨r', ⟨hr'₁, by linarith⟩, fun z hz => ?_⟩
  have hr'0 : 0 < r' := hr.trans_le hr'₁
  obtain ⟨i, hi⟩ := hcover ((r / r' : ℝ) * z) (by
    rw [norm_mul, hz, Complex.norm_of_nonneg (by positivity)]
    field_simp)
  have hzi : ‖z - Z i‖ ≤ 3 * s / 8 := by
    have h₁ : ‖z - (r / r' : ℝ) * z‖ = r' - r := by
      rw [← one_sub_mul, norm_mul, hz, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hr'0).mpr hr'₁))]
      field_simp
    linarith [norm_sub_le_norm_sub_add_norm_sub z ((r / r' : ℝ) * z) (Z i)]
  have h₁ : ∏ j, (|r' - ‖ζ i j‖| / (2 * s)) ≤ ∏ j, (‖z - ζ i j‖ / (2 * s)) := by
    refine prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
    gcongr
    rw [← hz]
    exact abs_norm_sub_norm_le z (ζ i j)
  refine le_trans ?_ (hζ i z hzi)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hr' i).trans h₁) (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  exact le_of_eq (by ring)

/-! ### Gap series -/

-- A function of growth `O(r ^ p)` cannot grow by the factor `q ^ (p + 1)` over every `[r, q * r]`.
private lemma exists_growth_le {L : ℝ → ℝ} (hL : Tendsto L atTop atTop) {C : ℝ} {p : ℕ}
    (hC : ∀ r, 1 ≤ r → L r ≤ C + r ^ p) {q : ℝ} (hq : 1 < q) (R : ℝ) :
    ∃ r, R ≤ r ∧ L (q * r) ≤ q ^ (p + 1) * L r := by
  by_contra! h
  obtain ⟨r, hr₁, hrR, hr1⟩ := ((hL.eventually_ge_atTop 1).and
    ((eventually_ge_atTop R).and (eventually_ge_atTop 1))).exists
  have hq0 : 0 < q := zero_lt_one.trans hq
  have key (j : ℕ) : (q ^ (p + 1)) ^ j ≤ L (q ^ j * r) := by
    induction j with
    | zero => simpa using hr₁
    | succ j ih =>
      have h₁ := h (q ^ j * r) (hrR.trans (le_mul_of_one_le_left (by linarith)
        (one_le_pow₀ hq.le)))
      rw [← mul_assoc, ← pow_succ'] at h₁
      refine le_trans ?_ h₁.le
      rw [pow_succ']
      gcongr
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop
    (|C| + r ^ p)).exists
  have h₁ := (key j).trans (hC _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq.le) hr1))
  have h₂ : (1 : ℝ) ≤ (q ^ j) ^ p := one_le_pow₀ (one_le_pow₀ hq.le)
  have h₃ : C ≤ |C| * (q ^ j) ^ p :=
    (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C) h₂)
  have h₄ := mul_lt_mul_of_pos_right hj (by positivity : 0 < (q ^ j) ^ p)
  have h₅ : (q ^ (p + 1)) ^ j = q ^ j * (q ^ j) ^ p := by ring
  rw [mul_pow, h₅] at h₁
  linarith

private lemma differentiable_and_coeff {f : ℂ → ℂ} {a : ℕ → ℂ} {n : ℕ → ℕ} (hn : StrictMono n)
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) :
    Differentiable ℂ f ∧ ∀ k, Complex.wimanTaylorCoefficient f (n k) = a k := by
  let b : ℕ → ℂ := Function.extend n a 0
  have hb (z : ℂ) : HasSum (fun m => b m * z ^ m) (f z) := by
    refine (hn.injective.hasSum_iff fun m hm => ?_).mp ?_
    · simp [b, Function.extend_apply' _ _ _ (by simpa using hm)]
    · simpa [Function.comp_def, b, hn.injective.extend_apply] using hf z
  have hp : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ b) 0 ⊤ := by
    refine ⟨(FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => ?_).ge, by simp,
      fun {y} _ => by simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using hb y⟩
    simpa [FormalMultilinearSeries.ofScalars_norm] using (hb r).summable.norm
  have hd : Differentiable ℂ f := fun z => (hp.analyticAt_of_mem (by simp)).differentiableAt
  refine ⟨hd, fun k => ?_⟩
  have h := hp.hasFPowerSeriesAt.eq_formalMultilinearSeries (hd.analyticAt 0).hasFPowerSeriesAt
  have := congrFun (FormalMultilinearSeries.ofScalars_series_injective (𝕜 := ℂ) (E := ℂ) h) (n k)
  rw [Complex.wimanTaylorCoefficient, ← this]
  exact hn.injective.extend_apply _ _ _

private lemma norm_sub_sum_le {f : ℂ → ℂ} {a : ℕ → ℂ} {n : ℕ → ℕ} (hn : StrictMono n)
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) {M q : ℝ} (hq : 1 < q) {z : ℂ}
    (hM : ∀ k, ‖a k‖ * (q * ‖z‖) ^ n k ≤ M) (N : ℕ) :
    ‖f z - ∑ k ∈ range N, a k * z ^ n k‖ ≤ M * (q⁻¹ ^ n N / (1 - q⁻¹)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hM0 : 0 ≤ M := (by positivity : 0 ≤ ‖a 0‖ * (q * ‖z‖) ^ n 0).trans (hM 0)
  have hgeom := (hasSum_geometric_of_lt_one (inv_pos.mpr hq0).le
    (inv_lt_one_of_one_lt₀ hq)).mul_left (M * q⁻¹ ^ n N)
  rw [mul_div_assoc', div_eq_mul_inv]
  refine ((hasSum_nat_add_iff' N).mpr (hf z)).norm_le_of_bounded hgeom fun k => ?_
  calc ‖a (k + N) * z ^ n (k + N)‖
      = ‖a (k + N)‖ * (q * ‖z‖) ^ n (k + N) * q⁻¹ ^ n (k + N) := by
        rw [norm_mul, norm_pow, mul_assoc, ← mul_pow]
        congr 2
        field_simp
    _ ≤ M * q⁻¹ ^ (n N + k) := by
        have h₁ : q⁻¹ ^ n (k + N) ≤ q⁻¹ ^ (n N + k) :=
          pow_le_pow_of_le_one (inv_pos.mpr hq0).le (inv_le_one_of_one_le₀ hq.le)
            (by rw [add_comm]; exact hn.add_le_nat k N)
        exact mul_le_mul (hM _) h₁ (by positivity) hM0
    _ = M * q⁻¹ ^ n N * q⁻¹ ^ k := by rw [pow_add, mul_assoc]

-- With Fabry gaps, `o(B)` terms suffice to make the tail bound of `norm_sub_sum_le` with
-- `M = exp B` at most one.
private lemma eventually_exists_terms {n : ℕ → ℕ}
    (hgap : Tendsto (fun k => (n k : ℝ) / k) atTop atTop) {q κ : ℝ} (hq : 1 < q) (hκ : 0 < κ) :
    ∀ᶠ B in atTop, ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ κ * B ∧
      Real.exp B * (q⁻¹ ^ n N / (1 - q⁻¹)) ≤ 1 := by
  have hl : 0 < Real.log q := Real.log_pos hq
  have hq' : 0 < 1 - q⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  have hN : Tendsto (fun B : ℝ => ⌊κ * B⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hκ)
  filter_upwards [(hgap.comp hN).eventually_ge_atTop (4 / (κ * Real.log q)),
    hN.eventually_gt_atTop 0, eventually_ge_atTop (2 / κ), eventually_ge_atTop 0,
    eventually_ge_atTop (-Real.log (1 - q⁻¹))] with B h₁ h₂ h₃ h₄ h₅
  refine ⟨⌊κ * B⌋₊, h₂, Nat.floor_le (by positivity), ?_⟩
  simp only [Function.comp_apply] at h₁
  have hN0 : (0 : ℝ) < ⌊κ * B⌋₊ := Nat.cast_pos.mpr h₂
  have h₆ : κ * B / 2 ≤ ⌊κ * B⌋₊ := by
    have := Nat.lt_floor_add_one (κ * B)
    rw [div_le_iff₀ hκ] at h₃
    linarith
  have h₇ : 2 * B ≤ n ⌊κ * B⌋₊ * Real.log q := by
    rw [le_div_iff₀ hN0] at h₁
    calc 2 * B = 4 / (κ * Real.log q) * (κ * B / 2) * Real.log q := by field_simp; ring
      _ ≤ 4 / (κ * Real.log q) * ⌊κ * B⌋₊ * Real.log q := by gcongr
      _ ≤ _ := by gcongr
  rw [inv_pow, ← Real.exp_log (zero_lt_one.trans hq), ← Real.exp_nat_mul, ← Real.exp_neg,
    ← mul_div_assoc, ← Real.exp_add, Real.exp_log (zero_lt_one.trans hq), div_le_one hq',
    ← Real.le_log_iff_exp_le hq']
  linarith

private lemma exp_le_mul_exp_sub_one {y B : ℝ} (hy : 0 < y) (hy' : y ≤ 1 / 8) (hB : 4 / y ≤ B) :
    Real.exp ((1 - 2 * y) * B) ≤
      (Real.exp ((1 - y) * B) - 1) * Real.exp (-(y * B / 2)) - 1 := by
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ 4 / y).trans hB
  rw [div_le_iff₀ hy] at hB
  have h₁ : 3 ≤ Real.exp (y * B / 2) := by
    have := Real.add_one_le_exp (y * B / 2)
    linarith
  have h₂ : 1 ≤ Real.exp ((1 - 2 * y) * B) := Real.one_le_exp (mul_nonneg (by linarith) hB0)
  have h₃ : Real.exp (-(y * B / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h₄ : Real.exp ((1 - y) * B) * Real.exp (-(y * B / 2)) =
      Real.exp ((1 - 2 * y) * B) * Real.exp (y * B / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [sub_one_mul, h₄]
  nlinarith

-- On arbitrarily large circles, a gap series of finite order is almost as large as on a slightly
-- larger disc at some point of each of `T` arcs.
private lemma exists_large_on_circle {f : ℂ → ℂ} {a : ℕ → ℂ} {n : ℕ → ℕ} (hn : StrictMono n)
    (ha : ∀ k, a k ≠ 0) (hgap : Tendsto (fun k => (n k : ℝ) / k) atTop atTop)
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) {C : ℝ} {p : ℕ}
    (hC : ∀ z, 1 ≤ ‖z‖ → ‖f z‖ ≤ C * Real.exp (‖z‖ ^ p)) {Q T : ℕ} (hQ : 0 < Q) (hT : 0 < T)
    (hy8 : (p + 1 : ℝ) / Q ≤ 1 / 8) (R : ℝ) :
    ∃ r B : ℝ, R ≤ r ∧ 0 < r ∧ 0 ≤ B ∧ (∀ z, ‖z‖ ≤ (1 + 1 / Q) * r → ‖f z‖ ≤ Real.exp B) ∧
      ∃ Z : Fin T → ℂ, (∀ i, ‖Z i‖ = r ∧ Real.exp (B - 2 * ((p + 1) / Q) * B) ≤ ‖f (Z i)‖) ∧
        ∀ z, ‖z‖ = r → ∃ i, ‖z - Z i‖ ≤ 7 * r / T := by
  obtain ⟨hd, hcoeff⟩ := differentiable_and_coeff hn hf
  let M : ℝ → ℝ := Complex.wimanMaximumModulus f
  have hball {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r) : ‖f z‖ ≤ M r := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 r) isBounded_ball
      hd.diffContOnCl (fun w hw => ?_) (by rwa [closure_ball 0 hr.ne', mem_closedBall_zero_iff])
    rw [frontier_ball 0 hr.ne', mem_sphere_zero_iff_norm] at hw
    exact Complex.norm_le_wimanMaximumModulus hd.continuous hw
  have hterm {r : ℝ} (hr : 0 < r) (k : ℕ) : ‖a k‖ * r ^ n k ≤ M r := by
    have := (Complex.wimanTerm_le_wimanMaximumTerm f hd r (n k)).trans
      (Complex.wimanMaximumTerm_le_wimanMaximumModulus f hd hr)
    rwa [Complex.wimanTerm, hcoeff, abs_of_pos hr] at this
  have hpos {r : ℝ} (hr : 0 < r) : 0 < M r :=
    (mul_pos (norm_pos_iff.mpr (ha 0)) (pow_pos hr _)).trans_le (hterm hr 0)
  let L (r : ℝ) : ℝ := Real.log (M r)
  have hexp {r : ℝ} (hr : 0 < r) : Real.exp (L r) = M r := Real.exp_log (hpos hr)
  have hL : Tendsto L atTop atTop := by
    have hn1 : n 1 ≠ 0 := Nat.ne_zero_of_lt (hn zero_lt_one)
    refine Real.tendsto_log_atTop.comp (tendsto_atTop_mono' _ ?_
      ((tendsto_pow_atTop hn1).const_mul_atTop (norm_pos_iff.mpr (ha 1))))
    filter_upwards [eventually_gt_atTop 0] with r hr using hterm hr 1
  have hLC (r : ℝ) (hr : 1 ≤ r) : L r ≤ Real.log C + r ^ p := by
    have hr0 : 0 < r := by linarith
    obtain ⟨z, hz, hzM, -⟩ := Complex.exists_mem_sphere_eq_wimanMaximumModulus f hd hr0.le
    rw [mem_sphere_zero_iff_norm] at hz
    have h₁ : M r ≤ C * Real.exp (r ^ p) := by simpa [M, hzM, hz] using hC z (hr.trans_eq hz.symm)
    have h₂ : 0 < C := pos_of_mul_pos_left ((hpos hr0).trans_le h₁) (Real.exp_pos _).le
    rw [← Real.log_exp (r ^ p), ← Real.log_mul h₂.ne' (Real.exp_pos _).ne']
    exact Real.log_le_log (hpos hr0) h₁
  have hQ1 : (1 : ℝ) ≤ Q := Nat.one_le_cast.mpr hQ
  set y : ℝ := (p + 1) / Q with hy
  have hy0 : 0 < y := by positivity
  let q : ℝ := 1 + 1 / Q
  have hq : 1 < q := lt_add_of_pos_right 1 (by positivity)
  have hlog5 : 0 < Real.log (5 * 2 ^ T) :=
    Real.log_pos (by linarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := T)])
  -- choose the radius `r`; `B` is the logarithm of the maximum modulus at `q * r`
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((hL.comp (tendsto_id.const_mul_atTop
    (zero_lt_one.trans hq))).eventually ((eventually_exists_terms hgap hq
      (div_pos hy0 (mul_pos two_pos hlog5))).and (eventually_ge_atTop (4 / y))))
  obtain ⟨r, hr, hgrowth⟩ := exists_growth_le hL hLC hq (max (max R 1) R₀)
  obtain ⟨⟨N, hN0, hNB, htail⟩, hB4⟩ := hR₀ r (le_of_max_le_right hr)
  simp only [Function.comp_apply, id_eq] at hNB htail hB4
  have hr0 : 0 < r := by linarith [le_of_max_le_right (le_of_max_le_left hr)]
  have hqr : 0 < q * r := by positivity
  have hBexp := hexp hqr
  generalize L (q * r) = B at hgrowth hNB htail hB4 hBexp
  have hB0 : 0 < B := (by positivity : 0 < 4 / y).trans_le hB4
  have hLr : (1 - y) * B ≤ L r := by
    have h₁ : (1 - y) * q ^ (p + 1) ≤ 1 := by
      have h₂ : (1 : ℝ) / Q ≤ 1 := (div_le_one (by linarith)).mpr hQ1
      have h₃ := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / Q) by linarith) (p + 1)
      calc (1 - y) * q ^ (p + 1) ≤ (1 + -(1 / Q)) ^ (p + 1) * q ^ (p + 1) := by
            gcongr
            refine le_of_eq_of_le ?_ h₃
            rw [hy]
            push_cast
            ring
        _ = (1 - (1 / Q : ℝ) ^ 2) ^ (p + 1) := by rw [← mul_pow]; ring
        _ ≤ 1 := pow_le_one₀ (by nlinarith [show (0 : ℝ) ≤ 1 / Q by positivity])
            (by linarith [sq_nonneg (1 / Q : ℝ)])
    have h₂ : 0 < L r := pos_of_mul_pos_right (hB0.trans_le hgrowth) (by positivity)
    calc (1 - y) * B ≤ (1 - y) * (q ^ (p + 1) * L r) := by gcongr; linarith
      _ = (1 - y) * q ^ (p + 1) * L r := by ring
      _ ≤ L r := mul_le_of_le_one_left h₂.le h₁
  have happrox {z : ℂ} (hz : ‖z‖ = r) : ‖f z - ∑ k ∈ range N, a k * z ^ n k‖ ≤ 1 := by
    refine (norm_sub_sum_le hn hf hq (M := M (q * r)) (fun k => ?_) N).trans ?_
    · rw [hz]
      exact hterm hqr k
    · rwa [← hBexp]
  obtain ⟨w, hw, hwM, -⟩ := Complex.exists_mem_sphere_eq_wimanMaximumModulus f hd hr0.le
  rw [mem_sphere_zero_iff_norm] at hw
  obtain ⟨Z, hZ, hcover⟩ := exists_large_points hN0 hT a n w
  rw [hw] at hZ hcover
  refine ⟨r, B, (le_of_max_le_left (le_of_max_le_left hr)), hr0, hB0.le,
    fun z hz => hBexp ▸ hball hqr hz, Z, fun i => ⟨(hZ i).1, ?_⟩, hcover⟩
  have h₁ : Real.exp ((1 - y) * B) - 1 ≤ ‖∑ k ∈ range N, a k * w ^ n k‖ := by
    have h₂ := Real.exp_le_exp.mpr hLr
    rw [hexp hr0] at h₂
    linarith [norm_sub_norm_le (f w) (∑ k ∈ range N, a k * w ^ n k), happrox hw, h₂.trans_eq hwM]
  have h₂ : (5 * 2 ^ T : ℝ) ^ N ≤ Real.exp (y * B / 2) := by
    rw [← Real.exp_log (show (0 : ℝ) < 5 * 2 ^ T by positivity), ← Real.exp_nat_mul,
      Real.exp_le_exp]
    calc N * Real.log (5 * 2 ^ T) ≤
          y / (2 * Real.log (5 * 2 ^ T)) * B * Real.log (5 * 2 ^ T) := by gcongr
      _ = y * B / 2 := by field_simp
  have h₃ : ‖∑ k ∈ range N, a k * Z i ^ n k‖ ≤ ‖f (Z i)‖ + 1 := by
    have h₄ := norm_sub_norm_le (∑ k ∈ range N, a k * Z i ^ n k) (f (Z i))
    rw [norm_sub_rev] at h₄
    linarith [happrox (hZ i).1]
  have h₄ : Real.exp ((1 - y) * B) - 1 ≤ Real.exp (y * B / 2) * (‖f (Z i)‖ + 1) :=
    h₁.trans ((hZ i).2.trans (mul_le_mul h₂ h₃ (norm_nonneg _) (Real.exp_pos _).le))
  have h₅ := mul_le_mul_of_nonneg_right h₄ (Real.exp_pos (-(y * B / 2))).le
  rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h₅
  rw [show B - 2 * y * B = (1 - 2 * y) * B by ring]
  linarith [exp_le_mul_exp_sub_one hy0 hy8 hB4]

private lemma exists_parameter (p : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ Q : ℕ, 0 < Q ∧
    2 * ((p + 1) / Q) * (4 + 2 * Real.log (16 * (112 * Q : ℕ)) / Real.log 2) ≤ ε := by
  have h₁ : Tendsto (fun Q : ℕ => (Q : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h₂ : Tendsto (fun Q : ℕ => Real.log (1792 * Q) / Q) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 / 1792) 0 1 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 1792 by norm_num))
    refine h.congr fun Q => ?_
    simp only [Function.comp_apply, pow_one, add_zero]
    congr 1
    ring
  have h₃ := ((h₁.const_mul (8 * (p + 1 : ℝ))).add
    (h₂.const_mul (4 * (p + 1) / Real.log 2))).eventually_le_const
      (show 8 * (p + 1 : ℝ) * 0 + 4 * (p + 1) / Real.log 2 * 0 < ε by simpa using hε)
  obtain ⟨Q, hQ, hQ0⟩ := (h₃.and (eventually_gt_atTop 0)).exists
  refine ⟨Q, hQ0, le_of_eq_of_le ?_ hQ⟩
  push_cast
  rw [show (16 * (112 * Q) : ℝ) = 1792 * Q by ring]
  ring

/--
**Fuchs's theorem on the minimum modulus of Fabry gap series.**
Let $f(z) = \sum_k a_k z^{n_k}$ be an entire function of finite order, with every $a_k \ne 0$ and
strictly increasing exponents satisfying $n_k / k \to \infty$. Then for every $0 < \varepsilon < 1$
there are arbitrarily large $r$ with $M(r)^{1 - \varepsilon} \le m(r)$, where $m(r)$ and $M(r)$ are
the minimum and maximum of $|f|$ on $|z| = r$.

Source claims: T. F. Bloom, *Erdős Problems*, Problem #516: "Let $f(z)=\sum_{k\geq 1}a_k z^{n_k}$ be
an entire function of finite order such that $\lim n_k/k=\infty$. Let
$M(r)=\max_{\lvert z\rvert=r}\lvert f(z)\rvert$ and $m(r)=\min_{\lvert z\rvert=r}\lvert f(z)\rvert$.
Is it true that $\limsup\frac{\log m(r)}{\log M(r)}=1$?" "This was solved in the affirmative by
Fuchs [Fu63], who proved that in fact for any $\epsilon>0$ $\log m(r)> (1-\epsilon)\log M(r)$ holds
outside a set of logarithmic density $0$."

Source: T. F. Bloom, *Erdős Problems*, Problem #516, <https://www.erdosproblems.com/516>; W. H. J.
Fuchs, Proof of a conjecture of G. Pólya concerning gap series, Illinois J. Math. 7 (1963), 661–667,
Theorem 1, <https://doi.org/10.1215/ijm/1255645102>. The passage from "outside a set of logarithmic
density $0$" to arbitrarily large $r$ is not stated in these sources.
-/
public theorem fabryGapMinModulusLimsup_holds : fabryGapMinModulusLimsup := by
  rintro f a n hn ha hgap hf ⟨C, ρ, hC⟩ ε hε hε1 R
  obtain ⟨hd, -⟩ := differentiable_and_coeff hn hf
  obtain ⟨p, hp⟩ := exists_nat_ge ρ
  have hC' (z : ℂ) (hz : 1 ≤ ‖z‖) : ‖f z‖ ≤ |C| * Real.exp (‖z‖ ^ p) := by
    have h₁ : ‖z‖ ^ ρ ≤ ‖z‖ ^ p := by simpa using Real.rpow_le_rpow_of_exponent_le hz hp
    exact (hC z).trans (mul_le_mul (le_abs_self C) (Real.exp_le_exp.mpr h₁) (Real.exp_pos _).le
      (abs_nonneg C))
  obtain ⟨Q, hQ0, hQ⟩ := exists_parameter p hε
  have hQ1 : (1 : ℝ) ≤ Q := Nat.one_le_cast.mpr hQ0
  have hy8 : (p + 1 : ℝ) / Q ≤ 1 / 8 := by
    have h₁ : 0 ≤ Real.log (16 * (112 * Q : ℕ)) :=
      Real.log_nonneg (by push_cast; linarith)
    have h₂ : 0 ≤ 2 * Real.log (16 * (112 * Q : ℕ)) / Real.log 2 := by positivity
    nlinarith [show 0 ≤ (p + 1 : ℝ) / Q by positivity]
  obtain ⟨r, B, hr, hr0, hB0, hB, Z, hZ, hcover⟩ :=
    exists_large_on_circle hn ha hgap hf hC' hQ0 (T := 112 * Q) (by omega) hy8 R
  -- the `112 * Q` points `Z i` are dense enough in the circle of radius `r`
  obtain ⟨r', hr', hlow⟩ := exists_circle_lower_bound hd hQ0 (by omega) hr0 hB hZ fun z hz => by
    obtain ⟨i, hi⟩ := hcover z hz
    refine ⟨i, hi.trans_eq ?_⟩
    push_cast
    field_simp
    norm_num
  refine ⟨r', hr.trans hr'.1, fun z w hz hw => ?_⟩
  calc ‖f w‖ ^ (1 - ε) ≤ Real.exp B ^ (1 - ε) :=
        Real.rpow_le_rpow (norm_nonneg _) (hB w (hw.trans_le hr'.2)) (by linarith)
    _ = Real.exp ((1 - ε) * B) := by rw [← Real.exp_mul, mul_comm]
    _ ≤ Real.exp ((1 - 2 * ((p + 1) / Q) *
          (4 + 2 * Real.log (16 * (112 * Q : ℕ)) / Real.log 2)) * B) := by gcongr
    _ ≤ ‖f z‖ := le_of_eq_of_le (by ring_nf) (hlow z hz)

end MathlibExt.Analysis.FabryGapMinimumModulusErdosProblem516Wanted
