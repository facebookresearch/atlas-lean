/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Chart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neighbourhoods with uniform moment control
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Filter Topology Occupancy Rates Census Finset

variable {n : ℕ} {x : Census n} {s : Slab} {R r u H b : ℝ} {K J : ℕ}

/-- Local conditions on empirical clause and cell densities. -/
structure Tube (s : Slab) (R : ℝ) (K : ℕ) (u r : ℝ) (x : Census n) : Prop where
  /-- Local time is in `[0,1)`. -/
  time : u ∈ Set.Ico (0:ℝ) 1
  /-- Normalisation uses a nonzero population. -/
  pop : 0 < (n:ℝ)
  /-- A complete matching is possible. -/
  balance : x.Balanced
  /-- We are between episodes. -/
  quiet : x.Quiet
  /-- Exponential moment bound. -/
  moment : x.score (expWeight 2) ≤ R*n
  /-- Binary discrepancy. -/
  binary : |x.binary-s.twos u| ≤ r
  /-- Ternary discrepancy. -/
  ternary : |x.ternary-s.threes u| ≤ r
  /-- One-sided discrepancy on the controlled square. -/
  cells : ∀ ij ∈ square K, x.freq ij.1 ij.2 ≤ s.bound u ij.1 ij.2 + r

-- In the tube, position density differs from the reference by at most five times the radius.
theorem Tube.mass (h : Tube s R K u r x) : |x.density - s.stubs u| ≤ 5*r := by
  rw [h.quiet.density_eq,Slab.stubs_eq,abs_le]
  constructor <;> linarith only [abs_le.mp h.binary,abs_le.mp h.ternary]

-- Restrict to a smaller controlled square and increase the error.
private theorem Tube.weaken (h : Tube s R K u r x) (hj : J ≤ K) {e : ℝ}
    (he : r ≤ e) : Tube s R J u e x := by
  refine ⟨h.time,h.pop,h.balance,h.quiet,h.moment,h.binary.trans he,h.ternary.trans he,?_⟩
  intro ij hij
  refine le_trans (h.cells ij ?_) (add_le_add_right he _)
  simp only [square,mem_product,mem_Ico] at hij ⊢
  omega

-- For `R,e > 0` and a quadratic test, an adequately wide square and sufficiently narrow tube
-- give a finite chart upper bound with error `e`.
theorem Census.Quadratic.approx {f : TestFn} (hf : Quadratic f) (hR : 0 < R) {e : ℝ} (he : 0 < e) :
    ∃ J : ℕ, ∃ d : ℝ, 17 ≤ J ∧ 0 < d ∧ ∀ {s : Slab} {K n : ℕ} {x : Census n} {u r : ℝ},
      J ≤ K → r ≤ d → Tube s R K u r x → x.average f ≤ chart s u J f + e := by
  let η := e/2/R
  have hη : 0 < η := by unfold η; positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1:ℝ) < 2 by norm_num)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (((tendsto_order.mp ht).2 η hη).and (eventually_ge_atTop 17))
  let A := ∑ ij ∈ square J, f ij.1 ij.2
  have hA : 0 ≤ A := sum_nonneg fun _ _ => hf.nonneg _ _
  let d := e/2/(1+A)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨J,d,(hJ J le_rfl).2,hd,?_⟩
  intro s K n x u r hj hr hx
  have hh := hx.weaken hj hr
  have hw : (∑ ij ∈ square J, f ij.1 ij.2 * x.freq ij.1 ij.2) ≤ chart s u J f + A*d := by
    unfold chart A
    rw [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun ij hij => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hh.cells ij hij) (hf.nonneg _ _)
  have ht := hf.tail hx.pop hx.moment hη (K := J) (fun k hk => (hJ k hk).1.le)
  have heq : η * R = e/2 := div_mul_cancel₀ _ hR.ne'
  have heq' : d*(1+A) = e/2 := div_mul_cancel₀ _ (by positivity : 1+A ≠ 0)
  linarith only [heq,heq',ht,hw,hd]

/-- Uniform lower bounds on the reference masses and upper bounds on the rescaled rates. -/
structure Bounds (s : Slab) (R b H : ℝ) : Prop where
  /-- The mass lower bound is positive. -/
  pos : 0 < b
  /-- A common large constant. -/
  large : 10 ≤ H
  /-- Enough remaining positions, with room for perturbation. -/
  low : ∀ u ∈ Set.Icc (0:ℝ) 1, 2*b ≤ s.stubs u
  /-- The scaling factor stays above or equal to `b` throughout the closed interval. -/
  denom : ∀ u ∈ Set.Icc (0:ℝ) 1, b ≤ s.B u
  /-- The position count has slack in its upper bound. -/
  high : ∀ u ∈ Set.Icc (0:ℝ) 1, s.stubs u + 5 ≤ H
  /-- Positive rescaling is bounded. -/
  yes : ∀ u ∈ Set.Icc (0:ℝ) 1, s.yesCoeff u ≤ H
  /-- Negative rescaling is bounded. -/
  no : ∀ u ∈ Set.Icc (0:ℝ) 1, s.noCoeff u ≤ H
  /-- Second moment from the exponential moment hypothesis. -/
  second : ∀ {n : ℕ} (x : Census n), x.score (expWeight 2) ≤ R*n →
    x.score (fun i j => ((i:ℝ)+j)^2) ≤ H*n
  /-- Fifth moment from the same hypothesis. -/
  fifth : ∀ {n : ℕ} (x : Census n), x.score (expWeight 2) ≤ R*n →
    x.score (fun i j => ((i:ℝ)+j)^5) ≤ H*n

-- A good slab admits uniform bounds for every real moment allowance.
theorem Rates.Good.bounds (hs : Good s) (R : ℝ) : ∃ b H, Bounds s R b H := by
  have ha : Continuous s.A :=
    continuous_iff_continuousAt.mpr fun u => (hs.hasDerivAt_A u).continuousAt
  have hy : Continuous s.Y :=
    continuous_iff_continuousAt.mpr fun u => (hs.hasDerivAt_Y u).continuousAt
  have hb : Continuous s.B :=
    continuous_iff_continuousAt.mpr fun u => (hs.hasDerivAt_B u).continuousAt
  have ht : Continuous s.stubs := by unfold Slab.stubs; fun_prop
  have ne : (Set.Icc (0:ℝ) 1).Nonempty := ⟨0,le_rfl,zero_le_one⟩
  obtain ⟨v,hv,hv'⟩ := isCompact_Icc.exists_isMinOn ne hb.continuousOn
  obtain ⟨w,hw,hw'⟩ := isCompact_Icc.exists_isMinOn ne ht.continuousOn
  obtain ⟨z,hz,hz'⟩ := isCompact_Icc.exists_isMaxOn ne ht.continuousOn
  have hc : ContinuousOn s.yesCoeff (Set.Icc (0:ℝ) 1) :=
    ((continuous_const.mul hb).mul continuous_const).continuousOn.div (ht.pow 2).continuousOn
      (fun _ hu => pow_ne_zero _ (hs.stubs_pos hu).ne')
  have hd : ContinuousOn s.noCoeff (Set.Icc (0:ℝ) 1) :=
    ((continuous_const.mul hb).mul continuous_const).continuousOn.div (ht.pow 2).continuousOn
      (fun _ hu => pow_ne_zero _ (hs.stubs_pos hu).ne')
  obtain ⟨a,ha',ha''⟩ := isCompact_Icc.exists_isMaxOn ne hc
  obtain ⟨c,hc',hc''⟩ := isCompact_Icc.exists_isMaxOn ne hd
  obtain ⟨C,hC,h₂⟩ := exp_dominates 2
  obtain ⟨D,hD,h₅⟩ := exp_dominates 5
  let H := max (max (max 10 (s.stubs z+5)) (max (s.yesCoeff a) (s.noCoeff c))) (max (C*R) (D*R))
  have hH : 10 ≤ H ∧ s.stubs z+5 ≤ H ∧ s.yesCoeff a ≤ H ∧ s.noCoeff c ≤ H ∧ C*R ≤ H ∧ D*R ≤ H := by
    unfold H; simp only [le_max_iff]; grind
  have h₁ := hs.B_pos hv
  have h₃ := hs.stubs_pos hw
  refine ⟨min (s.B v) (s.stubs w/2),H,by positivity,hH.1,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u hu
    apply le_trans _ (show s.stubs w ≤ s.stubs u from hw' hu)
    linarith only [min_le_right (s.B v) (s.stubs w/2)]
  · exact fun _ hu => (min_le_left _ _).trans (hv' hu)
  · intro u hu; exact (add_le_add_left (hz' hu) _).trans hH.2.1
  · exact fun _ hu => (ha'' hu).trans hH.2.2.1
  · exact fun _ hu => (hc'' hu).trans hH.2.2.2.1
  · intro n x hx; refine (h₂ _ x).trans ?_
    exact (mul_le_mul_of_nonneg_left hx hC.le).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hH.2.2.2.2.1 (Nat.cast_nonneg _))
  · intro n x hx; refine (h₅ _ x).trans ?_
    exact (mul_le_mul_of_nonneg_left hx hD.le).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hH.2.2.2.2.2 (Nat.cast_nonneg _))

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
