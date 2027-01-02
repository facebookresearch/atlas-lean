/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of reserve and action budgets in a tube
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Finset Census Occupancy Rates

variable {n : ℕ} {x : Census n} {s : Slab} {u R b H r e : ℝ} {K T : ℕ}

private theorem perturb_budget (h : Region s R b H K u r x) {c P F C X : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) H) (hX : X ∈ Set.Icc (0 : ℝ) H)
    (he : 0 < e) (hr : r ≤ e) (hx : X ≤ C + e)
    (hslack : 16 * H ^ 2 * e ≤ F)
    (hb : P + s.forceRate u (s.twos u) * C + F ≤ c * s.stubs u ^ 2) :
    P + 2*H^2*e ≤ c*x.density^2 - s.forceRate u x.binary*X := by
  have h₀ := (abs_le.mp (h.quota_change c hc)).1
  have h₁ := (abs_le.mp h.rate_change.2).2
  have hp := h.pos
  have hn := h.nonneg
  have hu := h.rates.2
  have h₂ := mul_le_mul h₁ hX.2 hX.1 (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 he.le) zero_le_one
  have h₄ := mul_le_mul_of_nonneg_left hx hu.1
  linarith only [h₀,h₂,h₃,h₄,hslack,hb,mul_le_mul_of_nonneg_left hr (sq_nonneg H)]

private theorem reserve_budget (h : Region s R b H K u r x) (hr : r ≤ e)
    (he : 7 * e ≤ margin * b) (hp : 0 < e) (ht : x.average totalMixed ≤ chart s u K totalMixed + e)
    (hK : 17 ≤ K) : x.Reservoir := by
  apply reservoir_of_lt
  have hh := (h.good.chart_budget h.tube.time hK).1
  have hv : x.density = x.volume/n := by
    rw [Census.density,h.tube.balance,supply_real,h.tube.quiet.1,Nat.cast_zero,zero_add]
  have hl : x.average totalMixed < x.density := by
    linarith only [ht,hh,hr,he,hp,(abs_le.mp h.tube.mass).1,
      mul_le_mul_of_nonneg_left (h.bounds.denom _ h.time) margin_pos.le]
  rw [Census.average,hv] at hl
  exact (div_lt_div_iff_of_pos_right h.tube.pop).mp hl

private theorem quota_total (h : Region s R b H K u r x) (ht : 2 * H ^ 3 ≤ T) :
    let Q := s.drive u x.density
    Q.pos x + Q.neg x ≤ T := by
  obtain ⟨_,hf,hg⟩ := budget_tests
  have hz : 0 ≤ s.forceRate u x.binary := by
    exact mul_nonneg h.coeffs.2.1 (by unfold Census.binary; positivity)
  have h₁ := pow_le_pow_left₀ h.density_pos.le h.density.2 2
  have h₂ := mul_le_mul h.coeffs.1.2 h₁ (sq_nonneg _) h.pos.le
  have h₃ := mul_le_mul h.coeffs.2.2 h₁ (sq_nonneg _) h.pos.le
  obtain ⟨ha,hb⟩ := s.drive_budget u h.tube.pop h.density_pos
  dsimp only
  rw [ha,hb]
  change s.yesCoeff u * x.density^2 - _ + (s.noCoeff u * x.density^2 - _) ≤ _
  linarith only [h₂,h₃,ht,mul_nonneg hz (h.average hf).1,mul_nonneg hz (h.average hg).1]

private theorem interior_of_negative (h : Region s R b H K u r x) (he : 0 < e)
    (hn : 2 * H ^ 2 * e ≤ (s.drive u x.density).neg x) :
    x.Interior (min b (e/H)) H := by
  have hd := h.density
  have hh := h.pos
  refine ⟨(le_div_iff₀ h.tube.pop).mp ((min_le_left _ _).trans hd.1),
    (div_le_iff₀ h.tube.pop).mp hd.2,h.bounds.fifth _ h.tube.moment,?_⟩
  have h₁ := h.coeffs.2.1
  have h₂ := h.coeffs.2.2
  have h₃ : 0 < s.noCoeff u := by
    have hb := h.good.B_pos h.time
    have hy := h.good.dy_pos
    have hq := q_pos
    have hs := h.good.stubs_pos h.time
    unfold Slab.noCoeff; positivity
  rw [(s.drive_budget u h.tube.pop h.density_pos).2] at hn
  change 2*H^2*e ≤ s.noCoeff u*x.density^2 - s.noCoeff u*(2*x.binary)*x.average opp at hn
  have hu : s.noCoeff u*(min b (e/H))*x.density^2 ≤ e*H^2 := by
    have h₀ := h.bounds.pos
    have h₄ := mul_le_mul h₂ (min_le_right b (e/H)) (by positivity) hh.le
    rw [mul_div_cancel₀ _ hh.ne'] at h₄
    exact mul_le_mul h₄ (pow_le_pow_left₀ h.density_pos.le hd.2 2) (sq_nonneg _) he.le
  have hi : 2*x.binary*x.average opp ≤ (1-min b (e/H))*x.density^2 := by
    apply le_of_mul_le_mul_left _ h₃
    linarith only [hn,hu,show 0 ≤ H^2*e by positivity]
  simp only [Census.binary,average,Census.density] at hi
  have hp := h.tube.pop
  field_simp at hi
  exact hi

/-- Uniform stability for tube radii at most `d` and square cutoffs at least `J`. -/
structure StableRegion (s : Slab) (R b H : ℝ) (T : ℕ) (m d : ℝ) (J : ℕ) : Prop where
  /-- Unit-interval reference data. -/
  bounds : Bounds s R b H
  /-- Positive time scale. -/
  ticks : 0 < T
  /-- Uniform interior parameter. -/
  gap : 0 < m
  /-- Maximum perturbation of all components. -/
  radius : 0 < d
  /-- Schedule is supported inside the controlled square. -/
  size : 17 ≤ J
  /-- Tubes with `J ≤ K` and `r ≤ d` meet the region, interior and feasibility conditions. -/
  admissible : ∀ {n K : ℕ} {x : Census n} {u r : ℝ}, J ≤ K → r ≤ d → Tube s R K u r x →
    Region s R b H K u r x ∧ x.Interior m H ∧ Feasible (s.drive u x.density) x (s.free u) T

private theorem chart_mono (hs : Good s) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {f : TestFn} (hf : Quadratic f) {J : ℕ} (hj : J ≤ K) : chart s u J f ≤ chart s u K f := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro ij hij
    simp only [square,mem_product,mem_Ico] at hij ⊢; omega
  · exact fun _ _ _ => mul_nonneg (hf.nonneg _ _) (hs.bound_nonneg hu _ _)

-- Every good slab with a positive moment allowance admits a stable region.
theorem Rates.Good.stable_region (hs : Good s) (hR : 0 < R) :
    ∃ (b H : ℝ) (T : ℕ) (m d : ℝ) (J : ℕ), StableRegion s R b H T m d J := by
  obtain ⟨b,H,h⟩ := hs.bounds R
  have hb := h.pos
  have hh : 0 < H := by linarith [h.large]
  obtain ⟨T,hT⟩ := exists_nat_gt (2*H^3)
  have hT' : 0 < T := Nat.cast_pos.mp (lt_trans (by positivity) hT)
  have hp := hs.dt_pos
  have hn := hs.dy_pos
  have hm := margin_pos
  let e := min (margin*b/7) (min (margin*s.dt*b/(16*H^2)) (margin*s.dy*b/(16*H^2)))
  have he : 0 < e := by unfold e; positivity
  have he₁ : 7*e ≤ margin*b := by
    have hu : e ≤ margin*b/7 := min_le_left _ _
    linarith
  have he₂ : 16*H^2*e ≤ margin*s.dt*b := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]; exact (min_le_right _ _).trans (min_le_left _ _)
  have he₃ : 16*H^2*e ≤ margin*s.dy*b := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K₁,d₁,hK₁,hd₁,h₁⟩ := budget_tests.1.approx hR he
  obtain ⟨K₂,d₂,hK₂,hd₂,h₂⟩ := budget_tests.2.1.approx hR he
  obtain ⟨K₃,d₃,hK₃,hd₃,h₃⟩ := budget_tests.2.2.approx hR he
  let J := max K₁ (max K₂ K₃)
  let d := min (min 1 (b/5)) (min e (min d₁ (min d₂ d₃)))
  have hd : 0 < d := by unfold d; positivity
  have hJ : 17 ≤ J := hK₁.trans (le_max_left _ _)
  refine ⟨b,H,T,min b (e/H),d,J,h,hT',by positivity,hd,hJ,?_⟩
  intro n K x u r hK hr ht
  simp only [d,le_min_iff] at hr
  have hj := hJ.trans hK
  simp only [J,max_le_iff] at hK
  have hg : Region s R b H K u r x := ⟨hs,h,ht,hr.1.1,by linarith [hr.1.2]⟩
  have h₀ : ∀ f, Quadratic f → ∀ L ≤ K, x.average f ≤ chart s u L f + e →
      x.average f ≤ chart s u K f + e :=
    fun _ hf _ hl hx => hx.trans (add_le_add_left (chart_mono hs hg.time hf hl) _)
  have hv := h₀ _ budget_tests.1 _ hK.1 (h₁ hK.1 hr.2.2.1 ht)
  have hw := h₀ _ budget_tests.2.1 _ hK.2.1 (h₂ hK.2.1 hr.2.2.2.1 ht)
  have hz := h₀ _ budget_tests.2.2 _ hK.2.2 (h₃ hK.2.2 hr.2.2.2.2 ht)
  obtain ⟨_,hpos,hneg⟩ := hs.chart_budget ht.time hj
  have hbp := he₂.trans (mul_le_mul_of_nonneg_left (h.denom u hg.time) (mul_nonneg hm.le hp.le))
  have hbn := he₃.trans (mul_le_mul_of_nonneg_left (h.denom u hg.time) (mul_nonneg hm.le hn.le))
  have hpos' := perturb_budget hg hg.coeffs.1 (hg.average budget_tests.2.1) he hr.2.1 hw hbp hpos
  have hneg' := perturb_budget hg hg.coeffs.2 (hg.average budget_tests.2.2) he hr.2.1 hz hbn hneg
  obtain ⟨hyes,hno⟩ := s.drive_budget u ht.pop hg.density_pos
  have hmn : 0 ≤ schedule (s.free u) (fun i j => (min i j : ℕ)) :=
    sum_nonneg fun _ _ => mul_nonneg (hs.free_nonneg hg.time _ _) (Nat.cast_nonneg _)
  have hn' : 2*H^2*e ≤ (s.drive u x.density).neg x := by
    rw [hno]; exact (le_add_of_nonneg_left hmn).trans hneg'
  refine ⟨hg,interior_of_negative hg he hn',hs.free_nonneg hg.time,?_,?_,quota_total hg hT.le,
    reserve_budget hg hr.2.1 he₁ he hv hj⟩
  · rw [hyes]; exact (le_add_of_nonneg_right (by positivity)).trans hpos'
  · rw [hno]; exact (le_add_of_nonneg_right (by positivity)).trans hneg'

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
