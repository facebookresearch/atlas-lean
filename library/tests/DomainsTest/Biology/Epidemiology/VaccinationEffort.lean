/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.VaccinationEffort
import Mathlib.Tactic.Linarith

/-! # Boundary checks for vaccination effort and terminal burden -/

public section

open Domains.Biology.Epidemiology.VaccinationEffort MeasureTheory Set
open Domains.Biology.Epidemiology.VaccinationPriority (doses objective background FinalSize)

namespace DomainsTest.Biology.Epidemiology.VaccinationEffort

noncomputable section

/-- Zero uptake and an exhausted group send no first doses to susceptibles. -/
private theorem allocation_boundaries (r s n : ℝ) :
    susceptibleDoses 0 s n = 0 ∧ susceptibleDoses r s 0 = 0 ∧
      susceptibleDoses r 0 n = 0 := by simp [susceptibleDoses]

example (n x : ℝ) (hn : 0 < n) : standardDoses n 0 = 0 ∧ standardDoses n x < n := by
  constructor
  · simp [standardDoses]
  · unfold standardDoses
    nlinarith only [mul_pos hn (Real.exp_pos (-x))]

private def zeroModel : Model Unit where
  size _ := 1
  initialS _ := 1
  initialI _ := 0
  betaUU _ _ := 0
  betaUV _ _ := 0
  betaVU _ _ := 0
  betaVV _ _ := 0
  muU _ := 1
  muV _ := 1

private def baseline : Program Unit where
  rate _ _ := 0
  path _ _ := ⟨1, 0, 0, 0, 0, 0⟩
  removed _ := 0
  removedV _ := 0
  finalDoses _ := 0

example : zeroModel.Valid := by constructor <;> simp [zeroModel]

/-- In the disease-free, zero-rate boundary case the unchanged initial state satisfies all six
balances, at every time, including time zero. No numerical trajectory is used. -/
example : zeroModel.Solves baseline.rate baseline.path := by
  simp [Model.Solves, Balance, Mass.Nonnegative, zeroModel, baseline, susceptibleDoses, doses]

private theorem baseline_unique (x : ℝ → Unit → Mass) (hx : zeroModel.Solves baseline.rate x) :
    EqOn x baseline.path (Ici 0) := by
  rintro t ht
  funext g
  obtain ⟨hn, hs, hi, hr, hv, hj, hz⟩ := hx g
  have hs' := (hs t ht).2
  have hv' := (hv t ht).2
  have hi0 (r : ℝ) (hr₀ : 0 ≤ r) : (x r g).i = 0 := by
    have eq := (hi r hr₀).2
    simp [zeroModel] at eq
    have hneg : -(∫ s in (0 : ℝ)..r, (x s g).i) ≤ 0 := by
      rw [neg_nonpos]
      exact intervalIntegral.integral_nonneg hr₀ fun s h => (hn s h.1).2.1
    exact le_antisymm (eq.trans_le hneg) (hn r hr₀).2.1
  have hj0 (r : ℝ) (hr₀ : 0 ≤ r) : (x r g).iv = 0 := by
    have eq := (hj r hr₀).2
    simp [zeroModel] at eq
    have hneg : -(∫ s in (0 : ℝ)..r, (x s g).iv) ≤ 0 := by
      rw [neg_nonpos]
      exact intervalIntegral.integral_nonneg hr₀ fun s h => (hn s h.1).2.2.2.2.1
    exact le_antisymm (eq.trans_le hneg) (hn r hr₀).2.2.2.2.1
  have vanish (f : ℝ → ℝ) (hf : ∀ r ≥ 0, f r = 0) : (∫ s in (0 : ℝ)..t, f s) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun r h => hf r (by
      rw [uIcc_of_le ht] at h; exact h.1)), intervalIntegral.integral_zero]
  have hr' := (hr t ht).2
  have hz' := (hz t ht).2
  simp [zeroModel, baseline, susceptibleDoses, doses] at hs' hv'
  simp [zeroModel, vanish _ hi0, vanish _ hj0] at hr' hz'
  have hi' := hi0 t ht
  have hj' := hj0 t ht
  cases hxt : x t g
  simp_all [baseline]

/-- The feasible class is inhabited, including both the unique-solution and terminal-limit
requirements, even with zero capacity and zero supply. -/
theorem exists_feasible_zero_resources : ∃ (m : Model Unit) (P : Program Unit),
    m.Valid ∧ Feasible m (fun _ => 0) (fun _ => 0) P := by
  refine ⟨zeroModel, baseline, by constructor <;> simp [zeroModel],
    ⟨⟨?_, ?_, ?_, ?_, ?_, baseline_unique, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro g; simp [baseline]
  · intro g; exact ⟨0, fun t => (abs_zero (α := ℝ)).le⟩
  · intro g t _; exact le_rfl
  · intro g t _; simp [baseline, zeroModel, doses]
  · simp [Model.Solves, Balance, Mass.Nonnegative, baseline, zeroModel, susceptibleDoses, doses]
  · intro g; exact tendsto_const_nhds
  · intro g; exact tendsto_const_nhds
  · intro g
    change Filter.Tendsto (fun t : ℝ => ∫ _ in (0 : ℝ)..t, (0 : ℝ)) Filter.atTop (nhds 0)
    simpa only [intervalIntegral.integral_zero] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0 : ℝ)) Filter.atTop (nhds 0))
  · intro g t _; exact intervalIntegrable_const
  · intro g t _; exact le_rfl
  · intro t _; simp [baseline]
  · intro t _; simp [baseline, doses]
  · intro g t _; simp [baseline, zeroModel, doses]

private def endpoint (a b : ℝ) : Program Unit :=
  { baseline with removed := fun _ => a, removedV := fun _ => b }

private def weights (k : ℝ) (hk : k ∈ Icc (0 : ℝ) 1) : Weights Unit :=
  ⟨fun _ => 1, fun _ => k, fun _ => le_rfl.trans zero_le_one, fun _ => hk⟩

/-- The severity endpoints retain precisely the unvaccinated count and all removals,
respectively, regardless of the split. -/
example (a b : ℝ) : burden (weights 0 ⟨le_rfl, zero_le_one⟩) (endpoint a b) = a ∧
    burden (weights 1 ⟨zero_le_one, le_rfl⟩) (endpoint a b) = a + b := by
  simp [burden, weights, endpoint]

/-- Strict improvement at an interior weight, even though the vaccinated removal component
is larger. This tests the terminal objective alone, not attainability of these records. -/
example (a b d k : ℝ) (hd : 0 < d) (hk : k ∈ Ioo (0 : ℝ) 1) :
    burden (weights k ⟨hk.1.le, hk.2.le⟩) (endpoint a (b + d)) <
      burden (weights k ⟨hk.1.le, hk.2.le⟩) (endpoint (a + d) b) := by
  simp only [burden, weights, endpoint, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
    one_nsmul, one_mul]
  nlinarith only [mul_pos hd (sub_pos.mpr hk.2)]

/-- At contact with a flat supply curve, even unused delivery capacity cannot support a
positive aggregate rate in the maximal-effort rule. -/
example {A B χ : ℝ → ℝ} (h : Effort A B χ) {t : ℝ} (ht : 0 ≤ t)
    (hit : doses χ t = B t) (stock : derivWithin B (Ici 0) t = 0) : χ t = 0 := by
  rw [h.rule t ht, hit, ite_eq_right (lt_irrefl _), stock, min_eq_right (h.capacity_nonneg t ht)]

example {A B χ : ℝ → ℝ} (h : Effort A B χ) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ t)
    (hit : doses χ τ = 1) : min (doses χ t) 1 = 1 :=
  h.capped_eq_after hτ ht hit.ge

example {A B χ : ℝ → ℝ} (h : Effort A B χ) {t : ℝ} (ht : 0 ≤ t) :
    min (doses χ t) 0 = 0 := by
  apply h.capped_eq_after (τ := 0) le_rfl ht
  simp [doses]

/-- Unit delivery capacity with a stock of `b` doses: the switch is already off at `t = b`. -/
private def stockRate (b t : ℝ) : ℝ := if t < b then 1 else 0

private theorem stockRate_anti (b : ℝ) : Antitone (stockRate b) := by
  intro s t hst
  by_cases h : t < b
  · simp [stockRate, h, hst.trans_lt h]
  · simp only [stockRate, ite_eq_right h]
    split <;> norm_num

private theorem stockRate_before {b t : ℝ} (ht : 0 ≤ t) (htb : t ≤ b) :
    doses (stockRate b) t = t := by
  unfold doses
  rw [intervalIntegral.integral_congr_Ioo_of_le (f := stockRate b) (g := fun _ => (1 : ℝ)) ht
    (fun _ hs => ite_eq_left (hs.2.trans_le htb))]
  simp

private theorem stockRate_doses {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    doses (stockRate b) t = min t b := by
  rcases le_total t b with h | h
  · rw [min_eq_left h]; exact stockRate_before ht h
  · rw [min_eq_right h]
    have h₁ := stockRate_before (b := b) hb le_rfl
    have h₂ : (∫ s in b..t, stockRate b s) = 0 := by
      rw [intervalIntegral.integral_congr_Ioo_of_le (f := stockRate b) (g := fun _ => (0 : ℝ)) h
        (fun _ hs => ite_eq_right (not_lt.mpr hs.1.le)), intervalIntegral.integral_zero]
    unfold doses at h₁ ⊢
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := b)
      (stockRate_anti b).intervalIntegrable (stockRate_anti b).intervalIntegrable, h₁, h₂, add_zero]

private theorem flatStock_effort (b : ℝ) (hb : 0 ≤ b) :
    Effort (fun _ => 1) (fun _ => b) (stockRate b) := by
  refine ⟨fun _ _ => zero_le_one, fun _ _ => hb, monotoneOn_const, differentiableOn_const b,
    fun _ _ => (stockRate_anti b).intervalIntegrable, ⟨1, ?_⟩, ?_⟩
  · intro t _; unfold stockRate; split <;> norm_num
  · intro t ht
    have hd : derivWithin (fun _ : ℝ => b) (Ici 0) t = 0 := by simp
    rw [stockRate_doses hb ht, hd]
    by_cases h : t < b
    · simp [stockRate, h, min_eq_left h.le]
    · simp [stockRate, h, min_eq_right (le_of_not_gt h)]

/-- A non-vacuity witness: with unit capacity and half a unit of supply, delivery follows
capacity before contact, uses zero at and after contact, and never exceeds capacity. -/
theorem exists_effort_binding_stock : ∃ χ : ℝ → ℝ, Effort (fun _ => 1) (fun _ => 1 / 2) χ ∧
    (∀ t ≥ 0, doses χ t = min t (1 / 2)) ∧ (∀ t ≥ 0, χ t ≤ 1) ∧
    χ 0 = 1 ∧ χ (1 / 2) = 0 ∧ χ 1 = 0 := by
  have he := flatStock_effort (1 / 2) (by norm_num)
  refine ⟨_, he, fun t ht => stockRate_doses (by norm_num) ht, fun t ht => he.le_capacity ht,
    ?_, ?_, ?_⟩ <;> norm_num [stockRate]

/-- The envelope follows the available half-stock before the population cap of one matters. -/
example {m : Model Unit} (hm : m.Valid) {P : Program Unit}
    (hp : Feasible m (fun _ => 1) (fun _ => 1 / 2) P) {t : ℝ} (ht : 0 ≤ t) :
    doses (P.rate ()) t ≤ min t (1 / 2) := by
  have h := hp.total_le_fullEffort hm (flatStock_effort (1 / 2) (by norm_num)) ht
  rw [stockRate_doses (by norm_num : (0 : ℝ) ≤ 1 / 2) ht] at h
  simpa using h.trans (min_le_left _ _)

/-- The resource part of `Feasible` is the companion module's constraint, so its redirection
of doses to one group (equations (32)–(33) there) keeps capacity, supply and group sizes. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] {m : Model ι} {A B : ℝ → ℝ} {P : Program ι}
    (hP : Feasible m A B P) (v : ι) (hv : 0 ≤ m.size v) :
    Domains.Biology.Epidemiology.VaccinationPriority.Feasible m.size A B
      (Domains.Biology.Epidemiology.VaccinationPriority.redirect v (m.size v) P.rate) :=
  hP.resources.redirect v hv

/-- At zero cumulative standard effort the initial derivative is size times per-capita rate. -/
example (n u : ℝ) : HasDerivAt (fun t => standardDoses n (u * t)) (n * u) 0 := by
  simpa [standardDoses] using
    hasDerivAt_standardDoses n ((hasDerivAt_id (0 : ℝ)).const_mul u)

/-- An increase in vaccinated removals is compatible with weakly lower terminal burden. -/
example (a b d : ℝ) (hd : 0 ≤ d) (w : Weights Unit) :
    burden w (endpoint a (b + d)) ≤ burden w (endpoint (a + d) b) := by
  apply burden_le_of_terminal_comparison
  · intro _; change a ≤ a + d; linarith
  · intro _; change a + (b + d) ≤ a + d + b; linarith

/-- With zero group weights and the cost `|finalDoses ()|`, zero final doses achieve the
minimum. Transfer it to a second feasible program without assuming either program is optimal. -/
example {m : Model Unit} {A B : ℝ → ℝ} {P Q : Program Unit}
    (hp : Feasible m A B P) (hq : Feasible m A B Q) (hzero : P.finalDoses () = 0)
    (hsame : Q.finalDoses = P.finalDoses) :
    let w : Weights Unit :=
      ⟨fun _ => 0, fun _ => 1, fun _ => le_rfl, fun _ => ⟨zero_le_one, le_rfl⟩⟩
    Optimal m A B (fun V => burden w V + |V.finalDoses ()|) Q := by
  dsimp only
  refine optimal_of_same_finalDoses _ (fun d => |d ()|) ?_ hq hsame ?_
  · refine ⟨hp, isMinOn_iff.mpr fun V _ => ?_⟩
    simp [burden, hzero]
  · simp [burden]

/-! ### The small-group family -/

/-- Two groups in which vaccinated members are *more* susceptible than unvaccinated ones
(`betaVU > betaUU`). The source's printed constraint (18) allows this, but its proofs use the
opposite comparison, so the rate conditions refuse it. -/
private def adverseGroup : Model Bool where
  size b := if b then 0 else 1
  initialS b := if b then 0 else 1 / 2
  initialI b := if b then 0 else 1 / 2
  betaUU _ _ := 1
  betaUV _ _ := 1
  betaVU _ _ := 2
  betaVV _ _ := 0
  muU _ := 1
  muV _ := 2

example : ¬ adverseGroup.Rates := fun h => by
  have h' := (h.protection true false).2.2.2.2
  norm_num [adverseGroup] at h'

/-- Two groups, of which `true` is the one to shrink, with locally effective vaccination:
vaccinated sources and recipients both halve transmission. -/
private def twoGroup : Model Bool where
  size b := if b then 0 else 1
  initialS b := if b then 0 else 1 / 2
  initialI b := if b then 0 else 1 / 2
  betaUU _ _ := 1
  betaUV _ _ := 1 / 2
  betaVU _ _ := 1 / 2
  betaVV _ _ := 1 / 4
  muU _ := 1
  muV _ := 2

example : twoGroup.Rates :=
  ⟨fun _ _ => by norm_num [twoGroup], fun _ => by norm_num [twoGroup]⟩

example : zeroModel.Rates := Model.Valid.rates (by constructor <;> simp [zeroModel])

/-- A member of the small-group family keeps the rate conditions but, with sizes summing to
`3 / 2`, is not valid: the rate conditions are strictly weaker than `Model.Valid`. -/
example : (twoGroup.smallGroup true (1 / 2) (1 / 2)).Rates ∧
    ¬ (twoGroup.smallGroup true (1 / 2) (1 / 2)).Valid := by
  refine ⟨Model.Rates.smallGroup true _ _ ⟨fun _ _ => by norm_num [twoGroup],
    fun _ => by norm_num [twoGroup]⟩, fun h => ?_⟩
  have h' := h.normalized
  norm_num [twoGroup] at h'

/-- Shrinking group `true` sets its size and initial data from `σ` and `ε` and leaves the other
group alone. -/
example (ε : ℝ) : (twoGroup.smallGroup true (1 / 4) ε).size true = ε ∧
    (twoGroup.smallGroup true (1 / 4) ε).size false = 1 ∧
    (twoGroup.smallGroup true (1 / 4) ε).initialS true = 1 / 4 * ε ∧
    (twoGroup.smallGroup true (1 / 4) ε).initialI true = 3 / 4 * ε ∧
    (twoGroup.smallGroup true (1 / 4) ε).initialI false = 1 / 2 ∧
    (twoGroup.smallGroup true (1 / 4) ε).betaVU = twoGroup.betaVU := by
  norm_num [twoGroup]

/-- At `ε = 0` the shrunken group is empty, for every `σ`. -/
example (σ : ℝ) : (twoGroup.smallGroup true σ 0).size true = 0 ∧
    (twoGroup.smallGroup true σ 0).initialS true = 0 ∧
    (twoGroup.smallGroup true σ 0).initialI true = 0 := by
  simp

/-- With the other size fixed the family does not keep the normalization (19). -/
example : ∑ b, (twoGroup.smallGroup true (1 / 2) (1 / 2)).size b = 3 / 2 := by
  norm_num [twoGroup]

example (σ ε : ℝ) :
    (twoGroup.smallGroup true σ ε).initialS true + (twoGroup.smallGroup true σ ε).initialI true =
      ε := by
  simpa using Model.smallGroup_initial_add twoGroup true σ ε

/-- A record that is not admissible may carry a negative count; its final size truncates it,
so `Admissible.finalSize_unvaccinated` needs admissibility. -/
example (b : ℝ) : ((endpoint (-1) b).finalSize ()).unvaccinated = 0 := by
  simp [Program.finalSize, endpoint]

/-- With one group the rescaled objective is that group's weighted final size divided by `ε`. -/
example (a b ε : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (p κ : Unit → ℝ) :
    objective () ε p κ (endpoint a b).finalSize = (a + κ () * b) / ε := by
  simp [objective, background, FinalSize.burden, Program.finalSize, endpoint, ha, hb]

/-- Terminal records for two groups: one and two unvaccinated removals, no breakthrough. -/
private def twoRecord : Program Bool where
  rate _ _ := 0
  path _ _ := ⟨0, 0, 0, 0, 0, 0⟩
  removed b := if b then 1 else 2
  removedV _ := 0
  finalDoses _ := 0

/-- With two groups the small group `true` has weight `1 / ε` and the other group its weight
`p false`. -/
example (ε : ℝ) (p κ : Bool → ℝ) :
    objective true ε p κ twoRecord.finalSize = 1 / ε + p false * 2 := by
  norm_num [objective, background, FinalSize.burden, Program.finalSize, twoRecord]

end

end DomainsTest.Biology.Epidemiology.VaccinationEffort
