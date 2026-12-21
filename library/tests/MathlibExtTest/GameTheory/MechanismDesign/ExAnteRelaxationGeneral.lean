/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.GeneralAuction
import Mathlib.Tactic.NormNum

/-! # Clients for the general-law ex ante bounds

* The single-agent bound on a point mass at `1` with the posted price `1`, buying at equality.
* The cutoff conventions on the same allocation: a nonempty level set has a real cutoff, an empty
  one has extended cutoff `⊤` and real cutoff `0`; the hypotheses of the level-set lemmas are
  needed (a constant allocation, a nonmonotone allocation).
* The zero-type participation hypothesis is needed: charging `1` and never allocating to a
  value-`0` bidder violates the bound.
* The per-bidder bound does not need ex post feasibility; the summed bound does.
* The raw curve at `q = 0`: every price is accepted with probability at least `0`.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

/-- Posting price `1`, buying at equality. -/
private noncomputable def atOne (t : ℝ) : ℝ := if 1 ≤ t then 1 else 0

private theorem isIncentiveCompatibleOn_atOne (b : ℝ) :
    IsIncentiveCompatibleOn atOne atOne 0 b := by
  intro s _ t _
  unfold truthfulUtility atOne
  split_ifs <;> linarith

-- A point mass at `1` (an atom, not a density): the price `1` sells with probability one and the
-- bound `∫ P ≤ R (∫ Q)` holds with the curve `R q = q`, here with equality `1 ≤ 1`.
example : ∫ t, atOne t ∂(Measure.dirac (1 : ℝ)) ≤ (fun q : ℝ => q)
    (∫ t, atOne t ∂(Measure.dirac (1 : ℝ))) :=
  integral_payment_le_of_concave_general (by simp) isIncentiveCompatibleOn_atOne
    (fun t _ => by unfold atOne; split_ifs <;> norm_num)
    (by norm_num [truthfulUtility, atOne]) (integrable_dirac ENNReal.coe_lt_top)
    (concaveOn_id (convex_Icc 0 1)) fun c _ q hq hcq => by
      rcases eq_or_lt_of_le hq.1 with h | h
      · rw [← h]; simp
      · -- the atom accepts `c` only if `c ≤ 1`
        have hc : c ≤ 1 := by
          by_contra hc
          push Not at hc
          have : (Measure.dirac (1 : ℝ)).real (Ici c) = 0 := by
            simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici,
              Set.indicator, not_le.2 hc]
          linarith
        show c * q ≤ q
        nlinarith [hq.1]

example : ∫ t, atOne t ∂(Measure.dirac (1 : ℝ)) = 1 := by
  simp [atOne]

/-! ### Cutoffs of the posted price `1` -/

-- At level `1 / 2` the level set `{s ≥ 0 | 1 / 2 < atOne s}` is `[1, ∞)`: both cutoffs are `1`.
private theorem cutoffE_atOne_half : cutoffE atOne (1 / 2) = ENNReal.ofReal 1 := by
  refine le_antisymm (cutoffE_le zero_le_one (by norm_num [atOne])) ?_
  refine le_iInf₂ fun s hs => ENNReal.ofReal_le_ofReal ?_
  by_contra h
  have h2 := hs.2
  simp only [atOne, show ¬ (1 ≤ s) from h, ite_false] at h2
  norm_num at h2

example : cutoff atOne (1 / 2) = 1 := by
  rw [cutoff, cutoffE_atOne_half, ENNReal.toReal_ofReal zero_le_one]

-- At level `1` the strict level set is empty: the extended cutoff is `⊤`, the real cutoff `0`.
private theorem cutoffE_atOne_one : cutoffE atOne 1 = ⊤ := by
  refine iInf₂_eq_top.2 fun s hs => absurd hs.2 ?_
  unfold atOne
  split_ifs <;> norm_num

example : cutoff atOne 1 = 0 := by rw [cutoff, cutoffE_atOne_one, ENNReal.toReal_top]

-- The real cutoff `0` of the empty level set is not a lower bound attained by the level set.
example : ¬ ∃ s, 0 ≤ s ∧ (1 : ℝ) < atOne s := fun ⟨s, _, hs⟩ => by
  unfold atOne at hs; split_ifs at hs <;> norm_num at hs

/-! ### The hypotheses of the level-set lemmas -/

-- `exists_lt_of_cutoff_lt` needs a nonempty level set: for the constant allocation `1 / 2` at the
-- level `3 / 4`, the real cutoff is `0 < 1`, yet no point of the level set lies below `1`.
example : cutoffE (fun _ : ℝ => (1 / 2 : ℝ)) (3 / 4) = ⊤ ∧
    cutoff (fun _ : ℝ => (1 / 2 : ℝ)) (3 / 4) < 1 ∧
    ¬ ∃ s', 0 ≤ s' ∧ (3 / 4 : ℝ) < (fun _ : ℝ => (1 / 2 : ℝ)) s' ∧ s' < 1 := by
  have htop : cutoffE (fun _ : ℝ => (1 / 2 : ℝ)) (3 / 4) = ⊤ :=
    iInf₂_eq_top.2 fun s hs => absurd hs.2 (by norm_num)
  refine ⟨htop, ?_, fun ⟨_, _, h, _⟩ => by norm_num at h⟩
  rw [cutoff, htop, ENNReal.toReal_top]
  norm_num

-- `volume_real_levelSet_inter_Ioc` needs monotonicity: for the allocation equal to `1` on `(0, 1)`
-- and `0` elsewhere, at level `1 / 2` and `t = 2`, the level set meets `(0, 2]` in length `1`
-- although `1 / 2 < Qt 2` fails.
example : volume.real ({s | (1 / 2 : ℝ) < (Ioo (0 : ℝ) 1).indicator 1 s} ∩ Ioc 0 2) = 1 ∧
    ¬ (1 / 2 : ℝ) < (Ioo (0 : ℝ) 1).indicator 1 2 := by
  have hset : {s | (1 / 2 : ℝ) < (Ioo (0 : ℝ) 1).indicator 1 s} ∩ Ioc 0 2 = Ioo 0 1 := by
    ext s
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_Ioo, Set.indicator, Pi.one_apply]
    constructor
    · rintro ⟨h, -⟩
      split_ifs at h with hs
      · exact hs
      · norm_num at h
    · intro hs
      refine ⟨by simp only [hs]; norm_num, hs.1, by linarith [hs.2]⟩
  refine ⟨by rw [hset, Real.volume_real_Ioo_of_le zero_le_one, sub_zero], ?_⟩
  simp [Set.indicator]

/-! ### The zero type's participation constraint -/

-- A value-`0` bidder who never receives the item and pays `1` at every report: the rule is
-- incentive compatible on `[0, ∞)` (every report gives utility `-1`), allocates in `[0, 1]`, has
-- an integrable payment, and `R = 0` is concave and lies above every feasible posted price of the
-- point mass at `0`. Only the zero type's utility `-1 < 0` fails, and so does the conclusion.
example : (∀ b, IsIncentiveCompatibleOn (fun _ => 0) (fun _ => 1) 0 b) ∧
    truthfulUtility (fun _ => 0) (fun _ => 1) 0 < 0 ∧
    Integrable (fun _ : ℝ => (1 : ℝ)) (Measure.dirac 0) ∧
    (∀ c, 0 ≤ c → ∀ q ∈ Icc (0 : ℝ) 1, q ≤ (Measure.dirac (0 : ℝ)).real (Ici c) →
      c * q ≤ (fun _ : ℝ => (0 : ℝ)) q) ∧
    ¬ (∫ _, (1 : ℝ) ∂(Measure.dirac (0 : ℝ)) ≤
      (fun _ : ℝ => (0 : ℝ)) (∫ _, (0 : ℝ) ∂(Measure.dirac (0 : ℝ)))) := by
  refine ⟨fun b s _ t _ => by simp [truthfulUtility], by simp [truthfulUtility],
    integrable_const _, fun c hc q hq hcq => ?_, by simp⟩
  rcases eq_or_lt_of_le hc with h | h
  · rw [← h]; simp
  · have : (Measure.dirac (0 : ℝ)).real (Ici c) = 0 := by
      simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici, Set.indicator, not_le.2 h]
    have hq0 : q = 0 := le_antisymm (this ▸ hcq) hq.1
    simp [hq0]

/-! ### Per-bidder versus summed bounds -/

/-- Two bidders with values `1`, each offered the price `1`: both buy, so the rule is not ex post
feasible. -/
private noncomputable abbrev twoOnes : Fin 2 → Measure ℝ := fun _ => Measure.dirac 1

private theorem integral_eval_twoOnes {g : ℝ → ℝ} (hg : Measurable g) (i : Fin 2) :
    ∫ t, g (t i) ∂(Measure.pi twoOnes) = g 1 := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable,
    (measurePreserving_eval twoOnes i).map_eq]
  simp

private theorem measurable_atOne : Measurable atOne :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

private theorem integrable_atOne_eval (i : Fin 2) :
    Integrable (fun t : Fin 2 → ℝ => atOne (t i)) (Measure.pi twoOnes) :=
  Integrable.of_bound (C := 1) (measurable_atOne.comp (measurable_pi_apply i)).aestronglyMeasurable
    (ae_of_all _ fun t => by unfold atOne; split_ifs <;> norm_num)

private theorem interim_twoOnes (i : Fin 2) (s : ℝ) :
    interimAlloc (Measure.pi twoOnes) (fun t i => atOne (t i)) i s = atOne s := by
  simp [interimAlloc]

private theorem interimPayment_twoOnes (i : Fin 2) (s : ℝ) :
    interimPayment (Measure.pi twoOnes) (fun t i => atOne (t i)) i s = atOne s := by
  simp [interimPayment]

private theorem atOne_majorized (c : ℝ) (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1)
    (hcq : q ≤ (Measure.dirac (1 : ℝ)).real (Ici c)) : c * q ≤ q := by
  rcases eq_or_lt_of_le hq.1 with h | h
  · rw [← h]; simp
  · have hc : c ≤ 1 := by
      by_contra hc
      push Not at hc
      have : (Measure.dirac (1 : ℝ)).real (Ici c) = 0 := by
        simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici,
          Set.indicator, not_le.2 hc]
      linarith
    nlinarith [hq.1]

-- The per-bidder bound applies: each bidder pays `1 ≤ R (1) = 1` for the curve `R q = q`.
example (i : Fin 2) : ∫ t, atOne (t i) ∂(Measure.pi twoOnes) ≤
    (fun q : ℝ => q) (∫ t, atOne (t i) ∂(Measure.pi twoOnes)) :=
  integral_payment_le_revenueBound_general twoOnes (p := fun t i => atOne (t i))
    (x := fun t i => atOne (t i)) (R := fun _ q => q) (fun _ => by simp)
    (fun i => measurable_atOne.comp (measurable_pi_apply i))
    (fun t i => by unfold atOne; split_ifs <;> norm_num)
    integrable_atOne_eval
    (fun i b => by
      rw [show interimAlloc (Measure.pi twoOnes) (fun t i => atOne (t i)) i = atOne from
          funext (interim_twoOnes i),
        show interimPayment (Measure.pi twoOnes) (fun t i => atOne (t i)) i = atOne from
          funext (interimPayment_twoOnes i)]
      exact isIncentiveCompatibleOn_atOne b)
    (fun i => by
      rw [truthfulUtility, interim_twoOnes, interimPayment_twoOnes]
      norm_num [atOne])
    (fun _ => concaveOn_id (convex_Icc 0 1))
    (fun _ c _ q hq hcq => atOne_majorized c q hq hcq) i

-- The summed bound needs ex post feasibility: the rule sells two units, its revenue is `2`, and
-- the ex ante revenue of the curves `R q = q` is at most `1`.
example : ¬ (∀ t : Fin 2 → ℝ, ∑ i, atOne (t i) ≤ 1) ∧
    ∫ t, ∑ i, atOne (t i) ∂(Measure.pi twoOnes) = 2 ∧
    exAnteRevenue (fun (_ : Fin 2) (q : ℝ) => q) ≤ 1 := by
  refine ⟨fun h => ?_, ?_, exAnteRevenue_le fun q hq => hq.2⟩
  · have := h fun _ => 1
    norm_num [Fin.sum_univ_two, atOne] at this
  · rw [integral_finsetSum _ fun i _ => integrable_atOne_eval i, Fin.sum_univ_two,
      integral_eval_twoOnes measurable_atOne,
      integral_eval_twoOnes measurable_atOne]
    norm_num [atOne]

/-! ### The raw curve at `q = 0` -/

-- At `q = 0` every price is accepted with probability at least `0`: the price set is `ℝ`, which
-- is not bounded above, and the raw curve is `0`. The concave constant curve `1` also lies above
-- every feasible posted price of the point mass at `1`, with value `1` at `q = 0`.
example : {v : ℝ | (0 : ℝ) ≤ (Measure.dirac (1 : ℝ)).real (Ici v)} = univ ∧
    ¬ BddAbove (univ : Set ℝ) ∧
    (0 : ℝ) * sSup {v : ℝ | (0 : ℝ) ≤ (Measure.dirac (1 : ℝ)).real (Ici v)} = 0 ∧
    ∀ c, 0 ≤ c → ∀ q ∈ Icc (0 : ℝ) 1, q ≤ (Measure.dirac (1 : ℝ)).real (Ici c) →
      c * q ≤ (fun _ : ℝ => (1 : ℝ)) q :=
  ⟨eq_univ_of_forall fun _ => measureReal_nonneg, not_bddAbove_univ, zero_mul _,
    fun c _ q hq hcq => (atOne_majorized c q hq hcq).trans hq.2⟩
