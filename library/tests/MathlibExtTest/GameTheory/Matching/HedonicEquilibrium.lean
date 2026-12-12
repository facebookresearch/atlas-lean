/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.HedonicEquilibrium
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-! # Tests for hedonic price equilibria

* The extended distributions of buyer and seller types are probability measures, and so is the
  assignment of a hedonic equilibrium.
* The subtraction of `EReal` has the source's conventions `(-∞) - (-∞) = -∞` and `∞ - ∞ = -∞`.
* A model on `ℕ` with one buyer type, valuing contract `1` at `1`, and one seller type, producing it
  at cost `2`, satisfies the standing hypotheses and has a hedonic equilibrium in which nobody
  trades, at the price `1` for contract `1`; at the same price, an assignment in which they trade
  contract `1` is not an equilibrium, as the seller would get `-1 < 0`.
* With `u ≤ C` and `v ≥ -C`, the truncated extensions `min ū C` and `max v̄ (-C)` are
  semicontinuous and satisfy the integrability hypothesis with `q = r = C`, the bounded case of the
  module note on hypothesis (6).
-/

namespace MathlibExtTest.GameTheory.Matching.HedonicEquilibrium

open MeasureTheory Set UniformSpace
open MathlibExt.GameTheory.HedonicEquilibrium

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [TopologicalSpace.SeparableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [BorelSpace X] [BorelSpace Y] [BorelSpace Z]

-- The extended distribution of buyer types is a probability measure.
example (M : HedonicModel X Y Z) : M.μ univ = 1 := by
  have := M.isFiniteMeasure_μ₀
  have := M.isFiniteMeasure_ν₀
  rw [M.μ_eq, smul_apply, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, smul_eq_mul, mul_one, ← add_assoc]
  exact ENNReal.inv_mul_cancel (by simp) (by simp [measure_ne_top])

-- The extended distribution of seller types is a probability measure.
example (M : HedonicModel X Y Z) : M.ν univ = 1 := by
  have := M.isFiniteMeasure_μ₀
  have := M.isFiniteMeasure_ν₀
  rw [M.ν_eq, smul_apply, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, smul_eq_mul, mul_one,
    show M.ν₀ univ + (M.μ₀ univ + 1) = M.μ₀ univ + M.ν₀ univ + 1 by ring]
  exact ENNReal.inv_mul_cancel (by simp) (by simp [measure_ne_top])

-- The assignment of a hedonic equilibrium has the total mass of the buyer distribution.
example (M : HedonicModel X Y Z) (α : Measure (X × Y × Z)) (P : Z → EReal)
    (h : IsHedonicEquilibrium M α P) : α univ = M.μ univ := by
  rw [← h.2.1, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]

-- The conventions of the source for differences of infinite values.
example : (⊥ : EReal) - ⊥ = ⊥ := EReal.bot_sub _
example : (⊤ : EReal) - ⊤ = ⊥ := EReal.sub_top _

-- A model on `ℕ`: buyer type `1` values contract `1` at `1`, seller type `1` produces it at cost
-- `2`, and other types and contracts take no part.
private noncomputable def u (x z : ℕ) : EReal :=
  if z = 0 then 0 else if x = 0 then ⊥ else if z = 1 then ((1 : ℝ) : EReal) else ⊥
private noncomputable def v (y z : ℕ) : EReal :=
  if z = 0 then 0 else if y = 0 then ⊤ else if z = 1 then ((2 : ℝ) : EReal) else ⊤

-- Arithmetic in `EReal`.
private theorem one_sub_two : (1 : EReal) - ((2 : ℝ) : EReal) < 0 := by
  rw [← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  norm_num

private theorem one_sub_one' : (1 : EReal) - 1 ≤ 0 := by
  rw [← EReal.coe_one, ← EReal.coe_sub]
  simp

private theorem one_lt_top' : (1 : EReal) < ⊤ := by
  simpa using EReal.coe_lt_top 1

private theorem one_le_two' : (1 : EReal) ≤ ((2 : ℝ) : EReal) := by
  rw [← EReal.coe_one, EReal.coe_le_coe_iff]
  norm_num

-- Every contract other than `0` gives a negative or no surplus.
private theorem surplus_neg (x y z : ℕ) (hz : z ≠ 0) : u x z - v y z < 0 := by
  unfold u v
  simp only [hz, ↓reduceIte]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases h1 : z = 1 <;>
    simp [hx, hy, h1, one_sub_two]

private theorem surplus_le (x y z : ℕ) : u x z - v y z ≤ u x 0 - v y 0 := by
  by_cases hz : z = 0
  · rw [hz]
  · exact (surplus_neg x y z hz).le.trans (by simp [u, v])

-- `ℕ` is complete, so its completion maps back onto it.
private noncomputable def ext : Completion ℕ → ℕ := Completion.extension id

private theorem ext_coe (n : ℕ) : ext n = n := Completion.extension_coe uniformContinuous_id n

private theorem continuous_ext : Continuous ext := Completion.continuous_extension

private noncomputable def model : HedonicModel ℕ ℕ ℕ where
  nullX := 0
  nullY := 0
  nullZ := 0
  isOpen_singleton_nullX := isOpen_discrete _
  isOpen_singleton_nullY := isOpen_discrete _
  isOpen_singleton_nullZ := isOpen_discrete _
  u := u
  v := v
  u_lt_top x z := by unfold u; split_ifs <;> simp [one_lt_top']
  bot_lt_v y z := by unfold v; split_ifs <;> simp
  u_nullX_nullZ := by simp [u]
  u_nullX z hz := by simp [u, hz]
  v_nullY_nullZ := by simp [v]
  v_nullY z hz := by simp [v, hz]
  u_nullZ x := by simp [u]
  v_nullZ y := by simp [v]
  μ₀ := Measure.dirac 1
  ν₀ := Measure.dirac 1
  isFiniteMeasure_μ₀ := inferInstance
  isFiniteMeasure_ν₀ := inferInstance
  μ₀_nullX := by rw [Measure.dirac_apply]; simp
  ν₀_nullY := by rw [Measure.dirac_apply]; simp
  μ := _
  ν := _
  μ_eq := rfl
  ν_eq := rfl
  surplus_attained x y := ⟨0, fun z' => surplus_le x y z'⟩
  isCompact_argmax x y := by
    refine (Set.finite_singleton (0 : ℕ)).isCompact.of_isClosed_subset (isClosed_discrete _) ?_
    intro z hz
    by_contra h
    have := hz 0
    exact absurd (this.trans_lt (surplus_neg x y z h)) (by simp [u, v])
  upperHemicontinuous_argmax := by
    rw [upperHemicontinuous_iff_forall_isOpen]
    intro p t _ hp
    rw [nhds_discrete, Filter.eventually_pure]
    exact hp
  exists_extensions_integrable_bounds := by
    refine ⟨fun p => u (ext p.1) (ext p.2), fun p => v (ext p.1) (ext p.2), fun _ => 0,
      fun _ => 0, ?_, fun x z => by simp [ext_coe], ?_, fun y z => by simp [ext_coe],
      lowerSemicontinuous_const, lowerSemicontinuous_const, integrable_zero _ _ _,
      integrable_zero _ _ _, fun z => ?_⟩
    · exact ((continuous_of_discreteTopology (f := fun q : ℕ × ℕ => u q.1 q.2)).comp
        (continuous_ext.prodMap continuous_ext)).upperSemicontinuous
    · exact ((continuous_of_discreteTopology (f := fun q : ℕ × ℕ => v q.1 q.2)).comp
        (continuous_ext.prodMap continuous_ext)).lowerSemicontinuous
    · simp only [EReal.coe_zero, sub_zero, add_zero, ext_coe]
      refine iSup_le fun x => le_iInf fun y => ?_
      unfold u v
      by_cases hz : z = 0
      · simp [hz]
      · by_cases h1 : z = 1 <;> by_cases hx : ext x = 0 <;> by_cases hy : ext y = 0 <;>
          simp [hz, h1, hx, hy, one_le_two']

-- The price of contract `1` is `1`, between the buyer's value and the seller's cost.
private noncomputable def P (z : ℕ) : EReal := if z = 1 then ((1 : ℝ) : EReal) else 0

-- Nobody trades: buyer `1` and seller `1` stay unmatched, with the remaining mass on the dummies.
private noncomputable def α : Measure (ℕ × ℕ × ℕ) :=
  (3 : ENNReal)⁻¹ • (Measure.dirac (1, 0, 0) + Measure.dirac (0, 1, 0) + Measure.dirac (0, 0, 0))

-- At this price every buyer and every seller has indirect utility `0`.
private theorem U_eq (x : ℕ) : (⨆ z, u x z - P z) = 0 := by
  refine le_antisymm (iSup_le fun z => ?_) (le_iSup_of_le 0 (by simp [u, P]))
  unfold u P
  by_cases hz : z = 0
  · simp [hz]
  · by_cases hx : x = 0 <;> by_cases h1 : z = 1 <;> simp [hz, hx, h1, one_sub_one']

private theorem V_eq (y : ℕ) : (⨆ z, P z - v y z) = 0 := by
  refine le_antisymm (iSup_le fun z => ?_) (le_iSup_of_le 0 (by simp [v, P]))
  unfold v P
  by_cases hz : z = 0
  · simp [hz]
  · by_cases hy : y = 0 <;> by_cases h1 : z = 1 <;> simp [hz, hy, h1, one_sub_two.le]

private theorem isHedonicEquilibrium : IsHedonicEquilibrium model α P := by
  refine ⟨by simp [P, model], ?_, ?_, ?_⟩
  · have hf : Measurable (Prod.fst : ℕ × ℕ × ℕ → ℕ) := measurable_fst
    simp only [α, model, measure_univ]
    rw [Measure.map_smul _ hf.aemeasurable, Measure.map_add _ _ hf,
      Measure.map_add _ _ hf, Measure.map_dirac' hf,
      Measure.map_dirac' hf, Measure.map_dirac' hf,
      show (1 : ENNReal) + 1 + 1 = 3 by norm_num, show (1 : ENNReal) + 1 = 2 by norm_num,
      two_smul, add_assoc]
  · have hf : Measurable (fun p : ℕ × ℕ × ℕ => p.2.1) := measurable_snd.fst
    simp only [α, model, measure_univ]
    rw [Measure.map_smul _ hf.aemeasurable, Measure.map_add _ _ hf,
      Measure.map_add _ _ hf, Measure.map_dirac' hf,
      Measure.map_dirac' hf, Measure.map_dirac' hf,
      show (1 : ENNReal) + 1 + 1 = 3 by norm_num, show (1 : ENNReal) + 1 = 2 by norm_num,
      two_smul]
    congr 1
    abel
  · have hmeas : MeasurableSet {p : ℕ × ℕ × ℕ | p.2.2 = 0} :=
      (measurable_snd.snd) (measurableSet_singleton 0)
    have h0 : ∀ᵐ p ∂α, p.2.2 = 0 := by
      refine Measure.ae_smul_measure ?_ _
      rw [ae_add_measure_iff, ae_add_measure_iff, ae_dirac_iff hmeas,
        ae_dirac_iff hmeas, ae_dirac_iff hmeas]
      exact ⟨⟨rfl, rfl⟩, rfl⟩
    filter_upwards [h0] with p hp _
    refine ⟨?_, ?_⟩
    · change (⨆ z, u p.1 z - P z) = u p.1 p.2.2 - P p.2.2
      rw [U_eq, hp]
      simp [u, P]
    · change (⨆ z, P z - v p.2.1 z) = P p.2.2 - v p.2.1 p.2.2
      rw [V_eq, hp]
      simp [v, P]

-- An assignment in which buyer `1` and seller `1` trade contract `1`.
private noncomputable def αTrade : Measure (ℕ × ℕ × ℕ) :=
  (3 : ENNReal)⁻¹ • (Measure.dirac (1, 1, 1) + (2 : ENNReal) • Measure.dirac (0, 0, 0))

-- At the price `1`, the trade is not an equilibrium: seller `1` would get `1 - 2 < 0 = V 1`.
private theorem not_isHedonicEquilibrium_trade : ¬ IsHedonicEquilibrium model αTrade P := by
  rintro ⟨-, -, -, h⟩
  have hpos : αTrade {((1 : ℕ), (1 : ℕ), (1 : ℕ))} ≠ 0 := by
    simp [αTrade]
  have hmem : ((1 : ℕ), (1 : ℕ), (1 : ℕ)) ∈ αTrade.support := by
    rw [Measure.mem_support_iff_forall]
    intro U hU
    exact lt_of_lt_of_le (pos_iff_ne_zero.2 hpos)
      (measure_mono (singleton_subset_iff.2 (mem_of_mem_nhds hU)))
  have hat : (⨆ z, P z - v 1 z) = P 1 - v 1 1 := by
    by_contra hc
    refine hpos (measure_mono_null ?_ (ae_iff.1 h))
    intro q hq
    rw [mem_singleton_iff] at hq
    subst hq
    intro himp
    exact hc (himp hmem).2
  have h12 : P 1 - v 1 1 = (((1 : ℝ) - 2 : ℝ) : EReal) := by
    rw [EReal.coe_sub]
    simp [P, v]
  rw [V_eq, h12] at hat
  have h0 := EReal.coe_injective (hat.symm.trans EReal.coe_zero.symm)
  norm_num at h0

-- The bounded case of hypothesis (6): truncated extensions are still semicontinuous.
example {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (ubar : A → EReal)
    (vbar : B → EReal) (C : ℝ) (hu : UpperSemicontinuous ubar) (hv : LowerSemicontinuous vbar) :
    UpperSemicontinuous (fun p => min (ubar p) (C : EReal)) ∧
      LowerSemicontinuous (fun p => max (vbar p) ((-C : ℝ) : EReal)) :=
  ⟨hu.inf upperSemicontinuous_const, hv.sup lowerSemicontinuous_const⟩

-- The bounded case of hypothesis (6): the inequality with `q = r = C`.
example {I J : Type*} (a : I → EReal) (b : J → EReal) (C : ℝ) :
    (⨆ i, min (a i) (C : EReal) - (C : EReal)) ≤
      ⨅ j, max (b j) ((-C : ℝ) : EReal) + (C : EReal) := by
  have h1 : ∀ i, min (a i) (C : EReal) - (C : EReal) ≤ 0 := fun i => by
    calc min (a i) (C : EReal) - (C : EReal) ≤ (C : EReal) - (C : EReal) :=
          EReal.sub_le_sub (min_le_right _ _) le_rfl
      _ = 0 := by rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
  have h2 : ∀ j, (0 : EReal) ≤ max (b j) ((-C : ℝ) : EReal) + (C : EReal) := fun j => by
    calc (0 : EReal) = ((-C : ℝ) : EReal) + (C : EReal) := by
          rw [← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
      _ ≤ max (b j) ((-C : ℝ) : EReal) + (C : EReal) := add_le_add_left (le_max_right _ _) _
  exact (iSup_le h1).trans (le_iInf h2)

-- The bounded case of hypothesis (6): a truncated extension still extends a bounded utility.
example {A : Type*} (ubar u : A → EReal) (C : ℝ) (hext : ∀ x, ubar x = u x)
    (hC : ∀ x, u x ≤ C) (x : A) : min (ubar x) (C : EReal) = u x := by
  rw [hext, min_eq_left (hC x)]

end MathlibExtTest.GameTheory.Matching.HedonicEquilibrium
