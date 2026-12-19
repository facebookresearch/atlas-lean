/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.Thermodynamics.KelvinPlanckClausius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `PhyslibExt.Chemistry.Thermodynamics.KelvinPlanckClausius`

Focused nonzero positive test for `kelvinPlanck_iff_clausius` on a concrete two-reservoir
thermodynamic system (`Bool` with $T_{\mathrm{cold}} = 300$, $T_{\mathrm{hot}} = 600$, and
admissible cycles satisfying Clausius's inequality $Q_c / 300 + Q_h / 600 \le 0$), plus a
negative boundary test dropping only `hReservoirPair` (a single-reservoir `Unit` system where
`ClausiusStatement` holds vacuously while `KelvinPlanckStatement` fails).
-/

set_option autoImplicit false

@[expose] public section

namespace PhyslibExtTest.Chemistry.Thermodynamics.KelvinPlanckClausius

open WantedExt.Physics

/-- Positive nonzero test: two reservoirs at $300\,\mathrm{K}$ and $600\,\mathrm{K}$ with
admissible cycles satisfying Clausius's inequality $Q_{\mathrm{cold}}/300 + Q_{\mathrm{hot}}/600
\le 0$. Verifies all hypotheses of `kelvinPlanck_iff_clausius`, the equivalence, and that both
`KelvinPlanckStatement` and `ClausiusStatement` hold. -/
theorem test_kelvinPlanck_iff_clausius_positive :
    let temp : Bool → ℝ := fun b => if b then 600 else 300
    let Cycle := {q : Bool →₀ ℝ // q false / 300 + q true / 600 ≤ 0}
    let heat : Cycle → Bool →₀ ℝ := fun d => d.1
    let work : Cycle → ℝ := fun d => d.1.sum fun _ Q => Q
    (KelvinPlanckStatement heat work ↔ ClausiusStatement temp heat work) ∧
    KelvinPlanckStatement heat work ∧
    ClausiusStatement temp heat work := by
  intro temp Cycle heat work
  have hsum : ∀ q : Bool →₀ ℝ, (q.sum fun _ Q => Q) = q false + q true := fun q => by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp [add_comm]
  have hPos : ∀ r : Bool, 0 < temp r := fun r => by cases r <;> norm_num [temp]
  have hPair : ∃ cold hot : Bool, temp cold < temp hot := ⟨false, true, by norm_num [temp]⟩
  have hFirst : ∀ d : Cycle, work d = (heat d).sum fun _ Q => Q := fun _ => rfl
  have hComp : ∀ d₁ d₂ : Cycle, ∃ d : Cycle,
      heat d = heat d₁ + heat d₂ ∧ work d = work d₁ + work d₂ := fun d₁ d₂ => by
    refine ⟨⟨d₁.1 + d₂.1, ?_⟩, rfl, ?_⟩
    · simp only [Finsupp.coe_add, Pi.add_apply]
      linarith [d₁.2, d₂.2]
    · simp only [work, hsum, Finsupp.coe_add, Pi.add_apply]
      ring
  have hCarnotHeat : ∀ cold hot : Bool, 0 < temp cold → temp cold < temp hot →
      ∀ Qc : ℝ, 0 < Qc → ∃ d : Cycle,
        IsReversibleCarnotCycle temp heat work cold hot d Qc := by
    intro cold hot _ hlt Qc hQc
    cases cold <;> cases hot <;> simp only [temp, ↓reduceIte, Bool.false_eq_true] at hlt
    · norm_num at hlt
    · let q : Bool →₀ ℝ := Finsupp.single true (2 * Qc) - Finsupp.single false Qc
      have hq_adm : q false / 300 + q true / 600 ≤ 0 := by
        simp only [q, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply,
          Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true]
        linarith
      have hneg_adm : (-q) false / 300 + (-q) true / 600 ≤ 0 := by
        simp only [q, Finsupp.coe_neg, Finsupp.coe_sub, Pi.neg_apply, Pi.sub_apply,
          Finsupp.single_apply, Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true]
        linarith
      refine ⟨⟨q, hq_adm⟩, 2 * Qc, ⟨-q, hneg_adm⟩, hQc, by linarith, rfl, ?_, ?_, ?_, rfl, ?_⟩
      · simp only [work, hsum, q, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply,
          Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true]
        ring
      · simp only [work, hsum, q, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply,
          Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true]
        linarith
      · simp only [work, hsum, q, temp, Chemistry.Thermodynamics.carnotEfficiency,
          Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply,
          Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true]
        field_simp [hQc.ne']
        ring
      · simp only [work, hsum, Finsupp.coe_neg, Pi.neg_apply]
        ring
    · norm_num at hlt
    · norm_num at hlt
  have hCarnotWork : ∀ cold hot : Bool, 0 < temp cold → temp cold < temp hot →
      ∀ W : ℝ, 0 < W → ∃ (d : Cycle) (Qc : ℝ),
        IsReversibleCarnotCycle temp heat work cold hot d Qc ∧ work d = W := by
    intro cold hot hTc hlt W hW
    obtain ⟨d, Qh, rev, hQc, hQlt, hd_heat, hd_work, hpos, heff, hrev_h, hrev_w⟩ :=
      hCarnotHeat cold hot hTc hlt W hW
    cases cold <;> cases hot <;> simp only [temp, ↓reduceIte, Bool.false_eq_true] at hlt
    · norm_num at hlt
    · have hQh : Qh = 2 * W := by
        simp only [temp, Chemistry.Thermodynamics.carnotEfficiency, ↓reduceIte,
          Bool.false_eq_true] at heff
        rw [hd_work] at heff
        have hQh_pos : 0 < Qh := lt_trans hQc hQlt
        rw [div_eq_iff hQh_pos.ne'] at heff
        linarith
      refine ⟨d, W, ⟨Qh, rev, hQc, hQlt, hd_heat, hd_work, hpos, heff, hrev_h, hrev_w⟩, ?_⟩
      linarith
    · norm_num at hlt
    · norm_num at hlt
  have hiff := kelvinPlanck_iff_clausius Bool Cycle temp heat work
    hPos hPair hFirst hComp hCarnotHeat hCarnotWork
  have hKP : KelvinPlanckStatement heat work := by
    rintro ⟨d, r, Q, hQ, hd_heat, _⟩
    have hadm := d.2
    change heat d false / 300 + heat d true / 600 ≤ 0 at hadm
    rw [hd_heat] at hadm
    cases r <;> simp only [Finsupp.single_apply, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte] at hadm <;> linarith
  exact ⟨hiff, hKP, hiff.mp hKP⟩

/-- Negative boundary test: dropping only `hReservoirPair` (a single-reservoir `Unit` system with
temperature $300\,\mathrm{K}$ and unrestricted first-law cycles) makes `ClausiusStatement` hold
vacuously while `KelvinPlanckStatement` fails (via `Finsupp.single () 1`), breaking the
equivalence. -/
theorem test_boundary_single_reservoir_breaks_equivalence :
    let temp : Unit → ℝ := fun _ => 300
    let heat : (Unit →₀ ℝ) → Unit →₀ ℝ := id
    let work : (Unit →₀ ℝ) → ℝ := fun d => d.sum fun _ Q => Q
    (∀ r, 0 < temp r) ∧
    (∀ d, work d = (heat d).sum fun _ Q => Q) ∧
    (∀ d₁ d₂, ∃ d, heat d = heat d₁ + heat d₂ ∧ work d = work d₁ + work d₂) ∧
    (∀ cold hot, 0 < temp cold → temp cold < temp hot →
      ∀ Qc : ℝ, 0 < Qc → ∃ d, IsReversibleCarnotCycle temp heat work cold hot d Qc) ∧
    (∀ cold hot, 0 < temp cold → temp cold < temp hot →
      ∀ W : ℝ, 0 < W → ∃ (d : Unit →₀ ℝ) (Qc : ℝ),
        IsReversibleCarnotCycle temp heat work cold hot d Qc ∧ work d = W) ∧
    ClausiusStatement temp heat work ∧
    ¬ KelvinPlanckStatement heat work := by
  intro temp heat work
  have hsum : ∀ d : Unit →₀ ℝ, work d = d () := fun d => by
    change (d.sum fun _ Q => Q) = d ()
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp
  refine ⟨fun _ => by norm_num [temp], fun _ => rfl,
    fun d₁ d₂ => ⟨d₁ + d₂, rfl, by simp [hsum]⟩,
    fun _ _ _ h => by simp [temp] at h,
    fun _ _ _ h => by simp [temp] at h, ?_, ?_⟩
  · rintro ⟨_, cold, hot, _, _, hlt, _, _, _⟩
    simp [temp] at hlt
  · intro hKP
    apply hKP
    refine ⟨Finsupp.single () 1, (), 1, one_pos, rfl, ?_⟩
    simp [hsum]

end PhyslibExtTest.Chemistry.Thermodynamics.KelvinPlanckClausius
