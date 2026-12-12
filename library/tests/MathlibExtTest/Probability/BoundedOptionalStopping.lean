/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BoundedOptionalStopping

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology

namespace MathlibExtTest.Probability.BoundedOptionalStopping

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m} [SigmaFiniteFiltration μ ℱ]
  {f : ℕ → Ω → ℝ} {L M : Ω → ℕ∞}

/-- The submartingale conditional inequality restates with the exact public
signature. -/
example (hsub : Submartingale f ℱ μ)
    (hL : IsStoppingTime ℱ L) (hM : IsStoppingTime ℱ M) (hLM : L ≤ M)
    {N : ℕ} (hbdd : ∀ ω, M ω ≤ N)
    [SigmaFinite (μ.trim hL.measurableSpace_le)] :
    stoppedValue f L ≤ᵐ[μ] μ[stoppedValue f M | hL.measurableSpace] :=
  hsub.stoppedValue_le_condExp_stoppedValue hL hM hLM hbdd

/-- The supermartingale conditional inequality restates with the exact public
signature. -/
example (hsup : Supermartingale f ℱ μ)
    (hL : IsStoppingTime ℱ L) (hM : IsStoppingTime ℱ M) (hLM : L ≤ M)
    {N : ℕ} (hbdd : ∀ ω, M ω ≤ N)
    [SigmaFinite (μ.trim hL.measurableSpace_le)] :
    μ[stoppedValue f M | hL.measurableSpace] ≤ᵐ[μ] stoppedValue f L :=
  hsup.condExp_stoppedValue_le_stoppedValue hL hM hLM hbdd

/-- Taking `L = M`: the stopped value at a bounded stopping time is almost
surely at most its own conditional expectation given `ℱ_τ` (in fact equal
to it, since it is `ℱ_τ`-measurable). -/
example (hsub : Submartingale f ℱ μ)
    {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ)
    {N : ℕ} (hbdd : ∀ ω, τ ω ≤ N)
    [SigmaFinite (μ.trim hτ.measurableSpace_le)] :
    stoppedValue f τ ≤ᵐ[μ] μ[stoppedValue f τ | hτ.measurableSpace] :=
  hsub.stoppedValue_le_condExp_stoppedValue hτ hτ le_rfl hbdd

/-- For a martingale, the two inequalities combine to the optional-sampling
equality `stoppedValue f L =ᵐ[μ] μ[stoppedValue f M | ℱ_L]`, recovering
Mathlib's `stoppedValue_ae_eq_condExp_of_le` in the bounded case. -/
example (hmart : Martingale f ℱ μ)
    (hL : IsStoppingTime ℱ L) (hM : IsStoppingTime ℱ M) (hLM : L ≤ M)
    {N : ℕ} (hbdd : ∀ ω, M ω ≤ N)
    [SigmaFinite (μ.trim hL.measurableSpace_le)] :
    stoppedValue f L =ᵐ[μ] μ[stoppedValue f M | hL.measurableSpace] :=
  (hmart.submartingale.stoppedValue_le_condExp_stoppedValue hL hM hLM hbdd).antisymm
    (hmart.supermartingale.condExp_stoppedValue_le_stoppedValue hL hM hLM hbdd)

/-- Concrete instance: the constant process `fun _ => c` is a martingale, so
the inequality applies to it at any two bounded stopping times. -/
example (c : ℝ)
    (hL : IsStoppingTime ℱ L) (hM : IsStoppingTime ℱ M) (hLM : L ≤ M)
    {N : ℕ} (hbdd : ∀ ω, M ω ≤ N)
    [SigmaFinite (μ.trim hL.measurableSpace_le)] :
    stoppedValue (fun _ : ℕ => fun _ : Ω => c) L ≤ᵐ[μ]
      μ[stoppedValue (fun _ : ℕ => fun _ : Ω => c) M | hL.measurableSpace] :=
  (martingale_const ℱ μ c).submartingale.stoppedValue_le_condExp_stoppedValue
    hL hM hLM hbdd

/-- Concrete instance with constant stopping times: for the constant process,
stopped values are both `c`, and the inequality is `c ≤ᵐ[μ] μ[c | ℱ_0]`. -/
example (c : ℝ) {N : ℕ} :
    stoppedValue (fun _ : ℕ => fun _ : Ω => c) (fun _ => ((0 : ℕ) : ℕ∞)) ≤ᵐ[μ]
      μ[stoppedValue (fun _ : ℕ => fun _ : Ω => c) (fun _ => ((N : ℕ) : ℕ∞)) |
        (isStoppingTime_const ℱ 0).measurableSpace] :=
  (martingale_const ℱ μ c).submartingale.stoppedValue_le_condExp_stoppedValue
    (isStoppingTime_const ℱ 0) (isStoppingTime_const ℱ N)
    (fun _ => Nat.cast_le.mpr (Nat.zero_le N)) (fun _ => le_rfl)

-- One atom carries the whole law. The stop is one on that atom and infinite on the null atom,
-- so no pointwise finite bound can be supplied to the elementary optional stopping theorem.
private abbrev atomStop (b : Bool) : WithTop ℕ := if b then ⊤ else 1

private lemma atomStop_ae_le : ∀ᵐ b ∂Measure.dirac false, atomStop b ≤ (2 : WithTop ℕ) := by
  rw [ae_dirac_eq]; exact (by decide : (1 : WithTop ℕ) ≤ 2)

example : ¬ ∃ k : ℕ, ∀ b, atomStop b ≤ k := by
  rintro ⟨k, hk⟩
  simpa [atomStop] using hk true

-- The deterministic drift X_n = n gives strict inequalities 0 < 1 < 2 here.
example : let X := fun (n : ℕ) (_ : Bool) ↦ (n : ℝ)
    let P := Measure.dirac false
    Integrable (stoppedValue X atomStop) P ∧
      (∫ b, X 0 b ∂P) ≤ ∫ b, stoppedValue X atomStop b ∂P ∧
      (∫ b, stoppedValue X atomStop b ∂P) ≤ ∫ b, X 2 b ∂P := by
  intro X P
  let F := Filtration.const ℕ (inferInstance : MeasurableSpace Bool) le_rfl
  have hX : Submartingale X F P := by
    refine submartingale_of_setIntegral_le (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ integrable_const _) (fun i j hij s _ ↦ ?_)
    exact integral_mono (integrable_const _) (integrable_const _)
      (fun _ ↦ (Nat.cast_le.mpr hij : (i : ℝ) ≤ j))
  have hN : IsStoppingTime F atomStop := by
    intro i
    change MeasurableSet {b : Bool | atomStop b ≤ ↑i}
    exact Set.toFinite _ |>.measurableSet
  exact hX.integral_stoppedValue_bounds hN atomStop_ae_le

example : (∫ b, stoppedValue (fun (n : ℕ) (_ : Bool) ↦ (n : ℝ)) atomStop b
    ∂Measure.dirac false) = 1 := by
  rw [integral_dirac]
  change (((WithTop.some 1 : WithTop ℕ).untopA : ℕ) : ℝ) = 1
  simp [WithTop.untopA]

-- A time bounded almost surely by zero has the initial expectation, including on an
-- incomplete probability space: the upper and lower bounds coincide.
omit [SigmaFiniteFiltration μ ℱ] in
example (hX : Submartingale f ℱ μ) {N : Ω → WithTop ℕ} (hN : IsStoppingTime ℱ N)
    (hb : ∀ᵐ ω ∂μ, N ω ≤ 0) : (∫ ω, stoppedValue f N ω ∂μ) = ∫ ω, f 0 ω ∂μ := by
  obtain ⟨_, hlo, hhi⟩ := hX.integral_stoppedValue_bounds (k := 0) hN hb
  exact hhi.antisymm hlo

end MathlibExtTest.Probability.BoundedOptionalStopping
