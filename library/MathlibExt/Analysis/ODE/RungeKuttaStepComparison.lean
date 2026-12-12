/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.RungeKuttaStep
public import MathlibExt.Analysis.ODE.ThetaMethod

/-! # Autonomization and the θ-method in the legal-step semantics

Source: Kressner, <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>, §3.2.
-/

@[expose] public section

namespace MathlibExt.Analysis.ODE.ImplicitRungeKutta

open MetaMathlibExt.ODE (IsThetaStep isThetaStep_one_iff)

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : ButcherTableau s} {f : ℝ → E → E} {t h : ℝ} {y z : E}

/-- With row-sum nodes and consistent weights, the legal augmented steps
are exactly the original legal steps with the new clock `t + h`. This
compares the full output relations and does not require a unique solution.

Derived here by transporting witnesses along the pinned stage and update
identities for autonomization.

Source: Kressner, <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>,
§3.2, discussion of autonomization after Theorem 3.8. -/
theorem ButcherTableau.isStep_autonomize_iff (hc : T.HasRowSumNodes) (hb : T.IsConsistent)
    {z' : ℝ × E} :
    T.IsStep (fun _ => autonomize f) t (t, y) h z' ↔
      z'.1 = t + h ∧ T.IsStep f t y h z'.2 := by
  constructor
  · rintro ⟨G, hG, rfl⟩
    have hg := ((T.isStageSolution_autonomize_iff f t y h hc G).1 hG).2
    rw [T.step_autonomize hc hb hG]
    exact ⟨rfl, ⟨_, hg, rfl⟩⟩
  · rintro ⟨ht, g, hg, hz⟩
    let G : Fin s → ℝ × E := fun i => (t + T.c i * h, g i)
    have hG : T.IsStageSolution (fun _ => autonomize f) t (t, y) h G :=
      (T.isStageSolution_autonomize_iff f t y h hc G).2 ⟨fun _ => rfl, hg⟩
    refine ⟨G, hG, ?_⟩
    rw [T.step_autonomize hc hb hG]
    exact Prod.ext ht.symm hz

/-- A legal autonomous update advances the clock by `h` exactly when the
weights are consistent, at a nonzero step size. This conclusion uses no
row-sum hypothesis and does not assert that an augmented step exists.

Derived here by applying the pinned clock formula to a legal step witness.

Source: Kressner, <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>,
§3.2, discussion after Theorem 3.8. -/
theorem ButcherTableau.isConsistent_iff_clock_of_isStep {z' : ℝ × E}
    (hz : T.IsStep (fun _ => autonomize f) t (t, y) h z') (hh : h ≠ 0) :
    T.IsConsistent ↔ z'.1 = t + h := by
  obtain ⟨G, _, rfl⟩ := hz
  exact (T.fst_step_autonomize_eq_iff f t y h G hh).symm

/-- Implicit Euler in the general tableau has exactly the legal updates of
the pinned θ-method at `θ = 1`, at any step size.

Derived here by identifying the only stage state with the update.

Source: Kressner, <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>,
§3.2, first tableau after Definition 3.7. -/
theorem implicitEulerRK_isStep_iff_theta :
    implicitEulerRK.IsStep f t y h z ↔ IsThetaStep f 1 t h y z := by
  rw [isThetaStep_one_iff]
  constructor
  · rintro ⟨g, hg, hz⟩
    have he : g 0 = y + h • f (t + h) (g 0) := by
      simpa [implicitEulerRK] using hg 0
    have hs : y + h • f (t + h) (g 0) = z := by
      simpa [ButcherTableau.step, implicitEulerRK] using hz
    rw [← he] at hs
    exact hs ▸ he
  · intro hz
    refine ⟨fun _ => z, ?_, ?_⟩
    · intro i
      fin_cases i
      simpa [implicitEulerRK] using hz
    · simpa [ButcherTableau.step, implicitEulerRK] using hz.symm

/-- The implicit trapezoidal tableau is exactly the pinned θ-method at
`θ = 1/2`, including cases with no solutions or with several solutions.

Derived here because its first stage is the old state and its last stage
uses the same coefficients as the update.

Source: Kressner, <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>,
§3.2, third tableau after Definition 3.7. -/
theorem implicitTrapezoidalRK_isStep_iff_theta :
    implicitTrapezoidalRK.IsStep f t y h z ↔ IsThetaStep f (1 / 2) t h y z := by
  have hθ : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  change implicitTrapezoidalRK.IsStep f t y h z ↔
    z = y + h • ((1 - 1 / 2 : ℝ) • f t y + (1 / 2 : ℝ) • f (t + h) z)
  rw [hθ]
  constructor
  · rintro ⟨g, hg, hz⟩
    have h0 : g 0 = y := by simpa [implicitTrapezoidalRK, Fin.sum_univ_two] using hg 0
    have h1 : g 1 = y + h • ((1 / 2 : ℝ) • f t y + (1 / 2 : ℝ) • f (t + h) (g 1)) := by
      simpa [implicitTrapezoidalRK, Fin.sum_univ_two, h0] using hg 1
    have hs : y + h • ((1 / 2 : ℝ) • f t y + (1 / 2 : ℝ) • f (t + h) (g 1)) = z := by
      simpa [ButcherTableau.step, implicitTrapezoidalRK, Fin.sum_univ_two, h0] using hz
    rw [← h1] at hs
    exact hs ▸ h1
  · intro hz
    refine ⟨![y, z], ?_, ?_⟩
    · intro i
      fin_cases i
      · simp [implicitTrapezoidalRK, Fin.sum_univ_two]
      · simpa [implicitTrapezoidalRK, Fin.sum_univ_two] using hz
    · simpa [ButcherTableau.step, implicitTrapezoidalRK, Fin.sum_univ_two] using hz.symm

end MathlibExt.Analysis.ODE.ImplicitRungeKutta
