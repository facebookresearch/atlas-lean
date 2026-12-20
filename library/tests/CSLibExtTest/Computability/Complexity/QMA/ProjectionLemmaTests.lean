/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.ProjectionLemma

/-!
# Tests: the projection lemma
-/

@[expose] public section

set_option autoImplicit false

namespace CslibTest.Complexity.Classes.QMA.ProjectionLemmaTests

open scoped Matrix
open Cslib.Complexity.Classes.QMA

/-- With no perturbation, the projection lemma recovers positivity of the form of a gapped
Hermitian matrix. -/
example {ι : Type*} [Fintype ι] (H2 : Matrix ι ι ℂ) (hH2 : H2.IsHermitian) {J : ℝ}
    (hJ : 0 < J)
    (hgap : ∀ x : ι → ℂ, (∀ y : ι → ℂ, H2 *ᵥ y = 0 → star y ⬝ᵥ x = 0) →
      J * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (H2 *ᵥ x)).re) (x : ι → ℂ) :
    0 ≤ (star x ⬝ᵥ ((0 + H2) *ᵥ x)).re := by
  have h := projection_lemma (K := 0) (e := 0) 0 H2 hH2 le_rfl (by linarith) le_rfl
    (fun x => by simp) hgap (fun x _ => by simp) x
  simpa using h

/-- The hypothesis $e \le K$ cannot be dropped: for the $1 \times 1$ matrices $H_1 = 0$ and
$H_2 = 1$, with $J = 1$, $K = 0$ and $e = 2$, every other hypothesis holds (the null space of $H_2$
is zero), but the conclusion fails at $x = 1$. -/
example :
    let H1 : Matrix Unit Unit ℂ := 0
    let H2 : Matrix Unit Unit ℂ := 1
    H2.IsHermitian ∧ (0 : ℝ) ≤ 0 ∧ 2 * (0 : ℝ) < 1 ∧
    (∀ x : Unit → ℂ, (star (H1 *ᵥ x) ⬝ᵥ (H1 *ᵥ x)).re ≤ 0 ^ 2 * (star x ⬝ᵥ x).re) ∧
    (∀ x : Unit → ℂ, (∀ y : Unit → ℂ, H2 *ᵥ y = 0 → star y ⬝ᵥ x = 0) →
      1 * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (H2 *ᵥ x)).re) ∧
    (∀ x : Unit → ℂ, H2 *ᵥ x = 0 → 2 * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (H1 *ᵥ x)).re) ∧
    ¬ ((2 - 0 ^ 2 / (1 - 2 * 0)) * (star (fun _ => 1 : Unit → ℂ) ⬝ᵥ (fun _ => 1)).re ≤
      (star (fun _ => 1 : Unit → ℂ) ⬝ᵥ ((H1 + H2) *ᵥ fun _ => 1)).re) := by
  intro H1 H2
  refine ⟨Matrix.isHermitian_one, le_rfl, by norm_num, fun x => by simp [H1], fun x _ => ?_,
    fun x hx => ?_, ?_⟩
  · simp [H2]
  · have hx0 : x = 0 := by simpa [H2] using hx
    simp [hx0]
  · simp [H1, H2, dotProduct]

/-- On the null space of $H_2$, the form of $H_1 + H_2$ is that of $H_1$. -/
example {ι : Type*} [Fintype ι] (H1 H2 : Matrix ι ι ℂ) (x : ι → ℂ) (hx : H2 *ᵥ x = 0) :
    (star x ⬝ᵥ ((H1 + H2) *ᵥ x)).re = (star x ⬝ᵥ (H1 *ᵥ x)).re :=
  projection_lemma_eq_of_mulVec_eq_zero H1 H2 hx

end CslibTest.Complexity.Classes.QMA.ProjectionLemmaTests
