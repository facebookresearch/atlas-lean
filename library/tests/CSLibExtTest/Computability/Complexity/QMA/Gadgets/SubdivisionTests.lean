/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Gadgets.Subdivision

/-!
# Tests: the subdivision perturbation gadget
-/

@[expose] public section

set_option autoImplicit false

namespace CslibTest.Complexity.Classes.QMA.Gadgets.SubdivisionTests

open scoped Matrix Matrix.Norms.L2Operator Kronecker
open Matrix
open Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QMA.SubdivisionGadget

/-- The single-qubit mediator flip is the Pauli matrix $X$. -/
example : mediatorX (0 : Fin 1) (fun _ => 0) (fun _ => 1) = 1 ∧
    mediatorX (0 : Fin 1) (fun _ => 0) (fun _ => 0) = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [mediatorX]
    rw [ite_eq_left_iff]
    intro h; exact absurd (funext fun i => by fin_cases i; rfl) h
  · simp only [mediatorX]
    rw [ite_eq_right_iff]
    intro h; have := congrFun h 0; simp at this

/-- The rational parameters of the coefficient $c = 1/2$ at $t = 1$: the lower square root of
$1/2$ is $1/2$, so $\kappa = 1/2$ and $\Delta = 2 \kappa^2 / c = 1$. -/
example : sqrtLowerRat (1 / 2) = 1 / 2 ∧ ratCoupling (1 / 2) 1 = 1 / 2 ∧
    ratPenalty (1 / 2) 1 = 1 ∧ ratSign (-3) = -1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Single-term version: one mediator qubit, a target $H_{\mathrm{else}} + c A B$. -/
example {W : Type*} [Fintype W] [DecidableEq W] (Helse A B : Matrix W W ℂ) (c s κ Δ : ℝ)
    (hHe : Helse.IsHermitian) (hA : A.IsHermitian) (hB : B.IsHermitian) (hAA : A * A = 1)
    (hBB : B * B = 1) (hAB : A * B = B * A) (hs2 : s ^ 2 = 1) (hs : s * |c| = c)
    (hκ : 2 * κ ^ 2 = |c| * Δ) {h ε : ℝ} (hε : 0 < ε) (hh : ‖Helse‖ ≤ h)
    (hT : threshold 1 1 |c| h ε ≤ Δ) {lamG lam : ℝ}
    (hG : IsLeast {r | ∃ x, (star x ⬝ᵥ x).re = 1 ∧ (star x ⬝ᵥ
      (gadgetHamiltonian (M := 1) Helse (fun _ => A) (fun _ => B) (fun _ => s) (fun _ => κ)
        (fun _ => Δ) *ᵥ x)).re = r} lamG)
    (hT' : IsLeast {r | ∃ x : W → ℂ, (star x ⬝ᵥ x).re = 1 ∧ (star x ⬝ᵥ
      (targetHamiltonian (M := 1) Helse (fun _ => A) (fun _ => B) (fun _ => c) *ᵥ x)).re = r}
      lam) :
    |lamG - (lam - |c|)| ≤ ε := by
  have := abs_groundEnergy_gadget_sub_le_of_threshold (M := 1) Helse (fun _ => A) (fun _ => B)
    (fun _ => c) (fun _ => s) (fun _ => κ) (fun _ => Δ) hHe (fun _ => hA) (fun _ => hB)
    (fun _ => hAA) (fun _ => hBB) (fun _ => hAB) (fun _ => hs2) (fun _ => hs) (fun _ => hκ)
    (Δ₀ := Δ) (ρ := 1) hε zero_le_one (fun _ => le_rfl) (fun _ => by rw [one_mul]) hh
    (by simpa using hT) hG hT'
  simpa using this

/-- The gadget coupling term of mediator $j$ acts on the support of $A_j$ and on $w_j$. -/
example {Q : Type*} [Fintype Q] {S : Set Q} {A : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hA : ActsOn S A) (j : Fin 3) :
    ActsOn (Sum.inl '' S ∪ {Sum.inr j}) (onRegister (A ⊗ₖ mediatorX j)) :=
  (actsOn_gadget_terms hA hA hA j).2.2.1

end CslibTest.Complexity.Classes.QMA.Gadgets.SubdivisionTests
