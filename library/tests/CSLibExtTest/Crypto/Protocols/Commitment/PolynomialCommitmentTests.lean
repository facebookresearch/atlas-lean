/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.Commitment.PolynomialCommitment
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for polynomial commitment schemes

**The plain scheme.** Committing to a polynomial by publishing it, with empty witnesses, gives a
scheme `plain F` over every semiring `F` with decidable equality. It is correct for every degree
bound, including `t = 0`, and both binding advantages are `0` for every adversary, so the family
that uses it at every security parameter is a secure polynomial commitment scheme against all
adversary families with coins in `Unit`: `IsSecure` is satisfiable.

**Hiding is not implied.** The commitment of the plain scheme reveals the polynomial. An adversary
that asks for no evaluation and reads the value at `0` off the commitment wins the hiding
experiment with probability `1`, for every degree bound. So over a finite field the plain scheme is
not unconditionally hiding, and the plain family over `ZMod 2` is not computationally hiding
against all adversary families.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Commitment.PolynomialCommitment.Tests

open Cslib.Crypto.Framework Polynomial

variable (F : Type) [Semiring F] [DecidableEq F]

/-- The plain scheme: no keys, the commitment to `φ` is `φ` itself, a full opening is accepted
when the commitment is the polynomial, and the claim that the commitment takes the value `v` at
`i` is accepted when it does. -/
noncomputable def plain : PolynomialCommitmentScheme F Unit Unit F[X] Unit Unit where
  setup := PMF.pure ((), ())
  commit _ φ := PMF.pure (φ, ())
  verifyPoly _ c φ _ := decide (c = φ)
  createWitness _ _ _ _ := PMF.pure ()
  verifyEval _ c i v _ := decide (c.eval i = v)

/-- **Correctness**: the plain scheme is correct for every degree bound `t`. -/
theorem plain_correct (t : ℕ) : (plain F).Correct t := by
  intro pk sk _ φ _ c d hcd
  simp only [plain, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcd
  obtain ⟨rfl, -⟩ := hcd
  simp [plain]

/-- The degenerate degree bound `t = 0` (constant polynomials) is covered. -/
example : (plain F).Correct 0 := plain_correct F 0

/-- **Perfect polynomial binding**: every adversary has polynomial-binding advantage `0` against
the plain scheme. -/
theorem polyBindingAdvantage_plain {R : Type} (A : BindingAdversary Unit F[X] F[X] Unit R) :
    polyBindingAdvantage (plain F) A = 0 := by
  have hwin : ∀ k r, decide (PolyBindingWin (plain F) k (A.run k r)) = false := by
    intro k r
    simp only [decide_eq_false_iff_not, PolyBindingWin, plain, decide_eq_true_eq]
    rintro ⟨h₁, h₂, hne⟩
    exact hne (h₁.symm.trans h₂)
  have : polyBindingGame (plain F) A = PMF.pure false := by
    simp only [polyBindingGame, hwin]
    rw [show (fun _ : R => false) = Function.const R false from rfl, PMF.map_const,
      PMF.bind_const]
  simp [polyBindingAdvantage, this, winProb]

/-- **Perfect evaluation binding**: every adversary has evaluation-binding advantage `0` against
the plain scheme. -/
theorem evalBindingAdvantage_plain {R : Type} (A : EvalBindingAdversary Unit F F[X] Unit R) :
    evalBindingAdvantage (plain F) A = 0 := by
  have hwin : ∀ k r, decide (EvalBindingWin (plain F) k (A.run k r)) = false := by
    intro k r
    simp only [decide_eq_false_iff_not, EvalBindingWin, plain, decide_eq_true_eq]
    rintro ⟨h₁, h₂, hne⟩
    exact hne (h₁.symm.trans h₂)
  have : evalBindingGame (plain F) A = PMF.pure false := by
    simp only [evalBindingGame, hwin]
    rw [show (fun _ : R => false) = Function.const R false from rfl, PMF.map_const,
      PMF.bind_const]
  simp [evalBindingAdvantage, this, winProb]

/-- **Non-vacuity of `IsSecure`**: the plain scheme at every security parameter, with any degree
bounds, is a secure polynomial commitment scheme against all adversary families whose coin types
are `Unit` (both coin-type families are fixed to `Unit` here). -/
theorem plain_isSecure (t : ℕ → ℕ) :
    PolynomialCommitmentScheme.IsSecure (F := fun _ => F) (R := fun _ => Unit)
      (R' := fun _ => Unit) (fun _ => plain F) t (fun _ => True) (fun _ => True) := by
  refine ⟨fun κ => plain_correct F (t κ), fun A _ => ?_, fun A _ => ?_⟩
  · simpa [polyBindingAdvantage_plain] using negligibleAdv_zero
  · simpa [evalBindingAdvantage_plain] using negligibleAdv_zero

/-- The adversary that asks for no evaluation and reads the value at `0` off the commitment. -/
noncomputable def readAtZero : HidingAdversary Unit F[X] F Unit Unit where
  coins := PMF.pure ()
  choose _ _ _ := ∅
  guess _ c _ _ := (0, c.eval 0)

section Hiding

variable (K : Type) [Field K] [Fintype K] [DecidableEq K]

/-- **Hiding fails for the plain scheme**: `readAtZero` wins the hiding experiment with
probability `1`, for every degree bound `t`. -/
theorem hidingAdvantage_plain_readAtZero (t : ℕ) :
    hidingAdvantage (plain K) t (readAtZero K) = 1 := by
  have : hidingGame (plain K) t (readAtZero K) = PMF.pure true := by
    simp only [hidingGame, plain, readAtZero, PMF.pure_bind, Finset.card_empty, zero_le,
      ite_true, Finset.toList_empty, List.mapM_nil, Finset.notMem_empty, not_false_eq_true,
      and_self, decide_true]
    rw [show (fun _ : List (K × K × Unit) => true) = Function.const _ true from rfl,
      PMF.map_const]
    exact PMF.bind_const _ _
  simp [hidingAdvantage, this, winProb]

/-- Over a finite field, the plain scheme is not unconditionally hiding, for any degree bound. -/
theorem plain_not_unconditionallyHiding (t : ℕ) :
    ¬ (plain K).UnconditionallyHiding.{0} t := by
  intro h
  have h1 := h Unit (readAtZero K)
  rw [hidingAdvantage_plain_readAtZero] at h1
  have hF' : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have : 1 / (Fintype.card K : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    exact hF'
  linarith

/-- The plain family over `ZMod 2` is not computationally hiding against all adversary families:
`readAtZero` has the constant hiding advantage `1`. -/
theorem plain_not_computationallyHiding (t : ℕ → ℕ) :
    ¬ PolynomialCommitmentScheme.ComputationallyHiding (F := fun _ => ZMod 2)
      (R := fun _ => Unit) (fun _ => plain (ZMod 2)) t (fun _ => True) := by
  intro h
  have h1 := h (fun _ => readAtZero (ZMod 2)) trivial
  simp only [hidingAdvantage_plain_readAtZero] at h1
  exact not_negligibleAdv_const one_pos h1

end Hiding

end Cslib.Crypto.Protocols.Commitment.PolynomialCommitment.Tests
