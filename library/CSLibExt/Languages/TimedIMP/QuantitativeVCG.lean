/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.TimedIMP.QuantitativeHoare
import Mathlib.Algebra.Order.Group.Nat

/-!
# Verification conditions for quantitative Hoare logic

For any integer-state IMP command `c` and potentials `P` and `Q`, `derivable_iff_vc` characterizes
derivability of `{P} c {Q}` by the existence of an annotation of `c` satisfying the verification
condition for `Q` with computed prepotential at most `P` pointwise. The proof uses the quantitative
rules, not the execution semantics.

## References

The definitions and proof follow the ATLAS page *Verification conditions for quantitative Hoare
logic*, which cites:

* [M. P. L. Haslbeck and T. Nipkow, *Hoare Logics for Time Bounds: A Study in Meta Theory*
  (§3.2, Lemmas 3 and 4)][haslbeck2018hoare] (not read; unverified)
* [M. P. L. Haslbeck and T. Nipkow, *Hoare Logics for Time Bounds*
  (§§5.5–5.5.2)][haslbeck2018hoaretimeafp] (not read; unverified)
-/

@[expose] public section

namespace Cslib.TimedIMP.QuantitativeHoare

/-- **Loop annotations for timed IMP.** Keep skip, assignment, sequencing and conditionals of
integer-state IMP and attach to each while loop a potential, an arbitrary function from states
`String → Int` to extended natural numbers.

Source: [M. P. L. Haslbeck and T. Nipkow, *Hoare Logics for Time Bounds: A Study in Meta Theory*
(§3.2, Verification Condition Generator)][haslbeck2018hoare] (not read; unverified). -/
inductive ACmd where
  | skip
  | assign (x : String) (a : AExp)
  | seq (first second : ACmd)
  | ite (guard : BExp) (thenBranch elseBranch : ACmd)
  | while (invariant : Potential) (guard : BExp) (body : ACmd)

namespace ACmd

/-- **Erasure of loop potentials.** `C.strip` removes all loop annotations from an annotated
command `C`, retaining its expressions, guards and command structure.

Source: [M. P. L. Haslbeck and T. Nipkow, *Hoare Logics for Time Bounds*
(§5.5, `strip`)][haslbeck2018hoaretimeafp] (not read; unverified). -/
def strip : ACmd → Cmd
  | .skip => .skip
  | .assign x a => .assign x a
  | .seq first second => .seq first.strip second.strip
  | .ite b t e => .ite b t.strip e.strip
  | .while _ b body => .while b body.strip

/-- **Computed prepotential.** For an annotated command and postpotential `Q`, skip gives
`Q + 1`; assignment gives `Q` at the updated state plus one, evaluating the expression in the
old state. A sequence feeds the second prepotential back as the first postpotential. A conditional
uses the branch selected in the current state and adds one to its prepotential. A loop annotated
with `I` gives `I + 1` regardless of `Q`. Addition is pointwise, with infinity absorbing.

Source: [M. P. L. Haslbeck and T. Nipkow, *Hoare Logics for Time Bounds*
(§5.5, `pre`)][haslbeck2018hoaretimeafp] (not read; unverified). -/
def pre : ACmd → Potential → Potential
  | .skip, Q => Q + 1
  | .assign x a, Q => fun s => Q (Function.update s x (a.eval s)) + 1
  | .seq first second, Q => first.pre (second.pre Q)
  | .ite b t e, Q => fun s => (if b.eval s then t.pre Q s else e.pre Q s) + 1
  | .while I _ _, _ => I + 1

/-- **Quantitative verification condition.** For postpotential `Q`, skip and assignment require
nothing. Both conditional branches must verify for `Q`. In a sequence the second command must
verify for `Q` and the first for the second's computed prepotential. A loop with annotation `I`,
guard `b` and body `C` requires `C.pre (I + 1) ≤ I + liftGuard b`, `Q ≤ I + liftGuard b.not` and
`C.vc (I + 1)`. Inequalities are pointwise; a lifted guard is zero where true and infinity
elsewhere.

Source: [M. P. L. Haslbeck and T. Nipkow, *Hoare Logics for Time Bounds*
(§5.5, `vc`)][haslbeck2018hoaretimeafp] (not read; unverified). -/
def vc : ACmd → Potential → Prop
  | .skip, _ | .assign _ _, _ => True
  | .seq first second, Q => first.vc (second.pre Q) ∧ second.vc Q
  | .ite _ t e, Q => t.vc Q ∧ e.vc Q
  | .while I b body, Q =>
      body.pre (I + 1) ≤ I + liftGuard b ∧ Q ≤ I + liftGuard b.not ∧ body.vc (I + 1)

/-- **Monotonicity of the computed prepotential.** For any annotated command `C`, if `Q' ≤ Q`
pointwise, then `C.pre Q' ≤ C.pre Q` pointwise.

Source: [M. P. L. Haslbeck and T. Nipkow, *Hoare Logics for Time Bounds*
(§5.5.2, `pre_mono`)][haslbeck2018hoaretimeafp] (not read; unverified). -/
theorem pre_mono (C : ACmd) {Q' Q : Potential} (h : Q' ≤ Q) : C.pre Q' ≤ C.pre Q := by
  induction C generalizing Q' Q with
  | skip => exact fun s => add_le_add_left (h s) 1
  | assign x a => exact fun s => add_le_add_left (h (Function.update s x (a.eval s))) 1
  | seq _ _ ih₁ ih₂ => exact ih₁ (ih₂ h)
  | ite b t e iht ihe =>
    intro s
    simp only [pre]
    split
    · exact add_le_add_left (iht h s) 1
    · exact add_le_add_left (ihe h s) 1
  | «while» => exact le_rfl

/-- **Weakening the postpotential.** If `Q' ≤ Q` pointwise and the annotated command `C`
verifies for `Q`, it also verifies for `Q'`.

Source: [M. P. L. Haslbeck and T. Nipkow, *Hoare Logics for Time Bounds*
(§5.5.2, `vc_mono`)][haslbeck2018hoaretimeafp] (not read; unverified). -/
theorem vc_mono (C : ACmd) {Q' Q : Potential} (h : Q' ≤ Q) (hv : C.vc Q) : C.vc Q' := by
  induction C generalizing Q' Q with
  | skip | assign => trivial
  | seq _ second ih₁ ih₂ => exact ⟨ih₁ (second.pre_mono h) hv.1, ih₂ h hv.2⟩
  | ite _ _ _ iht ihe => exact ⟨iht h hv.1, ihe h hv.2⟩
  | «while» => exact ⟨hv.1, h.trans hv.2.1, hv.2.2⟩

/-- For a guard `b` and potentials `T`, `E`, `P`, selecting `T` where `b` holds and `E` elsewhere
gives a potential at most `P` iff `T` and `E` are bounded by `P` plus the lifted guards `b` and
`b.not`, respectively. All bounds are pointwise. -/
private theorem branch_le_iff (b : BExp) (T E P : Potential) :
    (fun s => if b.eval s then T s else E s) ≤ P ↔
      T ≤ P + liftGuard b ∧ E ≤ P + liftGuard b.not := by
  simp only [Pi.le_def, ← forall_and]
  apply forall_congr'
  intro s
  cases hb : b.eval s <;> simp [liftGuard, liftPred, hb]

/-- **Soundness of quantitative verification conditions.** If an annotated command `C` verifies
for postpotential `Q`, the quantitative triple for `C.strip` with prepotential `C.pre Q` and
postpotential `Q` is derivable.

Source: [M. P. L. Haslbeck and T. Nipkow, *Hoare Logics for Time Bounds*
(§5.5.1, `vc_sound`)][haslbeck2018hoaretimeafp] (not read; unverified). -/
theorem vc_sound (C : ACmd) (Q : Potential) (hv : C.vc Q) : Derivable (C.pre Q) C.strip Q := by
  induction C generalizing Q with
  | skip => exact .skip Q
  | assign x a => exact .assign Q x a
  | seq _ _ ih₁ ih₂ => exact .seq (ih₁ _ hv.1) (ih₂ Q hv.2)
  | ite b t e iht ihe =>
    have guards := (branch_le_iff b (t.pre Q) (e.pre Q) _).mp le_rfl
    exact .ite (.consequence (iht Q hv.1) guards.1 le_rfl)
      (.consequence (ihe Q hv.2) guards.2 le_rfl)
  | «while» I b body ih =>
    have step := (ih (I + 1) hv.2.2).consequence hv.1 le_rfl
    exact .consequence (.whileLoop step) le_rfl hv.2.1

end ACmd

/-- **Verification conditions for quantitative Hoare logic.** For any integer-state IMP command
`c` and any potentials `P` and `Q` (extended natural numbers on states), the quantitative triple
`{P} c {Q}` is derivable iff there is a command `C` with a potential on every loop that erases to
`c`, satisfies the verification condition for `Q`, and has computed prepotential at most `P` in
every state.

Source: [M. P. L. Haslbeck and T. Nipkow, *Hoare Logics for Time Bounds: A Study in Meta Theory*
(§3.2, Lemmas 3 and 4)][haslbeck2018hoare] (not read; unverified).

Source: [M. P. L. Haslbeck and T. Nipkow, *Hoare Logics for Time Bounds*
(§§5.5.1–5.5.2, soundness and completeness)][haslbeck2018hoaretimeafp] (not read; unverified). -/
theorem derivable_iff_vc (P : Potential) (c : Cmd) (Q : Potential) :
    Derivable P c Q ↔ ∃ C : ACmd, C.strip = c ∧ C.vc Q ∧ C.pre Q ≤ P := by
  constructor
  · intro h
    induction h with
    | skip => exact ⟨.skip, rfl, trivial, le_rfl⟩
    | assign _ x a => exact ⟨.assign x a, rfl, trivial, le_rfl⟩
    | seq _ _ ih₁ ih₂ =>
      obtain ⟨first, rfl, hv₁, hp₁⟩ := ih₁
      obtain ⟨second, rfl, hv₂, hp₂⟩ := ih₂
      exact ⟨.seq first second, rfl, ⟨first.vc_mono hp₂ hv₁, hv₂⟩,
        (first.pre_mono hp₂).trans hp₁⟩
    | @ite P Q b _ _ _ _ iht ihe =>
      obtain ⟨t, rfl, hvt, hpt⟩ := iht
      obtain ⟨e, rfl, hve, hpe⟩ := ihe
      have branch := (ACmd.branch_le_iff b (t.pre Q) (e.pre Q) P).mpr ⟨hpt, hpe⟩
      exact ⟨.ite b t e, rfl, ⟨hvt, hve⟩, fun s => add_le_add_left (branch s) 1⟩
    | @whileLoop I b _ _ ih =>
      obtain ⟨body, rfl, hv, hp⟩ := ih
      exact ⟨.while I b body, rfl, ⟨hp, le_rfl, hv⟩, le_rfl⟩
    | consequence _ hP hQ ih =>
      obtain ⟨C, rfl, hv, hp⟩ := ih
      exact ⟨C, rfl, C.vc_mono hQ hv, (C.pre_mono hQ).trans (hp.trans hP)⟩
  · rintro ⟨C, rfl, hv, hp⟩
    exact (C.vc_sound Q hv).consequence hp le_rfl

end Cslib.TimedIMP.QuantitativeHoare
