/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.BigStep
public import CSLibExt.Languages.IMP.Declassification
public import CSLibExt.Security.InformationFlow.LowEquivalence

/-!
# Delimited release

`DelimitedRelease` bounds what the final state of an annotated IMP command can reveal to an
observer. Escape hatches are the expressions marked for declassification in the syntax, not an
independent list of allowed releases. `BigStep` runs the command after erasing its marks. The
condition does not require a marked site to be reached: an assignment of `h * h` to a public
variable can satisfy it when the only mark on `h * h` is in a dead branch.

With no escape hatches, `delimitedRelease_nil_iff` gives termination-insensitive noninterference
for final states. Neither condition compares termination behavior or intermediate observations.
The public/secret case uses `Bool` levels and observer `false`. The definition uses the survey's
unlabelled hatches at a fixed observer level, rather than filtering hatches by a target level
and then quantifying over observers as in the original model.

## References

* Andrei Sabelfeld and David Sands, “Declassification: Dimensions and Principles”,
  *Journal of Computer Security* 17(5):517–548, 2009, §2.1 (“What”), paragraph
  “Delimited release” (definition and dead-branch example).
  <https://www.cse.chalmers.se/~andrei/sabelfeld-sands-jcs07.pdf>
* Andrei Sabelfeld and Andrew C. Myers, “A Model for Delimited Information Release”,
  *Software Security — Theories and Systems*, LNCS 3233, pp. 174–191, 2004, §3.2,
  Definition 2 (the original, target-level formulation).
  <https://www.cse.chalmers.se/~andrei/sabelfeld-myers-isss03.pdf>
-/

public section

namespace Cslib.Security.InformationFlow

open Cslib.IMP

variable {L : Type*} [LE L]

private def ReleaseWith (Γ : Nat → L) (ℓ : L) (hatches : List (AExp ⊕ BExp)) (c : Cmd) : Prop :=
  ∀ ⦃s t s' t'⦄, LowEquiv Γ ℓ s t →
    (∀ e ∈ hatches, Sum.elim (fun a => a.eval s = a.eval t) (fun b => b.eval s = b.eval t) e) →
    BigStep c s s' → BigStep c t t' → LowEquiv Γ ℓ s' t'

/-- **Delimited release.** Fix an annotated IMP command `c`, a policy `Γ` assigning levels
with a relation `≤` to variables, and an observer level `ℓ`. For every two initial states that
are low equivalent at `ℓ` and in which every marked expression of `c` has the same value,
if both runs of the erased command terminate, their final states are low equivalent at `ℓ`.
Every syntactic mark counts, including one in a branch that never runs. With no marks, the
hatch agreement premise is vacuous. A pair with a nonterminating run imposes no comparison.

Source: Andrei Sabelfeld and David Sands, “Declassification: Dimensions and Principles”,
§2.1 (“What”), paragraph “Delimited release”. -/
def DelimitedRelease (Γ : Nat → L) (ℓ : L) (c : DeclassCmd) : Prop :=
  ReleaseWith Γ ℓ c.escapeHatches c.erase

variable {Γ : Nat → L} {ℓ : L} {c : DeclassCmd}

/-- **Observable outputs under delimited release.** For an annotated IMP command and levels
carrying a relation `≤`, delimited release at `ℓ` for policy `Γ` is equivalent to pointwise
equality of the final values at each `x` with `Γ x ≤ ℓ`, for all pairs of terminating executions
of the erased command from low-equivalent initial states that agree on the initial values of
every marked arithmetic or Boolean expression. -/
theorem delimitedRelease_iff : DelimitedRelease Γ ℓ c ↔
    ∀ ⦃s t s' t'⦄, LowEquiv Γ ℓ s t →
      (∀ e ∈ c.escapeHatches,
        Sum.elim (fun a => a.eval s = a.eval t) (fun b => b.eval s = b.eval t) e) →
      BigStep c.erase s s' → BigStep c.erase t t' → ∀ x, Γ x ≤ ℓ → s' x = t' x := by
  constructor
  · intro h _ _ _ _ hst he hs ht
    exact lowEquiv_iff.mp (h hst he hs ht)
  · intro h _ _ _ _ hst he hs ht
    exact lowEquiv_iff.mpr (h hst he hs ht)

/-- **Delimited release without escape hatches.** For an annotated IMP command whose list of
escape hatches is empty, a policy into levels with a relation `≤`, and an observer level `ℓ`,
delimited release holds exactly when every pair of terminating executions of the erased command
from low-equivalent states at `ℓ` ends in states low equivalent at `ℓ`. -/
theorem delimitedRelease_nil_iff (hh : c.escapeHatches = []) : DelimitedRelease Γ ℓ c ↔
    ∀ ⦃s t s' t'⦄, LowEquiv Γ ℓ s t →
      BigStep c.erase s s' → BigStep c.erase t t' → LowEquiv Γ ℓ s' t' := by
  constructor
  · intro h _ _ _ _ hst hs ht
    exact h hst (by simp [hh]) hs ht
  · intro h _ _ _ _ hst _ hs ht
    exact h hst hs ht

end Cslib.Security.InformationFlow
