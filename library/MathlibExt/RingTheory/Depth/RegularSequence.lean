/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
import MathlibExt.RingTheory.Depth.QuotSMulTop

/-!
# Depth along a regular sequence

Over a Noetherian local ring, dividing a nonzero finitely generated module by a regular sequence
in the maximal ideal lowers its depth by the length of the sequence
(`IsLocalRing.depth_eq_length_add_depth_quotient`).

## References

* [W. Bruns and J. Herzog, *Cohen–Macaulay Rings* (Proposition
  1.2.10)][brunsHerzog1998cohenMacaulay] (not read; unverified).
-/

@[expose] public section

open Pointwise

namespace IsLocalRing

universe u

/-- **Depth along a regular sequence.** Over a Noetherian local ring, the depth of a nonzero
finitely generated module is the length of a regular sequence in the maximal ideal plus the depth
of the quotient by it, by `IsLocalRing.depth_quotSMulTop_add_one` for each element.

Source: [W. Bruns and J. Herzog, *Cohen–Macaulay Rings* (Proposition
1.2.10)][brunsHerzog1998cohenMacaulay] (not read; unverified); formalized here. -/
theorem depth_eq_length_add_depth_quotient {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : ∀ (rs : List R) (M : Type u) [AddCommGroup M] [Module R M]
      [Module.Finite R M] [Nontrivial M], RingTheory.Sequence.IsRegular M rs →
      (∀ r ∈ rs, r ∈ maximalIdeal R) →
      IsLocalRing.depth (ModuleCat.of R M) = rs.length +
        IsLocalRing.depth (ModuleCat.of R (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M)))
  | [], M, _, _, _, _, _, _ => by
    rw [List.length_nil, Nat.cast_zero, zero_add]
    have h : (Ideal.ofList ([] : List R) • ⊤ : Submodule R M) = ⊥ := by
      rw [Ideal.ofList_nil, Submodule.bot_smul]
    exact (IsLocalRing.depth_eq_of_linearEquiv
      ((Submodule.quotEquivOfEq _ _ h).trans (Submodule.quotEquivOfEqBot ⊥ rfl))).symm
  | r :: rs, M, _, _, _, _, hreg, hmem => by
    obtain ⟨hr, hrs⟩ := (RingTheory.Sequence.isRegular_cons_iff M r rs).mp hreg
    have hrm : r ∈ maximalIdeal R := hmem r (List.mem_cons_self ..)
    have : Nontrivial (QuotSMulTop r M) := nontrivial_quotSMulTop_of_mem_maximalIdeal M hrm
    have ih := depth_eq_length_add_depth_quotient rs (QuotSMulTop r M) hrs
      (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx))
    rw [← IsLocalRing.depth_quotSMulTop_add_one hrm hr, ih,
      IsLocalRing.depth_eq_of_linearEquiv
        (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r rs).symm,
      List.length_cons]
    push_cast
    ring

end IsLocalRing
