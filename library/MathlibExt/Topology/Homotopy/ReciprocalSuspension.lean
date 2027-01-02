/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.SuspensionBasis
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Tactic

/-! # The ordinary suspension of a convergent sequence -/
noncomputable section
open Set Function MetaMathlibExt SuspensionBasis
namespace ReciprocalSuspension

-- The set carries its subspace topology from the real line.
@[expose] public def points : Set ℝ := insert 0 (range fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
@[expose] public def limitPoint : points := ⟨0, Or.inl rfl⟩
@[expose] public def term (n : ℕ) : points := ⟨1 / ((n : ℝ) + 1), Or.inr ⟨n, rfl⟩⟩
private lemma term_ne (n) : term n ≠ limitPoint := by
  intro e; have h := congrArg Subtype.val e; change 1 / ((n:ℝ)+1) = 0 at h
  exact (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1)).ne' h
private lemma name_inj : Injective (@ZerothHomotopy.mk points _) := by
  have hc : points.Countable := (countable_range _).insert 0
  have : TotallyDisconnectedSpace points :=
    totallyDisconnectedSpace_subtype_iff.mpr hc.isTotallyDisconnected
  intro x y h; obtain ⟨p⟩ := (Quotient.exact h : Joined x y)
  exact (isPreconnected_range p.continuous).subsingleton p.source_mem_range p.target_mem_range
private def names : ℕ ≃ {i : ZerothHomotopy points // i ≠ ZerothHomotopy.mk limitPoint} :=
  Equiv.ofBijective (fun n ↦ ⟨ZerothHomotopy.mk (term n), fun h ↦ term_ne n (name_inj h)⟩) (by
    constructor
    · intro m n h; have eq := congrArg Subtype.val (name_inj (congrArg Subtype.val h))
      change 1 / ((m:ℝ)+1) = 1 / ((n:ℝ)+1) at eq; rw [one_div, one_div, inv_inj] at eq
      exact_mod_cast add_right_cancel eq
    · rintro ⟨i, hi⟩; obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective i
      rcases x.property with h | ⟨n, h⟩
      · exact (hi (congrArg ZerothHomotopy.mk (Subtype.ext h : x = limitPoint))).elim
      · exact ⟨n, Subtype.ext (congrArg ZerothHomotopy.mk (Subtype.ext h : term n = x))⟩)

/-- **The unreduced suspension of the reciprocal sequence has a countably infinite free basis.**
For each positive reciprocal, travel from the south pole to the north pole over that
point, and return over zero. These loop classes form a free basis indexed by the natural
numbers. The fundamental group itself is countable and infinite.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 18(a), p. 54, unreduced suspension clause. The explicit generators
are derived here. -/
public theorem free_countable :
    (∃ e : FreeGroup ℕ ≃* FundamentalGroup (Suspension points) (project (limitPoint, 0)),
      ∀ n, e (.of n) = circuit limitPoint (term n)) ∧
    Countable (FundamentalGroup (Suspension points) (project (limitPoint, 0))) ∧
    Infinite (FundamentalGroup (Suspension points) (project (limitPoint, 0))) := by
  obtain ⟨e, mark⟩ := component_basis limitPoint
  let E := (FreeGroup.freeGroupCongr names).trans e
  refine ⟨⟨E, fun n ↦ ?_⟩, E.symm.injective.countable,
    Infinite.of_injective _ (E.injective.comp FreeGroup.of_injective)⟩
  exact (congrArg e (show FreeGroup.freeGroupCongr names (FreeGroup.of n) = .of (names n) from
    by change FreeGroup.map names (FreeGroup.of n) = _; simp)).trans (mark (term n) (names n).2)

end ReciprocalSuspension
end
