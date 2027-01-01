/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.BinaryAction
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Closed walks and projected stabilizers

With no assumption on the subgroup, the loops at a lifted vertex give
precisely the sections of the loops fixing the chosen bit. A crossing
loop lets one reach both sheets from the same starting point.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Letter

/-- The subgroup of sections at `i` of elements in `H` fixing the first level. -/
noncomputable def child (H : Subgroup Γ) (i : Bool) : Subgroup Γ where
  carrier := {g | ∃ h ∈ H, root h false = false ∧ sec h i = g}
  one_mem' := ⟨1, H.one_mem, root_one _, sec_one _⟩
  mul_mem' := by
    rintro _ _ ⟨g, hg, hf, rfl⟩ ⟨k, hk, hr, rfl⟩
    exact ⟨g * k, H.mul_mem hg hk, by simp [hf, hr], by rw [sec_mul, root_fix hf]⟩
  inv_mem' := by
    rintro _ ⟨g, hg, hf, rfl⟩
    exact ⟨g⁻¹, H.inv_mem hg, by simp [hf], by rw [sec_inv, root_fix hf]⟩

/-- Every first-level section projection of the full group is onto. -/
theorem child_top (i : Bool) : child ⊤ i = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨x, hx, he⟩ := sec_surjective i g
  exact ⟨x, trivial, hx, he⟩

/-- Subgroups obtained recursively from finite subgroups and the whole group by requiring both
section projections of the first-level stabilizer to have the property. -/
inductive Tame : Subgroup Γ → Prop where
  /-- Finite subgroups are starting cases. -/
  | small (H : Subgroup Γ) [Finite H] : Tame H
  /-- The full group is a starting case. -/
  | top : Tame ⊤
  /-- Use both projected stabilizers, without assuming they are equal. -/
  | join {H : Subgroup Γ} : (∀ i, Tame (child H i)) → Tame H

/-- The sheet crossing of a word is its bit for the root character. -/
theorem finish_bit (w : List Letter) (i : Bool) :
    finish w i = (wordBit (true, false, false) w ^^ i) := by
  induction w generalizing i with
  | nil => simp [finish, wordBit]
  | cons x w ih =>
    rw [finish, ih, wordBit]
    cases x <;> simp [Letter.bit, pass, Bool.xor_comm]

namespace Diagram

variable {V E : Type} (G : Diagram V E)

/-- Every vertex can be joined to `u`. -/
def Spans (u : V) : Prop := ∀ v, ∃ w, G.Read u w v

/-- The subgroup given by all walks starting and ending at `u`. -/
def loops (u : V) : Subgroup Γ where
  carrier := {g | ∃ w, G.Read u w u ∧ eval w = g}
  one_mem' := ⟨[], .nil u, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨_, hv.append hw, eval_append v w⟩
  inv_mem' := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, hw.reverse, eval_reverse w⟩

/-- An arbitrary lift has the projected stabilizer as its loop group. -/
theorem loops_lift (u : V) (i : Bool) : G.lift.loops (u, i) = child (G.loops u) i := by
  ext g
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hw', rfl⟩ := hz.project
    have hi : root (eval w) i = i := (root_eval w i).trans hw'
    refine ⟨_, ⟨_, hw, rfl⟩, ?_, sec_eval _ _⟩
    cases i
    · exact hi
    · rw [root_bit] at hi
      simpa using hi
  · rintro ⟨_, ⟨w, hw, rfl⟩, hf, rfl⟩
    have ht : finish w i = i := (root_eval w i).symm.trans (root_fix hf i)
    exact ⟨parts w i, by simpa only [ht] using hw.lift i, (sec_eval _ _).symm⟩

variable {G} {u : V}

/-- Walks from a common starting point suffice to join any two vertices. -/
theorem Spans.join (h : G.Spans u) (v z : V) : ∃ w, G.Read v w z := by
  obtain ⟨s, hs⟩ := h v
  obtain ⟨t, ht⟩ := h z
  exact ⟨_, hs.reverse.append ht⟩

/-- In a connected diagram without a potential for the crossing parity
there is a closed walk changing the sheet at its base. -/
theorem Spans.cross (h : G.Spans u) (ha : G.Active) :
    ∃ w, G.Read u w u ∧ root (eval w) false = true := by
  by_contra! hn
  apply ha
  choose w hw using h
  let χ : Bits := (true, false, false)
  refine ⟨fun v => wordBit χ (w v), fun e => ?_⟩
  have he := hn _ ((hw (G.src e)).append (Read.cons (Step.fwd e) (hw (G.dst e)).reverse))
  rw [root_eval, finish_bit, wordBit_append, wordBit, wordBit_reverse] at he
  simpa [χ, mark, Bool.xor_comm, Bool.xor_left_comm] using he

/-- For an active diagram connected from `u`, the lift is connected from either lift of `u`. -/
theorem Spans.lift (h : G.Spans u) (ha : G.Active) (i : Bool) : G.lift.Spans (u, i) := by
  obtain ⟨s, hs, hf⟩ := h.cross ha
  have hc : G.lift.Read (u, i) (parts s i) (u, !i) := by
    have he := (root_eval s i).symm.trans (root_flip hf i)
    simpa only [he] using hs.lift i
  rintro ⟨v, j⟩
  obtain ⟨w, hw⟩ := h v
  by_cases hj : finish w i = j
  · exact ⟨_, by simpa only [hj] using hw.lift i⟩
  have hn : finish w (!i) = j := by
    rw [← root_eval, root_not, root_eval]
    cases he : finish w i <;> cases j <;> simp_all
  exact ⟨_, hc.append (by simpa only [hn] using hw.lift (!i))⟩

end Diagram
end MathlibExt.GroupTheory.BinaryBranchShift
