/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.RigidSupport
public import MathlibExt.GroupTheory.BinaryBranchShift.SubgroupDescent
import Mathlib.GroupTheory.Schreier

/-!
# Full sections of finite-index subgroups

Tame descent terminates at the whole group along every sufficiently long
path in a finite-index subgroup. We also record two features of the full
action. It is transitive on each level with prescribed section, and can
interchange the two children on one side while fixing a given vertex on
the other side.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Letter Subgroup

/-- Every prescribed section occurs in a vertex stabilizer of `H` at `v`. -/
def FullSection (H : Subgroup Γ) (v : List Bool) : Prop :=
  ∀ x : Γ, ∃ g ∈ H, act g v = v ∧ atVertex g v = x

/-- Transport between equal-length words, prescribing the section at the source. -/
theorem transport {v w : List Bool} (hl : v.length = w.length) (x : Γ) :
    ∃ g : Γ, act g v = w ∧ atVertex g v = x := by
  induction v generalizing w with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    exact ⟨x, act_nil _, rfl⟩
  | cons i v ih =>
    cases w with
    | nil => simp at hl
    | cons j w =>
      obtain ⟨g, hg, he⟩ := ih (by simpa using hl : v.length = w.length)
      obtain ⟨h, hf, hs⟩ := sec_surjective i g
      by_cases hij : i = j
      · exact ⟨h, by rw [act_cons, root_fix hf, hs, hg, hij], by rw [atVertex, hs, he]⟩
      have hj : (!i) = j := by cases i <;> cases j <;> simp_all
      refine ⟨h * gen a, ?_, ?_⟩
      · simp [act_cons, root_fix hf, hs, hg, pass, part, hj]
      · rw [atVertex]
        simp [root_fix hf, hs, part, he]

/-- At all sufficiently deep vertices a finite-index subgroup has full sections. -/
theorem deep_full (H : Subgroup Γ) [hi : H.FiniteIndex] :
    ∃ n : ℕ, ∀ v : List Bool, n ≤ v.length → FullSection H v := by
  have ht := tame_of_fg ((Group.fg_iff_subgroup_fg H).mp inferInstance)
  revert hi
  induction ht with
  | small K =>
    intro hi
    have := (finite_iff_finite_and_finiteIndex K).mpr ⟨inferInstance, inferInstance⟩
    exact (not_finite Γ).elim
  | top =>
    intro hi
    refine ⟨0, fun v _ x => ?_⟩
    obtain ⟨g, hg, hx⟩ := transport (v := v) rfl x
    exact ⟨g, mem_top _, hg, hx⟩
  | @join K _ ih =>
    intro hi
    obtain ⟨m, hm⟩ := ih false
    obtain ⟨n, hn⟩ := ih true
    refine ⟨max m n + 1, ?_⟩
    rintro (_ | ⟨i, v⟩) hv x
    · simp at hv
    have h : FullSection (child K i) v := by
      cases i
      · exact hm v (by simp at hv; omega)
      · exact hn v (by simp at hv; omega)
    obtain ⟨_, ⟨g, hg, hr, rfl⟩, he, hx⟩ := h x
    exact ⟨g, hg, by rw [act_cons, root_fix hr, he], hx⟩

private lemma fixed_path (n : ℕ) (x : Letter) (hx : x ≠ a) :
    act (gen x) (List.replicate n true) = List.replicate n true := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, act_cons, sec_gen, ih _ (by cases x <;> simp [part]), root_gen]
    cases x <;> simp_all [pass]

/-- Fix a given suffix on one side and interchange the children of the other side. -/
theorem opposite_flip (i : Bool) (v : List Bool) :
    ∃ g : Γ, act g (i :: v) = i :: v ∧ ∀ j : Bool, act g [!i, j] = [!i, !j] := by
  obtain ⟨t, ht, h1, h2⟩ :
      ∃ t : Γ, root t false = false ∧ sec t i = gen c ∧ sec t (!i) = gen a := by
    cases i
    · exact ⟨gen a * gen b * gen a, by simp [pass, part]⟩
    · exact ⟨gen b, by simp [pass, part]⟩
  obtain ⟨x, hx, _⟩ := transport (v := v) (w := List.replicate v.length true) (by simp) 1
  obtain ⟨h, hf, hs⟩ := sec_surjective i x
  refine ⟨h * t * h⁻¹, ?_, ?_⟩
  · have he : act t (act h (i :: v)) = act h (i :: v) := by
      rw [act_cons, root_fix hf, hs, hx, act_cons, root_fix ht, h1, fixed_path _ _ (by decide)]
    rw [act_mul, act_mul, he, undo]
  intro j
  rw [act_mul, act_mul, act_cons, root_fix hf, act_cons, root_fix ht, h2, act_cons,
    act_cons, act_cons, root_inv, root_fix hf, sec_inv, root_fix hf, act_cons]
  simpa [pass] using root_cancel (sec h (!i)) j

end MathlibExt.GroupTheory.BinaryBranchShift
