/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.FiniteStateConjugacy.Cylinder
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order

/-!
# Marked extension and the invariant subspace

A valid extension supplies a linear functional killing the generators and all their translates.
Conversely, a vector outside the subspace admits consistent bit choices on every finite set:
keep a component which is still outside after each split. Compactness turns these choices into
a coloring. Cursor differences allow each forbidden test to be applied at any cursor.
-/

@[expose] public section

namespace Cslib.FiniteStateConjugacy

variable {C : Type}

/-- No translated forbidden pattern occurs. -/
def Avoids (F : Finset (Pattern C)) (ω : Coloring C) : Prop :=
  ∀ p : Point, ∀ P ∈ F, ¬Agrees ω (relocate p P)

/-- The marked pattern `U` extends to a coloring of the whole plane avoiding `F`. -/
def Extends (F : Finset (Pattern C)) (U : Pattern C) : Prop :=
  ∃ ω, Agrees ω U ∧ Avoids F ω

/-- Matching a translated pattern amounts to pulling the coloring back. -/
theorem agrees_relocate (ω : Coloring C) (p : Point) (P : Pattern C) :
    Agrees ω (relocate p P) ↔ Agrees (ω ∘ shiftSite p) P := by
  constructor
  · intro h x hx
    exact h _ (List.mem_map_of_mem hx)
  · intro h x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact h y hy

private theorem pull_avoids {F : Finset (Pattern C)} {ω : Coloring C} (h : Avoids F ω)
    (p : Point) : Avoids F (ω ∘ shiftSite p) := by
  intro q P hP he
  apply h (p + q) P hP
  rw [agrees_relocate] at he ⊢
  rintro ⟨⟨z, c⟩, b⟩ hx
  simpa [shiftSite, add_assoc] using he ((z, c), b) hx

private theorem cylinder_open (P : Pattern C) : IsOpen {ω : Coloring C | Agrees ω P} := by
  induction P with
  | nil => simp [Agrees]
  | cons x P ih =>
    have he : {ω : Coloring C | Agrees ω (x :: P)} =
        (fun ω => ω x.1) ⁻¹' {x.2} ∩ {ω : Coloring C | Agrees ω P} := by
      ext ω
      simp [Agrees]
    rw [he]
    exact ((isOpen_discrete _).preimage (continuous_apply x.1)).inter ih

variable [DecidableEq C]

/-- Relations identifying neighboring cursors and killing the forbidden patterns at zero. -/
noncomputable def relations (F : Finset (Pattern C)) : Finset (Vec C) :=
  Finset.univ.image (fun e : Small => cursor 0 - cursor e.val) ∪
    F.image (fun P => project P (cursor 0))

private theorem eval_vanish {F : Finset (Pattern C)} {v : Vec C}
    (h : v ∈ generated (relations F)) {ω : Coloring C} (hw : Avoids F ω) : evaluate ω v = 0 := by
  classical
  let N : Submodule (ZMod 3) (Vec C) := {
    carrier := {v | ∀ ω, Avoids F ω → evaluate ω v = 0}
    zero_mem' := fun _ _ => map_zero _
    add_mem' := fun hx hy ω hω => by rw [map_add, hx ω hω, hy ω hω, add_zero]
    smul_mem' := fun a _ hx ω hω => by rw [map_smul, hx ω hω, smul_zero] }
  suffices v ∈ N from this ω hw
  apply h N
  · intro b hb u hu
    rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hb
      rw [map_sub, evaluate_cursor, evaluate_cursor, sub_self]
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hb
    have hn : ¬Agrees u P := by
      simpa [relocate, shiftSite, Function.comp_def] using hu 0 P hP
    rw [evaluate_project, ite_eq_right hn]
  · intro s x hx u hu
    cases s with
    | inl e => rw [action, evaluate_slide]; exact hx _ (pull_avoids hu e.val)
    | inr c => rw [action, evaluate_toggle, hx u hu, mul_zero]

private theorem cursor_diff (F : Finset (Pattern C)) (z : Point) :
    cursor 0 - cursor z ∈ generated (relations F) := by
  let N := generated (relations F)
  refine grid_induction (P := fun p => cursor 0 - cursor p ∈ N) (by simp) ?_ z
  intro e p hp
  have he : cursor 0 - cursor e.val ∈ N := mem_generated (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩))
  have ht := slide_mem e.val hp
  rw [map_sub, push_cursor, push_cursor, add_zero] at ht
  simpa using N.add_mem he ht

private theorem forbidden_mem {F : Finset (Pattern C)} {P : Pattern C} (hp : P ∈ F)
    (z p : Point) : project (relocate p P) (cursor z) ∈ generated (relations F) := by
  let N := generated (relations F)
  have h : project P (cursor 0) ∈ N := mem_generated (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨P, hp, rfl⟩))
  have ht := slide_mem p h
  rw [slide_project, push_cursor, add_zero] at ht
  have hd := N.sub_mem (cursor_diff F z) (cursor_diff F p)
  rw [sub_sub_sub_cancel_left] at hd
  have hs := project_mem (relocate p P) hd
  rw [map_sub] at hs
  simpa using N.sub_mem ht hs

private theorem fixed_pattern (v : Vec C) (P : Pattern C)
    (h : ∀ x ∈ P, gate x.1 x.2 v = v) : project P v = v := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [project_cons, ih (fun a ha => h a (List.mem_cons_of_mem _ ha)), h x (List.mem_cons_self ..)]

private theorem finite_choice {B : Finset (Vec C)} {v : Vec C} (hv : v ∉ generated B)
    (J : Finset (Site C)) : ∃ (ω : Coloring C) (Q : Pattern C),
      project Q v ∉ generated B ∧ ∀ a ∈ J, gate a (ω a) (project Q v) = project Q v := by
  induction J using Finset.induction_on with
  | empty => exact ⟨fun _ => false, [], hv, by simp⟩
  | @insert a J ha ih =>
    obtain ⟨ω, Q, hQ, hg⟩ := ih
    obtain ⟨b, hb⟩ : ∃ b, gate a b (project Q v) ∉ generated B := by
      by_contra! h
      exact hQ (gate_total a (project Q v) ▸ (generated B).add_mem (h false) (h true))
    refine ⟨Function.update ω a b, (a, b) :: Q, hb, fun d hd => ?_⟩
    rw [project_cons]
    rcases Finset.mem_insert.mp hd with rfl | hd
    · rw [Function.update_self, gate_idem]
    have hn : d ≠ a := fun h => ha (h ▸ hd)
    rw [Function.update_of_ne hn, gate_comm, hg d hd]

private theorem outside {B : Finset (Vec C)} {v : Vec C} (hv : v ∉ generated B) :
    ∃ ω : Coloring C, ∀ P, Agrees ω P → project P v ∉ generated B := by
  classical
  by_contra! h
  let Bad := {P : Pattern C // project P v ∈ generated B}
  let U (P : Bad) := {ω : Coloring C | Agrees ω P.val}
  have hcov : Set.univ ⊆ ⋃ P : Bad, U P := by
    intro ω _
    obtain ⟨P, hp, hm⟩ := h ω
    exact Set.mem_iUnion.mpr ⟨⟨P, hm⟩, hp⟩
  obtain ⟨S, hs⟩ := isCompact_univ.elim_finite_subcover U (fun P => cylinder_open _) hcov
  let J := S.biUnion fun P => P.val.toFinset.image Prod.fst
  obtain ⟨ω, Q, hQ, hg⟩ := finite_choice hv J
  obtain ⟨P, hp, he⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ ω))
  have hf : project P.val (project Q v) = project Q v := by
    apply fixed_pattern
    intro x hx
    rw [← show ω x.1 = x.2 from he x hx]
    exact hg x.1 (Finset.mem_biUnion.mpr ⟨P, hp, Finset.mem_image.mpr
      ⟨x, List.mem_toFinset.mpr hx, rfl⟩⟩)
  rw [project_comm] at hf
  exact hQ (hf ▸ project_mem Q P.property)

/-- The marked projection belongs to the subspace generated by the relations for `F` exactly
when no coloring of the plane extends `U` and avoids all translates of `F`. This holds for
every cursor. -/
theorem extension_iff (F : Finset (Pattern C)) (U : Pattern C) (z : Point) :
    project U (cursor z) ∈ generated (relations F) ↔ ¬Extends F U := by
  classical
  constructor
  · rintro h ⟨ω, hU, hw⟩
    have he := eval_vanish h hw
    rw [evaluate_project, ite_eq_left hU, evaluate_cursor] at he
    exact one_ne_zero he
  intro hn
  by_contra hv
  obtain ⟨ω, hω⟩ := outside hv
  apply hn
  refine ⟨ω, ?_, ?_⟩
  · intro x hx
    by_contra hne
    have he : ω x.1 = !x.2 := by cases h : x.2 <;> simp_all
    have ha : Agrees ω [(x.1, !x.2)] := by simp [Agrees, he]
    apply hω _ ha
    rw [project_cons, project_nil, ← gate_of_mem hx (cursor z), gate_opposite]
    exact (generated _).zero_mem
  · intro p P hp he
    apply hω _ he
    rw [project_comm]
    exact project_mem U (forbidden_mem hp z p)

end Cslib.FiniteStateConjugacy
