/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.LoopSections

/-!
# Separate sheets in the absence of a crossing loop

A consistent choice of sheet at each vertex makes one copy of the
diagram with section labels. If this copy keeps every directed edge,
it has no root swaps, so the loop group is contained in the Klein four.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Letter

/-- A product of letters other than `a` reduces to a single step in
the Klein four, preserving the bit that counts `b` and `c`. -/
theorem directed_word {w : List Letter} (h : ∀ x ∈ w, x ≠ a) :
    ∃ x, x ≠ a ∧ eval w = gen x ∧ wordBit (false, true, true) w = x.bit (false, true, true) := by
  induction w with
  | nil => exact ⟨idle, by decide, gen_idle.symm, rfl⟩
  | cons y w ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨x, hx, he, hb⟩ := ih h.2
    rw [eval_cons, he, wordBit, hb]
    have hy := h.1
    have hh (g : Γ) (i : Bool)
        (hg : (g = 1 ∧ i = false) ∨ (g = gen b ∧ i = true) ∨
              (g = gen c ∧ i = true) ∨ (g = gen d ∧ i = false)) :
        ∃ z, z ≠ a ∧ g = gen z ∧ i = z.bit (false, true, true) := by
      rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨idle, by decide, gen_idle.symm, rfl⟩
      · exact ⟨b, by decide, rfl, rfl⟩
      · exact ⟨c, by decide, rfl, rfl⟩
      · exact ⟨d, by decide, rfl, rfl⟩
    apply hh
    cases x <;> cases y <;> simp_all [klein_table, Letter.bit]

namespace Diagram

variable {V E : Type} {G : Diagram V E}

/-- A coherent choice of sheet agrees with passage along each edge. -/
def Coherent (G : Diagram V E) (f : V → Bool) :=
  ∀ e, (G.lab e).pass (f (G.src e)) = f (G.dst e)

/-- Inactive diagrams have a coherent coloring with either prescribed starting bit. -/
theorem coloring (ha : ¬ G.Active) (u : V) (i : Bool) :
    ∃ f, G.Coherent f ∧ f u = i := by
  have ht : G.Fits (true, false, false) := not_not.mp ha
  obtain ⟨g, hg⟩ := ht
  let k := g u ^^ i
  refine ⟨fun v => g v ^^ k, ?_, by simp [k]⟩
  intro e
  specialize hg e
  have hs : ∀ (x : Letter) (p q k : Bool),
      (x.bit (true, false, false) ^^ (p ^^ q)) = false →
      x.pass (p ^^ k) = (q ^^ k) := by
    intro x
    cases x <;> decide
  exact hs _ _ _ _ hg

/-- Relabel the edges by their sections on one choice of sheets. -/
def layer (G : Diagram V E) (f : V → Bool) : Diagram V E :=
  ⟨G.src, G.dst, fun e => (G.lab e).part (f (G.src e))⟩

variable {f : V → Bool} {u v : V} {w : List Letter}

private lemma follow {x : Letter} (h : G.Coherent f) (s : G.Step u x v) :
    x.pass (f u) = f v ∧ (G.layer f).Step u (x.part (f u)) v := by
  cases s with
  | fwd e => exact ⟨h e, Step.fwd _⟩
  | rev e =>
    rw [← h e, part_pass, pass_pass]
    exact ⟨rfl, Step.rev _⟩

private lemma read_layer (h : G.Coherent f) (hw : G.Read u w v) :
    (G.layer f).Read u (parts w (f u)) v := by
  induction hw with
  | nil => exact Read.nil _
  | cons s _ ih =>
    obtain ⟨he, hs⟩ := follow h s
    rw [parts, he]
    exact Read.cons hs ih

private lemma in_lift {x : Letter} (h : G.Coherent f) (s : (G.layer f).Step u x v) :
    G.lift.Step (u, f u) x (v, f v) := by
  cases s with
  | fwd e => simpa only [lift, layer, h e] using Step.fwd (G := G.lift) (e, f (G.src e))
  | rev e => simpa only [lift, layer, h e] using Step.rev (G := G.lift) (e, f (G.src e))

private lemma read_lift (h : G.Coherent f) (hw : (G.layer f).Read u w v) :
    G.lift.Read (u, f u) w (v, f v) := by
  induction hw with
  | nil => exact Read.nil _
  | cons s _ ih => exact Read.cons (in_lift h s) ih

/-- In a coherent coloring, the loop group on the corresponding layer is the section projection
of the original loop group at the color of the base. -/
theorem Coherent.loops (h : G.Coherent f) (u : V) :
    (G.layer f).loops u = child (G.loops u) (f u) := by
  apply le_antisymm
  · rw [← loops_lift]
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, read_lift h hw, rfl⟩
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, _, rfl⟩
    exact ⟨_, read_layer h hw, (sec_eval w _).symm⟩

/-- If the original diagram is connected from the base, a coherent layer is connected from that
base. -/
theorem Coherent.spans (h : G.Coherent f) (hs : G.Spans u) : (G.layer f).Spans u := by
  intro v
  obtain ⟨_, hw⟩ := hs v
  exact ⟨_, read_layer h hw⟩

private lemma no_a (ha : ∀ e, G.lab e ≠ a) (hw : G.Read u w v) : ∀ x ∈ w, x ≠ a := by
  induction hw with
  | nil => simp
  | cons s _ ih =>
    rw [List.forall_mem_cons]
    exact ⟨by cases s <;> apply ha, ih⟩

private lemma tame_no_a (ha : ∀ e, G.lab e ≠ a) (u : V) : Tame (G.loops u) := by
  have ht (g : G.loops u) : ∃ x, g.val = gen x := by
    obtain ⟨w, hw, he⟩ := g.property
    obtain ⟨x, _, hx, _⟩ := directed_word (no_a ha hw)
    exact ⟨_, he.symm.trans hx⟩
  choose j hj using ht
  let : Finite (G.loops u) := Finite.of_injective j fun x y he =>
    Subtype.ext ((hj x).trans ((congrArg gen he).trans (hj y).symm))
  exact .small _

/-- For an inactive diagram connected from `u` with finite edge set, the loop group at `u` is
tame if this holds for all lower-cost diagrams on the same vertex and edge types connected from
`u`. -/
theorem inactive [Finite E] (hs : G.Spans u) (ha : ¬ G.Active)
    (ih : ∀ J : Diagram V E, J.cost < G.cost → J.Spans u → Tame (J.loops u)) :
    Tame (G.loops u) := by
  apply Tame.join
  intro i
  obtain ⟨f, hf, rfl⟩ := coloring ha u i
  rw [← hf.loops]
  by_cases h : ∀ e, (G.layer f).lab e ≠ a
  · exact tame_no_a h u
  push Not at h
  obtain ⟨e, he⟩ := h
  apply ih _ _ (hf.spans hs)
  have he' : (G.lab e).live = true := by
    change (G.lab e).part (f (G.src e)) = a at he
    cases hx : G.lab e <;> cases hi : f (G.src e) <;> simp_all [part, Letter.live]
  exact cost_lt (fun _ hj => ((part_live _ _).mp hj).1) he' (he ▸ rfl)

end Diagram
end MathlibExt.GroupTheory.BinaryBranchShift
