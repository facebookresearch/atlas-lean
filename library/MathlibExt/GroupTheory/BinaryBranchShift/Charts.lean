/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.SectionMaps

/-!
# Matched subtrees with full sections

For an automorphism of a finite-index subgroup, fix a depth at which full sections and
matches in both directions are available. For a match with both endpoints at least that
deep, the two child matches exist by the prefix order. They carry induced automorphisms
of the full binary group in turn.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

variable {H : Subgroup Γ} {s : MulAut H} {v w : List Bool}

/-- A depth from which sections are full and the automorphism and its inverse send rigid
subgroups to rigid subgroups. -/
structure Cut (s : MulAut H) where
  /-- Starting depth. -/
  depth : ℕ
  /-- Full stabilizer sections from this depth onward. -/
  full : ∀ v : List Bool, depth ≤ v.length → FullSection H v
  /-- The automorphism sends these rigid subgroups onto rigid subgroups. -/
  forward : ∀ v : List Bool, depth ≤ v.length → ∃ w, Matches s v w
  /-- The same holds in the opposite direction. -/
  backward : ∀ w : List Bool, depth ≤ w.length → ∃ v, Matches s v w

/-- Every automorphism of a finite-index subgroup admits such a depth. -/
theorem has_cut [H.FiniteIndex] (s : MulAut H) : Nonempty (Cut s) := by
  obtain ⟨d, hd⟩ := deep_full H
  obtain ⟨e, he⟩ := deep_match s 0
  obtain ⟨f, hf⟩ := deep_match s.symm 0
  refine ⟨max d (max e f), fun v hv => hd v (by omega), ?_, ?_⟩
  · intro v hv
    obtain ⟨w, _, h⟩ := he v (by omega)
    exact ⟨w, h⟩
  · intro w hw
    obtain ⟨v, _, h⟩ := hf w (by omega)
    exact ⟨v, h.symm⟩

/-- A match with both vertices of depth at least `D.depth`, equipped with the automorphism
induced on their stabilizer sections. -/
structure Chart (D : Cut s) where
  /-- Source vertex. -/
  src : List Bool
  /-- Target vertex. -/
  dst : List Bool
  /-- Source depth bound. -/
  left : D.depth ≤ src.length
  /-- Target depth bound. -/
  right : D.depth ≤ dst.length
  /-- Correspondence between rigid subgroups. -/
  matched : Matches s src dst
  /-- Automorphism of the full section group. -/
  aut : MulAut Γ
  /-- The automorphism is induced by the given match. -/
  induced : Induced s src dst aut

private lemma between {i : Bool} (l : v <+: w) (r : w <+: v ++ [i]) (h : v ≠ w) :
    w = v ++ [i] := by
  have hl := l.length_le
  have hn := mt l.eq_of_length h
  exact r.eq_of_length_le (by simp; omega)

namespace Chart

variable [H.FiniteIndex] {D : Cut s} (c : Chart D)

/-- For a chart of a finite-index subgroup, each source child matches a target child. -/
theorem child_match (i : Bool) :
    ∃ j : Bool, Matches s (c.src ++ [i]) (c.dst ++ [j]) := by
  obtain ⟨w, hw⟩ := D.forward (c.src ++ [i]) (c.left.trans (List.prefix_append _ _).length_le)
  have hp := (c.matched.prefix hw).mpr (List.prefix_append _ _)
  obtain ⟨_ | ⟨j, r⟩, rfl⟩ := hp
  · rw [List.append_nil] at hw
    have he := c.matched.symm.unique hw.symm
    exact (by simpa using congrArg List.length he : False).elim
  obtain ⟨v, hv⟩ := D.backward (c.dst ++ [j]) (c.right.trans (List.prefix_append _ _).length_le)
  have hl := (c.matched.prefix hv).mp (List.prefix_append _ _)
  have hr := (hv.prefix hw).mp ⟨r, by simp⟩
  have hn : c.src ≠ v := by
    rintro rfl
    have he := c.matched.unique hv
    simpa using congrArg List.length he
  exact ⟨j, between hl hr hn ▸ hv⟩

/-- For a chart of a finite-index subgroup, choose the target bit matching a given source child.
-/
noncomputable def bit (i : Bool) := (c.child_match i).choose

/-- For a chart of a finite-index subgroup, the source child and the chosen target child match.
-/
theorem match_bit (i : Bool) : Matches s (c.src ++ [i]) (c.dst ++ [c.bit i]) :=
  (c.child_match i).choose_spec

/-- For a chart of a finite-index subgroup, restrict the chart to the chosen source child and
its matching target. -/
noncomputable def child (i : Bool) : Chart D :=
  let l := c.left.trans (List.prefix_append c.src [i]).length_le
  let r := c.right.trans (List.prefix_append c.dst [c.bit i]).length_le
  let h := (c.match_bit i).induced (D.full _ l) (D.full _ r)
  ⟨_, _, l, r, c.match_bit i, h.choose, h.choose_spec⟩

/-- For a chart of a finite-index subgroup, the new source is obtained by appending the chosen
source bit. -/
@[simp] theorem child_src (i : Bool) : (c.child i).src = c.src ++ [i] := rfl

/-- For a chart of a finite-index subgroup, the new target is obtained by appending the matched
bit. -/
@[simp] theorem child_dst (i : Bool) : (c.child i).dst = c.dst ++ [c.bit i] := rfl

/-- For a chart of a finite-index subgroup, distinct source children have distinct targets. -/
theorem bit_injective : Function.Injective c.bit := by
  intro i j he
  have hi := c.match_bit i
  rw [he] at hi
  simpa using hi.symm.unique (c.match_bit j).symm

/-- For a chart of a finite-index subgroup, the induced automorphism intertwines root
permutations via the matching of children. -/
theorem root_aut (g : Γ) (i : Bool) : root (c.aut g) (c.bit i) = c.bit (root g i) := by
  obtain ⟨x, hx, he, rfl⟩ := D.full c.src c.left g
  have hh := (c.match_bit i).translate ⟨x, hx⟩
  have hp := c.matched.fixes (g := ⟨x, hx⟩) he
  have h := c.induced ⟨x, hx⟩ he
  simp only [act_append, he, hp, act_cons, act_nil, ← h] at hh
  simpa using hh.unique (c.match_bit _)

/-- For a chart of a finite-index subgroup, the image of a root fixer has section at the matched
bit given by applying the child automorphism to the original section. -/
theorem sec_aut {g : Γ} (hg : root g false = false) (i : Bool) :
    sec (c.aut g) (c.bit i) = (c.child i).aut (sec g i) := by
  obtain ⟨x, hx, he, rfl⟩ := D.full c.src c.left g
  have hp : act x (c.child i).src = (c.child i).src := by
    simp [act_append, he, act_cons, root_fix hg]
  have h := (c.child i).induced ⟨x, hx⟩ hp
  rw [child_src, child_dst, Subgroup.coe_mk, atVertex_append, atVertex_append,
    ← c.induced ⟨x, hx⟩ he] at h
  exact h.symm

end Chart

end MathlibExt.GroupTheory.BinaryBranchShift
