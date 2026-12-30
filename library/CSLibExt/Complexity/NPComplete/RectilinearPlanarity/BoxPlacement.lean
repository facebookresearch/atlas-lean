/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.TubePlacement
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Separation

/-!
# Replacing the routes of the balanced grid

Each route has at most two bends. Its segment headings give the axes
for the replacement, with the sign selecting a reflection. The local
drawing occupies its assigned region except at the primary endpoints.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open scoped Fin.CommRing

namespace Mesh

variable {m : Mesh} {q : Link → ℤ} {e : Link} {p : Placement}

/-- In a grid for a balanced assignment each link admits a local
drawing of the device of weight `(q e).natAbs` between the two scaled
primary sites, using the link's reserved region. -/
theorem Balanced.patch (b : m.Balanced q) (g : Grid (m.vertices q) (darts (m.faces q)) p)
    (he : e ∈ m.links) :
    ∃ P, Patch e (q e).natAbs (triple (p (node e.1))) (triple (p (node (tip e))))
      (reserve p q e) P := by
  let r := route q e
  have h (u v : ℕ) (i) (ha : (⟨u, i, v⟩ : Dart) ∈ r.chain) :
      Goes (p u) (p v) i ∧ ∀ z, Between (p u) (p v) z i → z ∈ core p q e :=
    ⟨g.fits _ (b.segment he ha), fun _ hz => .inr ⟨_, ha, hz⟩⟩
  have hn {u} (hu : u ∈ r.bends) : p u ∈ core p q e := .inl ⟨_, hu, rfl⟩
  have hx : p r.u ∈ rail p q e := .inl rfl
  have hy : p r.v ∈ rail p q e := .inr (.inl rfl)
  have ht : |r.t| ≤ 2 := b.small _ he
  change ∃ P, Patch e r.t.natAbs (triple (p r.u)) (triple (p r.v)) (reserve p q e) P
  by_cases hz : r.t = 0
  · obtain ⟨hg, hh⟩ := h r.u r.v r.i (by simp [Course.chain, Course.walk, hz])
    rw [hz]
    exact Patch.plain e hg.triple fun _ => Tube.segment hx hy core_sub hh
  have hb := hn (u := r.b) (by simp [Course.bends, hz]; split <;> simp)
  obtain ⟨h₁, ha⟩ := h r.u r.b r.i (by simp [Course.chain, Course.walk, hz])
  have ha' : (r.t.natAbs : ℤ) = |r.t| := Int.natCast_natAbs _
  by_cases hu : |r.t| = 1
  · obtain ⟨h₂, hd⟩ := h r.b r.v r.last (by simp [Course.chain, Course.walk, hz, hu])
    have hp : r.last ≠ r.i ∧ r.last ≠ r.i + 2 := by
      have hh : r.t = 1 ∨ r.t = -1 := by rw [abs_le] at ht; omega
      rcases hh with h' | h' <;> rw [Course.last, h'] <;> generalize r.i = u <;> revert u <;> decide
    rw [show r.t.natAbs = 1 by rw [abs_le] at ht; omega]
    exact Tube.elbow e h₁ h₂ hp.1 hp.2 core_sub hx hy hb ha hd
  let i := r.i + if r.t < 0 then 3 else 1
  have hc := hn (u := r.c) (by simp [Course.bends, hz, hu])
  obtain ⟨h₂, hm⟩ := h r.b r.c i (by simp [Course.chain, Course.walk, hz, hu, i])
  obtain ⟨h₃, hd⟩ := h r.c r.v r.last (by simp [Course.chain, Course.walk, hz, hu])
  have hs : Span (p r.b) (p r.c) i ⊆ core p q e := by
    rintro z (rfl | rfl | h')
    · exact hb
    · exact hc
    · exact hm _ h'
  have hl : r.last + 2 = r.i := by
    have hh : r.t = 2 ∨ r.t = -2 := by rw [abs_le] at ht; omega
    rcases hh with h' | h' <;> rw [Course.last, h', add_assoc] <;>
      exact add_eq_left.mpr (by decide)
  have hp : i ≠ r.i ∧ i ≠ r.i + 2 := by
    dsimp [i]
    split <;> simp
  rw [show r.t.natAbs = 2 by rw [abs_le] at ht; omega]
  refine Tube.hairpin e h₁ h₂ (by rw [← hl]; exact h₃.rev) hp.1 hp.2 core_sub hx hy hs ha ?_
  intro z hz'
  have hh := hz'.rev
  rw [← hl, show ∀ a : Fin 4, a + 2 + 2 = a by decide] at hh
  exact hd _ hh

end Mesh

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
