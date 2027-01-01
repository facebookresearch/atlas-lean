/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.BoxPlacement
import Mathlib.Tactic.Choose

/-!
# Drawing the graph of a weighted mesh

Use the scaled grid at each primary label, and each link's local
plot at its private labels. The local marks on reserved regions
and diagonal marks at primary vertices are compatible because the
regions are disjoint and avoid all scaled primary vertices.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

/-- The two primary endpoints of a link and, for a decorated link,
the eight private labels. -/
def OnLink (e : Link) (k : ℕ) : Label → Prop
  | .inl u => u = e.1 ∨ u = tip e
  | .inr (d, _) => d = e ∧ k ≠ 0

/-- Every piece uses only labels of its link. -/
theorem onLink_pieces (e : Link) (k : ℕ) :
    ∀ d ∈ pieces e k, OnLink e k d.1 ∧ OnLink e k d.2 := by
  unfold pieces
  split_ifs <;> simp_all [OnLink, post, baseLabel]

namespace Mesh

variable {m : Mesh} {p : Placement} {q : Link → ℤ} {k : Link → ℕ}

private theorem marks (b : m.Balanced q) (g : Grid (m.vertices q) (darts (m.faces q)) p)
    (P : Link → Plot Label) :
    ∃ f : ℤ × ℤ → Sym2 Label,
      (∀ e ∈ m.links, ∀ z ∈ reserve p q e, f z = (P e).mark z) ∧
      ∀ v ∈ m.points, f (triple (p (node v))) = s(baseLabel v, baseLabel v) := by
  classical
  let A (z : ℤ × ℤ) := ∃ e ∈ m.links, z ∈ reserve p q e
  let B (z : ℤ × ℤ) := ∃ v ∈ m.points, triple (p (node v)) = z
  refine ⟨fun z => if h : A z then (P h.choose).mark z
    else if h : B z then s(baseLabel h.choose, baseLabel h.choose)
    else s(baseLabel (0,0), baseLabel (0,0)), ?_, ?_⟩
  · intro e he z hz
    have ha : A z := ⟨e, he, hz⟩
    simp only [dite_eq_left ha]
    have h : ha.choose = e := by
      by_contra hn
      exact Set.disjoint_left.mp (b.separate g ha.choose_spec.1 he hn) ha.choose_spec.2 hz
    rw [h]
  · intro v hv
    have hn : ¬A (triple (p (node v))) := by
      rintro ⟨e, he, hz⟩
      exact b.free g he hv hz
    have hh : B (triple (p (node v))) := ⟨v, hv, rfl⟩
    simp only [dite_eq_right hn, dite_eq_left hh]
    have he : triple (p (node hh.choose)) = triple (p (node v)) := hh.choose_spec.2
    have heq : p (node hh.choose) = p (node v) := by
      have hi : Function.Injective triple := by
        intro x y h
        simp only [triple, Prod.mk.injEq] at h
        exact Prod.ext (by omega) (by omega)
      exact hi he
    rw [node_eq.mp (g.injective (node_mem.mpr hh.choose_spec.1) (node_mem.mpr hv) heq)]

/-- A balanced signing whose absolute values agree with the link
weights on the mesh gives a marked drawing of every piece. -/
theorem Balanced.realize (b : m.Balanced q) (hk : ∀ e ∈ m.links, (q e).natAbs = k e) :
    ∃ D, m.Draws k D := by
  obtain ⟨p, g⟩ := b.draw
  have patches (e) (he : e ∈ m.links) :
      ∃ P, Patch e (k e) (triple (p (node e.1))) (triple (p (node (tip e))))
        (reserve p q e) P := by
    rw [← hk _ he]
    exact b.patch g he
  let _ : Nonempty (Plot Label) := ⟨⟨fun _ => 0, fun _ => s(baseLabel (0,0), baseLabel (0,0))⟩⟩
  choose! P hP using patches
  obtain ⟨f, fr, fv⟩ := marks b g P
  let D : Plot Label := ⟨fun
    | .inl v => triple (p (node v))
    | .inr (e, i) => (P e).atSite (post e i), f⟩
  refine ⟨D, fun e he d hd => ?_⟩
  have h := hP e he
  have same (a) (ha : OnLink e (k e) a) (ha' : (P e).Pin a) :
      D.atSite a = (P e).atSite a ∧ D.Pin a := by
    rcases a with v | ⟨c,i⟩
    · rcases ha with rfl | rfl
      · exact ⟨h.left.symm, fv _ (ends he).1⟩
      · exact ⟨h.right.symm, fv _ (ends he).2⟩
    · obtain ⟨rfl, ht⟩ := ha
      exact ⟨rfl, (fr _ he _ (h.posts ht i)).trans ha'⟩
  obtain ⟨i, hl, hu⟩ := h.strokes d hd
  obtain ⟨hs, ht⟩ := onLink_pieces e (k e) d hd
  obtain ⟨h₁, ha⟩ := same _ hs hl.src
  obtain ⟨h₂, hb⟩ := same _ ht hl.dst
  refine ⟨i, ha, hb, by rw [h₁, h₂]; exact hl.goes, ?_⟩
  rw [h₁, h₂]
  exact fun z hz => (fr _ he _ (hu z hz)).trans (hl.inner z hz)

/-- On a padded mesh the pieces have a marked drawing exactly when
the link weights are the absolute values of a balanced assignment. -/
theorem Padded.draws_iff (hp : m.Padded k) :
    (∃ p, m.Draws k p) ↔ ∃ q, m.Balanced q ∧ ∀ e ∈ m.links, (q e).natAbs = k e :=
  ⟨fun ⟨_, h⟩ => h.sign hp, fun ⟨_, b, hk⟩ => b.realize hk⟩

end Mesh

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
