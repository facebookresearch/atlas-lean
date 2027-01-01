/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Arcs
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Drawing
public import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases

/-!
# Lattice sites marked by vertices and edges

Use a diagonal pair to mark a vertex and an unordered pair of
different labels to mark an edge interior. The marks let local
conditions on segments enforce separation across a whole drawing.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open StatMech.Onsager
open scoped Fin.CommRing

/-- A placement of labels and a single unordered pair marking each
lattice site. Marks away from the drawn graph are arbitrary. -/
structure Plot (α : Type*) where
  /-- Site assigned to a label. -/
  atSite : α → ℤ × ℤ
  /-- The mark at a site. -/
  mark : ℤ × ℤ → Sym2 α

namespace Plot

variable {α : Type*} (p : Plot α) {a b c d : α} {i j k r : Fin 4}

/-- A label occupies its site with the corresponding diagonal mark. -/
def Pin (a : α) := p.mark (p.atSite a) = s(a, a)

/-- A positive-length segment of heading `i` with marked endpoints
and every strictly interior lattice site marked by the endpoint pair. -/
structure Line (a b : α) (i : Fin 4) : Prop where
  /-- Initial label. -/
  src : p.Pin a
  /-- Terminal label. -/
  dst : p.Pin b
  /-- The segment follows the given direction. -/
  goes : Goes (p.atSite a) (p.atSite b) i
  /-- Interior marks. -/
  inner : ∀ z, Between (p.atSite a) (p.atSite b) z i → p.mark z = s(a, b)

/-- The two labels have a marked segment in some direction. -/
def Edge (a b : α) := ∃ i, p.Line a b i

variable {p}

/-- Marked labels at the same site coincide. -/
theorem Pin.inj (ha : p.Pin a) (hb : p.Pin b) (h : p.atSite a = p.atSite b) : a = b := by
  unfold Pin at ha hb
  rw [h, hb] at ha
  simpa [Sym2.eq_iff] using ha.symm

/-- Reverse a marked segment and its direction. -/
theorem Line.rev (h : p.Line a b i) : p.Line b a (i + 2) := by
  refine ⟨h.dst, h.src, h.goes.rev, fun z hz => ?_⟩
  have hr := hz.rev
  rw [show ∀ i : Fin 4, i + 2 + 2 = i by decide] at hr
  rw [h.inner _ hr, Sym2.eq_iff]
  exact .inr ⟨rfl, rfl⟩

/-- No marked vertex lies strictly inside a marked segment. -/
theorem Line.clear (h : p.Line a b i) (hc : p.Pin c) :
    ¬Between (p.atSite a) (p.atSite b) (p.atSite c) i := by
  intro hz
  have e := Sym2.eq_iff.mp ((h.inner _ hz).symm.trans hc)
  have he : a = c := e.elim And.left And.left
  have hg := hz.1
  rw [he] at hg
  fin_cases i <;> simp [Goes] at hg

/-- Two marked segments leaving one vertex for distinct labels have
different directions. -/
theorem Line.distinct (h : p.Line a b i) (g : p.Line a c j) (hne : b ≠ c) : i ≠ j := by
  rintro rfl
  have h₁ := h.goes
  have h₂ := g.goes
  have hc : p.atSite b = p.atSite c ∨ Between (p.atSite a) (p.atSite c) (p.atSite b) i ∨
      Between (p.atSite a) (p.atSite b) (p.atSite c) i := by
    fin_cases i <;> simp [Goes, Between, Prod.ext_iff] at h₁ h₂ ⊢ <;> omega
  exact hc.elim (fun e => hne (h.dst.inj g.dst e))
    (fun he => he.elim (g.clear h.dst) (h.clear g.dst))

/-- Two marked segments that can be followed without returning to the
initial label do not immediately reverse. -/
theorem Line.next (h : p.Line a b i) (g : p.Line b c j) (hne : a ≠ c) : j ≠ i + 2 :=
  Ne.symm (h.rev.distinct g hne)

/-- An arc in both directions, with marked endpoints, opposite turns
and all interior marks in the specified set. -/
structure Path (p : Plot α) (a b : α) (i j : Fin 4) (t : ℤ) (S : Set (Sym2 α)) : Prop where
  /-- Initial label. -/
  src : p.Pin a
  /-- Terminal label. -/
  dst : p.Pin b
  /-- Forward traversal. -/
  pos : Arc (p.atSite a) (p.atSite b) i j t (p.mark ⁻¹' S)
  /-- Backward traversal. -/
  neg : Arc (p.atSite b) (p.atSite a) (j + 2) (i + 2) (-t) (p.mark ⁻¹' S)

/-- A segment gives two opposite arcs with zero internal turn and
only the segment mark allowed in the interior. -/
theorem Line.path (h : p.Line a b i) : p.Path a b i i 0 {s(a, b)} := by
  refine ⟨h.src, h.dst, h.goes.arc.mono (fun z hz => h.inner _ hz), ?_⟩
  rw [neg_zero]
  apply h.rev.goes.arc.mono
  intro z hz
  exact (h.rev.inner _ hz).trans (Sym2.eq_iff.mpr (.inr ⟨rfl, rfl⟩))

variable {S T : Set (Sym2 α)} {s t : ℤ}

/-- Join two paths at a nonreversing turn, adding the two internal turn sums and the
joining turn. The allowed mark sets must be disjoint and omit the shared endpoint mark,
which is added to their union. -/
theorem Path.join (h : p.Path a b i j s S) (g : p.Path b c k r t T)
    (hn : k ≠ j + 2) (hs : s(b, b) ∉ S) (ht : s(b, b) ∉ T) (hd : Disjoint S T) :
    p.Path a c i r (s + ons_turnPow j k + t) (insert s(b, b) (S ∪ T)) := by
  have hu : p.atSite b ∉ p.mark ⁻¹' S := by simpa [show p.mark (p.atSite b) = s(b, b) from h.dst]
  have hv : p.atSite b ∉ p.mark ⁻¹' T := by simpa [show p.mark (p.atSite b) = s(b, b) from h.dst]
  have he : Disjoint (p.mark ⁻¹' S) (p.mark ⁻¹' T) :=
    Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp hd ha hb
  refine ⟨h.src, g.dst, h.pos.join g.pos hu hv he ?_, ?_⟩
  · rintro z (rfl | hz)
    · exact .inl h.dst
    · exact .inr hz
  · have ht' : ons_turnPow (k + 2) (j + 2) = -ons_turnPow j k :=
      (by decide : ∀ a b : Fin 4, b ≠ a + 2 →
        ons_turnPow (b + 2) (a + 2) = -ons_turnPow a b) _ _ hn
    rw [show -(s + ons_turnPow j k + t) = -t + ons_turnPow (k + 2) (j + 2) + -s by omega]
    apply g.neg.join h.neg hv hu he.symm
    rintro z (rfl | hz)
    · exact .inl h.dst
    · exact .inr (Or.symm hz)

end Plot

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
