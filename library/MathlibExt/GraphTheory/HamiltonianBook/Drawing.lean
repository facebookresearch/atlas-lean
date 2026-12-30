/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.BookThicknessOfSubdivisionsDefs
public import MathlibExt.GraphTheory.HamiltonianBook.Interpolation
import MathlibExt.GraphTheory.HamiltonianBook.Tents
import MathlibExt.GraphTheory.OpenGardenProblem46634Wanted
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.EquivFin

/-!
# Drawing a graph on two pages

Given a two-page book embedding of a finite simple graph, mark each interior integer
of every edge interval. The signed tent inequalities produce a height function, and the
chord comparison gives the segment intersection condition even for edges with no marks.
-/

namespace MathlibExt.GraphTheory.HamiltonianBook

variable {V : Type} {G : SimpleGraph V}

private theorem orient {a b : V} (f : V → ℝ × ℝ) (pos : V → ℕ)
    (hinj : Function.Injective pos) (h : G.Adj a b) :
    ∃ u v, G.Adj u v ∧ pos u < pos v ∧ ({a, b} : Set V) = {u, v} ∧
      ({f a, f b} : Set (ℝ × ℝ)) = {f u, f v} ∧
      SimpleGraph.Segment (f a) (f b) = SimpleGraph.Segment (f u) (f v) := by
  rcases lt_or_gt_of_ne (hinj.ne h.ne) with hab | hba
  · exact ⟨a, b, h, hab, rfl, rfl, rfl⟩
  · exact ⟨b, a, h.symm, hba, Set.pair_comm _ _, Set.pair_comm _ _,
      MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung.segment_comm _ _⟩

/-- Every finite simple graph with a two-page book embedding has a straight-line
planar drawing. The proof uses the spine positions as vertex abscissae. -/
public theorem planar_of_book [Finite V]
    (h : BookThicknessOfSubdivisionsWanted.HasBookEmbedding G 2) : G.IsPlanar := by
  obtain ⟨pos, inj, page, pages⟩ := h
  let E := {e : V × V // G.Adj e.1 e.2}
  let I := Σ e : E, {t : Fin (pos e.val.2) // pos e.val.1 < t.val}
  let L := fun e : I => pos e.1.val.1
  let J := fun e : I => e.2.val.val
  let R := fun e : I => pos e.1.val.2
  let C := fun e : I => page ⟨s(e.1.val.1, e.1.val.2), e.1.property⟩
  have same : ∀ e f, L e = L f → R e = R f → C e = C f := by
    intro e f h₁ h₂
    apply congrArg page
    apply Subtype.ext
    change s(e.1.val.1, e.1.val.2) = s(f.1.val.1, f.1.val.2)
    rw [inj h₁, inj h₂]
  have cross : ∀ e f, L e < L f → L f < R e → R e < R f → C e ≠ C f := by
    intro e f hl hm hr
    apply pages
    exact ⟨_, _, _, _, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _, e.1.property.ne,
      Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _, f.1.property.ne, .inl ⟨hl, hm, hr⟩⟩
  obtain ⟨y, hy⟩ := exists_heights L J R C (fun e => ⟨e.2.property, e.2.val.isLt⟩) same cross
  have fits {u v} (huv : G.Adj u v) :
      Fits y (pos u) (pos v) (page ⟨s(u, v), huv⟩) :=
    fun j hj hk => hy ⟨⟨(u, v), huv⟩, ⟨⟨j, hk⟩, hj⟩⟩
  let f := fun v : V => ((pos v : ℝ), y (pos v))
  have hf : Function.Injective f := by
    intro u v h
    have he : (pos u : ℝ) = pos v := congrArg Prod.fst h
    exact inj (by exact_mod_cast he)
  refine Or.inr ⟨f, hf, fun _ _ h => hf.ne h.ne, ?_⟩
  intro a b c d hab hcd hn
  obtain ⟨u, v, huv, h₁, e₁, p₁, q₁⟩ := orient f pos inj hab
  obtain ⟨w, x, hwx, h₂, e₂, p₂, q₂⟩ := orient f pos inj hcd
  rw [e₁, e₂] at hn
  rw [p₁, p₂, q₁, q₂]
  refine chords_meet y h₁ h₂ (fun hl hr => hn (by rw [inj hl, inj hr])) (fits huv) (fits hwx) ?_
  intro hc
  apply pages
  exact ⟨u, v, w, x, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _, huv.ne,
    Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _, hwx.ne, hc⟩

end MathlibExt.GraphTheory.HamiltonianBook
