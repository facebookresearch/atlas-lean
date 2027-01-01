/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Boxes

/-!
# The signed turn inside a link device

The selected paths run through private vertices `0,3,2` for a
single turn and `0,1` for a double turn. The attachment direction
is forced at each end by the extra rectangles.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open StatMech.Onsager
open scoped Fin.CommRing

/-- Each listed piece of a link has a marked segment in the plot. -/
def Drawn (p : Plot Label) (e : Link) (k : ℕ) :=
  ∀ d ∈ pieces e k, p.Edge d.1 d.2

namespace Drawn

variable {p : Plot Label} {e : Link} {k : ℕ} {i j : Fin 4}

private theorem lastMark (e : Link) (u : ℕ × ℕ) (i : Fin 8) :
    LinkMark e s(post e i, baseLabel u) := by
  rw [Sym2.eq_swap]
  exact .lead _ _

private theorem elbow (h : p.Line (baseLabel e.1) (post e 0) j)
    (a : p.Line (post e 0) (post e 3) j) (b : p.Line (post e 3) (post e 2) i)
    (c : p.Line (post e 2) (baseLabel (tip e)) i) :
    p.Path (baseLabel e.1) (baseLabel (tip e)) j i (ons_turnPow j i) {z | LinkMark e z} := by
  have h₁ := h.path.join a.path (h.next a (by simp [baseLabel, post]))
    (by simp [post, baseLabel]) (by simp [post]) (by simp [post, baseLabel])
  have h₂ := h₁.join b.path (a.next b (by simp [post]))
    (by simp [post, baseLabel]) (by simp [post]) (by simp [post, baseLabel])
  have h₃ := h₂.join c.path (b.next c (by simp [baseLabel, post]))
    (by simp [post, baseLabel]) (by simp [post, baseLabel]) (by simp [post, baseLabel])
  simp only [show ∀ i : Fin 4, ons_turnPow i i = 0 by decide, zero_add, add_zero] at h₃
  apply h₃.mono
  simp [Set.insert_subset_iff, LinkMark.localPair, LinkMark.lead, lastMark]

private theorem hairpin (h : p.Line (baseLabel e.1) (post e 0) j)
    (a : p.Line (post e 0) (post e 1) i) (b : p.Line (post e 1) (baseLabel (tip e)) (j + 2)) :
    p.Path (baseLabel e.1) (baseLabel (tip e)) j (j + 2)
      (ons_turnPow j i + ons_turnPow i (j + 2)) {z | LinkMark e z} := by
  have h₁ := h.path.join a.path (h.next a (by simp [baseLabel, post]))
    (by simp [post, baseLabel]) (by simp [post]) (by simp [post, baseLabel])
  have h₂ := h₁.join b.path (a.next b (by simp [baseLabel, post]))
    (by simp [post, baseLabel]) (by simp [post, baseLabel]) (by simp [post, baseLabel])
  simp only [zero_add, add_zero] at h₂
  apply h₂.mono
  simp [Set.insert_subset_iff, LinkMark.localPair, LinkMark.lead, lastMark]

/-- In a plot drawing all pieces of a link of weight at most two,
there is a path in both directions with that absolute internal turn
and only permitted link marks in the interior. -/
theorem path (h : Drawn p e k) (hk : k ≤ 2) :
    ∃ i j t, p.Path (baseLabel e.1) (baseLabel (tip e)) i j t {z | LinkMark e z} ∧
      t.natAbs = k := by
  by_cases hz : k = 0
  · subst k
    obtain ⟨i, hi⟩ := h (baseLabel e.1, baseLabel (tip e)) (by simp [pieces])
    exact ⟨i, i, 0, hi.path.mono (Set.singleton_subset_iff.mpr LinkMark.direct), rfl⟩
  simp only [Drawn, pieces, ite_eq_right hz, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨⟨hu, ⟨i, ab⟩, ⟨j, ad⟩, bc, dc, ax, xy, dy⟩, hr⟩ := h
  obtain ⟨bc', dc', hij, hne⟩ := ab.box ad bc dc (by simp [post]) (by simp [post])
  have ha := ab.lead ad hne (by simp [post]) ax xy dy hu.rev (by simp [post])
    (by simp [post]) (by simp [post]) (by simp [post, baseLabel])
    (by simp [post, baseLabel]) (by simp [post, baseLabel])
  have he := ha.rev
  rw [show ∀ i : Fin 4, i + 2 + 2 = i by decide] at he
  split at hr
  · next h₁ =>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true] at hr
      obtain ⟨cu, uv, dv, cv⟩ := hr
      have hn : j + 2 ≠ i + 2 + 2 := by
        rw [show ∀ i : Fin 4, i + 2 + 2 = i by decide]; exact hne.symm
      have hc := bc'.rev.lead dc'.rev hn (by simp [post]) cu uv dv cv (by simp [post])
        (by simp [post]) (by simp [post]) (by simp [post, baseLabel])
        (by simp [post, baseLabel]) (by simp [post, baseLabel])
      rw [show ∀ i : Fin 4, i + 2 + 2 = i by decide] at hc
      refine ⟨_, _, _, elbow he ad dc' hc, ?_⟩
      rw [h₁]
      exact (by decide : ∀ i j : Fin 4, i ≠ j → i ≠ j + 2 → (ons_turnPow j i).natAbs = 1)
        _ _ hij hne
  · next h₁ =>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true] at hr
      obtain ⟨bu, uv, cv, bv⟩ := hr
      have hb := ab.rev.lead bc' (fun h => hij (add_right_cancel h)) (by simp [post])
        bu uv cv bv (by simp [post]) (by simp [post]) (by simp [post])
        (by simp [post, baseLabel]) (by simp [post, baseLabel]) (by simp [post, baseLabel])
      refine ⟨_, _, _, hairpin he ab hb, ?_⟩
      rw [show k = 2 by omega]
      exact (by decide : ∀ i j : Fin 4, i ≠ j → i ≠ j + 2 →
        (ons_turnPow j i + ons_turnPow i (j + 2)).natAbs = 2) _ _ hij hne

end Drawn

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
