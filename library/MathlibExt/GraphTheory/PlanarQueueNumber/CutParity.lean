/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.DualConnectivity
public import MathlibExt.GraphTheory.PlanarQueueNumber.ForestBoundary

/-! # The primal edge graph of a cut of the geometric dual -/

namespace PlanarQueueNumber.Geometry.Faces

open Set SimpleGraph

/-- **Primal edge cut.** The primal edges with one incident dual face in $S$ and the other outside
$S$. -/
@[expose] public def edgeCut {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (S : Set (Option (Cell G f))) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬ (leftOf G f a b ∈ S ↔ leftOf G f b a ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hi => h.2 hi.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

-- For different endpoint labels, a triangular cell contains both if and only if it is one of the
-- two faces of the directed segment between them.
public theorem cell_incident_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (hs : Separated G f) (hgp : GeneralPosition f) {a b : V} (hab : a ≠ b) {t : Cell G f} :
    a ∈ t.val ∧ b ∈ t.val ↔ leftOf G f a b = some t ∨ leftOf G f b a = some t := by
  constructor
  · obtain ⟨s,u,v,w,h,rfl⟩ := t
    have h₀ := leftOf_eq_some hs hgp h
    have h₁ := leftOf_eq_some hs hgp h.cyclic
    have h₂ := leftOf_eq_some hs hgp h.cyclic.cyclic
    rw [cellOf_cyclic h] at h₁
    rw [cellOf_cyclic h.cyclic, cellOf_cyclic h] at h₂
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro ⟨(rfl | rfl | rfl),(rfl | rfl | rfl)⟩ <;>
      first
      | contradiction
      | exact Or.inl h₀
      | exact Or.inl h₁
      | exact Or.inl h₂
      | exact Or.inr h₀
      | exact Or.inr h₁
      | exact Or.inr h₂
  · rintro (he | he) <;> obtain ⟨c,h,rfl⟩ := triangle_of_leftOf_some he <;> simp [cellOf]

-- The same triangular cell cannot occur on both sides of a directed edge.
public theorem not_opposite_self {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    {a b : V} {t : Cell G f} (hl : leftOf G f a b = some t) (hr : leftOf G f b a = some t) :
      False := by
  obtain ⟨c,h,rfl⟩ := triangle_of_leftOf_some hl
  obtain ⟨d,h',he⟩ := triangle_of_leftOf_some hr
  have hmem : c ∈ (cellOf h').val := he ▸ (by simp [cellOf])
  simp only [cellOf, Finset.mem_insert, Finset.mem_singleton] at hmem
  obtain hcb | hca | rfl := hmem
  · exact h.distinct.2.1 hcb.symm
  · exact h.distinct.2.2 hca.symm
  · have e : Orient f b a c = -Orient f a b c := by
      simp only [Orient,cross,Prod.fst_sub,Prod.snd_sub]
      ring
    linarith [h.1,h'.1]

private theorem coefficient {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (hs : Separated G f) (hgp : GeneralPosition f) {a b c : V} (h : EmptyTri f G a b c) (u v : V) :
    triangleBoundary a b c s(u,v) =
      (if leftOf G f u v = some (cellOf h) then 1 else 0) +
      (if leftOf G f v u = some (cellOf h) then 1 else 0) := by
  classical
  have hd := h.distinct
  let t := cellOf h
  have mem (z : V) : z ∈ t.val ↔ z = a ∨ z = b ∨ z = c := by simp [t,cellOf]
  have eqv : (s(a,b) = s(u,v) ∨ s(b,c) = s(u,v) ∨ s(c,a) = s(u,v)) ↔
      u ≠ v ∧ u ∈ t.val ∧ v ∈ t.val := by
    simp only [Sym2.eq_iff, mem]
    grind
  have sel : (leftOf G f u v = some t ∨ leftOf G f v u = some t) ↔
      u ≠ v ∧ u ∈ t.val ∧ v ∈ t.val := by
    by_cases huv : u = v
    · subst v
      have no : leftOf G f u u ≠ some t := fun e => not_opposite_self e e
      simp [no]
    · exact (cell_incident_iff hs hgp huv).symm.trans ⟨fun h => ⟨huv,h⟩, And.right⟩
  change triangleBoundary a b c _ = (if _ = some t then _ else _) + (if _ = some t then _ else _)
  have neq := not_opposite_self (G := G) (f := f) (a := u) (b := v) (t := t)
  have dis₁ : s(a,b) ≠ s(b,c) := by intro he; have hh := Sym2.eq_iff.mp he; grind
  have dis₂ : s(a,b) ≠ s(c,a) := by intro he; have hh := Sym2.eq_iff.mp he; grind
  have dis₃ : s(b,c) ≠ s(c,a) := by intro he; have hh := Sym2.eq_iff.mp he; grind
  have he := eqv.trans sel.symm
  simp only [triangleBoundary,Finsupp.add_apply,Finsupp.single_apply]
  split_ifs <;> first | rfl | grind

private theorem sum_indicator {D : Type*} [Fintype D] [DecidableEq D] {S : Set (Option D)}
    [DecidablePred (· ∈ S)]
    (he : none ∉ S) (x : Option D) :
    (∑ t ∈ Finset.univ.filter (fun t : D => some t ∈ S), (if x = some t then (1 : ZMod 2) else 0)) =
      if x ∈ S then 1 else 0 := by
  cases x with
  | none => simp [he]
  | some t => by_cases ht : some t ∈ S <;> simp [ht]

/-- **Triangle-boundary expansion.** Enumerating the selected faces once by their three vertices,
their mod-two boundary sum is exactly the edge chain of the geometric dual cut. The exterior is
not a selected face. -/
public theorem cut_chain_presentation {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (hs : Separated G f) (hgp : GeneralPosition f) (S : Set (Option (Cell G f)))
    (he : none ∉ S) [Fintype (edgeCut S).edgeSet] :
    ∃ (A : Finset (Cell G f)) (a b c : Cell G f → V), (∀ t, t ∈ A ↔ some t ∈ S) ∧
      (∀ t, ∃ h : EmptyTri f G (a t) (b t) (c t), cellOf h = t) ∧
      ∑ t ∈ A, triangleBoundary (a t) (b t) (c t) = ∑ e ∈ (edgeCut S).edgeFinset,
        Finsupp.single e 1 := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  let cellFinite : Fintype (Cell G f) := Fintype.ofFinite _
  choose a b c h eqs using fun t : Cell G f => t.property
  let A := Finset.univ.filter (fun t : Cell G f => some t ∈ S)
  refine ⟨A,a,b,c,fun t => by simp [A],fun t => ⟨h t,Subtype.ext (eqs t).symm⟩,?_⟩
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Finsupp.finsetSum_apply,Finsupp.single_apply]
    have hin (t : Cell G f) : cellOf (h t) = t := Subtype.ext (eqs t).symm
    have hc (t : Cell G f) : triangleBoundary (a t) (b t) (c t) s(x,y) =
        (if leftOf G f x y = some t then 1 else 0) + (if leftOf G f y x = some t then 1 else 0) :=
          by
      rw [coefficient hs hgp (h t), hin t]
    simp_rw [hc]
    rw [Finset.sum_add_distrib, sum_indicator he, sum_indicator he]
    have hsum : (∑ e ∈ (edgeCut S).edgeFinset, (if e = s(x,y) then (1 : ZMod 2) else 0)) =
        if (edgeCut S).Adj x y then 1 else 0 := by simp [SimpleGraph.mem_edgeSet]
    rw [hsum]
    have present {u w : V} (hm : leftOf G f u w ∈ S) : G.Adj u w := by
      cases hh : leftOf G f u w with
      | none => exact (he (hh ▸ hm)).elim
      | some t => obtain ⟨_,hh,_⟩ := triangle_of_leftOf_some hh; exact hh.2.1
    by_cases hl : leftOf G f x y ∈ S <;> by_cases hr : leftOf G f y x ∈ S
    · simp [edgeCut,hl,hr,show (1:ZMod 2)+1=0 by decide]
    · simp [edgeCut,hl,hr,present hl]
    · simp [edgeCut,hl,hr,(present hr).symm]
    · simp [edgeCut,hl,hr]

/-- **Even degrees on the cut.** Every cut of the actual two-sided face incidences that omits the
exterior has even degree at every primal vertex. -/
public theorem edgeCut_even {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ}
    (hs : Separated G f) (hgp : GeneralPosition f) (S : Set (Option (Cell G f))) (he : none ∉ S)
    [DecidableRel (edgeCut S).Adj] (v : V) : Even ((edgeCut S).degree v) := by
  classical
  obtain ⟨A,a,b,c,_,h,bd⟩ := cut_chain_presentation hs hgp S he
  apply even_degree_of_triangle_boundary A a b c _ bd v
  intro t _
  obtain ⟨face,_⟩ := h t
  exact ⟨face.distinct.1,face.distinct.2.1,face.distinct.2.2.symm⟩

/-- **Tricolored face in a filling.** If exactly one boundary edge of a bounded face region has
colors zero and one, the selected region contains an actual empty face whose vertices have three
different colors. -/
public theorem rainbow_in_filling {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (hs : Separated G f) (hgp : GeneralPosition f) {S : Set (Option (Cell G f))}
    (he : none ∉ S) (color : V → Fin 3)
    (hdoor : ∃! e : Sym2 V, e ∈ (edgeCut S).edgeSet ∧ e.map color = s(0, 1)) :
    ∃ a b c, ∃ h : EmptyTri f G a b c, some (cellOf h) ∈ S ∧
      MathlibExt.Combinatorics.Sperner.IsRainbow (color a) (color b) (color c) := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  obtain ⟨A,a,b,c,hm,h,bd⟩ := cut_chain_presentation hs hgp S he
  obtain ⟨t,ht,hr⟩ := exists_rainbow_of_boundary A (edgeCut S).edgeFinset a b c color bd
    (by simpa using hdoor)
  obtain ⟨face,eq⟩ := h t
  exact ⟨a t,b t,c t,face,by rw [eq]; exact (hm t).mp ht,hr⟩

end PlanarQueueNumber.Geometry.Faces
