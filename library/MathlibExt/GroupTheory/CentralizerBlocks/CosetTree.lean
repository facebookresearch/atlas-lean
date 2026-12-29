/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PushoutI
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group

/-!
# The coset tree of an amalgamated product

For two injective maps from a common group, the two kinds of factor cosets form a tree.
Read the ratios of consecutive edge representatives around a hypothetical cycle.
These form a nonempty reduced word with product one. If the common subgroup is
malnormal in one factor, fixing a turn through that kind of vertex forces the acting
element to be trivial.
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks

/-- A subgroup is malnormal if conjugating any of its nonidentity elements back
into the subgroup requires a conjugator in the subgroup. -/
@[expose] public def Malnormal {P : Type*} [Group P] (B : Subgroup P) : Prop :=
  ∀ g x : P, x ≠ 1 → x ∈ B → g * x * g⁻¹ ∈ B → g ∈ B

namespace CosetTree

variable {D : Type*} [Group D] {G : Bool → Type*} [∀ i, Group (G i)]
  (φ : ∀ i, D →* G i)

local notation "P" => Monoid.PushoutI φ
local notation "inc" => Monoid.PushoutI.of (φ := φ)

/-- A vertex of the coset graph records a factor and a left coset of its image. -/
public structure Vertex where
  /-- The factor index. -/
  side : Bool
  /-- A left coset of the chosen factor. -/
  coset : P ⧸ (inc side).range

/-- The vertex of type `i` incident to the edge represented by `x`. -/
@[expose] public def point (i : Bool) (x : P) : Vertex φ :=
  ⟨i, QuotientGroup.mk x⟩

/-- Two vertices are adjacent when they have different types and share a representative. -/
@[expose] public def graph : SimpleGraph (Vertex φ) where
  Adj v w := v.side ≠ w.side ∧ ∃ x, point φ v.side x = v ∧ point φ w.side x = w
  symm := ⟨fun _ _ ⟨h, x, hv, hw⟩ ↦ ⟨h.symm, x, hw, hv⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The pushout acts on both kinds of vertices by left multiplication. -/
public instance instMulActionVertex : MulAction P (Vertex φ) where
  smul g v := ⟨v.side, g • v.coset⟩
  one_smul := by rintro ⟨i, v⟩; exact congrArg (Vertex.mk i) (one_smul P v)
  mul_smul := by
    rintro g h ⟨i, v⟩
    exact congrArg (Vertex.mk i) (mul_smul g h v)

variable {φ}

/-- Left multiplication on a vertex multiplies its representative on the left. -/
@[simp] public theorem smul_point (g : P) (i : Bool) (x : P) :
    g • point φ i x = point φ i (g * x) := rfl

/-- The action preserves vertex types. -/
@[simp] public theorem side_smul (g : P) (v : Vertex φ) : (g • v).side = v.side := rfl

/-- Equal vertices of the same type have representatives differing by a factor element,
and conversely. -/
public theorem point_eq {i : Bool} {x y : P} :
    point φ i x = point φ i y ↔ x⁻¹ * y ∈ (inc i).range := by
  constructor
  · intro h
    simp only [point, Vertex.mk.injEq, heq_eq_eq, true_and] at h
    exact QuotientGroup.eq.mp h
  · exact fun h ↦ congrArg (Vertex.mk i) (QuotientGroup.eq.mpr h)

/-- Each representative gives an edge between the two different vertex types. -/
public theorem adjacent {i j : Bool} (hne : i ≠ j) (x : P) :
    (graph φ).Adj (point φ i x) (point φ j x) := ⟨hne, x, rfl, rfl⟩

/-- Left multiplication preserves adjacency. -/
public theorem smul_adj (g : P) {v w : Vertex φ} (h : (graph φ).Adj v w) :
    (graph φ).Adj (g • v) (g • w) := by
  obtain ⟨hne, x, hv, hw⟩ := h
  refine ⟨hne, g * x, ?_, ?_⟩
  · exact (smul_point g _ _).symm.trans (congrArg (g • ·) hv)
  · exact (smul_point g _ _).symm.trans (congrArg (g • ·) hw)

/-- The graph automorphism induced by left multiplication. -/
@[expose] public def translation (g : P) : graph φ ≃g graph φ where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by
    intro v w
    change (graph φ).Adj (g • v) (g • w) ↔ _
    exact ⟨fun h ↦ by simpa using smul_adj g⁻¹ h, smul_adj g⟩

private lemma across (i j : Bool) (x : P) :
    (graph φ).Reachable (point φ i x) (point φ j x) := by
  by_cases h : i = j
  · subst i
    exact SimpleGraph.Reachable.refl _
  · exact (adjacent h x).reachable

private lemma connected (φ : ∀ i, D →* G i) : (graph φ).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨point φ false 1, ?_⟩
  rintro ⟨j, v⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
  suffices h : (graph φ).Reachable (point φ false 1) (point φ false g) from
    h.trans (across false j g)
  have step (i : Bool) (x : G i) :
      (graph φ).Reachable (point φ false 1) (point φ false (Monoid.PushoutI.of i x)) := by
    refine (across false i 1).trans ?_
    have he : point φ i 1 = point φ i (Monoid.PushoutI.of i x) :=
      point_eq.mpr ⟨x, by simp⟩
    rw [he]
    exact across i false _
  induction g using Monoid.PushoutI.induction_on with
  | of i x => exact step i x
  | base d =>
    rw [← Monoid.PushoutI.of_apply_eq_base φ false d]
    exact step _ _
  | mul x y hx hy =>
    apply hx.trans
    have h := hy.map (translation x).toHom
    change (graph φ).Reachable (x • point φ false 1) (x • point φ false y) at h
    simpa using h

private def edge (x : P) : Sym2 (Vertex φ) := s(point φ false x, point φ true x)

private lemma edge_of_incident {v w : Vertex φ} {x : P} (hne : v.side ≠ w.side)
    (hv : point φ v.side x = v) (hw : point φ w.side x = w) :
    edge x = s(v, w) := by
  have h (i j : Bool) (hij : i ≠ j) : edge x = s(point φ i x, point φ j x) := by
    cases i <;> cases j
    · exact (hij rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hij rfl).elim
  rw [h _ _ hne, hv, hw]

/-- Multiplying an edge representative on the right by a base element preserves
both endpoints. -/
public theorem point_eq_of_base {x y : P} (h : x⁻¹ * y ∈ (Monoid.PushoutI.base φ).range)
    (i : Bool) : point φ i x = point φ i y := by
  obtain ⟨d, hd⟩ := h
  exact point_eq.mpr ⟨φ i d, (Monoid.PushoutI.of_apply_eq_base φ i d).trans hd⟩

private lemma letter {v : Vertex φ} {x y : P} (hx : point φ v.side x = v)
    (hy : point φ v.side y = v) (hne : edge x ≠ edge y) :
    ∃ a : G v.side, inc v.side a = x⁻¹ * y ∧ a ∉ (φ v.side).range := by
  obtain ⟨a, ha⟩ := point_eq.mp (hx.trans hy.symm)
  refine ⟨a, ha, ?_⟩
  rintro ⟨d, rfl⟩
  rw [Monoid.PushoutI.of_apply_eq_base] at ha
  have he := point_eq_of_base (x := x) (y := y) ⟨d, ha⟩
  exact hne (by rw [edge, edge, he false, he true])

private lemma prepend {v : Vertex φ} {x y z : P} (hx : point φ v.side x = v)
    (hy : point φ v.side y = v) (hne : edge x ≠ edge y)
    (w : Monoid.CoprodI.Word G) (hw : Monoid.PushoutI.Reduced φ w)
    (hf : w.fstIdx ≠ some v.side) (hp : Monoid.PushoutI.ofCoprodI w.prod = y⁻¹ * z) :
    ∃ u : Monoid.CoprodI.Word G, Monoid.PushoutI.Reduced φ u ∧
      u.fstIdx = some v.side ∧ Monoid.PushoutI.ofCoprodI u.prod = x⁻¹ * z := by
  obtain ⟨a, ha, hna⟩ := letter hx hy hne
  have h1 : a ≠ 1 := fun h ↦ hna (h ▸ (φ v.side).range.one_mem)
  refine ⟨w.cons a hf h1, ?_, Monoid.CoprodI.Word.fstIdx_cons .., ?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hna
    · exact hw b hb
  · rw [Monoid.CoprodI.Word.prod_cons, map_mul, Monoid.PushoutI.ofCoprodI_of, ha, hp]
    group

-- Enter a trail along edge x and leave along edge y. Neither extra edge is used
-- on the trail itself. At each vertex read the change of representatives.
private lemma trail_word {v w : Vertex φ} (p : (graph φ).Walk v w) (ht : p.IsTrail)
    {x y : P} (hx : point φ v.side x = v) (hy : point φ w.side y = w)
    (hnx : edge x ∉ p.edges) (hny : edge y ∉ p.edges) (hne : p.Nil → edge x ≠ edge y) :
    ∃ u : Monoid.CoprodI.Word G, Monoid.PushoutI.Reduced φ u ∧
      u.fstIdx = some v.side ∧ Monoid.PushoutI.ofCoprodI u.prod = x⁻¹ * y := by
  induction p generalizing x with
  | nil =>
    exact prepend hx hy (hne .nil) .empty (by simp [Monoid.PushoutI.Reduced,
      Monoid.CoprodI.Word.empty]) (by simp [Monoid.CoprodI.Word.fstIdx,
      Monoid.CoprodI.Word.empty]) (by simp)
  | @cons v u w h p ih =>
    obtain ⟨ht', hd⟩ := (SimpleGraph.Walk.isTrail_cons h p).mp ht
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnx hny
    obtain ⟨hne', a, hv, hu⟩ := h
    have he := edge_of_incident hne' hv hu
    rw [← he] at hd hnx hny
    obtain ⟨b, hb, hf, hp⟩ := ih ht' hu hy hd hny.2 (fun _ ↦ Ne.symm hny.1)
    exact prepend hx hv hnx.1 b hb (by rw [hf]; exact fun e ↦ hne' (Option.some.inj e).symm) hp

/-- With injective base maps, the two-factor coset graph of the pushout is a tree. -/
public theorem isTree (hφ : ∀ i, Function.Injective (φ i)) : (graph φ).IsTree := by
  refine ⟨connected φ, ?_⟩
  intro v p hc
  cases p with
  | nil => exact hc.ne_nil rfl
  | cons h p =>
    obtain ⟨ht, hd⟩ := (SimpleGraph.Walk.isTrail_cons h p).mp hc.isCircuit.isTrail
    have hnil := SimpleGraph.Walk.not_nil_of_isCycle_cons hc
    obtain ⟨hne, x, hv, hw⟩ := h
    rw [← edge_of_incident hne hv hw] at hd
    obtain ⟨u, hu, hf, hp⟩ := trail_word p ht hw hv hd hd (fun h ↦ (hnil h).elim)
    have he := hu.eq_empty_of_mem_range hφ (by rw [hp, inv_mul_cancel]; exact Subgroup.one_mem _)
    simp [he, Monoid.CoprodI.Word.fstIdx, Monoid.CoprodI.Word.empty] at hf

/-- A translate fixes a factor coset exactly when its conjugate by the inverse
representative belongs to that factor image. -/
public theorem fixes_point {x g : P} {i : Bool} :
    g • point φ i x = point φ i x ↔ x⁻¹ * g * x ∈ (inc i).range := by
  rw [eq_comm, smul_point, point_eq, mul_assoc]

private lemma fixes_edge (hφ : ∀ i, Function.Injective (φ i))
    {g x : P} {v w : Vertex φ} (hne : v.side ≠ w.side)
    (hv : point φ v.side x = v) (hw : point φ w.side x = w)
    (hgv : g • v = v) (hgw : g • w = w) :
    x⁻¹ * g * x ∈ (Monoid.PushoutI.base φ).range := by
  rw [← Monoid.PushoutI.inf_of_range_eq_base_range hφ hne]
  exact ⟨fixes_point.mp (by rw [hv, hgv]), fixes_point.mp (by rw [hw, hgw])⟩

/-- Assume injective base maps and malnormality of the base image in the factor
at `v`. A group element fixing `v` and two distinct neighbors of `v` is trivial. -/
public theorem free_turn (hφ : ∀ i, Function.Injective (φ i))
    {u v w : Vertex φ} (hm : Malnormal (φ v.side).range)
    (hu : (graph φ).Adj v u) (hw : (graph φ).Adj v w) (hne : u ≠ w) {g : P}
    (hgu : g • u = u) (hgv : g • v = v) (hgw : g • w = w) : g = 1 := by
  obtain ⟨hvu, x, hx, hu⟩ := hu
  obtain ⟨hvw, y, hy, hw⟩ := hw
  have hxy : edge x ≠ edge y := by
    rw [edge_of_incident hvu hx hu, edge_of_incident hvw hy hw]
    simp [hne, show v ≠ w from fun h ↦ hvw (congrArg Vertex.side h)]
  obtain ⟨a, ha, hn⟩ := letter hx hy hxy
  obtain ⟨d, hd⟩ := fixes_edge hφ hvu hx hu hgv hgu
  obtain ⟨e, he⟩ := fixes_edge hφ hvw hy hw hgv hgw
  by_contra hg
  apply hn
  have he' : φ v.side e ≠ 1 := by
    intro h
    have ht := congrArg (inc v.side) h
    rw [Monoid.PushoutI.of_apply_eq_base, he, map_one] at ht
    apply hg
    calc
      g = y * (y⁻¹ * g * y) * y⁻¹ := by group
      _ = 1 := by rw [ht]; group
  apply hm _ _ he' ⟨e, rfl⟩
  refine ⟨d, Monoid.PushoutI.of_injective hφ v.side ?_⟩
  rw [map_mul, map_mul, map_inv, Monoid.PushoutI.of_apply_eq_base,
    Monoid.PushoutI.of_apply_eq_base, ha, hd, he]
  group

end CosetTree

end MathlibExt.GroupTheory.CentralizerBlocks
