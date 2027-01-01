/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HexagonFreeCount.CutSum
public import MathlibExt.GraphTheory.HexagonFreeCount.Multiplicity
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Counting ordered three-edge walks

The walks with at most two simple realizations for their endpoints have a quadratic budget.
Each remaining walk can be encoded by two directed edges in a closed neighborhood or by two
neighbors of a vertex and an orientation.
-/

public section

open Finset SimpleGraph
namespace MathlibExt.GraphTheory.HexagonFreeCount

variable {V : Type*} (G : SimpleGraph V)

-- A walk is encoded by its ordered middle vertices and its ordered endpoints.
private abbrev W := {p : (V × V) × (V × V) //
  G.Adj p.1.1 p.1.2 ∧ G.Adj p.1.1 p.2.1 ∧ G.Adj p.1.2 p.2.2}

private def walks_equiv : W G ≃ (Σ d : G.Dart, (G.neighborSet d.fst) × (G.neighborSet d.snd)) where
  toFun p := ⟨⟨p.val.1, p.property.1⟩, ⟨p.val.2.1,p.property.2.1⟩, ⟨p.val.2.2,p.property.2.2⟩⟩
  invFun d := ⟨(d.1.toProd,(d.2.1.val,d.2.2.val)),d.1.adj,d.2.1.property,d.2.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem central_repeat {u a b v : V} (hua : G.Adj u a) (hab : G.Adj a b) (hbv : G.Adj b v)
    (h : ¬ [u,a,b,v].Nodup) : Central G u v a b := by
  by_cases hub : u = b
  · subst b
    exact ⟨u, Or.inl rfl, Or.inr hbv, Or.inr hua, Or.inl rfl⟩
  by_cases huv : u = v
  · subst v
    exact ⟨u, Or.inl rfl, Or.inl rfl, Or.inr hua, Or.inr hbv.symm⟩
  have hav : a = v := by
    have hu := hua.ne
    have ha := hab.ne
    have hb := hbv.ne
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at h
    grind
  subst v
  exact ⟨a, Or.inr hua.symm, Or.inl rfl, Or.inl rfl, Or.inr hab⟩

variable [Fintype V]

open Classical in
private noncomputable def rare (p : V × V) : Finset (V × V) :=
  if (middles G p.1 p.2).card ≤ 2 then middles G p.1 p.2 else ∅

open Classical in
private noncomputable def partner (w z : V) : V :=
  if ex : ∃ v, Rich G w v ∧ G.Adj v z then ex.choose else w

private theorem partner_eq (free : (cycleGraph 6).Free G) {w z v : V} (hr : Rich G w v)
    (hwz : G.Adj w z) (hvz : G.Adj v z) : partner G w z = v := by
  classical
  have ex : ∃ t, Rich G w t ∧ G.Adj t z := ⟨v,hr,hvz⟩
  simp only [partner, ex, ↓reduceDIte]
  have ht := ex.choose_spec
  by_contra h
  have dis := disjoint_noncentral free ht.1.1 hr.1 h ht.1.2.1 hr.2.1 ht.1.2.2 hr.2.2
  have h₁ : z ∈ G.neighborFinset w ∩ G.neighborFinset ex.choose := by simp [hwz, ht.2]
  have h₂ : z ∈ G.neighborFinset w ∩ G.neighborFinset v := by simp [hwz, hvz]
  exact Finset.disjoint_left.mp dis h₁ h₂

private abbrev Low := Σ p : V × V, ↥(rare G p)
private abbrev Ball := Σ w : V, ↥(ballEdges G w) × ↥(ballEdges G w)
private abbrev Fork := Σ w : V, (G.neighborSet w) × (G.neighborSet w)
private abbrev Choices := Low G ⊕ Ball G ⊕ Fork G ⊕ Fork G

private noncomputable def decode : Choices G → (V × V) × (V × V)
  | .inl ⟨p,z⟩ => (z.val,p)
  | .inr (.inl ⟨_, i, j⟩) => ((i.val.2,j.val.1),(i.val.1,j.val.2))
  | .inr (.inr (.inl ⟨w,i,j⟩)) => ((w,j.val),(i.val,partner G w j.val))
  | .inr (.inr (.inr ⟨w,i,j⟩)) => ((j.val,w),(partner G w j.val,i.val))

private theorem covered (free : (cycleGraph 6).Free G) (p : W G) : ∃ c, decode G c = p.val := by
  classical
  rcases p with ⟨⟨⟨a,b⟩,u,v⟩,hab,hau,hbv⟩
  have central (h : Central G u v a b) : ∃ c, decode G c = ((a,b),(u,v)) := by
    obtain ⟨w,hwu,hwv,hwa,hwb⟩ := h
    have hx : (u,a) ∈ ballEdges G w := mem_filter.mpr ⟨mem_univ _, hau.symm,hwu,hwa⟩
    have hy : (b,v) ∈ ballEdges G w := mem_filter.mpr ⟨mem_univ _, hbv,hwb,hwv⟩
    exact ⟨.inr (.inl ⟨w,⟨(u,a),hx⟩,⟨(b,v),hy⟩⟩),rfl⟩
  by_cases nd : [u,a,b,v].Nodup
  · have path : PathMid G u v a b := ⟨nd,hau.symm,hab,hbv⟩
    by_cases few : (middles G u v).card ≤ 2
    · have hm : (a,b) ∈ rare G (u,v) := by
        simp only [rare, few, ↓reduceIte]
        exact mem_filter.mpr ⟨mem_univ _,path⟩
      exact ⟨.inl ⟨(u,v),⟨(a,b),hm⟩⟩,rfl⟩
    rcases central_or_rich free (by omega) path with hc | h | h
    · exact central hc
    · refine ⟨.inr (.inr (.inl ⟨a,⟨u,hau⟩,⟨b,hab⟩⟩)), ?_⟩
      change ((a,b),(u,partner G a b)) = _
      rw [partner_eq G free h hab hbv.symm]
    · refine ⟨.inr (.inr (.inr ⟨b,⟨v,hbv⟩,⟨a,hab.symm⟩⟩)), ?_⟩
      change ((a,b),(partner G b a,v)) = _
      rw [partner_eq G free h hab.symm hau.symm]
  · exact central (central_repeat G hau.symm hab hbv nd)

open Classical in
/-- **Upper bound for ordered three-edge walks.** In a hexagon-free graph on $n\ge 2$ vertices
with $e$ edges and all degrees at most $D$, there are at most $2n^2+102D(2e)$ ordered walks of
length three, including walks with repeated vertices. -/
theorem walks_upper (free : (cycleGraph 6).Free G) (hn : 2 ≤ Fintype.card V) {D : ℕ}
    (deg : ∀ v, G.degree v ≤ D) :
    ∑ d : G.Dart, G.degree d.fst * G.degree d.snd ≤
      2 * (Fintype.card V)^2 + 102 * D * (2 * G.edgeFinset.card) := by
  classical
  let enc (w : W G) := (covered G free w).choose
  have he : Function.Injective enc := fun x y h => Subtype.ext
    ((covered G free x).choose_spec.symm.trans
      ((congrArg (decode G) h).trans (covered G free y).choose_spec))
  have h := Fintype.card_le_of_injective _ he
  have wc : Fintype.card (W G) = ∑ d : G.Dart, G.degree d.fst * G.degree d.snd := by
    rw [Fintype.card_congr (walks_equiv G)]
    simp only [Fintype.card_sigma, Fintype.card_prod, card_neighborSet_eq_degree]
  rw [wc] at h
  simp only [Choices, Fintype.card_sum] at h
  have hlo : Fintype.card (Low G) ≤ 2 * (Fintype.card V)^2 := by
    simp only [Fintype.card_sigma]
    calc
      _ ≤ ∑ _z : V × V, 2 := sum_le_sum fun p _ => by
        rw [Fintype.card_coe (rare G p)]
        by_cases hp : (middles G p.1 p.2).card ≤ 2 <;> simp [rare, hp]
      _ = _ := by simp [sq, Nat.mul_comm]
  have hfo : Fintype.card (Fork G) = ∑ v, G.degree v ^ 2 := by
    simp only [Fork, Fintype.card_sigma, Fintype.card_prod, card_neighborSet_eq_degree, sq]
  have hba : Fintype.card (Ball G) ≤ 100 * ∑ v, G.degree v ^ 2 := by
    simp only [Ball, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe, mul_sum]
    apply sum_le_sum
    intro v _
    calc
      _ ≤ (10 * G.degree v) * (10 * G.degree v) :=
        Nat.mul_le_mul (ballEdges_bound free hn v) (ballEdges_bound free hn v)
      _ = _ := by ring
  have squares : ∑ v, G.degree v ^ 2 ≤ D * (2 * G.edgeFinset.card) := by
    rw [← G.sum_degrees_eq_twice_card_edges, mul_sum]
    exact sum_le_sum fun v _ => by rw [sq]; exact Nat.mul_le_mul_right _ (deg v)
  rw [hfo] at h
  rw [Nat.mul_assoc 102]
  omega

end MathlibExt.GraphTheory.HexagonFreeCount
