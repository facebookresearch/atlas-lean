/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Reading
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Binary exactness of a triangular cover

Use the unique marked corner to index each face and the given direction to index each
edge. The gradients on vertices and on faces have only constant kernels by connectivity.
Their ranks add up to at least the number of edges, by counting marked corners. Flat
labels annihilate the dual gradients, and vertex gradients are flat, so the annihilator
consists precisely of vertex gradients. No assumption about exactness or cyclic vertex
links is needed in this count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Patch

open SimpleGraph.UpwardFaces Finset Module

noncomputable section

local notation "K" => ZMod 2

variable {V : Type} [Fintype V] {F : V → V → V → Prop} {D : V → V → Prop}
    {a c x y z : V}

open Classical in
private def arcs (F : V → V → V → Prop) (D : V → V → Prop) :=
  univ.filter fun t : V × V => Edge F t.1 t.2 ∧ D t.1 t.2

open Classical in
private def marks (F : V → V → V → Prop) (D : V → V → Prop) :=
  univ.filter fun t : V × V => Mid F D t.1 t.2

open Classical in
private def flags (F : V → V → V → Prop) := univ.filter fun t : V × V => Edge F t.1 t.2

open Classical in
private def third (F : V → V → V → Prop) (x y : V) := if g : Edge F x y then g.choose else x

variable (h : Cover F D a c)
include h

omit h [Fintype V] in
private theorem left_face (e : Edge F x y) : F x y (third F x y) := by
  simpa only [third, dite_eq_left e] using e.choose_spec

private theorem successor (e : F x y z) : third F x y = z :=
  h.unique (left_face ⟨_, e⟩) e

private theorem rotate_sum {M : Type} [AddCommMonoid M] (g : V → V → M) :
    ∑ t ∈ flags F, g t.2 (third F t.1 t.2) = ∑ t ∈ flags F, g t.1 t.2 := by
  classical
  have mem (i j : V) : (i, j) ∈ flags F ↔ Edge F i j := by simp [flags]
  let r (t : V × V) := (t.2, third F t.1 t.2)
  have step (t) (ht : t ∈ flags F) : r t ∈ flags F := by
    exact (mem _ _).mpr ⟨_, h.rot (left_face ((mem _ _).mp ht))⟩
  have cyc (t) (ht : t ∈ flags F) : r (r (r t)) = t := by
    obtain ⟨i, j⟩ := t
    obtain ⟨k, f⟩ := (mem _ _).mp ht
    simp only [r, successor h f, successor h (h.rot f), successor h (h.rot (h.rot f))]
  refine sum_bij (fun t _ => r t) step ?_ ?_ (fun _ _ => rfl)
  · intro t ht u hu e
    exact (cyc t ht).symm.trans ((congrArg (fun z => r (r z)) e).trans (cyc u hu))
  · exact fun t ht => ⟨r (r t), step _ (step _ ht), cyc t ht⟩

private theorem triangle_sum {M : Type} [AddCommMonoid M] (g u : V → V → M)
    (eq : ∀ i j k, F i j k → g i j + g j k + g k i = u i j) :
    ∑ t ∈ flags F, u t.1 t.2 = 3 • ∑ t ∈ flags F, g t.1 t.2 := by
  classical
  let r (i j : V) := g j (third F i j)
  have t : (∑ e ∈ flags F, r e.1 e.2) = ∑ e ∈ flags F, g e.1 e.2 := rotate_sum h g
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_smul, two_nsmul, one_smul]
  conv_rhs =>
    arg 2
    rw [← t, ← rotate_sum h r]
  conv_rhs =>
    arg 1
    arg 2
    rw [← t]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨i, j⟩ m
  have e : Edge F i j := (mem_filter.mp m).2
  have f := left_face e
  dsimp only [r]
  rw [successor h (h.rot f)]
  exact (eq _ _ _ f).symm

private theorem pair_sum {M : Type} [AddCommMonoid M] (g : V → V → M) :
    ∑ t ∈ arcs F D, (g t.1 t.2 + g t.2 t.1) = ∑ t ∈ flags F, g t.1 t.2 := by
  classical
  let s (t : V × V) := if Edge F t.1 t.2 ∧ D t.1 t.2 then g t.2 t.1 else 0
  have rev : ∑ t : V × V, s t.swap = ∑ t : V × V, s t :=
    Fintype.sum_equiv (Equiv.prodComm V V) _ _ fun _ => rfl
  unfold arcs flags
  rw [sum_add_distrib, sum_filter, sum_filter, sum_filter, ← rev, ← sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨i, j⟩ _
  have := @h.dir i j
  have e : Edge F i j ↔ Edge F j i := ⟨fun g => h.rev g, fun g => h.rev g⟩
  dsimp only [s, Prod.swap]
  split_ifs <;> grind

private theorem counts :
    (arcs F D).card + 2 = Fintype.card V + (marks F D).card := by
  classical
  let g (i j : V) : ℕ := if Mid F D i j then 1 else 0
  have m : ∑ t ∈ flags F, g t.1 t.2 = (marks F D).card := by
    have s : marks F D ⊆ flags F := by
      intro t ht
      obtain ⟨z, e, _⟩ := (mem_filter.mp ht).2
      exact mem_filter.mpr ⟨mem_univ _, z, e⟩
    have sub : (flags F).filter (fun t => Mid F D t.1 t.2) = marks F D := by
      ext t
      rw [mem_filter]
      have mt : t ∈ marks F D ↔ Mid F D t.1 t.2 := by simp [marks]
      exact ⟨fun i => mt.mpr i.2, fun i => ⟨s i, mt.mp i⟩⟩
    simp [g, sum_boole, sub]
  have count := triangle_sum h g (fun _ _ => (1 : ℕ)) (by
    intro i j k f
    have := h.one f
    unfold g
    grind)
  rw [m] at count
  have lines := pair_sum h (fun _ _ => (1 : ℕ))
  have eq : (marks F D).card = ∑ i, load F D i := by
    calc
      _ = ∑ t : V × V, g t.1 t.2 := by simp [g, marks]
      _ = _ := Fintype.sum_prod_type (fun t : V × V => g t.1 t.2)
  have ne := h.ne h.outer.choose_spec
  have aux (i : V) : load F D i + ((if i = a then 2 else 0) + (if i = c then 2 else 0)) = 2 := by
    rw [h.count]; split_ifs <;> grind
  have v := sum_congr (s₁ := univ) rfl (fun i _ => aux i)
  rw [sum_add_distrib, sum_add_distrib, ← eq] at v
  simp [mul_comm] at v lines count
  omega

private theorem representative : ∃ t : V → V → ↥(marks F D),
    (∀ i j k, F i j k → t i j = t j k) ∧ ∀ e : ↥(marks F D), t e.val.1 e.val.2 = e := by
  classical
  have rep (i j : V) : ∃ t : ↥(marks F D), ∀ k, F i j k →
      ((Mid F D i j → t.val = (i, j)) ∧ (Mid F D j k → t.val = (j, k)) ∧
        (Mid F D k i → t.val = (k, i))) := by
    have some {u v : V} (m : Mid F D u v) : (u, v) ∈ marks F D := by simp [marks, m]
    by_cases e : Edge F i j
    · obtain ⟨k, g⟩ := e
      rcases h.one g with ⟨u, v, w⟩ | ⟨u, v, w⟩ | ⟨u, v, w⟩
      · refine ⟨⟨_, some u⟩, fun l f => ?_⟩
        rw [h.unique f g]; exact ⟨fun _ => rfl, fun m => (v m).elim, fun m => (w m).elim⟩
      · refine ⟨⟨_, some u⟩, fun l f => ?_⟩
        rw [h.unique f g]; exact ⟨fun m => (w m).elim, fun _ => rfl, fun m => (v m).elim⟩
      · refine ⟨⟨_, some u⟩, fun l f => ?_⟩
        rw [h.unique f g]; exact ⟨fun m => (v m).elim, fun m => (w m).elim, fun _ => rfl⟩
    · rcases h.one h.outer.choose_spec with ⟨u, _⟩ | ⟨u, _⟩ | ⟨u, _⟩ <;>
        exact ⟨⟨_, some u⟩, fun k f => (e ⟨k, f⟩).elim⟩
  choose t ht using rep
  refine ⟨t, ?_, ?_⟩
  · intro i j k f
    have := ht i j k f
    have := ht j k i (h.rot f)
    have := h.one f
    apply Subtype.ext
    grind
  · rintro ⟨⟨i, j⟩, m⟩
    have g : Mid F D i j := (mem_filter.mp m).2
    exact Subtype.ext ((ht i j _ g.choose_spec.1).1 g)

omit h in
private def delta {I J : Type} (s t : I → J) : (J → K) →ₗ[K] (I → K) where
  toFun f i := f (s i) + f (t i)
  map_add' f g := by ext; simp; abel
  map_smul' r f := by ext; simp [mul_add]

omit h in
private theorem rank_bound {I J : Type} [Fintype J] (s t : I → J) (j : J)
    (conn : ∀ p : J → Prop, (∀ i, p (s i) ↔ p (t i)) → ∀ i k, p i ↔ p k) :
    Fintype.card J ≤ finrank K (delta s t).range + 1 := by
  let A := delta s t
  let ev : A.ker →ₗ[K] K := (LinearMap.proj j).comp A.ker.subtype
  have step (f : A.ker) (i : I) : f.val (s i) = f.val (t i) :=
    CharTwo.add_eq_zero.mp (congrFun (LinearMap.mem_ker.mp f.property) i)
  have inj : Function.Injective ev := by
    intro f g he
    have eq (i : I) : f.val (s i) = g.val (s i) ↔ f.val (t i) = g.val (t i) := by
      rw [step f i, step g i]
    exact Subtype.ext (funext fun i => (conn (fun x => f.val x = g.val x) eq j i).mp he)
  have n := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_self] at n
  have v := A.finrank_range_add_finrank_ker
  rw [finrank_pi] at v
  exact v.symm.trans_le (Nat.add_le_add_left n _)

private theorem propagate (q : V → V → Prop)
    (across : ∀ e : ↥(arcs F D), q e.val.1 e.val.2 ↔ q e.val.2 e.val.1)
    (around : ∀ i j k, F i j k → (q i j ↔ q j k)) :
    ∀ ⦃i j k l⦄, Edge F i j → Edge F k l → (q i j ↔ q k l) := by
  classical
  refine h.dual q ?_ around
  intro i j e
  by_cases m : D i j
  · exact across ⟨(i, j), mem_filter.mpr ⟨mem_univ _, e, m⟩⟩
  · exact (across ⟨(j, i), mem_filter.mpr ⟨mem_univ _, h.rev e, (h.dir e).mpr m⟩⟩).symm

private theorem integrate (t : V → V → ↥(marks F D))
    (rot : ∀ i j k, F i j k → t i j = t j k)
    (full : ∀ e : ↥(marks F D), t e.val.1 e.val.2 = e) (l : V → V → K)
    (symm : ∀ i j, Edge F i j → l i j = l j i)
    (flat : ∀ i j k, F i j k → l i j + l j k + l k i = 0) :
    ∃ p : V → K, ∀ i j, Edge F i j → l i j = p i + p j := by
  classical
  let L (e : ↥(arcs F D)) := e.val.1
  let R (e : ↥(arcs F D)) := e.val.2
  let U (e : ↥(arcs F D)) := t (L e) (R e)
  let W (e : ↥(arcs F D)) := t (R e) (L e)
  let A := delta L R
  let B := delta U W
  have primal : Fintype.card V ≤ finrank K A.range + 1 := by
    refine rank_bound L R a ?_
    intro p hp i k
    obtain ⟨j, e⟩ := h.active i
    obtain ⟨l, f⟩ := h.active k
    have same {x y} (g : Edge F x y) : p x ↔ p y := by
      by_cases m : D x y
      · exact hp ⟨(x, y), mem_filter.mpr ⟨mem_univ _, g, m⟩⟩
      · exact (hp ⟨(y, x), mem_filter.mpr ⟨mem_univ _, h.rev g, (h.dir g).mpr m⟩⟩).symm
    exact h.dual (fun x _ => p x) (fun _ _ => same) (fun _ _ z g => same ⟨z, g⟩) e f
  have dual : Fintype.card ↥(marks F D) ≤ finrank K B.range + 1 := by
    refine rank_bound U W (t a c) ?_
    intro p hp i j
    have ed (e : ↥(marks F D)) : Edge F e.val.1 e.val.2 := by
      obtain ⟨z, g, _⟩ := (mem_filter.mp e.property).2
      exact ⟨z, g⟩
    have z := propagate h (fun x y => p (t x y)) hp
      (fun x y z g => by rw [rot x y z g]) (ed i) (ed j)
    simpa only [full] using z
  let E := dotProductEquiv K ↥(arcs F D)
  have ann (v : V → V → K) (s : ∀ i j, Edge F i j → v i j = v j i)
      (f : ∀ i j k, F i j k → v i j + v j k + v k i = 0) :
      E (fun e => v (L e) (R e)) ∈ B.range.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨u, rfl⟩
    let g (i j : V) := v i j * u (t i j)
    have zero := triangle_sum h g (fun _ _ => (0 : K)) (by
      intro i j k m
      unfold g
      rw [rot i j k m, ← rot j k i (h.rot m), ← add_mul, ← add_mul, f _ _ _ m, zero_mul])
    rw [sum_const_zero, three_nsmul, CharTwo.add_self_eq_zero, add_zero] at zero
    change ∑ e : ↥(arcs F D), v (L e) (R e) * (u (U e) + u (W e)) = 0
    rw [sum_coe_sort (arcs F D) (fun e => v e.1 e.2 * (u (t e.1 e.2) + u (t e.2 e.1)))]
    refine Eq.trans ?_ ((pair_sum h g).trans zero.symm)
    refine sum_congr rfl fun e he => ?_
    have m : Edge F e.1 e.2 := (mem_filter.mp he).2.1
    unfold g
    rw [← s _ _ m, mul_add]
  have le : A.range.map E.toLinearMap ≤ B.range.dualAnnihilator := by
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    refine ann (fun x y => p x + p y) (fun _ _ _ => add_comm _ _) ?_
    intro i j k _
    rw [add_assoc (p i) (p j), ← add_assoc (p j), CharTwo.add_self_eq_zero,
      zero_add, add_assoc, ← add_assoc (p k), CharTwo.add_self_eq_zero, zero_add,
      CharTwo.add_self_eq_zero]
  have eq : A.range.map E.toLinearMap = B.range.dualAnnihilator := by
    apply Submodule.eq_of_le_of_finrank_le le
    rw [E.finrank_map_eq]
    have c := counts h
    have b := Subspace.finrank_add_finrank_dualAnnihilator_eq B.range
    rw [finrank_pi, Fintype.card_coe] at b
    rw [Fintype.card_coe] at dual
    omega
  have member := ann l symm flat
  rw [← eq] at member
  obtain ⟨_, ⟨p, rfl⟩, he⟩ := member
  have val (e : ↥(arcs F D)) : l (L e) (R e) = p (L e) + p (R e) :=
    congrFun (E.injective he).symm e
  refine ⟨p, fun i j edge => ?_⟩
  by_cases g : D i j
  · exact val ⟨(i, j), mem_filter.mpr ⟨mem_univ _, edge, g⟩⟩
  · rw [symm i j edge, add_comm]
    exact val ⟨(j, i), mem_filter.mpr ⟨mem_univ _, h.rev edge, (h.dir edge).mpr g⟩⟩

/-- Every symmetric binary labeling of the edges of a finite cover that has even disagreement
parity on each face is induced by vertex labels. -/
public theorem Cover.exactness (l : V → V → Prop) (hl : Flat F l) :
    ∃ p : V → Prop, ∀ ⦃x y⦄, Edge F x y → (l x y ↔ (p x ↔ p y)) := by
  classical
  let m (i j : V) : K := if l i j then 0 else 1
  obtain ⟨t, rot, full⟩ := representative h
  have s (i j) (e : Edge F i j) : m i j = m j i := by unfold m; rw [hl.1 e]
  have f (i j k) (e : F i j k) : m i j + m j k + m k i = 0 := by
    unfold m
    simp only [hl.2 e]
    by_cases u : l j k <;> by_cases v : l k i <;> simp [u, v, CharTwo.add_self_eq_zero]
  obtain ⟨p, hp⟩ := integrate h t rot full m s f
  have zero (i j : K) : i = j ↔ (i = 0 ↔ j = 0) := by
    have all : ∀ x : K, x = 0 ∨ x = 1 := by decide
    have := all i
    have := all j
    grind
  refine ⟨fun x => p x = 0, fun i j e => ?_⟩
  have eq : l i j ↔ m i j = 0 := by simp [m]
  exact eq.trans (by rw [hp i j e, CharTwo.add_eq_zero, zero])

end

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Patch
