/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Switch
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Opening a permutation at a prescribed edge

In the closed picture the successor returns from the finish to the start.
A proper nonempty set closed under successor prevents a solution. Conversely,
in the absence of such a set the powers of the successor enumerate the grid
from the start to the finish. Local entry and exit witnesses then give the
arrow rule on this enumeration.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Equiv Perm

variable {α : Type} {i : OrientalHouseInstance}

/-- Every nonempty set closed under the specified successor is the whole set. -/
def OneOrbit (f : α → α) : Prop := ∀ p : α → Prop, (∀ x, p x → p (f x)) → ∀ x, p x → ∀ y, p y

theorem oneOrbit_iff [Finite α] (f : Perm α) : OneOrbit f ↔ ∀ x y, f.SameCycle x y := by
  constructor
  · intro h x
    exact h (f.SameCycle x) (fun _ e => e.apply_right) x .rfl
  intro h p hp x hx y
  obtain ⟨n, -, rfl⟩ := (h x y).exists_pow_eq'
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hp _ ih

/-- If every step other than the return edge is forced in the trace,
the successor cannot have a nonempty proper closed subset. -/
theorem Trace.oneOrbit (r : Trace i) (f : Cell i → Cell i) (s : Cell i) (hs : coords s = i.1)
    (step : ∀ x, coords x ≠ i.2.1 → r.time x + 1 = r.time (f x))
    (close : ∀ x, coords x = i.2.1 → f x = s) : OneOrbit f := by
  intro p hp x hx y
  let rec finish (z : Cell i) (hz : p z) : p s := by
    by_cases he : coords z = i.2.1
    · rw [← close z he]; exact hp _ hz
    have hb := r.bound (f z)
    have h := step z he
    exact finish (f z) (hp _ hz)
  termination_by r.size - r.time z
  decreasing_by omega
  let rec start (z : Cell i) : p z := by
    by_cases he : coords z = i.1
    · rw [r.inj ((r.start he).1.trans (r.start hs).1.symm)]
      exact finish x hx
    obtain ⟨w, hw⟩ := r.prev z he
    have ne : coords w ≠ i.2.1 := fun h => by
      have := (r.finish h)
      have := r.bound z
      omega
    rw [r.inj (hw.symm.trans (step w ne))]
    exact hp _ (start w)
  termination_by r.time z
  decreasing_by omega
  exact start y

/-- A clue at `x` can be tracked either backwards or forwards. On that side
the tracking set avoids the missing edge and is closed under steps within
one label. A step across labels there has the required direction. -/
def Explains (f : Cell i → Cell i) (x : Cell i) : Prop :=
  ∃ p : Cell i → Prop, p x ∧
    ((∀ y, p y → coords y ≠ i.1 ∧ ∀ z, f z = y →
      if (entry i z).1 = (entry i y).1 then p z else MovesInDirection z y (entry i x).2) ∨
    (∀ y, p y → coords y ≠ i.2.1 ∧
      if (entry i (f y)).1 = (entry i y).1 then p (f y)
      else MovesInDirection y (f y) (entry i x).2))

private theorem explained_list {q : List (Cell i)} {f : Cell i → Cell i}
    (hn : q ≠ []) (nd : q.Nodup) (hs : coords (q.head hn) = i.1)
    (hf : coords (q.getLast hn) = i.2.1)
    (step : ∀ j, ∀ h : j + 1 < q.length, f q[j] = q[j + 1])
    (clues : ∀ x, (entry i x).2 ≠ 0 → Explains f x) : ArrowRule i q := by
  intro t x ht hm
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp ht
  obtain ⟨a, b, ha, hb, hlen, hl, h₁, h₂⟩ := exists_run q q[t] (List.getElem_mem _)
  rw [nd.idxOf_getElem t hlt] at ha hb
  refine ⟨a, b, ha, hb, hlen, hl, h₁, h₂, ?_⟩
  have same (j : ℕ) (hj : a ≤ j) (hk : j ≤ b) :
      (entry i q[j]).1 = (entry i q[t]).1 := by
    simpa only [List.getElem?_eq_getElem (show j < q.length by omega), Option.map_some,
      Option.some.injEq] using hl j hj hk
  obtain ⟨p, hp, hlft | hrgt⟩ := clues q[t] hm
  · have track (j : ℕ) (hj : a ≤ j) (hk : j ≤ t) : p q[j] := by
      induction hk using Nat.decreasingInduction with
      | self => exact hp
      | of_succ j hjt ih =>
        have h := (hlft _ (ih (by omega))).2 _ (step j (by omega))
        rw [ite_eq_left ((same j hj (by omega)).trans (same (j + 1) (by omega)
          (by omega)).symm)] at h
        exact h
    obtain ⟨h₀, he⟩ := hlft _ (track a le_rfl ha)
    have hne : a ≠ 0 := by
      rintro rfl
      exact h₀ (by simpa only [List.head_eq_getElem] using hs)
    have hh : a - 1 + 1 = a := by omega
    have hz : f q[a - 1] = q[a] := by simpa only [hh] using step (a - 1) (by omega)
    have hl' := h₁.resolve_left hne
    rw [List.getElem?_eq_getElem (by omega), Option.map_some, ne_eq, Option.some.injEq] at hl'
    have hdir := he _ hz
    rw [ite_eq_right (by rw [same a le_rfl (by omega)]; exact hl')] at hdir
    exact .inl ⟨by omega, _, _, List.getElem?_eq_getElem _, List.getElem?_eq_getElem _, hdir⟩
  · have track (j : ℕ) (hj : t ≤ j) (hk : j ≤ b) : p q[j] := by
      induction j, hj using Nat.le_induction with
      | base => exact hp
      | succ j hj ih =>
        have h := (hrgt _ (ih (by omega))).2
        rw [step j (by omega), ite_eq_left ((same (j + 1) (by omega) hk).trans
          (same j (by omega) (by omega)).symm)] at h
        exact h
    obtain ⟨h₀, he⟩ := hrgt _ (track b hb le_rfl)
    have hne : b + 1 < q.length := by
      by_contra! h
      apply h₀
      simpa only [List.getLast_eq_getElem, show q.length - 1 = b by omega] using hf
    rw [List.getElem?_eq_getElem hne, Option.map_some, ne_eq, Option.some.injEq] at h₂
    rw [step b hne, ite_eq_right (by rw [same b (by omega) le_rfl]; exact h₂)] at he
    exact .inr ⟨_, _, List.getElem?_eq_getElem _, List.getElem?_eq_getElem _, he⟩

/-- On the box product of two finite paths, adjacency is exactly a step
in one of the four compass directions. -/
theorem grid_adj_iff (x y : Cell i) :
    (Grid i).Adj x y ↔ ∃ d, MovesInDirection x y d := by
  simp only [Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, MovesInDirection,
    exists_or, exists_eq_left]
  tauto

/-- It suffices to supply a list without repetitions of the area of the
board, with the required endpoints, adjacency and arrow rule. -/
theorem feasible_of_list {q : List (Cell i)} (hn : q ≠ []) (nd : q.Nodup)
    (len : q.length = rows i * cols i)
    (hs : coords (q.head hn) = i.1) (hf : coords (q.getLast hn) = i.2.1)
    (steps : q.IsChain (Grid i).Adj) (arrows : ArrowRule i q) : OrientalHouseFeasible i := by
  let p := SimpleGraph.Walk.ofSupport q hn steps
  refine ⟨_, _, hs, hf, p, ?_, by simpa only [p, SimpleGraph.Walk.support_ofSupport]⟩
  rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq, SimpleGraph.Walk.isPath_def]
  simp only [p, SimpleGraph.Walk.support_ofSupport, SimpleGraph.Walk.length_ofSupport, len,
    Cell, Fintype.card_prod, Fintype.card_fin, nd, and_self]

/-- Opening a single orbit at the edge from finish to start gives a solution
if the other steps are adjacent and all nonblank clues have local witnesses. -/
theorem OneOrbit.feasible {f : Cell i → Cell i} (h : OneOrbit f) (s z : Cell i)
    (hs : coords s = i.1) (hz : coords z = i.2.1) (close : f z = s)
    (step : ∀ x, x ≠ z → ∃ d, MovesInDirection x (f x) d)
    (clues : ∀ x, (entry i x).2 ≠ 0 → Explains f x) : OrientalHouseFeasible i := by
  have surj : Function.Surjective f :=
    h (fun y => ∃ x, f x = y) (fun x _ => ⟨x, rfl⟩) s ⟨z, close⟩
  let g : Perm (Cell i) := Equiv.ofBijective f ((Finite.surjective_iff_bijective).mp surj)
  have hc : g.IsCycleOn (↑(Finset.univ : Finset (Cell i))) := by
    rw [Finset.coe_univ]
    exact ⟨g.bijective.bijOn_univ, fun x _ y _ => (oneOrbit_iff g).mp h x y⟩
  let n := (Finset.univ : Finset (Cell i)).card
  have hn : 0 < n := Finset.card_pos.mpr ⟨s, Finset.mem_univ _⟩
  let q := List.ofFn fun j : Fin n => (g ^ j.val) s
  have lq : q.length = n := List.length_ofFn
  have hq : q ≠ [] := List.ne_nil_of_length_pos (lq.symm ▸ hn)
  have nd : q.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro a b e
    simp only [q, List.get_ofFn, Fin.val_cast] at e
    exact Fin.ext (hc.injOn_pow_apply (Finset.mem_univ s)
      (show a.val < n from lq ▸ a.isLt) (show b.val < n from lq ▸ b.isLt) e)
  have first : coords (q.head hq) = i.1 := by rw [List.head_ofFn, pow_zero]; exact hs
  have last : q.getLast hq = z := by
    apply g.injective
    change g (q.getLast hq) = f z
    rw [close, List.getLast_ofFn, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hn]
    exact hc.pow_card_apply (Finset.mem_univ s)
  have nxt (j : ℕ) (hj : j + 1 < q.length) : f q[j] = q[j + 1] := by
    change g q[j] = q[j + 1]
    simp only [q, List.getElem_ofFn, pow_succ', Perm.mul_apply]
  refine feasible_of_list hq nd (by simp [lq, n, Cell]) first (last ▸ hz) ?_
    (explained_list hq nd first (last ▸ hz) nxt clues)
  rw [List.isChain_iff_getElem]
  intro j hj
  rw [grid_adj_iff, ← nxt j hj]
  apply step
  rw [← last, List.getLast_eq_getElem]
  intro e
  have := congrArg (fun x => q.idxOf x) e
  simp only [nd.idxOf_getElem] at this
  omega

namespace Orbit

variable {β : Type} {f t : Perm α}

/-- Traversal up to the first marked cell. This permits zero steps when
already at the specified mark. -/
inductive ToMark (f : α → α) (mark : β → α) (j : β) : α → Prop
  | here : ToMark f mark j (mark j)
  | step {x} : (∀ k, x ≠ mark k) → ToMark f mark j (f x) → ToMark f mark j x

variable {mark : β → α} {j : β} {x : α}

theorem ToMark.same (h : ToMark f mark j x) : f.SameCycle x (mark j) := by
  induction h with
  | here => exact .rfl
  | step _ _ ih => exact ih.of_apply_left

/-- On a finite set with injectively named marks, if every point reaches a mark
and the prescribed next marks agree with first returns, contraction preserves
and reflects the single-orbit condition. -/
theorem contract [Finite α] (hm : Function.Injective mark) (g : β → β)
    (paths : ∀ j, ToMark f mark (g j) (f (mark j)))
    (cover : ∀ x, ∃ j, ToMark f mark j x) : OneOrbit f ↔ OneOrbit g := by
  constructor
  · intro h p hp a ha b
    have step (x : α) (hx : ∃ j, ToMark f mark j x ∧ p j) :
        ∃ j, ToMark f mark j (f x) ∧ p j := by
      obtain ⟨j, hreach, hj⟩ := hx
      cases hreach with
      | here => exact ⟨_, paths j, hp _ hj⟩
      | step _ h' => exact ⟨_, h', hj⟩
    obtain ⟨k, hk, he⟩ := h _ step (mark a) ⟨a, .here, ha⟩ (mark b)
    have aux {z} (hz : ToMark f mark k z) (e : z = mark b) : k = b := by
      cases hz with
      | here => exact hm e
      | step hs _ => exact (hs b e).elim
    rwa [aux hk rfl] at he
  rw [oneOrbit_iff]
  intro h x y
  obtain ⟨a, ha⟩ := cover x
  obtain ⟨b, hb⟩ := cover y
  have step (j) (hj : f.SameCycle x (mark j)) : f.SameCycle x (mark (g j)) :=
    hj.trans (paths j).same.of_apply_left
  exact (h _ step a ha.same b).trans hb.same.symm

variable [Finite α]

/-- On a finite set, left multiplication by a permutation moving at most one point
from each old cycle preserves every old cycle connection and adds all
the connections of the multiplier. -/
theorem splice (sep : ∀ x y, t x ≠ x → t y ≠ y → f.SameCycle x y → x = y) :
    (∀ x y, f.SameCycle x y → (t * f).SameCycle x y) ∧
    ∀ x, (t * f).SameCycle x (t x) := by
  have old (x y) (h : f.SameCycle x y) : (t * f).SameCycle x y := by
    by_cases hm : ∃ z, t z ≠ z ∧ f.SameCycle x z
    · obtain ⟨z, hz, hx⟩ := hm
      have all (w) (hw : f.SameCycle z w) : (t * f).SameCycle z w := by
        obtain ⟨n, rfl⟩ := hw.exists_nat_pow_eq
        induction n with
        | zero => exact .rfl
        | succ n ih =>
          by_cases he : t ((f ^ (n + 1)) z) = (f ^ (n + 1)) z
          · rw [← he, pow_succ', Perm.mul_apply]
            exact (ih SameCycle.rfl.pow_right).apply_right
          · rw [← sep _ _ hz he (SameCycle.rfl.pow_right)]
      exact (all x hx.symm).symm.trans (all y (hx.symm.trans h))
    push Not at hm
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    induction n with
    | zero => exact .rfl
    | succ n ih =>
      have e : t ((f ^ (n + 1)) x) = (f ^ (n + 1)) x :=
        by_contra fun he => hm _ he SameCycle.rfl.pow_right
      rw [← e, pow_succ', Perm.mul_apply]
      exact (ih SameCycle.rfl.pow_right).apply_right
  refine ⟨old, fun x => ?_⟩
  have h := (old x (f.symm x) SameCycle.rfl.symm_apply_right).apply_right
  simpa only [Perm.mul_apply, apply_symm_apply] using h

/-- On a finite set, for finitely many available swaps with the stated update rule, choose
a subset that connects every offered pair while preserving all original
cycle connections. Only pairs in different cycles need be switched. -/
theorem select [DecidableEq α] [DecidableEq β]
    (F : Finset β → Perm α) (a b : β → α)
    (add : ∀ i s, i ∉ s → F (insert i s) = swap (a i) (b i) * F s)
    (offers : Finset β) :
    ∃ s ⊆ offers, (∀ x y, (F ∅).SameCycle x y → (F s).SameCycle x y) ∧
      ∀ i ∈ offers, (F s).SameCycle (a i) (b i) := by
  classical
  induction offers using Finset.induction_on with
  | empty => exact ⟨∅, le_rfl, fun _ _ => id, by simp⟩
  | @insert i u hi ih =>
    obtain ⟨s, hs, old, joined⟩ := ih
    by_cases he : (F s).SameCycle (a i) (b i)
    · exact ⟨s, hs.trans (Finset.subset_insert _ _), old,
        by rw [Finset.forall_mem_insert]; exact ⟨he, joined⟩⟩
    have sep (x y : α) (hx : swap (a i) (b i) x ≠ x)
        (hy : swap (a i) (b i) y ≠ y) (hxy : (F s).SameCycle x y) : x = y := by
      have hh (z) (hz : swap (a i) (b i) z ≠ z) : z = a i ∨ z = b i :=
        or_iff_not_imp_left.mpr fun h => by_contra fun h' =>
          hz (swap_apply_of_ne_of_ne h h')
      rcases hh x hx with rfl | rfl <;> rcases hh y hy with rfl | rfl
      · rfl
      · exact (he hxy).elim
      · exact (he hxy.symm).elim
      · rfl
    obtain ⟨keep, extra⟩ := splice sep
    refine ⟨insert i s, Finset.insert_subset_insert i hs, ?_⟩
    rw [add i s (fun e => hi (hs e)), Finset.forall_mem_insert]
    exact ⟨fun x y h => keep _ _ (old x y h), by simpa using extra (a i),
      fun j hj => keep _ _ (joined j hj)⟩

end Orbit

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
