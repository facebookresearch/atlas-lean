/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.ForestRoman.Reduction
public import MathlibExt.Combinatorics.SimpleGraph.ForestLeafSubsets
public import Mathlib.Data.Finset.Sort

/-!
# Recognizing forests and optimizing boundary menus by leaf removal

When more than one vertex remains, find a pivot using only remaining adjacencies. Store
its at-most-four witness pairs, remove one vertex and update the receiving menu. On the
way back, decode the saved pair selected by the smaller problem. At a final singleton
there is no outside neighbor and the needy state is forbidden. A residual cyclic core
cannot be processed to a successful assignment.
-/

public section
namespace Cslib.Algorithms.Lean.ForestRoman
open Finset
variable {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

private instance pivotDec (S : Finset V) (x y : V) : Decidable (Pivot G S x y) :=
  inferInstanceAs (Decidable (x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ∀ z ∈ S, G.Adj x z → z = y))

private def partner (S : Finset V) (x : V) : Option V :=
  let nbr := S.filter (G.Adj x)
  if h : nbr.Nonempty then some (nbr.min' h) else
    if h : (S.erase x).Nonempty then some ((S.erase x).min' h) else none

private def pick (S : Finset V) :=
  let pairs := S.sort.filterMap (fun x => (partner G S x).map (x,·))
  pairs.find? (fun q => decide (Pivot G S q.1 q.2))

private theorem pick_ok {S : Finset V} {x y : V} (h : pick G S = some (x, y)) : Pivot G S x y := by
  have yes := List.find?_some h; exact of_decide_eq_true yes

private theorem pick_exists {S : Finset V} (thin : G.LeafSubsets S) (size : 1 < S.card) :
    ∃ x y, pick G S = some (x,y) := by
  obtain ⟨x,hx,one⟩ := thin S Subset.rfl (card_pos.mp (by omega))
  let nbr := S.filter (G.Adj x)
  obtain ⟨y,chosen,valid⟩ : ∃ y, partner G S x = some y ∧ Pivot G S x y := by
    by_cases adj : nbr.Nonempty
    · let y := nbr.min' adj; obtain ⟨hy,adjacent⟩ := mem_filter.mp (min'_mem nbr adj)
      exact ⟨y,by change (if h : nbr.Nonempty then _ else _) = _; rw [dite_eq_left adj],
        hx,hy,adjacent.ne,fun z hz h => one z hz y hy h adjacent⟩
    · have rest : (S.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx]; omega)
      let y := (S.erase x).min' rest; have m := min'_mem (S.erase x) rest
      refine ⟨y,?_,hx,mem_of_mem_erase m,(ne_of_mem_erase m).symm,?_⟩
      · change (if h : nbr.Nonempty then _ else _) = _; rw [dite_eq_right adj,dite_eq_left rest]
      · intro z hz edge; exact (adj ⟨z,mem_filter.mpr ⟨hz,edge⟩⟩).elim
  have pair : (x,y) ∈ S.sort.filterMap (fun x => (partner G S x).map (x,·)) :=
    List.mem_filterMap.mpr ⟨x,by simpa using hx,by rw [chosen]; rfl⟩
  cases ret : pick G S with
  | none => have no := List.find?_eq_none.mp ret (x,y) pair; simp [valid] at no
  | some q => exact ⟨q.1,q.2,rfl⟩

omit [DecidableRel G.Adj] in
private theorem thin_back {S : Finset V} {x y : V} (pivot : Pivot G S x y)
    (h : G.LeafSubsets (S.erase x)) : G.LeafSubsets S := by
  intro A sub ne; by_cases m : x ∈ A
  · exact ⟨x,m,fun u hu v hv a b => (pivot.2.2.2 u (sub hu) a).trans
      (pivot.2.2.2 v (sub hv) b).symm⟩
  · exact h A (fun z hz => mem_erase.mpr ⟨fun eq => m (eq ▸ hz),sub hz⟩) ne

private def alone (O : V → List Cell) (v : V) :=
  ((O v).filter (fun c => c.1 != .need)).minOn? Prod.snd |>.map fun z => (fun _ : V => z)

private def Opt (S : Finset V) (O : V → List Cell) (ans : Option (V → Cell)) :=
  (∀ f, ans = some f → G.LeafSubsets S ∧ Fits G S O f) ∧
  (G.LeafSubsets S → ∀ f, Fits G S O f → ∃ g, ans = some g ∧ price S g ≤ price S f)

omit [LinearOrder V] [DecidableRel G.Adj] in
private theorem empty_ok (O : V → List Cell) : Opt G ∅ O (some (fun _ => default)) := by
  have thn : G.LeafSubsets ∅ := by intro A sub ne; obtain rfl := subset_empty.mp sub; simp at ne
  refine ⟨fun _ _ => ⟨thn,by simp [Fits]⟩,fun _ f _ => ⟨_,rfl,by simp [price]⟩⟩

omit [LinearOrder V] [DecidableRel G.Adj] in
private theorem alone_ok (O : V → List Cell) (v : V) : Opt G {v} O (alone O v) := by
  let l := (O v).filter (fun c => c.1 != .need)
  have thn : G.LeafSubsets {v} := by
    intro A sub ne; obtain ⟨a,ma⟩ := ne
    exact ⟨a,ma,fun u mu z mz _ _ => (mem_singleton.mp (sub mu)).trans
      (mem_singleton.mp (sub mz)).symm⟩
  have fits (f : V → Cell) : Fits G {v} O f ↔ f v ∈ l := by simp [Fits,l]
  by_cases nonempty : l ≠ []
  · let z := l.minOn Prod.snd nonempty
    have m : z ∈ l := List.minOn_mem
    have ret : alone O v = some (fun _ => z) := by
      rw [alone,List.minOn?_eq_some_minOn nonempty]; rfl
    refine ⟨fun f h => ?_,fun _ f hf => ⟨_,ret,?_⟩⟩
    · rw [ret] at h; cases h; exact ⟨thn,(fits _).mpr m⟩
    · simpa [price] using (List.apply_minOn_le_of_mem (f := Prod.snd) ((fits f).mp hf))
  · have empty := of_not_not nonempty
    have ret : alone O v = none := by change (l.minOn? _).map _ = none; simp [empty]
    refine ⟨fun f h => by rw [ret] at h; contradiction,?_⟩
    intro _ f hf; have m := (fits f).mp hf; rw [empty] at m; cases m

/-- **Leaf elimination for arbitrary local row costs and restrictions.** Glue a leaf
into its only possible remaining neighbor (or another vertex when isolated), retaining
at most four minimizing choices. Reconstruct an assignment on original vertex IDs.
The depth parameter is a deletion budget; the specification uses at least the active
vertex count. The search for pivots is explicit and is not claimed to run in linear time.

Source: exact elimination algorithm given here for the Roman model of J. D. Alvarado, S. Dantas
and D. Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*,
arXiv:1507.04902v1 (2015), [§1, p. 1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
def eliminate : ℕ → Finset V → (V → List Cell) → Option (V → Cell)
  | 0,S,_ => if S = ∅ then some (fun _ => default) else none
  | k+1,S,O =>
    if ne : S.Nonempty then
      if S.card = 1 then alone O (S.min' ne) else
      (pick G S).bind fun (x,y) =>
        let e := decide (G.Adj x y); let tbl := joinRows e (O y) (O x)
        let costs := tbl.map (fused e)
        (eliminate k (S.erase x) (Function.update O y costs)).map (restore x y e tbl)
    else some (fun _ => default)

/-- **Complete elimination on the active vertex set.** With fuel at least the size of `S`,
a returned assignment is feasible on `S`, and every nonempty subset of `S` has a vertex
with at most one neighbor in that subset. Conversely, on such a set any feasible assignment
yields a result of no greater price. Cycles outside `S` are irrelevant.

Source: proved here for the forest recurrence for J. D. Alvarado, S. Dantas and D. Rautenbach,
*Strong Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1 (2015),
[§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
theorem eliminate_spec (k : ℕ) (S : Finset V) (O : V → List Cell) (fuel : S.card ≤ k) :
    (∀ f, eliminate G k S O = some f → G.LeafSubsets S ∧ Fits G S O f) ∧
    (G.LeafSubsets S → ∀ f, Fits G S O f →
      ∃ g, eliminate G k S O = some g ∧ price S g ≤ price S f) := by
  change Opt G S O (eliminate G k S O)
  induction k generalizing S O with
  | zero =>
    obtain rfl := card_eq_zero.mp (Nat.eq_zero_of_le_zero fuel)
    simpa [eliminate] using empty_ok G O
  | succ k ih =>
    by_cases nonempty : S.Nonempty
    · rw [eliminate,dite_eq_left nonempty]; by_cases single : S.card = 1
      · rw [ite_eq_left single]; obtain ⟨v,rfl⟩ := card_eq_one.mp single
        simpa only [min'_singleton] using alone_ok G O v
      · rw [ite_eq_right single]; cases found : pick G S with
        | none =>
          constructor
          · intro f h; cases h
          intro thin
          obtain ⟨x,y,picked⟩ := pick_exists G thin (by have := card_pos.mpr nonempty; omega)
          rw [found] at picked; cases picked
        | some pair =>
          obtain ⟨x,y⟩ := pair; have valid := pick_ok G found
          let e := decide (G.Adj x y); let tbl := joinRows e (O y) (O x)
          let R := S.erase x; let O' := Function.update O y (tbl.map (fused e))
          obtain ⟨lift,project⟩ := reduction G valid O
          obtain ⟨sound,complete⟩ := ih R O' (by dsimp [R]; rw [card_erase_of_mem valid.1]; omega)
          change Opt G S O ((eliminate G k R O').map (restore x y e tbl))
          constructor
          · intro f ok; obtain ⟨g,ret,rfl⟩ := Option.map_eq_some_iff.mp ok
            obtain ⟨thin,feasible⟩ := sound g ret
            exact ⟨thin_back G valid thin,(lift g feasible).1⟩
          · intro thin f hf; obtain ⟨g,ok,le⟩ := project _ hf
            have sub : G.LeafSubsets R := fun A h => thin A (h.trans (erase_subset ..))
            obtain ⟨v,ret,cmp⟩ := complete sub g ok
            exact ⟨_,by rw [ret]; rfl,((lift v (sound v ret).2).2).trans_le (cmp.trans le)⟩
    · obtain rfl := not_nonempty_iff_eq_empty.mp nonempty
      simpa [eliminate] using empty_ok G O

end Cslib.Algorithms.Lean.ForestRoman
