/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.ForestRoman.Boundary
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Eliminate a leaf without changing the optimum

On the remaining vertex set `S`, each vertex carries a menu of allowed boundary rows.
A still-needy zero must see a two among the remaining vertices. Eliminate `x` into `y`
when `y` is the only possible remaining neighbor of `x`. If `x` is isolated, any other
remaining vertex can receive its cost but cannot supply or receive protection across it.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.ForestRoman
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Admissible choice of rows on a remaining graph.** Every active vertex chooses
one of its allowed rows; every outstanding zero is adjacent to an active two. No
condition is imposed on the values of the assignment outside the active set.

Source: partial-graph form derived here for the Roman condition in J. D. Alvarado, S. Dantas and
D. Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1
(2015), [§1, p. 1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
def Fits (S : Finset V) (opts : V → List Cell) (f : V → Cell) : Prop :=
  (∀ v ∈ S, f v ∈ opts v) ∧ ∀ v ∈ S, (f v).1 = .need → ∃ u ∈ S, G.Adj v u ∧ (f u).1 = .two

/-- **Price of the active rows.** A fused row includes all costs absorbed below it;
only active vertices are charged at this stage.

Source: component cost accounting given here for J. D. Alvarado, S. Dantas and D. Rautenbach,
*Strong Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1 (2015),
[§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
def price (S : Finset V) (f : V → Cell) := ∑ v ∈ S, (f v).2

/-- **Valid leaf-removal pivot.** The two vertices are distinct and active. Every
remaining neighbor of the removed vertex `x` is `y`; it is allowed that `x` has none.

Source: elimination condition used here for the forest algorithm for Alvarado et al.'s Roman
model, [§1](https://arxiv.org/pdf/1507.04902v1#page=1). Reference: J. D. Alvarado, S. Dantas and
D. Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1
(2015). -/
def Pivot (S : Finset V) (x y : V) := x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ∀ z ∈ S, G.Adj x z → z = y

private theorem support_iff {S : Finset V} {x y : V} (pivot : Pivot G S x y) {f g : V → Cell}
    (atY : (g y).1 = merge (decide (G.Adj x y)) (f y).1 (f x).1)
    (other : ∀ i ∈ S.erase x, i ≠ y → g i = f i) :
    (∀ v ∈ S, (f v).1 = .need → ∃ u ∈ S, G.Adj v u ∧ (f u).1 = .two) ↔
      Closes (decide (G.Adj x y)) (f y) (f x) ∧
      ∀ v ∈ S.erase x, (g v).1 = .need → ∃ u ∈ S.erase x, G.Adj v u ∧ (g u).1 = .two := by
  obtain ⟨hx,hy,ne,leaf⟩ := pivot
  let R := S.erase x; have yR : y ∈ R := mem_erase.mpr ⟨ne.symm,hy⟩
  have two (i) (m : i ∈ R) : (g i).1 = .two ↔ (f i).1 = .two := by
    by_cases eq : i = y
    · subst i; rw [atY]; exact (merge_spec ..).1
    · rw [other i m eq]
  have needs (i) (m : i ∈ R) : (g i).1 = .need ↔
      (f i).1 = .need ∧ ¬(G.Adj i x ∧ (f x).1 = .two) := by
    by_cases eq : i = y
    · subst i; rw [atY,(merge_spec ..).2]; simp [G.adj_comm]
    · have no : ¬G.Adj i x := fun h => eq (leaf i (mem_of_mem_erase m) h.symm)
      simp [other i m eq,no]
  constructor
  · intro guard; constructor
    · intro h; obtain ⟨u,hu,adj,tag⟩ := guard x hx h; obtain rfl := leaf u hu adj
      exact ⟨decide_eq_true adj,tag⟩
    · intro i m hn; obtain ⟨req,notChild⟩ := (needs i m).mp hn
      obtain ⟨u,hu,adj,tag⟩ := guard i (mem_of_mem_erase m) req
      have ux : u ≠ x := fun eq => notChild (eq ▸ And.intro adj tag)
      have ur := mem_erase.mpr ⟨ux,hu⟩; exact ⟨u,ur,adj,(two _ ur).mpr tag⟩
  · rintro ⟨close,guard⟩ i m hn; by_cases ix : i = x
    · subst i; obtain ⟨linked,tag⟩ := close hn; exact ⟨y,hy,of_decide_eq_true linked,tag⟩
    · have ir := mem_erase.mpr ⟨ix,m⟩; by_cases child : G.Adj i x ∧ (f x).1 = .two
      · exact ⟨x,hx,child⟩
      · obtain ⟨u,mu,adj,tag⟩ := guard i ir ((needs i ir).mpr ⟨hn,child⟩)
        exact ⟨u,mem_of_mem_erase mu,adj,(two _ mu).mp tag⟩

omit [DecidableRel G.Adj] in
private theorem account {S : Finset V} {x y : V} (pivot : Pivot G S x y) {f g : V → Cell}
    (other : ∀ i ∈ S.erase x, i ≠ y → g i = f i) :
    ∃ b, price S f = (f y).2+(f x).2+b ∧ price (S.erase x) g = (g y).2+b := by
  obtain ⟨hx,hy,ne,_⟩ := pivot; let R := S.erase x; have yr : y ∈ R := mem_erase.mpr ⟨ne.symm,hy⟩
  let b := ∑ i ∈ R.erase y, (f i).2
  have a := add_sum_erase S (fun i => (f i).2) hx
  have c := add_sum_erase R (fun i => (f i).2) yr
  have d := add_sum_erase R (fun i => (g i).2) yr
  have e : ∑ i ∈ R.erase y, (g i).2 = b := sum_congr rfl (fun i m =>
    congrArg Prod.snd (other i (mem_of_mem_erase m) (ne_of_mem_erase m)))
  change (f x).2 + price R f = price S f at a; change (f y).2+b = price R f at c
  rw [e] at d; exact ⟨b,by omega,d.symm⟩

/-- **Decode an attained merged row into the two saved original choices.** The list of
pairs is the join table, not a list of all labelings. Only the peeled vertex and its
receiving vertex have to be rewritten on this backtracking step.

Source: witness recovery given here for the Roman problem of J. D. Alvarado, S. Dantas and D.
Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1
(2015), [§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
def restore (x y : V) (e : Bool) (table : List (Cell × Cell)) (g : V → Cell) : V → Cell :=
  let z := (table.find? (fun z => fused e z == g y)).getD default
  Function.update (Function.update g y z.1) x z.2

/-- **Exact lifting and domination for one leaf.** Every feasible reduced assignment
lifts with identical cost. Every original assignment projects to a feasible reduced one
of no greater cost. Thus taking a cheapest pair per exposed state loses no optimum.

Source: leaf reduction proved here for the Roman condition of J. D. Alvarado, S. Dantas and D.
Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1
(2015), [§1, p. 1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
theorem reduction {S : Finset V} {x y : V} (pivot : Pivot G S x y) (O : V → List Cell) :
    let e := decide (G.Adj x y); let tbl := joinRows e (O y) (O x)
    let O' := Function.update O y (tbl.map (fused e)); let R := S.erase x
    (∀ g, Fits G R O' g → Fits G S O (restore x y e tbl g) ∧
      price S (restore x y e tbl g) = price R g) ∧
    ∀ f, Fits G S O f → ∃ g, Fits G R O' g ∧ price R g ≤ price S f := by
  let e := decide (G.Adj x y); let tbl := joinRows e (O y) (O x); let R := S.erase x
  let O' := Function.update O y (tbl.map (fused e)); obtain ⟨_,safe,dom⟩ := join_spec e (O y) (O x)
  obtain ⟨hx,hy,ne,leaf⟩ := pivot; have piv : Pivot G S x y := ⟨hx,hy,ne,leaf⟩
  have yr : y ∈ R := mem_erase.mpr ⟨ne.symm,hy⟩
  constructor
  · intro g hg; obtain ⟨allowed,guard⟩ := hg
    have member := allowed y yr; change g y ∈ Function.update O y (tbl.map (fused e)) y at member
    rw [Function.update_self] at member; obtain ⟨z,mz,eq⟩ := List.mem_map.mp member
    cases found : tbl.find? (fun q => fused e q == g y) with
    | none => have no := List.find?_eq_none.mp found z mz; simp [eq] at no
    | some t =>
      have tested := List.find?_some found
      have et : fused e t = g y := beq_iff_eq.mp tested
      obtain ⟨py,cx,close⟩ := safe _ (List.mem_of_find?_eq_some found)
      let f := restore x y e tbl g
      have fx : f x = t.2 := by simp [f,restore,found]
      have fy : f y = t.1 := by simp [f,restore,found,ne.symm]
      have other (i) (mi : i ∈ R) (ny : i ≠ y) : g i = f i := by
        simp [f,restore,ne_of_mem_erase mi,ny]
      have atY : (g y).1 = merge e (f y).1 (f x).1 := by rw [← et,fx,fy]; rfl
      have closed : Closes e (f y) (f x) := by rwa [fx,fy]
      have hguard := (support_iff G piv atY other).mpr ⟨closed,guard⟩
      obtain ⟨base,a,b⟩ := account G piv other
      change price R g = _ at b
      have sum : (g y).2 = (f y).2+(f x).2 := by rw [← et,fy,fx]; rfl
      refine ⟨⟨?_,hguard⟩,by change price S f = price R g; omega⟩
      intro i hi; change f i ∈ O i; by_cases ix : i = x
      · subst i; simpa [fx] using cx
      by_cases iy : i = y
      · subst i; simpa [fy] using py
      have ir : i ∈ R := mem_erase.mpr ⟨ix,hi⟩; rw [← other i ir iy]
      simpa [Function.update_of_ne iy] using allowed i ir
  · intro f valid; obtain ⟨permitted,guard⟩ := valid
    have close : Closes e (f y) (f x) := by
      intro hn; obtain ⟨u,hu,adj,t⟩ := guard x hx hn; obtain rfl := leaf u hu adj
      exact ⟨decide_eq_true adj,t⟩
    obtain ⟨z,m,tag,le⟩ := dom _ (permitted y hy) _ (permitted x hx) close
    let g := Function.update f y (fused e z)
    have atY : (g y).1 = merge e (f y).1 (f x).1 := by simpa [g,fused] using tag
    have other (i) (_ : i ∈ R) (ny : i ≠ y) : g i = f i := Function.update_of_ne ny ..
    have subguard := ((support_iff G piv atY other).mp guard).2
    have budget : (g y).2 ≤ (f y).2+(f x).2 := by simpa [g,fused] using le
    obtain ⟨base,a,b⟩ := account G piv other
    change price R g = _ at b
    refine ⟨g,⟨?_,subguard⟩,by change price R g ≤ price S f; omega⟩
    intro i mi; by_cases iy : i = y
    · subst i; simpa [g] using List.mem_map_of_mem (f := fused e) m
    · rw [other i mi iy]; simpa [Function.update_of_ne iy] using permitted i (mem_of_mem_erase mi)

end Cslib.Algorithms.Lean.ForestRoman
