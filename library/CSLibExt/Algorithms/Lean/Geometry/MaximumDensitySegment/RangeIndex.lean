/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.MaximumDensitySegment.Chain
import Mathlib.Tactic.Linarith

/-!
# Range decomposition for a bounded-width query

Cache the lower chain and horizontal extent of each internal block. A query uses a
block's chain only if *every* point in that block meets both bounds and lies strictly
to the left of the target. Partial blocks are split, so expiry at the upper width bound
can never invalidate a previously pruned point in a subsequent query.
-/

public section

namespace Cslib.Algorithms.Lean.MaximumDensitySegment

/-- **A start in the legal horizontal window.** Strict positive separation excludes empty
segments even if the user supplies a lower width bound of zero.

Source: positive widths and inclusive bounds of K.-M. Chung and H.-I. Lu, *An Optimal Algorithm
for the Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003), [§1, p.
1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
@[expose] def Eligible (L U : ℚ) (r p : Point) := 0 < r.x-p.x ∧ L ≤ r.x-p.x ∧ r.x-p.x ≤ U

private instance instDecidableEligible (L U : ℚ) (r p : Point) : Decidable (Eligible L U r p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **A range index of labeled starts.** Internal nodes keep a bounding interval and a
chain, and leaves retain all remaining starts. The query theorem applies to the index
built from the supplied points by `prepare`.

Source: block implementation given here for the bounded problem of K.-M. Chung and H.-I. Lu, *An
Optimal Algorithm for the Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003),
[§1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
inductive Index where
  /-- **Unsplit block**, filtered directly at query time.

Source: implementation here for K.-M. Chung and H.-I. Lu, *An Optimal Algorithm for the
Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003),
[§1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
  | leaf (points : List Point)
  /-- **Split block**, storing its leftmost and rightmost coordinates and reusable chain.

Source: implementation here for K.-M. Chung and H.-I. Lu, *An Optimal Algorithm for the
Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003),
[§1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
  | fork (lo hi : ℚ) (retained : List Point) (left right : Index)

private def extent (p : Point) : List Point → ℚ × ℚ
  | [] => (p.x,p.x)
  | q::l => let e := extent p l; (min q.x e.1,max q.x e.2)

private theorem contains (p : Point) (l : List Point) : ∀ q ∈ p::l,
    (extent p l).1 ≤ q.x ∧ q.x ≤ (extent p l).2 := by
  induction l with
  | nil => intro q m; obtain rfl := List.mem_singleton.mp m; exact ⟨le_rfl,le_rfl⟩
  | cons x l ih =>
    intro q m; by_cases eq : q = x
    · subst q; exact ⟨min_le_left ..,le_max_left ..⟩
    · have v := ih q (by simpa [List.mem_cons,eq] using m)
      exact ⟨(min_le_right ..).trans v.1,v.2.trans (le_max_right ..)⟩

/-- **Build a fixed index independently of all width windows.** Bisect blocks down to
the supplied depth, stopping early on singletons. Depth zero is a useful unpruned
baseline. Any depth yields the same optimal density, with possibly different witnesses.

Source: range-index construction given here for the model of K.-M. Chung and H.-I. Lu, *An
Optimal Algorithm for the Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003), [§1, p.
1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
def prepare : ℕ → List Point → Index
  | 0,l => .leaf l
  | _+1,[] => .leaf []
  | _+1,[p] => .leaf [p]
  | d+1,p::q::t =>
    let l := p::q::t; let k := l.length/2; let e := extent p (q::t)
    .fork e.1 e.2 (chain l) (prepare d (l.take k)) (prepare d (l.drop k))

/-- **Query starts for one right boundary.** Skip disjoint blocks, use the chain of
a fully eligible block, and descend through a partially eligible block. The resulting
list need not contain every eligible start. For an index built by `prepare` it includes a
best one whenever any exists. An arbitrary `Index.fork` need not store correct bounds or
retained points; the query does not validate these caches.

Source: geometric range query derived here for K.-M. Chung and H.-I. Lu, *An Optimal Algorithm
for the Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003), [§1, pp.
1–2](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
def Index.query (L U : ℚ) (r : Point) : Index → List Point
  | .leaf l => l.filter (fun p => decide (Eligible L U r p))
  | .fork lo hi hull left right =>
    if r.x ≤ lo ∨ r.x-lo < L ∨ U < r.x-hi then [] else
    if hi < r.x ∧ L ≤ r.x-hi ∧ r.x-lo ≤ U then hull else
    left.query L U r ++ right.query L U r

private theorem leaf_spec (L U : ℚ) (r : Point) (l : List Point) :
    let ans := (Index.leaf l).query L U r
    (∀ q ∈ ans, q ∈ l ∧ Eligible L U r q) ∧ ∀ p ∈ l, Eligible L U r p →
      ∃ q ∈ ans, slope p r ≤ slope q r := by
  refine ⟨fun _ m => ⟨(List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩,?_⟩
  intro p m ok; exact ⟨p,List.mem_filter.mpr ⟨m,decide_eq_true ok⟩,le_rfl⟩

/-- **Window-correct slope domination.** Every query result is an original eligible
start. Every original eligible start has a returned eligible competitor with at least
its slope to the target. The statement holds separately for every new window.

Source: proved here for the inclusive-width optimization of K.-M. Chung and H.-I. Lu, *An
Optimal Algorithm for the Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003),
[§1](https://arxiv.org/pdf/cs/0311020v1#page=1). -/
theorem query_spec (L U : ℚ) (r : Point) (d : ℕ) (l : List Point) :
    let ans := (prepare d l).query L U r
    (∀ q ∈ ans, q ∈ l ∧ Eligible L U r q) ∧ ∀ p ∈ l, Eligible L U r p →
      ∃ q ∈ ans, slope p r ≤ slope q r := by
  induction d generalizing l with
  | zero => exact leaf_spec ..
  | succ d ih =>
    cases l with
    | nil => exact leaf_spec ..
    | cons p ts =>
      cases ts with
      | nil => exact leaf_spec ..
      | cons t ts =>
        let l := p::t::ts; let k := l.length/2; let e := extent p (t::ts)
        have bounds (q) (hq : q ∈ l) : e.1 ≤ q.x ∧ q.x ≤ e.2 := contains p (t::ts) q hq
        simp only [prepare,Index.query]; split
        next outside =>
          refine ⟨by simp,?_⟩; intro q m ok; obtain ⟨a,b,c⟩ := ok
          obtain ⟨lo,hi⟩ := bounds q m; change r.x ≤ e.1 ∨ r.x-e.1 < L ∨ U < r.x-e.2 at outside
          rcases outside with h|h|h <;> exfalso <;> linarith
        next _ =>
          split
          next inside =>
            change e.2 < r.x ∧ L ≤ r.x-e.2 ∧ r.x-e.1 ≤ U at inside
            have all (q) (hq : q ∈ l) : Eligible L U r q := by
              obtain ⟨lo,hi⟩ := bounds q hq; obtain ⟨u,v,w⟩ := inside
              exact ⟨by linarith,by linarith,by linarith⟩
            obtain ⟨sub,dom⟩ := chain_spec l
            exact ⟨fun q m => ⟨sub m,all q (sub m)⟩,fun q m _ =>
              dom r (fun k mk => sub_pos.mp (all k mk).1) q m⟩
          next _ =>
            obtain ⟨ls,ld⟩ := ih (l.take k); obtain ⟨rs,rd⟩ := ih (l.drop k)
            have part (q : Point) : q ∈ l.take k ∨ q ∈ l.drop k ↔ q ∈ l := by
              rw [← List.mem_append,List.take_append_drop]
            constructor
            · intro q m; rcases List.mem_append.mp m with ml|mr
              · exact ⟨(part q).mp (.inl (ls q ml).1),(ls q ml).2⟩
              · exact ⟨(part q).mp (.inr (rs q mr).1),(rs q mr).2⟩
            · intro q m ok; rcases (part q).mpr m with ml|mr
              · obtain ⟨z,h,le⟩ := ld q ml ok; exact ⟨z,List.mem_append_left _ h,le⟩
              · obtain ⟨z,h,le⟩ := rd q mr ok; exact ⟨z,List.mem_append_right _ h,le⟩

end Cslib.Algorithms.Lean.MaximumDensitySegment
