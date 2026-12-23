/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.NoncrossingPartition.ChordSplit
public import Mathlib.Order.BoundedOrder.Lattice
import Mathlib.Data.List.MinMax

/-!
# Interval table for minimum-bottleneck noncrossing matching

A cell at start `s` and length `w` stores an attaining local mate map and its largest
edge cost, or is absent. Match the first vertex to `s+j+1`, look up the two already
finished shorter cells, and minimize the maximum of three costs. Each mate map closes
over its winning two submaps; candidate construction need not copy their chord lists.
-/

public section
namespace Cslib.Algorithms.Lean.BottleneckMatching
open NoncrossingPartition
variable {B : Type*} [LinearOrder B] [OrderBot B]

/-- **Value and local partner map for an interval cell.** When the solver returns an entry,
the mate map uses indices relative to the interval and the score uses original chord
costs. The structure itself does not check either property for a caller-supplied entry.

Source: the standard interval recurrence described by M. Savić and M. Stojaković, *Faster
Bottleneck Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1.2, pp. 2–3](https://arxiv.org/pdf/1602.04922v1#page=2). -/
structure Entry (B : Type*) where
  /-- **Stored score.** A solver-produced cell stores its largest selected cost, or bottom if empty.

Source: bottleneck criterion of M. Savić and M. Stojaković, *Faster Bottleneck Non-crossing
Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1](https://arxiv.org/pdf/1602.04922v1#page=1). -/
  score : B
  /-- **Local partner function.** Solver-produced mates fix indices beyond their interval.

Source: witness representation here for M. Savić and M. Stojaković, *Faster Bottleneck
Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1.2](https://arxiv.org/pdf/1602.04922v1#page=2). -/
  mate : ℕ → ℕ

/-- **Read an interval by length and start.** A missing or out-of-range cell has no
witness. Valid recurrence calls always address previously built rows.

Source: table interface here for M. Savić and M. Stojaković, *Faster Bottleneck Non-crossing
Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1.2](https://arxiv.org/pdf/1602.04922v1#page=2). -/
@[expose] def lookup (T : Array (Array (Option (Entry B)))) (s w : ℕ) : Option (Entry B) :=
  ((T.getD w #[]).getD s none)

/-- **All chosen chords are allowed and cost at most the threshold.** Constraints
apply to increasing original endpoint IDs; the predicate is meaningful on any subinterval.

Source: threshold form of the bottleneck objective in M. Savić and M. Stojaković, *Faster
Bottleneck Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016), [§1,
p. 1](https://arxiv.org/pdf/1602.04922v1#page=1); an allowed-edge mask is included here. -/
@[expose] def Within (allow : ℕ → ℕ → Bool) (cost : ℕ → ℕ → B) (s w : ℕ) (f : ℕ → ℕ) (t : B) :=
  OnChords s w f (fun a b => allow a b = true ∧ cost a b ≤ t)

private def attempt (allow : ℕ → ℕ → Bool) (cost : ℕ → ℕ → B) (T : Array (Array (Option (Entry B))))
    (s w j : ℕ) : Option (Entry B) := do
  let p := s+j+1; let m := w-2-j
  if !allow s p then none else
    let a ← lookup T (s+1) j
    let b ← lookup T (s+j+2) m
    return ⟨max (cost s p) (max a.score b.score),glue j m a.mate b.mate⟩

private def cell (allow : ℕ → ℕ → Bool) (cost : ℕ → ℕ → B) (T : Array (Array (Option (Entry B))))
    (s w : ℕ) := ((List.range (w-1)).filterMap (attempt allow cost T s w)).minOn? Entry.score

/-- **Materialize the interval rows through length `k`.** Row zero has `n+1` empty
matches. Later rows have one cell per fitting start, and test fewer than `w` partners for
length `w`. The table is shared by all candidate lookups, rather than recursively solving
a subinterval again at each occurrence.

Source: interval table in M. Savić and M. Stojaković, *Faster Bottleneck Non-crossing Matchings
of Points in Convex Position*, arXiv:1602.04922v1 (2016), [§1.2, pp.
2–3](https://arxiv.org/pdf/1602.04922v1#page=2), which they distinguish from their faster
specialized algorithm. -/
def table (allow : ℕ → ℕ → Bool) (cost : ℕ → ℕ → B) (n : ℕ) : ℕ → Array (Array (Option (Entry B)))
  | 0 => #[Array.replicate (n+1) (some ⟨⊥,id⟩)]
  | k+1 =>
    let prev := table allow cost n k
    prev.push (Array.ofFn (fun i : Fin (n-k) => cell allow cost prev i.val (k+1)))

private theorem sizeTable (A : ℕ → ℕ → Bool) (c : ℕ → ℕ → B) (n k) :
    (table A c n k).size = k+1 := by induction k with | zero => rfl | succ k ih => simp [table,ih]

private def Correct (A : ℕ → ℕ → Bool) (c : ℕ → ℕ → B) (s w : ℕ) (o : Option (Entry B)) :=
  (∀ z, o = some z → IsNCMatching w z.mate ∧ Within A c s w z.mate z.score) ∧
  ∀ f t, IsNCMatching w f → Within A c s w f t → ∃ z, o = some z ∧ z.score ≤ t

omit [OrderBot B] in
private theorem recurrence (A : ℕ → ℕ → Bool) (c : ℕ → ℕ → B)
    (T : Array (Array (Option (Entry B)))) (s w : ℕ) (pos : 0 < w)
    (ih : ∀ i m, m < w → s ≤ i → i + m ≤ s + w → Correct A c i m (lookup T i m)) :
    Correct A c s w (cell A c T s w) := by
  let l := (List.range (w-1)).filterMap (attempt A c T s w)
  have sound (z : Entry B) (mz : z ∈ l) :
      IsNCMatching w z.mate ∧ Within A c s w z.mate z.score := by
    obtain ⟨j,mj,ret⟩ := List.mem_filterMap.mp mz; have small := List.mem_range.mp mj
    let m := w-2-j; have len : w = j+m+2 := by dsimp [m]; omega
    by_cases ok : A s (s+j+1) = true
    · cases r₁ : lookup T (s+1) j with
      | none => simp [attempt,ok,r₁] at ret
      | some a =>
        cases r₂ : lookup T (s+j+2) m with
        | none => simp [attempt,ok,r₁,show w-2-j = m from rfl,r₂] at ret
        | some b =>
          have val : attempt A c T s w j = some ⟨max (c s (s+j+1)) (max a.score b.score),
              glue j m a.mate b.mate⟩ := by simp [attempt,ok,r₁,show w-2-j = m from rfl,r₂]
          rw [val,Option.some.injEq] at ret; subst z
          obtain ⟨ga,wa⟩ := (ih (s+1) j (by omega) (by omega) (by omega)).1 a r₁
          obtain ⟨gb,wb⟩ := (ih (s+j+2) m (by omega) (by omega) (by omega)).1 b r₂
          refine ⟨isNCMatching_glue ga gb len,?_⟩
          rw [Within,len,onChords_glue]; refine ⟨⟨ok,le_max_left ..⟩,?_,?_⟩
          · intro i hi lt; obtain ⟨perm,le⟩ := wa i hi lt
            exact ⟨perm,le.trans ((le_max_left ..).trans (le_max_right ..))⟩
          · intro i hi lt; obtain ⟨perm,le⟩ := wb i hi lt
            exact ⟨perm,le.trans ((le_max_right ..).trans (le_max_right ..))⟩
    · simp [attempt,ok] at ret
  constructor
  · intro z ret; by_cases ne : l ≠ []
    · change l.minOn? Entry.score = some z at ret
      rw [List.minOn?_eq_some_minOn ne,Option.some.injEq] at ret
      exact sound z (ret ▸ List.minOn_mem)
    · change l.minOn? Entry.score = some z at ret; simp [of_not_not ne] at ret
  · intro f t good paid
    obtain ⟨j,m,g,h,len,ig,oh,eq⟩ := good.factor_first pos
    rw [Within,len,eq,onChords_glue] at paid; obtain ⟨⟨ok,ec⟩,lg,rh⟩ := paid
    obtain ⟨a,ra,la⟩ := (ih (s+1) j (by omega) (by omega) (by omega)).2 g t ig lg
    obtain ⟨b,rb,lb⟩ := (ih (s+j+2) m (by omega) (by omega) (by omega)).2 h t oh rh
    let z : Entry B := ⟨max (c s (s+j+1)) (max a.score b.score),glue j m a.mate b.mate⟩
    have ret : attempt A c T s w j = some z := by
      simp [attempt,ok,ra,show w-2-j = m by omega,rb,z]
    have mem : z ∈ l := List.mem_filterMap.mpr ⟨j,List.mem_range.mpr (by omega),ret⟩
    have ne := List.ne_nil_of_mem mem; let win := l.minOn Entry.score ne
    exact ⟨win,List.minOn?_eq_some_minOn ne,
      (List.apply_minOn_le_of_mem (f := Entry.score) mem).trans
      (max_le ec (max_le la lb))⟩

/-- **Exact threshold semantics for every completed subproblem.** An entry certifies a
noncrossing perfect matching with all original chords allowed and within its bound.
Every comparison matching under any threshold forces a returned entry at no greater
cost. This includes empty blocks, odd blocks, ties, and forbidden chords.

Source: correctness of the standard recurrence described by M. Savić and M. Stojaković, *Faster
Bottleneck Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1.2, pp. 2–3](https://arxiv.org/pdf/1602.04922v1#page=2), proved using the existing pairing
split. -/
theorem table_spec (A : ℕ → ℕ → Bool) (c : ℕ → ℕ → B) (n k s w : ℕ) (ready : w ≤ k)
    (fits : s + w ≤ n) :
    let o := lookup (table A c n k) s w
    (∀ z, o = some z → IsNCMatching w z.mate ∧ Within A c s w z.mate z.score) ∧
    ∀ f t, IsNCMatching w f → Within A c s w f t → ∃ z, o = some z ∧ z.score ≤ t := by
  change Correct A c s w _
  induction k generalizing s w with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero ready
    have rd : lookup (table A c n 0) s 0 = some ⟨⊥,id⟩ := by
      simp [lookup,table,show s < n+1 by omega]
    rw [rd]; constructor
    · rintro _ h; cases h
      exact ⟨⟨by simp,by simp,by simp,by intro a b lt h; change b < a at h; omega,by simp⟩,
        by simp [Within,OnChords]⟩
    · intro _ _ _ _; exact ⟨_,rfl,bot_le⟩
  | succ k ih =>
    by_cases old : w ≤ k
    · have rd : lookup (table A c n (k+1)) s w = lookup (table A c n k) s w := by
        simp [table,lookup,Array.getElem?_push,sizeTable,show w ≠ k+1 by omega]
      rw [rd]; exact ih _ _ old fits
    · obtain rfl : w = k+1 := by omega
      have rd : lookup (table A c n (k+1)) s (k+1) = cell A c (table A c n k) s (k+1) := by
        simp only [table,lookup,Array.getD_eq_getD_getElem?,Array.getElem?_push,sizeTable,
          ite_true,Option.getD_some,Array.getElem?_ofFn,dite_eq_left (show s < n-k by omega)]
      rw [rd]; apply recurrence _ _ _ _ _ (by omega)
      intro i m small _ stop; exact ih i m (by omega) (by omega)


/-- **Shape of the saved triangular table.** Through length `k` there are `k+1` rows.
At a built length `w`, a cell exists for each of the `n+1-w` possible starting boundaries
(truncated at zero); a cell may itself contain an infeasibility result. This counts table
entries, not the bit complexity of comparing a caller's costs.

Source: quadratic-size interval table in M. Savić and M. Stojaković, *Faster Bottleneck
Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016), [§1.2, pp.
2–3](https://arxiv.org/pdf/1602.04922v1#page=2). -/
theorem table_shape (A : ℕ → ℕ → Bool) (c : ℕ → ℕ → B) (n k : ℕ) :
    (table A c n k).size = k+1 ∧ ∀ w ≤ k, ((table A c n k).getD w #[]).size = n+1-w := by
  refine ⟨sizeTable ..,?_⟩; induction k with
  | zero => intro w le; obtain rfl := Nat.eq_zero_of_le_zero le; simp [table]
  | succ k ih =>
    intro w ready; by_cases old : w ≤ k
    · have eq : (table A c n (k+1)).getD w #[] = (table A c n k).getD w #[] := by
        simp only [table,Array.getD_eq_getD_getElem?,Array.getElem?_push,sizeTable,
          ite_eq_right (show w ≠ k+1 by omega)]
      rw [eq]; exact ih _ old
    · obtain rfl : w = k+1 := by omega
      simp only [table,Array.getD_eq_getD_getElem?,Array.getElem?_push,sizeTable,ite_true,
        Option.getD_some,Array.size_ofFn]; omega

end Cslib.Algorithms.Lean.BottleneckMatching
