/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Table

/-!
# Recovering original column orders from positive subset counts

The first witness follows one admissible next column with a strictly positive completion
count. Enumerating all solutions is a separate operation; it explores every positive
branch and never substitutes an equivalent-looking column for a different ID.
-/

public section
namespace Cslib.Algorithms.Lean.ConsecutiveOnes
open Finset
variable {n : ℕ}

/-- **Columns that can start at least one completion.** `available rows B T` lists, in increasing
order, the columns `x` of `T` with `Allows rows T x` and `0 < count B (T.erase x)`.

Source: certified branch viability derived from the exact subset counts here. -/
@[expose] def available (rows : List (Finset (Fin n))) (B : Table n) (T : Finset (Fin n)) :=
  T.sort.filter (fun x => decide (Allows rows T x ∧ 0 < count B (T.erase x)))

/-- **A listed next column occurs first in a genuinely valid completion.** For the table
`build rows n`, `x` is in `available rows (build rows n) T` exactly when `Valid rows T (x :: q)` for
some `q`.

Source: exact count positivity and the boundary step equivalence. -/
theorem mem_available (rows : List (Finset (Fin n))) (T x) :
    x ∈ available rows (build rows n) T ↔ ∃ q, Valid rows T (x::q) := by
  rw [available,List.mem_filter,Finset.mem_sort,decide_eq_true_eq,count_correct _ _ _
    (by simpa using card_le_univ (T.erase x)),card_pos]; constructor
  · rintro ⟨m,h,q,hq⟩; exact ⟨q,(valid_cons ..).mpr ⟨m,h,(mem_family ..).mp hq⟩⟩
  · rintro ⟨q,ok⟩; obtain ⟨m,h,rest⟩ := (valid_cons ..).mp ok
    exact ⟨m,h,q,(mem_family ..).mpr rest⟩

-- The guarantee uses the table built for these rows and depth equal to the remaining cardinality.
/-- **Follow positive counts to construct one original-column order.** `trace rows B 0 T = some []`;
at depth `k + 1`, `trace` takes the first column `x` of `available rows B T` and prepends it to
`trace rows B k (T.erase x)`, returning `none` when `available rows B T` is empty or the recursive
call returns `none`.

Source: positive-count traceback through the subset table. -/
def trace (rows : List (Finset (Fin n))) (B : Table n) : ℕ → Finset (Fin n) → Option (List (Fin n))
  | 0,_ => some []
  | k+1,T => do
    let x ← (available rows B T).head?
    let l ← trace rows B k (T.erase x)
    return x::l

-- In particular a zero count is never confused with the one empty completion.
/-- **Reconstruction succeeds exactly on completable subsets and its answer is valid.** For the
table `build rows n` and depth `T.card`, `trace rows (build rows n) T.card T` returns a list exactly
when some `l` satisfies `Valid rows T l`, and every returned list satisfies it.

Source: induction on remaining cardinality using `mem_available`. -/
theorem trace_spec (rows : List (Finset (Fin n))) (T : Finset (Fin n)) :
    let ret := trace rows (build rows n) T.card T
    (ret.isSome ↔ ∃ l, Valid rows T l) ∧ ∀ l, ret = some l → Valid rows T l := by
  let B := build rows n
  change ((trace rows B T.card T).isSome ↔ _) ∧ _
  generalize eq : T.card = d; induction d generalizing T with
  | zero => obtain rfl := card_eq_zero.mp eq; simp [trace,valid_empty]
  | succ d ih =>
    have notnil : ¬Valid rows T [] := by
      intro h; have e := h.2.1; simp only [List.toFinset_nil] at e; simp [← e] at eq
    cases e : available rows B T with
    | nil =>
      have no : ¬∃ l, Valid rows T l := by
        rintro ⟨l,h⟩; cases l with
        | nil => exact notnil h
        | cons a q => have m := (mem_available rows T a).mpr ⟨q,h⟩
                      change a ∈ available rows B T at m; rw [e] at m; cases m
      simp [trace,e,no,B] at *
    | cons x rest =>
      have hx : x ∈ available rows B T := e ▸ List.mem_cons_self ..
      obtain ⟨q,ok⟩ := (mem_available rows T x).mp hx
      obtain ⟨m,allow,tail⟩ := (valid_cons ..).mp ok
      obtain ⟨present,sound⟩ := ih (T.erase x) (by rw [card_erase_of_mem m,eq]; omega)
      obtain ⟨l,ret⟩ := Option.isSome_iff_exists.mp (present.mpr ⟨q,tail⟩)
      have ans : trace rows B (d+1) T = some (x::l) := by simp [trace,e,ret]
      refine ⟨⟨fun _ => ⟨_,ok⟩,fun _ => Option.isSome_iff_exists.mpr ⟨_,ans⟩⟩,?_⟩
      intro u hu; rw [ans,Option.some.injEq] at hu; subst u
      exact (valid_cons ..).mpr ⟨m,allow,sound l ret⟩

-- It may be factorial in output size even though counting does not enumerate full permutations.
/-- **Optional enumeration of feasible orders.** `enumerate rows B 0 T = [[]]`, and at depth `k + 1`
it lists `x :: q` for each `x` in `available rows B T` and each `q` in the depth-`k` enumeration of
`T.erase x`, with duplicates removed.

Source: disjoint enumeration over positive first-column branches. -/
def enumerate (rows : List (Finset (Fin n))) (B : Table n) :
    ℕ → Finset (Fin n) → List (List (Fin n))
  | 0,_ => [[]]
  | k+1,T => ((available rows B T).flatMap (fun x =>
      (enumerate rows B k (T.erase x)).map (List.cons x))).dedup

/-- **Optional enumeration agrees exactly with the reference set and has no duplicates.** For the
table `build rows n` and depth `T.card`, `enumerate rows (build rows n) T.card T` has no repeated
entry and its set of entries is `family rows T`.

Source: disjoint first-choice semantics and certified positive subset counts. -/
theorem enumerate_spec (rows : List (Finset (Fin n))) (T : Finset (Fin n)) :
    let out := enumerate rows (build rows n) T.card T
    out.Nodup ∧ out.toFinset = family rows T := by
  generalize eq : T.card = d; induction d generalizing T with
  | zero => obtain rfl := card_eq_zero.mp eq; simp [enumerate,family_empty]
  | succ d ih =>
    refine ⟨List.nodup_dedup _,?_⟩; ext l
    simp only [List.mem_toFinset,enumerate,List.mem_dedup,List.mem_flatMap,List.mem_map,mem_family]
    constructor
    · rintro ⟨x,m,q,hq,rfl⟩; obtain ⟨u,ok⟩ := (mem_available ..).mp m
      obtain ⟨hx,h,_⟩ := (valid_cons ..).mp ok
      have e := (ih (T.erase x) (by rw [card_erase_of_mem hx,eq]; omega)).2
      exact (valid_cons ..).mpr ⟨hx,h,(mem_family ..).mp (e ▸ List.mem_toFinset.mpr hq)⟩
    · intro ok; cases l with
      | nil => have t := ok.2.1; simp only [List.toFinset_nil] at t; simp [← t] at eq
      | cons x q =>
        obtain ⟨m,_,rest⟩ := (valid_cons ..).mp ok
        have e := (ih (T.erase x) (by rw [card_erase_of_mem m,eq]; omega)).2
        exact ⟨x,(mem_available ..).mpr ⟨q,ok⟩,q,
          List.mem_toFinset.mp (e.symm ▸ (mem_family ..).mpr rest),rfl⟩

end Cslib.Algorithms.Lean.ConsecutiveOnes
