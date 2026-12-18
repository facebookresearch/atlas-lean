/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.MaxSAT.Johnson
import Mathlib.Tactic

/-!
# Immediate clause votes for MAX-SAT

Scan the variables. At each step count the as-yet-unsatisfied clauses made true immediately by
each value, choose the larger count, and remove the newly satisfied clauses. This does not
compute conditional expectations: a clause has one vote regardless of how many free literals
it still contains. Clauses are counted with multiplicity.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
joint draft, Example 18.6, printed p. 355,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
This formalizes the specified immediate-count choice, not the inapproximability results nearby.
-/

public section

namespace Cslib.Algorithms.SAT.MaxSAT.ClauseVote

open Johnson
variable {n : ℕ}

private def hits (F : Formula n) (i : Fin n) (b : Bool) := F.countP (fun C ↦ decide ((i, b) ∈ C))
private def rest (F : Formula n) (i : Fin n) (b : Bool) := F.filter (fun C ↦ decide ((i, b) ∉ C))
private def pick (F : Formula n) (i : Fin n) := decide (hits F i false ≤ hits F i true)

/-- **Immediate-vote assignment on a variable order.**
Starting with a list of clauses, count for each of the two possible signs how many remaining
clauses contain that sign of the next variable. Assign the sign with more votes (true on a tie),
discard every clause it satisfies, and continue. Variables outside the order default to false.
The approximation guarantee uses an order without repeated variables.

Source: Arora and Barak, 8 January 2007 draft, Example 18.6, p. 355,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the source's greedy construction;
tie breaking and the handling of unused variables are made explicit here. -/
def assignment (F : Formula n) : List (Fin n) → (Fin n → Bool)
  | [] => fun _ ↦ false
  | i :: is => let b := pick F i
               Function.update (assignment (rest F i b) is) i b

private def live (is : List (Fin n)) (C : Finset (Lit n)) : Bool :=
  is.any (fun i ↦ decide ((i, true) ∈ C ∨ (i, false) ∈ C))

private theorem charge (F : Formula n) (i : Fin n) (is : List (Fin n)) (b : Bool) :
    F.countP (live (i :: is)) ≤ hits F i b + hits F i (!b) + (rest F i b).countP (live is) := by
  induction F with
  | nil => simp [hits, rest]
  | cons C F ih =>
    unfold hits rest at *
    cases b <;> by_cases ht : (i, true) ∈ C <;> by_cases hf : (i, false) ∈ C <;>
      cases h : live is C <;> simp only [live] at h <;>
      simp [List.countP_cons, live, ht, hf] at * <;> omega

private theorem newly (F : Formula n) (i : Fin n) (x : Fin n → Bool) :
    hits F i (x i) + satCount (rest F i (x i)) x = satCount F x := by
  induction F with
  | nil => simp [rest, hits, satCount]
  | cons C F ih =>
    by_cases h : (i, x i) ∈ C
    · have good : satisfied C x = true := (satisfied_iff C x).mpr ⟨_, h, rfl⟩
      simp [rest, hits, satCount, h, good] at *; omega
    · simp [List.countP_cons, rest, hits, satCount, h] at *; omega

private def follows (F : Formula n) : List (Fin n) → (Fin n → Bool) → Prop
  | [], _ => True
  | i :: is, x => x i = pick F i ∧ follows (rest F i (pick F i)) is x

private theorem follows_congr (is : List (Fin n)) (F : Formula n) (x y : Fin n → Bool)
    (he : ∀ i ∈ is, x i = y i) (hx : follows F is x) : follows F is y := by
  induction is generalizing F with
  | nil => trivial
  | cons i is ih =>
    exact ⟨(he i (by simp)).symm.trans hx.1, ih _ (fun j hj ↦ he j (by simp [hj])) hx.2⟩

private theorem valid (is : List (Fin n)) (F : Formula n) (h : is.Nodup) :
    follows F is (assignment F is) := by
  induction is generalizing F with
  | nil => trivial
  | cons i is ih =>
    obtain ⟨hi, hd⟩ := List.nodup_cons.mp h
    refine ⟨by simp [assignment], follows_congr is _ _ _ ?_ (ih _ hd)⟩
    intro j hj; simp [assignment, Function.update_of_ne (show j ≠ i by aesop)]

private theorem guarantee (is : List (Fin n)) (F : Formula n) (x : Fin n → Bool)
    (h : follows F is x) : F.countP (live is) ≤ 2 * satCount F x := by
  induction is generalizing F with
  | nil =>
    change F.countP (fun _ ↦ false) ≤ _
    rw [List.countP_eq_zero.mpr (by simp)]; omega
  | cons i is ih =>
    have hc := charge F i is (x i)
    have hs := newly F i x
    have he := h.1
    have hh := ih (rest F i (pick F i)) h.2
    rw [← he] at hh
    have best : hits F i (!(x i)) ≤ hits F i (x i) := by
      rw [he]; by_cases hp : hits F i false ≤ hits F i true <;> simp [pick, hp]; omega
    omega

/-- **Immediate voting satisfies at least half of the nonempty clauses.**
For any list of nonempty clauses and any permutation of the variables, the displayed greedy
assignment satisfies at least half the list, hence at least half as many clauses as an optimum.
The conclusion holds in particular for clauses of width at most three. Duplicated clauses count
separately; a clause containing both signs of a variable can be satisfied by either sign.

Source: Arora and Barak, 8 January 2007 draft, Example 18.6, p. 355,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source's half guarantee is for MAX
3SAT. The charging proof below works for arbitrary nonempty widths and any full scan order. -/
theorem half (F : Formula n) (is : List (Fin n)) (hd : is.Nodup) (all : ∀ i, i ∈ is)
    (nonempty : ∀ C ∈ F, C.Nonempty) : F.length ≤ 2 * satCount F (assignment F is) := by
  have g := guarantee is F _ (valid is F hd)
  have every (C) (hc : C ∈ F) : live is C = true := by
    obtain ⟨⟨i, b⟩, hmem⟩ := nonempty C hc
    apply List.any_eq_true.mpr; refine ⟨i, all i, ?_⟩
    cases b <;> simp [hmem]
  rwa [List.countP_eq_length.mpr every] at g

/-- **Literal membership tests in the immediate-vote sweep.**
At each variable, the two vote counts and the removal pass each inspect every surviving clause
once. Count one literal membership test per such inspection; no charge is assigned here to the
internal representation of a clause or to assignment lookup.

Source: Arora and Barak, 8 January 2007 draft, Example 18.6, p. 355,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes a polynomial-time
greedy scan; this counter specifies the work of the three passes used here. -/
def inspections (F : Formula n) : List (Fin n) → ℕ
  | [] => 0
  | i :: is => 3 * F.length + inspections (rest F i (pick F i)) is

/-- **The immediate-vote scans take at most three clause inspections per variable and clause.**
On a list of $m$ clauses and a scan of $k$ variables the three passes make at most $3km$ literal
membership tests. This bound holds also with empty clauses, repeated clauses, or repeated scan
indices; it counts list inspections, not bit operations.

Source: Arora and Barak, 8 January 2007 draft, Example 18.6, p. 355,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The finite operation bound for the source's
polynomial-time construction follows from the shrinking list of clauses. -/
theorem inspections_le (F : Formula n) (is : List (Fin n)) :
    inspections F is ≤ 3 * is.length * F.length := by
  induction is generalizing F with
  | nil => simp [inspections]
  | cons i is ih =>
    let G := rest F i (pick F i)
    have hG : G.length ≤ F.length := List.length_filter_le ..
    have hb := (ih G).trans (Nat.mul_le_mul_left _ hG)
    change 3 * F.length + inspections G is ≤ _
    simp only [List.length_cons]; nlinarith

end Cslib.Algorithms.SAT.MaxSAT.ClauseVote
