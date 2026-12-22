/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# One sequence of edge labels for a whole family of walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53, and Example 3.8, p. 54; the book fixes coins for universal
traversal on connected regular multigraphs; here the hitting horizon is a hypothesis. -/

@[expose] public section
namespace Complexity.UniversalWalkLabels

open Finset
variable {V L G : Type*}

/-- **Visit along a labeled walk.** Given a neighbor function, a starting vertex, a target,
and a finite sequence of labels, count a visit either at the starting point or after any
prefix of steps. Repeated or parallel edges require no special treatment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Example 3.8, p. 54; requires every vertex to be visited from each start; here a visit
includes the initial vertex or the endpoint of any prefix of a label sequence. -/
def Visits (step : V → L → V) (y : V) (x : V) : List L → Prop
  | [] => x = y
  | a :: as => x = y ∨ Visits step y (step x a) as

private lemma visits_append (s : V → L → V) (x y : V) (u v : List L) :
    Visits s y x (u ++ v) ↔ Visits s y x u ∨ Visits s y (u.foldl s x) v := by
  induction u generalizing x with
  | nil => simp only [List.nil_append, Visits, List.foldl_nil]; constructor
           · exact Or.inr
           · rintro (rfl | h)
             · cases v <;> simp [Visits]
             · exact h
  | cons a u ih => simp only [List.cons_append, Visits, List.foldl_cons, ih, or_assoc]

/-- **Consecutive walks encoded by blocks.** For $k$ blocks of $t$ labels each, flatten the
array in chronological order into one word. The next block starts at the preceding endpoint;
the path is not reset between blocks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Example 3.8, p. 54; amplifies by lengthening the walk; the block flattening defined here
resumes each block at the preceding endpoint. -/
def word {k t : ℕ} (b : Fin k → Fin t → L) : List L := (List.ofFn b).flatMap List.ofFn

private lemma cons_word {k t : ℕ} (w : Fin t → L) (b : Fin k → Fin t → L) :
    word (Fin.cons w b) = List.ofFn w ++ word b := by simp [word, List.ofFn_succ]

open Classical in
/-- **Geometric count for missed visits.** Suppose that from every starting vertex, at most
$B$ of the length-$t$ label blocks miss a fixed target. Then from any start at most $B^k$
ordered $k$-block sequences miss it throughout. The bound counts uniform label strings,
not independent events of missing the target on adjacent blocks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Corollary 2.52, p. 38; §3.2, Example 3.8, p. 54; the book amplifies hitting by
consecutive walks. Here ≤B missed blocks from every start implies ≤Bᵏ missed k-block sequences.
-/
theorem miss_count [Fintype L] (s : V → L → V) (y : V) {t B : ℕ}
    (h : ∀ x, (univ.filter fun w : Fin t → L ↦ ¬ Visits s y x (List.ofFn w)).card ≤ B)
    (k : ℕ) (x : V) :
    (univ.filter fun b : Fin k → Fin t → L ↦ ¬ Visits s y x (word b)).card ≤ B^k := by
  classical
  induction k generalizing x with
  | zero => exact (card_le_univ _).trans (by simp)
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) ↦ Fin t → L)
    have count : (univ.filter fun b : Fin (k+1) → Fin t → L ↦ ¬ Visits s y x (word b)).card =
        ∑ w : Fin t → L, if Visits s y x (List.ofFn w) then 0 else
          (univ.filter fun b : Fin k → Fin t → L ↦
            ¬ Visits s y ((List.ofFn w).foldl s x) (word b)).card := by
      simp only [card_filter]; rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      apply sum_congr rfl; intro w _; by_cases hw : Visits s y x (List.ofFn w) <;>
        simp [e, Fin.consEquiv_apply, cons_word, visits_append,hw]
    rw [count]; calc
      _ ≤ ∑ w : Fin t → L, if ¬ Visits s y x (List.ofFn w) then B^k else 0 := by
        apply sum_le_sum; intro w _; by_cases hw : Visits s y x (List.ofFn w) <;> simp [hw, ih]
      _ = (univ.filter fun w : Fin t → L ↦ ¬ Visits s y x (List.ofFn w)).card * B^k := by
        rw [← sum_filter]; simp
      _ ≤ B^(k+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (h x)

open Classical in
/-- **A common traversal word for a finite family.** Let $g$ range over $F$ neighbor maps on
$N$ vertices with $D$ labels. From any start in any map, suppose at most $B$ of the $D^t$
blocks miss any prescribed target. If $FN^2 B^k < (D^t)^k$, there exists one word of length
$kt$ that visits every vertex from every start in every map. It uses the same labels in all
walks. The statement does not assume that the miss events for different maps are independent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53, and Example 3.8, p. 54; the book fixes coins by a union bound;
here FN²Bᵏ<(Dᵗ)ᵏ gives one traversal word for F eligible maps. -/
theorem universal [Fintype G] [Fintype V] [Fintype L] (step : G → V → L → V) {t B k : ℕ}
    (h : ∀ g x y, (univ.filter fun w : Fin t → L ↦ ¬ Visits (step g) y x (List.ofFn w)).card ≤ B)
    (hc : Fintype.card G * Fintype.card V ^ 2 * B^k < (Fintype.card L ^ t)^k) :
    ∃ w : List L, w.length = k*t ∧ ∀ g x y, Visits (step g) y x w := by
  classical
  let bad (a : G × V × V) := univ.filter fun b : Fin k → Fin t → L ↦
    ¬ Visits (step a.1) a.2.2 a.2.1 (word b)
  have H : (univ.biUnion bad).card < Fintype.card (Fin k → Fin t → L) := calc
    _ ≤ ∑ a, (bad a).card := card_biUnion_le
    _ ≤ ∑ _ : G × V × V, B^k := sum_le_sum fun a _ ↦ miss_count _ _ (fun x ↦ h a.1 x a.2.2) k _
    _ < _ := by simpa [sq,mul_assoc] using hc
  have ex : ∃ b, b ∉ univ.biUnion bad := by
    by_contra! hh
    have hu : univ.biUnion bad = univ := eq_univ_of_forall hh
    simp [hu] at H
  obtain ⟨b,hb⟩ := ex
  refine ⟨word b, ?_, ?_⟩
  · simp [word, List.length_flatMap, Function.comp_def, List.ofFn_const, Nat.mul_comm]
  · intro g x y; by_contra hm
    exact hb (mem_biUnion.mpr ⟨(g,x,y),mem_univ _,mem_filter.mpr ⟨mem_univ _,hm⟩⟩)


open Classical in
/-- **Universal traversal for every eligible table on the same vertex and label sets.**
Let $N$ be the vertex count and $D>0$ the label count. Consider any finite family of neighbor
tables on these sets. For each table, start and target, assume at most half the $D^t$
length-$t$ blocks miss the target. Put $k=(ND+2)\lceil\log_2 N\rceil+1$. Some common word
of length $kt$ visits every vertex from every start in all the tables. Polynomial traversal
length follows if the supplied single-pair hitting horizon is polynomial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Example 3.8, p. 54; gives polynomial length for connected regular undirected multigraphs.
Here a half-miss bound at t and a count of all tables give length t((ND+2)⌈log₂N⌉+1). -/
theorem table_family [Fintype V] [Fintype L] [Nonempty L] (F : Finset (V → L → V)) (t : ℕ)
    (h : ∀ s ∈ F, ∀ x y, 2 * (univ.filter fun w : Fin t → L ↦ ¬ Visits s y x (List.ofFn w)).card ≤
      Fintype.card L ^ t) :
    let N := Fintype.card V
    let D := Fintype.card L
    let k := (N*D+2) * Nat.clog 2 N + 1
    ∃ w : List L, w.length = k*t ∧ ∀ s ∈ F, ∀ x y, Visits s y x w := by
  classical
  intro N D k
  let B := D^t / 2
  have hcount : F.card ≤ N^(N*D) := by
    rw [Nat.mul_comm N D, pow_mul]; simpa [N,D] using card_le_univ F
  have hc : F.card * N^2 < 2^k := calc
    _ ≤ N^(N*D+2) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hcount
    _ ≤ (2^(Nat.clog 2 N))^(N*D+2) := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ < 2^k := by
      rw [← pow_mul, Nat.mul_comm]; apply Nat.pow_lt_pow_right (by decide : 1 < 2)
      exact Nat.lt_succ_self _
  obtain ⟨w,hw,hw'⟩ := universal (fun s : F ↦ s.val) (t := t) (k := k) (B := B)
    (fun s x y ↦ (Nat.le_div_iff_mul_le (by decide)).mpr
      (by simpa [Nat.mul_comm] using h s s.property x y))
    (by
      change Fintype.card F * N^2 * B^k < (D^t)^k
      rw [Fintype.card_coe]; by_cases hz : B^k = 0
      · rw [hz,mul_zero]; apply pow_pos; apply pow_pos; exact Fintype.card_pos
      · apply (Nat.mul_lt_mul_of_pos_right hc (Nat.pos_of_ne_zero hz)).trans_le
        rw [← mul_pow]; apply Nat.pow_le_pow_left
        exact Nat.mul_div_le (D^t) 2)
  exact ⟨w,hw,fun s hs ↦ hw' ⟨s,hs⟩⟩

end Complexity.UniversalWalkLabels
