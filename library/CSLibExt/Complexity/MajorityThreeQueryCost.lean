/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.Certificate
public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace StatMech.OSSS.DecisionTree

open Finset
open scoped BigOperators

open Convexity

/-- **Queries on a given input.** The cost of a deterministic decision tree on one input is the
number of internal nodes visited before reaching its output. A repeated query counts again.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 3.13, p. 73, and §8.6, Definitions 8.61–8.62 and Example 8.64,
pp. 230–231. The source's decision trees never query a coordinate twice on a root-to-leaf path;
this definition also accepts trees that do, and counts each repeated query again. -/
def queriesOn {E : Type*} : DecisionTree E → (E → Bool) → ℕ
  | .leaf _, _ => 0
  | .node i t f, x => 1 + if x i then t.queriesOn x else f.queriesOn x

private abbrev Word := Fin 3 → Bool
private def maj (x : Word) := (x 0 && x 1) || (x 1 && x 2) || (x 2 && x 0)
private def mixed : Finset Word := univ.filter fun x => x ≠ (fun _ => false) ∧ x ≠ (fun _ => true)

private def potential : ℕ → Finset Word → ℕ
  | 0, _ => 0
  | j+1, A => if (∃ x ∈ A, maj x = true) ∧ (∃ x ∈ A, maj x = false) then
      A.card + univ.inf' univ_nonempty (fun i : Fin 3 => potential j (A.filter (fun x => x i)) +
        potential j (A.filter (fun x => !(x i)))) else 0

private theorem lower (j : ℕ) (A : Finset Word) (T : DecisionTree (Fin 3))
    (correct : ∀ x ∈ A, T.eval x = maj x) : potential j A ≤ ∑ x ∈ A, T.queriesOn x := by
  induction j generalizing A T with
  | zero => simp [potential]
  | succ j ih =>
    rw [potential]; split_ifs with h
    · cases T with
      | leaf b =>
        obtain ⟨⟨u, hu, U⟩, v, hv, V⟩ := h
        have e := (correct u hu).symm.trans (correct v hv)
        rw [U, V] at e; contradiction
      | node i t f =>
        let yes := A.filter fun x => x i = true
        let no := A.filter fun x => !(x i)
        have h₁ : potential j yes ≤ ∑ x ∈ yes, t.queriesOn x := ih yes t fun x hx => by
          simpa [eval, (mem_filter.mp hx).2] using correct x (mem_filter.mp hx).1
        have h₂ : potential j no ≤ ∑ x ∈ no, f.queriesOn x := ih no f fun x hx => by
          have e : x i = false := by simpa using (mem_filter.mp hx).2
          simpa [eval, e] using correct x (mem_filter.mp hx).1
        have choice := inf'_le (f := fun i : Fin 3 => potential j (A.filter (fun x => x i)) +
          potential j (A.filter (fun x => !(x i)))) (mem_univ i)
        simp only [queriesOn, sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_ite]
        change _ ≤ A.card + ((∑ x ∈ yes, t.queriesOn x) + ∑ x ∈ _, f.queriesOn x)
        have eq : A.filter (fun x => ¬ x i = true) = no := by ext; simp [no]
        rw [eq]; exact Nat.add_le_add_left (choice.trans (Nat.add_le_add h₁ h₂)) _
    · exact Nat.zero_le _

private def cyclic (i : Fin 3) : DecisionTree (Fin 3) :=
  let last := node (i+2) (leaf true) (leaf false)
  node i (node (i+1) (leaf true) last) (node (i+1) last (leaf false))

/-- **Query costs of majority on three bits.** There are three exact deterministic trees whose
uniform mixture has worst-input expected cost $8/3$. Each has mean cost $5/2$ under uniform
inputs. Every exact deterministic tree uses at least $20$ queries in total over the eight inputs.
For every finitely supported distribution on exact deterministic trees, some input has expected
cost at least $8/3$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §8.6, Definitions 8.61–8.62 and Example 8.64, pp. 230–231. The example
states both optimal costs for trees without repeated queries on a path (Definition 3.13); the
trees here may query a coordinate more than once. -/
theorem majority_three_query_costs :
    let f := fun x : Fin 3 → Bool => (x 0 && x 1) || (x 1 && x 2) || (x 2 && x 0)
    (∃ t : Fin 3 → DecisionTree (Fin 3), (∀ i x, (t i).eval x = f x) ∧
      (∀ x, ∑ i, (t i).queriesOn x ≤ 8) ∧ ∀ i, ∑ x, (t i).queriesOn x = 20) ∧
    (∀ t : DecisionTree (Fin 3), (∀ x, t.eval x = f x) → 20 ≤ ∑ x, t.queriesOn x) ∧
    ∀ P : StdSimplex ℝ (DecisionTree (Fin 3)), (∀ t ∈ P.weights.support, ∀ x, t.eval x = f x) →
      ∃ x, 8/3 ≤ P.weights.sum (fun t w => w * t.queriesOn x) := by
  intro f
  refine ⟨⟨cyclic, by decide, by decide, by decide⟩, fun t ht => ?_, fun P hp => ?_⟩
  · exact (show 20 ≤ potential 3 univ by decide).trans (lower 3 univ t (fun x _ => ht x))
  · have hard (t) (ht : t ∈ P.weights.support) : 16 ≤ ∑ x ∈ mixed, t.queriesOn x :=
      (show 16 ≤ potential 3 mixed by decide).trans (lower 3 mixed t (fun x _ => hp t ht x))
    have total : (16:ℝ) ≤ ∑ x ∈ mixed, P.weights.sum (fun t w => w * t.queriesOn x) := by
      simp only [Finsupp.sum, sum_comm (s := mixed), ← mul_sum]
      have one : ∑ t ∈ P.weights.support, P.weights t = 1 := P.total
      calc (16 : ℝ) = ∑ t ∈ P.weights.support, P.weights t * 16 := by rw [← sum_mul, one, one_mul]
        _ ≤ _ := sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (by exact_mod_cast hard t ht)
          (P.weights_nonneg _)
    by_contra! none
    have lt := sum_lt_sum_of_nonempty (show mixed.Nonempty by decide) fun x _ => none x
    rw [sum_const, show mixed.card = 6 by decide] at lt
    norm_num at lt; linarith

end StatMech.OSSS.DecisionTree
