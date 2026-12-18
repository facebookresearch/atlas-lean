/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Random copies separate set incidences

Lift each occurrence of an element in an indexed family of sets to one of $q$ copies of that
element. Set sizes are unchanged. Over all choices of labels, each shared occurrence of an
element in two distinct sets survives in the intersection with frequency exactly $1/q$.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
joint draft, Claim 18.34, pp. 376–377, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This formalizes the random-copy construction in the proof, not the second-moment union bound.
-/

public section

namespace Combinatorics.IncidenceCopies

open Finset

variable {I U : Type*} [DecidableEq U] {q : ℕ}

/-- **Lift a set by assigning a copy label to each incidence.**
Given an indexed family $A$, replace each $u\in A_i$ by $(u,c(i,u))$ in the universe with $q$
copies. Different sets can select different copies of the same element. Labels on nonmembers
have no effect. The construction is deterministic once the labels are given.

Source: Arora and Barak, 8 January 2007 draft, proof of Claim 18.34, p. 377,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source takes $q=2C$; the same lift
is defined here for any label type of the form $\mathrm{Fin}(q)$. -/
@[expose] def lift (A : I → Finset U) (c : I × U → Fin q) (i : I) : Finset (U × Fin q) :=
  (A i).image (fun u ↦ (u, c (i,u)))

/-- **Which intersections survive the copy lift.**
Each lifted set has its original size. For any two indices the size of the lifted intersection
is exactly the number of elements in the old intersection on which the two labels agree. The
identity is pointwise, even for equal sets with distinct indices or for an empty set.

Source: Arora and Barak, 8 January 2007 draft, proof of Claim 18.34, p. 377,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This identifies the indicator of the two
copies coinciding used in the source's expectation calculation. -/
theorem intersection_count (A : I → Finset U) (c : I × U → Fin q) (i j : I) :
    (lift A c i).card = (A i).card ∧ ((lift A c i) ∩ (lift A c j)).card =
      ((A i ∩ A j).filter (fun u ↦ c (i,u) = c (j,u))).card := by
  let f (u : U) := (u, c (i,u))
  have inj : Function.Injective f := fun _ _ h ↦ congrArg Prod.fst h
  refine ⟨card_image_of_injective _ inj, ?_⟩
  have h : lift A c i ∩ lift A c j =
      (((A i ∩ A j).filter (fun u ↦ c (i,u) = c (j,u))).image f) := by
    ext ⟨u,b⟩; simp [lift, f]; aesop
  rw [h, card_image_of_injective _ inj]

private theorem agree_labels {T : Type*} [Fintype T] [DecidableEq T] (x y : T) (h : y ≠ x) :
    q * (univ.filter (fun c : T → Fin q ↦ c x = c y)).card = Fintype.card (T → Fin q) := by
  classical
  let E := Equiv.funSplitAt x (Fin q)
  let rest := {u : T // u ≠ x} → Fin q
  let test (s : Fin q × rest) : ℕ := if s.1 = s.2 ⟨y,h⟩ then 1 else 0
  have hcard : (univ.filter (fun c : T → Fin q ↦ c x = c y)).card = Fintype.card rest := by
    rw [card_filter]; change (∑ c, test (E c)) = _
    rw [Equiv.sum_comp E test, Fintype.sum_prod_type, sum_comm]
    simp [test, rest]
  rw [hcard, Fintype.card_congr E, Fintype.card_prod, Fintype.card_fin]

/-- **Exact average loss of pairwise overlap under independent copy labels.**
For finite index and element types and $q>0$, choose a uniform copy table.
For any collection of ordered pairs of distinct indices the expected total lifted intersection
size equals the original total divided by $q$. Both sides below are multiplied by the number
of tables and by $q$, so only natural counts occur. This count identity also holds for $q=0$.

Source: Arora and Barak, 8 January 2007 draft, proof of Claim 18.34, p. 377,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the displayed expectation for
independent choices of copies. Pairs are supplied explicitly so no index ordering is required. -/
theorem mean_overlap [Fintype I] [DecidableEq I] [Fintype U] (A : I → Finset U)
    (pairs : Finset (I × I)) (diff : ∀ p ∈ pairs, p.1 ≠ p.2) (q : ℕ) :
    q * (∑ c : I × U → Fin q, ∑ p ∈ pairs, (lift A c p.1 ∩ lift A c p.2).card) =
      Fintype.card (I × U → Fin q) * (∑ p ∈ pairs, (A p.1 ∩ A p.2).card) := by
  classical
  rw [sum_comm, mul_sum, mul_sum]; apply sum_congr rfl; intro p hp
  simp_rw [(intersection_count A _ p.1 p.2).2, card_filter]
  rw [sum_comm, mul_sum, card_eq_sum_ones (A p.1 ∩ A p.2), mul_sum]
  apply sum_congr rfl; intro u _
  have hn : (p.2,u) ≠ (p.1,u) := fun h ↦ diff p hp (congrArg Prod.fst h).symm
  simpa only [card_filter, mul_one] using agree_labels (q := q) (p.1,u) (p.2,u) hn

/-- **An overlap-thinning copy table exists.**
If total pair overlap is at most $C$ times the total number of incidences, with $C\ge1$, one can
label each incidence by one of $2C$ copies so that twice the remaining pair overlap is at most
the total incidence count. All set sizes remain unchanged, without any independence assumption
on the original family. The conclusion is about an actual choice of copies, not just its mean.

Source: Arora and Barak, 8 January 2007 draft, proof of Claim 18.34, p. 377,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the source's averaging step on
the new sets before projecting their union back to the original universe. -/
theorem exists_thinning [Fintype I] [Finite U] (A : I → Finset U)
    (pairs : Finset (I × I)) (diff : ∀ p ∈ pairs, p.1 ≠ p.2) (C : ℕ) (hC : 0 < C)
    (budget : (∑ p ∈ pairs, (A p.1 ∩ A p.2).card) ≤ C * ∑ i, (A i).card) :
    ∃ c : I × U → Fin (2 * C), (∀ i, (lift A c i).card = (A i).card) ∧
      2 * (∑ p ∈ pairs, (lift A c p.1 ∩ lift A c p.2).card) ≤ ∑ i, (A i).card := by
  classical
  let _ := Fintype.ofFinite U
  let _ : Nonempty (Fin (2 * C)) := ⟨⟨0, by omega⟩⟩
  let T := I × U → Fin (2 * C)
  let score (c : T) := ∑ p ∈ pairs, (lift A c p.1 ∩ lift A c p.2).card
  have hmean := mean_overlap A pairs diff (2 * C)
  change 2 * C * (∑ c, score c) = _ at hmean
  have hbound := Nat.mul_le_mul_left (Fintype.card T) budget
  have hsum : (∑ c : T, 2 * score c) ≤ ∑ _c : T, (∑ i, (A i).card) := by
    rw [← mul_sum, sum_const, card_univ, Nat.nsmul_eq_mul]
    apply Nat.le_of_mul_le_mul_left _ hC
    calc
      _ = Fintype.card T * ∑ p ∈ pairs, (A p.1 ∩ A p.2).card := by
        change C * (2 * ∑ c, score c) = _; rw [← hmean]; ring
      _ ≤ _ := by convert hbound using 1; ring
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨c, fun i ↦ (intersection_count A c i i).1, hc⟩

end Combinatorics.IncidenceCopies
