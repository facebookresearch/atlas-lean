/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.SymmDiff

/-!
# Error reduction with noisy parity observations

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §18.2, Algorithm 18.2.1 and Lemma 18.2.1, pp. 374–375. The book
analyzes majority flipping for its binary error-reduction code family. Here the parity
observations may be noisy and the deterministic bounds are given under explicit incidence and
unique-neighbor hypotheses.
-/

public section

namespace Cslib.CodingTheory.NoisyParity

open Finset

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- **Binary parity labels.** For finite data and check sets, `N i` lists the checks using
data coordinate $i$. For a binary data word $x$, each check records its participating-bit sum.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §18.2, Algorithm 18.2.1 and Lemma 18.2.1, pp. 374–375 (parity
labels). -/
@[expose] def parity (N : I → Finset J) (x : I → ZMod 2) (j : J) : ZMod 2 :=
  ∑ i, if j ∈ N i then x i else 0

private abbrev diff {A : Type*} [Fintype A] (x y : A → ZMod 2) := univ.filter fun i ↦ x i ≠ y i

/-- **Unsatisfied checks.** With finite index sets, incidence lists `N`, tentative data $x$,
and fixed observed check bits $z$, these are the checks whose recomputed labels differ from $z$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §18.2, Algorithm 18.2.1, p. 374. -/
@[expose] def unsatisfied (N : I → Finset J) (z : J → ZMod 2) (x : I → ZMod 2) : Finset J :=
  univ.filter fun j ↦ parity N x j ≠ z j

/-- **Majority violation.** For the finite incidence family `N` and observed checks $z$, bit
$i$ can be flipped at $x$ exactly when more than half of its incident checks disagree.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §18.2, Algorithm 18.2.1, p. 374. -/
@[expose] def CanFlip (N : I → Finset J) (z : J → ZMod 2) (x : I → ZMod 2) (i : I) : Prop :=
  (N i).card < 2 * (N i ∩ unsatisfied N z x).card

omit [Fintype J] in
private theorem toggle_parity (N : I → Finset J) (x : I → ZMod 2) (i : I) (j : J) :
    parity N (x + Pi.single i 1) j = parity N x j + (if j ∈ N i then 1 else 0) := by
  have h (k : I) : (if j ∈ N k then (x + Pi.single i 1 : I → ZMod 2) k else 0) =
      (if j ∈ N k then x k else 0) + (if k = i then (if j ∈ N i then 1 else 0) else 0) := by
    by_cases hki : k = i <;> by_cases hj : j ∈ N k <;> simp_all [Pi.add_apply]
  simp only [parity, h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

private theorem decrease (N : I → Finset J) (z : J → ZMod 2) (x : I → ZMod 2) (i : I)
    (hi : CanFlip N z x i) :
    (unsatisfied N z (x + Pi.single i 1)).card < (unsatisfied N z x).card := by
  let T := unsatisfied N z x
  let U := N i
  have he : unsatisfied N z (x + Pi.single i 1) = (T \ U) ∪ (U \ T) := by
    have bit : ∀ a b : ZMod 2, a + 1 ≠ b ↔ a = b := by decide
    ext j
    by_cases hj : j ∈ U <;> simp [T, unsatisfied, toggle_parity, U, hj, bit] at *
  have hcard := card_union_le (T \ U) (U \ T)
  rw [he]
  change (T \ U ∪ U \ T).card < T.card
  have h₁ := card_sdiff_add_card_inter T U
  have h₂ := card_sdiff_add_card_inter U T
  rw [inter_comm T U] at h₁
  change U.card < 2 * (U ∩ T).card at hi
  omega

/-- **Complete GEN-FLIP execution.** With fixed received checks $z$ on the finite pools `N`,
a run from $x$ to $u$ records any succession of legal updates. Its last state admits no flip.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §18.2, Algorithm 18.2.1 and Lemma 18.2.1, pp. 374–375. The
algorithm iterates eligible flips until there is no strict majority violation. Here a complete
execution is represented as a relation allowing every legal choice of the next coordinate. -/
inductive Run (N : I → Finset J) (z : J → ZMod 2) : (I → ZMod 2) → (I → ZMod 2) → Prop
  | stop (x) (h : ∀ i, ¬ CanFlip N z x i) : Run N z x x
  | step (x u i) (h : CanFlip N z x i) (tail : Run N z (x + Pi.single i 1) u) : Run N z x u

/-- **Termination of majority flipping.** For any finite data and check sets and any incidence
family `N`, there is a complete execution from received data $x$ with fixed parity labels $z$.
The number of violated checks drops
at each permitted update, regardless of the choice among eligible coordinates.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §18.2, Algorithm 18.2.1 and Lemma 18.2.1, pp. 374–375. The proof
uses the decreasing number of violated parity checks for GEN-FLIP. Here termination and
existence of a complete execution are formalized for arbitrary finite incidence families
without a distance or expansion hypothesis. -/
theorem exists_run (N : I → Finset J) (z : J → ZMod 2) (x : I → ZMod 2) : ∃ u, Run N z x u := by
  by_cases h : ∃ i, CanFlip N z x i
  · obtain ⟨i,hi⟩ := h
    obtain ⟨u,hu⟩ := exists_run N z (x + Pi.single i 1)
    exact ⟨u,.step x u i hi hu⟩
  · exact ⟨x,.stop x (fun i hi ↦ h ⟨i,hi⟩)⟩
termination_by (unsatisfied N z x).card
decreasing_by exact decrease N z x i hi

private theorem run_bounds (N : I → Finset J) (z : J → ZMod 2) (truth : I → ZMod 2) {x u}
    (run : Run N z x u) : (∀ i, ¬ CanFlip N z u i) ∧
      (diff u truth).card ≤ (diff x truth).card + (unsatisfied N z x).card := by
  induction run with
  | stop x hs => exact ⟨hs,Nat.le_add_right ..⟩
  | step x u i h _ ih =>
    have ha : diff (x + Pi.single i 1) truth ⊆ insert i (diff x truth) := by
      intro k hk
      by_cases he : k = i
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert.mpr (Or.inr (by simpa [diff, Pi.add_apply, he] using hk))
    have hg := (card_le_card ha).trans (card_insert_le ..)
    have hd := decrease N z x i h
    exact ⟨ih.1, by have := ih.2; omega⟩

omit [Fintype J] [DecidableEq I] in
private theorem parity_sub (N : I → Finset J) (x y : I → ZMod 2) (j : J) :
    parity N x j - parity N y j = ∑ i ∈ (diff x y).filter (fun i ↦ j ∈ N i), (x i - y i) := by
  simp only [parity, diff, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hn : j ∈ N i <;> by_cases he : x i = y i <;> simp [hn, he]

omit [DecidableEq I] in
private theorem initial_bound (N : I → Finset J) {D : ℕ} (hD : ∀ i, (N i).card = D)
    (z : J → ZMod 2) (x truth : I → ZMod 2) :
    (unsatisfied N z x).card ≤ (diff x truth).card * D + hammingDist (parity N truth) z := by
  let S := diff x truth
  let bad := diff (parity N truth) z
  have sub : unsatisfied N z x ⊆ S.biUnion N ∪ bad := by
    intro j hj
    by_contra h
    have hn := (mem_filter.mp hj).2
    simp only [mem_union, not_or] at h
    have hz : parity N truth j = z j := by simpa [bad, diff] using h.2
    have hnil : S.filter (fun i ↦ j ∈ N i) = ∅ := filter_eq_empty_iff.mpr fun i hi hn ↦
      h.1 (mem_biUnion.mpr ⟨i, hi, hn⟩)
    have eqn := parity_sub N x truth j
    change _ = ∑ i ∈ S.filter (fun i ↦ j ∈ N i), _ at eqn
    rw [hnil,sum_empty,sub_eq_zero] at eqn
    exact hn (eqn.trans hz)
  calc _ ≤ _ := (card_le_card sub).trans (card_union_le _ _)
       _ ≤ _ := Nat.add_le_add_right (card_biUnion_le.trans (by simp [hD,S])) _

/-- **Noisy-check error reduction.** Take finite sets of data bits and binary parity checks, each
bit participating in exactly $D\ge8$ checks. Suppose every set $S$ of at most $K$ bit indices
has at least $3D|S|/4$ checks containing exactly one member of $S$. Let $a$ be the initial
data error count and $b$ the number of observed checks differing from the true parity labels.
If $a(D+1)+b\le K$, any run flipping bits with a strict majority of unsatisfied incident
checks until no such bit remains ends with $e$ incorrect data bits satisfying $De\le4b$ and
$2e\le b$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §18.2, Algorithm 18.2.1 and Lemma 18.2.1, pp. 374–375. The lemma
bounds residual errors by half the check errors for its code family; its proof derives 4b/D via
unique neighbors. Here D≥8, the 3D/4 unique-neighbor bound through size K and a(D+1)+b≤K
suffice for both estimates for every complete run. -/
theorem error_reduction (N : I → Finset J) {D K : ℕ} (hD : ∀ i, (N i).card = D) (h8 : 8 ≤ D)
    (hexp : ∀ S : Finset I, S.card ≤ K → 3 * D * S.card ≤ 4 *
      (univ.filter fun j : J ↦ (S.filter fun i ↦ j ∈ N i).card = 1).card)
    (truth x : I → ZMod 2) (z : J → ZMod 2) {u} (run : Run N z x u)
    (hbudget : hammingDist x truth * (D+1) + hammingDist (parity N truth) z ≤ K) :
    D * hammingDist u truth ≤ 4 * hammingDist (parity N truth) z ∧
      2 * hammingDist u truth ≤ hammingDist (parity N truth) z := by
  let S := diff u truth
  let T := unsatisfied N z u
  let bad := diff (parity N truth) z
  let U := univ.filter fun j : J ↦ (S.filter fun i ↦ j ∈ N i).card = 1
  obtain ⟨stop,hsize⟩ := run_bounds N z truth run
  have hinit := initial_bound N hD z x truth
  change (diff x truth).card * (D+1) + bad.card ≤ K at hbudget
  have hs : S.card ≤ K := by
    dsimp only [S]; change _ ≤ _ * D + bad.card at hinit
    rw [Nat.mul_add, Nat.mul_one] at hbudget; omega
  have hunique : 3 * D * S.card ≤ 4*U.card := hexp S hs
  have sub : U \ bad ⊆ S.biUnion (fun i ↦ N i ∩ T) := by
    intro j hj
    obtain ⟨i, hi⟩ := card_eq_one.mp (mem_filter.mp (mem_sdiff.mp hj).1).2
    have hmem : i ∈ S ∧ j ∈ N i :=
      mem_filter.mp (hi ▸ mem_singleton_self i : i ∈ S.filter (fun i ↦ j ∈ N i))
    have hsum := parity_sub N u truth j
    change _ = ∑ a ∈ S.filter (fun i ↦ j ∈ N i), _ at hsum
    rw [hi,sum_singleton] at hsum
    have hne := (mem_filter.mp hmem.1).2
    have hz : parity N truth j = z j := by simpa [bad,diff] using (mem_sdiff.mp hj).2
    have hu : parity N u j ≠ z j := fun h ↦
      (sub_ne_zero.mpr hne) (hsum.symm.trans (sub_eq_zero.mpr (h.trans hz.symm)))
    exact mem_biUnion.mpr ⟨i,hmem.1,mem_inter.mpr ⟨hmem.2,mem_filter.mpr ⟨mem_univ _,hu⟩⟩⟩
  have hone : (U \ bad).card ≤ ∑ i ∈ S, (N i ∩ T).card := (card_le_card sub).trans card_biUnion_le
  have hinc : 2 * (∑ i ∈ S, (N i ∩ T).card) ≤ D*S.card := by
    rw [mul_sum]
    calc _ ≤ ∑ _i ∈ S, D := sum_le_sum fun i _ ↦ (not_lt.mp (stop i)).trans_eq (hD i)
         _ = _ := by simp [mul_comm]
  have hb := card_sdiff_add_card_inter U bad
  have hbad := card_le_card (inter_subset_right (s₁ := U) (s₂ := bad))
  have h3 : 3 * D * S.card = 3 * (D*S.card) := Nat.mul_assoc ..
  have h4 : D*S.card ≤ 4*bad.card := by omega
  have h8' := Nat.mul_le_mul_right S.card h8
  exact ⟨h4, by change 2*S.card ≤ bad.card; omega⟩

/-- **Exact recovery with intact checks.** Take finite bit and check sets with every data bit in
$D\ge8$ parity checks. Suppose each set $S$ of at most $K$ data bits has at least $3D|S|/4$
checks touching it exactly once. If the observed checks are the true parity labels and $a$
initial data bits are wrong with $a(D+1)\le K$, every run that flips strict-majority
violations until none remain recovers the true data.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §18.2, Algorithm 18.2.1 and Lemma 18.2.1, pp. 374–375. For the
book’s code family the noisy-check estimate gives recovery when check errors vanish. Here that
consequence is proved for any finite incidence family satisfying the stated D, K and
unique-neighbor conditions. -/
theorem eq_of_clean_checks (N : I → Finset J) {D K : ℕ} (hD : ∀ i, (N i).card = D) (h8 : 8 ≤ D)
    (hexp : ∀ S : Finset I, S.card ≤ K → 3 * D * S.card ≤ 4 *
      (univ.filter fun j : J ↦ (S.filter fun i ↦ j ∈ N i).card = 1).card)
    (truth x : I → ZMod 2) {u} (run : Run N (parity N truth) x u)
    (hbudget : hammingDist x truth * (D+1) ≤ K) : u = truth := by
  have h := (error_reduction N hD h8 hexp truth x _ run (by simpa using hbudget)).2
  rw [hammingDist_self] at h
  exact hammingDist_eq_zero.mp (by omega)

end Cslib.CodingTheory.NoisyParity
