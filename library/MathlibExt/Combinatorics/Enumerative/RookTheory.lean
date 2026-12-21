/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Logic.Equiv.Fintype

/-!
# Rook numbers and restricted positions

A partial placement is counted together with a permutation that extends it. Summing first over
permutations expands the hit polynomial; summing first over placements gives factorial weights.
-/

@[expose] public section

namespace RookTheory

open Finset Equiv Polynomial

variable {n : ℕ}
private abbrev Board (n : ℕ) := Finset (Fin n × Fin n)
private abbrev valid (T : Board n) :=
  (T.image Prod.fst).card = T.card ∧ (T.image Prod.snd).card = T.card
private abbrev placements (B : Board n) := B.powerset.filter valid
private abbrev hits (B : Board n) (σ : Perm (Fin n)) := B.filter fun p ↦ σ p.1 = p.2
private abbrev agrees (σ : Perm (Fin n)) (T : Board n) := ∀ p ∈ T, σ p.1 = p.2

/-- **Rook numbers on a board.** For a board $B$ in an $n$-by-$n$ square, $r_k(B)$ counts its
$k$-element subsets on which both coordinate projections are injective.

Source: R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed.,
[§2.3, p. 231](https://math.mit.edu/~rstan/ec/ec1.pdf#page=231). -/
def rookNumber (B : Finset (Fin n × Fin n)) (k : ℕ) : ℕ :=
  ((B.powerset.filter fun T ↦ (T.image Prod.fst).card = T.card ∧
    (T.image Prod.snd).card = T.card).filter fun T ↦ T.card = k).card

/-- **Permutation hit numbers.** For a board $B$ in an $n$-by-$n$ square, $N_j(B)$ counts the
permutations $w$ of the $n$ indices for which exactly $j$ cells $(i,w(i))$ belong to $B$.

Source: R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed.,
[§2.3, p. 231](https://math.mit.edu/~rstan/ec/ec1.pdf#page=231). -/
def hitNumber (B : Finset (Fin n × Fin n)) (j : ℕ) : ℕ :=
  (univ.filter fun σ : Perm (Fin n) ↦ (B.filter fun p ↦ σ p.1 = p.2).card = j).card

private lemma valid_of_agrees {T : Board n} {σ : Perm (Fin n)} (h : agrees σ T) : valid T := by
  constructor <;> apply card_image_of_injOn
  · intro a ha b hb hab
    exact Prod.ext hab ((h a ha).symm.trans ((congrArg σ hab).trans (h b hb)))
  · intro a ha b hb hab
    exact Prod.ext (σ.injective ((h a ha).trans (hab.trans (h b hb).symm))) hab

private lemma card_le_of_valid {T : Board n} (h : valid T) : T.card ≤ n := by
  rw [← h.1]
  simpa using (T.image Prod.fst).card_le_univ

-- Translate an extension by a fixed extension. The resulting permutations are precisely
-- the ones fixing every occupied row.
private lemma card_extensions {T : Board n} (h : valid T) :
    (univ.filter fun σ : Perm (Fin n) ↦ agrees σ T).card = (n - T.card).factorial := by
  obtain ⟨e, he⟩ := Perm.exists_extending_pair (fun p : T ↦ p.val.1) (fun p : T ↦ p.val.2)
    (Set.injOn_iff_injective.mp (card_image_iff.mp h.1))
    (Set.injOn_iff_injective.mp (card_image_iff.mp h.2))
  let rows := T.image Prod.fst
  calc
    _ = (permsOfFinset rowsᶜ).card := by
      apply card_equiv (Equiv.mulLeft e⁻¹)
      intro σ
      rw [mem_filter_univ, mem_perms_of_finset_iff]
      constructor
      · intro hσ x hx
        apply mem_compl.mpr
        rintro hmem
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hmem
        apply hx
        change e.symm (σ p.1) = p.1
        rw [hσ p hp, ← he ⟨p, hp⟩, e.symm_apply_apply]
      · intro hσ p hp
        have hm : p.1 ∈ rows := mem_image_of_mem _ hp
        have heq : e.symm (σ p.1) = p.1 := by
          by_contra hn
          exact mem_compl.mp (hσ (x := p.1) hn) hm
        exact (e.symm_apply_eq.mp heq).trans (he ⟨p, hp⟩)
    _ = _ := by rw [card_perms_of_finset, card_compl, Fintype.card_fin, h.1]

private lemma expand_hits (B : Board n) (σ : Perm (Fin n)) :
    (X : ℤ[X]) ^ (hits B σ).card =
      ∑ T ∈ placements B, if agrees σ T then (X - 1) ^ T.card else 0 := by
  classical
  rw [← sum_filter]
  have hs : (placements B).filter (agrees σ) = (hits B σ).powerset := by
    ext T
    simp only [placements, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hB, -⟩, hσ⟩ p hp
      exact mem_filter.mpr ⟨hB hp, hσ p hp⟩
    · intro ht
      have hσ : agrees σ T := fun p hp ↦ (mem_filter.mp (ht hp)).2
      exact ⟨⟨ht.trans (filter_subset _ _), valid_of_agrees hσ⟩, hσ⟩
  rw [hs]
  simpa using (prod_add_one (f := fun _ : Fin n × Fin n ↦ (X : ℤ[X]) - 1) (hits B σ))

/-- **Hit polynomial in terms of rook numbers.** Let $B$ be any subset of an $n$-by-$n$ board.
Write $N_j$ for the number of permutations hitting $B$ in exactly $j$ positions and $r_k$ for
the number of $k$-cell subsets of $B$ with distinct rows and distinct columns. Then
$\sum_{j=0}^n N_j X^j=\sum_{k=0}^n r_k (n-k)! (X-1)^k$ as polynomials over the integers.

Source: R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed.,
[Theorem 2.3.1, (2.22), p. 231](https://math.mit.edu/~rstan/ec/ec1.pdf#page=231). -/
theorem hitPolynomial_eq_sum_rookNumber (B : Finset (Fin n × Fin n)) :
    ∑ j ∈ range (n + 1), (hitNumber B j : ℤ[X]) * X ^ j =
      ∑ k ∈ range (n + 1), (rookNumber B k : ℤ[X]) * ((n - k).factorial : ℤ[X]) * (X - 1) ^ k := by
  classical
  have hhit (σ : Perm (Fin n)) : (hits B σ).card ∈ range (n + 1) := by
    apply mem_range_succ_iff.mpr
    exact card_le_of_valid (valid_of_agrees (σ := σ) fun p hp ↦ (mem_filter.mp hp).2)
  have hlen : ∀ T ∈ placements B, T.card ∈ range (n + 1) := fun _ h ↦
    mem_range_succ_iff.mpr (card_le_of_valid (mem_filter.mp h).2)
  calc
    _ = ∑ σ : Perm (Fin n), (X : ℤ[X]) ^ (hits B σ).card := by
      simpa only [sum_const, nsmul_eq_mul, hitNumber] using
        sum_fiberwise_of_maps_to' (s := univ) (fun σ _ ↦ hhit σ) (fun j ↦ (X : ℤ[X]) ^ j)
    _ = ∑ T ∈ placements B, ∑ σ : Perm (Fin n),
        if agrees σ T then (X - 1) ^ T.card else 0 := by
      simp_rw [expand_hits B]; rw [sum_comm]
    _ = ∑ T ∈ placements B, ((n - T.card).factorial : ℤ[X]) * (X - 1) ^ T.card := by
      refine sum_congr rfl fun T hT ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, card_extensions (mem_filter.mp hT).2]
    _ = _ := by
      let w (k : ℕ) : ℤ[X] := ((n - k).factorial : ℤ[X]) * (X - 1) ^ k
      change (∑ T ∈ placements B, w T.card) = _
      rw [← sum_fiberwise_of_maps_to' hlen w]
      apply sum_congr rfl
      intro k _
      rw [sum_const, nsmul_eq_mul, mul_assoc]
      rfl

/-- **Permutations avoiding a board.** Let $B$ be a board on $n$ rows and $n$ columns, and let
$r_k$ count the placements of $k$ rooks on $B$ with no repeated row or column. The number $N_0$
of permutations $w$ with $(i,w(i))\notin B$ for every $i$ satisfies
$N_0=\sum_{k=0}^n(-1)^k r_k (n-k)!$.

Source: R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed.,
[Theorem 2.3.1, (2.23), p. 231](https://math.mit.edu/~rstan/ec/ec1.pdf#page=231). -/
theorem hitNumber_zero_eq_sum (B : Finset (Fin n × Fin n)) :
    (hitNumber B 0 : ℤ) =
      ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * rookNumber B k * (n - k).factorial := by
  have h := congrArg (Polynomial.eval (0 : ℤ)) (hitPolynomial_eq_sum_rookNumber B)
  simpa [Polynomial.eval_finsetSum, zero_pow_eq, mul_ite, mul_comm, mul_left_comm, mul_assoc]
    using h

end RookTheory
