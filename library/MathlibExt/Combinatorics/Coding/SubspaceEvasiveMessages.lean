/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-!
# Restricting a code's message set to prune affine decoder lists

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.4, discussion before Theorem 17.4.1, pp. 364–365, uses subspace-evasive message restrictions
for explicit decoding; the finite nonconstructive choice of a restricted pool is proved here. -/

public section

namespace MathlibExt.Combinatorics.Coding.SubspaceEvasiveMessages

open Finset Module

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [DecidableEq V]

private def points (s : ℕ) (p : V × (Fin s → V)) : Finset V :=
  univ.image fun x : Fin s → F ↦ p.1 + ∑ i, x i • p.2 i

private theorem card_points (s : ℕ) (p : V × (Fin s → V)) :
    (points (F := F) s p).card ≤ Fintype.card F ^ s := by
  simpa [points] using card_image_le (s := univ) (f := fun x : Fin s → F ↦ p.1 + ∑ i, x i • p.2 i)

-- Pad a basis of the direction space with zero vectors. Thus one index type suffices for all
-- nonempty affine flats of dimension at most s, including points.
private theorem flat_cover [Finite V] (A : AffineSubspace F V) {s : ℕ}
    (hd : finrank F A.direction ≤ s) {a : V} (ha : a ∈ A) :
    ∃ p : V × (Fin s → V), ∀ x ∈ A, x ∈ points (F := F) s p := by
  classical
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hd
  let b := finBasis F A.direction
  let v := Fin.append (fun i ↦ ((b i : A.direction) : V)) (fun _ : Fin l ↦ (0 : V))
  refine ⟨(a, v), fun x hx ↦ ?_⟩
  let y : A.direction := ⟨x - a, A.vsub_mem_direction hx ha⟩
  refine mem_image.mpr ⟨Fin.append (fun i ↦ b.repr y i) (fun _ : Fin l ↦ (0 : F)), mem_univ _, ?_⟩
  simp only [v, Fin.sum_univ_add, Fin.append_left, Fin.append_right, zero_smul, sum_const_zero,
    add_zero]
  have h := congrArg (fun z : A.direction ↦ (z : V)) (b.sum_repr y)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  rw [h]
  exact add_sub_cancel a x

variable [Fintype V]

private def witnesses (M r : ℕ) (P : Finset V) : Finset (Finset V) :=
  (P.powersetCard r).biUnion fun W ↦ (univ.powersetCard M).filter (W ⊆ ·)

omit [AddCommGroup V] in
private theorem count_witnesses {M r : ℕ} (hr : r ≤ M) (P : Finset V) :
    (witnesses M r P).card ≤ P.card.choose r * (Fintype.card V - r).choose (M - r) := by
  apply card_biUnion_le.trans
  have h (W : Finset V) (hW : W ∈ P.powersetCard r) :
      ((univ.powersetCard M).filter (W ⊆ ·)).card = (Fintype.card V - r).choose (M - r) := by
    rw [card_filter_powersetCard_subset W univ M (subset_univ _) ((mem_powersetCard.mp hW).2 ▸ hr),
      (mem_powersetCard.mp hW).2, card_univ]
  simp [sum_congr rfl h, card_powersetCard]

/-- **A fixed-size pool for affine list pruning.** Let $V$ have $N$ elements over a finite field
of size $q$. Fix $r\ge1$ and $r\le M\le N$. If
$N^{s+1}\binom{q^s}{r}\binom Mr<\binom Nr$, there is one pool of exactly $M$ messages for
which every candidate list contained in an affine flat of dimension at most $s$ has fewer than
$r$ surviving messages. Taking the full flat as the candidate list gives the usual intersection
bound. The count allows repeated parametrizations of the same flat. No construction time or
list-decoding radius is asserted.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.4, discussion before Theorem 17.4.1, pp. 364–365, uses subspace-evasive message restrictions
for explicit decoding; the fixed-size sampling criterion involving binomial coefficients is
proved here. -/
theorem exists_pool_of_choose_lt (F V : Type*) [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Fintype V] [DecidableEq V] {s M r : ℕ} (hr : 0 < r) (hrM : r ≤ M)
    (hM : M ≤ Fintype.card V)
    (h : Fintype.card V ^ (s + 1) * (Fintype.card F ^ s).choose r * M.choose r <
      (Fintype.card V).choose r) :
    ∃ P : Finset V, P.card = M ∧ ∀ A : AffineSubspace F V, finrank F A.direction ≤ s →
      ∀ D : Finset V, (∀ x ∈ D, x ∈ A) → (P ∩ D).card < r := by
  classical
  let N := Fintype.card V
  let U := (univ : Finset (V × (Fin s → V))).biUnion fun p ↦ witnesses M r (points (F := F) s p)
  have hcount : U.card ≤ N ^ (s + 1) * (Fintype.card F ^ s).choose r * (N - r).choose (M - r) := by
    refine card_biUnion_le.trans ((sum_le_sum fun p _ ↦ (count_witnesses hrM _).trans
      (Nat.mul_le_mul_right _ (Nat.choose_le_choose r (card_points (F := F) s p)))).trans ?_)
    simp [N, pow_succ, mul_comm, mul_assoc]
  have hpos : 0 < (N - r).choose (M - r) := Nat.choose_pos (Nat.sub_le_sub_right hM r)
  have hlt : U.card < (univ.powersetCard M : Finset (Finset V)).card := by
    rw [card_powersetCard, card_univ]
    apply lt_of_le_of_lt hcount
    apply Nat.lt_of_mul_lt_mul_right (a := M.choose r)
    calc _ = (N ^ (s + 1) * (Fintype.card F ^ s).choose r * M.choose r) *
               (N - r).choose (M - r) := by ring
         _ < N.choose r * (N - r).choose (M - r) := Nat.mul_lt_mul_of_pos_right h hpos
         _ = _ := (Nat.choose_mul hrM).symm
  obtain ⟨P, hP, good⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨P, (mem_powersetCard.mp hP).2, fun A hd D hD ↦ ?_⟩
  by_contra! hlarge
  obtain ⟨W, hW, hc⟩ := exists_subset_card_eq hlarge
  obtain ⟨a, ha⟩ := card_pos.mp (hc.symm ▸ hr)
  obtain ⟨p, hp⟩ := flat_cover A hd (hD a (mem_inter.mp (hW ha)).2)
  apply good
  refine mem_biUnion.mpr ⟨p, mem_univ _, mem_biUnion.mpr ⟨W, mem_powersetCard.mpr ⟨?_, hc⟩,
    mem_filter.mpr ⟨hP, fun x hx ↦ (mem_inter.mp (hW hx)).1⟩⟩⟩
  exact fun x hx ↦ hp x (hD x (mem_inter.mp (hW hx)).2)

-- Without replacement, a fixed r-set is no more likely to survive than r independent points.
private theorem choose_cross {M N : ℕ} (hMN : M ≤ N) (r : ℕ) :
    M.choose r * N ^ r ≤ N.choose r * M ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases hMr : r ≤ M
    · have hNr := hMr.trans hMN
      have hdiff : (M - r) * N ≤ (N - r) * M := by
        zify [hMr, hNr]
        have hz : (M : ℤ) ≤ N := by exact_mod_cast hMN
        nlinarith [mul_nonneg (sub_nonneg.mpr hz) (Int.natCast_nonneg r)]
      apply Nat.le_of_mul_le_mul_right (c := r + 1) _ (Nat.succ_pos _)
      calc M.choose (r + 1) * N ^ (r + 1) * (r + 1) =
             (M.choose (r + 1) * (r + 1)) * (N ^ r * N) := by rw [pow_succ]; ring
           _ = (M.choose r * N ^ r) * ((M - r) * N) := by rw [Nat.choose_succ_right_eq]; ring
           _ ≤ (N.choose r * M ^ r) * ((N - r) * M) := Nat.mul_le_mul ih hdiff
           _ = (N.choose (r + 1) * (r + 1)) * (M ^ r * M) := by
             rw [Nat.choose_succ_right_eq]; ring
           _ = _ := by rw [pow_succ]; ring
    · simp [Nat.choose_eq_zero_of_lt (show M < r + 1 by omega)]

/-- **Dense message pools with bounded affine lists.**
Let $F$ be a finite field with $q$ elements and take messages in $F^k$. For natural numbers $e\le
k$ and $s$, put $j=\max\{k-e,0\}$. Suppose $1\le r\le q^j$ and $k(s+1)+sr<er$. Some pool of exactly
$q^j$ messages meets every finite candidate list inside an affine flat of dimension at most $s$ in
fewer than $r$ messages. The size loss in base-$q$ logarithmic units is $e$, and the pool need not
be linear.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.4, discussion before Theorem 17.4.1, pp. 364–365, uses subspace-evasive message restrictions
for explicit decoding; the explicit finite inequality ensuring a pool of the stated cardinality
is proved here, not an efficient construction. -/
theorem exists_dense_pool (F : Type*) [Field F] [Fintype F] [DecidableEq F] {k s e r : ℕ}
    (he : e ≤ k) (hr : 0 < r) (hrM : r ≤ Fintype.card F ^ (k - e))
    (h : k * (s + 1) + s * r < e * r) :
    ∃ P : Finset (Fin k → F), P.card = Fintype.card F ^ (k - e) ∧
      ∀ A : AffineSubspace F (Fin k → F), finrank F A.direction ≤ s →
      ∀ D : Finset (Fin k → F), (∀ x ∈ D, x ∈ A) → (P ∩ D).card < r := by
  let q := Fintype.card F
  let N := q ^ k
  let M := q ^ (k - e)
  have hq : 1 < q := Fintype.one_lt_card
  have hMN : M ≤ N := Nat.pow_le_pow_right (by omega) (Nat.sub_le ..)
  apply exists_pool_of_choose_lt F _ hr hrM (by simpa [M, N, q] using hMN)
  rw [Fintype.card_pi_const]
  let B := N ^ (s + 1) * (q ^ s).choose r
  change B * M.choose r < N.choose r
  have hexp : k * (s + 1) + s * r + (k - e) * r < k * r := by
    have hh := Nat.add_lt_add_right h ((k - e) * r)
    rwa [← Nat.add_mul, Nat.add_sub_of_le he] at hh
  have hpower : B * M ^ r < N ^ r := by
    calc _ ≤ N ^ (s + 1) * (q ^ s) ^ r * M ^ r := by
           exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_pow ..))
         _ = q ^ (k * (s + 1) + s * r + (k - e) * r) := by simp [N, M, pow_add, pow_mul]
         _ < N ^ r := by simpa [N, pow_mul] using Nat.pow_lt_pow_right hq hexp
  apply Nat.lt_of_mul_lt_mul_right (a := N ^ r)
  calc _ = B * (M.choose r * N ^ r) := by ring
       _ ≤ B * (N.choose r * M ^ r) := Nat.mul_le_mul_left _ (choose_cross hMN r)
       _ = N.choose r * (B * M ^ r) := by ring
       _ < _ := Nat.mul_lt_mul_of_pos_left hpower (Nat.choose_pos (hrM.trans hMN))

end MathlibExt.Combinatorics.Coding.SubspaceEvasiveMessages
