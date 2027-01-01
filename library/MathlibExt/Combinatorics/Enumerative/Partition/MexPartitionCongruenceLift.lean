/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Lifting partition congruences to mex partition functions

This file proves the Barman-Singh lift by removing the forced parts preceding a partition's
minimal excludant and then summing the resulting exact-mex fibers.
-/

@[expose] public section

namespace MetaMathlibExt

private theorem mex_exists_missing {N : ℕ} (c : ℕ → ℕ) (hc : StrictMono c)
    (p : Nat.Partition N) : ∃ j, c j ∉ p.parts := by
  refine ⟨N + 1, ?_⟩
  intro hmem
  have hle := Nat.Partition.le_of_mem_parts hmem
  have hself : N + 1 ≤ c (N + 1) := hc.le_apply
  omega

private noncomputable def mex_index {N : ℕ} (c : ℕ → ℕ) (hc : StrictMono c)
    (p : Nat.Partition N) : ℕ :=
  Nat.find (mex_exists_missing c hc p)

private theorem mex_index_not_mem {N : ℕ} (c : ℕ → ℕ) (hc : StrictMono c)
    (p : Nat.Partition N) : c (mex_index c hc p) ∉ p.parts := by
  exact Nat.find_spec (mex_exists_missing c hc p)

private theorem mex_index_mem_of_lt {N : ℕ} (c : ℕ → ℕ) (hc : StrictMono c)
    (p : Nat.Partition N) {i : ℕ} (hi : i < mex_index c hc p) : c i ∈ p.parts := by
  by_contra hmem
  unfold mex_index at hi
  exact (Nat.not_le_of_gt hi) (Nat.find_min' (mex_exists_missing c hc p) hmem)

private theorem mex_index_le {N : ℕ} (c : ℕ → ℕ) (hc : StrictMono c)
    (p : Nat.Partition N) : mex_index c hc p ≤ N + 1 := by
  apply Nat.find_min' (mex_exists_missing c hc p)
  intro hmem
  have hle := Nat.Partition.le_of_mem_parts hmem
  have hself : N + 1 ≤ c (N + 1) := hc.le_apply
  omega

private def mex_prefix (c : ℕ → ℕ) (j : ℕ) : Multiset ℕ :=
  (Finset.image c (Finset.range j)).val

private theorem mex_prefix_le_iff {N : ℕ} (c : ℕ → ℕ) (j : ℕ)
    (p : Nat.Partition N) :
    mex_prefix c j ≤ p.parts ↔ ∀ i < j, c i ∈ p.parts := by
  have hnodup : (mex_prefix c j).Nodup := (Finset.image c (Finset.range j)).nodup
  rw [Multiset.le_iff_subset hnodup]
  constructor
  · intro h i hi
    apply h
    simp only [mex_prefix, Finset.mem_val, Finset.mem_image, Finset.mem_range]
    exact ⟨i, hi, rfl⟩
  · intro h x hx
    simp only [mex_prefix, Finset.mem_val, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact h i hi

private theorem mex_prefix_pos (c : ℕ → ℕ) (hcpos : ∀ i, 0 < c i) (j : ℕ) :
    ∀ x ∈ mex_prefix c j, 0 < x := by
  intro x hx
  simp only [mex_prefix, Finset.mem_val, Finset.mem_image] at hx
  obtain ⟨i, -, rfl⟩ := hx
  exact hcpos i

private theorem mex_prefix_sum (c : ℕ → ℕ) (hc : Function.Injective c) (j : ℕ) :
    (mex_prefix c j).sum = ∑ i ∈ Finset.range j, c i := by
  rw [mex_prefix, Finset.sum_val]
  exact Finset.sum_image (Set.injOn_of_injective hc)

private theorem mex_prefix_succ_le_iff {N : ℕ} (c : ℕ → ℕ) (j : ℕ)
    (p : Nat.Partition N) :
    mex_prefix c (j + 1) ≤ p.parts ↔ mex_prefix c j ≤ p.parts ∧ c j ∈ p.parts := by
  rw [mex_prefix_le_iff, mex_prefix_le_iff]
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h j (by omega)⟩
  · rintro ⟨h, hj⟩ i hi
    by_cases hij : i < j
    · exact h i hij
    · have : i = j := by omega
      subst i
      exact hj

private theorem mex_index_eq_iff {N : ℕ} (c : ℕ → ℕ) (hc : StrictMono c)
    (p : Nat.Partition N) (j : ℕ) :
    mex_index c hc p = j ↔ mex_prefix c j ≤ p.parts ∧ c j ∉ p.parts := by
  constructor
  · intro h
    subst j
    refine ⟨(mex_prefix_le_iff c _ p).2 ?_, mex_index_not_mem c hc p⟩
    exact fun i hi => mex_index_mem_of_lt c hc p hi
  · rintro ⟨hprefix, hmissing⟩
    have hle : mex_index c hc p ≤ j := by
      unfold mex_index
      exact Nat.find_min' (mex_exists_missing c hc p) hmissing
    have hnot : ¬mex_index c hc p < j := by
      intro hlt
      exact (mex_index_not_mem c hc p) ((mex_prefix_le_iff c j p).1 hprefix _ hlt)
    exact Nat.le_antisymm hle (Nat.not_lt.mp hnot)

private def mex_remove_equiv {N : ℕ} (R : Multiset ℕ)
    (hpos : ∀ x ∈ R, 0 < x) (hsum : R.sum ≤ N) :
    {p : Nat.Partition N // R ≤ p.parts} ≃ Nat.Partition (N - R.sum) where
  toFun p :=
    ⟨p.1.parts - R,
      by
        intro x hi
        exact p.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi),
      by
        have hcancel := Multiset.sub_add_cancel p.2
        have hs := congrArg Multiset.sum hcancel
        rw [Multiset.sum_add, p.1.parts_sum] at hs
        omega⟩
  invFun q :=
    ⟨⟨q.parts + R,
      by
        intro x hx
        rw [Multiset.mem_add] at hx
        rcases hx with hx | hx
        · exact q.parts_pos hx
        · exact hpos x hx,
      by
        rw [Multiset.sum_add, q.parts_sum]
        omega⟩,
      Multiset.le_add_left R q.parts⟩
  left_inv p := by
    apply Subtype.ext
    apply Nat.Partition.ext
    exact Multiset.sub_add_cancel p.2
  right_inv q := by
    apply Nat.Partition.ext
    exact Multiset.add_sub_cancel_right

private theorem mex_required_card_dvd (m a b n T : ℕ) (hb : b < a)
    (hbase : ∀ q : ℕ, m ∣ Fintype.card (Nat.Partition (a * q + b)))
    (R : Multiset ℕ) (hpos : ∀ x ∈ R, 0 < x) (hsum : R.sum = a * T) :
    m ∣ (Finset.univ.filter fun p : Nat.Partition (a * n + b) => R ≤ p.parts).card := by
  classical
  by_cases hT : T ≤ n
  · have hmul : a * T ≤ a * n := Nat.mul_le_mul_left a hT
    have hRle : R.sum ≤ a * n + b := by
      rw [hsum]
      omega
    have hindex : a * n + b - R.sum = a * (n - T) + b := by
      rw [hsum, Nat.sub_add_comm hmul, ← Nat.mul_sub_left_distrib]
    have hcard :
        (Finset.univ.filter fun p : Nat.Partition (a * n + b) => R ≤ p.parts).card =
          Fintype.card (Nat.Partition (a * n + b - R.sum)) := by
      calc
        _ = Fintype.card {p : Nat.Partition (a * n + b) // R ≤ p.parts} :=
          (Fintype.card_subtype _).symm
        _ = _ := Fintype.card_congr (mex_remove_equiv R hpos hRle)
    rw [hcard, hindex]
    exact hbase (n - T)
  · have hnT : n < T := Nat.lt_of_not_ge hT
    have hNlt : a * n + b < R.sum := by
      calc
        a * n + b < a * n + a := Nat.add_lt_add_left hb _
        _ = a * (n + 1) := by ring
        _ ≤ a * T := Nat.mul_le_mul_left a (by omega)
        _ = R.sum := hsum.symm
    have hempty :
        (Finset.univ.filter fun p : Nat.Partition (a * n + b) => R ≤ p.parts) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      have hR := (Finset.mem_filter.mp hp).2
      have hcancel := Multiset.sub_add_cancel hR
      have hs := congrArg Multiset.sum hcancel
      rw [Multiset.sum_add, p.parts_sum] at hs
      omega
    simp [hempty]

private theorem mex_fiber_add_prefix_card {N : ℕ} (c : ℕ → ℕ)
    (hc : StrictMono c) (j : ℕ) :
    (Finset.univ.filter fun p : Nat.Partition N => mex_index c hc p = j).card +
        (Finset.univ.filter fun p : Nat.Partition N => mex_prefix c (j + 1) ≤ p.parts).card =
      (Finset.univ.filter fun p : Nat.Partition N => mex_prefix c j ≤ p.parts).card := by
  classical
  have hfiber :
      (Finset.univ.filter fun p : Nat.Partition N => mex_index c hc p = j) =
        (Finset.univ.filter fun p : Nat.Partition N => mex_prefix c j ≤ p.parts).filter
          fun p => c j ∉ p.parts := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mex_index_eq_iff c hc p j
  have hnext :
      (Finset.univ.filter fun p : Nat.Partition N => mex_prefix c (j + 1) ≤ p.parts) =
        (Finset.univ.filter fun p : Nat.Partition N => mex_prefix c j ≤ p.parts).filter
          fun p => c j ∈ p.parts := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mex_prefix_succ_le_iff c j p
  rw [hfiber, hnext]
  simpa only [not_not] using
    (Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun p : Nat.Partition N => mex_prefix c j ≤ p.parts)
      (fun p => c j ∉ p.parts))

private theorem mex_fiber_card_dvd (m a b n : ℕ) (hb : b < a)
    (hbase : ∀ q : ℕ, m ∣ Fintype.card (Nat.Partition (a * q + b)))
    (c : ℕ → ℕ) (hc : StrictMono c) (hcpos : ∀ i, 0 < c i) (T : ℕ → ℕ)
    (hsum : ∀ j, (mex_prefix c j).sum = a * T j) (j : ℕ) :
    m ∣ (Finset.univ.filter fun p : Nat.Partition (a * n + b) =>
      mex_index c hc p = j).card := by
  have hprefix := mex_required_card_dvd m a b n (T j) hb hbase (mex_prefix c j)
    (mex_prefix_pos c hcpos j) (hsum j)
  have hnext := mex_required_card_dvd m a b n (T (j + 1)) hb hbase
    (mex_prefix c (j + 1)) (mex_prefix_pos c hcpos (j + 1)) (hsum (j + 1))
  have hadd : m ∣
      (Finset.univ.filter fun p : Nat.Partition (a * n + b) =>
        mex_index c hc p = j).card +
      (Finset.univ.filter fun p : Nat.Partition (a * n + b) =>
        mex_prefix c (j + 1) ≤ p.parts).card := by
    rw [mex_fiber_add_prefix_card c hc j]
    exact hprefix
  exact (Nat.dvd_add_iff_left hnext).mpr hadd

private theorem mex_even_index_card_dvd (m a b n : ℕ) (hb : b < a)
    (hbase : ∀ q : ℕ, m ∣ Fintype.card (Nat.Partition (a * q + b)))
    (c : ℕ → ℕ) (hc : StrictMono c) (hcpos : ∀ i, 0 < c i) (T : ℕ → ℕ)
    (hsum : ∀ j, (mex_prefix c j).sum = a * T j) :
    m ∣ (Finset.univ.filter fun p : Nat.Partition (a * n + b) =>
      Even (mex_index c hc p)).card := by
  classical
  have hfilter :
      (Finset.univ.filter fun p : Nat.Partition (a * n + b) =>
        Even (mex_index c hc p)) =
      (Finset.univ.filter fun p : Nat.Partition (a * n + b) =>
        mex_index c hc p ∈ (Finset.range (a * n + b + 2)).filter Even) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · intro heven
      exact ⟨by have := mex_index_le c hc p; omega, heven⟩
    · rintro ⟨-, heven⟩
      exact heven
  have hfibers := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Nat.Partition (a * n + b)))
    ((Finset.range (a * n + b + 2)).filter Even) (mex_index c hc)
  rw [hfilter, ← hfibers]
  apply Finset.dvd_sum
  intro j hj
  exact mex_fiber_card_dvd m a b n hb hbase c hc hcpos T hsum j

private theorem mex_target_iff_even_index {N : ℕ} (c : ℕ → ℕ)
    (hc : StrictMono c) (Q S : ℕ → Prop)
    (hQ : ∀ x, 0 < x ∧ Q x ↔ ∃ j, x = c j) (hS : ∀ j, S (c j) ↔ Even j)
    (p : Nat.Partition N) :
    (∃ μ, 0 < μ ∧ Q μ ∧ μ ∉ p.parts ∧
      (∀ k, 0 < k → k < μ → Q k → k ∈ p.parts) ∧ S μ) ↔
      Even (mex_index c hc p) := by
  constructor
  · rintro ⟨μ, hμpos, hQμ, hmissing, hbelow, hselected⟩
    obtain ⟨j, rfl⟩ := (hQ μ).mp ⟨hμpos, hQμ⟩
    have hle : mex_index c hc p ≤ j := by
      unfold mex_index
      exact Nat.find_min' (mex_exists_missing c hc p) hmissing
    have hge : j ≤ mex_index c hc p := by
      apply Nat.not_lt.mp
      intro hlt
      have hcand := (hQ _).mpr ⟨mex_index c hc p, rfl⟩
      have hmem := hbelow (c (mex_index c hc p)) hcand.1 (hc hlt) hcand.2
      exact (mex_index_not_mem c hc p) hmem
    have heq : mex_index c hc p = j := Nat.le_antisymm hle hge
    rw [heq]
    exact (hS j).mp hselected
  · intro heven
    have hcand := (hQ _).mpr ⟨mex_index c hc p, rfl⟩
    refine ⟨c (mex_index c hc p), hcand.1, hcand.2, mex_index_not_mem c hc p,
      ?_, (hS _).mpr heven⟩
    intro k hkpos hklt hkQ
    obtain ⟨i, rfl⟩ := (hQ k).mp ⟨hkpos, hkQ⟩
    exact mex_index_mem_of_lt c hc p ((hc.lt_iff_lt).mp hklt)

/-- The candidate of index `i` in the progression starting at `A` with step `k * A`. -/
private def mex_candidate (A k i : ℕ) : ℕ := A * (k * i + 1)

/-- For positive `A` and `k`, the candidates are strictly increasing. -/
private theorem mex_candidate_strict {A k : ℕ} (hA : 0 < A) (hk : 0 < k) :
    StrictMono (mex_candidate A k) :=
  ((strictMono_id.const_mul hk).add_const 1).const_mul hA

/-- For positive `A` and any `k`, the candidate of every index `i` is positive. -/
private theorem mex_candidate_pos {A : ℕ} (hA : 0 < A) (k i : ℕ) :
    0 < mex_candidate A k i :=
  Nat.mul_pos hA (Nat.succ_pos _)

/-- The candidate of index `j` is `j` steps of size `k * A` past `A`. -/
private theorem mex_candidate_eq (A k j : ℕ) : mex_candidate A k j = A + k * A * j := by
  unfold mex_candidate
  ring

private theorem mex_scaled_prefix_sum (a t : ℕ) (d : ℕ → ℕ)
    (hc : StrictMono fun i => (a * t) * d i) (j : ℕ) :
    (mex_prefix (fun i => (a * t) * d i) j).sum =
      a * (t * ∑ i ∈ Finset.range j, d i) := by
  rw [mex_prefix_sum _ hc.injective, ← Finset.mul_sum]
  simp only [mul_assoc]

/-- For positive `A` and any `k`, the candidates are exactly the positive integers `μ`
congruent to `A` modulo `k * A`. -/
private theorem mex_candidate_iff {A : ℕ} (hA : 0 < A) (k μ : ℕ) :
    (0 < μ ∧ μ ≡ A [MOD k * A]) ↔ ∃ j, μ = mex_candidate A k j := by
  constructor
  · rintro ⟨hμ, hmod⟩
    have hdiv : A ∣ μ := (hmod.dvd_iff (Nat.dvd_mul_left A k)).mpr dvd_rfl
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add (Nat.le_of_dvd hμ hdiv)).mp hmod.symm
    exact ⟨j, hj.trans (mex_candidate_eq A k j).symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨mex_candidate_pos hA k j, ?_⟩
    rw [mex_candidate_eq, Nat.add_modEq_left_iff]
    exact dvd_mul_right _ _

/-- For positive `A` and `k`, the candidate of index `j` is congruent to `A` modulo
`2 * (k * A)` exactly when `j` is even. -/
private theorem mex_selected_iff {A k : ℕ} (hA : 0 < A) (hk : 0 < k) (j : ℕ) :
    mex_candidate A k j ≡ A [MOD 2 * (k * A)] ↔ Even j := by
  rw [mex_candidate_eq, Nat.add_modEq_left_iff, mul_comm 2,
    Nat.mul_dvd_mul_iff_left (Nat.mul_pos hk hA), even_iff_two_dvd]

/-- If `b < a` and `m` divides the partition count of `a * q + b` for every `q`, then for
positive `a * t` and `k`, `m` divides the number of partitions of `a * n + b` whose first
missing positive part congruent to `a * t` modulo `k * (a * t)` is still congruent to `a * t`
when the modulus is doubled. -/
private theorem mex_progression_card_dvd {m a b t : ℕ} (hb : b < a)
    (hbase : ∀ q : ℕ, m ∣ Fintype.card (Nat.Partition (a * q + b)))
    (hA : 0 < a * t) (k : ℕ) (hk : 0 < k) (n : ℕ) :
    m ∣ (@Finset.filter (Nat.Partition (a * n + b))
      (fun p => ∃ μ, 0 < μ ∧ μ ≡ a * t [MOD k * (a * t)] ∧ μ ∉ p.parts ∧
        (∀ x, 0 < x → x < μ → x ≡ a * t [MOD k * (a * t)] → x ∈ p.parts) ∧
        μ ≡ a * t [MOD 2 * (k * (a * t))]) (Classical.decPred _) Finset.univ).card := by
  classical
  have hc := mex_candidate_strict hA hk
  have htarget := mex_target_iff_even_index (N := a * n + b) (mex_candidate (a * t) k) hc
    (fun x => x ≡ a * t [MOD k * (a * t)]) (fun x => x ≡ a * t [MOD 2 * (k * (a * t))])
    (mex_candidate_iff hA k) (mex_selected_iff hA hk)
  rw [Finset.filter_congr (fun p _ => htarget p)]
  exact mex_even_index_card_dvd m a b n hb hbase (mex_candidate (a * t) k) hc
    (mex_candidate_pos hA k) (fun j => t * ∑ i ∈ Finset.range j, (k * i + 1))
    (mex_scaled_prefix_sum a t (fun i => k * i + 1) hc)

/-- **Lifting partition congruences to mex partition functions.** For a partition $\lambda$, a
positive integer $A$ and a natural number $c$, let $\operatorname{mex}_{A,c}(\lambda)$ be the
smallest positive integer congruent to $c$ modulo $A$ that is not a part of $\lambda$, and let
$p_{A,c}(N)$ be the number of partitions $\lambda$ of $N$ with
$\operatorname{mex}_{A,c}(\lambda) \equiv c \pmod{2A}$. Let $p(N)$ be the number of partitions of
$N$. Let $m$, $a$ and $b$ be natural numbers with $m \ge 1$ and $b < a$, and suppose that $m$
divides $p(an + b)$ for every natural number $n$. Then for every integer $t \ge 1$ and every
natural number $n$, $m$ divides both $p_{at,at}(an + b)$ and $p_{2at,at}(an + b)$.

Because $b < a$, the hypothesis covers the whole residue class of $b$ modulo $a$; for $b \ge a$
the lift would need $p$ at arguments below $b$, which the hypothesis does not cover.

The proof follows the Andrews–Newman mex decomposition used by Barman and Singh: remove one copy
of every forced earlier mex candidate. The exact-mex fibers then telescope, while every removed
prefix sum remains a multiple of $a$.

Proves `Wanted` entry `mesh_partition_congruence_lift`.

Source: Rupam Barman and Ajit Singh, "Mex-Related Partition Functions of
Andrews and Newman," Journal of Integer Sequences 24 (2021),
Article 21.6.3, Theorem (label thm2), lines 172–182,
https://cs.uwaterloo.ca/journals/JIS/VOL24/Barman/barman3.tex
-/
public theorem mesh_partition_congruence_lift
    (m a b : ℕ) (_hm : 0 < m) (ha : 0 < a) (hb : b < a)
    (hbase : ∀ n : ℕ, m ∣ Fintype.card (Nat.Partition (a * n + b))) :
    ∀ t : ℕ, 0 < t →
      (∀ n : ℕ, m ∣ (@Finset.filter (Nat.Partition (a * n + b))
        (fun lam => ∃ μ : ℕ, 0 < μ ∧ μ % (a * t) = (a * t) % (a * t) ∧
          μ ∉ lam.parts ∧
          (∀ k : ℕ, 0 < k → k < μ → k % (a * t) = (a * t) % (a * t) →
            k ∈ lam.parts) ∧
          μ % (2 * (a * t)) = (a * t) % (2 * (a * t)))
        (Classical.decPred _) Finset.univ).card) ∧
      (∀ n : ℕ, m ∣ (@Finset.filter (Nat.Partition (a * n + b))
        (fun lam => ∃ μ : ℕ, 0 < μ ∧ μ % (2 * a * t) = (a * t) % (2 * a * t) ∧
          μ ∉ lam.parts ∧
          (∀ k : ℕ, 0 < k → k < μ → k % (2 * a * t) = (a * t) % (2 * a * t) →
            k ∈ lam.parts) ∧
          μ % (2 * (2 * a * t)) = (a * t) % (2 * (2 * a * t)))
        (Classical.decPred _) Finset.univ).card) := by
  rcases Nat.eq_or_lt_of_le (show 1 ≤ m from _hm) with rfl | _
  · exact fun _ _ => ⟨fun _ => one_dvd _, fun _ => one_dvd _⟩
  intro t ht
  have hlift := mex_progression_card_dvd hb hbase (Nat.mul_pos ha ht)
  constructor
  · have h := hlift 1 Nat.one_pos
    rw [one_mul] at h
    exact h
  · rw [mul_assoc 2 a t]
    exact hlift 2 (by decide)

end MetaMathlibExt
