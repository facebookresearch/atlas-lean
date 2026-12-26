/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Lattice.Nat
import MathlibExt.Combinatorics.Enumerative.Partition.MexPartitionCongruenceLift
import MathlibExt.NumberTheory.PartitionCongruences.PartitionPowers

/-!
# Ramanujan congruences for mex-related partition functions

For primes five, seven and eleven, apply the ordinary partition
congruences to the least inverse of 24. The two mex filters agree
with those of `mesh_partition_congruence_lift` by minimality of
the missing part in its residue class.
-/

@[expose] public section

namespace MetaMathlibExt

/-- **Mex of a partition in a residue class.** For natural numbers $A$, $a$ and $n$ and a
partition $\lambda$ of $n$, $\operatorname{mex}_{A,a}(\lambda)$ is the smallest positive integer
congruent to $a$ modulo $A$ that is not a part of $\lambda$, and $0$ if there is no such integer
(which happens only when $A = 0$). -/
noncomputable def partitionMex (A a : ℕ) {n : ℕ} (lam : Nat.Partition n) : ℕ :=
  sInf { m : ℕ | 0 < m ∧ m ≡ a [MOD A] ∧ m ∉ lam.parts }

/-- **Mex-related partition function of Andrews and Newman.** For natural numbers $A$, $a$ and $n$,
$p_{A,a}(n)$ is the number of partitions $\lambda$ of $n$ such that
$\operatorname{mex}_{A,a}(\lambda) \equiv a \pmod{2A}$, where $\operatorname{mex}_{A,a}(\lambda)$
is the smallest positive integer congruent to $a$ modulo $A$ that is not a part of $\lambda$, and
$0$ if there is no such integer. -/
noncomputable def mexPartitionNumber (A a n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Nat.Partition n)).filter
    (fun lam => decide (partitionMex A a lam ≡ a [MOD 2 * A]))).card

/-- **Least inverse of 24 modulo a power.** For natural numbers $p$ and $k$, $\delta_{p,k}$ is the
least natural number $\delta$ with $24\delta \equiv 1 \pmod{p^k}$, and $0$ if there is no such
$\delta$, which happens exactly when $p^k$ and $24$ have a common factor greater than $1$. -/
noncomputable def ramanujanDelta (p k : ℕ) : ℕ :=
  sInf { delta : ℕ | 24 * delta ≡ 1 [MOD p ^ k] }

end MetaMathlibExt

end

namespace MetaMathlibExt

private theorem delta_spec {p : ℕ} (hp : 0 < p) (hc : Nat.Coprime 24 p) (k : ℕ) :
    ramanujanDelta p k < p ^ k ∧ 24 * ramanujanDelta p k ≡ 1 [MOD p ^ k] := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp _).ne'⟩
  let x : ZMod (p ^ k) := (↑(24 : ℕ))⁻¹
  have hx : x.val ∈ {d : ℕ | 24 * d ≡ 1 [MOD p ^ k]} := by
    change 24 * x.val ≡ 1 [MOD p ^ k]
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
    exact ZMod.coe_mul_inv_eq_one _ (hc.pow_right k)
  exact ⟨(Nat.sInf_le hx).trans_lt x.val_lt, Nat.sInf_mem ⟨_, hx⟩⟩

private theorem mex_filter {A a N : ℕ} (hA : 0 < A) :
    mexPartitionNumber A a N = (@Finset.filter (Nat.Partition N)
      (fun lam => ∃ μ : ℕ, 0 < μ ∧ μ % A = a % A ∧ μ ∉ lam.parts ∧
        (∀ k : ℕ, 0 < k → k < μ → k % A = a % A → k ∈ lam.parts) ∧
        μ % (2 * A) = a % (2 * A)) (Classical.decPred _) Finset.univ).card := by
  classical
  unfold mexPartitionNumber
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro lam _
  rw [decide_eq_true_eq]
  let s := {m : ℕ | 0 < m ∧ m ≡ a [MOD A] ∧ m ∉ lam.parts}
  have hs : s.Nonempty := by
    have hn : N < a + A * (N + 1) :=
      (Nat.lt_succ_self N).trans_le ((Nat.le_mul_of_pos_left _ hA).trans (Nat.le_add_left _ _))
    exact ⟨_, hn.pos, Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl a) |>.symm,
      fun h ↦ hn.not_ge (Nat.Partition.le_of_mem_parts h)⟩
  have hm : partitionMex A a lam ∈ s := Nat.sInf_mem hs
  constructor
  · intro h
    refine ⟨_, hm.1, hm.2.1, hm.2.2, ?_, h⟩
    intro k hk hl he
    by_contra ha
    exact hl.not_ge (Nat.sInf_le (show k ∈ s from ⟨hk, he, ha⟩))
  · rintro ⟨μ, hμ, he, hn, hl, hx⟩
    have hm' : partitionMex A a lam = μ := by
      refine le_antisymm (Nat.sInf_le (show μ ∈ s from ⟨hμ, he, hn⟩)) ?_
      exact le_of_not_gt fun h ↦ hm.2.2 (hl _ hm.1 h hm.2.1)
    rw [hm']
    exact hx

private theorem mex_pair {p k t : ℕ} (hp : MathlibExt.PartitionCongruences.Supported p)
    (hk : 1 ≤ k) (ht : 1 ≤ t) (n : ℕ) :
    mexPartitionNumber (p ^ k * t) (p ^ k * t) (p ^ k * n + ramanujanDelta p k) ≡
      0 [MOD p ^ MathlibExt.PartitionCongruences.exponent p k] ∧
    mexPartitionNumber (2 * (p ^ k * t)) (p ^ k * t) (p ^ k * n + ramanujanDelta p k) ≡
      0 [MOD p ^ MathlibExt.PartitionCongruences.exponent p k] := by
  have h : 0 < p ∧ Nat.Coprime 24 p := by rcases hp with rfl | rfl | rfl <;> decide
  obtain ⟨hb, hd⟩ := delta_spec h.1 h.2 k
  have ha := pow_pos h.1 k
  have hm := pow_pos h.1 (MathlibExt.PartitionCongruences.exponent p k)
  have hbase (i : ℕ) : p ^ MathlibExt.PartitionCongruences.exponent p k ∣
      Fintype.card (Nat.Partition (p ^ k * i + ramanujanDelta p k)) := by
    apply MathlibExt.PartitionCongruences.ramanujan_powers hp hk
    symm
    rw [mul_add, mul_left_comm 24, Nat.modEq_modulus_mul_add_iff]
    exact hd.symm
  obtain ⟨h₁, h₂⟩ := mesh_partition_congruence_lift _ _ _ hm ha hb hbase t ht
  have hAt := Nat.mul_pos ha ht
  rw [Nat.modEq_zero_iff_dvd, Nat.modEq_zero_iff_dvd, ← mul_assoc 2,
    mex_filter hAt, mex_filter (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) ha) ht)]
  exact ⟨h₁ n, h₂ n⟩

/-- **Ramanujan congruences for mex-related partition functions.** For a positive integer $A$, a
natural number $a$ and a partition $\lambda$, let $\operatorname{mex}_{A,a}(\lambda)$ be the
smallest positive integer congruent to $a$ modulo $A$ that is not a part of $\lambda$; let
$p_{A,a}(N)$ be the number of partitions $\lambda$ of $N$ with
$\operatorname{mex}_{A,a}(\lambda) \equiv a \pmod{2A}$; and let $\delta_{p,k}$ be the least
natural number $\delta$ with $24\delta \equiv 1 \pmod{p^k}$. Then for all natural numbers
$k \ge 1$, $t \ge 1$ and $n$, for each $p \in \{5, 7, 11\}$ and for both $A = p^k t$ and
$A = 2p^k t$,

$$p_{A,\,p^k t}(p^k n + \delta_{p,k}) \equiv 0 \pmod{p^{e}},$$

where $e = k$ for $p = 5$ and $p = 11$, and $e = \lfloor k/2 \rfloor + 1$ for $p = 7$.

Source: Barman–Singh, JIS 24 (2021), Art. 21.6.3, corollary. -/
public theorem ramanujan_mex_partition_congruences
    (k t n : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    mexPartitionNumber (5 ^ k * t) (5 ^ k * t) (5 ^ k * n + ramanujanDelta 5 k) ≡
      0 [MOD 5 ^ k] ∧
    mexPartitionNumber (7 ^ k * t) (7 ^ k * t) (7 ^ k * n + ramanujanDelta 7 k) ≡
      0 [MOD 7 ^ (k / 2 + 1)] ∧
    mexPartitionNumber (11 ^ k * t) (11 ^ k * t)
      (11 ^ k * n + ramanujanDelta 11 k) ≡ 0 [MOD 11 ^ k] ∧
    mexPartitionNumber (2 * (5 ^ k * t)) (5 ^ k * t)
      (5 ^ k * n + ramanujanDelta 5 k) ≡ 0 [MOD 5 ^ k] ∧
    mexPartitionNumber (2 * (7 ^ k * t)) (7 ^ k * t)
      (7 ^ k * n + ramanujanDelta 7 k) ≡ 0 [MOD 7 ^ (k / 2 + 1)] ∧
    mexPartitionNumber (2 * (11 ^ k * t)) (11 ^ k * t)
      (11 ^ k * n + ramanujanDelta 11 k) ≡ 0 [MOD 11 ^ k] := by
  obtain ⟨a, b⟩ := mex_pair (p := 5) (.inl rfl) hk ht n
  obtain ⟨c, d⟩ := mex_pair (p := 7) (.inr (.inl rfl)) hk ht n
  obtain ⟨e, f⟩ := mex_pair (p := 11) (.inr (.inr rfl)) hk ht n
  exact ⟨a, c, e, b, d, f⟩

end MetaMathlibExt
