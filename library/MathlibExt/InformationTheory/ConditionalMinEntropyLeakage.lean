/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Min-entropy after observing one block

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.2, Lemmas 6.30–6.31, p. 192; The source states high-probability entropy loss and a nearby
two-block source, leaving proofs as exercises; here joint masses yield both bounds. -/

@[expose] public section
namespace InformationTheory.ConditionalMinEntropyLeakage

open Finset
variable {A B : Type*} [Fintype A] [Fintype B]

/-- **Mass of an observation.** In a finite table of joint atom masses $P(a,b)$, the
marginal mass at observation $a$ is the sum of its row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.2, Lemma 6.30, p. 192; The lemma conditions on an observed value; here its probability is
defined as a finite row sum. -/
def row (P : A → B → ℝ) (a : A) := ∑ b, P a b

/-- **Exceptional observations for a conditional atom bound.** In a finite joint probability
table $P$, a row of mass $r$ is exceptional at threshold $t$ if some entry is greater than
$tr$. In a row of positive mass this means that some conditional probability exceeds $t$;
a row of mass zero is never exceptional.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.2, Lemma 6.30, p. 192; The source bounds a bad conditional-entropy event; here an entry
above t times its row mass detects it without dividing by a zero marginal. -/
noncomputable def bad (P : A → B → ℝ) (t : ℝ) : Finset A := by
  classical exact univ.filter (fun a ↦ ∃ b, t * row P a < P a b)

/-- **Probability of excessive conditional concentration.** Let $P$ be a nonnegative joint
mass table on two finite sets with each atom at most $u\ge0$. For any $t>0$, the exceptional
rows have total mass at most $su/t$, where $s$ counts the positive rows. For a probability
law of min-entropy $k$ bits on at most $2^\ell$ observations, taking $u=2^{-k}$ and
$t=2^{\ell-k}/e$ with $e>0$, and using $s\le2^\ell$, the exceptional mass is at most $e$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.2, Lemma 6.30, p. 192; The stated loss is ℓ+log₂(1/ε) bits with support ≤2^ℓ; here the
exceptional mass bound su/t uses the actual number s of positive rows. -/
theorem leakage (P : A → B → ℝ) {u t : ℝ} (hP : ∀ a b, 0 ≤ P a b) (hu : 0 ≤ u)
    (hcap : ∀ a b, P a b ≤ u) (ht : 0 < t) :
    ∑ a ∈ bad P t, row P a ≤ ((univ.filter fun a ↦ 0 < row P a).card : ℝ) * u / t := by
  classical
  have hn (a : A) : 0 ≤ row P a := sum_nonneg fun b _ ↦ hP a b
  have small (a : A) (ha : a ∈ bad P t) : row P a < u / t := by
    obtain ⟨b,hb⟩ := (mem_filter.mp ha).2
    exact (lt_div_iff₀ ht).mpr (by simpa only [mul_comm] using hb.trans_le (hcap a b))
  have sub : bad P t ⊆ univ.filter fun a ↦ 0 < row P a := by
    intro a ha; obtain ⟨b,hb⟩ := (mem_filter.mp ha).2
    apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
    exact lt_of_lt_of_le ((mul_nonneg ht.le (hn a)).trans_lt hb) (single_le_sum
      (fun j _ ↦ hP a j) (mem_univ b))
  calc
    _ ≤ ∑ _a ∈ bad P t, u / t := sum_le_sum fun a ha ↦ (small a ha).le
    _ = ((bad P t).card : ℝ) * (u / t) := by simp
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (div_nonneg hu ht.le)

/-- **Uniform repair of exceptional rows.** For a finite joint law, replace the conditional
law in each exceptional row by the uniform distribution on the nonempty second alphabet,
keeping its original row mass. At all other observations keep the original joint masses.

Source: derived here, for the proof of Lemma 6.31 in Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.2, p. 192. The lemma asserts only that a nearby two-block source exists and leaves the
proof as an exercise; the uniform replacement of exceptional rows is our construction. -/
noncomputable def repair (P : A → B → ℝ) (t : ℝ) (a : A) (b : B) : ℝ := by
  classical exact if a ∈ bad P t then row P a / Fintype.card B else P a b

/-- **Cost and atom bounds of the repaired block source.** Suppose $P$ is a nonnegative
normalized table on finite alphabets, the second of size $m>0$, and $t\ge1/m$. Uniform repair
preserves the first marginal and normalization. Every conditional atom in a positive row is
at most $t$. The total variation distance, half the sum of the absolute entry changes, does
not exceed the initial probability of an exceptional row.

Source: derived here, for the proof of Lemma 6.31 in Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.2, p. 192. The lemma contains no repair construction; the preserved first marginal and
the bound on the total variation by the exceptional mass are proved only here. -/
theorem repair_spec [Nonempty B] (P : A → B → ℝ) {t : ℝ} (hP : ∀ a b, 0 ≤ P a b)
    (hnorm : ∑ a, row P a = 1) (hu : 1 / (Fintype.card B : ℝ) ≤ t) :
    (∀ a, row (repair P t) a = row P a) ∧ (∑ a, row (repair P t) a = 1) ∧
    (∀ a b, 0 ≤ repair P t a b ∧ repair P t a b ≤ t * row P a) ∧
    (∑ a, ∑ b, |P a b - repair P t a b|) / 2 ≤ ∑ a ∈ bad P t, row P a := by
  classical
  have hB : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  have hn (a : A) : 0 ≤ row P a := sum_nonneg fun b _ ↦ hP a b
  have marg (a : A) : row (repair P t) a = row P a := by
    by_cases ha : a ∈ bad P t
    · simp only [row, repair, ite_eq_left ha, sum_const, card_univ, nsmul_eq_mul]; field_simp
    · simp [row, repair, ha]
  have hb (a : A) (b : B) : 0 ≤ repair P t a b ∧ repair P t a b ≤ t * row P a := by
    by_cases ha : a ∈ bad P t
    · rw [repair, ite_eq_left ha]; refine ⟨div_nonneg (hn a) hB.le, ?_⟩
      simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hu (hn a)
    · rw [repair, ite_eq_right ha]; exact ⟨hP a b, le_of_not_gt (fun h ↦
        ha (mem_filter.mpr ⟨mem_univ _, ⟨b,h⟩⟩))⟩
  refine ⟨marg, by simpa only [marg] using hnorm, hb, ?_⟩
  have per (a : A) : ∑ b, |P a b - repair P t a b| ≤
      if a ∈ bad P t then 2 * row P a else 0 := by
    by_cases ha : a ∈ bad P t
    · rw [ite_eq_left ha]; calc
        _ ≤ ∑ b, (P a b + repair P t a b) := sum_le_sum fun b _ ↦ abs_sub_le_iff.mpr
          ⟨by linarith [(hb a b).1], by linarith [hP a b]⟩
        _ = _ := by rw [sum_add_distrib]; change row P a + row (repair P t) a = _; rw [marg]; ring
    · simp [repair,ha]
  have ht := sum_le_sum (s := univ) (fun a _ ↦ per a)
  rw [sum_ite_mem, univ_inter, ← mul_sum] at ht; linarith

/-- **A joint atom cap yields a nearby two-block source.** For a finite joint probability law
on alphabets of sizes $N,M>0$, suppose every pair has mass at most $u$ and $0<e\le1$. There
is a law within total variation $e$ whose first-block atoms are at most $Mu$ and whose second
conditional atoms are at most $Nu/e$ in every positive row. The first marginal is unchanged.
For bit blocks of lengths $n_1,n_2$ and $u=2^{\Delta-n_1-n_2}$ these caps give bit entropies
at least $n_1-\Delta$ and $n_2-\Delta-\log_2(1/e)$, respectively.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.2, Lemmas 6.30–6.31, p. 192; The book splits an (n−Δ)-source into bit blocks; here finite
alphabets N,M and joint cap u give caps Mu and Nu/e at TV cost ≤e, for 0<e≤1. The unchanged
first marginal is derived here; the lemma asserts only closeness to some block source. -/
theorem block_source [Nonempty A] [Nonempty B] (P : A → B → ℝ) {u e : ℝ}
    (hP : ∀ a b, 0 ≤ P a b) (hnorm : ∑ a, row P a = 1) (hu : ∀ a b, P a b ≤ u)
    (he : 0 < e) (he1 : e ≤ 1) :
    ∃ Q : A → B → ℝ, (∀ a, row Q a = row P a ∧ row Q a ≤ Fintype.card B * u) ∧
      (∀ a b, 0 ≤ Q a b ∧ Q a b ≤ (Fintype.card A * u / e) * row Q a) ∧
      (∑ a, row Q a = 1) ∧ (∑ a, ∑ b, |P a b - Q a b|) / 2 ≤ e := by
  classical
  let N : ℝ := Fintype.card A
  let M : ℝ := Fintype.card B
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hr (a : A) : row P a ≤ M*u := (sum_le_sum (s := univ) (fun b _ ↦ hu a b)).trans_eq
    (by simp [M])
  have htot : 1 ≤ N*(M*u) := by
    rw [← hnorm]; simpa [N] using sum_le_sum (s := univ) (fun a _ ↦ hr a)
  have hnu : 0 < N*u := by
    by_contra! h; nlinarith only [htot, mul_nonpos_of_nonneg_of_nonpos hM.le h]
  let t := N*u/e
  have ht : 0 < t := div_pos hnu he
  have hun : 1/M ≤ t := by
    apply (div_le_iff₀ hM).mpr; dsimp [t]
    rw [div_mul_eq_mul_div, le_div_iff₀ he]; nlinarith only [htot,he1]
  obtain ⟨hQ,h1,hb,hd⟩ := repair_spec P hP hnorm hun
  have hupos : 0 ≤ u := (pos_of_mul_pos_right hnu hN.le).le
  have hl := leakage P hP hupos hu ht
  have hs : ((univ.filter (fun a ↦ 0 < row P a)).card : ℝ) ≤ N := Nat.cast_le.mpr (card_le_univ _)
  refine ⟨repair P t, fun a ↦ ⟨hQ a, (hQ a).trans_le (hr a)⟩, fun a b ↦ by rw [hQ]; exact hb a b,
    h1, hd.trans (hl.trans ?_)⟩
  apply (div_le_iff₀ ht).mpr
  calc _ ≤ N*u := mul_le_mul_of_nonneg_right hs hupos
       _ = e*t := by dsimp [t]; field_simp

end InformationTheory.ConditionalMinEntropyLeakage
