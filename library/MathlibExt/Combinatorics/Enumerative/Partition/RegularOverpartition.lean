/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.Data.Nat.ModEq
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.Partition.Overpartition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# ℓ-regular overpartitions

`A_ℓ(n)` is `regularOverpartitionCount ℓ n`, the number of overpartitions of `n` with no part
divisible by `ℓ`, counted with the existing `Nat.Overpartition` structure.

`regularOverpartition_mod_four_progression` says that for `ℓ ≡ 3 (mod 4)` the count
`A_ℓ(4ℓn + 4j + 3)` is divisible by `4` whenever `j ≢ (ℓ - 3)/4 (mod ℓ)`. The module also gives
`A_ℓ(0) = 1` and, for `ℓ ≥ 2`, `A_ℓ(1) = 2`.

For `ℓ ≥ 1` and `n ≤ N`, `regularOverpartitionCount_eq_coeff_truncatedProduct` identifies `A_ℓ(n)`
with the degree-`n` coefficient of the finite product in Murugan and Fathima's Identity (1). For
each allowed part size, choosing an overline bit and an unmarked multiplicity at most `N` gives a
bijection between choices of weight `n` and the ℓ-regular overpartitions of `n`.

The proof of `regularOverpartition_mod_four_progression` follows A. M. Alanazi and M. P. Saikia,
*Some Comments on Regular Overpartitions modulo 2^k* (arXiv:2607.07259), Lemma 1, Theorem 1
(the case `k = 2`) and the proof of Corollary 1. An ℓ-regular partition with `r` distinct part sizes
underlies exactly `2 ^ r` overpartitions, so modulo `4` only the partitions with a single part size
count, and those correspond to the divisors of `n` not divisible by `ℓ`. For `n = 4ℓn' + 4j + 3` the
condition on `j` says that `ℓ` does not divide `n`, so every divisor counts, and `n` has an even
number of divisors because `n ≡ 3 (mod 4)` is not a perfect square.
-/

namespace MetaMathlibExt

@[expose] public section

/--
**Number of $\ell$-regular overpartitions.** For natural numbers $\ell$ and $n$, $A_\ell(n)$ is
the number of overpartitions of $n$ in which no part is divisible by $\ell$.

No positivity restriction is placed on $\ell$; for $\ell = 0$ every overpartition of $n$ is
counted, since parts are positive.

Source: Murugan P and Fathima S. N, *Arithmetic Density of Certain ℓ-Regular Overpartitions*,
INTEGERS 25 (2025), Article A3, Identity (1).
-/
public noncomputable def regularOverpartitionCount (ℓ n : ℕ) : ℕ :=
  Nat.card {O : Nat.Overpartition n // ∀ a ∈ O.toPartition.parts, ¬ ℓ ∣ a}

/--
**One $\ell$-regular overpartition of zero.** For every natural number $\ell$, the number
$A_\ell(0)$ of overpartitions of $0$ with no part divisible by $\ell$ equals $1$: the only one is
the empty overpartition.

The statement also covers $\ell = 0$, a harmless extension of the paper's positive regularity
parameter.

Source: Murugan P and Fathima S. N, *Arithmetic Density of Certain ℓ-Regular Overpartitions*,
INTEGERS 25 (2025), Article A3, Identity (1).
-/
public theorem regularOverpartitionCount_zero (ℓ : ℕ) :
    regularOverpartitionCount ℓ 0 = 1 := by
  let O : {O : Nat.Overpartition 0 //
      ∀ a ∈ O.toPartition.parts, ¬ ℓ ∣ a} :=
    ⟨Nat.Overpartition.ofPartition default, by
      intro a ha
      simp [_root_.Nat.Partition.partition_zero_parts] at ha⟩
  let _ : Nonempty {O : Nat.Overpartition 0 //
      ∀ a ∈ O.toPartition.parts, ¬ ℓ ∣ a} := ⟨O⟩
  let _ : Subsingleton {O : Nat.Overpartition 0 //
      ∀ a ∈ O.toPartition.parts, ¬ ℓ ∣ a} :=
    ⟨fun O₁ O₂ => Subtype.ext (Nat.Overpartition.eq_of_zero O₁.1 O₂.1)⟩
  exact Nat.card_unique

/--
**Two $\ell$-regular overpartitions of one.** For every natural number $\ell \ge 2$, the number
$A_\ell(1)$ of overpartitions of $1$ with no part divisible by $\ell$ equals $2$: they are the
single part $1$, without and with an overline.

Among positive $\ell$, the hypothesis $\ell \ge 2$ says exactly that $\ell$ does not divide the
sole part $1$.

Source: Murugan P and Fathima S. N, *Arithmetic Density of Certain ℓ-Regular Overpartitions*,
INTEGERS 25 (2025), Article A3, Identity (1).
-/
public theorem regularOverpartitionCount_one (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    regularOverpartitionCount ℓ 1 = 2 := by
  let e :
      {O : Nat.Overpartition 1 //
        ∀ a ∈ O.toPartition.parts, ¬ ℓ ∣ a} ≃ Bool := {
    toFun O := decide (1 ∈ O.1.overlines)
    invFun b :=
      ⟨{
        toPartition := default
        overlines := if b = true then {1} else ∅
        overlines_subset := by
          intro a ha
          rw [_root_.Nat.Partition.partition_one_parts]
          cases b <;> simp_all
      }, by
        intro a ha hdiv
        rw [_root_.Nat.Partition.partition_one_parts] at ha
        have haone : a = 1 := by simpa using ha
        subst a
        have hle : ℓ ≤ 1 := Nat.le_of_dvd (by decide) hdiv
        omega⟩
    left_inv O := by
      apply Subtype.ext
      apply Nat.Overpartition.ext
      · exact Subsingleton.elim _ _
      · have hsub : O.1.overlines ⊆ {1} := by
          intro a ha
          have h := O.1.overlines_subset ha
          rw [_root_.Nat.Partition.partition_one_parts] at h
          simpa using h
        by_cases hmem : 1 ∈ O.1.overlines
        · have hover : O.1.overlines = {1} := by
            apply Finset.Subset.antisymm hsub
            simpa using hmem
          simp [hover]
        · have hover : O.1.overlines = ∅ := by
            apply Finset.Subset.antisymm
            · intro a ha
              have haone : a = 1 := by simpa using hsub ha
              subst a
              exact (hmem ha).elim
            · exact Finset.empty_subset _
          simp [hover]
    right_inv b := by
      cases b <;> simp
  }
  unfold regularOverpartitionCount
  calc
    Nat.card {O : Nat.Overpartition 1 //
        ∀ a ∈ O.toPartition.parts, ¬ ℓ ∣ a} =
        Nat.card Bool := Nat.card_congr e
    _ = 2 := by simp

namespace regularOverpartition_mod_four_progression

open Finset

/-- An ℓ-regular overpartition is an ℓ-regular partition together with a set of its distinct
part sizes, the overlined ones. -/
private def regularEquiv (ℓ n : ℕ) :
    {O : Nat.Overpartition n // ∀ a ∈ O.toPartition.parts, ¬ ℓ ∣ a} ≃
      Σ p : {p : Nat.Partition n // ∀ a ∈ p.parts, ¬ ℓ ∣ a}, p.1.parts.toFinset.powerset where
  toFun O := ⟨⟨O.1.toPartition, O.2⟩, ⟨O.1.overlines, mem_powerset.mpr O.1.overlines_subset⟩⟩
  invFun x := ⟨⟨x.1.1, x.2.1, mem_powerset.mp x.2.2⟩, x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each ℓ-regular partition with `r` distinct part sizes underlies `2 ^ r` ℓ-regular
overpartitions (Alanazi and Saikia, Lemma 1). -/
private theorem count_eq_sum (ℓ n : ℕ) :
    regularOverpartitionCount ℓ n =
      ∑ p : Nat.Partition n with ∀ a ∈ p.parts, ¬ ℓ ∣ a, 2 ^ #p.parts.toFinset := by
  rw [regularOverpartitionCount, Nat.card_congr (regularEquiv ℓ n), Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, card_powerset]
  exact (sum_subtype _ (by simp) (fun p : Nat.Partition n => 2 ^ #p.parts.toFinset)).symm

/-- The partition of `n` into `n / a` parts equal to `a`, for a positive divisor `a` of `n`. -/
private def single (n a : ℕ) (ha : a ∣ n) (ha0 : 0 < a) : Nat.Partition n where
  parts := Multiset.replicate (n / a) a
  parts_pos hi := by rw [Multiset.eq_of_mem_replicate hi]; exact ha0
  parts_sum := by rw [Multiset.sum_replicate, smul_eq_mul, Nat.div_mul_cancel ha]

/-- For `n ≠ 0`, the ℓ-regular partitions of `n` with a single part size correspond to the
divisors of `n` that are not divisible by `ℓ`. -/
private theorem card_single (ℓ n : ℕ) (hn : n ≠ 0) :
    #{p : Nat.Partition n | (∀ a ∈ p.parts, ¬ ℓ ∣ a) ∧ #p.parts.toFinset = 1} =
      #{a ∈ n.divisors | ¬ ℓ ∣ a} := by
  symm
  refine card_bij (fun a ha => single n a (Nat.dvd_of_mem_divisors (mem_filter.1 ha).1)
    (Nat.pos_of_mem_divisors (mem_filter.1 ha).1)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨had, hla⟩ := mem_filter.1 ha
    have hpos : 0 < n / a := Nat.div_pos (Nat.divisor_le had) (Nat.pos_of_mem_divisors had)
    simp only [mem_filter, mem_univ, true_and, single]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [Multiset.eq_of_mem_replicate hx]
      exact hla
    · rw [card_eq_one]
      refine ⟨a, ?_⟩
      ext x
      simp [hpos.ne']
  · intro a ha b hb hab
    have had := (mem_filter.1 ha).1
    have hpos : 0 < n / a := Nat.div_pos (Nat.divisor_le had) (Nat.pos_of_mem_divisors had)
    have h := congrArg Nat.Partition.parts hab
    simp only [single] at h
    have hmem : a ∈ Multiset.replicate (n / a) a := Multiset.mem_replicate.2 ⟨hpos.ne', rfl⟩
    rw [h] at hmem
    exact Multiset.eq_of_mem_replicate hmem
  · intro p hp
    obtain ⟨hreg, hone⟩ := (mem_filter.1 hp).2
    obtain ⟨a, ha⟩ := card_eq_one.1 hone
    have hall : ∀ x ∈ p.parts, x = a := by
      intro x hx
      have hx' : x ∈ p.parts.toFinset := Multiset.mem_toFinset.2 hx
      rw [ha] at hx'
      exact mem_singleton.1 hx'
    have hamem : a ∈ p.parts := by
      have ha' : a ∈ p.parts.toFinset := by
        rw [ha]
        exact mem_singleton_self a
      exact Multiset.mem_toFinset.1 ha'
    have hrep : p.parts = Multiset.replicate (Multiset.card p.parts) a :=
      Multiset.eq_replicate_card.2 hall
    have hsum : Multiset.card p.parts * a = n := by
      have hs := p.parts_sum
      rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hs
      simpa using hs
    have hapos : 0 < a := p.parts_pos hamem
    have hdvd : a ∣ n := Dvd.intro_left _ hsum
    refine ⟨a, mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hdvd, hn⟩, hreg a hamem⟩, ?_⟩
    apply Nat.Partition.ext
    simp only [single]
    rw [Nat.div_eq_of_eq_mul_left hapos hsum.symm, ← hrep]

/-- For `n ≠ 0`, the number of ℓ-regular overpartitions of `n` is congruent modulo `4` to twice
the number of divisors of `n` that are not divisible by `ℓ` (Alanazi and Saikia, Theorem 1 with
`k = 2`). -/
private theorem count_modEq (ℓ n : ℕ) (hn : n ≠ 0) :
    regularOverpartitionCount ℓ n ≡ 2 * #{a ∈ n.divisors | ¬ ℓ ∣ a} [MOD 4] := by
  rw [count_eq_sum, ← card_single ℓ n hn, ← filter_filter,
    ← sum_filter_add_sum_filter_not _ (fun p : Nat.Partition n => #p.parts.toFinset = 1)]
  set S := ({p : Nat.Partition n | ∀ a ∈ p.parts, ¬ ℓ ∣ a} : Finset (Nat.Partition n))
  have h1 : ∑ p ∈ S with #p.parts.toFinset = 1, 2 ^ #p.parts.toFinset =
      2 * #{p ∈ S | #p.parts.toFinset = 1} := by
    rw [sum_congr rfl (fun p hp => by rw [(mem_filter.1 hp).2, pow_one]), sum_const,
      smul_eq_mul, mul_comm]
  have h2 : 4 ∣ ∑ p ∈ S with ¬ #p.parts.toFinset = 1, 2 ^ #p.parts.toFinset := by
    apply dvd_sum
    intro p hp
    have hne : #p.parts.toFinset ≠ 1 := (mem_filter.1 hp).2
    have hne0 : #p.parts.toFinset ≠ 0 := by
      intro h0
      rw [card_eq_zero, Multiset.toFinset_eq_empty] at h0
      apply hn
      rw [← p.parts_sum, h0, Multiset.sum_zero]
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ∣ 2 ^ #p.parts.toFinset := pow_dvd_pow 2 (by omega)
  rw [h1]
  calc _ ≡ 2 * #{p ∈ S | #p.parts.toFinset = 1} + 0 [MOD 4] :=
        (Nat.modEq_zero_iff_dvd.mpr h2).add_left _
    _ = _ := add_zero _

/-- A positive natural number that is not a perfect square has an even number of divisors: some
prime occurs to an odd power, which makes a factor of the divisor-count product even. -/
private theorem even_card_divisors {m : ℕ} (hm : m ≠ 0) (hsq : ¬ IsSquare m) :
    Even #m.divisors := by
  rw [Nat.isSquare_iff_even_factorization] at hsq
  push Not at hsq
  obtain ⟨p, hp, hodd⟩ := hsq
  have hmem : p ∈ m.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro h
    rw [h] at hodd
    exact Nat.not_odd_zero hodd
  rw [Nat.card_divisors hm, even_iff_two_dvd]
  exact (even_iff_two_dvd.mp hodd.add_one).trans (dvd_prod_of_mem _ hmem)

end regularOverpartition_mod_four_progression

open Finset regularOverpartition_mod_four_progression in
/-- The partition generating function with weight zero on multiples of `ℓ` and weight two
on all other part sizes counts `ℓ`-regular overpartitions in each degree `n`. -/
public theorem coeff_genFun_regularOverpartition (ℓ n : ℕ) :
    PowerSeries.coeff n (Nat.Partition.genFun (fun i _ => if ℓ ∣ i then (0 : ℤ) else 2)) =
      regularOverpartitionCount ℓ n := by
  rw [Nat.Partition.coeff_genFun, count_eq_sum, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  simp only [Finsupp.prod, Multiset.toFinsupp_support]
  split_ifs with h
  · rw [prod_congr rfl (g := fun _ => (2 : ℤ))
      (fun a ha => ite_eq_right (h a (Multiset.mem_toFinset.mp ha)))]
    simp
  · push Not at h
    obtain ⟨a, ha, hd⟩ := h
    exact prod_eq_zero (Multiset.mem_toFinset.mpr ha) (ite_eq_left hd)

open regularOverpartition_mod_four_progression in
/--
**$\ell$-regular overpartitions vanish modulo $4$ on progressions modulo $4\ell$.** For a
natural number $\ell$, let $A_\ell(m)$ be the number of overpartitions of $m$ with no part
divisible by $\ell$. Let $\ell \equiv 3 \pmod 4$, and let $n$ and $j$ be natural numbers with
$j \not\equiv (\ell - 3)/4 \pmod{\ell}$. Then $A_\ell(4\ell n + 4j + 3) \equiv 0 \pmod 4$.

Source: Murugan P and Fathima S. N, *Arithmetic Density of Certain ℓ-Regular Overpartitions*,
INTEGERS 25 (2025), Article A3, Theorem 6.
-/
public theorem regularOverpartition_mod_four_progression
    (ℓ n j : ℕ) (hℓ : Nat.ModEq 4 ℓ 3)
    (hj : ¬ Nat.ModEq ℓ j ((ℓ - 3) / 4)) :
    Nat.ModEq 4
      (regularOverpartitionCount ℓ (4 * ℓ * n + 4 * j + 3))
      0 := by
  have hℓ4 : ℓ % 4 = 3 := hℓ
  obtain ⟨r, hr⟩ : ∃ r, ℓ = 4 * r + 3 := ⟨ℓ / 4, by omega⟩
  have hm0 : 4 * ℓ * n + 4 * j + 3 ≠ 0 := by omega
  -- The condition on `j` says exactly that `ℓ` does not divide `4ℓn + 4j + 3`.
  have hℓm : ¬ ℓ ∣ 4 * ℓ * n + 4 * j + 3 := by
    intro h
    apply hj
    have h1 : ℓ ∣ 4 * j + 3 := by
      rw [add_assoc] at h
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_left ℓ 4) n)).mp h
    have h2 : 4 * j + 3 ≡ 4 * r + 3 [MOD ℓ] :=
      (Nat.modEq_zero_iff_dvd.mpr h1).trans (Nat.modEq_zero_iff_dvd.mpr (hr ▸ dvd_refl ℓ)).symm
    have hcop : Nat.gcd ℓ 4 = 1 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, hℓ4]
      rfl
    rw [show (ℓ - 3) / 4 = r by omega]
    exact Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel' 3 h2)
  -- A number congruent to `3` modulo `4` is not a perfect square.
  have hsq : ¬ IsSquare (4 * ℓ * n + 4 * j + 3) := by
    rintro ⟨k, hk⟩
    have hmod : (4 * ℓ * n + 4 * j + 3) % 4 = 3 := by
      rw [show 4 * ℓ * n + 4 * j + 3 = 4 * (ℓ * n + j) + 3 by ring]
      omega
    rw [hk, Nat.mul_mod] at hmod
    have hlt := Nat.mod_lt k (show 4 > 0 by norm_num)
    generalize k % 4 = t at hmod hlt
    interval_cases t <;> simp at hmod
  have h := count_modEq ℓ _ hm0
  have hfilter : {a ∈ (4 * ℓ * n + 4 * j + 3).divisors | ¬ ℓ ∣ a} =
      (4 * ℓ * n + 4 * j + 3).divisors :=
    Finset.filter_true_of_mem fun a ha hdvd => hℓm (hdvd.trans (Nat.dvd_of_mem_divisors ha))
  rw [hfilter] at h
  obtain ⟨c, hc⟩ := even_card_divisors hm0 hsq
  refine h.trans ?_
  rw [hc]
  exact Nat.modEq_zero_iff_dvd.mpr ⟨c, by ring⟩

end

namespace RegularOverpartitionFiniteProduct

open Finset Polynomial

private abbrev allowedParts (ℓ N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun k => ¬ ℓ ∣ k

private abbrev Choice (ℓ N : ℕ) := ↥(allowedParts ℓ N) → Bool × Fin (N + 1)

private def multiplicity {N : ℕ} (a : Bool × Fin (N + 1)) : ℕ := a.2.val + a.1.toNat

private def weight {ℓ N : ℕ} (c : Choice ℓ N) : ℕ :=
  ∑ k, k.val * multiplicity (c k)

private def partsOf {ℓ N : ℕ} (c : Choice ℓ N) : Multiset ℕ :=
  ∑ k, Multiset.replicate (multiplicity (c k)) k.val

private def overlinesOf {ℓ N : ℕ} (c : Choice ℓ N) : Finset ℕ :=
  (univ.filter fun k => (c k).1 = true).image Subtype.val

private theorem count_partsOf {ℓ N : ℕ} (c : Choice ℓ N) (k : allowedParts ℓ N) :
    (partsOf c).count k.val = multiplicity (c k) := by
  rw [partsOf, Multiset.count_sum', sum_eq_single_of_mem k (mem_univ k)]
  · simp
  · intro j _ hj
    have h : k.val ≠ j.val := fun h => hj (Subtype.ext h.symm)
    simp [Multiset.count_replicate, Ne.symm h]

private theorem mem_allowed_of_mem_partsOf {ℓ N k : ℕ} {c : Choice ℓ N}
    (hk : k ∈ partsOf c) : k ∈ allowedParts ℓ N := by
  by_contra hn
  have h : (partsOf c).count k = 0 := by
    rw [partsOf, Multiset.count_sum']
    apply sum_eq_zero
    intro j _
    have hne : k ≠ j.val := fun e => hn (e.symm ▸ j.property)
    simp [Multiset.count_replicate, Ne.symm hne]
  exact (Multiset.count_eq_zero.mp h) hk

private theorem mem_overlinesOf {ℓ N : ℕ} (c : Choice ℓ N) (k : allowedParts ℓ N) :
    k.val ∈ overlinesOf c ↔ (c k).1 = true := by
  simp only [overlinesOf, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨j, hj, h⟩ => (Subtype.ext h : j = k) ▸ hj, fun h => ⟨k, h, rfl⟩⟩

private abbrev Regular (ℓ n : ℕ) :=
  {O : Nat.Overpartition n // ∀ a ∈ O.toPartition.parts, ¬ ℓ ∣ a}

private theorem allowed_of_mem {ℓ N n : ℕ} (hn : n ≤ N) (O : Regular ℓ n) {k : ℕ}
    (hk : k ∈ O.1.toPartition.parts) : k ∈ allowedParts ℓ N :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨O.1.toPartition.parts_pos hk,
    (Nat.Partition.le_of_mem_parts hk).trans hn⟩, O.2 k hk⟩

private theorem sum_count_mul_eq {n : ℕ} (p : Nat.Partition n) :
    (∑ k ∈ p.parts.toFinset, p.parts.count k * k) = n := by
  simpa only [smul_eq_mul, p.parts_sum] using (Finset.sum_multiset_count p.parts).symm

private theorem count_le_weight {n k : ℕ} (p : Nat.Partition n) : p.parts.count k ≤ n := by
  by_cases h : k ∈ p.parts
  · calc
      p.parts.count k ≤ p.parts.count k * k := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (p.parts.count k) (p.parts_pos h)
      _ ≤ ∑ j ∈ p.parts.toFinset, p.parts.count j * j :=
        single_le_sum (fun j _ => Nat.zero_le (p.parts.count j * j)) (Multiset.mem_toFinset.mpr h)
      _ = n := sum_count_mul_eq p
  · simp [Multiset.count_eq_zero_of_notMem h]

private def encodeChoice {ℓ N n : ℕ} (hn : n ≤ N) (O : Regular ℓ n) : Choice ℓ N := fun k =>
  let b : Bool := decide (k.val ∈ O.1.overlines)
  let m := O.1.toPartition.parts.count k.val
  (b, ⟨m - b.toNat, Nat.lt_succ_of_le ((Nat.sub_le ..).trans
    ((count_le_weight O.1.toPartition).trans hn))⟩)

private theorem count_encodeChoice {ℓ N n : ℕ} (hn : n ≤ N) (O : Regular ℓ n)
    (k : allowedParts ℓ N) :
    multiplicity (encodeChoice hn O k) = O.1.toPartition.parts.count k.val := by
  apply Nat.sub_add_cancel
  by_cases h : k.val ∈ O.1.overlines
  · simpa only [decide_eq_true h, Bool.toNat_true] using
      Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp (O.1.overlines_subset h))
  · simp [h]

private theorem weight_encodeChoice {ℓ N n : ℕ} (hn : n ≤ N) (O : Regular ℓ n) :
    weight (encodeChoice hn O) = n := by
  unfold weight
  calc
    (∑ k : allowedParts ℓ N, k.val * multiplicity (encodeChoice hn O k)) =
        ∑ k : allowedParts ℓ N, O.1.toPartition.parts.count k.val * k.val :=
      sum_congr rfl fun k _ => by rw [count_encodeChoice, Nat.mul_comm]
    _ = ∑ k ∈ allowedParts ℓ N, O.1.toPartition.parts.count k * k :=
      sum_coe_sort (allowedParts ℓ N) (fun k => O.1.toPartition.parts.count k * k)
    _ = ∑ k ∈ O.1.toPartition.parts.toFinset, O.1.toPartition.parts.count k * k := by
      symm
      apply sum_subset (fun _ h => allowed_of_mem hn O (Multiset.mem_toFinset.mp h))
      intro k _ hk
      simp [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hk)]
    _ = n := sum_count_mul_eq O.1.toPartition

private def decodeChoice {ℓ N n : ℕ} (c : {c : Choice ℓ N // weight c = n}) : Regular ℓ n :=
  ⟨{
    toPartition := {
      parts := partsOf c.val
      parts_pos := fun h => (mem_Icc.mp (mem_filter.mp (mem_allowed_of_mem_partsOf h)).1).1
      parts_sum := by
        change Multiset.sumAddMonoidHom (∑ k, Multiset.replicate (multiplicity (c.val k)) k.val) = n
        rw [map_sum]
        simpa only [Multiset.coe_sumAddMonoidHom, Multiset.sum_replicate, smul_eq_mul, mul_comm,
          weight] using c.property }
    overlines := overlinesOf c.val
    overlines_subset := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      apply Multiset.mem_toFinset.mpr
      rw [← Multiset.count_pos, count_partsOf]
      have h := (mem_filter.mp hj).2
      simp [multiplicity, h] },
    fun k h => (mem_filter.mp (mem_allowed_of_mem_partsOf (c := c.val) (k := k) h)).2⟩

private def choiceEquiv {ℓ N n : ℕ} (hn : n ≤ N) :
    {c : Choice ℓ N // weight c = n} ≃ Regular ℓ n where
  toFun := decodeChoice
  invFun O := ⟨encodeChoice hn O, weight_encodeChoice hn O⟩
  left_inv c := by
    apply Subtype.ext
    funext k
    have hb : (encodeChoice hn (decodeChoice c) k).1 = (c.val k).1 := by
      dsimp only [encodeChoice, decodeChoice]
      cases h : (c.val k).1
      · exact decide_eq_false (fun hm => Bool.noConfusion
          (h.symm.trans ((mem_overlinesOf c.val k).mp hm)))
      · exact decide_eq_true ((mem_overlinesOf c.val k).mpr h)
    apply Prod.ext hb
    apply Fin.ext
    have hparts : (decodeChoice c).1.toPartition.parts = partsOf c.val := rfl
    have hc := count_encodeChoice hn (decodeChoice c) k
    rw [hparts, count_partsOf] at hc
    simp only [multiplicity, hb] at hc
    exact Nat.add_right_cancel hc
  right_inv O := by
    apply Subtype.ext
    apply Nat.Overpartition.ext
    · apply Nat.Partition.ext
      apply Multiset.ext.mpr
      intro k
      dsimp only [decodeChoice]
      by_cases hk : k ∈ allowedParts ℓ N
      · exact (count_partsOf (encodeChoice hn O) ⟨k, hk⟩).trans (count_encodeChoice hn O ⟨k, hk⟩)
      · have hd : k ∉ partsOf (encodeChoice hn O) := fun h => hk (mem_allowed_of_mem_partsOf h)
        have ho : k ∉ O.1.toPartition.parts := fun h => hk (allowed_of_mem hn O h)
        rw [Multiset.count_eq_zero_of_notMem hd, Multiset.count_eq_zero_of_notMem ho]
    · ext k
      dsimp only [decodeChoice]
      by_cases hk : k ∈ allowedParts ℓ N
      · rw [mem_overlinesOf (encodeChoice hn O) ⟨k, hk⟩]
        exact ⟨of_decide_eq_true, decide_eq_true⟩
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨j, _, rfl⟩ := mem_image.mp h
          exact (hk j.property).elim
        · exact (hk (allowed_of_mem hn O (Multiset.mem_toFinset.mp (O.1.overlines_subset h)))).elim

private theorem factor_eq_sum (k N : ℕ) :
    ((1 : ℕ[X]) + X ^ k) * (∑ i ∈ range (N + 1), X ^ (k * i)) =
      ∑ a : Bool × Fin (N + 1), X ^ (k * multiplicity a) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_mul, one_mul, mul_sum]
  simp only [multiplicity, Bool.toNat_false, Bool.toNat_true, Nat.add_zero, Nat.mul_add,
    Nat.mul_one, pow_add, ← Fin.sum_univ_eq_sum_range]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem coeff_eq_choice_card (ℓ N n : ℕ) :
    (∏ k ∈ allowedParts ℓ N,
      (((1 : ℕ[X]) + X ^ k) * ∑ i ∈ range (N + 1), X ^ (k * i))).coeff n =
      Nat.card {c : Choice ℓ N // weight c = n} := by
  classical
  simp_rw [factor_eq_sum]
  rw [← prod_coe_sort, Fintype.prod_sum]
  simp_rw [prod_pow_eq_pow_sum]
  rw [finsetSum_coeff, Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    (∑ c : Choice ℓ N, (X ^ (∑ k, k.val * multiplicity (c k)) : ℕ[X]).coeff n) =
        ∑ c : Choice ℓ N, if weight c = n then 1 else 0 := by
      apply sum_congr rfl
      intro c _
      rw [coeff_X_pow]
      exact ite_cond_congr (propext (show n = weight c ↔ weight c = n from eq_comm))
    _ = _ := sum_boole _ _

end RegularOverpartitionFiniteProduct

open Finset RegularOverpartitionFiniteProduct in
/--
**Truncated generating function for $\ell$-regular overpartitions.** Let $\ell \ge 1$, $N$ and
$n \le N$ be natural numbers, and let $A_\ell(n)$ be the number of overpartitions of $n$ with no
part divisible by $\ell$. Then the coefficient of $X^n$ in the polynomial
$$\prod_{1 \le k \le N,\ \ell \nmid k} \Big((1 + X^k) \sum_{i=0}^{N} X^{ki}\Big) \in \mathbb{N}[X]$$
equals $A_\ell(n)$.

This is a finite-polynomial form of the generating function
$\sum_{n \ge 0} A_\ell(n) q^n = \prod_{k \ge 1,\ \ell \nmid k} (1 + q^k)/(1 - q^k)$: each
geometric series is cut off at $i = N$, and only coefficients up to degree $N$ are compared.

Source: Murugan P and Fathima S. N, *Arithmetic Density of Certain ℓ-Regular Overpartitions*,
INTEGERS 25 (2025), Article A3, Identity (1).
-/
public theorem regularOverpartitionCount_eq_coeff_truncatedProduct
    (ℓ N n : ℕ) (hℓ : 1 ≤ ℓ) (hn : n ≤ N) :
    (∏ k ∈ (Finset.Icc 1 N).filter (fun k => ¬ ℓ ∣ k),
      (((1 : Polynomial ℕ) + Polynomial.X ^ k) *
        ∑ i ∈ Finset.range (N + 1), Polynomial.X ^ (k * i))).coeff n =
      regularOverpartitionCount ℓ n := by
  -- The coefficient counts choices of unmarked multiplicities and one overline bit per size.
  -- Any part in an overpartition of `n` and any such multiplicity is bounded by `N`.
  cases ℓ with
  | zero => omega
  | succ ℓ =>
      exact (coeff_eq_choice_card (ℓ + 1) N n).trans (Nat.card_congr (choiceEquiv hn))

end MetaMathlibExt
