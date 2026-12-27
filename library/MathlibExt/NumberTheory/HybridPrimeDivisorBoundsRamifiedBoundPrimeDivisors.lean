/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import MathlibExt.NumberTheory.Cyclotomic.CommonPrimeDivisorEvalPow
public import MathlibExt.NumberTheory.Cyclotomic.ComposedFactorization
public import MathlibExt.NumberTheory.Cyclotomic.PrimeDivisorCongruence
public import MathlibExt.NumberTheory.Cyclotomic.PrimePowerDivisibility
public import MathlibExt.NumberTheory.Cyclotomic.TwoPowRamifiedBound
public import MathlibExt.NumberTheory.HybridPrimeDivisorBoundsHybridBoundPrimeDivisors
public import MathlibExt.NumberTheory.HybridPrimeDivisorBoundsPrimeHybridBound
public import MathlibExt.NumberTheory.HybridPrimeDivisorBoundsLtSixteenIffProdFirstPrimesLt
import Mathlib.NumberTheory.Multiplicity

/-!
# Ramified bound for prime divisors

`MetaMathlibExt.ramified_bound_prime_divisors` groups each prime divisor `q` of `x ^ n - 1`
by the largest prime factor of `n` dividing `q - 1`, with a separate class if there is none.
For each prefix of the prime powers in `n`, it bounds a product of class representatives
by the corresponding power of `x` minus one. If the specified prime divides `x ^ n - 1`,
the product accounts for its extra multiplicity. Otherwise the product skips that prime.

## References

* [Gustav Kjærbye Bagger, *Hybrid Bounds for Prime Divisors* (Theorem 2)][bagger2026hybrid]
-/

namespace MetaMathlibExt

open Finset

-- Compare ranks in the finite sample with ranks in the whole class.
private theorem sample_bounds {P : ℕ → Prop} (S : Finset ℕ)
    (hS : ∀ q ∈ S, P q) :
    (∀ i < S.card, P (Nat.nth P i)) ∧
      ∏ i ∈ range S.card, Nat.nth P i ≤ ∏ q ∈ S, q := by
  classical
  let Q : ℕ → Prop := fun q => q ∈ S
  have hfin : (Set.ofPred Q).Finite := S.finite_toSet
  have heq : hfin.toFinset = S := by ext; simp [Q]
  have valid : ∀ i < S.card, ∀ h : (Set.ofPred Q).Finite, i < h.toFinset.card := by
    intro i hi h
    rwa [heq]
  constructor
  · intro i hi
    refine Nat.nth_mem i fun h => hi.trans_le (card_le_card ?_)
    intro q hq
    exact h.mem_toFinset.mpr (hS q hq)
  have enum : ∏ i ∈ range S.card, Nat.nth Q i = ∏ q ∈ S, q := by
    refine prod_bij (fun i _ => Nat.nth Q i) (fun i hi =>
      Nat.nth_mem i (valid i (mem_range.mp hi))) ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj e
      rw [← Nat.count_nth (valid i (mem_range.mp hi)), e, Nat.count_nth (valid j (mem_range.mp hj))]
    · intro q hq
      have hlt := (Nat.count_lt_card hfin hq).trans_eq (congrArg card heq)
      exact ⟨Nat.count Q q, mem_range.mpr hlt, Nat.nth_count (p := Q) hq⟩
  rw [← enum]
  refine prod_le_prod fun i hi => ?_
  have hq : Q (Nat.nth Q i) := Nat.nth_mem i (valid i (mem_range.mp hi))
  have hP := hS _ hq
  have hcount : i ≤ Nat.count P (Nat.nth Q i) := by
    conv_lhs => rw [← Nat.count_nth (valid i (mem_range.mp hi))]
    exact Nat.count_mono_left fun q _ => hS q
  exact (Nat.nth_le_nth' hcount (fun hf => Nat.count_lt_card hf hP)).trans_eq
    (Nat.nth_count hP)

-- Raising to the q-th power contributes a factor of q from the geometric sum.
private theorem lift_factor {q y : ℕ} (hy : 1 ≤ y) (h : q ∣ y - 1) (a : ℕ) :
    q ^ (a + 1) ∣ y ^ (q ^ a) - 1 := by
  have hd : (q : ℤ) ∣ (y : ℤ) - 1 := by
    simpa only [Nat.cast_sub hy, Nat.cast_one] using (Int.natCast_dvd_natCast.mpr h)
  suffices (q : ℤ) ^ (a + 1) ∣ (y : ℤ) ^ (q ^ a) - 1 by
    rw [← Int.natCast_dvd_natCast, Nat.cast_sub (Nat.one_le_pow _ _ hy)]
    simpa only [Nat.cast_pow, Nat.cast_one]
  induction a with
  | zero => simpa using hd
  | succ a ih =>
    have hq := dvd_trans (dvd_pow_self (q : ℤ) (Nat.succ_ne_zero a)) ih
    rw [pow_succ q a, pow_mul, ← geom_sum_mul, pow_succ (q : ℤ) (a + 1), mul_comm]
    exact mul_dvd_mul (by simpa using dvd_geom_sum₂_self hq) ih

-- The omitted prime powers are coprime to q - 1, so Fermat removes them all at once.
private theorem restrict_exponent {x q u v : ℕ} (hx : 1 < x) (hq : q.Prime)
    (he : u * v ≠ 0) (hd : q ∣ x ^ (u * v) - 1) (hc : u.Coprime (q - 1)) :
    q ∣ x ^ v - 1 := by
  have hpos (d : ℕ) : 1 ≤ x ^ d := Nat.one_le_pow _ _ hx.le
  have hcop : x.Coprime q := by
    apply (hq.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hpow := dvd_pow h he
    have hone := Nat.dvd_sub hpow hd
    rw [Nat.sub_sub_self (hpos _)] at hone
    exact hq.not_dvd_one hone
  have hf := (Nat.modEq_iff_dvd' (hpos (q - 1))).mp
    (Nat.ModEq.pow_card_sub_one_eq_one hq hcop).symm
  have hg := Nat.dvd_gcd hd hf
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
  have hv : (u * v).gcd (q - 1) ∣ v :=
    (hc.symm.of_dvd_left (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)
  exact hg.trans ((Nat.pow_sub_one_dvd_pow_sub_one_iff hx).mpr hv)

-- The greatest admissible index gives a total partition, with zero as the default.
private def block (m : ℕ) (p : ℕ → ℕ) (q : ℕ) : ℕ :=
  Nat.findGreatest (fun j => Nat.ModEq (p j) q 1) m

private def inClass (m : ℕ) (p : ℕ → ℕ) (j q : ℕ) : Prop :=
  q.Prime ∧ (j = 0 ∨ Nat.ModEq (p j) q 1) ∧
    ∀ s ∈ Ioc j m, ¬ Nat.ModEq (p s) q 1

private theorem block_iff {m j q : ℕ} {p : ℕ → ℕ} (hj : j ≤ m) (hq : q.Prime) :
    block m p q = j ↔ inClass m p j q := by
  rw [block, Nat.findGreatest_eq_iff]
  simp only [inClass, hq, hj, true_and, mem_Ioc, and_imp]
  by_cases h : j = 0 <;> simp [h]

private theorem prime_product_dvd {z : ℕ} (hz : 1 < z) {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ q ∣ z - 1) :
    ∏ q ∈ S, q ∣ z - 1 := by
  have hsub : S ⊆ (z - 1).primeFactors := fun q h =>
    Nat.mem_primeFactors.mpr ⟨(hS q h).1, (hS q h).2, (Nat.sub_pos_of_lt hz).ne'⟩
  exact dvd_trans (prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd (z - 1))

-- The product already contains q once. Separate it before lifting its multiplicity.
private theorem extra_factor_dvd {x q e a : ℕ} (hx : 1 < x) (hq : q.Prime) (he : e ≠ 0)
    (ha : q ^ a ∣ e) {S : Finset ℕ} (hmem : q ∈ S)
    (hS : ∀ r ∈ S, r.Prime ∧ r ∣ x ^ e - 1) :
    q ^ a * ∏ r ∈ S, r ∣ x ^ e - 1 := by
  have hd := (hS q hmem).2
  obtain ⟨v, rfl⟩ := ha
  have hc : (q ^ a).Coprime (q - 1) :=
    ((Nat.coprime_self_sub_right hq.one_le).mpr (Nat.coprime_one_right q)).pow_left a
  have hbase := restrict_exponent hx hq he hd hc
  have hpow : q ^ (a + 1) ∣ x ^ (q ^ a * v) - 1 := by
    rw [mul_comm, pow_mul]
    exact lift_factor (Nat.one_le_pow _ _ hx.le) hbase a
  have hc' : q.Coprime (∏ r ∈ S.erase q, r) :=
    Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hq (hS r (mem_of_mem_erase hr)).1).mpr (ne_of_mem_erase hr).symm
  have hd' := prime_product_dvd (one_lt_pow₀ hx he) (S := S.erase q)
    (fun r hr => hS r (mem_of_mem_erase hr))
  rw [← mul_prod_erase S _ hmem, ← mul_assoc, ← pow_succ]
  exact (hc'.pow_left _).mul_dvd_of_dvd_of_dvd hpow hd'

private theorem prefix_factors {m t x : ℕ} {p a : ℕ → ℕ}
    (hp : ∀ i ∈ Icc 1 m, (p i).Prime) (hx : 1 < x) (ht : t ≤ m)
    {q : ℕ} (hq : q ∈ (x ^ (∏ i ∈ Icc 1 m, p i ^ a i) - 1).primeFactors)
    (hb : block m p q ≤ t) :
    q.Prime ∧ q ∣ x ^ (∏ i ∈ Icc 1 t, p i ^ a i) - 1 := by
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hq
  have hsub : Icc 1 t ⊆ Icc 1 m := Icc_subset_Icc_right ht
  have he : (∏ i ∈ Icc 1 m, p i ^ a i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hp i hi).ne_zero
  rw [← prod_sdiff hsub] at hd he
  refine ⟨hprime, restrict_exponent hx hprime he hd (Nat.Coprime.prod_left ?_)⟩
  intro i hi
  obtain ⟨hi, hnot⟩ := mem_sdiff.mp hi
  apply Nat.Coprime.pow_left
  apply (hp i hi).coprime_iff_not_dvd.mpr
  intro h
  have hmod := ((Nat.modEq_iff_dvd' hprime.one_le).mpr h).symm
  have hi' : i ≤ block m p q := Nat.le_findGreatest (mem_Icc.mp hi).2 hmod
  exact hnot (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, hi'.trans hb⟩)

-- Inserting the missing prime supplies one more rank. Cancel it from both products.
private theorem skip_bound {P : ℕ → Prop} {q b : ℕ} {S : Finset ℕ}
    (hs : ∀ r ∈ S, P r) (hq : P q) (h : q ∉ S) (hb : Nat.nth P b = q)
    (hpos : 0 < q) :
    P (Nat.nth P S.card) ∧
      (b < S.card → ∏ i ∈ (range (S.card + 1)).erase b, Nat.nth P i ≤ ∏ r ∈ S, r) := by
  have hAll : ∀ r ∈ insert q S, P r := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact hq
    · exact hs r hr
  have hbound := sample_bounds (insert q S) hAll
  rw [card_insert_of_notMem h, prod_insert h] at hbound
  refine ⟨hbound.1 _ (Nat.lt_succ_self _), fun hlt => ?_⟩
  have he := mul_prod_erase (range (S.card + 1)) (Nat.nth P)
    (mem_range.mpr (Nat.lt_succ_of_lt hlt))
  rw [hb] at he
  exact le_of_mul_le_mul_left (he.le.trans hbound.2) hpos

@[expose] public section

open Polynomial

/-- The ramified bound. Let `n = ∏_{i=1}^m p_i^{a_i}` with primes `p_1 < ⋯ < p_m` (the ordering
the source fixes at the start of its Section 5), `x > 1`, `ω_n = ω(x^n - 1)`, and, with
`p_0 := 1`, let `r_{i,j}` be the `i`-th element (`Nat.nth`, `0`-indexed here) of
`Π^j = {ρ prime : ρ ≡ 1 (mod p_j), ρ ≢ 1 (mod p_s) for j < s ≤ m}`. Fix a prime factor `p_α` of
`n` and write `p_α = r_{b,τ}` with `τ ≤ m`. As in `hybrid_bound_prime_divisors`, the source's
`x ≥ min_{k_0 + ⋯ + k_m = ω_n} max_t (1 + ∏_{j ≤ t} δ_α(j) ∏_{i ≤ k_j} r_{i,j})^{T(t)}` is stated
as the existence of a composition `k` (parts in `ℕ`, not `ℤ⁺`) meeting every bound after raising
to the power `∏_{s ≤ t} p_s^{a_s}`. The factors `δ_α(j)` are applied to the block products: if
`p_α ∣ x^n - 1`, block `τ` with `k_τ < b` (`1`-indexed in the source, `k_τ ≤ b` here) has its
largest factor `r_{k_τ,τ}` replaced by `p_α`, and block `α` gains the factor `p_α^{a_α}`; if
`p_α ∤ x^n - 1`, block `τ` with `k_τ ≥ b` drops `p_α` and takes the next element instead. In
the divisible case the composition also has `k_τ > 0` (the source's `δ_α(τ)` is undefined at
`k_τ = 0`). The source's worked example (`n = 3`, `ω_3 = 10`: `x ≥ 4387` if `3 ∣ x^3 - 1`,
`x ≥ 5423` otherwise) is reproduced exactly by this reading. Definitions follow the arXiv version
(arXiv:2412.00010), whose statement matches the journal record. The source's factors are
all primes, and since `Nat.nth` returns `0` past the end of a finite set, the statement
requires every factor to be a genuine (positive) element of its prime class.

Source: Gustav Kjærbye Bagger, *Hybrid Bounds for Prime Divisors*, INTEGERS 26 (2026),
Article A95, Theorem 2 (`integers-2026-A95-thm-2`). -/
public theorem ramified_bound_prime_divisors (m : ℕ) (p a : ℕ → ℕ)
    (hp : ∀ i ∈ Finset.Icc 1 m, (p i).Prime) (hmono : StrictMonoOn p (Finset.Icc 1 m))
    (ha : ∀ i ∈ Finset.Icc 1 m, 0 < a i) {x : ℕ} (hx : 1 < x) {α : ℕ}
    (hα : α ∈ Finset.Icc 1 m) :
    let n := ∏ i ∈ Finset.Icc 1 m, p i ^ a i
    let r : ℕ → ℕ → ℕ := fun j i => Nat.nth (fun ρ => ρ.Prime ∧
      (j = 0 ∨ Nat.ModEq (p j) ρ 1) ∧ ∀ s ∈ Finset.Ioc j m, ¬ Nat.ModEq (p s) ρ 1) i
    let R : ℕ → ℕ → ℕ := fun j k => ∏ i ∈ Finset.range k, r j i
    ∀ τ ≤ m, ∀ b, r τ b = p α →
      ∃ k : ℕ → ℕ, ∑ j ∈ Finset.range (m + 1), k j = (x ^ n - 1).primeFactors.card ∧
        (∀ j ≤ m, ∀ i < k j, 0 < r j i) ∧
        if p α ∣ x ^ n - 1 then
          0 < k τ ∧ ∀ t ≤ m,
            1 + ∏ j ∈ Finset.range (t + 1),
                (if j = τ then (if k τ ≤ b then p α * R τ (k τ - 1) else R τ (k τ))
                  else if j = α then p α ^ a α * R α (k α) else R j (k j)) ≤
              x ^ ∏ s ∈ Finset.Icc 1 t, p s ^ a s
        else
          0 < r τ (k τ) ∧ ∀ t ≤ m,
            1 + ∏ j ∈ Finset.range (t + 1),
                (if j = τ ∧ b < k τ then ∏ i ∈ (Finset.range (k τ + 1)).erase b, r τ i
                  else R j (k j)) ≤
              x ^ ∏ s ∈ Finset.Icc 1 t, p s ^ a s
    := by
  intro n r R τ hτ b hb
  let E := fun t => ∏ i ∈ Icc 1 t, p i ^ a i
  let D := (x ^ n - 1).primeFactors
  let S := fun j => D.filter (fun q => block m p q = j)
  let k := fun j => (S j).card
  let B := fun j => ∏ q ∈ S j, q
  have hE (t) (ht : t ≤ m) : E t ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    have him := Icc_subset_Icc_right ht hi
    exact (one_lt_pow₀ (hp i him).one_lt (ha i him).ne').ne_zero
  have hpos (t) (ht : t ≤ m) : 1 < x ^ E t := one_lt_pow₀ hx (hE t ht)
  have hmap : Set.MapsTo (block m p) D (range (m + 1)) :=
    fun _ _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.findGreatest_le _))
  have hs (j) (hj : j ≤ m) : ∀ q ∈ S j, inClass m p j q := by
    intro q hq
    obtain ⟨hd, he⟩ := mem_filter.mp hq
    exact (block_iff hj (Nat.prime_of_mem_primeFactors hd)).mp he
  have hR (j) (hj : j ≤ m) : R j (k j) ≤ B j := (sample_bounds _ (hs j hj)).2
  refine ⟨k, (card_eq_sum_card_fiberwise hmap).symm, ?_, ?_⟩
  · intro j hj i hi
    exact ((sample_bounds _ (hs j hj)).1 i hi).1.pos
  have hprime := hp α hα
  have hc : inClass m p τ (p α) := by
    have hn : Nat.nth (inClass m p τ) b = p α := hb
    exact hn ▸ Nat.nth_mem_of_ne_zero (hn.trans_ne hprime.ne_zero)
  have hblock := (block_iff hτ hprime).mpr hc
  have hlt : τ < α := by
    by_contra! h
    have hi : τ ∈ Icc 1 m := mem_Icc.mpr ⟨(mem_Icc.mp hα).1.trans h, hτ⟩
    have hmod := hc.2.1.resolve_left (Nat.ne_of_gt (mem_Icc.mp hi).1)
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hprime.one_lt)
      ((Nat.modEq_iff_dvd' hprime.one_le).mp hmod.symm)
    exact (hmono.monotoneOn hα hi h).not_gt
      (hle.trans_lt (Nat.sub_lt hprime.pos Nat.one_pos))
  let U := fun t => D.filter (fun q => block m p q ∈ range (t + 1))
  have hU (t) (ht : t ≤ m) : ∀ q ∈ U t, q.Prime ∧ q ∣ x ^ E t - 1 := by
    intro q hq
    obtain ⟨hd, hmem⟩ := mem_filter.mp hq
    exact prefix_factors hp hx ht hd (Nat.le_of_lt_succ (mem_range.mp hmem))
  have hB (t) : ∏ j ∈ range (t + 1), B j = ∏ q ∈ U t, q :=
    prod_fiberwise_eq_prod_filter D _ (block m p) (fun q => q)
  have ordinary (t) (ht : t ≤ m) : 1 + ∏ j ∈ range (t + 1), B j ≤ x ^ E t := by
    rw [hB, add_comm]
    exact Nat.add_le_of_le_sub (hpos t ht).le
      (Nat.le_of_dvd (Nat.sub_pos_of_lt (hpos t ht)) (prime_product_dvd (hpos t ht) (hU t ht)))
  split
  next hd =>
    have hmem : p α ∈ D :=
      Nat.mem_primeFactors.mpr ⟨hprime, hd, (Nat.sub_pos_of_lt (hpos m le_rfl)).ne'⟩
    have hτmem : p α ∈ S τ := mem_filter.mpr ⟨hmem, hblock⟩
    refine ⟨card_pos.mpr ⟨_, hτmem⟩, fun t ht => ?_⟩
    let w := fun j => if j = α then p α ^ a α else 1
    have weighted : 1 + ∏ j ∈ range (t + 1), w j * B j ≤ x ^ E t := by
      unfold w
      rw [prod_mul_distrib, prod_ite_eq']
      split
      next h =>
        have hat := Nat.le_of_lt_succ (mem_range.mp h)
        have hu : p α ∈ U t := mem_filter.mpr
          ⟨hmem, hblock ▸ mem_range.mpr (Nat.lt_succ_of_le (hlt.le.trans hat))⟩
        have hpow : p α ^ a α ∣ E t :=
          dvd_prod_of_mem _ (mem_Icc.mpr ⟨(mem_Icc.mp hα).1, hat⟩)
        rw [hB, add_comm]
        exact Nat.add_le_of_le_sub (hpos t ht).le
          (Nat.le_of_dvd (Nat.sub_pos_of_lt (hpos t ht))
            (extra_factor_dvd hx hprime (hE t ht) hpow hu (hU t ht)))
      next => simpa only [one_mul] using ordinary t ht
    refine le_trans (Nat.add_le_add_left (prod_le_prod ?_) 1) weighted
    intro j hj
    have hjm := (Nat.le_of_lt_succ (mem_range.mp hj)).trans ht
    by_cases hjτ : j = τ
    · subst j
      simp only [w, ite_true, ite_eq_right hlt.ne, one_mul]
      split
      · have herase := (sample_bounds ((S τ).erase (p α)) (P := inClass m p τ)
          (fun q hq => hs τ hτ q (mem_of_mem_erase hq))).2
        rw [card_erase_of_mem hτmem] at herase
        exact (Nat.mul_le_mul_left _ herase).trans_eq (mul_prod_erase (S τ) (fun q => q) hτmem)
      · exact hR τ hτ
    · rw [ite_eq_right hjτ]
      by_cases hjα : j = α
      · subst j
        simpa only [w, ite_true] using Nat.mul_le_mul_left (p α ^ a α) (hR α hjm)
      · simpa only [w, ite_eq_right hjα, one_mul] using hR j hjm
  next hd =>
    have hn : p α ∉ S τ := fun h => hd (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1)
    have hskip := skip_bound (hs τ hτ) hc hn hb hprime.pos
    refine ⟨hskip.1.1.pos, fun t ht => ?_⟩
    refine le_trans (Nat.add_le_add_left (prod_le_prod ?_) 1) (ordinary t ht)
    intro j hj
    split
    next h =>
      obtain ⟨rfl, hlt'⟩ := h
      exact hskip.2 hlt'
    next => exact hR j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans ht)

end

end MetaMathlibExt
