/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.NumberTheory.ArithmeticFunction.PrimeDistribution
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

/-!
# Shifted discrepancies of primes in residue classes

The signed error term `shiftDisc` in the residue class of $a$ modulo $q$ for the shifted values
$n + h$ with $N \le n < 2N$, weighted by the von Mangoldt function: its relation to the dyadic
discrepancy of Polymath8b's Elliott–Halberstam estimate, and its trivial bound.

Maynard's proof of his Lemma 5.2 bounds the error terms of his sieve sums by the error term
$E(N, q)$ of his display (5.16), which counts primes with the prime indicator over the unshifted
interval $N \le n < 2N$ and is $1$ plus a supremum of absolute errors, so $E(N, q) \ge 1$. The
signed, shifted von Mangoldt version here, which also weighs prime powers, subtracts the mean
over the classes coprime to $q$ and vanishes for $q = 1$, follows his method but is derived here.

## References

* [J. Maynard, *Small gaps between primes* (proof of Lemma 5.2, (5.16))][maynard2015smallgaps]
* [D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals containing many
  primes* (Claim 2.2)][polymath2014variants]
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open MathlibExt.NumberTheory.PrimeDistribution

/-- **Shifted discrepancy of primes in a residue class.** For natural numbers $N$, $h$, $q$ and $a$,
this is
$$\sum_{\substack{N \le n < 2N \\ n + h \equiv a \pmod{q}}} \Lambda(n + h) -
\frac{1}{\varphi(q)} \sum_{\substack{N \le n < 2N \\ \gcd(n + h, q) = 1}} \Lambda(n + h),$$
where $\Lambda$ is the von Mangoldt function and $\varphi$ is Euler's totient function. It is
signed, counts prime powers with their weight $\Lambda$, and is $0$ for $q = 1$. For $q = 0$,
Lean's conventions $m \bmod 0 = m$ and $1 / \varphi(0) = 1 / 0 = 0$ make it $\Lambda(a)$ if
$N + h \le a < 2N + h$ and $0$ otherwise.

Source: [J. Maynard, *Small gaps between primes* (proof of Lemma 5.2)][maynard2015smallgaps]; the
signed, shifted von Mangoldt version is derived here.

Source claims: Maynard's error term (5.16) is
$$E(N, q) = 1 + \sup_{\gcd(a, q) = 1} \Bigl|\sum_{\substack{N \le n < 2N \\ n \equiv a \pmod{q}}}
\chi_{\mathbb{P}}(n) - \frac{1}{\varphi(q)} \sum_{N \le n < 2N} \chi_{\mathbb{P}}(n)\Bigr|,$$
with the prime indicator $\chi_{\mathbb{P}}$, the unshifted interval and the mean over all $n$; it
is at least $1$, also for $q = 1$. -/
noncomputable def shiftDisc (N h q a : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico N (2 * N) with (n + h) % q = a % q, ArithmeticFunction.vonMangoldt (n + h) -
    (1 / (Nat.totient q : ℝ)) *
      ∑ n ∈ Finset.Ico N (2 * N) with Nat.Coprime (n + h) q, ArithmeticFunction.vonMangoldt (n + h)

/-- One term of a finite discrepancy. -/
private noncomputable def dTerm (q a m : ℕ) : ℝ :=
  (if m % q = a % q then ArithmeticFunction.vonMangoldt m else 0) -
    (if Nat.Coprime m q then ArithmeticFunction.vonMangoldt m else 0) / (Nat.totient q : ℝ)

private theorem shiftDisc_eq_sum (N h q a : ℕ) :
    shiftDisc N h q a = ∑ m ∈ Finset.Ico (N + h) (2 * N + h), dTerm q a m := by
  rw [← Finset.sum_Ico_add' (dTerm q a), shiftDisc, Finset.sum_filter, Finset.sum_filter,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [dTerm]
  split_ifs <;> ring

private theorem abs_dTerm_le {q : ℕ} (hq : 0 < q) (a m : ℕ) :
    |dTerm q a m| ≤ 2 * Real.log m := by
  have hφ : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := m)
  have hl := ArithmeticFunction.vonMangoldt_le_log (n := m)
  have hdiv : ArithmeticFunction.vonMangoldt m / (Nat.totient q : ℝ) ≤
      ArithmeticFunction.vonMangoldt m := div_le_self hΛ hφ
  have hdiv0 : 0 ≤ ArithmeticFunction.vonMangoldt m / (Nat.totient q : ℝ) := by positivity
  have hlog := Real.log_natCast_nonneg m
  rw [dTerm]
  calc _ ≤ |if m % q = a % q then ArithmeticFunction.vonMangoldt m else 0| +
        |(if Nat.Coprime m q then ArithmeticFunction.vonMangoldt m else 0) / (Nat.totient q : ℝ)| :=
          abs_sub _ _
    _ ≤ Real.log m + Real.log m := by
      gcongr
      · split_ifs <;> simp [abs_of_nonneg hΛ, hl, hlog]
      · split_ifs
        · rw [abs_of_nonneg hdiv0]; linarith
        · simp [hlog]
    _ = 2 * Real.log m := by ring

private theorem discrepancy_dyadic_eq_sum {M : ℕ} (hM : 0 < M) (q : ℕ+) (a : ℕ) :
    discrepancy (dyadicVonMangoldt (M : ℝ)) q a =
      ∑ m ∈ Finset.Icc M (2 * M), dTerm q a m := by
  have hx : (0 : ℝ) < M := by exact_mod_cast hM
  have hfl : ⌊2 * (M : ℝ)⌋₊ = 2 * M := by
    rw [show 2 * (M : ℝ) = ((2 * M : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hsupp : (dyadicVonMangoldt (M : ℝ)).support ⊆ Finset.Icc 1 (2 * M) := by
    rw [← hfl]; exact Finsupp.support_onFinset_subset
  rw [discrepancy, Finsupp.sum_of_support_subset _ hsupp _ (by intros; simp),
    Finsupp.sum_of_support_subset _ hsupp _ (by intros; simp), Finset.sum_div,
    ← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.Icc_subset_Icc_left (by omega)) ?_ ?_
  · intro m hm
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hm
    have : ¬ (M ≤ m ∧ (m : ℝ) ≤ 2 * M) := fun h ↦ hm.2 ⟨h.1, hm.1.2⟩
    simp [dyadicVonMangoldt_apply _ hx, this]
  · intro m hm
    rw [Finset.mem_Icc] at hm
    have h1 : 0 < m := by omega
    have h2 : (M : ℝ) ≤ m ∧ (m : ℝ) ≤ 2 * M := ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩
    simp [dyadicVonMangoldt_apply _ hx, h2, h1, dTerm]

private theorem abs_shiftDisc_sub_discrepancy_le {N : ℕ} (hN : 0 < N) (h : ℕ) (q : ℕ+)
    (a : ℕ) :
    |shiftDisc N h q a - discrepancy (dyadicVonMangoldt ((N : ℝ) + h)) q a| ≤
      2 * (h + 1) * Real.log (2 * N + 2 * h) := by
  have hx : ((N : ℝ) + h) = ((N + h : ℕ) : ℝ) := by push_cast; ring
  rw [hx, discrepancy_dyadic_eq_sum (by omega), shiftDisc_eq_sum,
    ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.sum_Ico_consecutive _ (show N + h ≤ 2 * N + h by omega)
      (show 2 * N + h ≤ (2 * (N + h) + 1) by omega), sub_add_cancel_left, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (2 * Real.log (2 * N + 2 * h)) fun m hm ↦ ?_).trans ?_
  · rw [Finset.mem_Ico] at hm
    refine (abs_dTerm_le q.pos a m).trans ?_
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hm1 : (m : ℝ) ≤ 2 * N + 2 * h := by exact_mod_cast (show m ≤ 2 * N + 2 * h by omega)
    gcongr
  · rw [Nat.card_Ico, nsmul_eq_mul]
    have : (2 * (N + h) + 1) - (2 * N + h) = h + 1 := by omega
    rw [this]; push_cast; ring_nf; rfl

private theorem discrepancy_mod (α : ℕ →₀ ℝ) (q : ℕ+) (a : ℕ) :
    discrepancy α q (a % q) = discrepancy α q a := by
  simp [discrepancy]

private theorem abs_discrepancy_le_primitive (α : ℕ →₀ ℝ) (q : ℕ+) {a : ℕ}
    (ha : Nat.Coprime a q) :
    |discrepancy α q a| ≤ primitiveDiscrepancy α q := by
  have := abs_discrepancy_le_primitiveDiscrepancy α q (ZMod.unitOfCoprime a ha)
  rwa [ZMod.coe_unitOfCoprime, ZMod.val_natCast, discrepancy_mod] at this

private theorem primitiveDiscrepancy_nonneg (α : ℕ →₀ ℝ) (q : ℕ+) :
    0 ≤ primitiveDiscrepancy α q :=
  (abs_nonneg _).trans (abs_discrepancy_le_primitiveDiscrepancy α q 1)

/-- **The shifted discrepancies are controlled by the averaged discrepancy.** Let $N \ge 1$, $h$,
$Q_0 \le Q$ be natural numbers and let $a : \mathbb{N} \to \mathbb{N}$ satisfy
$\gcd(a(q), q) = 1$ for every $q$. Then
$$\sum_{q = 1}^{Q_0} |E(N, h, q, a(q))| \le \sum_{q=1}^{Q} \Delta^*(\Lambda_{N + h}; q) +
Q_0 \cdot 2 (h + 1) \log(2N + 2h),$$
where $E$ is the shifted discrepancy `shiftDisc`, $\Lambda_x$ is the von Mangoldt function
restricted to the dyadic interval $[x, 2x]$ and $\Delta^*(\cdot\,; q)$ is the largest absolute
discrepancy in a residue class coprime to $q$. The two intervals $[N + h, 2N + h)$ and
$[N + h, 2N + 2h]$ differ by $h + 1$ integers.

Sources: [J. Maynard, *Small gaps between primes* (proof of Lemma 5.2,
(5.19)–(5.20))][maynard2015smallgaps], where the level of distribution controls the average of the
error terms (5.16) over the moduli; [D. H. J. Polymath, *Variants of the Selberg sieve, and bounded
intervals containing many primes* (Claim 2.2)][polymath2014variants] for the dyadic discrepancy.
This comparison of the shifted discrepancy with the dyadic one is derived here. -/
theorem sum_abs_shiftDisc_le_averagedDiscrepancy {N : ℕ} (hN : 0 < N) (h : ℕ) {Q₀ Q : ℕ}
    (hQ : Q₀ ≤ Q) (a : ℕ → ℕ) (ha : ∀ q, Nat.Coprime (a q) q) :
    ∑ q ∈ Finset.Icc 1 Q₀, |shiftDisc N h q (a q)| ≤
      averagedDiscrepancy (dyadicVonMangoldt ((N : ℝ) + h)) Q +
        Q₀ * (2 * (h + 1) * Real.log (2 * N + 2 * h)) := by
  set α := dyadicVonMangoldt ((N : ℝ) + h)
  set E := 2 * (h + 1) * Real.log (2 * N + 2 * h)
  have hterm : ∀ q ∈ Finset.Icc 1 Q₀, |shiftDisc N h q (a q)| ≤
      (if hq : 0 < q then primitiveDiscrepancy α ⟨q, hq⟩ else 0) + E := by
    intro q hq
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
    rw [dite_eq_left hq0]
    have h1 := abs_shiftDisc_sub_discrepancy_le hN h ⟨q, hq0⟩ (a q)
    have h2 := abs_discrepancy_le_primitive α ⟨q, hq0⟩ (a := a q) (ha q)
    have h3 := abs_sub_abs_le_abs_sub (shiftDisc N h q (a q)) (discrepancy α ⟨q, hq0⟩ (a q))
    simp only [PNat.mk_coe] at h1 h2
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  gcongr
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hQ) fun q _ _ ↦ ?_
  split_ifs
  · exact primitiveDiscrepancy_nonneg _ _
  · exact le_rfl

private theorem card_filter_shift_mod_le (N h : ℕ) {q : ℕ} (hq : 0 < q) (r : ℕ) :
    (((Finset.Ico N (2 * N)).filter (fun n ↦ (n + h) % q = r)).card : ℝ) ≤ N / q + 2 := by
  have hinj : Set.InjOn (fun n ↦ n / q)
      ((Finset.Ico N (2 * N)).filter (fun n ↦ (n + h) % q = r) : Set ℕ) := by
    intro m hm n hn hmn
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hm hn
    have hmod : m % q = n % q := Nat.ModEq.add_right_cancel' h (hm.2.trans hn.2.symm)
    rw [← Nat.div_add_mod m q, ← Nat.div_add_mod n q, hmod]
    simp only at hmn
    rw [hmn]
  have hmaps : ∀ n ∈ (Finset.Ico N (2 * N)).filter (fun n ↦ (n + h) % q = r),
      n / q ∈ Finset.Icc (N / q) (2 * N / q) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hn.1.1, Nat.div_le_div_right hn.1.2.le⟩
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Nat.card_Icc] at hcard
  have hle : N / q ≤ 2 * N / q := Nat.div_le_div_right (by omega)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((2 * N / q : ℕ) : ℝ) ≤ 2 * N / q := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * N) (n := q); push_cast at this; exact this
  have h2 : (N : ℝ) / q < (N / q : ℕ) + 1 := by
    rw [div_lt_iff₀ hq']
    exact_mod_cast (by linarith [Nat.div_add_mod N q, Nat.mod_lt N hq] : N < (N / q + 1) * q)
  calc _ ≤ (((2 * N / q + 1 - N / q : ℕ)) : ℝ) := by exact_mod_cast hcard
    _ = ((2 * N / q : ℕ) : ℝ) + 1 - (N / q : ℕ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
    _ ≤ _ := by
        have : 2 * (N : ℝ) / q = 2 * (N / q) := by ring
        linarith

/-- **Trivial bound for the shifted discrepancy.** For natural numbers $N$, $h$, $q \ge 1$ and $a$,
$$|E(N, h, q, a)| \le 2 \left(\frac{N}{\varphi(q)} + 1\right) \log(2N + 2h),$$
where $E$ is the shifted discrepancy `shiftDisc` and $\varphi$ is Euler's totient function. It
follows from $\Lambda(m) \le \log m$ and the upper bound $N/q + 2$ for the number of integers of
$[N, 2N)$ in one residue class modulo $q$.

Source: [J. Maynard, *Small gaps between primes* (proof of Lemma 5.2)][maynard2015smallgaps],
which uses the trivial bound $E(N, q) \ll N / \varphi(q)$ for the error term (5.16) before
display (5.20); this explicit bound for the signed, shifted von Mangoldt version is derived
here. -/
theorem abs_shiftDisc_le (N h : ℕ) {q : ℕ} (hq : 0 < q) (a : ℕ) :
    |shiftDisc N h q a| ≤ 2 * (N / Nat.totient q + 1) * Real.log (2 * N + 2 * h) := by
  set L := Real.log (2 * N + 2 * h)
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφq : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hΛ : ∀ n ∈ Finset.Ico N (2 * N), ArithmeticFunction.vonMangoldt (n + h) ≤ L := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    rcases Nat.eq_zero_or_pos (n + h) with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg (2 * N + 2 * h) |>.trans_eq (by push_cast; rfl)
    · apply Real.log_le_log (by exact_mod_cast h0)
      push_cast; exact_mod_cast (show n + h ≤ 2 * N + 2 * h by omega)
  have hL : 0 ≤ L := by
    simpa [L] using Real.log_natCast_nonneg (2 * N + 2 * h)
  have hS1 : ∑ n ∈ Finset.Ico N (2 * N) with (n + h) % q = a % q,
      ArithmeticFunction.vonMangoldt (n + h) ≤ (N / q + 2) * L := by
    refine (Finset.sum_le_card_nsmul _ _ L fun n hn ↦ hΛ n (Finset.mem_filter.mp hn).1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_filter_shift_mod_le N h hq _) hL
  have hS2 : ∑ n ∈ Finset.Ico N (2 * N) with Nat.Coprime (n + h) q,
      ArithmeticFunction.vonMangoldt (n + h) ≤ N * L := by
    refine (Finset.sum_le_card_nsmul _ _ L fun n hn ↦ hΛ n (Finset.mem_filter.mp hn).1).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hL
    have := Finset.card_filter_le (Finset.Ico N (2 * N)) (fun n ↦ Nat.Coprime (n + h) q)
    rw [Nat.card_Ico] at this
    exact_mod_cast this.trans (by omega)
  have hS1' : 0 ≤ ∑ n ∈ Finset.Ico N (2 * N) with (n + h) % q = a % q,
      ArithmeticFunction.vonMangoldt (n + h) :=
    Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  have hS2' : 0 ≤ ∑ n ∈ Finset.Ico N (2 * N) with Nat.Coprime (n + h) q,
      ArithmeticFunction.vonMangoldt (n + h) :=
    Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  have hNq : (N : ℝ) / q ≤ N / Nat.totient q := div_le_div_of_nonneg_left (by positivity) hφ hφq
  rw [shiftDisc, abs_le]
  have hT : (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.Ico N (2 * N) with Nat.Coprime (n + h) q,
      ArithmeticFunction.vonMangoldt (n + h) ≤ N / Nat.totient q * L := by
    rw [one_div_mul_eq_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hφ]
    exact hS2
  have hT' : 0 ≤ (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.Ico N (2 * N) with
      Nat.Coprime (n + h) q, ArithmeticFunction.vonMangoldt (n + h) := by positivity
  have : (N / q + 2) * L ≤ (N / Nat.totient q + 2) * L := by gcongr
  constructor <;> nlinarith

end MathlibExt.NumberTheory.MaynardSieve
