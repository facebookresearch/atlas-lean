/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.Chebyshev

/-!
# Increasing integers with decreasing largest prime factors (Erdős Problem 648)

Write `P(a)` for the largest prime factor of `a`. Split a chain at a cutoff `x`:
the terms with `P(a) ≤ x` have distinct primes and those with `P(a) > x` have distinct
cofactors below `n / x`. Conversely, for suitable `x`, take the primes in `(√n, x]` in
decreasing order and put a multiple of each into its own block of length `⌊x⌋`.
Chebyshev's bounds suffice for both estimates.

Problem credit: T. F. Bloom, Erdős Problems, Problem #648, https://www.erdosproblems.com/648
(not read; unverified); ulamai/UnsolvedMath v1.8.0, record UM-30006968 (`EP-648`), CC BY 4.0
(not read; unverified). Related statement: Formal Conjectures, `ErdosProblems/648.lean`
(not read; unverified). Here `P(a)` is `a.primeFactors.sup id`, which returns zero for `a ≤ 1`.
The proof estimates the order of growth, not an asymptotic equivalent.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DecreasingLargestPrimeFactorChainErdosProblem648Wanted

open Finset Filter Real

/-- `g(n)`: the largest `t` such that there are integers `2 ≤ a₁ < a₂ < ⋯ < a_t < n` with
`P(a₁) > P(a₂) > ⋯ > P(a_t)` (bounded by `n`). -/
noncomputable def decreasingPrimeFactorChain (n : ℕ) : ℕ :=
  sSup {t | ∃ a : Fin t → ℕ, StrictMono a ∧ (∀ i, 2 ≤ a i ∧ a i < n) ∧
    StrictAnti fun i => (a i).primeFactors.sup id}

/-- Erdős Problem 648, in the form of its solution: `g(n) ≍ (n / log n)^{1/2}`. -/
def decreasingPrimeFactorChainOrder : Prop :=
  Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (decreasingPrimeFactorChain n : ℝ))
    fun n => Real.sqrt (n / Real.log n)

-- On the part of the chain with large prime factors, count cofactors instead.
private lemma chain_le_primeCounting_add {n m k : ℕ} (hn : n ≤ (k + 1) * (m + 1)) :
    decreasingPrimeFactorChain n ≤ m.primeCounting + k := by
  apply csSup_le'
  rintro t ⟨a, ha, hb, hp⟩
  let p := fun i => (a i).primeFactors.sup id
  let q := fun i => a i / p i
  have hmem (i) : p i ∈ (a i).primeFactors := by
    obtain ⟨r, hr, he⟩ := exists_mem_eq_sup _ (Nat.nonempty_primeFactors.mpr (hb i).1) id
    unfold p
    rw [he]
    exact hr
  have hmul (i) : q i * p i = a i := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (hmem i))
  have hq : StrictMono q := by
    intro i j hij
    by_contra! h
    have hle : q j * p j ≤ q i * p i := Nat.mul_le_mul h (hp hij).le
    rw [hmul, hmul] at hle
    exact (ha hij).not_ge hle
  have hsmall : #{i | p i ≤ m} ≤ #m.primesLE := by
    refine card_le_card_of_injOn p ?_ hp.injective.injOn
    intro i hi
    exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hi).2, Nat.prime_of_mem_primeFactors (hmem i)⟩
  have hlarge : #{i | ¬p i ≤ m} ≤ #(Icc 1 k) := by
    refine card_le_card_of_injOn q ?_ hq.injective.injOn
    intro i hi
    refine mem_Icc.mpr ⟨?_, ?_⟩
    · by_contra! h
      have he := hmul i
      rw [show q i = 0 by omega, zero_mul] at he
      exact (show 0 < a i from lt_of_lt_of_le (by decide) (hb i).1).ne he
    · by_contra! h
      have hle := hn.trans (Nat.mul_le_mul h (lt_of_not_ge (mem_filter.mp hi).2))
      rw [hmul] at hle
      exact (hb i).2.not_ge hle
  have h := add_le_add hsmall hlarge
  rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin,
    Nat.primesLE_card_eq_primeCounting, Nat.card_Icc] at h
  simpa using h

-- Every prime in the set gets its own block `(i * m, (i+1) * m]`.
private lemma card_le_chain {n m : ℕ} (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ m ∧ n ≤ p * p) (hn : S.card * m < n) :
    S.card ≤ decreasingPrimeFactorChain n := by
  let p := fun i : Fin S.card => S.orderEmbOfFin rfl i.rev
  have hp (i) := hS (p i) (S.orderEmbOfFin_mem rfl i.rev)
  let q := fun i : Fin S.card => i.val * m / p i + 1
  let a := fun i => p i * q i
  have hlow (i : Fin S.card) : i.val * m < a i := Nat.lt_mul_div_succ _ (hp i).1.pos
  have hupp (i : Fin S.card) : a i ≤ (i.val + 1) * m := by
    dsimp only [a, q]
    rw [mul_add, mul_one, add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_div_le _ _) (hp i).2.1
  have han (i) : a i < n :=
    (hupp i).trans_lt ((Nat.mul_le_mul_right m i.isLt).trans_lt hn)
  have hmax (i) : (a i).primeFactors.sup id = p i := by
    have hq : q i < p i := Nat.lt_of_mul_lt_mul_left ((han i).trans_le (hp i).2.2)
    dsimp only [a]
    rw [Nat.primeFactors_mul (hp i).1.ne_zero (show q i ≠ 0 by simp [q]),
      (hp i).1.primeFactors, sup_union, sup_singleton, id_eq, sup_eq_left]
    exact Finset.sup_le_iff.mpr fun r hr => (Nat.le_of_mem_primeFactors hr).trans hq.le
  apply le_csSup
  · refine ⟨n, ?_⟩
    rintro t ⟨b, hb, hbn, _⟩
    have h : #(univ : Finset (Fin t)) ≤ #(range n) :=
      card_le_card_of_injOn b (fun i _ => mem_range.mpr (hbn i).2) hb.injective.injOn
    simpa using h
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i j hij
    exact (hupp i).trans_lt ((Nat.mul_le_mul_right m hij).trans_lt (hlow j))
  · intro i
    exact ⟨(hp i).1.two_le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)), han i⟩
  · simp only [hmax]
    exact (S.orderEmbOfFin rfl).strictMono.comp_strictAnti Fin.rev_strictAnti

-- Primes above √n remain the largest prime factors of their multiples below n.
private lemma primeCounting_le_chain_add {n m : ℕ} (hfit : m.primeCounting * m < n) :
    m.primeCounting ≤ decreasingPrimeFactorChain n + ⌊√(n : ℝ)⌋₊.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  refine card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (card_le_chain (m := m) _ ?_ ?_) _)
  · intro p hp
    obtain ⟨hpx, hpy⟩ := mem_sdiff.mp hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hpx
    refine ⟨hprime, hle, ?_⟩
    have hp' : √(n : ℝ) < p :=
      lt_of_not_ge fun h => hpy (Nat.mem_primesLE.mpr ⟨Nat.le_floor h, hprime⟩)
    have h := (Real.sqrt_le_iff.mp hp'.le).2
    rw [sq] at h
    exact_mod_cast h
  · rw [← Nat.primesLE_card_eq_primeCounting] at hfit
    exact (Nat.mul_le_mul_right m (card_le_card sdiff_subset)).trans_lt hfit

-- Coarse constants suffice; keep the logarithms on the prime-counting side.
private lemma primeCounting_bounds :
    ∀ᶠ x : ℝ in atTop, x / 4 ≤ (⌊x⌋₊.primeCounting : ℝ) * log x ∧
      (⌊x⌋₊.primeCounting : ℝ) * log x ≤ 4 * x := by
  filter_upwards [eventually_ge_atTop 4, Chebyshev.eventually_primeCounting_le
    (by norm_num : (0 : ℝ) < 1)] with x hx h
  have hm : 4 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; exact hx)
  have hm' : (1 : ℝ) < ⌊x⌋₊ := by exact_mod_cast (by omega : 1 < ⌊x⌋₊)
  constructor
  · calc
      x / 4 ≤ (⌊x⌋₊ : ℝ) * (1 - (2 : ℝ)⁻¹) := by linarith [Nat.lt_floor_add_one x]
      _ ≤ (⌊x⌋₊ : ℝ) * log 2 := by gcongr; exact one_sub_inv_le_log_of_pos (by norm_num)
      _ ≤ (⌊x⌋₊.primeCounting : ℝ) * log ⌊x⌋₊ :=
        (div_le_iff₀ (log_pos hm')).mp (Chebyshev.pi_ge_of_four_le hm)
      _ ≤ _ := by gcongr; exact Nat.floor_le (by linarith)
  · refine ((le_div_iff₀ (log_pos (by linarith : 1 < x))).mp h).trans ?_
    have h4 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

-- Take x = √(n log n) / 8. The two estimates on π(x) ensure that the blocks fit
-- and that there are enough primes left after discarding those at most √n.
private lemma eventually_chain_bounds :
    ∀ᶠ n : ℕ in atTop, (decreasingPrimeFactorChain n : ℝ) ≤ 9 * √(n / log n) ∧
      √(n / log n) ≤ 64 * (decreasingPrimeFactorChain n : ℝ) := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp primeCounting_bounds
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (512 ^ 2 : ℝ)),
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop b),
    eventually_gt_atTop 0] with n hlog hb' hn
  change (512 : ℝ) ^ 2 ≤ log n at hlog
  change b ≤ √(n : ℝ) at hb'
  have hl : 0 < log n := by linarith
  let s := √(n / log n)
  let x := s * log n / 8
  have hs : 0 < s := by unfold s; positivity
  have hx : 0 < x := by unfold x; positivity
  have hprod : 8 * s * x = n := by
    calc
      8 * s * x = s ^ 2 * log n := by unfold x; ring
      _ = n := by rw [show s ^ 2 = n / log n from sq_sqrt (by positivity), div_mul_cancel₀ _ hl.ne']
  have hsq : x ^ 2 = n * log n / 64 := by
    calc
      x ^ 2 = 8 * s * x * log n / 64 := by unfold x; ring
      _ = _ := by rw [hprod]
  have hyx : 64 * √(n : ℝ) ≤ x := by
    apply le_of_sq_le_sq _ hx.le
    rw [mul_pow, sq_sqrt (by positivity), hsq]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)]
  have hy : √(n : ℝ) ≤ x := by linarith [sqrt_nonneg (n : ℝ)]
  have hxn : x ≤ n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hsq]
    nlinarith [log_le_self (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨hx₁, hx₂⟩ := hb x (hb'.trans hy)
  have hπ : (⌊x⌋₊.primeCounting : ℝ) ≤ s := by
    have h := log_le_log (by positivity) hy
    rw [log_sqrt (by positivity)] at h
    apply le_of_mul_le_mul_right _ hl
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) ⌊x⌋₊.primeCounting),
      show x = s * log n / 8 from rfl]
  constructor
  · have hnk : n ≤ (⌊8 * s⌋₊ + 1) * (⌊x⌋₊ + 1) := by
      have he : (n : ℝ) ≤ (↑⌊8 * s⌋₊ + 1) * (↑⌊x⌋₊ + 1) :=
        hprod ▸ mul_le_mul (Nat.lt_floor_add_one _).le (Nat.lt_floor_add_one _).le hx.le
          (by positivity)
      exact_mod_cast he
    have h : (decreasingPrimeFactorChain n : ℝ) ≤
        (⌊x⌋₊.primeCounting : ℝ) + ⌊8 * s⌋₊ := by exact_mod_cast chain_le_primeCounting_add hnk
    linarith [Nat.floor_le (by positivity : 0 ≤ 8 * s)]
  · have hfit : ⌊x⌋₊.primeCounting * ⌊x⌋₊ < n := by
      have h : (⌊x⌋₊.primeCounting : ℝ) * ⌊x⌋₊ < n :=
        (mul_le_mul hπ (Nat.floor_le hx.le) (by positivity) hs.le).trans_lt
          (by linarith [show (0 : ℝ) < n by positivity])
      exact_mod_cast h
    have htotal : (⌊x⌋₊.primeCounting : ℝ) ≤
        decreasingPrimeFactorChain n + (⌊√(n : ℝ)⌋₊.primeCounting : ℝ) := by
      exact_mod_cast primeCounting_le_chain_add hfit
    have hπy := (hb _ hb').2
    rw [log_sqrt (by positivity)] at hπy
    have hπx := hx₁.trans (mul_le_mul_of_nonneg_left (log_le_log hx hxn) (by positivity))
    apply le_of_mul_le_mul_right _ hl
    linarith [mul_le_mul_of_nonneg_right htotal hl.le, show x = s * log n / 8 from rfl]

/-- **Order of the longest chain with decreasing largest prime factors.** For a natural number
$n$, let $g(n)$ be the greatest length of a strictly increasing sequence of integers in $[2,n)$
whose largest prime factors strictly decrease. Then $g(n) \asymp \sqrt{n / \log n}$: for all
sufficiently large $n$, $g(n)$ lies between two fixed positive multiples of $\sqrt{n / \log n}$.

Sources:
- T. F. Bloom, *Erdős Problems*, Problem #648, https://www.erdosproblems.com/648
  (not read; unverified).
- Order of growth: [S. Cambie, *On Erdős problem #648* (arXiv:2503.22691, 2025,
  abstract)][cambie2025erdos648preprint] (not read; unverified); [S. Cambie, *On Erdős problem
  #648*, Proc. Amer. Math. Soc. 153 (2025), pp. 3315–3317][cambie2025erdos648]
  (not read; unverified). -/
theorem decreasingPrimeFactorChainOrder_holds : decreasingPrimeFactorChainOrder := by
  constructor
  · apply Asymptotics.IsBigO.of_bound 9
    filter_upwards [eventually_chain_bounds] with n hn
    simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (sqrt_nonneg _)] using hn.1
  · apply Asymptotics.IsBigO.of_bound 64
    filter_upwards [eventually_chain_bounds] with n hn
    simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (sqrt_nonneg _)] using hn.2

end MathlibExt.NumberTheory.DecreasingLargestPrimeFactorChainErdosProblem648Wanted
