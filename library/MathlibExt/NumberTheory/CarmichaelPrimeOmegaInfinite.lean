/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CarmichaelPrimeOmegaRange
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Bertrand

/-!
# Infinitely many Carmichael numbers with a prime number of prime factors

Apply the prime pool construction twice. For sufficiently large `r`, take `r` primes at most
`2 ^ r`. Their product is at most `A = 2 ^ (r ^ 2)`, so Heath-Brown's bound lets us find `r ^ 3`
primes `q` whose `q - 1` all divide one number at most `A ^ 2`. Now use these primes in the
fixed-parameter Carmichael construction: the number of subsets is `A ^ r`, whereas the required
pool size is bounded by a fixed power of `A`. This avoids needing a density estimate for primes
with smooth predecessors.
-/

namespace MetaMathlibExt

open Filter exists_carmichael_prime_cardFactors_between_of_heathBrown

namespace CarmichaelPrimeOmega

/-- Choose one prime from each of the first `r` dyadic intervals. -/
private lemma exists_small_prime_set (r : ℕ) :
    ∃ S : Finset ℕ, S.card = r ∧ ∀ p ∈ S, p.Prime ∧ p ≤ 2 ^ r := by
  induction r with
  | zero => exact ⟨∅, by simp⟩
  | succ r ih =>
    obtain ⟨S, hS, hp⟩ := ih
    obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ r) (by positivity)
    have hqS : q ∉ S := fun h => hlt.not_ge (hp q h).2
    refine ⟨insert q S, by rw [Finset.card_insert_of_notMem hqS, hS], ?_⟩
    intro p h
    rw [pow_succ']
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨hq, hle⟩
    · exact ⟨(hp p h).1, (hp p h).2.trans (hlt.le.trans hle)⟩

/-- The first application of the pool lemma makes the common multiple small relative to the
number of subsets of the resulting prime set. -/
private lemma exists_shifted_family {C : ℝ} (hC : 0 < C)
    (hb : ∀ d : ℕ, 2 ≤ d → ∀ c : ℕ, Nat.Coprime c d →
      ∃ p : ℕ, p.Prime ∧ p ≡ c [MOD d] ∧ (p : ℝ) ≤ C * d * Real.log d ^ 2)
    {r : ℕ} (hr : 1 ≤ r) (hCr : C ≤ r) (hexp : r ^ 8 < 2 ^ r) :
    ∃ (Q : Finset ℕ) (E : ℕ), Q.card = r ^ 3 ∧ 0 < E ∧ E ≤ (2 ^ (r ^ 2)) ^ 2 ∧
      ∀ q ∈ Q, q.Prime ∧ q - 1 ∣ E := by
  obtain ⟨S, hS, hp⟩ := exists_small_prime_set r
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let M := ∏ p ∈ S, p
  have hM : 0 < M := Finset.prod_pos fun p h => (hp p h).1.pos
  have hle : M ≤ 2 ^ (r ^ 2) := by
    have h := Finset.prod_le_pow_card S id (2 ^ r) (fun p h => (hp p h).2)
    simpa [M, hS, ← pow_mul, pow_two] using h
  have hlog : Real.log M ≤ (r : ℝ) ^ 2 := by
    calc
      Real.log M ≤ Real.log ((2 : ℝ) ^ (r ^ 2)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hle)
      _ = (r : ℝ) ^ 2 * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ (r : ℝ) ^ 2 := mul_le_of_le_one_right (by positivity)
        (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hK : C * Real.log M ^ 2 ≤ ((r ^ 5 : ℕ) : ℝ) := by
    have h0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
    calc
      _ ≤ (r : ℝ) * ((r : ℝ) ^ 2) ^ 2 := by gcongr
      _ = _ := by push_cast; ring
  have hsize : r ^ 5 * r ^ 3 ≤ 2 ^ S.card - 1 := by
    rw [hS, ← pow_add]
    exact Nat.le_sub_one_of_lt hexp
  obtain ⟨k, hk, hk', P, hP, hmem⟩ :=
    exists_pool C hC hb S (fun p h => (hp p h).1) hne M rfl (r ^ 5) hK (r ^ 3) hsize
  obtain ⟨Q, hQP, hQ⟩ := Finset.exists_subset_card_eq hP
  refine ⟨Q, M * k, hQ, Nat.mul_pos hM hk, ?_, ?_⟩
  · rw [sq]
    exact Nat.mul_le_mul hle (hk'.trans ((Nat.pow_le_pow_right hr (by decide : 5 ≤ 8)).trans
      (hexp.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow two_ne_zero r)))))
  · intro q hq
    obtain ⟨hprime, d, hd, heq⟩ := hmem q (hQP hq)
    exact ⟨hprime, by rw [heq, Nat.add_sub_cancel]; exact Nat.mul_dvd_mul_right hd k⟩

/-- The second pool fits because `2 ^ (r ^ 3) = A ^ r` for `A = 2 ^ (r ^ 2)`. -/
private lemma second_pool_bound {r A : ℕ} (hr : 100 ≤ r) (hA : A = 2 ^ (r ^ 2))
    (hR : r ^ 3 ≤ A) :
    A ^ 8 * (A ^ 38 * A ^ 38 * A ^ 8 + r ^ 3 + A ^ 8 + 2) ≤ 2 ^ (r ^ 3) - 1 := by
  have h : 4 ≤ A := by have := Nat.le_self_pow (by decide : 3 ≠ 0) r; omega
  have h1 : 1 ≤ A := by omega
  have h8 : A ^ 8 ≤ A ^ 84 := Nat.pow_le_pow_right h1 (by decide)
  have h84 : A ≤ A ^ 84 := Nat.le_self_pow (by decide) A
  apply Nat.le_sub_one_of_lt
  calc
    _ ≤ A ^ 8 * (A * A ^ 84) := by
      apply Nat.mul_le_mul_left
      rw [← pow_add, ← pow_add]
      change A ^ 84 + r ^ 3 + A ^ 8 + 2 ≤ A * A ^ 84
      have := Nat.mul_le_mul_right (A ^ 84) h
      omega
    _ = A ^ 93 := by ring
    _ < A ^ r := Nat.pow_lt_pow_right (by omega) (by omega)
    _ = 2 ^ (r ^ 3) := by rw [hA, ← pow_mul, ← pow_succ]

end CarmichaelPrimeOmega

open CarmichaelPrimeOmega

/-- **Infinitely many Carmichael numbers with a prime number of prime factors (conditional).**
Suppose there is a real constant $C$ such that for every natural number $d \ge 2$ and every
natural number $c$ coprime to $d$ there is a prime $p \equiv c \pmod{d}$ with
$p \le C d (\log d)^2$ (Heath-Brown's conjecture on the least prime in an arithmetic
progression). Then there are infinitely many Carmichael numbers $n$ whose number of prime
factors counted with multiplicity, $\Omega(n)$, is prime.

Source: Thomas Wright, *Carmichael Numbers with a Prime Number of Prime Factors*, INTEGERS 24
(2024), Article A97, Theorem 1 (`integers-2024-A97-thm-1`); the hypothesis is the paper's
Conjecture 3. -/
public theorem infinite_carmichael_prime_cardFactors_of_heathBrown
    (hHB : ∃ C : ℝ, ∀ d : ℕ, 2 ≤ d → ∀ c : ℕ, Nat.Coprime c d →
      ∃ p : ℕ, p.Prime ∧ p ≡ c [MOD d] ∧ (p : ℝ) ≤ C * d * Real.log d ^ 2) :
    {n : ℕ | n.IsCarmichael ∧ (ArithmeticFunction.cardFactors n).Prime}.Infinite := by
  obtain ⟨C, hb⟩ := hHB
  have hC : 0 < C := by
    obtain ⟨p, hp, -, h⟩ := hb 2 le_rfl 1 (Nat.coprime_one_left _)
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    by_contra! hneg
    exact (hpos.trans_le h).not_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)) (sq_nonneg _))
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨N, hN⟩
  have hev : ∀ᶠ r : ℕ in atTop, r ^ 8 < 2 ^ r := by
    have ht := tendsto_pow_const_div_const_pow_of_one_lt 8 (by norm_num : (1 : ℝ) < 2)
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with r h
    have h' := (div_lt_one (by positivity : (0 : ℝ) < 2 ^ r)).mp h
    exact_mod_cast h'
  obtain ⟨r, hexp, hr, hrN, hCr⟩ := (hev.and ((eventually_ge_atTop 100).and
    ((eventually_ge_atTop N).and (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop C))))).exists
  have hr1 : 1 ≤ r := by omega
  let A := 2 ^ (r ^ 2)
  have hR : r ^ 3 ≤ A := (Nat.pow_le_pow_right hr1 (by decide : 3 ≤ 8)).trans
    (hexp.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow two_ne_zero r)))
  have hrA : r ≤ A := (Nat.le_self_pow (by decide : 3 ≠ 0) r).trans hR
  have hA : 100 ≤ A := hr.trans hrA
  have hA1 : 1 ≤ A := by omega
  obtain ⟨Q, E, hQ, hE, hEA, hmem⟩ := exists_shifted_family hC hb hr1 hCr hexp
  have hp : ∀ q ∈ Q, q.Prime := fun q h => (hmem q h).1
  have hne : Q.Nonempty := Finset.card_pos.mp (by rw [hQ]; positivity)
  let L := ∏ q ∈ Q, q
  have hL : 0 < L := Finset.prod_pos fun q h => (hp q h).pos
  have hLbound : L ≤ (A ^ 3) ^ (r ^ 3) := by
    rw [← hQ]
    refine Finset.prod_le_pow_card Q id _ ?_
    intro q hq
    have hqE := (Nat.le_of_dvd hE (hmem q hq).2).trans hEA
    have hpow : A ^ 2 < A ^ 3 := Nat.pow_lt_pow_right (by omega) (by decide)
    change q - 1 ≤ A ^ 2 at hqE
    change q ≤ A ^ 3
    omega
  -- All logarithms needed for the construction are bounded by `A ^ 3`.
  have hLK : L * (A ^ 8) ^ 2 ≤ A ^ (A ^ 2) := by
    calc
      _ ≤ (A ^ 3) ^ (r ^ 3) * (A ^ 8) ^ 2 := Nat.mul_le_mul_right _ hLbound
      _ = A ^ (3 * r ^ 3 + 16) := by rw [pow_add, pow_mul, pow_mul A 8 2]
      _ ≤ _ := Nat.pow_le_pow_right hA1 (by nlinarith)
  have hlog (x : ℕ) (hx : 0 < x) (h : x ≤ A ^ (A ^ 2)) :
      Real.log x ≤ (A : ℝ) ^ 3 := by
    calc
      Real.log x ≤ Real.log ((A : ℝ) ^ (A ^ 2)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast h)
      _ = (A : ℝ) ^ 2 * Real.log A := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ (A : ℝ) ^ 2 * A := by gcongr; exact Real.log_le_self (by positivity)
      _ = _ := by ring
  have hCA : C ≤ A := hCr.trans (by exact_mod_cast hrA)
  have hK (x : ℕ) (hx : 0 < x) (h : x ≤ A ^ (A ^ 2)) :
      C * Real.log x ^ 2 ≤ ((A ^ 8 : ℕ) : ℝ) := by
    have h0 : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
    calc
      _ ≤ (A : ℝ) * ((A : ℝ) ^ 3) ^ 2 := by gcongr; exact hlog x hx h
      _ = ((A ^ 7 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_right hA1 (by decide : 7 ≤ 8)
  have hD : Real.log (L * ((A ^ 8 : ℕ) : ℝ) ^ 2) * (E * ((A ^ 8 : ℕ) : ℝ) ^ 4) <
      ((A ^ 38 : ℕ) : ℝ) := by
    have hl := hlog _ (by positivity) hLK
    have he : (E : ℝ) ≤ (A : ℝ) ^ 2 := by exact_mod_cast hEA
    push_cast at hl ⊢
    calc
      _ ≤ (A : ℝ) ^ 3 * (A ^ 2 * (A ^ 8) ^ 4) := by gcongr
      _ = ((A ^ 37 : ℕ) : ℝ) := by push_cast; ring
      _ < _ := by exact_mod_cast Nat.pow_lt_pow_right (by omega : 1 < A) (by decide : 37 < 38)
  have hJ : C * r * Real.log (((A ^ 38 : ℕ) : ℝ) * r) ^ 2 ≤ ((A ^ 8 : ℕ) : ℝ) := by
    have hDr : A ^ 38 * r ≤ A ^ (A ^ 2) := by
      calc
        _ ≤ A ^ 38 * A := Nat.mul_le_mul_left _ hrA
        _ = A ^ 39 := (pow_succ A 38).symm
        _ ≤ _ := Nat.pow_le_pow_right hA1 (by nlinarith)
    have hl := hlog _ (by positivity) hDr
    have h0 : 0 ≤ Real.log ((A ^ 38 * r : ℕ) : ℝ) := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ A ^ 38 * r from Nat.mul_pos (by positivity) hr1))
    have hr' : (r : ℝ) ≤ A := by exact_mod_cast hrA
    push_cast at hl h0 ⊢
    calc
      _ ≤ (A : ℝ) * A * ((A : ℝ) ^ 3) ^ 2 := by gcongr
      _ = _ := by ring
  have hKle : L * A ^ 8 ≤ A ^ (A ^ 2) :=
    (Nat.mul_le_mul_left L (Nat.le_self_pow two_ne_zero (A ^ 8))).trans hLK
  obtain ⟨n, ℓ, hn, hcount, hprime, hlarge, -, -, hlower⟩ :=
    main_construction C hC hb Q hp hne L rfl E hE.ne' (fun q h => (hmem q h).2) (A ^ 8)
      (hK L hL ((Nat.le_mul_of_pos_right _ (by positivity)).trans hKle))
      (by simpa only [Nat.cast_mul] using hK _ (by positivity) hKle) (A ^ 38) hD r (by omega)
      (A ^ 8) hJ (by rw [hQ]; exact second_pool_bound hr rfl hR)
  have hnN : n ≤ N := hN (show n.IsCarmichael ∧ (ArithmeticFunction.cardFactors n).Prime from
    ⟨hn, hcount.symm ▸ hprime⟩)
  exact (hlarge.trans (ℓ.lt_two_pow_self.trans_le hlower)).not_ge (hnN.trans hrN)

end MetaMathlibExt
