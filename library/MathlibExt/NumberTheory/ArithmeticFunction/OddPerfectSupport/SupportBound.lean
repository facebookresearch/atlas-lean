/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Valuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bounding the exceptional prime from the support

The primes congruent to one modulo five or seventeen bound both the
number of ordinary contributions and their size. Excess valuation must
come from the successor of the Euler prime.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

variable {N E l : ℕ}

private theorem bound_sum (h : Candidate N E) (hl : l = 5 ∨ l = 17)
    {a b : ℕ}
    (hu : ∀ p ∈ residue N l, (N.factorization p + 1).factorization l ≤ a)
    (hv : (N.factorization E + 1).factorization l ≤ b) :
    N.factorization l ≤ (residue N l).card * a + (b + (E + 1).factorization l) := by
  have hprime : l.Prime := by rcases hl with rfl | rfl <;> decide
  have hl5 : 5 ≤ l := by omega
  rw [valuation_sum h.perfect hl5]
  calc
    _ ≤ ∑ p ∈ N.primeFactors,
          ((if l ∣ p - 1 then a else 0) + if p = E then b + (E + 1).factorization l else 0) := by
        apply Finset.sum_le_sum
        intro p hp
        by_cases hd : l ∣ geom p (N.factorization p)
        · have ht := (Nat.prime_of_mem_primeFactors hp).two_le
          rcases h.contributes hl hp hd with ⟨he, _⟩ | ⟨rfl, he⟩
          · rw [valuation_one hprime hl5 ht he, ite_eq_left he]
            exact (hu p (Finset.mem_filter.mpr ⟨hp, he⟩)).trans (Nat.le_add_right _ _)
          have hk := h.exp_four
          rw [valuation_neg hprime hl5 ht he (by omega), ite_eq_left rfl]
          exact (Nat.add_le_add_right hv _).trans (Nat.le_add_left _ _)
        rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_ite_eq']
        simp [h.mem, residue]

/-- For a candidate with `a` primes congruent to one modulo five and
`b` congruent to one modulo twenty-five, the exponent of five is at most
`(a+1)(b+1)` plus the valuation of the Euler prime's successor. -/
theorem Candidate.five_bound (h : Candidate N E) :
    N.factorization 5 ≤ ((residue N 5).card + 1) * ((residue N 25).card + 1) +
      (E + 1).factorization 5 := by
  have he (p) (hp : p ∈ N.primeFactors) :
      (N.factorization p + 1).factorization 5 ≤ (residue N 25).card + 1 := by
    have hu := h.levels hp Nat.prime_five le_rfl (by decide : 1 ≤ 2)
    change _ + 1 ≤ ((residue N 25).erase p).card + 2 at hu
    have := Finset.card_erase_le (s := residue N 25) (a := p)
    omega
  have hs := bound_sum h (Or.inl rfl)
    (fun p hp => he p (Finset.mem_filter.mp hp).1) (he _ h.mem)
  rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  exact hs

/-- For a candidate with `a` primes congruent to one modulo seventeen, the
exponent of seventeen is at most `a²` plus the valuation of the Euler prime's
successor. A prime in this class cannot be its own primitive divisor. -/
theorem Candidate.seventeen_bound (h : Candidate N E) :
    N.factorization 17 ≤ (residue N 17).card ^ 2 + (E + 1).factorization 17 := by
  have he (p) (hp : p ∈ N.primeFactors) :
      (N.factorization p + 1).factorization 17 ≤ ((residue N 17).erase p).card := by
    have hu := h.levels hp (by decide : Nat.Prime 17) (by decide) (le_refl 1)
    simpa using hu
  have hu (p) (hp : p ∈ residue N 17) :
      (N.factorization p + 1).factorization 17 ≤ (residue N 17).card - 1 := by
    rw [← Finset.card_erase_of_mem hp]
    exact he p (Finset.mem_filter.mp hp).1
  have hs := bound_sum h (Or.inr rfl) hu ((he E h.mem).trans (Finset.card_erase_le ..))
  rw [Nat.mul_sub, Nat.mul_one] at hs
  rw [sq]
  have hx : (residue N 17).card ≤ (residue N 17).card * (residue N 17).card := by
    nlinarith
  omega

/-- Lower bound on a candidate's Euler prime whose successor is divisible by
`17 ^ k`. At levels five and six the small multiples are excluded by
the prime's residue modulo twelve and divisibility by primes below 300. -/
def floor17 (k : ℕ) :=
  if 6 ≤ k then 2365481761 else if 5 ≤ k then 31236853 else 17 ^ k - 1

private theorem small_multiples :
    [5, 6].all (fun k =>
      (List.range' 1 (if 6 ≤ k then 97 else 21)).all fun i =>
        let t := 17 ^ k * i - 1
        !(t % 12 == 1 && Nat.gcd t (Nat.factorial 300) == 1)) = true := by
  decide +kernel

/-- A candidate whose Euler prime's successor is divisible by `17 ^ k`
has Euler prime at least `floor17 k`. -/
theorem Candidate.floor_le (h : Candidate N E) (k : ℕ) (hd : 17 ^ k ∣ E + 1) :
    floor17 k ≤ E := by
  have aux (n : ℕ) (hn : n ∈ [5, 6]) (hle : n ≤ k) :
      17 ^ n * (if 6 ≤ n then 98 else 22) ≤ E + 1 := by
    have hp := Nat.prime_of_mem_primeFactors h.mem
    have hd' := (Nat.pow_dvd_pow 17 hle).trans hd
    have hbig : 300 < E := by
      have h5 : 5 ≤ n := by simp at hn; omega
      have := Nat.le_of_dvd (Nat.succ_pos E) ((Nat.pow_dvd_pow 17 h5).trans hd')
      norm_num at this
      omega
    obtain ⟨i, hi⟩ := hd'
    have hpos : 1 ≤ i := by
      by_contra! hzero
      rw [show i = 0 by omega, Nat.mul_zero] at hi
      omega
    rw [hi]
    apply Nat.mul_le_mul_left
    by_contra! he
    have hm : i ∈ List.range' 1 (if 6 ≤ n then 97 else 21) := by
      apply List.mem_range'.mpr
      refine ⟨i - 1, ?_, by omega⟩
      split_ifs at * <;> omega
    have hx := List.all_eq_true.mp (List.all_eq_true.mp small_multiples n hn) i hm
    have hg := Nat.coprime_iff_gcd_eq_one.mp (hp.coprime_factorial_of_lt hbig)
    simp [← hi, h.euler_mod, hg] at hx
  unfold floor17
  split
  · have := aux 6 (by simp) (by omega)
    norm_num at this
    omega
  split
  · have := aux 5 (by simp) (by omega)
    norm_num at this
    omega
  have := Nat.le_of_dvd (Nat.succ_pos E) hd
  omega

/-- For `r` free places, bound the number of prime divisors congruent
to one modulo seventeen by counting the known ones and all free places.
When a lower bound `k` on the exponent of seventeen exceeds the square of that count,
and no known prime could contribute via its successor, reserve one free
place for the Euler prime. Zero indicates no restriction. -/
def reserve (ps : List ℕ) (r k : ℕ) : ℕ :=
  let a := (ps.filter fun t => 17 ∣ t - 1).length + r
  if a ^ 2 < k && !(ps.any fun t => 17 ∣ t + 1) then floor17 (k - (a - 1) ^ 2) else 0

/-- If a candidate's support is covered by the given list and at most
`r` additional primes, and `k` is a lower bound on the exponent of
seventeen, a positive reservation forces the Euler prime into the
additional set and gives a lower bound on it. -/
theorem Candidate.reserve_le (h : Candidate N E) {ps : List ℕ} {R : Finset ℕ} {r k : ℕ}
    (hs : N.primeFactors ⊆ ps.toFinset ∪ R) (hr : R.card ≤ r) (hk : k ≤ N.factorization 17)
    (hb : 0 < reserve ps r k) : E ∈ R ∧ reserve ps r k ≤ E := by
  let T := ps.filter fun t => 17 ∣ t - 1
  let a := T.length + r
  have hf : residue N 17 ⊆ T.toFinset ∪ R := by
    intro p hp
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    rcases Finset.mem_union.mp (hs hp) with h₀ | h₀
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨List.mem_toFinset.mp h₀, decide_eq_true he⟩))
    exact Finset.mem_union_right _ h₀
  have hc : (residue N 17).card ≤ a :=
    (Finset.card_le_card hf).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add (List.toFinset_card_le T) hr))
  unfold reserve at hb ⊢
  dsimp only at hb ⊢
  split at hb <;> rename_i hcond
  · rw [ite_eq_left hcond]
    rw [Bool.and_eq_true] at hcond
    obtain ⟨he, hm⟩ := hcond
    have hu : a ^ 2 < k := of_decide_eq_true he
    have hv := h.seventeen_bound
    have hd : 17 ∣ E + 1 := by
      by_contra hn
      rw [Nat.factorization_eq_zero_of_not_dvd hn] at hv
      nlinarith
    have hR : E ∈ R := by
      apply (Finset.mem_union.mp (hs h.mem)).resolve_left
      intro he
      have ht : (ps.any fun t => 17 ∣ t + 1) = true :=
        List.any_eq_true.mpr ⟨E, List.mem_toFinset.mp he, decide_eq_true hd⟩
      simp [ht] at hm
    have hsmall : (residue N 17).card ≤ a - 1 := by
      have hn : E ∉ residue N 17 := by
        intro hE
        have := (Finset.mem_filter.mp hE).2
        omega
      have hi := Finset.card_le_card
        (Finset.insert_subset (Finset.mem_union_right T.toFinset hR) hf)
      rw [Finset.card_insert_of_notMem hn] at hi
      have hu' : (T.toFinset ∪ R).card ≤ a :=
        (Finset.card_union_le ..).trans (Nat.add_le_add (List.toFinset_card_le T) hr)
      omega
    refine ⟨hR, h.floor_le _ ?_⟩
    apply ((show Nat.Prime 17 by decide).pow_dvd_iff_le_factorization (Nat.succ_ne_zero E)).mpr
    change k - (a - 1) ^ 2 ≤ (E + 1).factorization 17
    have := Nat.pow_le_pow_left hsmall 2
    omega
  · omega

end MetaMathlibExt.OddPerfectSupport
