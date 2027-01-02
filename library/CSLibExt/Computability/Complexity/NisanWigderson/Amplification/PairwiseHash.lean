/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.Costs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Action.Defs

/-!
# A pairwise-independent hash of indices and a hitting bound

The Hankel hash sends an index $j < 2^\kappa$ and a seed $(t, b)$ to the bit string
$w_j(t, b)_r = b_r \oplus \bigoplus_{s < \kappa} t_{r+s} j_s$. For distinct indices the pair
$(w_j, w_{j'})$ is uniform over pairs of bit strings, and each $w_j$ is uniform. By Chebyshev's
inequality, a pairwise-uniform family visits sets of density at least $\beta$ fewer than
$k\beta/2$ times only on a $4/(k\beta)$ fraction of seeds.

The hash is the Toeplitz family of Vadhan's Problem 3.3 (2) with the order of the index bits
reversed.

## References

* [S. Vadhan, *Pseudorandomness* (§3.5, Lemma 3.27 and Proposition 3.28; §3.6,
  Problem 3.3)][vadhan2012pseudorandomness]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.Amplification

open Finset

set_option autoImplicit false

/-- **Hankel hash.** For an index $j$ and a seed $t \in \{0,1\}^{n+\kappa}$, $b \in \{0,1\}^n$,
bit $r$ of the hash is $b_r$ XOR the parity of the number of $s < \kappa$ with $t_{r+s}$ and bit
$s$ of $j$ both true. -/
def hankel (n κ j : ℕ) (t : Bits (n + κ)) (b : Bits n) : Bits n := fun r =>
  xor (b r) (decide ((univ.filter fun s : Fin κ =>
    t ⟨r.val + s.val, by omega⟩ && j.testBit s.val).card % 2 = 1))

-- The parity bits of the Hankel hash, without the mask $b$.
private def hpar (n κ j : ℕ) (t : Bits (n + κ)) : Bits n := fun r =>
  decide ((univ.filter fun s : Fin κ =>
    t ⟨r.val + s.val, by omega⟩ && j.testBit s.val).card % 2 = 1)

private theorem hankel_eq (n κ j : ℕ) (t : Bits (n + κ)) (b : Bits n) :
    hankel n κ j t b = fun r => xor (b r) (hpar n κ j t r) := rfl

private theorem hankel_eq_iff {n κ j : ℕ} {t : Bits (n + κ)} {b z : Bits n} :
    hankel n κ j t b = z ↔ b = fun r => xor (z r) (hpar n κ j t r) := by
  constructor
  · rintro rfl
    funext r
    rw [hankel_eq]
    simp
  · rintro rfl
    rw [hankel_eq]
    funext r
    simp

-- The parity of the number of points where `xor` of two predicates holds is the `xor` of the
-- two parities.
private theorem par_card_xor {α : Type*} [Fintype α] (f p q : α → Bool)
    (h : ∀ s, f s = xor (p s) (q s)) :
    decide ((univ.filter fun s => f s = true).card % 2 = 1) =
      xor (decide ((univ.filter fun s => p s = true).card % 2 = 1))
        (decide ((univ.filter fun s => q s = true).card % 2 = 1)) := by
  have key : (univ.filter fun s => f s = true).card +
      2 * (univ.filter fun s => (p s && q s) = true).card =
      (univ.filter fun s => p s = true).card + (univ.filter fun s => q s = true).card := by
    simp only [card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [h s]
    cases p s <;> cases q s <;> rfl
  generalize (univ.filter fun s => f s = true).card = A at key ⊢
  generalize (univ.filter fun s => p s = true).card = P at key ⊢
  generalize (univ.filter fun s => q s = true).card = Q at key ⊢
  generalize (univ.filter fun s => (p s && q s) = true).card = B at key
  rcases Nat.mod_two_eq_zero_or_one P with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one Q with h2 | h2 <;>
    rcases Nat.mod_two_eq_zero_or_one A with h3 | h3 <;> simp [h1, h2, h3] <;> omega

private theorem hpar_xor_index (n κ j j' : ℕ) (t : Bits (n + κ)) (r : Fin n) :
    hpar n κ (j ^^^ j') t r = xor (hpar n κ j t r) (hpar n κ j' t r) := by
  simp only [hpar]
  exact par_card_xor _ _ _ fun s => by simp [Nat.testBit_xor, Bool.and_xor_distrib_left]

private theorem hpar_xor_seed (n κ d : ℕ) (t t' : Bits (n + κ)) (r : Fin n) :
    hpar n κ d (fun i => xor (t i) (t' i)) r = xor (hpar n κ d t r) (hpar n κ d t' r) := by
  simp only [hpar]
  exact par_card_xor _ _ _ fun s => by simp [Bool.and_xor_distrib_right]

private theorem hpar_eq_true_of (n κ d s0 : ℕ) (hs0 : s0 < κ) (t : Bits (n + κ)) (r : Fin n)
    (hsingle : ∀ s : Fin κ, (t ⟨r.val + s.val, by omega⟩ && d.testBit s.val) = true ↔
      s.val = s0) :
    hpar n κ d t r = true := by
  simp only [hpar]
  have hfil : (univ.filter fun s : Fin κ =>
      (t ⟨r.val + s.val, by omega⟩ && d.testBit s.val) = true) = {⟨s0, hs0⟩} := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_singleton, hsingle, Fin.ext_iff]
  rw [hfil]
  simp

private theorem xor_eq_true_of_ne {a b : Bool} (h : a ≠ b) : xor a b = true := by
  cases a <;> cases b <;> simp_all

-- Replace the coordinates `s0, ..., s0 + n - 1` of the seed by the parity bits.
private def hPhi (n κ d s0 : ℕ) (t : Bits (n + κ)) : Bits (n + κ) := fun i =>
  if h : s0 ≤ i.val ∧ i.val < s0 + n then hpar n κ d t ⟨i.val - s0, by omega⟩ else t i

private theorem hPhi_injective (n κ d s0 : ℕ) (hs0 : s0 < κ) (hbit : d.testBit s0 = true)
    (htop : ∀ j, s0 < j → d.testBit j = false) : Function.Injective (hPhi n κ d s0) := by
  intro t t' heq
  have key : ∀ m, ∀ i : Fin (n + κ), i.val = m → t i = t' i := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      have hφ := congrFun heq i
      by_cases h : s0 ≤ i.val ∧ i.val < s0 + n
      · simp only [hPhi, dite_eq_left_of_eq_true (eq_true h)] at hφ
        by_contra hne
        have hlin := hpar_xor_seed n κ d t t' ⟨i.val - s0, by omega⟩
        rw [hφ, Bool.xor_self] at hlin
        have htrue := hpar_eq_true_of n κ d s0 hs0 (fun k => xor (t k) (t' k))
          ⟨i.val - s0, by omega⟩ (by
            intro s
            constructor
            · intro hs
              rcases lt_trichotomy s.val s0 with hlt | heq' | hgt
              · have := ih (i.val - s0 + s.val) (by omega) ⟨i.val - s0 + s.val, by omega⟩ rfl
                simp [this] at hs
              · exact heq'
              · simp [htop s.val hgt] at hs
            · intro hs
              simp only [hs, hbit, Bool.and_true]
              have hidx : (⟨i.val - s0 + s0, by omega⟩ : Fin (n + κ)) = i :=
                Fin.ext (Nat.sub_add_cancel h.1)
              rw [hidx]
              exact xor_eq_true_of_ne hne)
        rw [hlin] at htrue
        exact Bool.false_ne_true htrue
      · simpa only [hPhi, dite_eq_right_of_eq_false (eq_false h)] using hφ
  exact funext fun i => key i.val i rfl

private theorem hpar_surjective (n κ d : ℕ) (hd0 : d ≠ 0) (hd : d < 2 ^ κ) (y : Bits n) :
    ∃ t : Bits (n + κ), hpar n κ d t = y := by
  obtain ⟨s0, hbit, htop⟩ := Nat.exists_most_significant_bit hd0
  have hs0 : s0 < κ := by
    by_contra hge
    have : d < 2 ^ s0 := lt_of_lt_of_le hd (Nat.pow_le_pow_right (by norm_num) (by omega))
    simp [Nat.testBit_eq_false_of_lt this] at hbit
  have hsurj := (Finite.injective_iff_surjective.mp (hPhi_injective n κ d s0 hs0 hbit htop))
  obtain ⟨t, ht⟩ := hsurj fun i =>
    if h : s0 ≤ i.val ∧ i.val < s0 + n then y ⟨i.val - s0, by omega⟩ else false
  refine ⟨t, funext fun r => ?_⟩
  have h1 := congrFun ht ⟨s0 + r.val, by omega⟩
  have hc : s0 ≤ s0 + r.val ∧ s0 + r.val < s0 + n := by omega
  simp only [hPhi, dite_eq_left_of_eq_true (eq_true hc)] at h1
  convert h1 using 2 <;> exact Fin.ext (by simp)

private theorem card_hpar_fiber (n κ d : ℕ) (hd0 : d ≠ 0) (hd : d < 2 ^ κ) (y : Bits n) :
    (univ.filter fun t : Bits (n + κ) => hpar n κ d t = y).card = 2 ^ κ := by
  -- all fibers have the same size
  have heq : ∀ y y' : Bits n, (univ.filter fun t : Bits (n + κ) => hpar n κ d t = y').card =
      (univ.filter fun t : Bits (n + κ) => hpar n κ d t = y).card := by
    intro y y'
    obtain ⟨t1, ht1⟩ := hpar_surjective n κ d hd0 hd fun r => xor (y r) (y' r)
    refine card_nbij' (fun t i => xor (t i) (t1 i)) (fun t i => xor (t i) (t1 i)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_coe, mem_filter, mem_univ, true_and] at ht ⊢
      funext r
      simp only [hpar_xor_seed, ht, ht1]
      cases y r <;> cases y' r <;> simp
    · intro t ht
      simp only [mem_coe, mem_filter, mem_univ, true_and] at ht ⊢
      funext r
      simp only [hpar_xor_seed, ht, ht1]
      cases y r <;> cases y' r <;> simp
    · intro t _
      funext i
      simp
    · intro t _
      funext i
      simp
  have htot := card_eq_sum_card_fiberwise (f := hpar n κ d)
    (s := (univ : Finset (Bits (n + κ)))) (t := (univ : Finset (Bits n)))
    (by intro x _; exact mem_coe.2 (mem_univ _))
  have hc1 : Fintype.card (Bits (n + κ)) = 2 ^ n * 2 ^ κ := by simp [pow_add]
  have hc2 : Fintype.card (Bits n) = 2 ^ n := by simp
  rw [sum_congr rfl fun y' _ => heq y y', sum_const, card_univ, card_univ, hc1, hc2,
    smul_eq_mul] at htot
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) htot).symm

/-- **Each hash value is uniform.** -/
theorem card_hankel_eq (n κ j : ℕ) (z : Bits n) :
    (univ.filter fun tb : Bits (n + κ) × Bits n => hankel n κ j tb.1 tb.2 = z).card =
      2 ^ (n + κ) := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [hankel_eq_iff, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ]
  simp

/-- **Distinct indices hash pairwise uniformly.** -/
theorem card_hankel_pair_eq (n κ j j' : ℕ) (hj : j < 2 ^ κ) (hj' : j' < 2 ^ κ) (hne : j ≠ j')
    (z z' : Bits n) :
    (univ.filter fun tb : Bits (n + κ) × Bits n =>
      hankel n κ j tb.1 tb.2 = z ∧ hankel n κ j' tb.1 tb.2 = z').card = 2 ^ κ := by
  have hiff : ∀ t : Bits (n + κ),
      ((fun r => xor (z r) (hpar n κ j t r)) = fun r => xor (z' r) (hpar n κ j' t r)) ↔
        hpar n κ (j ^^^ j') t = fun r => xor (z r) (z' r) := by
    intro t
    constructor
    · intro h
      funext r
      have := congrFun h r
      rw [hpar_xor_index]
      change xor (hpar n κ j t r) (hpar n κ j' t r) = xor (z r) (z' r)
      revert this
      cases z r <;> cases z' r <;> cases hpar n κ j t r <;> cases hpar n κ j' t r <;> simp
    · intro h
      funext r
      have := congrFun h r
      rw [hpar_xor_index] at this
      change xor (z r) (hpar n κ j t r) = xor (z' r) (hpar n κ j' t r)
      revert this
      cases z r <;> cases z' r <;> cases hpar n κ j t r <;> cases hpar n κ j' t r <;> simp
  have hd0 : j ^^^ j' ≠ 0 := by
    intro h
    apply hne
    apply Nat.eq_of_testBit_eq
    intro i
    have := congrArg (fun x => x.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at this
    revert this
    cases j.testBit i <;> cases j'.testBit i <;> simp
  rw [card_filter, Fintype.sum_prod_type]
  simp only [hankel_eq_iff, ite_and, sum_ite_eq', mem_univ, ite_true]
  rw [← card_hpar_fiber n κ (j ^^^ j') hd0 (Nat.xor_lt_two_pow hj hj')
    (fun r => xor (z r) (z' r)), card_filter]
  exact sum_congr rfl fun t _ => if_congr (hiff t) rfl rfl

/-- **Hitting bound for pairwise-uniform families.** Let $w_0, \dots, w_{k-1}$ map a finite
seed space $\Omega$ to $\{0,1\}^n$ so that each $w_j$ is uniform and each pair $(w_j, w_{j'})$
with $j \ne j'$ is uniform. If each set $T_j$ has at least $\beta 2^n$ elements, $\beta > 0$ and
$k > 0$, then fewer than $k\beta/2$ indices $j$ have $w_j(\omega) \in T_j$ for at most
$4|\Omega|/(k\beta)$ seeds $\omega$. -/
theorem card_few_hits_le {Ω : Type*} [Fintype Ω] {n k : ℕ}
    (w : Fin k → Ω → Bits n)
    (huni : ∀ j z, (univ.filter fun ω => w j ω = z).card * 2 ^ n = Fintype.card Ω)
    (hpair : ∀ j j', j ≠ j' → ∀ z z',
      (univ.filter fun ω => w j ω = z ∧ w j' ω = z').card * 2 ^ (2 * n) = Fintype.card Ω)
    (T : Fin k → Finset (Bits n)) (β : ℚ) (hβ : 0 < β) (hT : ∀ j, β * 2 ^ n ≤ (T j).card)
    (hk : 0 < k) :
    ((univ.filter fun ω => (((univ.filter fun j => w j ω ∈ T j).card : ℕ) : ℚ) <
      k * β / 2).card : ℚ) ≤ 4 * Fintype.card Ω / (k * β) := by
  have h2n : (0 : ℚ) < 2 ^ n := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℚ, N = Fintype.card Ω := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin k → ℚ, ∀ j, p j = ((T j).card : ℚ) / 2 ^ n := ⟨_, fun _ => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℚ, μ = ∑ j, p j := ⟨_, rfl⟩
  have hpβ : ∀ j, β ≤ p j := fun j => by rw [hp, le_div_iff₀ h2n]; exact hT j
  have hp0 : ∀ j, 0 ≤ p j := fun j => hβ.le.trans (hpβ j)
  have hμk : k * β ≤ μ := by
    have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin k))) => hpβ j
    simpa [hμ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  have hkβ : 0 < (k : ℚ) * β := mul_pos (by exact_mod_cast hk) hβ
  have hμpos : 0 < μ := hkβ.trans_le hμk
  -- single counts
  have hz : ∀ j z, ((univ.filter fun ω => w j ω = z).card : ℚ) = N / 2 ^ n := by
    intro j z
    rw [eq_div_iff h2n.ne', hN]
    exact_mod_cast huni j z
  have hA : ∀ j, ((univ.filter fun ω => w j ω ∈ T j).card : ℚ) = N * p j := by
    intro j
    rw [card_eq_sum_card_fiberwise (f := w j) (t := T j) (by
      intro ω hω
      exact mem_coe.2 (mem_filter.1 (mem_coe.1 hω)).2)]
    have hfib : ∀ z ∈ T j, ((univ.filter fun ω => w j ω ∈ T j).filter fun ω => w j ω = z) =
        univ.filter fun ω => w j ω = z := by
      intro z hz'
      ext ω
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl
      exact hz'
    rw [sum_congr rfl fun z hz' => by rw [hfib z hz']]
    push_cast
    rw [sum_congr rfl fun z _ => hz j z, sum_const, nsmul_eq_mul, hp]
    ring
  -- pair counts
  have hz2 : ∀ j j', j ≠ j' → ∀ z z',
      ((univ.filter fun ω => w j ω = z ∧ w j' ω = z').card : ℚ) = N / (2 ^ n * 2 ^ n) := by
    intro j j' hjj z z'
    rw [eq_div_iff (by positivity), hN, ← pow_add, ← two_mul]
    exact_mod_cast hpair j j' hjj z z'
  have hB : ∀ j j', j ≠ j' →
      ((univ.filter fun ω => w j ω ∈ T j ∧ w j' ω ∈ T j').card : ℚ) = N * p j * p j' := by
    intro j j' hjj
    rw [card_eq_sum_card_fiberwise (f := fun ω => (w j ω, w j' ω)) (t := T j ×ˢ T j') (by
      intro ω hω
      have := (mem_filter.1 (mem_coe.1 hω)).2
      exact mem_coe.2 (mem_product.2 this))]
    rw [sum_product]
    have hfib : ∀ z ∈ T j, ∀ z' ∈ T j',
        ((univ.filter fun ω => w j ω ∈ T j ∧ w j' ω ∈ T j').filter
          fun ω => (w j ω, w j' ω) = (z, z')) =
        univ.filter fun ω => w j ω = z ∧ w j' ω = z' := by
      intro z hz' z' hz''
      ext ω
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · exact fun h => h.2
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨hz', hz''⟩, rfl, rfl⟩
    push_cast
    rw [sum_congr rfl fun z hz' => sum_congr rfl fun z' hz'' => by
      rw [hfib z hz' z' hz'', hz2 j j' hjj z z']]
    simp only [sum_const, nsmul_eq_mul, hp]
    field_simp
  -- first and second moments
  obtain ⟨X, hX⟩ : ∃ X : Ω → ℚ, ∀ ω, X ω = ∑ j, if w j ω ∈ T j then (1 : ℚ) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hS1 : ∑ ω, X ω = N * μ := by
    simp only [hX]
    rw [sum_comm, hμ, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← hA j, natCast_card_filter]
  have hS2 : ∑ ω, X ω ^ 2 ≤ N * μ ^ 2 + N * μ := by
    have hexp : ∑ ω, X ω ^ 2 = ∑ j, ∑ j',
        ((univ.filter fun ω => w j ω ∈ T j ∧ w j' ω ∈ T j').card : ℚ) := by
      simp only [hX, sq, sum_mul_sum, natCast_card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j' _ => ?_
      refine sum_congr rfl fun ω _ => ?_
      by_cases h1 : w j ω ∈ T j <;> by_cases h2 : w j' ω ∈ T j' <;> simp [h1, h2]
    have hle : ∀ j j', ((univ.filter fun ω => w j ω ∈ T j ∧ w j' ω ∈ T j').card : ℚ) ≤
        N * p j * p j' + if j = j' then N * p j else 0 := by
      intro j j'
      by_cases hjj : j = j'
      · subst hjj
        simp only [and_self, ite_true, hA]
        have : 0 ≤ N * p j * p j := by
          rw [hN]
          exact mul_nonneg (mul_nonneg (by positivity) (hp0 j)) (hp0 j)
        linarith
      · rw [hB j j' hjj, ite_eq_right_of_eq_false _ _ (eq_false hjj)]
        linarith
    rw [hexp]
    refine (sum_le_sum fun j _ => sum_le_sum fun j' _ => hle j j').trans (le_of_eq ?_)
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, hμ, sq, mul_sum, sum_mul]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  -- the variance is at most `N μ`
  have hvar : ∑ ω, (X ω - μ) ^ 2 ≤ N * μ := by
    have hsplit : ∑ ω, (X ω - μ) ^ 2 = ∑ ω, X ω ^ 2 - 2 * μ * ∑ ω, X ω + N * μ ^ 2 := by
      rw [mul_sum, hN, ← sum_sub_distrib]
      rw [show (Fintype.card Ω : ℚ) * μ ^ 2 = ∑ _ω : Ω, μ ^ 2 by
        rw [sum_const, card_univ, nsmul_eq_mul]]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun ω _ => by ring
    rw [hsplit, hS1]
    nlinarith [hS2]
  -- seeds with few hits deviate by at least `μ / 2`
  set Bad := univ.filter fun ω => (((univ.filter fun j => w j ω ∈ T j).card : ℕ) : ℚ) <
    k * β / 2 with hBad
  have hdev : ∀ ω ∈ Bad, μ ^ 2 / 4 ≤ (X ω - μ) ^ 2 := by
    intro ω hω
    have hlt := (mem_filter.1 hω).2
    rw [natCast_card_filter, ← hX] at hlt
    have hX0 : 0 ≤ X ω := by
      rw [hX]
      exact sum_nonneg fun j _ => by split_ifs <;> norm_num
    nlinarith
  have hlow : (Bad.card : ℚ) * (μ ^ 2 / 4) ≤ N * μ := by
    have h1 := card_nsmul_le_sum Bad (fun ω => (X ω - μ) ^ 2) (μ ^ 2 / 4) hdev
    rw [nsmul_eq_mul] at h1
    have h2 : ∑ ω ∈ Bad, (X ω - μ) ^ 2 ≤ ∑ ω, (X ω - μ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ => sq_nonneg _
    linarith
  have hcard0 : (0 : ℚ) ≤ Bad.card := by positivity
  have h3 : (Bad.card : ℚ) * μ ≤ 4 * N := by
    by_contra hc
    have hc := not_le.1 hc
    nlinarith
  rw [le_div_iff₀ hkβ, ← hN]
  nlinarith

end Cslib.Complexity.NisanWigderson.Amplification
