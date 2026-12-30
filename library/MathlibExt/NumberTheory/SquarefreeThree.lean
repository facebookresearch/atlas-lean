/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Squarefree
import MathlibExt.Analysis.Ramanujan.Part1Ch5Entry30Secondordereulerian
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The squarefree Dirichlet series at three

Specialize the complex squarefree series and its coefficient product to inverse cubes.
The real series starts at one, and the finite products include primes equal to the cutoff.
-/

noncomputable section

open Filter Topology
open MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry30Secondordereulerian

namespace SquarefreeThree

/-- The real Dirichlet series for zeta, indexed by the positive integers. -/
@[expose] public def zeta (t : ℝ) : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-t)

/-- For real `t > 1`, the positive-index series agrees with Mathlib's Riemann zeta function. -/
public theorem ofReal_zeta {t : ℝ} (ht : 1 < t) : (zeta t : ℂ) = riemannZeta t := by
  rw [zeta, Complex.ofReal_tsum, zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using ht)]
  refine tsum_congr fun n => ?_
  rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_neg, Complex.cpow_neg, one_div]
  simp

/-- The positive integers not divisible by the square of any prime. -/
@[expose] public def Q : Set ℕ := {b | 0 < b ∧ ∀ p : ℕ, p.Prime → ¬p ^ 2 ∣ b}

/-- The positive integers in `Q` are exactly the squarefree naturals. -/
public theorem Q_eq_squarefree : Q = {b : ℕ | Squarefree b} := by
  ext b
  change (0 < b ∧ ∀ p : ℕ, p.Prime → ¬p ^ 2 ∣ b) ↔ Squarefree b
  simp only [sq]
  exact ⟨fun h => Nat.squarefree_iff_prime_squarefree.mpr h.2,
    fun h => ⟨Nat.pos_of_ne_zero h.ne_zero, Nat.squarefree_iff_prime_squarefree.mp h⟩⟩

/-- The prime cutoff includes equality and works also for negative real cutoffs. -/
public theorem primesLE_floor (x : ℝ) :
    (Nat.primesLE ⌊x⌋₊ : Set ℕ) = {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x} := by
  ext p
  rw [Finset.mem_coe, Nat.mem_primesLE, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h.2, (Nat.le_floor_iff' h.2.ne_zero).mp h.1⟩,
    fun h => ⟨Nat.le_floor h.2, h.1⟩⟩

-- The complex series uses index j for the positive integer j + 1.
private theorem cast_sum :
    Complex.ofReal (∑' b : Q, 1 / (b.val : ℝ) ^ 3) = ∑' j, chapter5Entry30SquarefreeTerm 3 j := by
  classical
  have hs := (Real.summable_one_div_nat_pow.mpr (show 1 < 3 by decide)).indicator Q
  have h₀ : 0 ∉ Q := fun h => lt_irrefl 0 h.1
  rw [tsum_subtype Q (fun n : ℕ => 1 / (n : ℝ) ^ 3), hs.tsum_eq_zero_add,
    Set.indicator_of_notMem h₀, zero_add, Complex.ofReal_tsum]
  refine tsum_congr fun j => ?_
  rw [chapter5Entry30SquarefreeTerm_def, Q_eq_squarefree]
  by_cases h : Squarefree (j + 1) <;> simp [Set.indicator, h, Complex.cpow_neg, one_div]

-- Separate the coefficient at 1, which is outside the tail in the coefficient product.
private theorem product :
    HasProd (fun p : Nat.Primes => 1 + 1 / (p.val : ℝ) ^ 3) (∑' b : Q, 1 / (b.val : ℝ) ^ 3) := by
  let a (n : ℕ) := ((n : ℂ) ^ 3)⁻¹
  have hc (j : ℕ) : chapter5Entry30SquarefreeTerm 3 j = chapter5Entry30Coeff a (j + 1) := by
    rw [chapter5Entry30SquarefreeTerm_def, chapter5Entry30Coeff_of_ne_zero _ _ (Nat.succ_ne_zero j)]
    split_ifs with h
    · have hprod : (∏ p ∈ (j + 1).primeFactors, (p : ℂ)) = ((j + 1 : ℕ) : ℂ) := by
        exact (Nat.cast_prod (fun p : ℕ => p) (j + 1).primeFactors).symm.trans
          (congrArg (Nat.cast : ℕ → ℂ) (Nat.prod_primeFactors_of_squarefree h))
      simp only [a, Complex.cpow_neg, Complex.cpow_ofNat, Finset.prod_inv_distrib,
        Finset.prod_pow, hprod]
    · rfl
  have hp := hasProd_one_add_chapter5Entry30Coeff a 3 (by norm_num) (by
    intro p _
    change ‖a p‖ ≤ (p : ℝ) ^ (-(3 : ℝ))
    rw [Real.rpow_neg (by positivity)]
    norm_num [a])
  have hs := summable_chapter5Entry30SquarefreeTerm 3 (by norm_num)
  have he : Complex.ofReal (∑' b : Q, 1 / (b.val : ℝ) ^ 3) =
      1 + ∑' j : ℕ, chapter5Entry30Coeff a (j + 2) := by
    rw [cast_sum, hs.tsum_eq_zero_add, hc, chapter5Entry30Coeff_one]
    exact congrArg (1 + ·) (tsum_congr fun j => hc (j + 1))
  rw [← he] at hp
  have hi : Topology.IsInducing Complex.ofRealHom :=
    Complex.isUniformEmbedding_ofReal.isEmbedding.isInducing
  apply (hi.hasProd_iff _ _).mp
  exact hp.congr_fun fun p => by simp [a, one_div]

/-- The inverse cubes of the positive squarefree integers, including one, are summable.
Their sum is the product over primes of $1+p^{-3}$, both as an unordered product and as
the limit of products over $p \le x$ for real $x$ tending to infinity. It equals
$\zeta(3)/\zeta(6)$, with positive denominator and zeta defined by its series.

Source: Hugh L. Montgomery and Robert C. Vaughan, *Multiplicative Number Theory I:
Classical Theory* (Cambridge University Press, online 2010), §2.1, p. 37, the squarefree
Dirichlet-series identity immediately following the proof of Theorem 2.2, specialized to
$s=3$ (not read; unverified). -/
public theorem squarefree_series :
    1 ∈ Q ∧ Summable (fun b : Q => 1 / (b.val : ℝ) ^ 3) ∧
    HasProd (fun p : Nat.Primes => 1 + 1 / (p.val : ℝ) ^ 3) (∑' b : Q, 1 / (b.val : ℝ) ^ 3) ∧
    Tendsto (fun x : ℝ => ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + 1 / (p : ℝ) ^ 3)) atTop
      (𝓝 (∑' b : Q, 1 / (b.val : ℝ) ^ 3)) ∧
    0 < zeta 6 ∧ (∑' b : Q, 1 / (b.val : ℝ) ^ 3) = zeta 3 / zeta 6 := by
  have hs := Real.summable_one_div_nat_pow.mpr (show 1 < 3 by decide)
  refine ⟨?_, hs.subtype (fun n => n ∈ Q), product, ?_, ?_, ?_⟩
  · rw [Q_eq_squarefree]
    exact squarefree_one
  · let g (p : ℕ) := 1 + 1 / (p : ℝ) ^ 3
    have h := (hasProd_subtype_iff_mulIndicator (s := {p : ℕ | p.Prime}) (f := g)).mp product
    have ht : Tendsto (fun x : ℝ => ⌊x⌋₊ + 1) atTop atTop :=
      tendsto_atTop_mono (fun x => Nat.le_succ ⌊x⌋₊) tendsto_nat_floor_atTop
    refine (h.tendsto_prod_nat.comp ht).congr fun x => ?_
    exact Finset.prod_mulIndicator_eq_prod_filter (Finset.range (⌊x⌋₊ + 1))
      (fun _ => g) (fun _ => {p : ℕ | p.Prime}) id
  · have hp := riemannZeta_re_pos_of_one_lt (show (1 : ℝ) < 6 by norm_num)
    rwa [← ofReal_zeta (by norm_num : (1 : ℝ) < 6), Complex.ofReal_re] at hp
  · apply Complex.ofReal_injective
    rw [cast_sum, tsum_chapter5Entry30SquarefreeTerm 3 (by norm_num), Complex.ofReal_div,
      ofReal_zeta (by norm_num), ofReal_zeta (by norm_num)]
    norm_num

end SquarefreeThree
