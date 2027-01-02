/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.BlockSandwich
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Squarefree
import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeDensityHurwitzNormValuationsIn
import MathlibExt.NumberTheory.PrimeCounting.MertensSecondTheorem
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Prime blocks at a logarithmic cutoff

At logarithmic cutoff `r ≥ 0`, partition the primes up to `exp r` into disjoint
blocks by halving the upper logarithmic endpoint at each step. A common constant
bounds the sum of reciprocals in each block, independently of `r`.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes

open Finset Real Function

/-- The finite set of natural primes at most `exp r`. -/
def primes (r : ℝ) : Finset ℕ := (⌊exp r⌋₊).primesLE

/-- Membership in `primes r` is equivalent to primality and the real bound `p ≤ exp r`. -/
theorem mem_primes {p : ℕ} {r : ℝ} : p ∈ primes r ↔ (p : ℝ) ≤ exp r ∧ p.Prime := by
  rw [primes, Nat.mem_primesLE, Nat.le_floor_iff (exp_pos _).le]

private theorem primes_mono : Monotone primes :=
  fun _ _ h => Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr h))

/-- The real reciprocal of a natural number, with value zero at zero. -/
def recip (p : ℕ) : ℝ := 1 / p

/-- The primes in the half-open interval `(exp (r/2), exp r]`. -/
def band (r : ℝ) := primes r \ primes (r / 2)

private theorem mass_bounds :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ r : ℝ, 2 ≤ r →
      |(∑ p ∈ primes r, recip p) - log r| ≤ b := by
  obtain ⟨d, hd⟩ := tendsto_sum_primesLE_one_div_sub_log_log.abs.bddAbove_range
  refine ⟨|d| + 1, by positivity, fun r hr => ?_⟩
  let n := ⌊exp r⌋₊
  have ha : |(∑ p ∈ primes r, recip p) - log (log n)| ≤ d := hd (Set.mem_range_self n)
  have hn : exp r / 2 ≤ (n : ℝ) := by
    have he := Nat.lt_floor_add_one (exp r)
    change exp r < (n : ℝ) + 1 at he
    linarith [Real.add_one_le_exp r]
  have hn' : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have h1 : r / 2 ≤ log n := by
    have h := log_le_log (by positivity) hn
    rw [log_div (exp_pos _).ne' (by norm_num), log_exp] at h
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h2 : log n ≤ r := (log_le_iff_le_exp hn').mpr (Nat.floor_le (exp_pos _).le)
  have h3 := log_le_log (by linarith) h1
  rw [log_div (by linarith) (by norm_num)] at h3
  have h4 := log_le_log (by linarith) h2
  rw [abs_le] at ha ⊢
  constructor <;> linarith [le_abs_self d,
    Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

/-- There exists a real `C` bounding the sum of prime reciprocals in each band for `r ≥ 0` and
such that for `r ≥ 2` the product of `1 - 1/p` over primes up to `exp r` is at most `exp C / r`.
-/
theorem exists_mass_constant :
    ∃ C : ℝ, (∀ r, 0 ≤ r → ∑ p ∈ band r, recip p ≤ C) ∧
      ∀ r, 2 ≤ r → density (primes r) recip ≤ exp C / r := by
  obtain ⟨b, hb, h⟩ := mass_bounds
  let u := ∑ p ∈ primes 4, recip p
  have hu : 0 ≤ u := sum_nonneg fun _ _ => by unfold recip; positivity
  refine ⟨2 * b + u + 1, ?_, ?_⟩
  · intro r hr
    by_cases hr' : 4 ≤ r
    · rw [band, sum_sdiff_eq_sub (primes_mono (show r / 2 ≤ r by linarith))]
      have h₁ := (abs_le.mp (h r (by linarith))).2
      have h₂ := (abs_le.mp (h (r / 2) (by linarith))).1
      rw [log_div (by linarith) (by norm_num)] at h₂
      linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    · refine le_trans (b := u) (sum_le_sum_of_subset_of_nonneg
        (Subset.trans sdiff_subset (primes_mono (le_of_not_ge hr')))
        (fun p _ _ => by unfold recip; positivity)) (by linarith)
  · intro r hr
    have hx (p) (hp : p ∈ primes r) : recip p ≤ 1 :=
      (recip_bounds (mem_primes.mp hp).2).2.trans (by norm_num)
    refine (density_le_exp hx).trans ?_
    have e : exp (2 * b + u + 1) / r = exp (2 * b + u + 1 - log r) := by
      rw [exp_sub, exp_log (by linarith)]
    rw [e, exp_le_exp]
    linarith [(abs_le.mp (h r hr)).1]

/-- A common upper bound on the sum of prime reciprocals in `(exp (r/2), exp r]` for all
nonnegative `r`, chosen also to satisfy `density_primes`. -/
def massConstant := exists_mass_constant.choose

private theorem band_mass (r : ℝ) (hr : 0 ≤ r) : ∑ p ∈ band r, recip p ≤ massConstant :=
  exists_mass_constant.choose_spec.1 r hr

/-- For `r ≥ 2`, the product of `1 - 1/p` over primes up to `exp r` is at most
`exp massConstant / r`. -/
theorem density_primes (r : ℝ) (hr : 2 ≤ r) :
    density (primes r) recip ≤ exp massConstant / r :=
  exists_mass_constant.choose_spec.2 r hr

/-- The number of blocks, given by the natural ceiling of `2 * r`. -/
def depth (r : ℝ) := ⌈2 * r⌉₊

/-- The upper logarithmic endpoint `r / 2^i` of the block at index `i`. -/
def edge (r : ℝ) (i : ℕ) := r / 2 ^ i

/-- The primes whose logarithms lie in `(r / 2^(i+1), r / 2^i]`, for `i < depth r`. -/
def blocks (r : ℝ) (i : Fin (depth r)) := band (edge r i)

private theorem edge_succ (r : ℝ) (i : ℕ) : edge r (i + 1) = edge r i / 2 := by
  rw [edge, edge, pow_succ, div_div]

private theorem edge_anti {r : ℝ} (hr : 0 ≤ r) : Antitone (edge r) :=
  antitone_nat_of_succ_le fun i => by
    rw [edge_succ]
    exact half_le_self (by unfold edge; positivity)

private theorem mem_blocks {r : ℝ} {i : Fin (depth r)} {p : ℕ} :
    p ∈ blocks r i ↔ p ∈ primes (edge r i) ∧ p ∉ primes (edge r (i.val + 1)) := by
  rw [blocks, band, mem_sdiff, edge_succ]

/-- For a nonnegative cutoff `r`, distinct prime blocks are disjoint. -/
theorem blocks_disjoint {r : ℝ} (hr : 0 ≤ r) : Pairwise (Disjoint on blocks r) := by
  have aux (i j : Fin (depth r)) (h : i < j) : Disjoint (blocks r i) (blocks r j) := by
    refine disjoint_left.mpr fun p hi hj => (mem_blocks.mp hi).2 ?_
    exact primes_mono (edge_anti hr (show i.val + 1 ≤ j.val from h)) (mem_blocks.mp hj).1
  intro i j h
  exact (lt_or_gt_of_ne h).elim (aux i j) fun h' => (aux j i h').symm

/-- For nonnegative `r`, the union of the blocks consists of all primes up to `exp r`. -/
theorem blocks_union {r : ℝ} (hr : 0 ≤ r) : univ.biUnion (blocks r) = primes r := by
  ext p
  rw [mem_biUnion]
  constructor
  · rintro ⟨i, _, hi⟩
    have he : edge r i ≤ r := by simpa [edge] using edge_anti hr (Nat.zero_le i.val)
    exact primes_mono he (mem_blocks.mp hi).1
  · intro hp
    have ex : ∃ n, n ≤ depth r ∧ p ∉ primes (edge r n) := by
      refine ⟨depth r, le_rfl, fun h => ?_⟩
      have h2 : 2 * r ≤ (2 : ℝ) ^ depth r :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := depth r)).le)
      have h3 : edge r (depth r) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have h4 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primes.mp hp).2.two_le
      have := (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mpr
        (h4.trans (mem_primes.mp h).1)
      linarith [log_two_gt_d9]
    obtain ⟨hle, hn⟩ := Nat.find_spec ex
    have hz : Nat.find ex ≠ 0 := by
      intro he
      apply hn
      rw [he]; simpa [edge] using hp
    let i : Fin (depth r) := ⟨Nat.find ex - 1, by omega⟩
    refine ⟨i, mem_univ i, mem_blocks.mpr ⟨?_, ?_⟩⟩
    · by_contra hh
      exact Nat.find_min ex (show i.val < Nat.find ex by dsimp [i]; omega) ⟨i.isLt.le, hh⟩
    · rwa [show i.val + 1 = Nat.find ex by dsimp [i]; omega]

/-- Every member of any block at any logarithmic cutoff is prime. -/
theorem block_prime {r : ℝ} (i : Fin (depth r)) {p : ℕ} (hp : p ∈ blocks r i) :
    p.Prime := (mem_primes.mp (mem_blocks.mp hp).1).2

/-- For nonnegative `r`, the sum of reciprocals in each prime block is at most `massConstant`. -/
theorem block_mass {r : ℝ} (hr : 0 ≤ r) (i : Fin (depth r)) :
    ∑ p ∈ blocks r i, recip p ≤ massConstant :=
  band_mass _ (by unfold edge; positivity)

private theorem budget_aux (r : ℝ) (K n : ℕ) :
    (∑ i ∈ range n, (2 * ((K : ℝ) + i)) * edge r i) +
        4 * (K + (n : ℝ) + 1) * edge r n = 4 * (K + 1 : ℝ) * r := by
  induction n with
  | zero => simp [edge]
  | succ n ih =>
    rw [sum_range_succ, edge_succ, Nat.cast_succ]
    linarith

/-- The product of the natural numbers in the union of the selected sets, counting each number
only once. -/
def divisor {J : ℕ} (t : Fin J → Finset ℕ) : ℕ :=
  ∏ p ∈ univ.biUnion t, p

variable {r : ℝ} (K : ℕ) {e : Option (Fin (depth r))} {t : Fin (depth r) → Finset ℕ}

/-- Every number in the union of a selection from the prime block expansion is prime. -/
theorem selected_prime (ht : t ∈ expansion (blocks r) K e) {p} (hp : p ∈ univ.biUnion t) :
    p.Prime := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  exact block_prime i ((expansion_subset _ _ ht i).1 hi)

private theorem divisor_pos (ht : t ∈ expansion (blocks r) K e) : 0 < divisor t :=
  prod_pos fun _ hp => (selected_prime K ht hp).pos

private theorem selected_disjoint (hr : 0 ≤ r) (ht : t ∈ expansion (blocks r) K e) :
    Pairwise (Disjoint on t) :=
  fun i j hij => Disjoint.mono (expansion_subset _ K ht i).1
    (expansion_subset _ K ht j).1 (blocks_disjoint hr hij)

/-- For a nonnegative logarithmic cutoff `r`, each divisor selected by the upper
polynomial or one of its corrections at accuracy `K` is at most `exp (4(K+1)r)`. -/
theorem divisor_bound (hr : 0 ≤ r) (ht : t ∈ expansion (blocks r) K e) :
    (divisor t : ℝ) ≤ exp (4 * (K + 1 : ℝ) * r) := by
  rw [← log_le_iff_le_exp (by exact_mod_cast divisor_pos K ht), divisor, Nat.cast_prod,
    log_prod (fun _ hp => by exact_mod_cast (selected_prime K ht hp).ne_zero),
    sum_biUnion (fun _ _ _ _ hij => selected_disjoint K hr ht hij)]
  calc
    _ ≤ ∑ i : Fin (depth r), 2 * ((K : ℝ) + i.val) * edge r i := by
      refine sum_le_sum fun i _ => ?_
      calc
        _ ≤ ∑ _p ∈ t i, edge r i := by
          refine sum_le_sum fun p hp => ?_
          have h := mem_primes.mp (mem_blocks.mp ((expansion_subset _ K ht i).1 hp)).1
          exact (log_le_iff_le_exp (by exact_mod_cast h.2.pos)).mpr h.1
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by unfold edge; positivity)
          exact_mod_cast (expansion_subset _ K ht i).2
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i => 2 * ((K : ℝ) + i) * edge r i)]
      exact le_trans (le_add_of_nonneg_right (by unfold edge; positivity)) (budget_aux r K _).le

private theorem selected_recover (hr : 0 ≤ r) (ht : t ∈ expansion (blocks r) K e)
    (i : Fin (depth r)) : (divisor t).primeFactors ∩ blocks r i = t i := by
  rw [divisor, Nat.primeFactors_prod (fun _ hp => selected_prime K ht hp)]
  ext p
  rw [mem_inter, mem_biUnion]
  constructor
  · rintro ⟨⟨j, _, hj⟩, hi⟩
    have hij : i = j := by
      by_contra h
      exact disjoint_left.mp (blocks_disjoint hr h) hi ((expansion_subset _ K ht j).1 hj)
    exact hij.symm ▸ hj
  · exact fun h => ⟨⟨i, mem_univ i, h⟩, (expansion_subset _ K ht i).1 h⟩

/-- For `r ≥ 0` the expansion of the upper polynomial or any one correction at parameter `K` has
at most `exp (4 * (K + 1) * r)` selections. -/
theorem expansion_card (hr : 0 ≤ r) (e : Option (Fin (depth r))) :
    ((expansion (blocks r) K e).card : ℝ) ≤ exp (4 * (K + 1 : ℝ) * r) := by
  let y := exp (4 * (K + 1 : ℝ) * r)
  have h : (expansion (blocks r) K e).card ≤ (Ioc 0 ⌊y⌋₊).card := by
    refine card_le_card_of_injOn divisor (fun t ht => mem_Ioc.mpr ⟨divisor_pos K ht,
      (Nat.le_floor_iff (exp_pos _).le).mpr (divisor_bound K hr ht)⟩) ?_
    intro t ht u hu h
    funext i
    rw [← selected_recover K hr ht i, ← selected_recover K hr hu i, h]
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  exact (Nat.le_floor_iff (exp_pos _).le).mp h

end MetaMathlibExt.SemigroupPrimes
