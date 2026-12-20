/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HigherANumbersLatticeCountSums
public import MathlibExt.NumberTheory.HigherANumbersPeriodicSumFloorMulPowModEq
import MathlibExt.NumberTheory.HigherANumbersPeriodicSumSumFloorDifference
import MathlibExt.NumberTheory.HigherANumbersPeriodicSumSumHigherANumberDeltaEq
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifting the parameter of the higher `a`-number lattice count

The shift multiplies `γ` by `p`, so the `γ`-cutoff at level `n + 1` is the old cutoff at
level `n`. Apart from the constant `-λ`, the difference of the two remainders consists of
floor corrections and one new term from each of the two sums for the `τ`-cutoff. These terms
are determined by residues of `p ^ n`, which eventually repeat even for moduli divisible by `p`.
-/

namespace MetaMathlibExt

-- Refine a given period so that the powers of p also repeat modulo M.
private lemma exists_period_with_pow_modEq (p M : ℕ) (hM : 0 < M) (f : ℕ → ℚ)
    (hf : ∃ N L : ℕ, 0 < L ∧ ∀ n ≥ N, f (n + L) = f n) :
    ∃ N L : ℕ, 0 < L ∧ ∀ n ≥ N, f (n + L) = f n ∧ p ^ n ≡ p ^ (n + L) [MOD M] := by
  obtain ⟨N, L, hL, hper⟩ := hf
  let g (i : ℕ) : Fin M := ⟨p ^ (i * L) % M, Nat.mod_lt _ hM⟩
  obtain ⟨i, j, hij, he⟩ : ∃ i j, i < j ∧ g i = g j := by
    obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite g
    rcases hne.lt_or_gt with h | h
    · exact ⟨a, b, h, hab⟩
    · exact ⟨b, a, h, hab.symm⟩
  refine ⟨max N (i * L), (j - i) * L, Nat.mul_pos (by omega) hL, fun n hn => ?_⟩
  obtain ⟨hn, hi⟩ := max_le_iff.mp hn
  constructor
  · generalize j - i = k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hper _ (by omega), ih]
  · have hm : p ^ (i * L) ≡ p ^ (j * L) [MOD M] := congrArg Fin.val he
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [add_right_comm, ← Nat.add_mul, Nat.add_sub_of_le hij.le, pow_add, pow_add]
    exact hm.mul_right _

-- Multiplying by the reciprocal turns a congruence of powers into an integral translation
-- by a multiple of k. This controls both parts of the cutoff at once.
private lemma cutoff_congr {p n m k : ℕ} {x : ℚ} (hx : 0 < x)
    (h : p ^ n ≡ p ^ m [MOD x⁻¹.den * k]) :
    Int.fract ((p : ℚ) ^ m / x) = Int.fract ((p : ℚ) ^ n / x) ∧
      ⌊(p : ℚ) ^ n / x⌋₊ ≡ ⌊(p : ℚ) ^ m / x⌋₊ [MOD k] := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp (Int.natCast_modEq_iff.mpr h)
  have ht' := congrArg (fun z : ℤ => (z : ℚ)) ht
  push_cast at ht'
  have he : (p : ℚ) ^ m / x = (p : ℚ) ^ n / x + ((↑k * (x⁻¹.num * t) : ℤ) : ℚ) := by
    rw [ht', ← inv_mul_eq_div, ← inv_mul_eq_div]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨by rw [he, Int.fract_add_intCast], Int.natCast_modEq_iff.mp ?_⟩
  rw [Int.natCast_floor_eq_floor (by positivity), Int.natCast_floor_eq_floor (by positivity),
    he, Int.floor_add_intCast]
  exact Int.modEq_iff_add_fac.mpr ⟨_, rfl⟩

private lemma floorSumCorrection_congr {p n m : ℕ} {x : ℚ} (hx : 0 < x)
    (h : p ^ n ≡ p ^ m [MOD x⁻¹.den * x.den]) :
    floorSumCorrection p x m = floorSumCorrection p x n := by
  obtain ⟨hf, hc⟩ := cutoff_congr hx h
  have hd : primeToPDen p x ∣ x.den := Nat.div_dvd_of_dvd (by
    simpa only [Nat.padicValNat_def] using pow_multiplicity_dvd p x.den)
  unfold floorSumCorrection
  rw [hf, (hc.of_dvd hd).symm]

private noncomputable def latticeRemainder (p d r : ℕ) (lam : ℚ) (n : ℕ) : ℚ :=
  higherANumberLatticeCount p d r n -
    1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d r)⁻¹) * (p : ℚ) ^ (2 * n) - lam * n

private lemma lattice_remainder_step (p d r s : ℕ) [Fact p.Prime] (hd : d ∣ p - 1)
    (ht : 1 ≤ towerTau p d) (hs : towerGamma p d s = towerGamma p d r * p)
    (lam : ℚ) (n : ℕ) :
    latticeRemainder p d s lam (n + 1) = latticeRemainder p d r lam n - lam +
      (floorSumCorrection p (towerTau p d) (n + 1) - floorSumCorrection p (towerTau p d) n) -
      (floorSumCorrection p (towerGamma p d s) (n + 1) -
        floorSumCorrection p (towerGamma p d r) n) +
      1 / 2 * (1 - 1 / (p : ℚ)) * (1 - 1 / (tauDen p d : ℚ)) *
        Int.fract ((towerTau p d)⁻¹ * (p : ℚ) ^ (n + 1)) -
      deltaZeroSumCorrection p d (towerTau p d)⁻¹ (n + 1) := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hcut : (p : ℚ) ^ (n + 1) / towerGamma p d s = (p : ℚ) ^ n / towerGamma p d r := by
    rw [hs, pow_succ, mul_div_mul_right _ _ hp]
  have hscale : (towerGamma p d s)⁻¹ * (p : ℚ) ^ (n + 1) =
      (towerGamma p d r)⁻¹ * (p : ℚ) ^ n := by
    rwa [inv_mul_eq_div, inv_mul_eq_div]
  unfold latticeRemainder
  rw [(higherANumberLatticeCount_eq_sums p d hd s (n + 1)).2,
    (higherANumberLatticeCount_eq_sums p d hd r n).2, sum_floor_difference p d hd s,
    sum_floor_difference p d hd r, hcut, sum_higherANumberDelta_eq p d hd ht (n + 1),
    sum_higherANumberDelta_eq p d hd ht n, Finset.sum_range_succ _ (n + 1),
    Finset.sum_range_succ _ (n + 1), Nat.cast_add, Nat.cast_one]
  linear_combination -1 / 2 * (1 - 1 / (tauDen p d : ℚ)) * hscale

/-- **Passing from $r_0$ to $(r_0 + 1)p + 1$.** Let $p$ be a prime, $d$ a natural number
dividing $p - 1$ and $r_0$ a natural number, and put $r_1 = (r_0 + 1)p + 1$. Write
$\tau = (p + 1)/d$, $\gamma_k = ((p - 1) r_k + (p + 1))/d$ for $k = 0, 1$, and $a^r(X_n)$ for
the lattice-point expression of Theorem 1. For a rational $\lambda$ and $k = 0, 1$ let
$f_k(n) = a^{r_k}(X_n) - \tfrac12 (\tau^{-1} - \gamma_k^{-1}) p^{2n} - \lambda n$. Then for every
rational $\lambda$: if there are $N$ and $L > 0$ with $f_0(n + L) = f_0(n)$ for all $n \ge N$,
then there are $N'$ and $L' > 0$ with $f_1(n + L') = f_1(n)$ for all $n \ge N'$. Moreover
$D_{\gamma_1^{-1}} = D_{\gamma_0^{-1}} + 1$, where $D_x = -v_p(x)$ is the delay of the base-$p$
expansion of a rational $x$.

The first part is the paper's statement that the linear coefficients agree, $\lambda_1 = \lambda_0$.

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Proposition 7 (`integers-2026-A78-prop-7`). -/
public theorem higherANumberLatticeCount_shift (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1)
    (r₀ : ℕ) :
    (∀ lam : ℚ,
        (∃ N L : ℕ, 0 < L ∧ ∀ n ≥ N,
          higherANumberLatticeCount p d r₀ (n + L) -
              1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d r₀)⁻¹) * (p : ℚ) ^ (2 * (n + L)) -
              lam * (n + L : ℕ) =
            higherANumberLatticeCount p d r₀ n -
              1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d r₀)⁻¹) * (p : ℚ) ^ (2 * n) - lam * n) →
        ∃ N L : ℕ, 0 < L ∧ ∀ n ≥ N,
          higherANumberLatticeCount p d ((r₀ + 1) * p + 1) (n + L) -
              1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d ((r₀ + 1) * p + 1))⁻¹) *
                (p : ℚ) ^ (2 * (n + L)) - lam * (n + L : ℕ) =
            higherANumberLatticeCount p d ((r₀ + 1) * p + 1) n -
              1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d ((r₀ + 1) * p + 1))⁻¹) *
                (p : ℚ) ^ (2 * n) - lam * n) ∧
      basePDelay p (towerGamma p d ((r₀ + 1) * p + 1))⁻¹ =
        basePDelay p (towerGamma p d r₀)⁻¹ + 1 := by
  have hp := (Fact.out : p.Prime).one_lt
  have hdpos := Nat.pos_of_dvd_of_pos hd (Nat.sub_pos_of_lt hp)
  have ht : 1 ≤ towerTau p d := by
    rw [towerTau, le_div_iff₀ (by positivity), one_mul]
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp) hd
    exact_mod_cast (show d ≤ p + 1 by omega)
  have hg : 0 < towerGamma p d r₀ := by
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp
    unfold towerGamma
    positivity
  let r₁ := (r₀ + 1) * p + 1
  have hs : towerGamma p d r₁ = towerGamma p d r₀ * p := by
    simp only [r₁, towerGamma, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring
  constructor
  · intro lam hper
    let D (x : ℚ) := (x⁻¹).den * x.den
    let M := D (towerTau p d) * (D (towerGamma p d r₀) * D (towerGamma p d r₁))
    have hD (x : ℚ) : 0 < D x := Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)
    have hM : 0 < M := Nat.mul_pos (hD _) (Nat.mul_pos (hD _) (hD _))
    obtain ⟨N, L, hL, h⟩ := exists_period_with_pow_modEq p M hM
      (latticeRemainder p d r₀ lam) hper
    refine ⟨N + 1, L, hL, ?_⟩
    rintro (_ | n) hn
    · omega
    obtain ⟨hf, hm⟩ := h n (by omega)
    have hτ : p ^ n ≡ p ^ (n + L) [MOD D (towerTau p d)] := hm.of_dvd (dvd_mul_right _ _)
    have h₀ : p ^ n ≡ p ^ (n + L) [MOD D (towerGamma p d r₀)] :=
      hm.of_dvd (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    have h₁ : p ^ n ≡ p ^ (n + L) [MOD D (towerGamma p d r₁)] :=
      hm.of_dvd (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
    have ht' := zero_lt_one.trans_le ht
    have hg' : 0 < towerGamma p d r₁ := by rw [hs]; positivity
    have hτ' : p ^ (n + 1) ≡ p ^ (n + L + 1) [MOD (towerTau p d)⁻¹.den * (tauDen p d * p)] := by
      rw [pow_succ, pow_succ, ← mul_assoc]
      exact hτ.mul_right' p
    obtain ⟨hfract, hfloor⟩ := cutoff_congr ht' hτ'
    have hδ : deltaZeroSumCorrection p d (towerTau p d)⁻¹ (n + L + 1) =
        deltaZeroSumCorrection p d (towerTau p d)⁻¹ (n + 1) := by
      unfold deltaZeroSumCorrection
      rw [inv_mul_eq_div, inv_mul_eq_div, hfloor.symm]
    change latticeRemainder p d r₁ lam (n + 1 + L) = latticeRemainder p d r₁ lam (n + 1)
    rw [add_right_comm n 1 L, lattice_remainder_step p d r₀ r₁ hd ht hs lam (n + L),
      lattice_remainder_step p d r₀ r₁ hd ht hs lam n, hf, hδ, inv_mul_eq_div, inv_mul_eq_div,
      hfract, floorSumCorrection_congr ht' hτ, floorSumCorrection_congr hg h₀,
      floorSumCorrection_congr ht' (n := n + 1) (m := n + L + 1)
        (by rw [pow_succ, pow_succ]; exact hτ.mul_right _),
      floorSumCorrection_congr hg' (n := n + 1) (m := n + L + 1)
        (by rw [pow_succ, pow_succ]; exact h₁.mul_right _)]
  · rw [hs, basePDelay, basePDelay, padicValRat.inv, padicValRat.inv, neg_neg, neg_neg,
      padicValRat.mul hg.ne' (by positivity), padicValRat.self hp]

end MetaMathlibExt
