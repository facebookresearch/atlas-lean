/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Defs
public import MathlibExt.NumberTheory.MaynardSieve.Profile.Basic
public import MathlibExt.NumberTheory.MaynardSieve.CoprimeRemoval
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Arith
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Basic
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Quadratic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic
import MathlibExt.NumberTheory.MaynardSieve.RiemannSum.LogWeightedSums
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Asymptotic
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Tails

/-!
# Maynard's sieve: the smooth choice of `y` and the asymptotic of `S₁`

For a smooth Maynard profile `F`, Maynard's choice `y_r = F(log r₁ / L, …, log r_k / L)` on
squarefree `r₁ ⋯ r_k` coprime to `W`, and the quadratic form `Q₁` of the sieve weights built
from it, `Q₁ / ((φ(W)/W) L)^k → I_k(F)`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), Lemma 5.1, display (6.3) and Lemma 6.2.
-/

/-!
## Diagonalisation of Maynard's `S₁`

The algebraic part of the proof of Lemma 5.1 of J. Maynard, *Small gaps between primes*
(arXiv:1311.4600): for a supported family `y` with `|y| ≤ y_max`, the quadratic form
`∑_{d, e} λ_d λ_e / ∏ᵢ [dᵢ, eᵢ]`, restricted to `(dᵢ, eⱼ) = 1` for `i ≠ j`, equals
`∑_u y_u² / ∏ᵢ φ(uᵢ)` up to an error at most
`k² y_max² T^k σ_D σ^{k²}`, where `T = ∑_{u ≤ M, (u, W) = 1} μ(u)²/φ(u)`,
`σ = ∑_{s ≤ M} μ(s)²/φ(s)²` and `σ_D` is the part of `σ` over `s > 1` with all prime factors
above `D` (every prime `p ≤ D` divides `W`).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset

variable {k M W : ℕ} {y : (Fin k → ℕ) → ℝ}

/-- Diagonalisation of `S₁` (algebraic part of Maynard's Lemma 5.1, with the error term of
(5.11)–(5.12) left as explicit finite sums). -/
private theorem abs_sieveS1_sub_le (hy : IsSieveSupported M W y) {D : ℕ}
    (hD : ∀ p, p.Prime → p ≤ D → p ∣ W) {ymax : ℝ} (hymax : ∀ r, |y r| ≤ ymax) :
    |∑ d ∈ sieveBox k M, ∑ e ∈ sieveBox k M with ∀ i j, i ≠ j → Nat.Coprime (d i) (e j),
        sieveLambda M y d * sieveLambda M y e / ∏ i, (Nat.lcm (d i) (e i) : ℝ) -
      ∑ u ∈ sieveBox k M, y u ^ 2 / ∏ i, ((u i).totient : ℝ)| ≤
      (k : ℝ) ^ 2 * ymax ^ 2 * sumInvTotientCoprime M W ^ k * sumInvTotientSqTail M D *
        sumInvTotientSq M ^ (k ^ 2) := by
  set a : (Fin k → ℕ) → ℝ := fun d => sieveLambda M y d / ∏ i, (d i : ℝ) with ha
  set Z : (Fin k → ℕ) → ℝ := fun r => ∑ d ∈ sieveBox k M with ∀ i, r i ∣ d i, a d with hZdef
  have hQ : ∑ d ∈ sieveBox k M, ∑ e ∈ sieveBox k M with ∀ i j, i ≠ j → Nat.Coprime (d i) (e j),
        sieveLambda M y d * sieveLambda M y e / ∏ i, (Nat.lcm (d i) (e i) : ℝ) =
      ∑ t ∈ pairBox k M, (∏ p, pairWeight (fun n => (n.totient : ℝ)) p (t p)) *
        Z (rowLcm t) * Z (colLcm t) := by
    rw [← sum_sum_mul_prod_sum_divisors_gcd (sieveBox k M) subset_rfl a]
    refine sum_congr rfl fun d hd => ?_
    rw [sum_filter]
    refine sum_congr rfl fun e he => ?_
    rw [prod_sum_divisors_gcd_pairWeight _ d e (fun i => (Nat.gcd (d i) (e i) : ℝ))
      fun i => by exact_mod_cast Nat.sum_totient _]
    by_cases hc : ∀ i j, i ≠ j → Nat.Coprime (d i) (e j)
    · rw [ite_eq_left hc, ite_eq_left hc, mul_one]
      have hd0 : ∀ i, (d i : ℝ) ≠ 0 := fun i => by
        have := (mem_sieveBox.1 hd i).1; exact_mod_cast (show d i ≠ 0 by omega)
      have he0 : ∀ i, (e i : ℝ) ≠ 0 := fun i => by
        have := (mem_sieveBox.1 he i).1; exact_mod_cast (show e i ≠ 0 by omega)
      have hg0 : ∀ i, (Nat.gcd (d i) (e i) : ℝ) ≠ 0 := fun i => by
        have := (mem_sieveBox.1 hd i).1
        exact_mod_cast Nat.gcd_ne_zero_left (show d i ≠ 0 by omega)
      have hl : ∀ i, (Nat.lcm (d i) (e i) : ℝ) =
          (d i : ℝ) * e i / (Nat.gcd (d i) (e i) : ℝ) := fun i => by
        rw [eq_div_iff (hg0 i), mul_comm]
        exact_mod_cast Nat.gcd_mul_lcm (d i) (e i)
      simp_rw [hl]
      rw [prod_div_distrib, prod_mul_distrib, ha]
      have := prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => hd0 i
      have := prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => he0 i
      have := prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => hg0 i
      field_simp
    · rw [ite_eq_right hc, ite_eq_right hc, mul_zero, mul_zero]
  have := abs_sum_quadratic_sub_le (D := D) (h := fun n => (n.totient : ℝ)) (Y := y) (Z := Z)
    (I := ∅) (fun n => Nat.cast_nonneg _) (by simp)
    (fun a b hab => by simp only [Nat.totient_mul hab, Nat.cast_mul])
    (fun n hn _ => (Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)))) hD
    (fun r hr => by
      obtain ⟨h1, h2, h3, -⟩ := hy r hr
      exact ⟨h1, h2, h3, fun i hi => absurd hi (Finset.notMem_empty i)⟩)
    (fun r => sum_sieveLambda_div_prod hy r) hymax
  rw [card_empty, Nat.sub_zero] at this
  rw [hQ]
  exact this

end MathlibExt.NumberTheory.MaynardSieve

end

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology MathlibExt.NumberTheory.GPYMaynard

/-- **Maynard's smooth choice of `y`.** `maynardY k F L M W r = F(log r₁ / L, …, log r_k / L)`
for `r ∈ [1, M]^k` with `∏ rᵢ` squarefree, coprime to `W` and at most `M`, and `0` otherwise.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(arXiv:1311.4600v3), display (6.3), with `L = log R`; the explicit cutoff `∏ rᵢ ≤ M` (Maynard's
support condition `r < R` from Section 5) is written into the definition here. -/
noncomputable def maynardY (k : ℕ) (F : (Fin k → ℝ) → ℝ) (L : ℝ) (M W : ℕ)
    (r : Fin k → ℕ) : ℝ :=
  if r ∈ sieveBox k M ∧ Squarefree (∏ i, r i) ∧ Nat.Coprime (∏ i, r i) W ∧ ∏ i, r i ≤ M then
    F (fun i => Real.log (r i) / L) else 0

/-- **Maynard's `y` is supported on squarefree products coprime to `W` and at most `M`:**
`maynardY k F L M W` satisfies `IsSieveSupported M W`.

Source: derived here. -/
theorem isSieveSupported_maynardY (k : ℕ) (F : (Fin k → ℝ) → ℝ) (L : ℝ) (M W : ℕ) :
    IsSieveSupported M W (maynardY k F L M W) := by
  intro r hr
  unfold maynardY at hr
  by_contra h
  exact hr (ite_eq_right h)

/-- **Maynard's `y` is bounded by a bound for `F`:** if `|F x| ≤ C` for all `x`, then
`|maynardY k F L M W r| ≤ C` for all `r`.

Source: derived here. -/
theorem abs_maynardY_le {k : ℕ} {F : (Fin k → ℝ) → ℝ} {C : ℝ} (hC : ∀ x, |F x| ≤ C)
    (L : ℝ) (M W : ℕ) (r : Fin k → ℕ) : |maynardY k F L M W r| ≤ C := by
  unfold maynardY
  split_ifs
  · exact hC _
  · simpa using (abs_nonneg _).trans (hC 0)

/-- **For `M = ⌊e^L⌋` the product bound in the support of `y` is automatic.** Suppose
`F x ≠ 0` implies `x₁ + ⋯ + x_k < 1`, and let `L > 0` and `rᵢ ≥ 1` for all `i`. If
`F(log r₁ / L, …, log r_k / L) ≠ 0`, then `∏ rᵢ ≤ ⌊e^L⌋`.

Source: derived here. -/
theorem prod_le_of_F_ne_zero {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hFs : ∀ x, F x ≠ 0 → ∑ i, x i < 1) {L : ℝ} (hL : 0 < L) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (hF : F (fun i => Real.log (r i) / L) ≠ 0) :
    ∏ i, r i ≤ ⌊Real.exp L⌋₊ := by
  have hs := hFs _ hF
  rw [← Finset.sum_div, div_lt_one hL] at hs
  have hpos : ∀ i, (0 : ℝ) < r i := fun i => by exact_mod_cast hr i
  have hlog : Real.log (∏ i, (r i : ℝ)) < L := by
    rw [Real.log_prod (fun i _ => (hpos i).ne')]; exact hs
  have : ((∏ i, r i : ℕ) : ℝ) ≤ Real.exp L := by
    push_cast
    have hp : 0 < ∏ i, (r i : ℝ) := Finset.prod_pos fun i _ => hpos i
    rw [← Real.exp_log hp]
    exact (Real.exp_lt_exp.mpr hlog).le
  exact Nat.le_floor this

/-- **The squarefree weight as a Möbius weight:** `sfWeight W f u = 1_{(u, W) = 1} μ(u)² f(u)`. -/
private theorem sfWeight_eq (W : ℕ) (f : ℕ → ℝ) (u : ℕ) :
    sfWeight W f u = if Nat.Coprime u W then ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 * f u
      else 0 := by
  unfold sfWeight
  rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
  by_cases h1 : Squarefree u <;> by_cases h2 : Nat.Coprime u W <;> simp [h1, h2]

/-- **Sums of the squarefree weight as Möbius-weighted sums over integers coprime to `W`:**
`∑_{u ∈ s} sfWeight W f u = ∑_{u ∈ s, (u, W) = 1} μ(u)² f(u)` for every finite set `s`.

Source: derived here. -/
theorem sum_sfWeight_eq (W : ℕ) (f : ℕ → ℝ) (s : Finset ℕ) :
    ∑ u ∈ s, sfWeight W f u = ∑ u ∈ s with Nat.Coprime u W,
      ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 * f u := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ => sfWeight_eq W f u

/-- **The diagonal form of `S₁` for Maynard's `y`.** With `M = ⌊e^L⌋`, `∑_u y_u² / ∏ φ(uᵢ) = ∑_{∏ uᵢ
squarefree, coprime to W} (∏ 1/φ(uᵢ)) F(log u / L)²` (Maynard, *Small gaps between primes*,
arXiv:1311.4600v3, proof of Lemma 6.2, display (6.4)). -/
private theorem sum_maynardY_sq_div {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hFs : ∀ x, F x ≠ 0 → ∑ i, x i < 1) {L : ℝ} (hL : 0 < L) (W : ℕ) :
    ∑ u ∈ sieveBox k ⌊Real.exp L⌋₊, maynardY k F L ⌊Real.exp L⌋₊ W u ^ 2 /
        ∏ i, ((u i).totient : ℝ) =
      ∑ u ∈ sieveBox k ⌊Real.exp L⌋₊ with Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W,
        (∏ i, (1 / ((u i).totient : ℝ))) * F (fun i => Real.log (u i) / L) ^ 2 := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu1 : ∀ i, 1 ≤ u i := fun i =>
    (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu i)).1
  have hprod : ∏ i, (1 / ((u i).totient : ℝ)) = 1 / ∏ i, ((u i).totient : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  unfold maynardY
  split_ifs with h1 h2 h2
  · rw [hprod]; ring
  · exact absurd ⟨h1.2.1, h1.2.2.1⟩ h2
  · have hF0 : F (fun i => Real.log (u i) / L) = 0 := by
      by_contra hF
      exact h1 ⟨hu, h2.1, h2.2, prod_le_of_F_ne_zero hFs hL hu1 hF⟩
    rw [hF0]; simp
  · simp

/-- **Maynard's `S₁` asymptotic for the quadratic form.** Let `F` be a smooth Maynard profile,
let `W(N) ≥ 1` be divisible by every prime `p ≤ D(N)` with `D(N) → ∞`, let `L(N) > 0`, and
suppose `(W/φ(W)) (1 + ∑_{p ∣ W} log p / p) / ((φ(W)/W) L) → 0`. With `M = ⌊e^L⌋` and Maynard's
`y_r = F(log r / L)`, the quadratic form `∑_{d,e} λ_d λ_e / ∏ [dᵢ, eᵢ]` over cross-coprime pairs,
divided by `((φ(W)/W) L)^k`, tends to `I_k(F)`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(arXiv:1311.4600v3), Lemma 5.1 and Lemma 6.2 (displays (6.4)-(6.9)), stated for the quadratic
form alone; the hypotheses on `W`, `D` and `L` in this form are derived here. -/
theorem tendsto_sieveQ₁_div {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : MathlibExt.NumberTheory.MaynardSieve.IsSmoothMaynardProfile k F) {W D : ℕ → ℕ}
    {L : ℕ → ℝ} (hW : ∀ N, 1 ≤ W N) (hWD : ∀ N p, p.Prime → p ≤ D N → p ∣ W N)
    (hD : Tendsto D atTop atTop) (hL : ∀ N, 0 < L N)
    (hE : Tendsto (fun N => ((W N : ℝ) / (W N).totient) *
        (1 + ∑ p ∈ (W N).primeFactors, Real.log p / p) /
          (((W N).totient : ℝ) / W N * L N)) atTop (𝓝 0)) :
    Tendsto (fun N =>
      (∑ d ∈ sieveBox k ⌊Real.exp (L N)⌋₊, ∑ e ∈ sieveBox k ⌊Real.exp (L N)⌋₊ with
          ∀ i j, i ≠ j → Nat.Coprime (d i) (e j),
        sieveLambda ⌊Real.exp (L N)⌋₊ (maynardY k F (L N) ⌊Real.exp (L N)⌋₊ (W N)) d *
          sieveLambda ⌊Real.exp (L N)⌋₊ (maynardY k F (L N) ⌊Real.exp (L N)⌋₊ (W N)) e /
            ∏ i, (Nat.lcm (d i) (e i) : ℝ)) /
        (((W N).totient : ℝ) / W N * L N) ^ k) atTop (𝓝 (maynardI k F)) := by
  obtain ⟨C₀, hC₀⟩ := abs_sum_moebius_sq_div_totient_sub_le
  obtain ⟨CF, hCF⟩ := IsSmoothMaynardProfile.exists_abs_le hF
  have hFs : ∀ x, F x ≠ 0 → ∑ i, x i < 1 := fun x hx =>
    (IsSmoothMaynardProfile.pos_and_sum_lt_one hF hx).2
  set M : ℕ → ℕ := fun N => ⌊Real.exp (L N)⌋₊ with hMdef
  set c : ℕ → ℝ := fun N => ((W N).totient : ℝ) / W N with hcdef
  set E : ℕ → ℝ := fun N => C₀ * (((W N : ℝ) / (W N).totient) *
    (1 + ∑ p ∈ (W N).primeFactors, Real.log p / p)) with hEdef
  set a : ℕ → ℕ → ℝ := fun N => sfWeight (W N) (fun u => 1 / (u.totient : ℝ)) with hadef
  have hc : ∀ N, 0 < c N := fun N => div_pos (by exact_mod_cast Nat.totient_pos.mpr (hW N))
    (by exact_mod_cast hW N)
  have ha0 : ∀ N n, 0 ≤ a N n := fun N n => sfWeight_nonneg (fun n => by positivity) n
  have hA : ∀ N, ∀ x : ℝ, 1 ≤ x → x ≤ Real.exp (1 * L N) →
      |(∑ u ∈ Icc 1 ⌊x⌋₊, a N u) - c N * Real.log x| ≤ E N := by
    intro N x hx _
    have := hC₀ (W N) (hW N) x hx
    rw [hadef]
    dsimp only
    rw [sum_sfWeight_eq]
    simp only [mul_one_div]
    refine this.trans (le_of_eq ?_)
    simp only [hEdef]; ring
  have hEc : Tendsto (fun N => E N / (c N * L N)) atTop (𝓝 0) := by
    have := hE.const_mul C₀
    rw [mul_zero] at this
    refine this.congr fun N => ?_
    simp only [hEdef, hcdef]; ring
  -- the Riemann sum over all tuples
  have hRS := tendsto_sum_prod_mul_div_pow k (T := 1) zero_le_one
    ((hF.1.of_le (by exact_mod_cast le_top)).pow 2)
    (fun x ⟨i, hi⟩ => by rw [IsSmoothMaynardProfile.apply_eq_zero_of_one_le hF hi]; ring)
    ha0 hc hL hA hEc
  rw [show (∫ x in Set.Icc (0 : Fin k → ℝ) (fun _ => 1), F x ^ 2) = maynardI k F from rfl] at hRS
  simp only [one_mul] at hRS
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  -- notation for the three sums
  set X : ℕ → ℝ := fun N => ∑ u ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 (M N)),
    (∏ i, a N (u i)) * F (fun i => Real.log (u i) / L N) ^ 2 with hXdef
  set Q : ℕ → ℝ := fun N => ∑ d ∈ sieveBox k (M N), ∑ e ∈ sieveBox k (M N) with
      ∀ i j, i ≠ j → Nat.Coprime (d i) (e j),
    sieveLambda (M N) (maynardY k F (L N) (M N) (W N)) d *
      sieveLambda (M N) (maynardY k F (L N) (M N) (W N)) e /
        ∏ i, (Nat.lcm (d i) (e i) : ℝ) with hQdef
  set A : ℕ → ℝ := fun N => ∑ v ∈ Icc 1 (M N), a N v with hAdef
  have hA0 : ∀ N, 0 ≤ A N := fun N => Finset.sum_nonneg fun v _ => ha0 N v
  have hAle : ∀ N, A N ≤ c N * L N + E N := by
    intro N
    have hM1 : (1 : ℝ) ≤ M N := by
      have : 1 ≤ Real.exp (L N) := Real.one_le_exp (hL N).le
      exact_mod_cast Nat.le_floor (by exact_mod_cast this)
    have hMle : (M N : ℝ) ≤ Real.exp (1 * L N) := by
      rw [one_mul]; exact Nat.floor_le (Real.exp_pos _).le
    have h := hA N (M N) hM1 hMle
    rw [Nat.floor_natCast] at h
    have hlog : Real.log (M N) ≤ L N := by
      rw [one_mul] at hMle
      have := Real.log_le_log (by linarith) hMle
      rwa [Real.log_exp] at this
    have : A N - c N * Real.log (M N) ≤ E N := (le_abs_self _).trans h
    nlinarith [(hc N).le]
  have hcLE : ∀ N, 0 ≤ c N * L N + E N := fun N => (hA0 N).trans (hAle N)
  have hTφ : ∀ N, sumInvTotientCoprime (M N) (W N) = A N := by
    intro N
    rw [hAdef, sumInvTotientCoprime]
    dsimp only
    rw [hadef]; dsimp only
    rw [sum_sfWeight_eq]
    simp only [mul_one_div]
  have hDev : ∀ᶠ N in atTop, (1 : ℝ) ≤ D N := by
    filter_upwards [hD.eventually_ge_atTop 1] with N hN
    exact_mod_cast hN
  have hP : ∀ N, (1 : ℝ) ≤ D N → ∑ p ∈ Icc 1 (M N) with p.Prime ∧ D N < p,
      (1 / (p.totient : ℝ)) ^ 2 ≤ 4 * Real.exp 4 / D N := by
    intro N hN
    refine le_trans (le_of_eq ?_) (sum_moebius_sq_div_totient_sq_le_of_lt hN
      (S := (Icc 1 (M N)).filter fun p => p.Prime ∧ D N < p) ?_)
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hpp := (Finset.mem_filter.mp hp).2.1
      rw [ArithmeticFunction.moebius_apply_prime hpp]
      push_cast; ring
    · intro p hp
      obtain ⟨-, hpp, hDp⟩ := Finset.mem_filter.mp hp
      refine ⟨hpp.two_le, fun q hq => ?_⟩
      rw [Nat.Prime.primeFactors hpp, Finset.mem_singleton] at hq
      subst hq; exact_mod_cast hDp
  have hσD : ∀ N, (1 : ℝ) ≤ D N → sumInvTotientSqTail (M N) (D N) ≤ 4 * Real.exp 4 / D N := by
    intro N hN
    refine sum_moebius_sq_div_totient_sq_le_of_lt hN fun s hs => ?_
    obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
    exact ⟨(Finset.mem_Icc.mp hs1).1, fun p hp => by exact_mod_cast hs2 p hp⟩
  have hσ : ∀ N, sumInvTotientSq (M N) ≤ Real.exp 2 := fun N =>
    sum_moebius_sq_div_totient_sq_le _
  have hσ0 : ∀ N, 0 ≤ sumInvTotientSq (M N) := fun N =>
    Finset.sum_nonneg fun s _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  -- the removal of the pairwise coprimality
  have hXY : ∀ N, (1 : ℝ) ≤ D N → |X N - ∑ u ∈ sieveBox k (M N),
      maynardY k F (L N) (M N) (W N) u ^ 2 / ∏ i, ((u i).totient : ℝ)| ≤
        CF ^ 2 * (k * k) * (4 * Real.exp 4 / D N) * (c N * L N + E N) ^ k := by
    intro N hN
    rw [sum_maynardY_sq_div hFs (hL N) (W N)]
    have h := abs_sum_prod_sfWeight_sub_le (k := k) (M := M N) (hWD N)
      (fun u => 1 / (u.totient : ℝ)) (fun n => by positivity)
      (fun a b hab => by rw [Nat.totient_mul hab]; push_cast; ring)
      (fun u => F (fun i => Real.log (u i) / L N) ^ 2) (CF ^ 2)
      (fun u => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCF _) 2)
    refine h.trans ?_
    have hPa := hP N hN
    have hAa : (∑ v ∈ Icc 1 (M N), sfWeight (W N) (fun u => 1 / (u.totient : ℝ)) v) ^ k ≤
        (c N * L N + E N) ^ k := pow_le_pow_left₀ (hA0 N) (hAle N) k
    exact mul_le_mul (mul_le_mul_of_nonneg_left hPa (by positivity)) hAa
      (pow_nonneg (Finset.sum_nonneg fun v _ => sfWeight_nonneg (fun n => by positivity) v) k)
      (by positivity)
  have hQY : ∀ N, (1 : ℝ) ≤ D N → |Q N - ∑ u ∈ sieveBox k (M N),
      maynardY k F (L N) (M N) (W N) u ^ 2 / ∏ i, ((u i).totient : ℝ)| ≤
        (k : ℝ) ^ 2 * CF ^ 2 * (c N * L N + E N) ^ k * (4 * Real.exp 4 / D N) *
          Real.exp 2 ^ (k ^ 2) := by
    intro N hN
    have h := abs_sieveS1_sub_le (isSieveSupported_maynardY k F (L N) (M N) (W N)) (hWD N)
      (abs_maynardY_le hCF (L N) (M N) (W N))
    refine h.trans ?_
    rw [hTφ N]
    have hσD0 : 0 ≤ sumInvTotientSqTail (M N) (D N) :=
      Finset.sum_nonneg fun s _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
    gcongr
    all_goals first
      | exact hA0 N | exact hAle N | exact hσD N hN | exact hσ N | exact hσ0 N
      | exact pow_nonneg (hσ0 N) _
      | exact mul_nonneg (by positivity) (pow_nonneg (hcLE N) k)
      | exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (hcLE N) k))
          (div_nonneg (by positivity) (by positivity))
  -- conclude
  set K : ℝ := CF ^ 2 * (k * k) * (4 * Real.exp 4) +
    (k : ℝ) ^ 2 * CF ^ 2 * (4 * Real.exp 4) * Real.exp 2 ^ (k ^ 2) with hK
  have hdiff : ∀ᶠ N in atTop, |Q N / (c N * L N) ^ k - X N / (c N * L N) ^ k| ≤
      K * (1 / (D N : ℝ)) * (1 + E N / (c N * L N)) ^ k := by
    filter_upwards [hDev] with N hN
    have hcL : 0 < c N * L N := mul_pos (hc N) (hL N)
    have hpow : (c N * L N + E N) ^ k = (c N * L N) ^ k * (1 + E N / (c N * L N)) ^ k := by
      rw [← mul_pow]; congr 1; rw [mul_add, mul_one, mul_div_cancel₀ _ hcL.ne']
    rw [← sub_div, abs_div, abs_of_pos (pow_pos hcL k), div_le_iff₀ (pow_pos hcL k)]
    have h1 := hXY N hN
    have h2 := hQY N hN
    have htri := abs_sub_le (Q N) (∑ u ∈ sieveBox k (M N),
      maynardY k F (L N) (M N) (W N) u ^ 2 / ∏ i, ((u i).totient : ℝ)) (X N)
    rw [abs_sub_comm] at h1
    calc |Q N - X N| ≤ (k : ℝ) ^ 2 * CF ^ 2 * (c N * L N + E N) ^ k * (4 * Real.exp 4 / D N) *
          Real.exp 2 ^ (k ^ 2) + CF ^ 2 * (k * k) * (4 * Real.exp 4 / D N) *
            (c N * L N + E N) ^ k := htri.trans (add_le_add h2 h1)
      _ = K * (1 / (D N : ℝ)) * (1 + E N / (c N * L N)) ^ k * (c N * L N) ^ k := by
          rw [hpow, hK]; ring
  have hlim0 : Tendsto (fun N => K * (1 / (D N : ℝ)) * (1 + E N / (c N * L N)) ^ k) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun N => 1 / (D N : ℝ)) atTop (𝓝 0) := by
      have := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hD)
      simpa [Function.comp_def, one_div] using this
    have h2 : Tendsto (fun N => (1 + E N / (c N * L N)) ^ k) atTop (𝓝 ((1 + 0) ^ k)) :=
      (tendsto_const_nhds.add hEc).pow k
    simpa using (h1.const_mul K).mul h2
  have hfin : Tendsto (fun N => Q N / (c N * L N) ^ k - X N / (c N * L N) ^ k) atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hdiff) hlim0
  have := hRS.add hfin
  rw [add_zero] at this
  refine this.congr' (Eventually.of_forall fun N => ?_)
  change X N / (c N * L N) ^ k + (Q N / (c N * L N) ^ k - X N / (c N * L N) ^ k) =
    Q N / (c N * L N) ^ k
  ring

end MathlibExt.NumberTheory.MaynardSieve
