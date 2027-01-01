/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Quasispecies
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Normed.Group.Tannery
import MathlibExt.Probability.BinomialPoissonLimit

/-!
# Survival of the flattest: a middle plateau versus a sharp peak

Binary genotypes undergo independent per-site mutation. The equilibrium masses refer
respectively to the all-zero genotype and the entire middle Hamming class.

The central binomial coefficient bounds the terms defining the plateau eigenvalue.
For positive even word lengths and each fixed positive step, the middle-class return probability
is a sum of squares of binomial probabilities for two equally sized blocks. Its limit as
`ℓ → ∞`, `q → 0` and `ℓ q → a > 0` gives the corresponding coefficient of the eigenvalue series.
Truncating the finite equilibrium equation before taking limits lets us compare the two
candidate mean fitnesses without assuming that the limiting masses are positive.

## References

* [M. Berger and R. Cerf, *Survival of the flattest in the quasispecies model*
  (§1.7, Theorem 1.26 and (1.27))][bergercerf2024flattest].
* [M. Berger and R. Cerf,
  *Survival of the flattest in the quasispecies model*][bergercerf2025flattest].
-/

namespace WantedExt.Biology.SurvivalOfFlattestWanted

open Filter Topology
open MathlibExt.Biology.Dynamics.Quasispecies
open scoped BigOperators

@[expose] public section

/-- The sharp-peak/plateau fitness of a binary word `u ∈ {0,1}^ℓ` (`false` read as `0`): `δ`
at the all-zero word, `σ` on the middle Hamming class (words with `ℓ/2` ones; `⌊ℓ/2⌋` for odd
`ℓ`, which is not used in the limit theorem), and `1` elsewhere. The theorem uses only positive even
lengths, so the two classes are disjoint; at `ℓ = 0` or `1` the all-zero word is also in the
`⌊ℓ/2⌋` class, and the `δ` case takes precedence. Berger–Cerf take `ℓ` even (Section 1.7) and
`δ, σ ≥ 1` (Hypothesis 1.24). -/
noncomputable def sharpPeakPlateauFitness {ℓ : ℕ} (δ σ : ℝ) (u : Fin ℓ → Bool) : ℝ := by
  classical
  exact if u = (fun _ ↦ false) then δ
    else if hammingDist u (fun _ ↦ false) = ℓ / 2 then σ else 1

/-- The mutation kernel `M(u, v) = q^{d(u, v)} (1 - q)^{ℓ - d(u, v)}` of independent bit flips
with per-site probability `q`, for binary words `u`, `v` of length `ℓ`, where `d` is the Hamming
distance (so `d ≤ ℓ`). The definition accepts every real `q`; `q ∈ [0, 1]` is the probabilistic
reading. Berger–Cerf (1.3) take `q ∈ ]0, 1[`. -/
noncomputable def mutationKernel {ℓ : ℕ} (q : ℝ) (u v : Fin ℓ → Bool) : ℝ :=
  q ^ hammingDist u v * (1 - q) ^ (ℓ - hammingDist u v)

/-- A nonnegative normalized equilibrium `x` of the finite sharp-peak/plateau
mutation-selection matrix, for fitness `f` with values `δ`, `σ`, `1` and the mutation kernel `M`
with per-site probability `q`: `x(u) ≥ 0`, `∑_u x(u) = 1`, `λ = ∑_u f(u) x(u)` and
`λ x(v) = ∑_u x(u) f(u) M(u, v)` for every `v` (`x` a left eigenvector with eigenvalue its mean
fitness `λ`, as in Berger–Cerf (1.1)–(1.2)). Berger–Cerf assume a mutation matrix with positive
entries, here `q ∈ ]0, 1[`. -/
def IsSharpPeakPlateauEquilibrium {ℓ : ℕ} (δ σ q mean : ℝ)
    (x : (Fin ℓ → Bool) → ℝ) : Prop :=
  (∀ u, 0 ≤ x u) ∧ (∑ u, x u) = 1 ∧
    mean = ∑ u, sharpPeakPlateauFitness δ σ u * x u ∧
    ∀ v, mean * x v = ∑ u, x u * sharpPeakPlateauFitness δ σ u * mutationKernel q u v

/-- The total mass `∑_{u : d(u, 0⋯0) = ℓ/2} x(u)` that a function `x` on binary words
`u ∈ {0,1}^ℓ` puts on the middle Hamming class (`⌊ℓ/2⌋` for odd `ℓ`). -/
noncomputable def plateauMass {ℓ : ℕ} (x : (Fin ℓ → Bool) → ℝ) : ℝ := by
  classical
  exact ∑ u, if hammingDist u (fun _ ↦ false) = ℓ / 2 then x u else 0

/-- For real `a` and natural `n`, `k`, the `k`-th term `(a n)^{2k} / (2^{2k} (k!)^2)` of the
inner series in Berger–Cerf (1.27). Berger–Cerf use this term with `a > 0` and `n ≥ 1`. -/
noncomputable def plateauSeriesTerm (a : ℝ) (n k : ℕ) : ℝ :=
  (a * n) ^ (2 * k) / ((2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) ^ 2)

/-- `Λ` is a plateau eigenvalue: `Λ > 1`, each inner series converges, and
`∑_{n ≥ 1} e^{-a n} Λ^{-n} ∑_{k ≥ 0} (a n)^{2k} / (2^{2k} (k!)^2) = 1 / (σ - 1)`, the equation
(1.27) of Berger–Cerf. Berger–Cerf state (1.27) for `a > 0` and `σ > 1`. -/
def IsPlateauEigenvalue (a σ Λ : ℝ) : Prop :=
  1 < Λ ∧ (∀ n : ℕ, Summable (plateauSeriesTerm a (n + 1))) ∧
    HasSum (fun n : ℕ ↦ Real.exp (-a * (n + 1)) / Λ ^ (n + 1) *
      ∑' k : ℕ, plateauSeriesTerm a (n + 1) k) (1 / (σ - 1))

end

open Set

-- Express the summand as an even exponential-series coefficient times a binomial ratio.
private theorem term_eq (a : ℝ) (n k : ℕ) :
    plateauSeriesTerm a n k = (a * n) ^ (2 * k) / (2 * k).factorial *
      ((k.centralBinom : ℝ) / 4 ^ k) := by
  have h : (k.centralBinom : ℝ) * k.factorial * k.factorial = (2 * k).factorial := by
    exact_mod_cast (by simpa [Nat.centralBinom, two_mul] using
      Nat.add_choose_mul_factorial_mul_factorial k k :
      k.centralBinom * k.factorial * k.factorial = (2 * k).factorial)
  rw [plateauSeriesTerm, pow_mul (2 : ℝ), show (2 : ℝ) ^ 2 = 4 by norm_num, ← h]
  have hC : (k.centralBinom : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero k
  field_simp

private theorem term_bounds {a : ℝ} (ha : 0 ≤ a) (n k : ℕ) :
    (a * n) ^ (2 * k) / (2 * k + 1).factorial ≤ plateauSeriesTerm a n k ∧
      plateauSeriesTerm a n k ≤ (a * n) ^ (2 * k) / (2 * k).factorial := by
  rw [term_eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_mul, Nat.cast_ofNat]
  have h₁ : (4 : ℝ) ^ k ≤ (2 * (k : ℝ) + 1) * k.centralBinom := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
  have h₂ : (k.centralBinom : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast Nat.centralBinom_le_four_pow k
  constructor
  · calc
      _ = ((a * n) ^ (2 * k) / (2 * k).factorial) * (1 / (2 * (k : ℝ) + 1)) := by
        simp only [div_eq_mul_inv, mul_inv_rev, one_mul, mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        linarith
  · exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr h₂)

private theorem inner_summable {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : Summable (plateauSeriesTerm a n) :=
  .of_nonneg_of_le (fun k ↦ by unfold plateauSeriesTerm; positivity)
    (fun k ↦ (term_bounds ha n k).2) (Real.hasSum_cosh (a * n)).summable

private noncomputable def coeff (a : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-a * (n + 1)) * ∑' k, plateauSeriesTerm a (n + 1) k

private theorem coeff_mem {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : coeff a n ∈ Ioc 0 1 := by
  let t := a * ((n : ℝ) + 1)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hs := inner_summable ha (n + 1)
  have hu : (∑' k, plateauSeriesTerm a (n + 1) k) ≤ Real.cosh t :=
    hasSum_le (fun k ↦ by simpa [t] using (term_bounds ha (n + 1) k).2) hs.hasSum
      (Real.hasSum_cosh t)
  have hc : Real.cosh t ≤ Real.exp t := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]
  change 0 < Real.exp (-(a) * _) * _ ∧ Real.exp (-(a) * _) * _ ≤ 1
  constructor
  · apply mul_pos (Real.exp_pos _)
    exact hs.tsum_pos (fun k ↦ by unfold plateauSeriesTerm; positivity) 0
      (by simp [plateauSeriesTerm])
  · calc
      _ ≤ Real.exp (-t) * Real.exp t := by
        simpa only [t, neg_mul] using mul_le_mul_of_nonneg_left (hu.trans hc) (Real.exp_pos (-t)).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

-- Comparing with the odd exponential series gives a harmonic lower bound at the endpoint.
private theorem coeff_lower {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ((1 - Real.exp (-(2 * a))) / (2 * a)) / ((n : ℝ) + 1) ≤ coeff a n := by
  let t := a * ((n : ℝ) + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have hat : a ≤ t := by dsimp [t]; nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) n)]
  have hs := inner_summable ha.le (n + 1)
  have hl : Real.sinh t ≤ t * ∑' k, plateauSeriesTerm a (n + 1) k := by
    refine hasSum_le (fun k ↦ ?_) (Real.hasSum_sinh t) (hs.hasSum.mul_left t)
    calc
      _ = t ^ (2 * k) / (2 * k + 1).factorial * t := by rw [pow_succ]; ring
      _ ≤ _ := by
        rw [mul_comm t]
        simpa only [t, Nat.cast_add_one] using
          mul_le_mul_of_nonneg_right (term_bounds ha.le (n + 1) k).1 ht.le
  have hprod := mul_le_mul_of_nonneg_left hl (Real.exp_pos (-t)).le
  rw [Real.sinh_eq] at hprod
  have hcancel : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hsquare : Real.exp (-t) * Real.exp (-t) = Real.exp (-(2 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmono := Real.exp_le_exp.mpr (show -(2 * t) ≤ -(2 * a) by linarith)
  rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), coeff, neg_mul]
  change _ ≤ Real.exp (-t) * _ * _ * _
  have heq : 2 * t = ((n : ℝ) + 1) * (2 * a) := by dsimp [t]; ring
  rw [mul_assoc (_ * _), ← heq]
  nlinarith

private theorem coeff_not_summable {a : ℝ} (ha : 0 < a) : ¬ Summable (coeff a) := by
  let c := (1 - Real.exp (-(2 * a))) / (2 * a)
  have hc : 0 < c := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) (by positivity)
  intro h
  have h' : Summable (fun n : ℕ ↦ c * (1 / ((n : ℝ) + 1))) := by
    apply Summable.of_nonneg_of_le (fun n ↦ by positivity) _ h
    intro n
    simpa only [mul_one_div] using coeff_lower ha n
  have hs := (summable_mul_left_iff hc.ne').mp h'
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using hs))

private noncomputable def powerSum (a r : ℝ) : ℝ := ∑' n, coeff a n * r ^ (n + 1)

private theorem power_summable {a r : ℝ} (ha : 0 ≤ a) (hr : r ∈ Ico 0 1) :
    Summable (fun n ↦ coeff a n * r ^ (n + 1)) := by
  apply Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (coeff_mem ha n).1.le (pow_nonneg hr.1 _))
    (fun n ↦ mul_le_of_le_one_left (pow_nonneg hr.1 _) (coeff_mem ha n).2)
  exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr.1 hr.2)

private theorem continuousOn_powerSum {a r : ℝ} (ha : 0 ≤ a) (hr : r ∈ Ico 0 1) :
    ContinuousOn (powerSum a) (Icc 0 r) := by
  apply continuousOn_tsum (u := fun n : ℕ ↦ r ^ (n + 1)) (fun n ↦ by fun_prop)
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr.1 hr.2))
  intro n x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (coeff_mem ha n).1.le (pow_nonneg hx.1 _))]
  exact (mul_le_of_le_one_left (pow_nonneg hx.1 _) (coeff_mem ha n).2).trans
    (pow_le_pow_left₀ hx.1 hx.2 _)

private theorem strictMonoOn_powerSum {a : ℝ} (ha : 0 ≤ a) :
    StrictMonoOn (powerSum a) (Ico 0 1) := by
  intro r hr s hs hrs
  apply (power_summable ha hr).tsum_lt_tsum (i := 0) _ _ (power_summable ha hs)
  · intro n
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hrs.le _) (coeff_mem ha n).1.le
  · simpa using mul_lt_mul_of_pos_left hrs (coeff_mem ha 0).1

-- A finite partial sum exceeding the target at 1 already exceeds it just to the left.
private theorem exists_root {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    ∃ r ∈ Ioo (0 : ℝ) 1, powerSum a r = y := by
  obtain ⟨N, hN⟩ : ∃ N, y < ∑ n ∈ Finset.range N, coeff a n := by
    by_contra! h
    exact coeff_not_summable ha (summable_of_sum_range_le (fun i ↦ (coeff_mem ha.le i).1.le) h)
  let p (r : ℝ) := ∑ n ∈ Finset.range N, coeff a n * r ^ (n + 1)
  have h1 : y < p 1 := by simpa [p] using hN
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), y < p r :=
    hp.continuousAt.continuousWithinAt (Ioi_mem_nhds h1)
  have hpos : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  have hlt : ∀ᶠ r in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
  obtain ⟨s, hs, hs', hys⟩ := (hpos.and (hlt.and hev)).exists
  have hgeom := power_summable ha.le (show s ∈ Ico 0 1 from ⟨hs.le, hs'⟩)
  have hzero : powerSum a 0 = 0 := by simp [powerSum]
  have hupper : y ≤ powerSum a s := le_trans hys.le (hgeom.sum_le_tsum _
    (fun n _ ↦ mul_nonneg (coeff_mem ha.le n).1.le (pow_nonneg hs.le _)))
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hs.le (continuousOn_powerSum ha.le ⟨hs.le, hs'⟩)
    (show y ∈ Icc (powerSum a 0) (powerSum a s) from ⟨by simpa only [hzero] using hy.le, hupper⟩)
  refine ⟨r, ⟨hr.1.lt_of_ne ?_, lt_of_le_of_lt hr.2 hs'⟩, he⟩
  rintro rfl
  linarith

private theorem eigenvalue_iff {a σ L : ℝ} (ha : 0 ≤ a) (hL : 1 < L) :
    IsPlateauEigenvalue a σ L ↔ powerSum a L⁻¹ = 1 / (σ - 1) := by
  have hr : L⁻¹ ∈ Ico 0 1 := ⟨inv_nonneg.mpr (by linarith), inv_lt_one_of_one_lt₀ hL⟩
  have hs := (power_summable ha hr).hasSum
  have hh : HasSum (fun n : ℕ ↦ Real.exp (-a * (n + 1)) / L ^ (n + 1) *
        ∑' k, plateauSeriesTerm a (n + 1) k) (powerSum a L⁻¹) := by
    simpa only [powerSum, coeff, div_eq_mul_inv, inv_pow, mul_right_comm] using hs
  exact ⟨fun h ↦ hh.unique h.2.2, fun he ↦ ⟨hL, fun _ ↦ inner_summable ha _, he ▸ hh⟩⟩

private theorem existsUnique_eigenvalue {a σ : ℝ} (ha : 0 < a) (hσ : 1 < σ) :
    ∃! L : ℝ, IsPlateauEigenvalue a σ L := by
  obtain ⟨r, hr, he⟩ := exists_root ha (show 0 < 1 / (σ - 1) by positivity)
  have hL : 1 < r⁻¹ := (one_lt_inv₀ hr.1).mpr hr.2
  refine ⟨r⁻¹, (eigenvalue_iff ha.le hL).mpr (by simpa using he), ?_⟩
  intro L h
  have hL' := (eigenvalue_iff ha.le h.1).mp h
  have hr' : L⁻¹ ∈ Ico 0 1 := ⟨inv_nonneg.mpr (zero_le_one.trans h.1.le), inv_lt_one_of_one_lt₀ h.1⟩
  have hi := (strictMonoOn_powerSum ha.le).injOn hr' (show r ∈ Ico 0 1 from ⟨hr.1.le, hr.2⟩)
    (hL'.trans he.symm)
  simpa using congrArg (fun z : ℝ ↦ z⁻¹) hi

open Finset Polynomial

private def bitK (p : ℝ) (a b : Bool) : ℝ := if a ≠ b then p else 1 - p

private theorem kernel_prod {ℓ : ℕ} (p : ℝ) (u v : Fin ℓ → Bool) :
    mutationKernel p u v = ∏ i, bitK p (u i) (v i) := by
  unfold mutationKernel bitK hammingDist
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  congr 2
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ℓ)))
    (fun i ↦ u i ≠ v i)
  rw [Finset.card_univ, Fintype.card_fin] at h
  omega

private def mix (p q : ℝ) := p * (1 - q) + (1 - p) * q

private theorem kernel_comp {ℓ : ℕ} (p q : ℝ) (u v : Fin ℓ → Bool) :
    ∑ w, mutationKernel p u w * mutationKernel q w v = mutationKernel (mix p q) u v := by
  simp_rw [kernel_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b ↦ bitK p (u i) b * bitK q b (v i))]
  apply Finset.prod_congr rfl
  intro i _
  cases u i <;> cases v i <;> simp [bitK, mix] <;> ring

private abbrev wt {ℓ : ℕ} (v : Fin ℓ → Bool) := hammingDist v (fun _ ↦ false)

private theorem shell_polynomial {ℓ : ℕ} (p : ℝ) (u : Fin ℓ → Bool) :
    ∑ v, C (mutationKernel p u v) * X ^ wt v =
      (C (1 - p) * X + C p) ^ wt u * (C p * X + C (1 - p)) ^ (ℓ - wt u) := by
  let s (b : Bool) : ℝ[X] := if b ≠ false then X else 1
  have hw (v : Fin ℓ → Bool) : (X : ℝ[X]) ^ wt v = ∏ i, s (v i) := by
    simp [s, Finset.prod_ite, wt, hammingDist]
  have hsum (a : Bool) : ∑ b, C (bitK p a b) * s b =
      if a ≠ false then C (1 - p) * X + C p else C p * X + C (1 - p) := by
    cases a <;> simp [bitK, s]
  simp_rw [kernel_prod, map_prod, hw, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b ↦ C (bitK p (u i) b) * s b)]
  simp_rw [hsum]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  congr 2
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ℓ)))
    (fun i ↦ u i ≠ false)
  rw [Finset.card_univ, Fintype.card_fin] at h
  change _ = ℓ - (Finset.univ.filter (fun i ↦ u i ≠ false)).card
  omega

private theorem coeff_linear (a b : ℝ) (m k : ℕ) :
    ((C a * X + C b) ^ m).coeff k = m.choose k * a ^ k * b ^ (m - k) := by
  have h := Polynomial.comp_C_mul_X_coeff (p := (X + C b) ^ m) (r := a) (n := k)
  rw [pow_comp, add_comp, X_comp, C_comp, coeff_X_add_C_pow] at h
  rw [h]
  ring

private noncomputable def binTerm (m : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  m.choose k * p ^ k * (1 - p) ^ (m - k)

private noncomputable def midReturn (m : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ range (m + 1), binTerm m p k ^ 2

private theorem shell_mid {ℓ : ℕ} (p : ℝ) (u : Fin ℓ → Bool) (hℓ : Even ℓ) (hu : wt u = ℓ / 2) :
    plateauMass (mutationKernel p u) = midReturn (ℓ / 2) p := by
  obtain ⟨m, rfl⟩ := hℓ
  have hm : (m + m) / 2 = m := by omega
  have hc := congrArg (fun f : ℝ[X] ↦ f.coeff m) (shell_polynomial p u)
  rw [hu, hm, Nat.add_sub_cancel_left] at hc
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at hc
  conv at hc => rhs; rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_linear, eq_comm (a := m)] at hc
  unfold plateauMass midReturn
  rw [hm]
  change (∑ v, if wt v = m then mutationKernel p u v else 0) = _
  rw [hc]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ m := by simpa using hk
  rw [Nat.choose_symm hk', Nat.sub_sub_self hk']
  unfold binTerm
  ring

open ProbabilityTheory MeasureTheory Set

private theorem binTerm_limit {m : ℕ → ℕ} {p : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ j, p j ∈ Set.Icc 0 1) (hp0 : Tendsto p atTop (𝓝 0))
    (hscale : Tendsto (fun j ↦ (m j : ℝ) * p j) atTop (𝓝 t)) (k : ℕ) :
    Tendsto (fun j ↦ binTerm (m j) (p j) k) atTop (𝓝 (Real.exp (-t) * t ^ k / k.factorial)) := by
  have h := tendsto_binomial_real_singleton_poisson (p := fun j ↦ ⟨p j, hp j⟩)
    (r := ⟨t, ht⟩) hp0 hscale k
  rw [ProbabilityTheory.poissonMeasure_real_singleton ⟨t, ht⟩ k] at h
  simp only [binomial_real_singleton] at h
  convert h using 2 <;> rfl

private theorem binTerm_sq_le {p : ℝ} (hp : p ∈ Set.Icc 0 1) (m k : ℕ) :
    binTerm m p k ^ 2 ≤ (m * p) ^ k / k.factorial := by
  have h₁ : binTerm m p k ≤ 1 := by
    simpa only [binomial_real_singleton, binTerm] using
      (measureReal_le_one (μ := binomial m ⟨p, hp⟩) (s := {k}))
  have h₀ : 0 ≤ binTerm m p k := by
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hp.1 _))
      (pow_nonneg (sub_nonneg.mpr hp.2) _)
  calc
    _ ≤ binTerm m p k := by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
    _ ≤ (m.choose k : ℝ) * p ^ k := mul_le_of_le_one_right
      (mul_nonneg (by positivity) (pow_nonneg hp.1 _))
      (pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1]))
    _ ≤ ((m : ℝ) ^ k / k.factorial) * p ^ k :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k m) (pow_nonneg hp.1 _)
    _ = _ := by rw [mul_pow]; ring

private theorem midReturn_limit {m : ℕ → ℕ} {p : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ j, p j ∈ Set.Icc 0 1) (hp0 : Tendsto p atTop (𝓝 0))
    (hscale : Tendsto (fun j ↦ (m j : ℝ) * p j) atTop (𝓝 t)) :
    Tendsto (fun j ↦ midReturn (m j) (p j)) atTop
      (𝓝 (∑' k : ℕ, (Real.exp (-t) * t ^ k / k.factorial) ^ 2)) := by
  have h := tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (t + 1))
    (fun k ↦ (binTerm_limit ht hp hp0 hscale k).pow 2) (by
      filter_upwards [hscale.eventually (Iio_mem_nhds (show t < t + 1 by linarith))] with j hj k
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      apply (binTerm_sq_le (hp j) _ k).trans
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀
        (mul_nonneg (Nat.cast_nonneg _) (hp j).1) hj.le k) (by positivity))
  refine h.congr (fun j ↦ tsum_eq_sum fun k hk ↦ ?_)
  have hkm : m j < k := by simpa using hk
  simp [binTerm, Nat.choose_eq_zero_of_lt hkm]

private theorem shell_zero {ℓ : ℕ} (p : ℝ) :
    plateauMass (mutationKernel p (fun _ : Fin ℓ ↦ false)) = binTerm ℓ p (ℓ / 2) := by
  let z := fun _ : Fin ℓ ↦ false
  have hz : wt z = 0 := hammingDist_self _
  have h := congrArg (fun f : ℝ[X] ↦ f.coeff (ℓ / 2)) (shell_polynomial p z)
  simp only [hz, pow_zero, one_mul, Nat.sub_zero, coeff_linear, finsetSum_coeff,
    coeff_C_mul_X_pow, eq_comm (a := ℓ / 2)] at h
  exact h

private def flip (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => mix q (flip q n)

private theorem flip_mem {q : ℝ} (hq : q ∈ Set.Icc 0 1) (n : ℕ) : flip q n ∈ Set.Icc 0 1 := by
  induction n with
  | zero => exact ⟨by rfl, zero_le_one⟩
  | succ n ih =>
    change 0 ≤ mix q (flip q n) ∧ mix q (flip q n) ≤ 1
    unfold mix
    constructor
    · positivity [hq.1, ih.1, sub_nonneg.mpr hq.2, sub_nonneg.mpr ih.2]
    · nlinarith [mul_nonneg hq.1 ih.1, mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr ih.2)]

private theorem flip_limits {ℓ : ℕ → ℕ} {q : ℕ → ℝ} {a : ℝ}
    (hq : Tendsto q atTop (𝓝 0)) (hs : Tendsto (fun j ↦ (ℓ j : ℝ) * q j) atTop (𝓝 a)) (n : ℕ) :
    Tendsto (fun j ↦ flip (q j) n) atTop (𝓝 0) ∧
    Tendsto (fun j ↦ (ℓ j : ℝ) * flip (q j) n) atTop (𝓝 (a * n)) := by
  induction n with
  | zero => simp [flip]
  | succ n ih =>
    obtain ⟨hp, hL⟩ := ih
    have hf := (hq.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hp)).add
      ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub hq).mul hp)
    have h := (hs.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hp)).add
      (hL.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hq))
    refine ⟨by simpa [flip, mix] using hf, ?_⟩
    convert h using 2 <;> simp [flip, mix, Nat.cast_succ] <;> ring

-- The probability of reaching the moving middle shell from zero vanishes at any fixed step.
private theorem from_zero_limit {ℓ : ℕ → ℕ} {p : ℕ → ℝ} (he : ∀ j, Even (ℓ j))
    (hℓ : Tendsto ℓ atTop atTop) (hp : ∀ j, p j ∈ Set.Icc 0 1) (hp0 : Tendsto p atTop (𝓝 0)) :
    Tendsto (fun j ↦ binTerm (ℓ j) (p j) (ℓ j / 2)) atTop (𝓝 0) := by
  have hhalf := (Nat.tendsto_div_const_atTop (n := 2) (by decide)).comp hℓ
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).comp hhalf
  apply squeeze_zero' _ _ hg
  · exact .of_forall fun j ↦ mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (hp j).1 _))
      (pow_nonneg (sub_nonneg.mpr (hp j).2) _)
  · filter_upwards [hp0.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))] with j hj
    obtain ⟨m, hm⟩ := he j
    rw [binTerm, hm, show (m + m) / 2 = m by omega]
    have hc : ((m + m).choose m : ℝ) ≤ (4 : ℝ) ^ m := by
      exact_mod_cast (by simpa [Nat.centralBinom, two_mul] using Nat.centralBinom_le_four_pow m :
        (m + m).choose m ≤ 4 ^ m)
    calc
      _ ≤ ((m + m).choose m : ℝ) * p j ^ m := mul_le_of_le_one_right
        (mul_nonneg (by positivity) (pow_nonneg (hp j).1 _))
        (pow_le_one₀ (sub_nonneg.mpr (hp j).2) (by linarith [(hp j).1]))
      _ ≤ 4 ^ m * p j ^ m := mul_le_mul_of_nonneg_right hc (pow_nonneg (hp j).1 _)
      _ ≤ (1 / 2 : ℝ) ^ m := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (hp j).1) (by linarith) _
      _ = _ := by simp [Function.comp_def, hm, show (m + m) / 2 = m by omega]

private theorem fixed_step_return {ℓ : ℕ → ℕ} {q : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ j, Even (ℓ j)) (hq : ∀ j, q j ∈ Set.Icc 0 1) (hq0 : Tendsto q atTop (𝓝 0))
    (hs : Tendsto (fun j ↦ (ℓ j : ℝ) * q j) atTop (𝓝 a)) (n : ℕ) :
    Tendsto (fun j ↦ midReturn (ℓ j / 2) (flip (q j) (n + 1))) atTop (𝓝 (coeff a n)) := by
  let t := a * ((n : ℝ) + 1)
  have ht : 0 ≤ t / 2 := by dsimp [t]; positivity
  have hl := flip_limits hq0 hs (n + 1)
  have hf (j : ℕ) : ((ℓ j / 2 : ℕ) : ℝ) = (ℓ j : ℝ) / 2 := by
    obtain ⟨m, hm⟩ := he j
    rw [hm, show (m + m) / 2 = m by omega, Nat.cast_add]; ring
  have hscale : Tendsto (fun j ↦ ((ℓ j / 2 : ℕ) : ℝ) * flip (q j) (n + 1)) atTop (𝓝 (t / 2)) := by
    simpa only [hf, div_mul_eq_mul_div, Nat.cast_add_one, t] using hl.2.div_const 2
  have h := midReturn_limit ht (fun j ↦ flip_mem (hq j) _) hl.1 hscale
  convert h using 2
  unfold coeff
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  have hex : Real.exp (-a * ((n : ℝ) + 1)) = Real.exp (-(t / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; dsimp [t]; ring
  rw [hex, plateauSeriesTerm, Nat.cast_add_one]
  change _ * (t ^ (2 * k) / ((2 : ℝ) ^ (2 * k) * _)) = _
  simp only [mul_pow, ← pow_mul, Nat.mul_comm k 2, div_eq_mul_inv, mul_inv_rev]
  ring_nf
  norm_num [one_div]

-- Propagate an observable through the neutral kernel before using the equilibrium equation.
private noncomputable def advance {ℓ : ℕ} (p : ℝ) (g : (Fin ℓ → Bool) → ℝ) (u : Fin ℓ → Bool) :=
  ∑ v, mutationKernel p u v * g v

private theorem advance_comp {ℓ : ℕ} (p q : ℝ) (g : (Fin ℓ → Bool) → ℝ) (u : Fin ℓ → Bool) :
    advance p (advance q g) u = advance (mix p q) g u := by
  unfold advance
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, kernel_comp]

private theorem advance_zero {ℓ : ℕ} (g : (Fin ℓ → Bool) → ℝ) (u : Fin ℓ → Bool) :
    advance 0 g u = g u := by
  classical
  unfold advance
  rw [Finset.sum_eq_single u]
  · simp [mutationKernel]
  · intro v _ hv
    simp [mutationKernel, zero_pow (hammingDist_ne_zero.mpr hv.symm)]
  · simp

private theorem kernel_sum {ℓ : ℕ} (p : ℝ) (u : Fin ℓ → Bool) : ∑ v, mutationKernel p u v = 1 := by
  simp_rw [kernel_prod]
  rw [← Fintype.prod_sum (fun i b ↦ bitK p (u i) b)]
  apply Finset.prod_eq_one
  intro i _
  cases u i <;> simp [bitK]

private theorem kernel_pos {ℓ : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (u v : Fin ℓ → Bool) :
    0 < mutationKernel p u v := by
  exact mul_pos (pow_pos hp.1 _) (pow_pos (sub_pos.mpr hp.2) _)

private theorem shell_mem {ℓ : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (u : Fin ℓ → Bool) :
    plateauMass (mutationKernel p u) ∈ Set.Icc 0 1 := by
  have hn (v : Fin ℓ → Bool) : 0 ≤ mutationKernel p u v :=
    mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)
  unfold plateauMass
  constructor
  · exact sum_nonneg (fun _ _ ↦ by split <;> simp [hn])
  · rw [← kernel_sum p u]
    exact sum_le_sum (fun _ _ ↦ by split <;> simp [hn])

private noncomputable def middle {ℓ : ℕ} (u : Fin ℓ → Bool) : ℝ := if wt u = ℓ / 2 then 1 else 0

private theorem shell_advance {ℓ : ℕ} (p : ℝ) (u : Fin ℓ → Bool) :
    advance p middle u = plateauMass (mutationKernel p u) := by
  simp [advance, middle, plateauMass, wt, mul_ite]

private theorem fitness_sum {ℓ : ℕ} (hℓ : 0 < ℓ / 2) (δ σ : ℝ) (g : (Fin ℓ → Bool) → ℝ) :
    ∑ u, sharpPeakPlateauFitness δ σ u * g u =
      ∑ u, g u + (δ - 1) * g (fun _ ↦ false) + (σ - 1) * plateauMass g := by
  classical
  let z := fun _ : Fin ℓ ↦ false
  have h (u : Fin ℓ → Bool) : sharpPeakPlateauFitness δ σ u * g u =
      g u + (if u = z then (δ - 1) * g u else 0) +
        (σ - 1) * (if wt u = ℓ / 2 then g u else 0) := by
    by_cases huz : u = z
    · subst u
      simp [sharpPeakPlateauFitness, z, wt, hℓ.ne]
      ring
    · change (if u = z then δ else if wt u = ℓ / 2 then σ else 1) * _ = _
      by_cases hm : wt u = ℓ / 2 <;> simp [huz, hm]
      ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [z, plateauMass, wt]

section FiniteEquilibrium

variable {ℓ : ℕ} {δ σ q μ : ℝ} {x : (Fin ℓ → Bool) → ℝ}

private theorem mean_identity (hℓ : 0 < ℓ / 2) (hx : IsSharpPeakPlateauEquilibrium δ σ q μ x) :
    μ = 1 + (δ - 1) * x (fun _ ↦ false) + (σ - 1) * plateauMass x := by
  rw [hx.2.2.1, fitness_sum hℓ, hx.2.1]

private theorem fitness_pos (hδ : 1 ≤ δ) (hσ : 1 < σ) (u : Fin ℓ → Bool) :
    0 < sharpPeakPlateauFitness δ σ u := by
  unfold sharpPeakPlateauFitness
  split_ifs <;> linarith

private theorem equilibrium_pos (hδ : 1 ≤ δ) (hσ : 1 < σ) (hq : q ∈ Set.Ioo 0 1)
    (hx : IsSharpPeakPlateauEquilibrium δ σ q μ x) (v : Fin ℓ → Bool) : 0 < x v := by
  have h : 0 < ∑ u, x u := hx.2.1 ▸ zero_lt_one
  obtain ⟨u, _, hu⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ ↦ hx.1 i)).mp h
  have hv : 0 < μ * x v := by
    rw [hx.2.2.2]
    exact (Finset.sum_pos_iff_of_nonneg fun i _ ↦ mul_nonneg
      (mul_nonneg (hx.1 i) (fitness_pos hδ hσ i).le) (kernel_pos hq i v).le).mpr
        ⟨u, Finset.mem_univ _, mul_pos (mul_pos hu (fitness_pos hδ hσ u)) (kernel_pos hq _ _)⟩
  exact (hx.1 v).lt_of_ne (fun e ↦ (mul_ne_zero_iff.mp hv.ne').2 e.symm)

private theorem plateau_pos (hδ : 1 ≤ δ) (hσ : 1 < σ) (hq : q ∈ Set.Ioo 0 1)
    (hx : IsSharpPeakPlateauEquilibrium δ σ q μ x) : 0 < plateauMass x := by
  classical
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin ℓ))) (n := ℓ / 2) (by simp [Nat.div_le_self])
  let u (i : Fin ℓ) := decide (i ∈ s)
  have hu : wt u = ℓ / 2 := by simpa [wt, hammingDist, u] using hs
  unfold plateauMass
  refine (Finset.sum_pos_iff_of_nonneg (fun i _ ↦ by split <;> simp [hx.1])).mpr ?_
  exact ⟨u, Finset.mem_univ _, by simpa only [show hammingDist u (fun _ ↦ false) = ℓ / 2 from hu,
    ite_true] using equilibrium_pos hδ hσ hq hx u⟩

private theorem peak_bounds (hδ : 1 ≤ δ) (hσ : 1 < σ) (hq : q ∈ Set.Ioo 0 1)
    (hx : IsSharpPeakPlateauEquilibrium δ σ q μ x) :
    δ * (1 - q) ^ ℓ ≤ μ ∧ μ * x (fun _ ↦ false) ≤
      δ * (1 - q) ^ ℓ * x (fun _ ↦ false) + μ * q := by
  classical
  let z := fun _ : Fin ℓ ↦ false
  let w (u : Fin ℓ → Bool) := x u * sharpPeakPlateauFitness δ σ u
  have hw (u) : 0 ≤ w u := mul_nonneg (hx.1 u) (fitness_pos hδ hσ u).le
  have hsum : ∑ u, w u = μ := by simpa [w, mul_comm] using hx.2.2.1.symm
  have hdiag : mutationKernel q z z = (1 - q) ^ ℓ := by simp [mutationKernel]
  have hwz : w z = x z * δ := by simp [w, z, sharpPeakPlateauFitness]
  have hl := Finset.single_le_sum (f := fun u ↦ w u * mutationKernel q u z)
    (fun u _ ↦ mul_nonneg (hw u) (kernel_pos hq _ _).le) (Finset.mem_univ z)
  change w z * _ ≤ ∑ u, x u * sharpPeakPlateauFitness δ σ u * mutationKernel q u z at hl
  rw [← hx.2.2.2 z, hdiag, hwz, mul_comm (x z), mul_right_comm] at hl
  refine ⟨le_of_mul_le_mul_right hl (equilibrium_pos hδ hσ hq hx z), ?_⟩
  change μ * x z ≤ _
  rw [hx.2.2.2]
  calc
    _ ≤ ∑ u, w u * ((if u = z then (1 - q) ^ ℓ else 0) + q) := by
      apply sum_le_sum
      intro u _
      apply mul_le_mul_of_nonneg_left _ (hw u)
      by_cases h : u = z
      · simp [h, hdiag, hq.1.le]
      · rw [ite_eq_right h, zero_add, mutationKernel]
        apply (mul_le_of_le_one_right (pow_nonneg hq.1.le _)
          (pow_le_one₀ (sub_nonneg.mpr hq.2.le) (by linarith [hq.1]))).trans
        simpa using pow_le_pow_of_le_one hq.1.le hq.2.le (hammingDist_pos.mpr h)
    _ = _ := by simp [mul_add, mul_ite, sum_add_distrib, ← sum_mul, hwz, hsum, z]; ring

private noncomputable def load (x : (Fin ℓ → Bool) → ℝ) (p : ℝ) :=
  ∑ u, x u * advance p middle u

private theorem load_zero : load x 0 = plateauMass x := by
  simp [load, advance_zero, middle, plateauMass, wt, mul_ite]

private theorem load_mem (hx : IsSharpPeakPlateauEquilibrium δ σ q μ x) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) : load x p ∈ Set.Icc 0 1 := by
  unfold load
  simp_rw [shell_advance]
  constructor
  · exact sum_nonneg (fun i _ ↦ mul_nonneg (hx.1 i) (shell_mem hp i).1)
  · rw [← hx.2.1]
    exact sum_le_sum (fun i _ ↦ mul_le_of_le_one_right (hx.1 i) (shell_mem hp i).2)

private theorem load_step (he : Even ℓ) (hℓ : 0 < ℓ / 2)
    (hx : IsSharpPeakPlateauEquilibrium δ σ q μ x) (p : ℝ) :
    μ * load x p = load x (mix q p) + (δ - 1) * x (fun _ ↦ false) * binTerm ℓ (mix q p) (ℓ / 2) +
      (σ - 1) * plateauMass x * midReturn (ℓ / 2) (mix q p) := by
  let g := advance p (middle (ℓ := ℓ))
  have h : μ * load x p = ∑ u, sharpPeakPlateauFitness δ σ u * (x u * advance q g u) := by
    unfold load
    change μ * (∑ v, x v * g v) = _
    simp_rw [mul_sum, ← mul_assoc, hx.2.2.2, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    simp only [advance, mul_sum]
    apply sum_congr rfl
    intro v _
    ring
  rw [h, fitness_sum hℓ]
  simp_rw [g, advance_comp]
  have hm : plateauMass (fun u ↦ x u * advance (mix q p) middle u) =
      plateauMass x * midReturn (ℓ / 2) (mix q p) := by
    unfold plateauMass
    rw [sum_mul]
    apply sum_congr rfl
    intro u _
    by_cases hu : wt u = ℓ / 2
    · simp [show hammingDist u (fun _ ↦ false) = ℓ / 2 from hu, shell_advance, shell_mid _ _ he hu]
    · simp [show hammingDist u (fun _ ↦ false) ≠ ℓ / 2 from hu]
  rw [hm, shell_advance, shell_zero]
  simp only [load, mul_assoc]

private theorem discounted {v b : ℕ → ℝ} {m : ℝ} (hm : m ≠ 0)
    (h : ∀ n, m * v n = v (n + 1) + b n) (N : ℕ) :
    v 0 = ∑ n ∈ range N, m⁻¹ ^ (n + 1) * b n + m⁻¹ ^ N * v N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, pow_succ]
    have h' : m⁻¹ * (v (N + 1) + b N) = v N := by rw [← h N, inv_mul_cancel_left₀ hm]
    linear_combination -(m⁻¹ ^ N) * h'

private noncomputable def incoming (ℓ : ℕ) (q : ℝ) (n : ℕ) :=
  binTerm ℓ (flip q (n + 1)) (ℓ / 2)

private noncomputable def returning (ℓ : ℕ) (q : ℝ) (n : ℕ) :=
  midReturn (ℓ / 2) (flip q (n + 1))

private noncomputable def truncSum (r : ℝ) (b : ℕ → ℝ) (N : ℕ) :=
  ∑ n ∈ range N, b n * r ^ (n + 1)

private theorem finite_bounds (he : Even ℓ) (hℓ : 0 < ℓ / 2) (hδ : 1 ≤ δ) (hσ : 1 < σ)
    (hq : q ∈ Set.Ioo 0 1) (hx : IsSharpPeakPlateauEquilibrium δ σ q μ x) (N : ℕ) :
    (σ - 1) * truncSum μ⁻¹ (returning ℓ q) N ≤ 1 ∧
    plateauMass x ≤ (δ - 1) * x (fun _ ↦ false) * truncSum μ⁻¹ (incoming ℓ q) N +
      (σ - 1) * plateauMass x * truncSum μ⁻¹ (returning ℓ q) N + μ⁻¹ ^ N := by
  let α := (δ - 1) * x (fun _ ↦ false)
  let β := (σ - 1) * plateauMass x
  have hα : 0 ≤ α := mul_nonneg (sub_nonneg.mpr hδ) (hx.1 _)
  have hP := plateau_pos hδ hσ hq hx
  have hβ : 0 ≤ β := mul_nonneg (sub_nonneg.mpr hσ.le) hP.le
  have hm : 0 < μ := by linarith only [mean_identity hℓ hx, hα, hβ]
  have hr := inv_nonneg.mpr hm.le
  have hi n := flip_mem ⟨hq.1.le, hq.2.le⟩ n
  have ht := discounted (v := fun n ↦ load x (flip q n))
    (b := fun n ↦ α * incoming ℓ q n + β * returning ℓ q n) hm.ne'
    (fun n ↦ by
      simpa only [flip, incoming, returning, α, β, add_assoc] using load_step he hℓ hx (flip q n)) N
  change load x 0 = _ at ht
  rw [load_zero] at ht
  have hsum : (∑ n ∈ range N, μ⁻¹ ^ (n + 1) * (α * incoming ℓ q n + β * returning ℓ q n)) =
      α * truncSum μ⁻¹ (incoming ℓ q) N + β * truncSum μ⁻¹ (returning ℓ q) N := by
    simp only [truncSum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    ring
  rw [hsum] at ht
  have hA : 0 ≤ truncSum μ⁻¹ (incoming ℓ q) N := by
    apply sum_nonneg
    intro n _
    apply mul_nonneg _ (pow_nonneg hr _)
    simpa only [incoming, shell_zero] using (shell_mem (hi (n + 1)) (fun _ : Fin ℓ ↦ false)).1
  have hv := load_mem hx (hi N)
  constructor
  · apply le_of_mul_le_mul_right (a := plateauMass x) _ hP
    dsimp [β] at ht
    nlinarith only [ht, mul_nonneg hα hA, mul_nonneg (pow_nonneg hr N) hv.1]
  · change plateauMass x ≤ α * _ + β * _ + _
    linarith only [ht, mul_le_of_le_one_right (pow_nonneg hr N) hv.2]

end FiniteEquilibrium

-- A finite sum can be passed to the limit before its truncation length goes to infinity.
private theorem truncSum_limit {b : ℕ → ℕ → ℝ} {c r : ℕ → ℝ} {s : ℝ}
    (hb : ∀ k, Tendsto (fun j ↦ b j k) atTop (𝓝 (c k))) (hr : Tendsto r atTop (𝓝 s)) (N : ℕ) :
    Tendsto (fun j ↦ truncSum (r j) (b j) N) atTop (𝓝 (truncSum s c N)) :=
  tendsto_finsetSum _ (fun k _ ↦ (hb k).mul (hr.pow (k + 1)))

private theorem plateau_barrier {a σ L M P : ℝ} (ha : 0 ≤ a) (hσ : 1 < σ)
    (hL : IsPlateauEigenvalue a σ L) (hM : 1 ≤ M) (hP : 0 ≤ P)
    (hb : ∀ N, (σ - 1) * truncSum M⁻¹ (coeff a) N ≤ 1 ∧
      P ≤ (σ - 1) * P * truncSum M⁻¹ (coeff a) N + M⁻¹ ^ N) : L ≤ M ∧ (L < M → P = 0) := by
  have hm := zero_lt_one.trans_le hM
  have hl := zero_lt_one.trans hL.1
  have hinv {x : ℝ} (hx : 1 < x) : x⁻¹ ∈ Set.Ico 0 1 :=
    ⟨inv_nonneg.mpr (zero_le_one.trans hx.le), inv_lt_one_of_one_lt₀ hx⟩
  have root := (eigenvalue_iff ha hL.1).mp hL
  have hlim {s : ℝ} (hs : s ∈ Set.Ico 0 1) :
      Tendsto (truncSum s (coeff a)) atTop (𝓝 (powerSum a s)) :=
    (power_summable ha hs).hasSum.tendsto_sum_nat
  constructor
  · by_contra! h
    obtain ⟨z, hmz, hzl⟩ := exists_between h
    have hz := hM.trans_lt hmz
    have hi : z⁻¹ ≤ M⁻¹ := (inv_le_inv₀ (zero_lt_one.trans hz) hm).2 hmz.le
    have bound (N) : truncSum z⁻¹ (coeff a) N ≤ 1 / (σ - 1) := by
      apply (le_div_iff₀ (sub_pos.mpr hσ)).2
      rw [mul_comm]
      apply le_trans _ (hb N).1
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hσ.le)
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hinv hz).1 hi _) (coeff_mem ha i).1.le
    have hbnd := le_of_tendsto' (hlim (hinv hz)) bound
    have hlt := strictMonoOn_powerSum ha (hinv hL.1) (hinv hz)
      ((inv_lt_inv₀ hl (zero_lt_one.trans hz)).mpr hzl)
    linarith
  · intro h
    have hM' := hL.1.trans h
    have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (hinv hM').1 (hinv hM').2
    have hc := ge_of_tendsto' (((hlim (hinv hM')).const_mul ((σ - 1) * P)).add hg)
      (fun n ↦ (hb n).2)
    have hlt := strictMonoOn_powerSum ha (hinv hM') (hinv hL.1) ((inv_lt_inv₀ hm hl).mpr h)
    rw [root, lt_div_iff₀ (sub_pos.mpr hσ)] at hlt
    by_contra hP'
    nlinarith [mul_pos (lt_of_le_of_ne hP (Ne.symm hP')) (sub_pos.mpr hlt)]

private theorem cluster_values {a δ σ L : ℝ} (ha : 0 < a) (hδ : 1 ≤ δ) (hσ : 1 < σ)
    (hL : IsPlateauEigenvalue a σ L) {ℓ : ℕ → ℕ} {q mean : ℕ → ℝ}
    {x : (j : ℕ) → (Fin (ℓ j) → Bool) → ℝ} (hℓ : ∀ j, 0 < ℓ j ∧ Even (ℓ j))
    (hq : ∀ j, q j ∈ Set.Ioo 0 1) (hℓlim : Tendsto ℓ atTop atTop)
    (hqlim : Tendsto q atTop (𝓝 0)) (hscale : Tendsto (fun j ↦ (ℓ j : ℝ) * q j) atTop (𝓝 a))
    (heq : ∀ j, IsSharpPeakPlateauEquilibrium δ σ (q j) (mean j) (x j)) {X P : ℝ}
    (hX : Tendsto (fun j ↦ x j (fun _ ↦ false)) atTop (𝓝 X))
    (hP : Tendsto (fun j ↦ plateauMass (x j)) atTop (𝓝 P)) :
    Tendsto mean atTop (𝓝 (max (δ * Real.exp (-a)) L)) ∧
      (δ * Real.exp (-a) < L → X = 0 ∧ P = (L - 1) / (σ - 1)) ∧
      (L < δ * Real.exp (-a) → P = 0 ∧ X = masterEquilibrium δ (Real.exp (-a))) := by
  let D := δ * Real.exp (-a)
  let M := 1 + (δ - 1) * X + (σ - 1) * P
  have hh j : 0 < ℓ j / 2 := by obtain ⟨hp, k, hk⟩ := hℓ j; omega
  have hqc j : q j ∈ Set.Icc 0 1 := ⟨(hq j).1.le, (hq j).2.le⟩
  have hM : Tendsto mean atTop (𝓝 M) :=
    (((hX.const_mul (δ - 1)).const_add 1).add (hP.const_mul (σ - 1))).congr
      (fun j ↦ (mean_identity (hh j) (heq j)).symm)
  have hX0 := ge_of_tendsto' hX (fun j ↦ (heq j).1 _)
  have hP0 := ge_of_tendsto' hP (fun j ↦ (plateau_pos hδ hσ (hq j) (heq j)).le)
  have hm : 1 ≤ M := by
    dsimp [M]
    linarith [mul_nonneg (sub_nonneg.mpr hδ) hX0, mul_nonneg (sub_nonneg.mpr hσ.le) hP0]
  have hr := hM.inv₀ (zero_lt_one.trans_le hm).ne'
  have hQ : Tendsto (fun j ↦ (1 - q j) ^ ℓ j) atTop (𝓝 (Real.exp (-a))) := by
    simpa [binTerm] using binTerm_limit ha.le hqc hqlim hscale 0
  have hd : D ≤ M := le_of_tendsto_of_tendsto' (hQ.const_mul δ) hM
    (fun j ↦ (peak_bounds hδ hσ (hq j) (heq j)).1)
  have hxmul := le_of_tendsto_of_tendsto' (hM.mul hX)
    (((hQ.const_mul δ).mul hX).add (hM.mul hqlim)) (fun j ↦ (peak_bounds hδ hσ (hq j) (heq j)).2)
  have hxzero (h : D < M) : X = 0 := by
    change M * X ≤ D * X + M * 0 at hxmul
    by_contra hn
    nlinarith [mul_pos (sub_pos.mpr h) (lt_of_le_of_ne hX0 (Ne.symm hn))]
  have hA (k) := from_zero_limit (fun j ↦ (hℓ j).2) hℓlim (fun j ↦ flip_mem (hqc j) (k + 1))
    (flip_limits hqlim hscale (k + 1)).1
  have hB (k) := fixed_step_return ha.le (fun j ↦ (hℓ j).2) hqc hqlim hscale k
  obtain ⟨hLM, hpzero⟩ := plateau_barrier ha.le hσ hL hm hP0 (fun N ↦ by
    have hi : Tendsto (fun j ↦ truncSum (mean j)⁻¹ (incoming (ℓ j) (q j)) N) atTop (𝓝 0) := by
      simpa only [incoming, truncSum, zero_mul, sum_const_zero] using truncSum_limit hA hr N
    have hb := truncSum_limit (b := fun j ↦ returning (ℓ j) (q j)) hB hr N
    have hf j := finite_bounds (hℓ j).2 (hh j) hδ hσ (hq j) (heq j) N
    refine ⟨le_of_tendsto' (hb.const_mul (σ - 1)) (fun j ↦ (hf j).1), ?_⟩
    have hu := le_of_tendsto_of_tendsto' hP
      ((((hX.const_mul (δ - 1)).mul hi).add ((hP.const_mul (σ - 1)).mul hb)).add (hr.pow N))
      (fun j ↦ (hf j).2)
    simpa using hu)
  have sel : M = max D L := by
    apply le_antisymm _ (max_le hd hLM)
    by_contra! h
    have hz := hxzero ((le_max_left _ _).trans_lt h)
    have hp := hpzero ((le_max_right _ _).trans_lt h)
    have h1 : M = 1 := by simp [M, hz, hp]
    linarith [hL.1]
  refine ⟨sel ▸ hM, ?_, ?_⟩
  · intro h
    have hML : M = L := sel.trans (max_eq_right h.le)
    have hz := hxzero (hML.symm ▸ h)
    refine ⟨hz, (eq_div_iff (sub_pos.mpr hσ).ne').mpr ?_⟩
    simp only [M, hz, mul_zero, add_zero] at hML
    linarith
  · intro h
    have hMD : M = D := sel.trans (max_eq_left h.le)
    have hz := hpzero (hMD.symm ▸ h)
    have hδ' : δ - 1 ≠ 0 := by
      intro h0
      have : M = 1 := by simp [M, h0, hz]
      linarith [hL.1]
    refine ⟨hz, (eq_div_iff hδ').mpr ?_⟩
    simp only [M, hz, mul_zero, add_zero] at hMD
    change X * (δ - 1) = D - 1
    linarith

/-- **Survival of the flattest.** For `a > 0`, `σ > 1`, and `δ ≥ 1`, there is a unique
plateau eigenvalue `Λ > 1` given by the convergent nested series. Along every sequence of
positive even lengths `ℓ → ∞` and mutation probabilities `q → 0` with `ℓ q → a`, the
mean fitness tends to `max (δ exp(-a)) Λ`. If `Λ > δ exp(-a)`, the sharp-peak mass tends to
zero and the plateau mass to `(Λ - 1) / (σ - 1)`. If `δ exp(-a) > Λ`, these limits are
respectively `(δ exp(-a) - 1) / (δ - 1)` and zero.
No frequency limit is asserted at equality.

The sharp-peak limit uses `masterEquilibrium δ (Real.exp (-a))`; its error-threshold
interpretation is `masterEquilibrium_exp_pos_iff`. Here `q` is mutation probability,
whereas the imported single-peak approximation uses copying fidelity. The probability
bounds `0 < q < 1` follow the source and ensure a positive mutation matrix. Positive
even lengths keep the sharp peak disjoint from the plateau; `δ = 1` is allowed.

Source: Maxime Berger and Raphaël Cerf, "Survival of the flattest in the quasispecies model",
Advances in Applied Probability 57 (2025), 566–606, https://doi.org/10.1017/apr.2024.39.
Numbering follows arXiv:2306.09221, Theorem 1.26,
https://doi.org/10.48550/arXiv.2306.09221. -/
public theorem survival_of_flattest (a δ σ : ℝ) (ha : 0 < a) (hδ : 1 ≤ δ) (hσ : 1 < σ) :
    ∃ Λ : ℝ, IsPlateauEigenvalue a σ Λ ∧
      (∀ Λ' : ℝ, IsPlateauEigenvalue a σ Λ' → Λ' = Λ) ∧
      ∀ (ℓ : ℕ → ℕ) (q mean : ℕ → ℝ) (x : (j : ℕ) → (Fin (ℓ j) → Bool) → ℝ)
        (hℓ : ∀ j, 0 < ℓ j ∧ Even (ℓ j))
        (hq : ∀ j, 0 < q j ∧ q j < 1)
        (hℓlim : Tendsto ℓ atTop atTop) (hqlim : Tendsto q atTop (𝓝 0))
        (hscale : Tendsto (fun j ↦ (ℓ j : ℝ) * q j) atTop (𝓝 a))
        (heq : ∀ j, IsSharpPeakPlateauEquilibrium δ σ (q j) (mean j) (x j)),
        Tendsto mean atTop (𝓝 (max (δ * Real.exp (-a)) Λ)) ∧
        (δ * Real.exp (-a) < Λ →
          Tendsto (fun j ↦ x j (fun _ ↦ false)) atTop (𝓝 0) ∧
          Tendsto (fun j ↦ plateauMass (x j)) atTop (𝓝 ((Λ - 1) / (σ - 1)))) ∧
        (Λ < δ * Real.exp (-a) →
          Tendsto (fun j ↦ plateauMass (x j)) atTop (𝓝 0) ∧
          Tendsto (fun j ↦ x j (fun _ ↦ false)) atTop
            (𝓝 (masterEquilibrium δ (Real.exp (-a))))) := by
  obtain ⟨L, hL, huniq⟩ := existsUnique_eigenvalue ha hσ
  refine ⟨L, hL, huniq, ?_⟩
  intro ℓ q mean x hℓ hq hℓlim hqlim hscale heq
  let peak (j : ℕ) := x j (fun _ ↦ false)
  let shell (j : ℕ) := plateauMass (x j)
  let D := δ * Real.exp (-a)
  let G (i : ℕ → ℕ) := Tendsto (mean ∘ i) atTop (𝓝 (max D L)) ∧
    (D < L → Tendsto (peak ∘ i) atTop (𝓝 0) ∧
      Tendsto (shell ∘ i) atTop (𝓝 ((L - 1) / (σ - 1)))) ∧
    (L < D → Tendsto (shell ∘ i) atTop (𝓝 0) ∧
      Tendsto (peak ∘ i) atTop (𝓝 (masterEquilibrium δ (Real.exp (-a)))))
  have sub (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) : ∃ t : ℕ → ℕ, G (s ∘ t) := by
    let I := Set.Icc (0 : ℝ) 1
    have hmem (k : ℕ) : (peak (s k), shell (s k)) ∈ I ×ˢ I := by
      let j := s k
      have hpeak : peak j ≤ 1 := by
        rw [← (heq j).2.1]
        exact Finset.single_le_sum (fun u _ ↦ (heq j).1 u) (Finset.mem_univ _)
      exact ⟨⟨(heq j).1 _, hpeak⟩, by
        simpa only [load_zero, shell] using
          load_mem (heq j) (show (0 : ℝ) ∈ I from ⟨by rfl, by norm_num⟩)⟩
    obtain ⟨w, _, t, ht, hpair⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hmem
    let i := s ∘ t
    have hi : Tendsto i atTop atTop := hs.comp ht.tendsto_atTop
    have hX : Tendsto (peak ∘ i) atTop (𝓝 w.1) := (continuous_fst.tendsto w).comp hpair
    have hP : Tendsto (shell ∘ i) atTop (𝓝 w.2) := (continuous_snd.tendsto w).comp hpair
    have hc := cluster_values (ℓ := ℓ ∘ i) (q := q ∘ i) (mean := mean ∘ i) (x := fun j ↦ x (i j))
      ha hδ hσ hL (fun j ↦ hℓ (i j)) (fun j ↦ hq (i j)) (hℓlim.comp hi) (hqlim.comp hi)
      (hscale.comp hi) (fun j ↦ heq (i j)) hX hP
    refine ⟨t, hc.1, fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨hx, hp⟩ := hc.2.1 h
      exact ⟨hx ▸ hX, hp ▸ hP⟩
    · obtain ⟨hp, hx⟩ := hc.2.2 h
      exact ⟨hp ▸ hP, hx ▸ hX⟩
  have lift (y : ℕ → ℝ) (z : ℝ) (h : ∀ i, G i → Tendsto (y ∘ i) atTop (𝓝 z)) :
      Tendsto y atTop (𝓝 z) := by
    refine tendsto_of_subseq_tendsto (fun s hs ↦ ?_)
    obtain ⟨t, ht⟩ := sub s hs
    exact ⟨t, h (s ∘ t) ht⟩
  exact ⟨lift mean _ (fun _ h ↦ h.1), fun hd ↦
    ⟨lift peak _ (fun _ h ↦ (h.2.1 hd).1), lift shell _ (fun _ h ↦ (h.2.1 hd).2)⟩, fun hd ↦
    ⟨lift shell _ (fun _ h ↦ (h.2.2 hd).1), lift peak _ (fun _ h ↦ (h.2.2 hd).2)⟩⟩

end WantedExt.Biology.SurvivalOfFlattestWanted
