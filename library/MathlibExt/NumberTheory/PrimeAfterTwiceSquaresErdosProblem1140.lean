/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.DirichletCharacter.QuadraticDirichletCharacter
import MathlibExt.NumberTheory.LSeries.QuadraticLValueLowerBound
import MathlibExt.NumberTheory.NumberField.QuadraticDedekindZeta
import MathlibExt.NumberTheory.PrimeAfterTwiceSquares.IdealClasses
import MathlibExt.NumberTheory.PrimeAfterTwiceSquares.RealQuadraticFields

/-!
# Finiteness of prime shifts by twice a square (Erdős problem 1140)

A positive natural number `n` is admissible if `n - 2*x^2` is prime for every `x : ℕ`, including
`0`, with `2*x^2 < n`. Only finitely many `n` are admissible. The result gives neither an
effective cutoff nor an exact list.

Problem statement adapted from UnsolvedMath v1.8.0, record `UM-30007181` (`EP-1140`), CC BY 4.0.

## References

* [T. F. Bloom, *Erdős Problem #1140* (problem and status)][bloom2026erdos1140].
* [M. Epure and A. Gica, *Principal quadratic real fields in connection with some additive
  problems* (Theorem 4.1 and the concluding remark)][epuregica2010quadratic].
* [R. A. Mollin and H. C. Williams, *Period four and real quadratic fields of class number one*
  (pp. 89–93)][mollinwilliams1989period] (not read; unverified).
-/

namespace MathlibExt.NumberTheory.TwiceSquareShifts

section

open Complex NumberField DirichletCharacter Filter Set
open scoped Topology

private theorem quadratic_residue {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1)
    (heval : ∀ n : ℕ, χ n = (MetaMathlibExt.kroneckerSym (discr K) n : ℂ)) :
    χ.LFunction 1 = (dedekindZeta_residue K : ℂ) := by
  have H := tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hc : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto ofReal (𝓝[>] (1 : ℝ)) (𝓝 ((1 : ℝ) : ℂ))), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 1 < x at hx
    exact (show (x : ℂ) ≠ 1 by exact_mod_cast hx.ne')
  have hz := riemannZeta_residue_one.comp hc
  have hL : Tendsto (fun x : ℝ => χ.LFunction x) (𝓝[>] 1) (𝓝 (χ.LFunction 1)) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using
      (((differentiable_LFunction hn).continuous.comp continuous_ofReal).continuousAt.tendsto
        |>.mono_left
        nhdsWithin_le_nhds : Tendsto (χ.LFunction ∘ ofReal) (𝓝[>] 1)
          (𝓝 (χ.LFunction ((1 : ℝ) : ℂ))))
  apply tendsto_nhds_unique _ H
  simpa only [one_mul] using (hz.mul hL).congr'
    (f₂ := fun x : ℝ => ((x : ℂ) - 1) * dedekindZeta K x) (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 1 < x at hx
    rw [dedekindZeta_eq_riemannZeta_mul_quadraticLSeries hK hx, LFunction_eq_LSeries χ hx]
    have he := LSeries_congr (f := fun n : ℕ => χ n)
      (g := fun n : ℕ => (MetaMathlibExt.kroneckerSym (discr K) n : ℂ))
      (fun {n} _ => heval n) (x : ℂ)
    simp [he, mul_assoc])

end

section

open MathlibExt.NumberTheory.QuadraticLValues
open NumberField DirichletCharacter MetaMathlibExt
open scoped NumberField

private theorem one_factor {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime) :
    (1 / 2 : ℝ) ≤ ‖1 - χ p * (p : ℂ) ^ (-(1 : ℂ))‖ := by
  rw [Complex.cpow_neg_one]
  have he := norm_sub_norm_le (1 : ℂ) (χ p * (p : ℂ)⁻¹)
  rw [norm_one, norm_mul, norm_inv, Complex.norm_natCast] at he
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₀ : 0 < (p : ℝ) := by linarith
  have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ h₀ (by norm_num)]
    linarith
  linarith [mul_le_mul (χ.norm_le_one p) hinv (inv_nonneg.mpr h₀.le) zero_le_one]

private theorem shift_lower : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero (8 * n)]
    (χ : DirichletCharacter ℂ (8 * n)), n.Prime → n ≠ 2 → χ ≠ 1 → χ ^ 2 = 1 →
    c * (8 * (n : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ ‖χ.LFunction 1‖ := by
  obtain ⟨c, hc, H⟩ := exists_uniform_quarter_lower_bound
  refine ⟨c / 4, by linarith, ?_⟩
  intro n _ χ hp ho hne hsq
  let hmod : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hnp : ψ ≠ 1 := by
    intro he; apply hne
    rw [← χ.changeLevel_primitiveCharacter]; change changeLevel _ ψ = 1; rw [he, map_one]
  have hψ : ψ ^ 2 = 1 := by
    apply changeLevel_injective χ.conductor_dvd_level
    rw [map_pow, map_one]; change (changeLevel _ χ.primitiveCharacter) ^ 2 = 1
    rw [changeLevel_primitiveCharacter, hsq]
  have hcond : χ.conductor ≤ 8 * n := Nat.le_of_dvd (NeZero.pos (8 * n)) χ.conductor_dvd_level
  have hr := Real.rpow_le_rpow_of_nonpos
    (Nat.cast_pos.mpr (NeZero.pos χ.conductor) : 0 < (χ.conductor : ℝ))
    (show (χ.conductor : ℝ) ≤ 8 * n by exact_mod_cast hcond) (by norm_num : -(1 / 4 : ℝ) ≤ 0)
  have hL := (mul_le_mul_of_nonneg_left hr hc.le).trans
    (H _ ψ χ.primitiveCharacter_isPrimitive hnp hψ)
  have he := LFunction_changeLevel χ.conductor_dvd_level ψ (s := 1) (.inl hnp)
  change (changeLevel _ χ.primitiveCharacter).LFunction 1 = _ at he
  rw [changeLevel_primitiveCharacter] at he
  have hpf : (8 * n).primeFactors = {2, n} := by
    rw [Nat.primeFactors_mul (by decide) hp.ne_zero, hp.primeFactors]
    have h8 : Nat.primeFactors 8 = {2} := by
      rw [show 8 = 2 ^ 3 by decide, Nat.primeFactors_pow 2 (by decide), Nat.prime_two.primeFactors]
    simp [h8]
  rw [he, hpf, Finset.prod_pair ho.symm, norm_mul, norm_mul]
  have hh := mul_le_mul (one_factor ψ Nat.prime_two) (one_factor ψ hp) (by norm_num) (norm_nonneg _)
  have h := mul_le_mul hL hh (by norm_num) (norm_nonneg _)
  nlinarith only [h]

private theorem lower_field_residue : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 5 < n →
    (∀ x : ℕ, 2 * x ^ 2 < n → (n - 2 * x ^ 2).Prime) → ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K = 2 → discr K = 8 * n →
    c * (8 * (n : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ dedekindZeta_residue K := by
  obtain ⟨c, hc, H⟩ := shift_lower
  refine ⟨c, hc, ?_⟩
  intro n hn hs K _ _ hk hd
  have hp : n.Prime := by simpa using hs 0 (by simpa using (show 0 < n by omega))
  let hnz : NeZero (8 * n) := ⟨Nat.mul_ne_zero (by decide) hp.ne_zero⟩
  have hd' : discr K = ((8 * n : ℕ) : ℤ) := by simpa using hd
  have hf : IsFundamentalDiscriminant ((8 * n : ℕ) : ℤ) := hd' ▸ isFundamentalDiscriminant_discr hk
  obtain ⟨z, hz⟩ : ∃ z : DirichletCharacter ℤ (8 * n), ∀ k : ℕ, z k = kroneckerSym (discr K) k := by
    simpa only [hd', Int.natAbs_natCast] using (quadraticDirichletCharacter _ hf).exists
  let χ := z.ringHomComp (Int.castRingHom ℂ)
  have heval (k : ℕ) : χ k = (kroneckerSym (discr K) k : ℂ) := by simp [χ, hz]
  have hzq : z.IsQuadratic := by
    intro a; by_cases h : IsUnit a
    · exact Or.inr (Int.isUnit_iff.mp (h.map z.toMonoidHom))
    · exact Or.inl (z.map_nonunit h)
  have hχ : χ ^ 2 = 1 := (hzq.comp _).sq_eq_one
  have hnχ : χ ≠ 1 := by
    intro he
    have h3 := heval 3
    rw [hd, kroneckerSym_eq_neg_one_of_small_prime (p := 3)
      (by decide) (by decide) (by omega) hs, he] at h3
    by_cases h : IsUnit (3 : ZMod (8 * n))
    · norm_num [MulChar.one_apply h] at h3
    · norm_num [(1 : DirichletCharacter ℂ (8 * n)).map_nonunit h] at h3
  have h := H n χ hp (by omega) hnχ hχ
  rw [quadratic_residue hk χ hnχ heval, Complex.norm_real,
    Real.norm_of_nonneg (dedekindZeta_residue_pos K).le] at h
  exact h

end

section

open NumberField NumberField.InfinitePlace NumberField.Units Real Filter
open scoped Real Topology

private theorem upper_field_residue {K : Type} [Field K] [NumberField K] {n : ℕ} (hn : 5 < n)
    (hk : Module.finrank ℚ K = 2) (hd : discr K = 8 * n) (hc : nrComplexPlaces K = 0)
    (hh : classNumber K ≤ 2) (hr : regulator K ≤ Real.log (4 * n + 2)) :
    dedekindZeta_residue K * √(8 * (n : ℝ)) ≤ 8 * Real.log (8 * n) := by
  have hrp : nrRealPlaces K = 2 := by simpa [hc, hk] using card_add_two_mul_card_eq_rank K
  have hdpos : 0 < 8 * (n : ℝ) := by
    have hn' : (5 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hd' : (discr K : ℝ) = 8 * (n : ℝ) := by exact_mod_cast hd
  have ht : (1 : ℝ) ≤ torsionOrder K := by
    exact_mod_cast (show 1 ≤ torsionOrder K from torsionOrder_pos K)
  have hsig := dedekindZeta_residue_def K
  rw [hrp, hc, hd', abs_of_pos hdpos, pow_zero, mul_one] at hsig
  have hs0 := Real.sqrt_pos_of_pos hdpos
  have he := (eq_div_iff (mul_ne_zero (show (torsionOrder K : ℝ) ≠ 0 by linarith) hs0.ne')).mp hsig
  have hlog : Real.log (4 * (n : ℝ) + 2) ≤ Real.log (8 * n) := by
    apply Real.log_le_log (by positivity)
    have hw : (5 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hh' : (classNumber K : ℝ) ≤ 2 := by exact_mod_cast hh
  have hprod := mul_le_mul_of_nonneg_left hh' (regulator_pos K).le
  have hdrop := mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg (dedekindZeta_residue_pos K).le hs0.le)
  nlinarith only [he, hdrop, hprod, hr, hlog]

private theorem shift_finite :
    {n : ℕ | 0 < n ∧ ∀ x : ℕ, 2 * x ^ 2 < n → (n - 2 * x ^ 2).Prime}.Finite := by
  obtain ⟨c, hc, low⟩ := lower_field_residue
  obtain ⟨t, ht⟩ := ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 4 : ℝ))).bound
    (show 0 < c / 16 by linarith)).exists_forall_of_atTop
  apply (Set.finite_Iic (max 5 ⌈t⌉₊)).subset
  intro n hn
  change n ≤ max 5 ⌈t⌉₊
  by_contra! h
  have hn' : 5 < n := (le_max_left ..).trans_lt h
  have htn : t ≤ (n : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right ..).trans_lt h).le)
  obtain ⟨K, fieldK, nf, hk, hd, hcpl, hh, hr⟩ :=
    exists_quadratic_field_of_prime_shifts (by omega : 2 < n) hn.2
  let D : ℝ := 8 * n
  have hrn : (5 : ℝ) < n := by exact_mod_cast hn'
  have hD : 1 < D := by dsimp [D]; linarith
  have hD0 : 0 < D := by linarith
  have hp := low n hn' hn.2 K hk hd
  have hU := upper_field_residue hn' hk hd hcpl hh hr
  have hcomp : c * D ^ (1 / 4 : ℝ) ≤ 8 * Real.log D := by
    calc c * D ^ (1 / 4 : ℝ) = (c * D ^ (-(1 / 4 : ℝ))) * √D := by
           rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hD0]; norm_num
         _ ≤ _ := (mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg D)).trans hU
  have hsmall := ht D (by dsimp [D]; linarith)
  simp only [Real.norm_of_nonneg (Real.log_nonneg hD.le),
    Real.norm_of_nonneg (Real.rpow_nonneg hD0.le _)] at hsmall
  nlinarith only [hsmall, hcomp, mul_pos hc (Real.rpow_pos_of_pos hD0 (1 / 4))]

end

end MathlibExt.NumberTheory.TwiceSquareShifts

@[expose] public section

namespace MathlibExt.NumberTheory.PrimeAfterTwiceSquaresErdosProblem1140Wanted

/-- `n ≥ 1` and `n - 2x²` is prime for every integer `x ≥ 0` with `2x² < n` (`x = 0` makes `n`
itself prime). -/
def AllTwiceSquareShiftsPrime (n : ℕ) : Prop :=
  0 < n ∧ ∀ x : ℕ, 2 * x ^ 2 < n → (n - 2 * x ^ 2).Prime

/-- Erdős Problem 1140: infinitely many `n` have this property. -/
def infinitelyManyTwiceSquareShiftsPrime : Prop :=
  {n : ℕ | AllTwiceSquareShiftsPrime n}.Infinite

/--
**Finitely many n have n − 2x² prime for all small x.**
It is not the case that there are infinitely many natural numbers $n \ge 1$ such that $n - 2x^2$ is
prime for every integer $x \ge 0$ with $2x^2 < n$.

It asserts the negation of the proposition [Erdős Problem 1140 (integers n with n − 2x² prime for
all small x)](infinitely-many-twice-square-shifts-prim.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #1140, https://www.erdosproblems.com/1140 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "The known such $n$ are [...] It is
  known that these are, with at most one exception, all such $n$.").
- M. Epure and A. Gica, Principal quadratic real fields in connection with some additive problems,
  Bull. Math. Soc. Sci. Math. Roumanie (N.S.) (2010), 251–259, Theorem 4.1.
- R. A. Mollin and H. C. Williams, Period four and real quadratic fields of class number one, Proc.
  Japan Acad. Ser. A Math. Sci. (1989), 89–93.
-/
public theorem infinitelyManyTwiceSquareShiftsPrime_refuted :
    ¬ infinitelyManyTwiceSquareShiftsPrime := by
  exact MathlibExt.NumberTheory.TwiceSquareShifts.shift_finite.not_infinite

end MathlibExt.NumberTheory.PrimeAfterTwiceSquaresErdosProblem1140Wanted
