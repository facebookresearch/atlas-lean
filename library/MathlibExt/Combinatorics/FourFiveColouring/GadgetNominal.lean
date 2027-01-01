/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.GadgetRegularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Almost regularity for the marked triangle hypergraph

For a fixed retention parameter between `5/6` and `1` (including `5/6` but not `1`), the
balance palette is the integer part of `5n/(6r)`. The probability that an original edge or a
retained copy misses the common degree by its `n^(-1/4)` relative tolerance tends to zero.
-/

@[expose] public section

namespace FourFiveColouring

namespace MarkedTriangleDegrees

open Finset Filter MeasureTheory unitInterval
open MathlibExt.Probability.Combinatorics.RandomSubset

/-- **Balanced initial colour budget.** For retention $r\in[0,1]$ and $n$ vertices take the
natural-number floor $\lfloor5n/(6r)\rfloor$, interpreting the quotient as zero when $r=0$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
noncomputable def palette (r : I) (n : ℕ) : ℕ := ⌊5 * (n : ℝ) / (6 * r)⌋₊

/-- **Common nominal degree.** For $k$ equal to the balanced colour budget at retention $r$, the
nominal degree is $R=(5/2)n^2kr^4(1-r)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
noncomputable def nominal (r : I) (n : ℕ) : ℝ :=
  (5 / 2 : ℝ) * (n : ℝ) ^ 2 * palette r n * (r : ℝ) ^ 4 * (1 - r)

/-- **Initial regularity about the nominal degree.** A retention table is nominally regular if
every graph edge and every retained vertex-colour copy has degree within $R/\sqrt[4]{n}$ of the
nominal degree $R$, for the balanced palette. The denominator is positive for $n>0$; at $n=0$,
real division by zero gives tolerance zero.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
def NominalRegular (r : I) (n : ℕ) (ω : Fin n × Fin (palette r n) → Bool) : Prop :=
  (∀ B : Finset (Fin n), B.card = 2 →
    |edgeDegree B ω - nominal r n| ≤ nominal r n / √(√(n : ℝ))) ∧
  (∀ (x : Fin n) (i : Fin (palette r n)), ω (x,i) = true →
    |copyDegree x i ω - nominal r n| ≤ nominal r n / √(√(n : ℝ)))

/-- **Size and balance of the floor palette.** If $5/6\leq r\leq1$ and $n\geq4$, the balanced
palette size $k$ is positive, $n/2\leq k\leq n$, and $0\leq5n/2-3rk\leq3$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem palette_bounds (r : I) (hr : (5 / 6 : ℝ) ≤ r) (n : ℕ) (hn : 4 ≤ n) :
    palette r n ≤ n ∧ 0 < palette r n ∧ (n : ℝ) / 2 ≤ palette r n ∧
      0 ≤ (5 / 2 : ℝ) * n - 3 * r * palette r n ∧ (5 / 2 : ℝ) * n - 3 * r * palette r n ≤ 3 := by
  have hr₀ : 0 < (r : ℝ) := by linarith
  have hden : 0 < (6 : ℝ) * r := by positivity
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hlo := (le_div_iff₀ hden).mp (Nat.floor_le (show 0 ≤ 5 * (n:ℝ) / (6 * r) by positivity))
  have hhi := (div_lt_iff₀ hden).mp (Nat.lt_floor_add_one (5 * (n:ℝ) / (6 * r)))
  change (palette r n : ℝ) * (6 * r) ≤ _ at hlo
  change _ < ((palette r n : ℝ) + 1) * (6 * r) at hhi
  have hprod := mul_nonneg (sub_nonneg.mpr r.2.2) (Nat.cast_nonneg (α := ℝ) (palette r n))
  have hklo : (n : ℝ) / 2 ≤ palette r n := by nlinarith [r.2.2]
  refine ⟨Nat.floor_le_of_le ((div_le_iff₀ hden).mpr ?_), ?_, hklo, ?_, ?_⟩
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hr) hn₀]
  · exact_mod_cast (show (0:ℝ) < palette r n by linarith)
  · linarith only [hlo]
  · nlinarith only [hhi, r.2.2]

private theorem mean_bias {N K r h : ℝ} (hn : 4 ≤ N) (hk : 1 ≤ K) (hkn : K ≤ N)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1)
    (g₀ : 0 ≤ 5 / 2 * N - 3 * r * K) (g₁ : 5 / 2 * N - 3 * r * K ≤ 3) :
    |(N - 2) * 3 * K * (K - 1) * r * h - 5 / 2 * N ^ 2 * K * h| ≤ 12 * N ^ 2 ∧
    |5 * ((N - 1) * (N - 2) / 2) * (K - 1) * h - 5 / 2 * N ^ 2 * K * h| ≤ 12 * N ^ 2 := by
  have hn₀ : 0 ≤ N := by linarith
  have hk₀ : 0 ≤ K := by linarith
  let g := N * (5 / 2 * N - 3 * r * K) + 3 * r * (2 * K + N - 2)
  have hg₀ : 0 ≤ g := add_nonneg (mul_nonneg hn₀ g₀) (mul_nonneg (by positivity) (by linarith))
  have hg : g ≤ 12 * N := by
    calc
      _ ≤ N * 3 + 3 * 1 * (2 * N + N) := add_le_add (mul_le_mul_of_nonneg_left g₁ hn₀)
        (mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num))
      _ = _ := by ring
  let v := N ^ 2 + (3 * N - 2) * (K - 1)
  have hv₀ : 0 ≤ v := add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have hv : v ≤ 4 * N ^ 2 := by
    calc
      N ^ 2 + (3 * N - 2) * (K - 1) ≤ N ^ 2 + (3 * N) * N := by
        gcongr <;> linarith
      _ = _ := by ring
  constructor
  · rw [show (N - 2) * 3 * K * (K - 1) * r * h - 5 / 2 * N ^ 2 * K * h = -(K * h * g) by
          dsimp [g]; ring,
      abs_neg, abs_of_nonneg (by positivity)]
    calc
      _ ≤ N * 1 * (12 * N) := mul_le_mul (mul_le_mul hkn hh₁ hh₀ hn₀) hg hg₀ (by positivity)
      _ = _ := by ring
  · rw [show 5 * ((N - 1) * (N - 2) / 2) * (K - 1) * h - 5 / 2 * N ^ 2 * K * h = -(5 / 2 * h * v)
    by dsimp [v]; ring,
      abs_neg, abs_of_nonneg (by positivity)]
    calc
      _ ≤ 5 / 2 * 1 * (4 * N ^ 2) := mul_le_mul (mul_le_mul_of_nonneg_left hh₁ (by norm_num)) hv hv₀
        (by norm_num)
      _ ≤ _ := by nlinarith [sq_nonneg N]

private noncomputable def hcoef (r : I) : ℝ := (r : ℝ) ^ 4 * (1 - r)

private noncomputable def radius (r : I) (n : ℕ) : ℝ :=
  hcoef r / 4 * (n : ℝ) ^ 2 * √(n : ℝ) * √(√(n : ℝ))

private theorem nominal_of_mean (r : I) (hr : (5 / 6 : ℝ) ≤ r) {n : ℕ} (hn : 4 ≤ n)
    (hpad : 12 * (n : ℝ) ^ 2 ≤ radius r n) {ω : Fin n × Fin (palette r n) → Bool}
    (hg : MeanRegular r (radius r n) ω) : NominalRegular r n ω := by
  obtain ⟨hkn,hk,hklo,g₀,g₁⟩ := palette_bounds r hr n hn
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hh₀ : 0 ≤ hcoef r := mul_nonneg (pow_nonneg r.2.1 _) (sub_nonneg.mpr r.2.2)
  have hh₁ : hcoef r ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ r.2.1 r.2.2) (by linarith [r.2.1])
        (sub_nonneg.mpr r.2.2) zero_le_one
      _ = _ := one_mul _
  have hB := mean_bias (N := (n:ℝ)) (K := (palette r n:ℝ)) (by exact_mod_cast hn)
    (by exact_mod_cast hk) (by exact_mod_cast hkn) r.2.1 r.2.2 hh₀ hh₁ g₀ g₁
  have hs := Real.sq_sqrt hn₀.le
  have hs' := Real.sq_sqrt (Real.sqrt_nonneg (n:ℝ))
  have hscale : 2 * radius r n ≤ nominal r n / √(√(n : ℝ)) := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn₀))).mpr
    calc
      _ = hcoef r / 2 * (n:ℝ) ^ 3 := by
        dsimp [radius]
        linear_combination (hcoef r / 2 * (n:ℝ) ^ 2 * √(n:ℝ)) * hs' + (hcoef r / 2 * (n:ℝ) ^ 2) * hs
      _ ≤ (5 / 2 : ℝ) * (n:ℝ) ^ 2 * (palette r n) * hcoef r := by
        have hmul := mul_nonneg (sub_nonneg.mpr hklo) (mul_nonneg (sq_nonneg (n:ℝ)) hh₀)
        nlinarith only [hmul, mul_nonneg (pow_nonneg hn₀.le 3) hh₀]
      _ = _ := by dsimp [nominal,hcoef]; ring
  have hcast₁ : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast₂ : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hcastk : ((palette r n - 1 : ℕ) : ℝ) = (palette r n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have close (v m m' : ℝ) (hv : |v - m| < radius r n) (hm : |m' - nominal r n| ≤ 12 * (n:ℝ) ^ 2)
      (heq : m = m') : |v - nominal r n| ≤ nominal r n / √(√(n:ℝ)) := by
    subst m'
    exact (abs_sub_le v m _).trans ((add_le_add hv.le (hm.trans hpad)).trans
      ((two_mul _).symm.le.trans hscale))
  have eqN : nominal r n = (5 / 2:ℝ) * (n:ℝ) ^ 2 * (palette r n) * hcoef r := by
    dsimp [nominal,hcoef]; ring
  rw [← eqN] at hB
  constructor
  · intro B hcard
    refine close _ _ _ (hg.1 B hcard) hB.1 ?_
    rw [hcast₂, hcastk]
    dsimp [hcoef]; ring
  · intro x i hi
    refine close _ _ _ (hg.2 x i hi) hB.2 ?_
    rw [Nat.cast_choose_two, hcast₁, hcastk]
    dsimp [hcoef]
    ring

private theorem prob_bound_tendsto (r : I) (hh : 0 < hcoef r) :
    Tendsto (fun n : ℕ => 4 * (n:ℝ) ^ 2 * Real.exp (-2 * (radius r n) ^ 2 / (108 * (n:ℝ) ^ 5)))
      atTop (nhds 0) := by
  let A := (hcoef r) ^ 2 / 864
  have hA : 0 < A := by dsimp [A]; positivity
  have hs : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hx := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp (hs.const_mul_atTop hA)
  have hlim := hx.const_mul (4 / A ^ 4)
  rw [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : -2 * (radius r n) ^ 2 / (108 * (n:ℝ) ^ 5) = -(A*√(n:ℝ)) := by
    apply (div_eq_iff (by positivity)).mpr
    simp only [radius, mul_pow, div_pow, Real.sq_sqrt hn'.le, Real.sq_sqrt (Real.sqrt_nonneg _), A]
    ring
  change (4 / A ^ 4) * ((A*√(n:ℝ)) ^ 4 * Real.exp (-(A*√(n:ℝ)))) = _
  rw [he, ← mul_assoc]
  congr 1
  field_simp [hA.ne']
  linear_combination ((√(n:ℝ)) ^ 2 + n) * Real.sq_sqrt hn'.le

/-- **Asymptotic nominal regularity.** For fixed $5/6\leq r<1$, under independent retention at
probability $r$ and the balanced colour budget, the probability of failure of nominal regularity
tends to zero as $n\to\infty$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem nominal_failure_tendsto (r : I) (hr : (5 / 6 : ℝ) ≤ r) (hr' : (r : ℝ) < 1) :
    Tendsto (fun n : ℕ => (randomSubsetLaw (fun _ : Fin n × Fin (palette r n) => r)).real
      {ω | ¬ NominalRegular r n ω}) atTop (nhds 0) := by
  have hr₀ : (0 : ℝ) < r := by linarith
  have hh : 0 < hcoef r := mul_pos (pow_pos hr₀ _) (sub_pos.mpr hr')
  have hs : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (prob_bound_tendsto r hh)
  filter_upwards [eventually_ge_atTop 4, hs.eventually_ge_atTop (48 / hcoef r)] with n hn hn'
  obtain ⟨hkn,hk,_⟩ := palette_bounds r hr n hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hs₁ := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hn₁)
  have hrad : 0 ≤ radius r n := by dsimp [radius]; positivity
  have hp : 12 * (n:ℝ) ^ 2 ≤ radius r n := by
    have h₁ := (div_le_iff₀ hh).mp hn'
    have h₂ : 12 ≤ (hcoef r / 4) * √(n:ℝ) := by linarith
    have h₃ := mul_le_mul h₂ hs₁ zero_le_one (by linarith : 0 ≤ (hcoef r / 4) * √(n:ℝ))
    have h₄ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg (n:ℝ))
    dsimp [radius]
    linarith only [h₄]
  refine (measureReal_mono (s₂ := {ω | ¬ MeanRegular r (radius r n) ω}) ?_).trans
    (degree_failure_le hk hkn r hrad)
  exact fun _ hbad hmean => hbad (nominal_of_mean r hr hn hp hmean)

end MarkedTriangleDegrees

end FourFiveColouring
