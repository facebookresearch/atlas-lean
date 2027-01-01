/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import MathlibExt.Analysis.ScalarCalculus
import MathlibExt.NumberTheory.PrimeCounting.ResidueClassPsi
import MathlibExt.NumberTheory.PrimeCounting.WeakPNTArithmeticProgression

/-!
# Mean values for multiplicative weights selecting one odd prime class modulo four

For completely multiplicative weights between zero and one that select a single odd prime
class modulo four, `exists_tendsto_sum_of_prime_mod_four` relates the leading constants
in the ordinary and reciprocal sums. Both the Landau–Ramanujan and the Jones–Zvonkin
counting arguments use this estimate. The elementary proof adapts the argument in
`MathlibExt.NumberTheory.PrimeCounting.LandauRamanujan` at revision `81015ce9`.
-/

namespace MetaMathlibExt

open Asymptotics Filter Finset Nat Chebyshev ArithmeticFunction
open scoped Topology

namespace exists_tendsto_sum_of_prime_mod_four

private structure Weight where
  f : ℕ →*₀ ℝ
  nonneg : ∀ n, 0 ≤ f n
  le_one : ∀ n, f n ≤ 1
  residue : ZMod 4
  unit : IsUnit residue
  prime : ∀ p : ℕ, p.Prime → p ≠ 2 → f p = if (p : ZMod 4) = residue then 1 else 0

namespace Weight

variable (w : Weight)

private lemma weight_log_eq {n : ℕ} (hn : 1 ≤ n) :
    w.f n * Real.log n
      = ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d * w.f d * w.f (n / d) := by
  have hn0 : n ≠ 0 := by omega
  have hterm : ∀ d ∈ n.divisors,
      ArithmeticFunction.vonMangoldt d * w.f d * w.f (n / d)
        = ArithmeticFunction.vonMangoldt d * w.f n := by
    intro d hd
    have hdiv : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hdeq : d * (n / d) = n := Nat.mul_div_cancel' hdiv
    have hmul : w.f d * w.f (n / d) = w.f n := by
      rw [← map_mul w.f, hdeq]
    calc ArithmeticFunction.vonMangoldt d * w.f d * w.f (n / d)
        = ArithmeticFunction.vonMangoldt d * (w.f d * w.f (n / d)) := by ring
      _ = ArithmeticFunction.vonMangoldt d * w.f n := by rw [hmul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    ArithmeticFunction.vonMangoldt_sum, mul_comm]

private lemma weight_log_div_eq {n : ℕ} (hn : 1 ≤ n) :
    w.f n * Real.log n / (n : ℝ)
      = ∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d * w.f d / (d : ℝ)) *
        (w.f (n / d) / ((n / d : ℕ) : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  rw [w.weight_log_eq hn, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hdiv : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hdeq : d * (n / d) = n := Nat.mul_div_cancel' hdiv
  have hcast : (d : ℝ) * (((n / d : ℕ)) : ℝ) = (n : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hdeq
    rwa [Nat.cast_mul] at h
  have e : (ArithmeticFunction.vonMangoldt d * w.f d / (d : ℝ)) *
      (w.f (n / d) / (((n / d : ℕ)) : ℝ))
      = (ArithmeticFunction.vonMangoldt d * w.f d * w.f (n / d)) /
        ((d : ℝ) * (((n / d : ℕ)) : ℝ)) := by
    ring
  rw [e, hcast]

private lemma sum_swap (F G : ℕ → ℝ) (hF : F 0 = 0) (hG : G 0 = 0)
    (x : ℝ) :
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ∑ d ∈ n.divisors, F d * G (n / d)
    = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, G m * ∑ d ∈ Finset.Ioc 0 ⌊x / (m : ℝ)⌋₊, F d := by
  classical
  let F' : ArithmeticFunction ℝ := ⟨F, hF⟩
  let G' : ArithmeticFunction ℝ := ⟨G, hG⟩
  have hFG : ∀ n : ℕ, (F' * G') n = ∑ d ∈ n.divisors, F d * G (n / d) := by
    intro n
    calc (F' * G') n = ∑ x ∈ n.divisorsAntidiagonal, F x.1 * G x.2 := by
          rw [ArithmeticFunction.mul_apply]
          apply Finset.sum_congr rfl
          intro x _
          rfl
      _ = ∑ d ∈ n.divisors, F d * G (n / d) :=
          Nat.sum_divisorsAntidiagonal (fun a b => F a * G b)
  have hGF : ∀ n : ℕ, (G' * F') n = ∑ d ∈ n.divisors, F d * G (n / d) := by
    intro n
    have hcomm : G' * F' = F' * G' := mul_comm _ _
    rw [hcomm]
    exact hFG n
  calc ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ∑ d ∈ n.divisors, F d * G (n / d)
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (G' * F') n := by
        apply Finset.sum_congr rfl
        intro n _
        exact (hGF n).symm
    _ = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, G' n * ∑ m ∈ Finset.Ioc 0 (⌊x⌋₊ / n), F' m :=
        ArithmeticFunction.sum_Ioc_mul_eq_sum_sum G' F' ⌊x⌋₊
    _ = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, G m * ∑ d ∈ Finset.Ioc 0 ⌊x / (m : ℝ)⌋₊, F d := by
        apply Finset.sum_congr rfl
        intro m _
        rw [← Nat.floor_div_natCast]
        rfl

/-- For real `x`, every natural `m` with `1 ≤ m ≤ ⌊x⌋₊` satisfies `x / m ≥ 1`. -/
private lemma one_le_div_of_mem {x : ℝ} {m : ℕ} (hm : m ∈ Finset.Ioc 0 ⌊x⌋₊) :
    1 ≤ x / (m : ℝ) := by
  obtain ⟨hm0, hmx⟩ := Finset.mem_Ioc.mp hm
  exact (one_le_div (Nat.cast_pos.mpr hm0)).mpr ((Nat.le_floor_iff' hm0.ne').mp hmx)

/-- For real `x`, every natural `m` with `1 ≤ m ≤ ⌊x⌋₊` satisfies `log (x / m) ≥ 0`. -/
private lemma log_div_nonneg_of_mem {x : ℝ} {m : ℕ} (hm : m ∈ Finset.Ioc 0 ⌊x⌋₊) :
    0 ≤ Real.log (x / (m : ℝ)) :=
  Real.log_nonneg (one_le_div_of_mem hm)

/-- `N(x)`: sum of the weights up to `x`. -/
private noncomputable def mass (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n

/-- `A(x)`: reciprocal sum of `w.f` over `n ≤ x`. -/
private noncomputable def recip (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n / (n : ℝ)

/-- `ψ_g(y)`: von Mangoldt sum restricted by `w.f`. -/
private noncomputable def psi (y : ℝ) : ℝ :=
  ∑ d ∈ Finset.Ioc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt d * w.f d

/-- `M(y)`: reciprocal Mertens sum restricted by `w.f`. -/
private noncomputable def mertensSum (y : ℝ) : ℝ :=
  ∑ d ∈ Finset.Ioc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt d * w.f d / (d : ℝ)

/-- `J(x)`: log-weighted reciprocal sum. -/
private noncomputable def logRecip (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (w.f n / (n : ℝ)) * Real.log (x / (n : ℝ))

private lemma logMass_eq (x : ℝ) :
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (n : ℝ)
    = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, w.f m * w.psi (x / (m : ℝ)) := by
  have hF : (fun d : ℕ => ArithmeticFunction.vonMangoldt d * w.f d) 0 = 0 := by
    simp
  have hterm : ∀ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (n : ℝ)
      = ∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d * w.f d) * w.f (n / d) := by
    intro n _
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      exact w.weight_log_eq hn1
  calc ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (n : ℝ)
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        ∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d * w.f d) * w.f (n / d) :=
        Finset.sum_congr rfl hterm
    _ = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, w.f m *
        ∑ d ∈ Finset.Ioc 0 ⌊x / (m : ℝ)⌋₊, ArithmeticFunction.vonMangoldt d * w.f d :=
        sum_swap _ _ hF (map_zero w.f) x
    _ = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, w.f m * w.psi (x / (m : ℝ)) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [Weight.psi]

private lemma log_recip_eq (x : ℝ) :
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (n : ℝ) / (n : ℝ)
    = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (w.f m / (m : ℝ)) * w.mertensSum (x / (m : ℝ)) := by
  have hF : (fun d : ℕ => ArithmeticFunction.vonMangoldt d * w.f d / (d : ℝ)) 0 = 0 := by
    simp
  have hG : (fun m : ℕ => w.f m / (m : ℝ)) 0 = 0 := by
    simp
  have hterm : ∀ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (n : ℝ) / (n : ℝ)
      = ∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d * w.f d / (d : ℝ)) *
        (w.f (n / d) / (((n / d : ℕ)) : ℝ)) := by
    intro n _
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      exact w.weight_log_div_eq hn1
  calc ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (n : ℝ) / (n : ℝ)
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ∑ d ∈ n.divisors,
        (ArithmeticFunction.vonMangoldt d * w.f d / (d : ℝ)) *
        (w.f (n / d) / (((n / d : ℕ)) : ℝ)) :=
        Finset.sum_congr rfl hterm
    _ = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (w.f m / (m : ℝ)) *
        ∑ d ∈ Finset.Ioc 0 ⌊x / (m : ℝ)⌋₊,
          ArithmeticFunction.vonMangoldt d * w.f d / (d : ℝ) :=
        sum_swap (fun d : ℕ => ArithmeticFunction.vonMangoldt d * w.f d / (d : ℝ))
          (fun m : ℕ => w.f m / (m : ℝ)) hF hG x
    _ = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (w.f m / (m : ℝ)) * w.mertensSum (x / (m : ℝ)) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [Weight.mertensSum]

private lemma recip_nonneg (x : ℝ) : 0 ≤ w.recip x := by
  apply Finset.sum_nonneg
  intro n _
  exact div_nonneg (w.nonneg n) (Nat.cast_nonneg n)

private lemma psi_nonneg (y : ℝ) : 0 ≤ w.psi y := by
  apply Finset.sum_nonneg
  intro d _
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (w.nonneg d)

private lemma recip_mono : Monotone w.recip := by
  intro x y hxy
  simp only [Weight.recip]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Ioc_subset_Ioc le_rfl (Nat.floor_mono hxy)
  · intro n _ _
    exact div_nonneg (w.nonneg n) (Nat.cast_nonneg n)

private lemma recip_ge_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ w.recip x := by
  have h1 : 1 ∈ Finset.Ioc 0 ⌊x⌋₊ := by
    rw [Finset.mem_Ioc]
    exact ⟨by omega, (Nat.one_le_floor_iff x).mpr hx⟩
  have h := Finset.single_le_sum
    (fun n _ => div_nonneg (w.nonneg n) (Nat.cast_nonneg n)) h1
  simpa [Weight.recip] using h

private lemma psi_le_psi (y : ℝ) : w.psi y ≤ Chebyshev.psi y := by
  simp only [Weight.psi, Chebyshev.psi]
  apply Finset.sum_le_sum
  intro d _
  calc ArithmeticFunction.vonMangoldt d * w.f d
      ≤ ArithmeticFunction.vonMangoldt d * 1 :=
        mul_le_mul_of_nonneg_left (w.le_one d)
          ArithmeticFunction.vonMangoldt_nonneg
    _ = ArithmeticFunction.vonMangoldt d := mul_one _

private lemma psi_le_mul_self {y : ℝ} (hy : 0 ≤ y) :
    w.psi y ≤ (Real.log 4 + 4) * y :=
  le_trans (w.psi_le_psi y) (Chebyshev.psi_le_const_mul_self hy)

private lemma resid_diff_le (d : ℕ) :
    |vonMangoldt d * w.f d - vonMangoldt.residueClass w.residue d| ≤
      (if d = 2 then Real.log 2 else 0) + (if d.Prime then 0 else vonMangoldt d) := by
  have ha := mul_nonneg (vonMangoldt_nonneg (n := d)) (w.nonneg d)
  have hb := mul_le_of_le_one_right (vonMangoldt_nonneg (n := d)) (w.le_one d)
  have hc := vonMangoldt.residueClass_nonneg w.residue d
  have hd := vonMangoldt.residueClass_le w.residue d
  have hbound : |vonMangoldt d * w.f d - vonMangoldt.residueClass w.residue d| ≤
      vonMangoldt d := abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases h2 : d = 2
  · subst d
    simpa [Nat.prime_two, vonMangoldt_apply_prime Nat.prime_two] using hbound
  by_cases hp : d.Prime
  · rw [w.prime d hp h2]
    unfold vonMangoldt.residueClass
    by_cases h : (d : ZMod 4) = w.residue <;> simp [Set.indicator, h, hp, h2]
  · simpa [hp, h2] using hbound

/-- If `g d ≥ 0` for every natural `d`, then the sums over `1 ≤ d ≤ N` of `Λ(d) f(d) g(d)`,
and of `Λ(d) g(d)` restricted to the selected residue class, differ by at most `(log 2) g(2)`
plus the sum of `Λ(d) g(d)` over the nonprime `d ≤ N`. -/
private lemma abs_sum_sub_residueClass_le (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d) (N : ℕ) :
    |∑ d ∈ Finset.Ioc 0 N, vonMangoldt d * w.f d * g d -
        ∑ d ∈ Finset.Ioc 0 N, vonMangoldt.residueClass w.residue d * g d| ≤
      Real.log 2 * g 2 +
        ∑ d ∈ Finset.Ioc 0 N, if d.Prime then 0 else vonMangoldt d * g d := by
  have hterm : ∀ d ∈ Finset.Ioc 0 N,
      |vonMangoldt d * w.f d * g d - vonMangoldt.residueClass w.residue d * g d| ≤
        (if d = 2 then Real.log 2 * g 2 else 0) +
          if d.Prime then 0 else vonMangoldt d * g d := by
    intro d _
    rw [← sub_mul, abs_mul, abs_of_nonneg (hg d)]
    refine (mul_le_mul_of_nonneg_right (w.resid_diff_le d) (hg d)).trans_eq ?_
    by_cases h2 : d = 2 <;> simp [h2, add_mul, ite_mul]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  gcongr
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.log_nonneg one_le_two) (hg 2)

/-- Mertens bound for the `w.f`-restricted reciprocal sum. -/
private lemma mertens :
    ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y → |w.mertensSum y - 1 / 2 * Real.log y| ≤ C := by
  have hne : NeZero 4 := ⟨by norm_num⟩
  obtain ⟨C₁, hC₁⟩ := Chebyshev.exists_abs_sum_residueClass_div_sub_log_le
    (q := 4) w.residue w.unit
  have hs : Summable fun n : ℕ =>
      if n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) := by
    simpa [Set.indicator_apply, Subsingleton.elim _ (1 : ZMod 1), ite_div] using
      ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (1 : ZMod 1)
  let C₂ : ℝ := ∑' n : ℕ,
    if n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ)
  have hφ : Nat.totient 4 = 2 := by decide
  refine ⟨C₁ + (Real.log 2 / 2 + C₂), fun y hy => ?_⟩
  have hM : |w.mertensSum y - (∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
      ArithmeticFunction.vonMangoldt.residueClass w.residue n / (n : ℝ))|
      ≤ Real.log 2 / 2 + C₂ := by
    have h := w.abs_sum_sub_residueClass_le (fun d => (d : ℝ)⁻¹)
      (fun d => inv_nonneg.mpr (Nat.cast_nonneg d)) ⌊y⌋₊
    simp only [← div_eq_mul_inv, Nat.cast_ofNat] at h
    refine h.trans (add_le_add le_rfl (hs.sum_le_tsum _ fun n _ => ?_))
    positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
  have hN5a : |(∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
      ArithmeticFunction.vonMangoldt.residueClass w.residue n / (n : ℝ)) -
      1 / 2 * Real.log y| ≤ C₁ := by
    have h := hC₁ y hy
    rw [hφ, Nat.cast_two] at h
    rwa [show Real.log y / 2 = 1 / 2 * Real.log y from by ring] at h
  calc |w.mertensSum y - 1 / 2 * Real.log y|
      = |(w.mertensSum y - (∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
          ArithmeticFunction.vonMangoldt.residueClass w.residue n / (n : ℝ))) +
        ((∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
          ArithmeticFunction.vonMangoldt.residueClass w.residue n / (n : ℝ)) -
          1 / 2 * Real.log y)| := by
        congr 1
        ring
    _ ≤ |w.mertensSum y - (∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
          ArithmeticFunction.vonMangoldt.residueClass w.residue n / (n : ℝ))| +
        |(∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
          ArithmeticFunction.vonMangoldt.residueClass w.residue n / (n : ℝ)) -
          1 / 2 * Real.log y| := abs_add_le _ _
    _ ≤ (Real.log 2 / 2 + C₂) + C₁ := add_le_add hM hN5a
    _ = C₁ + (Real.log 2 / 2 + C₂) := by ring

/-- The difference between `w.psi` and the residue-class psi is at most
`log 2 + (ψ - θ)`. -/
private lemma psi_diff_le (y : ℝ) :
    |w.psi y - Chebyshev.psiResidueClass w.residue y|
      ≤ Real.log 2 + (Chebyshev.psi y - Chebyshev.theta y) := by
  have h := w.abs_sum_sub_residueClass_le (fun _ => 1) (fun _ => zero_le_one) ⌊y⌋₊
  simp only [mul_one] at h
  refine h.trans_eq ?_
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter]
  simp only [ite_not]

/-- The normalized error between `w.psi` and the residue-class psi tends to zero. -/
private lemma psi_err_tendsto :
    Filter.Tendsto (fun y => (w.psi y -
      Chebyshev.psiResidueClass w.residue y) / y)
      Filter.atTop (nhds 0) := by
  have hbound : ∀ᶠ y in Filter.atTop,
      ‖(w.psi y - Chebyshev.psiResidueClass w.residue y) / y‖
        ≤ Real.log 2 / y + (Chebyshev.psi y - Chebyshev.theta y) / y := by
    filter_upwards [Filter.eventually_ge_atTop 0] with y hy
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hy, ← add_div]
    exact div_le_div_of_nonneg_right (w.psi_diff_le y) hy
  refine squeeze_zero_norm' hbound ?_
  simpa using (tendsto_const_nhds.div_atTop Filter.tendsto_id).add
    Chebyshev.isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero

/-- `w.psi y / y` tends to `1 / 2`. -/
private lemma psi_tendsto :
    Filter.Tendsto (fun y => w.psi y / y) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hne : NeZero 4 := ⟨by norm_num⟩
  have hPNT := Chebyshev.tendsto_psiResidueClass_div_self w.residue w.unit
  have hφ : Nat.totient 4 = 2 := by decide
  have eφ : ((Nat.totient 4 : ℝ))⁻¹ = 1 / 2 := by
    rw [hφ]
    norm_num
  rw [eφ] at hPNT
  have heq : (fun y => w.psi y / y) =ᶠ[Filter.atTop]
      (fun y => (w.psi y - Chebyshev.psiResidueClass w.residue y) / y +
        Chebyshev.psiResidueClass w.residue y / y) := by
    filter_upwards with y
    rw [sub_div]
    ring
  have hlim := w.psi_err_tendsto.add hPNT
  rw [show (0 : ℝ) + 1 / 2 = 1 / 2 from by ring] at hlim
  exact Filter.Tendsto.congr' heq.symm hlim

/-- `J` is close to `(2/3) A log`: the Mertens error propagates. -/
private lemma logRecip_near :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |w.logRecip x - 2 / 3 * w.recip x * Real.log x| ≤ 2 / 3 * C * w.recip x := by
  obtain ⟨C, hC⟩ := w.mertens
  refine ⟨C, fun x hx => ?_⟩
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hm : ∀ m ∈ Finset.Ioc 0 ⌊x⌋₊,
      |w.mertensSum (x / (m : ℝ)) - 1 / 2 * Real.log (x / (m : ℝ))| ≤ C :=
    fun m hmem => hC _ (one_le_div_of_mem hmem)
  have hR : |∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (w.f m / (m : ℝ)) *
      (w.mertensSum (x / (m : ℝ)) - 1 / 2 * Real.log (x / (m : ℝ)))| ≤ C * w.recip x := by
    calc _ ≤ ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊,
          |(w.f m / (m : ℝ)) *
            (w.mertensSum (x / (m : ℝ)) - 1 / 2 * Real.log (x / (m : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊,
          (w.f m / (m : ℝ)) * C := by
          apply Finset.sum_le_sum
          intro m hmem
          calc |(w.f m / (m : ℝ)) *
              (w.mertensSum (x / (m : ℝ)) - 1 / 2 * Real.log (x / (m : ℝ)))|
              = (w.f m / (m : ℝ)) *
                |w.mertensSum (x / (m : ℝ)) - 1 / 2 * Real.log (x / (m : ℝ))| := by
                rw [abs_mul, abs_of_nonneg
                  (div_nonneg (w.nonneg m) (Nat.cast_nonneg m))]
            _ ≤ (w.f m / (m : ℝ)) * C :=
                mul_le_mul_of_nonneg_left (hm m hmem)
                  (div_nonneg (w.nonneg m) (Nat.cast_nonneg m))
      _ = C * w.recip x := by
          have hrfl : w.recip x = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, w.f m / (m : ℝ) := rfl
          rw [← Finset.sum_mul, ← hrfl]
          ring
  have hsplit : (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊,
      (w.f m / (m : ℝ)) * w.mertensSum (x / (m : ℝ)))
      = 1 / 2 * w.logRecip x + ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (w.f m / (m : ℝ)) *
        (w.mertensSum (x / (m : ℝ)) - 1 / 2 * Real.log (x / (m : ℝ))) := by
    have hJ2 : (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊,
        (w.f m / (m : ℝ)) * (1 / 2 * Real.log (x / (m : ℝ)))) = 1 / 2 * w.logRecip x := by
      have hJ : w.logRecip x =
          ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (w.f m / (m : ℝ)) * Real.log (x / (m : ℝ)) := rfl
      rw [hJ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring
    calc (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (w.f m / (m : ℝ)) * w.mertensSum (x / (m : ℝ)))
        = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, ((w.f m / (m : ℝ)) *
          (1 / 2 * Real.log (x / (m : ℝ))) + (w.f m / (m : ℝ)) *
          (w.mertensSum (x / (m : ℝ)) - 1 / 2 * Real.log (x / (m : ℝ)))) :=
          Finset.sum_congr rfl fun m _ => by ring
      _ = (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (w.f m / (m : ℝ)) *
          (1 / 2 * Real.log (x / (m : ℝ)))) +
          ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (w.f m / (m : ℝ)) *
          (w.mertensSum (x / (m : ℝ)) - 1 / 2 * Real.log (x / (m : ℝ))) :=
          Finset.sum_add_distrib
      _ = 1 / 2 * w.logRecip x + ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (w.f m / (m : ℝ)) *
          (w.mertensSum (x / (m : ℝ)) - 1 / 2 * Real.log (x / (m : ℝ))) := by
          rw [hJ2]
  have hAJ : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (n : ℝ) / (n : ℝ))
      = w.recip x * Real.log x - w.logRecip x := by
    have hJ : w.logRecip x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        (w.f n / (n : ℝ)) * Real.log (x / (n : ℝ)) := rfl
    have hA : w.recip x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n / (n : ℝ) := rfl
    rw [hJ, hA, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hmem
    by_cases hn : n = 0
    · subst hn
      simp
    · have hnpos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hn
      rw [Real.log_div (ne_of_gt hxpos) (ne_of_gt hnpos)]
      ring
  have hRe : (w.recip x * Real.log x - w.logRecip x) - 1 / 2 * w.logRecip x
      = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (w.f m / (m : ℝ)) *
        (w.mertensSum (x / (m : ℝ)) - 1 / 2 * Real.log (x / (m : ℝ))) := by
    have h1 := w.log_recip_eq x
    rw [hAJ] at h1
    rw [h1, hsplit]
    ring
  rw [← hRe] at hR
  have hRw : w.logRecip x - 2 / 3 * w.recip x * Real.log x
      = -((2 / 3) * ((w.recip x * Real.log x - w.logRecip x) - 1 / 2 * w.logRecip x)) := by
    ring
  rw [hRw, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  calc 2 / 3 * |(w.recip x * Real.log x - w.logRecip x) - 1 / 2 * w.logRecip x|
      ≤ 2 / 3 * (C * w.recip x) :=
        mul_le_mul_of_nonneg_left hR (by norm_num)
    _ = 2 / 3 * C * w.recip x := by ring

/-- Increment bounds for `J`: splitting the sum at `⌊x⌋₊`. -/
private lemma logRecip_increment {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    w.recip x * Real.log (y / x) ≤ w.logRecip y - w.logRecip x ∧
      w.logRecip y - w.logRecip x ≤ w.recip y * Real.log (y / x) := by
  have hy : 1 ≤ y := le_trans hx hxy
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hypos : (0 : ℝ) < y := lt_of_lt_of_le zero_lt_one hy
  have hle : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  have hJx : w.logRecip x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
      (w.f n / (n : ℝ)) * Real.log (x / (n : ℝ)) := rfl
  have hJy : w.logRecip y = ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
      (w.f n / (n : ℝ)) * Real.log (y / (n : ℝ)) := rfl
  have hAx : w.recip x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n / (n : ℝ) := rfl
  have hAy : w.recip y = ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, w.f n / (n : ℝ) := rfl
  have hsplitJ : (∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
      (w.f n / (n : ℝ)) * Real.log (y / (n : ℝ)))
      = (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (w.f n / (n : ℝ)) * Real.log (y / (n : ℝ))) +
        ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊,
          (w.f n / (n : ℝ)) * Real.log (y / (n : ℝ)) :=
    (Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hle).symm
  have hsplitA : (∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, w.f n / (n : ℝ))
      = (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n / (n : ℝ)) +
        ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, w.f n / (n : ℝ) :=
    (Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hle).symm
  have hlogyx : Real.log (y / x) = Real.log y - Real.log x :=
    Real.log_div (ne_of_gt hypos) (ne_of_gt hxpos)
  have hmain : ∀ n ∈ Finset.Ioc 0 ⌊x⌋₊,
      (w.f n / (n : ℝ)) * Real.log (y / (n : ℝ)) -
        (w.f n / (n : ℝ)) * Real.log (x / (n : ℝ))
      = (w.f n / (n : ℝ)) * Real.log (y / x) := by
    intro n hmem
    have hn1 : 1 ≤ n := (Finset.mem_Ioc.mp hmem).1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [Real.log_div (ne_of_gt hypos) (ne_of_gt hnpos),
      Real.log_div (ne_of_gt hxpos) (ne_of_gt hnpos), hlogyx]
    ring
  have hRnn : 0 ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊,
      (w.f n / (n : ℝ)) * Real.log (y / (n : ℝ)) :=
    Finset.sum_nonneg fun n hmem =>
      mul_nonneg (div_nonneg (w.nonneg n) (Nat.cast_nonneg n))
        (log_div_nonneg_of_mem (Finset.Ioc_subset_Ioc_left (Nat.zero_le _) hmem))
  have hRle : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊,
      (w.f n / (n : ℝ)) * Real.log (y / (n : ℝ)))
      ≤ (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, w.f n / (n : ℝ)) * Real.log (y / x) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro n hmem
    have hnx : x < (n : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hmem).1
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos hypos (hxpos.trans hnx))
        (div_le_div_of_nonneg_left hypos.le hxpos hnx.le))
      (div_nonneg (w.nonneg n) (Nat.cast_nonneg n))
  have hdiff : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
      (w.f n / (n : ℝ)) * Real.log (y / (n : ℝ))) -
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (w.f n / (n : ℝ)) * Real.log (x / (n : ℝ)))
      = w.recip x * Real.log (y / x) := by
    rw [← Finset.sum_sub_distrib]
    have hcongr : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        ((w.f n / (n : ℝ)) * Real.log (y / (n : ℝ)) -
          (w.f n / (n : ℝ)) * Real.log (x / (n : ℝ))))
        = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (w.f n / (n : ℝ)) * Real.log (y / x) :=
      Finset.sum_congr rfl fun n hmem => hmain n hmem
    rw [hcongr, ← Finset.sum_mul, hAx]
  have hR_eq : w.recip y - w.recip x
      = ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, w.f n / (n : ℝ) := by
    rw [hAy, hAx, hsplitA, add_sub_cancel_left]
  have hJyJx : w.logRecip y - w.logRecip x = w.recip x * Real.log (y / x) +
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊,
        (w.f n / (n : ℝ)) * Real.log (y / (n : ℝ)) := by
    rw [hJy, hJx, hsplitJ]
    linear_combination hdiff
  rw [hJyJx]
  constructor
  · exact le_add_of_nonneg_right hRnn
  · linarith [hRle, congrArg (· * Real.log (y / x)) hR_eq,
      sub_mul (w.recip y) (w.recip x) (Real.log (y / x))]

/-- From a uniform increment bound, the log-scale sequence is Cauchy and
`u k / k ^ (3/2 : ℝ)` converges to a positive limit. -/
private lemma growth_limit (u : ℕ → ℝ) (hpos : ∀ k : ℕ, 1 ≤ k → 0 < u k)
    (K : ℝ) (hK : 0 ≤ K) (k₂ : ℕ)
    (hincr : ∀ k : ℕ, k₂ ≤ k →
      |Real.log (u (k + 1)) - Real.log (u k)
        - 3 / 2 * (Real.log (((k + 1 : ℕ)) : ℝ) - Real.log (k : ℝ))|
      ≤ (4 * K ^ 2 + K + 12) / (k : ℝ) ^ 2) :
    ∃ L : ℝ, 0 < L ∧
      Filter.Tendsto (fun k : ℕ => u k / (k : ℝ) ^ (3 / 2 : ℝ))
        Filter.atTop (nhds L) := by
  -- The log-scale sequence `v` is Cauchy via summable increments.
  set v : ℕ → ℝ := fun k => Real.log (u k) - 3 / 2 * Real.log (k : ℝ) with hvdef
  have hK' : (0 : ℝ) ≤ 4 * K ^ 2 + K + 12 := by nlinarith [sq_nonneg K, hK]
  have hF : Summable (fun n : ℕ => (4 * K ^ 2 + K + 12 : ℝ) / (n : ℝ) ^ 2) := by
    have hS : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hM := hS.mul_left (4 * K ^ 2 + K + 12)
    refine hM.congr fun n => ?_
    rw [mul_one_div]
  have hG : Summable (fun j : ℕ => (4 * K ^ 2 + K + 12 : ℝ) / (((j + k₂ : ℕ)) : ℝ) ^ 2) :=
    (summable_nat_add_iff k₂).mpr hF
  have hdist : Summable (fun j : ℕ => dist (v (j + k₂)) (v (j + k₂ + 1))) := by
    refine hG.of_nonneg_of_le (fun j => dist_nonneg) fun j => ?_
    have hk : k₂ ≤ j + k₂ := Nat.le_add_left _ _
    have h := hincr (j + k₂) hk
    rw [dist_eq_norm, Real.norm_eq_abs]
    have e : v (j + k₂) - v (j + k₂ + 1)
        = -(Real.log (u (j + k₂ + 1)) - Real.log (u (j + k₂))
          - 3 / 2 * (Real.log (((j + k₂ + 1 : ℕ)) : ℝ)
            - Real.log (((j + k₂ : ℕ)) : ℝ))) := by
      simp only [hvdef]
      ring
    rw [e, abs_neg]
    have hcast2 : ((j + k₂ + 1 : ℕ)) = (j + k₂) + 1 := rfl
    rw [hcast2]
    exact h
  have hshift : CauchySeq (fun j : ℕ => v (j + k₂)) := by
    have hD : Summable (fun j : ℕ => dist ((fun j => v (j + k₂)) j)
        ((fun j => v (j + k₂)) j.succ)) := by
      have e : (fun j : ℕ => dist ((fun j => v (j + k₂)) j)
            ((fun j => v (j + k₂)) j.succ))
            = (fun j : ℕ => dist (v (j + k₂)) (v (j + k₂ + 1))) := by
        funext j
        simp only [Nat.succ_eq_add_one]
        rw [Nat.add_right_comm j 1 k₂]
      rw [e]
      exact hdist
    exact cauchySeq_of_summable_dist hD
  obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hshift
  have hv_lim : Filter.Tendsto v Filter.atTop (nhds ℓ) := by
    have hiff := tendsto_add_atTop_iff_nat (l := nhds ℓ) (f := v) k₂
    exact hiff.mp hℓ
  -- Exponentiate back.
  have hexp_lim : Filter.Tendsto (fun k : ℕ => Real.exp (v k))
      Filter.atTop (nhds (Real.exp ℓ)) :=
    (Real.continuous_exp.tendsto ℓ).comp hv_lim
  have heq : (fun k : ℕ => Real.exp (v k)) =ᶠ[Filter.atTop]
      (fun k : ℕ => u k / (k : ℝ) ^ (3 / 2 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have huk : 0 < u k := hpos k hk
    have hsk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hk
    have eexp : Real.exp (3 / 2 * Real.log (k : ℝ)) = (k : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hsk]
      congr 1
      ring
    simp only [hvdef]
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log huk, Real.exp_neg, eexp]
    simp only [div_eq_mul_inv]
  refine ⟨Real.exp ℓ, Real.exp_pos ℓ, ?_⟩
  exact hexp_lim.congr' heq

/-- Abstract growth lemma: ratios `1 + 3/(2k)` up to `K/k²` force
`u k / k ^ (3/2 : ℝ)` to converge to a positive limit. -/
private lemma growth (u : ℕ → ℝ) (hpos : ∀ k : ℕ, 1 ≤ k → 0 < u k)
    (K : ℝ) (hK : 0 ≤ K) (k₀ : ℕ) (hk₀ : 1 ≤ k₀)
    (hstep : ∀ k : ℕ, k₀ ≤ k →
      |u (k + 1) / u k - (1 + 3 / (2 * (k : ℝ)))| ≤ K / (k : ℝ) ^ 2) :
    ∃ L : ℝ, 0 < L ∧
      Filter.Tendsto (fun k : ℕ => u k / (k : ℝ) ^ (3 / 2 : ℝ))
        Filter.atTop (nhds L) := by
  have h1 : Filter.Tendsto (fun k : ℕ => 3 / (2 * (k : ℝ)))
      Filter.atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (3 / 2 : ℝ)).congr fun k => div_div _ _ _
  have h2 : Filter.Tendsto (fun k : ℕ => K / (k : ℝ) ^ 2)
      Filter.atTop (nhds 0) := tendsto_const_div_pow K 2 two_ne_zero
  have hzev : Filter.Tendsto (fun k : ℕ => 3 / (2 * (k : ℝ)) + K / (k : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
    simpa using h1.add h2
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp
    (hzev.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  set k₂ := max k₁ (max k₀ 2) with hk₂
  have hk₂₀ : k₀ ≤ k₂ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk₂₁ : k₁ ≤ k₂ := le_max_left _ _
  have hk₂pos : 1 ≤ k₂ := le_trans hk₀ hk₂₀
  have hk₂two : 2 ≤ k₂ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hsmall : ∀ k : ℕ, k₂ ≤ k →
      3 / (2 * (k : ℝ)) + K / (k : ℝ) ^ 2 < 1 / 2 :=
    fun k hk => hk₁ k (le_trans hk₂₁ hk)
  have hkr : ∀ k : ℕ, k₂ ≤ k → (0 : ℝ) < (k : ℝ) := by
    intro k hk
    have h1k : 1 ≤ k := le_trans hk₂pos hk
    exact_mod_cast lt_of_lt_of_le zero_lt_one h1k
  have h1k : ∀ k : ℕ, k₂ ≤ k → (1 : ℝ) ≤ (k : ℝ) := by
    intro k hk
    exact_mod_cast le_trans hk₂pos hk
  have hudev : ∀ k : ℕ, k₂ ≤ k →
      |u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))| ≤ K / (k : ℝ) ^ 2 := by
    intro k hk
    have h := hstep k (le_trans hk₂₀ hk)
    have e : u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))
        = u (k + 1) / u k - (1 + 3 / (2 * (k : ℝ))) := by ring
    rw [e]
    exact h
  have htnn : ∀ k : ℕ, k₂ ≤ k → 0 ≤ 3 / (2 * (k : ℝ)) := by
    intro k hk
    exact div_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (le_of_lt (hkr k hk)))
  have htbound : ∀ k : ℕ, k₂ ≤ k → |u (k + 1) / u k - 1| ≤ 1 / 2 := by
    intro k hk
    have e : u (k + 1) / u k - 1
        = (u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))) + 3 / (2 * (k : ℝ)) := by
      ring
    calc |u (k + 1) / u k - 1|
        = |(u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))) + 3 / (2 * (k : ℝ))| := by
          rw [← e]
      _ ≤ |u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))| + |3 / (2 * (k : ℝ))| :=
          abs_add_le _ _
      _ = |u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))| + 3 / (2 * (k : ℝ)) := by
          rw [abs_of_nonneg (htnn k hk)]
      _ ≤ K / (k : ℝ) ^ 2 + 3 / (2 * (k : ℝ)) := by
          exact add_le_add (hudev k hk) le_rfl
      _ = 3 / (2 * (k : ℝ)) + K / (k : ℝ) ^ 2 := by ring
      _ ≤ 1 / 2 := le_of_lt (hsmall k hk)
  have hinvbound : ∀ k : ℕ, k₂ ≤ k → |1 / (k : ℝ)| ≤ 1 / 2 := by
    intro k hk
    have hsk := hkr k hk
    have h2k : (2 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_trans hk₂two hk
    rw [abs_of_nonneg (le_of_lt (div_pos one_pos hsk))]
    calc 1 / (k : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) h2k
      _ = 1 / 2 := rfl
  have htsq : ∀ k : ℕ, k₂ ≤ k →
      (u (k + 1) / u k - 1) ^ 2 ≤ (2 * K ^ 2 + 9 / 2) / (k : ℝ) ^ 2 := by
    intro k hk
    have hB := hudev k hk
    have hsk := hkr k hk
    have hs1 := h1k k hk
    have hsq : (u (k + 1) / u k - 1) ^ 2
        ≤ 2 * (u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))) ^ 2
          + 2 * (3 / (2 * (k : ℝ))) ^ 2 := by
      have h := add_sq_le (a := u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ)))
        (b := 3 / (2 * (k : ℝ)))
      rwa [sub_add_cancel, mul_add] at h
    have hKnn : 0 ≤ K / (k : ℝ) ^ 2 := div_nonneg hK (sq_nonneg _)
    have hB2 : (u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))) ^ 2
        ≤ (K / (k : ℝ) ^ 2) ^ 2 := by
      have h2 : |u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))|
          ≤ |K / (k : ℝ) ^ 2| := by
        rw [abs_of_nonneg hKnn]
        exact hB
      exact sq_le_sq.mpr h2
    have h44 : (K / (k : ℝ) ^ 2) ^ 2 ≤ K ^ 2 / (k : ℝ) ^ 2 := by
      have h1sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((k : ℝ) - 1), hs1]
      have hKs : K / (k : ℝ) ^ 2 ≤ K := div_le_self hK h1sq
      calc (K / (k : ℝ) ^ 2) ^ 2
          = (K / (k : ℝ) ^ 2) * (K / (k : ℝ) ^ 2) := pow_two _
        _ ≤ (K / (k : ℝ) ^ 2) * K :=
            mul_le_mul_of_nonneg_left hKs hKnn
        _ = K ^ 2 / (k : ℝ) ^ 2 := by ring
    have h32 : (3 / (2 * (k : ℝ))) ^ 2 = (9 / 4) / (k : ℝ) ^ 2 := by
      rw [div_pow, show (3 : ℝ) ^ 2 = 9 by norm_num,
        show (2 * (k : ℝ)) ^ 2 = 4 * (k : ℝ) ^ 2 by ring]
      ring
    have hfin : 2 * ((K / (k : ℝ) ^ 2) ^ 2) + 2 * ((9 / 4) / (k : ℝ) ^ 2)
        ≤ (2 * K ^ 2 + 9 / 2) / (k : ℝ) ^ 2 := by
      have h2a := mul_le_mul_of_nonneg_left h44 (show (0 : ℝ) ≤ 2 by norm_num)
      have e : 2 * (K ^ 2 / (k : ℝ) ^ 2) + 2 * ((9 / 4) / (k : ℝ) ^ 2)
          = (2 * K ^ 2 + 9 / 2) / (k : ℝ) ^ 2 := by ring
      linarith
    linarith [hsq, hB2, h32, hfin]
  have htri : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := fun a b c =>
    (abs_sub _ _).trans (add_le_add_left (abs_add_le a b) _)
  have hincr : ∀ k : ℕ, k₂ ≤ k →
      |Real.log (u (k + 1)) - Real.log (u k)
        - 3 / 2 * (Real.log (((k + 1 : ℕ)) : ℝ) - Real.log (k : ℝ))|
      ≤ (4 * K ^ 2 + K + 12) / (k : ℝ) ^ 2 := by
    intro k hk
    have huk : 0 < u k := hpos k (le_trans hk₂pos hk)
    have huk1 : 0 < u (k + 1) :=
      hpos (k + 1) (by omega)
    have hsk := hkr k hk
    have hcast : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have e1 : Real.log (u (k + 1)) - Real.log (u k)
        = Real.log (u (k + 1) / u k) :=
      (Real.log_div (ne_of_gt huk1) (ne_of_gt huk)).symm
    have e2 : Real.log (((k + 1 : ℕ)) : ℝ) - Real.log (k : ℝ)
        = Real.log (1 + 1 / (k : ℝ)) := by
      have hpos1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith [hsk]
      rw [hcast, ← Real.log_div (ne_of_gt hpos1) (ne_of_gt hsk)]
      congr 1
      rw [add_div, div_self (ne_of_gt hsk)]
    have e3 : Real.log (u (k + 1) / u k)
        = Real.log (1 + (u (k + 1) / u k - 1)) := by
      congr 1
      ring
    have key : Real.log (u (k + 1)) - Real.log (u k)
        - 3 / 2 * (Real.log (((k + 1 : ℕ)) : ℝ) - Real.log (k : ℝ))
        = (Real.log (1 + (u (k + 1) / u k - 1)) - (u (k + 1) / u k - 1))
          + (u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ)))
          - 3 / 2 * (Real.log (1 + 1 / (k : ℝ)) - 1 / (k : ℝ)) := by
      rw [e1, e2, e3]
      ring
    have hA : |Real.log (1 + (u (k + 1) / u k - 1)) - (u (k + 1) / u k - 1)|
        ≤ 2 * (u (k + 1) / u k - 1) ^ 2 :=
      (ScalarCalculus.abs_log_one_add_sub_linear_le (htbound k hk)).trans
        (le_mul_of_one_le_left (sq_nonneg _) one_le_two)
    have hB : |u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))| ≤ K / (k : ℝ) ^ 2 :=
      hudev k hk
    have hC : |Real.log (1 + 1 / (k : ℝ)) - 1 / (k : ℝ)|
        ≤ 2 * (1 / (k : ℝ)) ^ 2 :=
      (ScalarCalculus.abs_log_one_add_sub_linear_le (hinvbound k hk)).trans
        (le_mul_of_one_le_left (sq_nonneg _) one_le_two)
    have hC2 : (1 / (k : ℝ)) ^ 2 = 1 / (k : ℝ) ^ 2 := by
      rw [div_pow, one_pow]
    have htsqk := htsq k hk
    rw [key]
    have hmul : |3 / 2 * (Real.log (1 + 1 / (k : ℝ)) - 1 / (k : ℝ))|
        = 3 / 2 * |Real.log (1 + 1 / (k : ℝ)) - 1 / (k : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
    have hle : |(Real.log (1 + (u (k + 1) / u k - 1)) - (u (k + 1) / u k - 1))
          + (u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ)))
          - 3 / 2 * (Real.log (1 + 1 / (k : ℝ)) - 1 / (k : ℝ))|
        ≤ |Real.log (1 + (u (k + 1) / u k - 1)) - (u (k + 1) / u k - 1)|
          + |u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))|
          + |3 / 2 * (Real.log (1 + 1 / (k : ℝ)) - 1 / (k : ℝ))| :=
      htri _ _ _
    rw [hmul] at hle
    -- Clear denominators by multiplying with `S = (k:ℝ)^2 > 0`.
    have hS : (0 : ℝ) < (k : ℝ) ^ 2 := pow_pos hsk 2
    have hSne : (k : ℝ) ^ 2 ≠ 0 := ne_of_gt hS
    have gA : |Real.log (1 + (u (k + 1) / u k - 1)) - (u (k + 1) / u k - 1)|
          * (k : ℝ) ^ 2
        ≤ 2 * ((u (k + 1) / u k - 1) ^ 2 * (k : ℝ) ^ 2) := by
      have h := mul_le_mul_of_nonneg_right hA hS.le
      linarith [h]
    have gB : |u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))| * (k : ℝ) ^ 2 ≤ K := by
      have h := mul_le_mul_of_nonneg_right hB hS.le
      rwa [div_mul_cancel₀ _ hSne] at h
    have gC : |Real.log (1 + 1 / (k : ℝ)) - 1 / (k : ℝ)| * (k : ℝ) ^ 2 ≤ 2 := by
      have h := mul_le_mul_of_nonneg_right hC hS.le
      have e : (2 * (1 / (k : ℝ)) ^ 2) * (k : ℝ) ^ 2 = 2 := by
        rw [hC2, mul_assoc, div_mul_cancel₀ _ hSne, mul_one]
      rwa [e] at h
    have gt : (u (k + 1) / u k - 1) ^ 2 * (k : ℝ) ^ 2 ≤ 2 * K ^ 2 + 9 / 2 := by
      have h := mul_le_mul_of_nonneg_right htsqk hS.le
      rwa [div_mul_cancel₀ _ hSne] at h
    have gV : |(Real.log (1 + (u (k + 1) / u k - 1)) - (u (k + 1) / u k - 1))
          + (u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ)))
          - 3 / 2 * (Real.log (1 + 1 / (k : ℝ)) - 1 / (k : ℝ))| * (k : ℝ) ^ 2
        ≤ 4 * K ^ 2 + K + 12 := by
      have hstep := mul_le_mul_of_nonneg_right hle hS.le
      have e : (|Real.log (1 + (u (k + 1) / u k - 1)) - (u (k + 1) / u k - 1)|
            + |u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))|
            + 3 / 2 * |Real.log (1 + 1 / (k : ℝ)) - 1 / (k : ℝ)|) * (k : ℝ) ^ 2
          = |Real.log (1 + (u (k + 1) / u k - 1)) - (u (k + 1) / u k - 1)|
            * (k : ℝ) ^ 2
            + |u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))| * (k : ℝ) ^ 2
            + 3 / 2 * (|Real.log (1 + 1 / (k : ℝ)) - 1 / (k : ℝ)|
              * (k : ℝ) ^ 2) := by
        ring
      have h2 : 2 * ((u (k + 1) / u k - 1) ^ 2 * (k : ℝ) ^ 2)
          ≤ 2 * (2 * K ^ 2 + 9 / 2) := by
        linarith [gt]
      linarith [hstep, e, gA, gB, gC, h2]
    exact (le_div_iff₀ hS).mpr gV
  exact growth_limit u hpos K hK k₂ hincr

/-- `J(e^k) ≥ 1` for every natural `k ≥ 1`. -/
private lemma one_le_logRecip_exp : ∀ k : ℕ, 1 ≤ k → 1 ≤ w.logRecip (Real.exp (k : ℝ)) := by
  have hA1 : w.recip 1 = 1 := by
    have hfl : ⌊(1 : ℝ)⌋₊ = 1 := Nat.floor_one
    have hIoc : Finset.Ioc 0 (1 : ℕ) = {1} := by decide
    unfold Weight.recip
    rw [hfl, hIoc, Finset.sum_singleton]
    simp
  have hJ1zero : w.logRecip 1 = 0 := by
    have hfl : ⌊(1 : ℝ)⌋₊ = 1 := Nat.floor_one
    have hIoc : Finset.Ioc 0 (1 : ℕ) = {1} := by decide
    unfold Weight.logRecip
    rw [hfl, hIoc, Finset.sum_singleton]
    simp
  have h1e : (1 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hJ1 : 1 ≤ w.logRecip (Real.exp 1) := by
    obtain ⟨lo, _⟩ := w.logRecip_increment (le_rfl : (1 : ℝ) ≤ 1) h1e
    have hlog : Real.log (Real.exp 1 / 1) = 1 := by
      rw [div_one, Real.log_exp]
    rw [hA1, hJ1zero, hlog] at lo
    linarith
  intro k hk
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1k : Real.exp 1 ≤ Real.exp (k : ℝ) :=
    Real.exp_le_exp_of_le hkR
  obtain ⟨lo, _⟩ := w.logRecip_increment h1e h1k
  have hnn : 0 ≤ w.recip (Real.exp 1)
      * Real.log (Real.exp (k : ℝ) / Real.exp 1) := by
    apply mul_nonneg (w.recip_nonneg _)
    apply Real.log_nonneg
    rw [le_div_iff₀ (Real.exp_pos _)]
    simpa using h1k
  linarith [lo, hnn, hJ1]

/-- If `|J(x) - (2/3) A(x) log x| ≤ (2/3) C A(x)` and `|C| < log x`, then
`(3/2) J(x) / (log x + C) ≤ A(x) ≤ (3/2) J(x) / (log x - C)`. -/
private lemma recip_bounds_of_near {C x : ℝ}
    (hC : |w.logRecip x - 2 / 3 * w.recip x * Real.log x| ≤ 2 / 3 * C * w.recip x)
    (hlt : |C| < Real.log x) :
    3 / 2 * w.logRecip x / (Real.log x + C) ≤ w.recip x ∧
      w.recip x ≤ 3 / 2 * w.logRecip x / (Real.log x - C) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hC
  obtain ⟨hCl, hCr⟩ := abs_lt.mp hlt
  constructor
  · rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log x + C)]
    linarith
  · rw [le_div_iff₀ (by linarith : (0 : ℝ) < Real.log x - C)]
    linarith

/-- Ratio bounds for `J` at exponential points: the input for `growth`. -/
private lemma logRecip_ratio :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      |w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ)) / w.logRecip (Real.exp (k : ℝ))
        - (1 + 3 / (2 * (k : ℝ)))| ≤ K / (k : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := w.logRecip_near
  obtain ⟨D, hD, hCD⟩ : ∃ D : ℝ, 0 ≤ D ∧ C ≤ D :=
    ⟨|C|, abs_nonneg _, le_abs_self _⟩
  have hC' : ∀ x : ℝ, 1 ≤ x →
      |w.logRecip x - 2 / 3 * w.recip x * Real.log x| ≤ 2 / 3 * D * w.recip x := by
    intro x hx
    have h := hC x hx
    have hA := w.recip_nonneg x
    have h3 : C * w.recip x ≤ D * w.recip x :=
      mul_le_mul_of_nonneg_right hCD hA
    calc |w.logRecip x - 2 / 3 * w.recip x * Real.log x| ≤ 2 / 3 * C * w.recip x := h
      _ ≤ 2 / 3 * D * w.recip x := by linarith [h3]
  have hE : ∀ k : ℕ, (1 : ℝ) ≤ Real.exp (k : ℝ) := by
    intro k
    have h := Real.add_one_le_exp (k : ℝ)
    have hnn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hlogR : ∀ k : ℕ,
      Real.log (Real.exp (((k + 1 : ℕ)) : ℝ) / Real.exp (k : ℝ)) = 1 := by
    intro k
    have hcast : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp, Real.log_exp, hcast]
    ring
  have hEmono : ∀ k : ℕ,
      Real.exp (k : ℝ) ≤ Real.exp (((k + 1 : ℕ)) : ℝ) := by
    intro k
    have hcast : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    apply Real.exp_le_exp_of_le
    linarith
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * D + 2)
  have hk₀R : 2 * D + 2 < (k₀ : ℝ) := hk₀
  have hk₀pos : 1 ≤ k₀ := by
    have hle : (1 : ℝ) ≤ (k₀ : ℝ) := by linarith [hk₀R, hD]
    exact_mod_cast hle
  refine ⟨3 * (2 * D + 1) / 2, by linarith [hD], k₀, hk₀pos, fun k hk => ?_⟩
  have hs1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans hk₀pos hk
  have hsk : (0 : ℝ) < (k : ℝ) := by linarith
  have hsk2 : 2 * D + 2 ≤ (k : ℝ) := le_trans hk₀R.le (by exact_mod_cast hk)
  have hJpos : 0 < w.logRecip (Real.exp (k : ℝ)) :=
    lt_of_lt_of_le zero_lt_one (w.one_le_logRecip_exp k (le_trans hk₀pos hk))
  obtain ⟨hN7lo, hN7hi⟩ := w.logRecip_increment (hE k) (hEmono k)
  rw [hlogR k, mul_one] at hN7lo hN7hi
  have hposSD : (0 : ℝ) < (k : ℝ) + D := add_pos_of_pos_of_nonneg hsk hD
  have hposT : (0 : ℝ) < ((k : ℝ) + 1) - D := by linarith [hsk2, hD]
  have hSDne : (k : ℝ) + D ≠ 0 := ne_of_gt hposSD
  have hTne : ((k : ℝ) + 1) - D ≠ 0 := ne_of_gt hposT
  have hsne : (k : ℝ) ≠ 0 := ne_of_gt hsk
  have hs2ne : (k : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hsne
  have hAlo : (3 / 2) * w.logRecip (Real.exp (k : ℝ)) / ((k : ℝ) + D)
      ≤ w.recip (Real.exp (k : ℝ)) := by
    have h := (w.recip_bounds_of_near (hC' _ (hE k))
      (by rw [Real.log_exp, abs_of_nonneg hD]; linarith [hsk2, hD])).1
    rwa [Real.log_exp] at h
  have hA'hi : w.recip (Real.exp (((k + 1 : ℕ)) : ℝ))
      ≤ w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ))
        * (3 / (2 * (((k : ℝ) + 1) - D))) := by
    have h := (w.recip_bounds_of_near (hC' _ (hE (k + 1)))
      (by rw [Real.log_exp, abs_of_nonneg hD]; push_cast; linarith [hsk2, hD])).2
    rw [Real.log_exp] at h
    calc w.recip (Real.exp (((k + 1 : ℕ)) : ℝ))
        ≤ 3 / 2 * w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ)) / (((k + 1 : ℕ) : ℝ) - D) := h
      _ = w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ)) * (3 / (2 * (((k : ℝ) + 1) - D))) := by
        rw [Nat.cast_succ]
        field_simp
  have h1 : (3 / 2) * w.logRecip (Real.exp (k : ℝ)) / ((k : ℝ) + D)
      ≤ w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ)) - w.logRecip (Real.exp (k : ℝ)) :=
    le_trans hAlo hN7lo
  have h2 : (3 / 2) / ((k : ℝ) + D)
      ≤ (w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ)) - w.logRecip (Real.exp (k : ℝ)))
        / w.logRecip (Real.exp (k : ℝ)) := by
    rw [le_div_iff₀ hJpos]
    have e : ((3 / 2) / ((k : ℝ) + D)) * w.logRecip (Real.exp (k : ℝ))
        = (3 / 2) * w.logRecip (Real.exp (k : ℝ)) / ((k : ℝ) + D) := by ring
    rw [e]
    exact h1
  have eJJ : w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ)) / w.logRecip (Real.exp (k : ℝ)) - 1
      = (w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ)) - w.logRecip (Real.exp (k : ℝ)))
        / w.logRecip (Real.exp (k : ℝ)) := by
    rw [← div_self (ne_of_gt hJpos), ← sub_div]
  have h3 : 1 + (3 / 2) / ((k : ℝ) + D)
      ≤ w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ)) / w.logRecip (Real.exp (k : ℝ)) := by
    linarith [h2, eJJ]
  have e' : (3 / 2) / ((k : ℝ) + D) - 3 / (2 * (k : ℝ))
      = 3 * D ^ 2 / (2 * (k : ℝ) ^ 2 * ((k : ℝ) + D))
        - (3 * D / 2) / (k : ℝ) ^ 2 := by
    field_simp
    ring
  have hdenpos : (0 : ℝ) < 2 * (k : ℝ) ^ 2 * ((k : ℝ) + D) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hsk 2)) hposSD
  have hnn : (0 : ℝ) ≤ 3 * D ^ 2 / (2 * (k : ℝ) ^ 2 * ((k : ℝ) + D)) :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg D)) hdenpos.le
  have h4 : -((3 * D / 2) / (k : ℝ) ^ 2)
      ≤ (3 / 2) / ((k : ℝ) + D) - 3 / (2 * (k : ℝ)) := by
    rw [e']
    linarith [hnn]
  have hlow : -((3 * D / 2) / (k : ℝ) ^ 2)
      ≤ w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ)) / w.logRecip (Real.exp (k : ℝ))
        - (1 + 3 / (2 * (k : ℝ))) := by
    linarith [h3, h4]
  have h5 : w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ)) - w.logRecip (Real.exp (k : ℝ))
      ≤ w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ))
        * (3 / (2 * (((k : ℝ) + 1) - D))) :=
    le_trans hN7hi hA'hi
  have h6 : w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ))
        * (1 - 3 / (2 * (((k : ℝ) + 1) - D)))
      ≤ w.logRecip (Real.exp (k : ℝ)) := by
    linarith [h5]
  have hTs : (k : ℝ) ≤ 2 * (((k : ℝ) + 1) - D) - 3 := by linarith [hsk2]
  have h2T3pos : (0 : ℝ) < 2 * (((k : ℝ) + 1) - D) - 3 := by
    linarith [hTs, hsk]
  have h2T3ne : 2 * (((k : ℝ) + 1) - D) - 3 ≠ 0 := ne_of_gt h2T3pos
  have h2Tne : 2 * (((k : ℝ) + 1) - D) ≠ 0 :=
    mul_ne_zero (by norm_num) hTne
  have h2sne : 2 * (k : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hsne
  have hδ : 3 / (2 * (((k : ℝ) + 1) - D)) < 1 := by
    have hT32 : (3 : ℝ) / 2 < ((k : ℝ) + 1) - D := by linarith [hsk2, hD]
    rw [div_lt_one (by linarith [hposT] : (0 : ℝ) < 2 * (((k : ℝ) + 1) - D))]
    linarith [hT32]
  have h1δ : (0 : ℝ) < 1 - 3 / (2 * (((k : ℝ) + 1) - D)) := by linarith [hδ]
  have h1δne : (1 - 3 / (2 * (((k : ℝ) + 1) - D))) ≠ 0 := ne_of_gt h1δ
  have h7 : w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ)) / w.logRecip (Real.exp (k : ℝ))
      ≤ 1 / (1 - 3 / (2 * (((k : ℝ) + 1) - D))) := by
    rw [le_div_iff₀ h1δ]
    have e : (w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ)) / w.logRecip (Real.exp (k : ℝ)))
          * (1 - 3 / (2 * (((k : ℝ) + 1) - D)))
        = (w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ))
            * (1 - 3 / (2 * (((k : ℝ) + 1) - D)))) / w.logRecip (Real.exp (k : ℝ)) := by
      ring
    rw [e, div_le_one hJpos]
    exact h6
  have hfrac : 1 / (1 - 3 / (2 * (((k : ℝ) + 1) - D))) - 1
      = (3 / (2 * (((k : ℝ) + 1) - D)))
        / (1 - 3 / (2 * (((k : ℝ) + 1) - D))) := by
    field_simp
    ring
  have hfrac2 : (3 / (2 * (((k : ℝ) + 1) - D)))
        / (1 - 3 / (2 * (((k : ℝ) + 1) - D)))
      = 3 / (2 * (((k : ℝ) + 1) - D) - 3) := by
    field_simp
  have h10 : 3 / (2 * (((k : ℝ) + 1) - D) - 3) - 3 / (2 * (k : ℝ))
      = 3 * (2 * D + 1) / (2 * (k : ℝ) * (2 * (((k : ℝ) + 1) - D) - 3)) := by
    field_simp
    ring
  have hden_ge : 2 * (k : ℝ) ^ 2
      ≤ 2 * (k : ℝ) * (2 * (((k : ℝ) + 1) - D) - 3) := by
    have h := mul_le_mul_of_nonneg_left hTs (show (0 : ℝ) ≤ 2 * (k : ℝ) by
      linarith [hsk])
    linarith [h]
  have hnum_nn : (0 : ℝ) ≤ 3 * (2 * D + 1) := by linarith [hD]
  have hden_pos : (0 : ℝ) < 2 * (k : ℝ) ^ 2 := by
    have h := pow_pos hsk 2
    linarith [h]
  have h11 : 3 * (2 * D + 1) / (2 * (k : ℝ) * (2 * (((k : ℝ) + 1) - D) - 3))
      ≤ 3 * (2 * D + 1) / (2 * (k : ℝ) ^ 2) := by
    have h1 : (1 : ℝ) / (2 * (k : ℝ) * (2 * (((k : ℝ) + 1) - D) - 3))
        ≤ 1 / (2 * (k : ℝ) ^ 2) :=
      one_div_le_one_div_of_le hden_pos hden_ge
    have e1 : 3 * (2 * D + 1) / (2 * (k : ℝ) * (2 * (((k : ℝ) + 1) - D) - 3))
        = 3 * (2 * D + 1) * (1 / (2 * (k : ℝ) * (2 * (((k : ℝ) + 1) - D) - 3))) := by
      rw [div_eq_mul_inv, inv_eq_one_div]
    have e2 : 3 * (2 * D + 1) / (2 * (k : ℝ) ^ 2)
        = 3 * (2 * D + 1) * (1 / (2 * (k : ℝ) ^ 2)) := by
      rw [div_eq_mul_inv, inv_eq_one_div]
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h1 hnum_nn
  have h8 : w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ)) / w.logRecip (Real.exp (k : ℝ)) - 1
      ≤ (3 / (2 * (((k : ℝ) + 1) - D)))
        / (1 - 3 / (2 * (((k : ℝ) + 1) - D))) := by
    linarith [h7, hfrac]
  have hup : w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ)) / w.logRecip (Real.exp (k : ℝ))
        - (1 + 3 / (2 * (k : ℝ)))
      ≤ (3 * (2 * D + 1) / 2) / (k : ℝ) ^ 2 := by
    have efin : (3 * (2 * D + 1) / 2) / (k : ℝ) ^ 2
        = 3 * (2 * D + 1) / (2 * (k : ℝ) ^ 2) := by ring
    linarith [h8, hfrac2, h10, h11, efin]
  have hfin : |w.logRecip (Real.exp (((k + 1 : ℕ)) : ℝ)) / w.logRecip (Real.exp (k : ℝ))
        - (1 + 3 / (2 * (k : ℝ)))| ≤ (3 * (2 * D + 1) / 2) / (k : ℝ) ^ 2 := by
    rw [abs_le]
    constructor
    · have hKlo : -((3 * (2 * D + 1) / 2) / (k : ℝ) ^ 2)
          ≤ -((3 * D / 2) / (k : ℝ) ^ 2) := by
        have h : (3 * D / 2) ≤ 3 * (2 * D + 1) / 2 := by linarith [hD]
        have h2 : -(3 * (2 * D + 1) / 2) ≤ -(3 * D / 2) := by linarith [h]
        have e1 : -((3 * (2 * D + 1) / 2) / (k : ℝ) ^ 2)
            = (-(3 * (2 * D + 1) / 2)) / (k : ℝ) ^ 2 := by ring
        have e2 : -((3 * D / 2) / (k : ℝ) ^ 2)
            = (-(3 * D / 2)) / (k : ℝ) ^ 2 := by ring
        rw [e1, e2, div_le_div_iff_of_pos_right (pow_pos hsk 2)]
        exact h2
      linarith [hlow, hKlo]
    · exact hup
  exact hfin

/-- `J` at exponential points is positive. -/
private lemma logRecip_exp_pos : ∀ k : ℕ, 1 ≤ k → 0 < w.logRecip (Real.exp (k : ℝ)) :=
  fun k hk => lt_of_lt_of_le zero_lt_one (w.one_le_logRecip_exp k hk)

/-- If `u k / k ^ (3/2) → L` as `k → ∞`, then `(3/2) u k / (k + C) / √k → (3/2) L` for every
real shift `C`. -/
private lemma tendsto_div_add_div_sqrt {u : ℕ → ℝ} {L : ℝ} (C : ℝ)
    (hL : Filter.Tendsto (fun k : ℕ => u k / (k : ℝ) ^ (3 / 2 : ℝ)) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun k : ℕ => (3 / 2) * u k / ((k : ℝ) + C) / Real.sqrt (k : ℝ))
      Filter.atTop (nhds ((3 / 2) * L)) := by
  have h := (hL.mul (tendsto_natCast_div_add_atTop C)).const_mul (3 / 2)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hsk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hsk, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  field_simp

/-- Sequential version: `A(e^k) / √k → α` for some `α > 0`. -/
private lemma recip_seq_tendsto :
    ∃ α : ℝ, 0 < α ∧
      Filter.Tendsto (fun k : ℕ => w.recip (Real.exp (k : ℝ)) / Real.sqrt (k : ℝ))
        Filter.atTop (nhds α) := by
  obtain ⟨K, hK, k₀, hk₀, hstep⟩ := w.logRecip_ratio
  obtain ⟨C, hC⟩ := w.logRecip_near
  have hpos : ∀ k : ℕ, 1 ≤ k → 0 < (fun k => w.logRecip (Real.exp (k : ℝ))) k :=
    fun k hk => w.logRecip_exp_pos k hk
  obtain ⟨L, hLpos, hL⟩ := growth _ hpos K hK k₀ hk₀ hstep
  refine ⟨(3 / 2) * L, by linarith [hLpos], ?_⟩
  have hbounds : ∀ᶠ k : ℕ in Filter.atTop,
      (3 / 2) * w.logRecip (Real.exp (k : ℝ)) / ((k : ℝ) + C)
        ≤ w.recip (Real.exp (k : ℝ)) ∧
      w.recip (Real.exp (k : ℝ))
        ≤ (3 / 2) * w.logRecip (Real.exp (k : ℝ)) / ((k : ℝ) + -C) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |C|] with k hCk
    have h := w.recip_bounds_of_near (hC _ (Real.one_le_exp (Nat.cast_nonneg k)))
      (by rwa [Real.log_exp])
    rwa [Real.log_exp] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_div_add_div_sqrt C hL) (tendsto_div_add_div_sqrt (-C) hL)
    (hbounds.mono fun k h => div_le_div_of_nonneg_right h.1 (Real.sqrt_nonneg _))
    (hbounds.mono fun k h => div_le_div_of_nonneg_right h.2 (Real.sqrt_nonneg _))

/-- Square roots of consecutive naturals are asymptotic: `√(k+1) / √k → 1` as `k → ∞`. -/
private lemma sqrt_succ_div_sqrt_tendsto :
    Filter.Tendsto (fun k : ℕ => Real.sqrt (((k + 1 : ℕ)) : ℝ) / Real.sqrt (k : ℝ))
      Filter.atTop (nhds 1) := by
  have h := ((tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero).sqrt
  rw [inv_one, Real.sqrt_one] at h
  refine h.congr fun k => ?_
  rw [inv_div, Real.sqrt_div (by positivity), Nat.cast_succ]

/-- Shifted end: `A(e^k) / √(k+1) → α`. -/
private lemma recip_seq_low (α : ℝ)
    (hAseq : Filter.Tendsto
      (fun k : ℕ => w.recip (Real.exp (k : ℝ)) / Real.sqrt (k : ℝ))
      Filter.atTop (nhds α)) :
    Filter.Tendsto
      (fun k : ℕ => w.recip (Real.exp (k : ℝ)) / Real.sqrt (((k + 1 : ℕ)) : ℝ))
      Filter.atTop (nhds α) := by
  have h := hAseq.div sqrt_succ_div_sqrt_tendsto one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  exact div_div_div_cancel_right₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne' _ _

/-- Shifted end: `A(e^{k+1}) / √k → α`. -/
private lemma recip_seq_high (α : ℝ)
    (hAseq : Filter.Tendsto
      (fun k : ℕ => w.recip (Real.exp (k : ℝ)) / Real.sqrt (k : ℝ))
      Filter.atTop (nhds α)) :
    Filter.Tendsto
      (fun k : ℕ => w.recip (Real.exp (((k + 1 : ℕ)) : ℝ)) / Real.sqrt (k : ℝ))
      Filter.atTop (nhds α) := by
  have hshift : Filter.Tendsto
      (fun k : ℕ => w.recip (Real.exp (((k + 1 : ℕ)) : ℝ))
        / Real.sqrt (((k + 1 : ℕ)) : ℝ))
      Filter.atTop (nhds α) := by
    have hiff := tendsto_add_atTop_iff_nat (l := nhds α)
      (f := fun k : ℕ => w.recip (Real.exp (k : ℝ)) / Real.sqrt (k : ℝ)) 1
    exact hiff.mpr hAseq
  refine ((hshift.mul sqrt_succ_div_sqrt_tendsto).congr fun k => ?_).trans_eq (by rw [mul_one])
  exact div_mul_div_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr k.succ_pos)).ne'

/-- `A(x) / √(log x)` converges to a positive limit. -/
private lemma recip_tendsto :
    ∃ α : ℝ, 0 < α ∧
      Filter.Tendsto (fun x => w.recip x / Real.sqrt (Real.log x))
        Filter.atTop (nhds α) := by
  obtain ⟨α, hαpos, hAseq⟩ := w.recip_seq_tendsto
  have hlow := w.recip_seq_low α hAseq
  have hhigh := w.recip_seq_high α hAseq
  have hk_tend : Filter.Tendsto (fun x : ℝ => ⌊Real.log x⌋₊)
      Filter.atTop Filter.atTop :=
    tendsto_nat_floor_atTop.comp Real.tendsto_log_atTop
  have hlowx : Filter.Tendsto
      (fun x : ℝ => w.recip (Real.exp (⌊Real.log x⌋₊ : ℝ)) /
        Real.sqrt (((⌊Real.log x⌋₊ + 1 : ℕ)) : ℝ))
      Filter.atTop (nhds α) := hlow.comp hk_tend
  have hhighx : Filter.Tendsto
      (fun x : ℝ => w.recip (Real.exp (((⌊Real.log x⌋₊ + 1 : ℕ)) : ℝ)) /
        Real.sqrt ((⌊Real.log x⌋₊ : ℕ) : ℝ))
      Filter.atTop (nhds α) := hhigh.comp hk_tend
  refine ⟨α, hαpos, ?_⟩
  have key : ∀ᶠ x : ℝ in Filter.atTop,
      w.recip (Real.exp (⌊Real.log x⌋₊ : ℝ)) /
          Real.sqrt (((⌊Real.log x⌋₊ + 1 : ℕ)) : ℝ)
        ≤ w.recip x / Real.sqrt (Real.log x) ∧
      w.recip x / Real.sqrt (Real.log x)
        ≤ w.recip (Real.exp ((((⌊Real.log x⌋₊ + 1 : ℕ))) : ℝ)) /
          Real.sqrt (((⌊Real.log x⌋₊ : ℕ)) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hxe
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
    have hlog1 : (1 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
    have hkd : ((⌊Real.log x⌋₊ : ℕ) : ℝ) ≤ Real.log x := Nat.floor_le (by linarith)
    have hku : Real.log x ≤ ((⌊Real.log x⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_floor_add_one (Real.log x)).le
    have hsk : (0 : ℝ) < ((⌊Real.log x⌋₊ : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.floor_pos.mpr hlog1)
    exact ⟨div_le_div₀ (w.recip_nonneg _)
        (w.recip_mono ((Real.le_log_iff_exp_le hxpos).mp hkd))
        (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hku),
      div_le_div₀ (w.recip_nonneg _)
        (w.recip_mono ((Real.log_le_iff_le_exp hxpos).mp hku))
        (Real.sqrt_pos.mpr hsk) (Real.sqrt_le_sqrt hkd)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowx hhighx
    (key.mono fun _ h => h.1) (key.mono fun _ h => h.2)

/-- `A(x)` tends to infinity. -/
private lemma recip_atTop (α : ℝ) (hα : 0 < α)
    (hA : Filter.Tendsto (fun x => w.recip x / Real.sqrt (Real.log x))
      Filter.atTop (nhds α)) :
    Filter.Tendsto w.recip Filter.atTop Filter.atTop := by
  have hsqrt := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  refine (hA.pos_mul_atTop hα hsqrt).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 1] with x hx
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (Real.log_pos hx)).ne'

/-- The log-weighted sum over the natural density:
`(Σ_{n ≤ x} w.f n · log n) / (x · A(x)) → 1 / 2`. -/
private lemma logMass_tendsto :
    Filter.Tendsto
      (fun x => (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (n : ℝ))
        / (x * w.recip x))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  obtain ⟨α, hαpos, hA⟩ := w.recip_tendsto
  have hAinf := w.recip_atTop α hαpos hA
  have hKpos : (0:ℝ) < Real.log 4 + 4 := by
    have h := Real.log_pos (by norm_num : (1:ℝ) < 4)
    linarith
  have hK1 : (1/2 : ℝ) ≤ Real.log 4 + 4 := by
    have h := Real.log_pos (by norm_num : (1:ℝ) < 4)
    linarith
  have hK : ∀ y : ℝ, 0 ≤ y → |w.psi y - y / 2| ≤ (Real.log 4 + 4) * y := by
    intro y hy
    have h1 : 0 ≤ w.psi y := w.psi_nonneg y
    have h2 : w.psi y ≤ (Real.log 4 + 4) * y := w.psi_le_mul_self hy
    have h3 : (0:ℝ) ≤ y / 2 := by linarith
    have h4 : y / 2 ≤ (Real.log 4 + 4) * y := by
      have hnn := mul_nonneg (sub_nonneg.mpr hK1) hy
      linarith
    rw [abs_le]
    constructor <;> linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hevY : ∀ᶠ y : ℝ in Filter.atTop, dist (w.psi y / y) (1/2) ≤ ε/4 :=
    w.psi_tendsto.eventually
      (Metric.closedBall_mem_nhds (1/2 : ℝ) (show (0:ℝ) < ε/4 by linarith))
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp hevY
  set Y : ℝ := max Y₀ 1 with hYdef
  have hY1 : (1:ℝ) ≤ Y := le_max_right _ _
  have hYpos : (0:ℝ) < Y := by linarith
  have hYrel : ∀ y : ℝ, Y ≤ y → |w.psi y - y/2| ≤ (ε/4) * y := by
    intro y hy
    have hy0 : (0:ℝ) < y := lt_of_lt_of_le hYpos hy
    have h := hY₀ y (le_trans (le_max_left _ _) hy)
    rw [Real.dist_eq] at h
    have hyne : y ≠ 0 := ne_of_gt hy0
    have e : w.psi y - y/2 = y * (w.psi y / y - 1/2) := by
      field_simp
    rw [e, abs_mul, abs_of_nonneg hy0.le]
    calc y * |w.psi y / y - 1 / 2| ≤ y * (ε/4) :=
        mul_le_mul_of_nonneg_left h hy0.le
      _ = (ε/4) * y := by ring
  have hBpos : (0:ℝ) < 4 * ((Real.log 4 + 4) * Y) / ε :=
    div_pos (mul_pos (by norm_num) (mul_pos hKpos hYpos)) hε
  have hB : ∀ᶠ x : ℝ in Filter.atTop, 4 * ((Real.log 4 + 4) * Y) / ε ≤ w.recip x :=
    hAinf.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [Filter.eventually_ge_atTop 1, hB] with x hx1 hBA
  have hx0 : (0:ℝ) ≤ x := by linarith
  have hxpos : (0:ℝ) < x := by linarith
  have hApos : (0:ℝ) < w.recip x := lt_of_lt_of_le hBpos hBA
  have hxA : (0:ℝ) < x * w.recip x := mul_pos hxpos hApos
  have hhalf : x / 2 * w.recip x
      = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, w.f m * (x / (2 * (m:ℝ))) := by
    have hrecip : w.recip x = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, w.f m / (m:ℝ) := rfl
    rw [hrecip, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hdiff : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (n:ℝ)) - x/2 * w.recip x
      = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, w.f m * (w.psi (x/(m:ℝ)) - x/(2*(m:ℝ))) := by
    rw [w.logMass_eq, hhalf, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hbig : ∀ m ∈ Finset.Ioc 0 ⌊x⌋₊, Y ≤ x/(m:ℝ) →
      |w.f m * (w.psi (x/(m:ℝ)) - x/(2*(m:ℝ)))| ≤ (ε/4) * (x * (w.f m/(m:ℝ))) := by
    intro m hmI hYm
    have hm1 : 1 ≤ m := (Finset.mem_Ioc.mp hmI).1
    have hmpos : (0:ℝ) < (m:ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hm1
    have h1 := hYrel _ hYm
    have hnn : (0:ℝ) ≤ w.f m := w.nonneg m
    have e : x / (2 * (m:ℝ)) = (x/(m:ℝ)) / 2 := by ring
    rw [abs_mul, abs_of_nonneg hnn]
    calc w.f m * |w.psi (x/(m:ℝ)) - x/(2*(m:ℝ))|
        = w.f m * |w.psi (x/(m:ℝ)) - (x/(m:ℝ))/2| := by rw [e]
      _ ≤ w.f m * ((ε/4) * (x/(m:ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hnn
      _ = (ε/4) * (x * (w.f m/(m:ℝ))) := by ring
  have hsmall : ∀ m ∈ Finset.Ioc 0 ⌊x⌋₊, ¬ Y ≤ x/(m:ℝ) →
      |w.f m * (w.psi (x/(m:ℝ)) - x/(2*(m:ℝ)))| ≤ (Real.log 4 + 4) * Y := by
    intro m hmI hYm
    have hm1 : 1 ≤ m := (Finset.mem_Ioc.mp hmI).1
    have hmpos : (0:ℝ) < (m:ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hm1
    have hlt : x/(m:ℝ) < Y := lt_of_not_ge hYm
    have hxm0 : (0:ℝ) ≤ x/(m:ℝ) := div_nonneg hx0 hmpos.le
    have h1 := hK _ hxm0
    have hle1 : w.f m ≤ 1 := w.le_one m
    have hnn : (0:ℝ) ≤ w.f m := w.nonneg m
    have e : x / (2 * (m:ℝ)) = (x/(m:ℝ)) / 2 := by ring
    rw [← e] at h1
    calc |w.f m * (w.psi (x/(m:ℝ)) - x/(2*(m:ℝ)))|
        = w.f m * |w.psi (x/(m:ℝ)) - x/(2*(m:ℝ))| := by
          rw [abs_mul, abs_of_nonneg hnn]
      _ ≤ 1 * ((Real.log 4 + 4) * (x/(m:ℝ))) :=
          mul_le_mul hle1 h1 (abs_nonneg _) (by norm_num)
      _ = (Real.log 4 + 4) * (x/(m:ℝ)) := one_mul _
      _ ≤ (Real.log 4 + 4) * Y :=
          mul_le_mul_of_nonneg_left hlt.le hKpos.le
  have hbig_sum : ∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter
        (fun (m : ℕ) => Y ≤ x/(m:ℝ)),
        |w.f m * (w.psi (x/(m:ℝ)) - x/(2*(m:ℝ)))|
      ≤ ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (ε/4) * (x * (w.f m/(m:ℝ))) :=
    le_trans
      (Finset.sum_le_sum (fun m hm =>
        hbig m (Finset.mem_of_mem_filter m hm) ((Finset.mem_filter.mp hm).2)))
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _)
        (fun m _ _ => mul_nonneg (show (0:ℝ) ≤ ε/4 by linarith)
          (mul_nonneg hx0
            (div_nonneg (w.nonneg m) (Nat.cast_nonneg m)))))
  have hcardx : (((Finset.Ioc 0 ⌊x⌋₊).filter
      (fun (m : ℕ) => ¬ Y ≤ x/(m:ℝ))).card : ℝ) ≤ x := by
    calc (((Finset.Ioc 0 ⌊x⌋₊).filter
        (fun (m : ℕ) => ¬ Y ≤ x/(m:ℝ))).card : ℝ)
        ≤ (((Finset.Ioc 0 ⌊x⌋₊).card : ℕ) : ℝ) := by
            exact_mod_cast Finset.card_filter_le _ _
      _ = (⌊x⌋₊ : ℝ) := by rw [Nat.card_Ioc, Nat.sub_zero]
      _ ≤ x := Nat.floor_le hx0
  have hsmall_sum : ∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter
        (fun (m : ℕ) => ¬ Y ≤ x/(m:ℝ)),
        |w.f m * (w.psi (x/(m:ℝ)) - x/(2*(m:ℝ)))|
      ≤ x * ((Real.log 4 + 4) * Y) :=
    le_trans
      (Finset.sum_le_sum (fun m hm =>
        hsmall m (Finset.mem_of_mem_filter m hm) ((Finset.mem_filter.mp hm).2)))
      (le_trans
        (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
        (mul_le_mul_of_nonneg_right hcardx
          (mul_nonneg hKpos.le hYpos.le)))
  have hsum_le : |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (n:ℝ)) - x/2 * w.recip x|
      ≤ (ε/4) * (x * w.recip x) + x * ((Real.log 4 + 4) * Y) := by
    rw [hdiff]
    calc |∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, w.f m * (w.psi (x/(m:ℝ)) - x/(2*(m:ℝ)))|
        ≤ ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊,
            |w.f m * (w.psi (x/(m:ℝ)) - x/(2*(m:ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = (∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun (m : ℕ) => Y ≤ x/(m:ℝ)),
              |w.f m * (w.psi (x/(m:ℝ)) - x/(2*(m:ℝ)))|)
          + (∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun (m : ℕ) => ¬ Y ≤ x/(m:ℝ)),
              |w.f m * (w.psi (x/(m:ℝ)) - x/(2*(m:ℝ)))|) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      _ ≤ (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (ε/4) * (x * (w.f m/(m:ℝ))))
          + x * ((Real.log 4 + 4) * Y) :=
          _root_.add_le_add hbig_sum hsmall_sum
      _ = (ε/4) * (x * w.recip x) + x * ((Real.log 4 + 4) * Y) := by
          congr 1
          calc ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (ε/4) * (x * (w.f m/(m:ℝ)))
              = (ε/4) * x * ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (w.f m/(m:ℝ)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro m _
                ring
            _ = (ε/4) * (x * w.recip x) := by
                have hrecip : w.recip x = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, w.f m/(m:ℝ) := rfl
                rw [hrecip]
                ring
  have e : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (n:ℝ)) / (x * w.recip x) - 1/2
      = ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (n:ℝ)) - x/2 * w.recip x)
        / (x * w.recip x) := by
    have hxAne : x * w.recip x ≠ 0 := ne_of_gt hxA
    field_simp
  have hBY : (Real.log 4 + 4) * Y / w.recip x ≤ ε/4 := by
    rw [div_le_iff₀ hApos]
    have h2 : 4 * ((Real.log 4 + 4) * Y) ≤ w.recip x * ε := by
      rwa [div_le_iff₀ hε] at hBA
    linarith [h2]
  have hfin : |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (n:ℝ)) / (x * w.recip x)
      - 1/2| ≤ ε/2 := by
    rw [e, abs_div, abs_of_nonneg hxA.le, div_le_iff₀ hxA]
    have h1 : x * ((Real.log 4 + 4) * Y) ≤ (ε/4) * (x * w.recip x) := by
      have e2 : x * ((Real.log 4 + 4) * Y)
          = (x * w.recip x) * ((Real.log 4 + 4) * Y / w.recip x) := by
        have hAne : w.recip x ≠ 0 := ne_of_gt hApos
        field_simp
      rw [e2]
      calc (x * w.recip x) * ((Real.log 4 + 4) * Y / w.recip x)
          ≤ (x * w.recip x) * (ε/4) :=
            mul_le_mul_of_nonneg_left hBY hxA.le
        _ = (ε/4) * (x * w.recip x) := by ring
    linarith [hsum_le, h1]
  change dist ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (n:ℝ)) / (x * w.recip x))
    (1/2 : ℝ) < ε
  rw [Real.dist_eq]
  linarith [hfin, hε]

/-- For `x ≥ 1`: `∑_{n ≤ x} log (x / n) ≤ x`, via `N!`. -/
private lemma log_sum_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log (x / (n:ℝ)) ≤ x := by
  have hxpos : (0:ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hfact : (0:ℝ) < (Nat.factorial ⌊x⌋₊ : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  calc ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log (x / (n:ℝ))
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (Real.log x - Real.log (n:ℝ)) :=
        Finset.sum_congr rfl fun n hn =>
          Real.log_div hxpos.ne' (Nat.cast_ne_zero.mpr (Finset.mem_Ioc.mp hn).1.ne')
    _ = Real.log (x ^ ⌊x⌋₊ / (Nat.factorial ⌊x⌋₊ : ℝ)) := by
        rw [Finset.sum_sub_distrib, Real.sum_log_eq_log_factorial,
          Real.log_div (pow_pos hxpos _).ne' hfact.ne', Real.log_pow]
        simp
    _ ≤ x := (Real.log_le_iff_le_exp (div_pos (pow_pos hxpos _) hfact)).mpr
        (Real.pow_div_factorial_le_exp x hxpos.le _)

/-- Natural density: `N(x) · √(log x) / x → α / 2`. -/
private lemma count_tendsto (α : ℝ)
    (hA : Filter.Tendsto (fun x => w.recip x / Real.sqrt (Real.log x))
      Filter.atTop (nhds α)) :
    Filter.Tendsto (fun x => w.mass x * Real.sqrt (Real.log x) / x)
      Filter.atTop (nhds (α / 2)) := by
  obtain ⟨α', hα'pos, hA'⟩ := w.recip_tendsto
  have hAinf := w.recip_atTop α' hα'pos hA'
  -- The `J₂` sum and its bounds.
  have hJ2eq : ∀ x : ℝ, 1 ≤ x →
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (x/(n:ℝ)))
      = w.mass x * Real.log x
        - (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (n:ℝ)) := by
    intro x hx
    have hxpos : (0:ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have hmass : w.mass x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n := rfl
    rw [hmass, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ioc.mp hn).1
    have hnpos : (0:ℝ) < (n:ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hn1
    rw [Real.log_div (ne_of_gt hxpos) (ne_of_gt hnpos)]
    ring
  have hJ2nn : ∀ᶠ x : ℝ in Filter.atTop,
      0 ≤ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (x/(n:ℝ)))
        / (x * w.recip x) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    exact div_nonneg (Finset.sum_nonneg fun n hn =>
      mul_nonneg (w.nonneg n) (log_div_nonneg_of_mem hn))
      (mul_nonneg (by linarith) (w.recip_nonneg x))
  have hJ2le : ∀ᶠ x : ℝ in Filter.atTop,
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (x/(n:ℝ)))
        / (x * w.recip x) ≤ 1 / w.recip x := by
    filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have hxpos : (0:ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have hJle : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (x/(n:ℝ))) ≤ x :=
      (Finset.sum_le_sum fun n hn =>
        mul_le_of_le_one_left (log_div_nonneg_of_mem hn) (w.le_one n)).trans (log_sum_le hx)
    rw [← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one hxpos).mpr hJle) (w.recip_nonneg x)
  have h1A : Filter.Tendsto (fun x => 1 / w.recip x) Filter.atTop (nhds 0) := by
    have h := tendsto_inv_atTop_zero.comp hAinf
    refine h.congr' ?_
    filter_upwards with x
    exact (one_div _).symm
  have hJ2 : Filter.Tendsto
      (fun x => (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (x/(n:ℝ)))
        / (x * w.recip x))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1A
      hJ2nn hJ2le
  have hHlog : Filter.Tendsto
      (fun x => w.mass x * Real.log x / (x * w.recip x))
      Filter.atTop (nhds (1 / 2)) := by
    have heq : (fun x => w.mass x * Real.log x / (x * w.recip x)) =ᶠ[Filter.atTop]
        (fun x => (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (x/(n:ℝ)))
          / (x * w.recip x)
          + (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (n:ℝ)) / (x * w.recip x)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with x hx
      rw [hJ2eq x hx]
      ring
    have hsum := hJ2.add w.logMass_tendsto
    rw [show (0:ℝ) + 1/2 = 1/2 by ring] at hsum
    have hsum' : Filter.Tendsto
        (fun x => (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (x/(n:ℝ)))
          / (x * w.recip x)
          + (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w.f n * Real.log (n:ℝ)) / (x * w.recip x))
        Filter.atTop (nhds (1/2)) := hsum
    exact hsum'.congr' heq.symm
  have heq2 : (fun x => (w.mass x * Real.log x / (x * w.recip x))
        * (w.recip x / Real.sqrt (Real.log x)))
      =ᶠ[Filter.atTop]
      (fun x => w.mass x * Real.sqrt (Real.log x) / x) := by
    filter_upwards [Filter.eventually_gt_atTop 1] with x hx
    have hlog : 0 < Real.log x := Real.log_pos hx
    have hsq : Real.sqrt (Real.log x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlog)
    have hApos : (0:ℝ) < w.recip x :=
      lt_of_lt_of_le (by norm_num) (w.recip_ge_one (le_of_lt hx))
    have hxne : x ≠ 0 := ne_of_gt (by linarith)
    have hAne : w.recip x ≠ 0 := ne_of_gt hApos
    have hdiv : Real.log x / Real.sqrt (Real.log x)
        = Real.sqrt (Real.log x) := by
      rw [div_eq_iff hsq, Real.mul_self_sqrt hlog.le]
    calc (w.mass x * Real.log x / (x * w.recip x))
            * (w.recip x / Real.sqrt (Real.log x))
        = (w.mass x / x) * (Real.log x / Real.sqrt (Real.log x)) := by
          field_simp
      _ = (w.mass x / x) * Real.sqrt (Real.log x) := by rw [hdiv]
      _ = w.mass x * Real.sqrt (Real.log x) / x := by ring
  have hprod := hHlog.mul hA
  have eα : (1/2 : ℝ) * α = α / 2 := by ring
  rw [eα] at hprod
  have hprod' : Filter.Tendsto
      (fun x => (w.mass x * Real.log x / (x * w.recip x))
        * (w.recip x / Real.sqrt (Real.log x)))
      Filter.atTop (nhds (α/2)) := hprod
  exact hprod'.congr' heq2

end Weight

end exists_tendsto_sum_of_prime_mod_four

open exists_tendsto_sum_of_prime_mod_four

/-- **Mean values for weights selecting one odd prime class modulo four.** Suppose that
$f : \mathbb{N} \to [0,1]$ is completely multiplicative with $f(0)=0$ and $f(1)=1$. Suppose
that on odd primes $f$ equals the indicator of one unit residue class modulo four.
There is an $α > 0$ such that
$\sum_{n \le x} f(n)/n$ is asymptotic to $α\sqrt{\log x}$ and
$\sum_{n \le x} f(n)$ is asymptotic to $(α/2)x/\sqrt{\log x}$.
Both sums start at $n = 1$.

Source: Eduard Wirsing, “Das asymptotische Verhalten von Summen über multiplikative Funktionen”,
*Math. Ann.* **143** (1961), 75–102. For the mean-value formula specialized here to
$τ = 1/2$, see also Pieter Moree, *Chebyshev's bias for composite numbers with restricted
prime divisors*, Theorem 1 ([arXiv:math/0112100](https://arxiv.org/abs/math/0112100)). -/
public theorem exists_tendsto_sum_of_prime_mod_four (f : ℕ →*₀ ℝ)
    (h₀ : ∀ n, 0 ≤ f n) (h₁ : ∀ n, f n ≤ 1) (a : ZMod 4) (ha : IsUnit a)
    (hp : ∀ p : ℕ, p.Prime → p ≠ 2 → f p = if (p : ZMod 4) = a then 1 else 0) :
    ∃ α : ℝ, 0 < α ∧
      Tendsto (fun x : ℝ => (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, f n / (n : ℝ)) / √(Real.log x))
        atTop (𝓝 α) ∧
      Tendsto (fun x : ℝ => (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, f n) * √(Real.log x) / x)
        atTop (𝓝 (α / 2)) := by
  let w : Weight := ⟨f, h₀, h₁, a, ha, hp⟩
  obtain ⟨α, hα, hA⟩ := w.recip_tendsto
  exact ⟨α, hα, hA, w.count_tendsto α hA⟩

end MetaMathlibExt
