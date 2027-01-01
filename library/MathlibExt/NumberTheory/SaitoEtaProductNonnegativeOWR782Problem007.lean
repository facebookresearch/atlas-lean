/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Order
import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct

/-!
# Nonnegativity of K. Saito's eta products (Oberwolfach Reports 1/2005)

Oberwolfach workshop Gitter und Anwendungen (2005), T. Ibukiyama, K. Saito's conjecture: for every
natural number `h` the eta product `η(hτ)^{φ(h)} / ∏_{d ∣ h} η(dτ)^{μ(d)}` has only nonnegative
Fourier coefficients (proved there for prime powers). The theorem
`saitoEtaProductNonnegative_holds` proves it for every `h ≥ 1`.

Source: T. Ibukiyama, in Gitter und Anwendungen, Oberwolfach Reports 2 (2005), no. 1, pp. 54-55, DOI
10.4171/OWR/2005/01. UnsolvedMath record UM-30000166 (`OWR-782-007`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.

Since `η(dτ) = q^{d/24} ∏_{m ≥ 1} (1 - q^{dm})`, the Fourier coefficients are, up to a shift by a
power of `q`, the coefficients of the power series `∏_{m ≥ 1} (1 - q^{hm})^{φ(h)} ∏_{d ∣ h} (1 -
q^{dm})^{-μ(d)}`; the coefficient of `q^j` is read off the factors with `m ≤ j`, computed in `ℚ⟦q⟧`.

The proof works in `ℤ⟦X⟧` and is derived here, not taken from the cited papers. A theta series over
integer vectors is summed along the orbits of a shift, which expresses certain quotients of
one-dimensional theta series as sums of monomials; the Jacobi triple product turns these quotients
into the Euler products above.
-/

namespace MathlibExt.NumberTheory.SaitoEtaProductNonnegativeOWR782Problem007Wanted

open PowerSeries

@[expose] public section

/-- The factor `(1 - q^{d m})^{-μ(d)}` as a rational power series (`μ(d) ∈ {-1, 0, 1}`); for
`d m ≥ 1` the inverse is the geometric series `∑ q^{d m j}`. For `d m = 0` the series `1 - q^0` is
`0` and its inverse is read as `0`, so the factor is `1` if `μ(d) = 0` and `0` otherwise. -/
noncomputable def moebiusFactor (d m : ℕ) : PowerSeries ℚ :=
  if ArithmeticFunction.moebius d = 1 then (1 - X ^ (d * m))⁻¹
  else if ArithmeticFunction.moebius d = -1 then 1 - X ^ (d * m) else 1

/-- The coefficient of `q^j` in `∏_{m ≥ 1} (1 - q^{h m})^{φ(h)} ∏_{d ∣ h} (1 - q^{d m})^{-μ(d)}`,
the product side of Saito's eta product `η(hτ)^{φ(h)} ∏_{d ∣ h} η(dτ)^{-μ(d)}` without its power of
`q`. It is read off the factors with `m ≤ j`: every other factor is `1 + O(q^{j + 1})`. At `h = 0`
every factor is `1` (`φ(0) = 0` and `0` has no divisors), so the value is `1` for `j = 0` and `0`
otherwise. -/
noncomputable def saitoCoeff (h j : ℕ) : ℚ :=
  coeff j (∏ m ∈ Finset.Icc 1 j,
    ((1 - X ^ (h * m)) ^ Nat.totient h * ∏ d ∈ h.divisors, moebiusFactor d m))

/-- K. Saito's conjecture (Oberwolfach Report 1/2005, pp. 54-55): for every `h ≥ 1` the eta
product `η(hτ)^{φ(h)} ∏_{d ∣ h} η(dτ)^{-μ(d)}` has nonnegative Fourier coefficients. -/
def saitoEtaProductNonnegative : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ j : ℕ, 0 ≤ saitoCoeff h j

end

open Filter Finset MetaMathlibExt
open scoped PowerSeries.WithPiTopology Topology

/-! ### Sums and products in `ℤ⟦X⟧` with the coefficientwise topology -/

/-- `ℤ⟦X⟧` is nonarchimedean, so products of summable families are summable. -/
private theorem nonarchimedeanRing_int : NonarchimedeanRing ℤ⟦X⟧ where
  is_nonarchimedean U hU := by
    let _ : IsLinearTopology (MvPowerSeries Unit ℤ) (MvPowerSeries Unit ℤ) := inferInstance
    obtain ⟨I, hI, hIU⟩ :=
      (IsLinearTopology.hasBasis_open_ideal (R := MvPowerSeries Unit ℤ)).mem_iff.mp hU
    exact ⟨⟨I.toAddSubgroup, hI⟩, hIU⟩

attribute [local instance] nonarchimedeanRing_int

/-- The power series with nonnegative coefficients. -/
private noncomputable def nonneg : Subsemiring ℤ⟦X⟧ := (PowerSeries.map (Nat.castRingHom ℤ)).rangeS

private theorem mem_nonneg {F : ℤ⟦X⟧} : F ∈ nonneg ↔ ∀ d, 0 ≤ coeff d F := by
  refine ⟨?_, fun h => ⟨mk fun d => (coeff d F).toNat, by ext d; simp [h d]⟩⟩
  rintro ⟨G, rfl⟩ d
  simp

private theorem monomial_mem_nonneg (e : ℕ) : monomial e (1 : ℤ) ∈ nonneg :=
  mem_nonneg.mpr fun d => by rw [coeff_monomial]; split_ifs <;> norm_num

private theorem tsum_mem_nonneg {α : Type*} {f : α → ℤ⟦X⟧} (hf : ∀ x, f x ∈ nonneg) :
    ∑' x, f x ∈ nonneg := by
  by_cases h : Summable f
  · exact mem_nonneg.mpr fun d => ((WithPiTopology.hasSum_iff_hasSum_coeff _).mp h.hasSum d).nonneg
      fun x => mem_nonneg.mp (hf x) d
  · rw [tsum_eq_zero_of_not_summable h]
    exact zero_mem _

/-- Products of `k` summable families, summed over all `k`-tuples of indices. -/
private theorem hasSum_fin_prod {κ : Type*} (k : ℕ) (f : Fin k → κ → ℤ⟦X⟧) (a : Fin k → ℤ⟦X⟧)
    (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun x : Fin k → κ => ∏ i, f i (x i)) (∏ i, a i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, mul_comm, ← (Fin.snocEquiv fun _ => κ).hasSum_iff]
    refine ((h (Fin.last k)).mul_of_nonarchimedean (ih _ _ fun i => h i.castSucc)).congr_fun ?_
    rintro ⟨u, v⟩
    simp [Fin.prod_univ_castSucc, mul_comm]

/-! ### One-dimensional theta series -/

/-- The exponent `r n + s n (n - 1) / 2`. -/
private def thetaExp (r s n : ℤ) : ℤ := r * n + s * (n * (n - 1) / 2)

private theorem two_mul_thetaExp (r s n : ℤ) :
    2 * thetaExp r s n = 2 * r * n + s * (n * (n - 1)) := by
  rw [thetaExp]
  linear_combination s * Int.mul_ediv_cancel' (Int.even_mul_pred_self n).two_dvd

private theorem consecutive_mul_nonneg (n : ℤ) : 0 ≤ n * (n - 1) := by
  rcases le_or_gt n 0 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg h.le (by omega)

private theorem thetaExp_nonneg {r s : ℤ} (hr : 0 ≤ r) (hrs : r ≤ s) (n : ℤ) :
    0 ≤ thetaExp r s n := by
  have h := two_mul_thetaExp r s n
  rcases le_total 0 n with hn | hn
  · nlinarith [mul_nonneg hr hn, mul_nonneg (hr.trans hrs) (consecutive_mul_nonneg n)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hrs) (neg_nonneg.mpr hn),
      mul_nonneg (hr.trans hrs) (consecutive_mul_nonneg (n + 1))]

private theorem abs_le_thetaExp {r s : ℤ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : 1 ≤ s) (n : ℤ) :
    |n| ≤ thetaExp r s n + 1 := by
  have h := two_mul_thetaExp r s n
  rcases le_total 0 n with hn | hn
  · rw [abs_of_nonneg hn]
    nlinarith [mul_nonneg hr hn, mul_nonneg (sub_nonneg.mpr hs) (consecutive_mul_nonneg n),
      consecutive_mul_nonneg (n - 1)]
  · rw [abs_of_nonpos hn]
    nlinarith [mul_nonneg (sub_nonneg.mpr hrs) (neg_nonneg.mpr hn),
      mul_nonneg (sub_nonneg.mpr hs) (consecutive_mul_nonneg (n + 1)),
      consecutive_mul_nonneg (n + 2)]

/-- The term `(-1) ^ n X ^ (r n + s n (n - 1) / 2 + t)`. A negative exponent would be read as `0`,
but every exponent used below is nonnegative. -/
private noncomputable def thetaTerm (r s t n : ℤ) : ℤ⟦X⟧ :=
  monomial (thetaExp r s n + t).toNat (n.negOnePow : ℤ)

/-- The theta series `∑ (-1) ^ n X ^ (r n + s n (n - 1) / 2 + t)` over all integers `n`. -/
private noncomputable def theta (r s t : ℤ) : ℤ⟦X⟧ := ∑' n, thetaTerm r s t n

private theorem hasSum_theta_of_bound {r s t : ℤ} (C : ℕ)
    (h : ∀ n, |n| ≤ thetaExp r s n + t + C) : HasSum (thetaTerm r s t) (theta r s t) := by
  refine ((WithPiTopology.summable_iff_summable_coeff _).mpr fun d =>
    summable_of_hasFiniteSupport ?_).hasSum
  refine (Set.finite_Icc (-(d + C : ℤ)) (d + C)).subset fun n hn => ?_
  have h1 : (thetaExp r s n + t).toNat = d := by
    by_contra hne
    exact hn (show coeff d (thetaTerm r s t n) = 0 by
      rw [thetaTerm, coeff_monomial, ite_eq_right (Ne.symm hne)])
  have := h n
  rw [Set.mem_Icc, ← abs_le]
  omega

private theorem hasSum_theta {r s : ℤ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : 1 ≤ s) :
    HasSum (thetaTerm r s 0) (theta r s 0) :=
  hasSum_theta_of_bound 1 fun n => by simpa using abs_le_thetaExp hr hrs hs n

/-- For `r = 0` the terms with indices `n` and `1 - n` cancel. -/
private theorem theta_zero {s : ℤ} (hs : 1 ≤ s) : theta 0 s 0 = 0 := by
  have h := hasSum_theta le_rfl (by omega : 0 ≤ s) hs
  have h' : HasSum (fun n => -thetaTerm 0 s 0 n) (theta 0 s 0) := by
    refine ((Equiv.subLeft (1 : ℤ)).hasSum_iff.mpr h).congr_fun fun n => ?_
    have e : thetaExp 0 s (1 - n) = thetaExp 0 s n := by
      linarith [two_mul_thetaExp 0 s (1 - n), two_mul_thetaExp 0 s n]
    simp [thetaTerm, e, Int.negOnePow_sub]
  ext d
  have := congrArg (coeff d) (h'.unique h.neg)
  rw [map_neg] at this
  rw [map_zero]
  omega

/-! ### The shift action on integer vectors -/

section Shift

variable {a : ℕ} [NeZero a]

/-- The positions `a n_i + i` of a vector `n`, one in each residue class `i` modulo `a`. -/
private def position (n : ZMod a → ℤ) (i : ZMod a) : ℤ := a * n i + (i.val : ℤ)

private theorem modulus_ne_zero : (a : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne a

private theorem position_injective : Function.Injective (position (a := a)) := fun _ _ h =>
  funext fun i => mul_left_cancel₀ modulus_ne_zero (add_right_cancel (congrFun h i))

/-- Moving every position by `N` permutes the residue classes. -/
private def shift (N : ℤ) (n : ZMod a → ℤ) (i : ZMod a) : ℤ :=
  n (i - N) + (((i - N : ZMod a).val : ℤ) + N) / a

private theorem position_shift (N : ℤ) (n : ZMod a → ℤ) (i : ZMod a) :
    position (shift N n) i = position n (i - N) + N := by
  have h : ((((i - N : ZMod a).val : ℤ) + N) % a : ℤ) = (i.val : ℤ) := by
    rw [← ZMod.val_intCast]
    simp
  have h2 := Int.mul_ediv_add_emod (((i - N : ZMod a).val : ℤ) + N) a
  rw [h] at h2
  simp only [position, shift]
  linear_combination h2

private theorem shift_zero (n : ZMod a → ℤ) : shift 0 n = n :=
  position_injective (funext fun i => by simp [position_shift])

private theorem shift_shift (N N' : ℤ) (n : ZMod a → ℤ) :
    shift N (shift N' n) = shift (N + N') n :=
  position_injective (funext fun i => by
    rw [position_shift, position_shift, position_shift, Int.cast_add, sub_sub]
    ring)

/-- The exponent `∑ (i n_i + a n_i (n_i - 1) / 2)` attached to a vector. -/
private def energy (n : ZMod a → ℤ) : ℤ := ∑ i, thetaExp (i.val : ℤ) a (n i)

private theorem energy_nonneg (n : ZMod a → ℤ) : 0 ≤ energy n :=
  sum_nonneg fun i _ => thetaExp_nonneg (by positivity) (by exact_mod_cast (ZMod.val_lt i).le) _

private theorem sum_val (f : ℕ → ℕ) : ∑ i : ZMod a, f i.val = ∑ i ∈ range a, f i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne a)
  exact Fin.sum_univ_eq_sum_range f (k + 1)

private theorem two_mul_sum_position (n : ZMod a → ℤ) :
    2 * ∑ i, position n i = 2 * a * ∑ i, n i + a * (a - 1) := by
  have h : ((∑ i ∈ range a, i : ℕ) : ℤ) * 2 = a * (a - 1) := by
    rw [← Nat.cast_pred (NeZero.pos a)]
    exact_mod_cast Finset.sum_range_id_mul_two a
  rw [← sum_val fun i => i, Nat.cast_sum] at h
  simp only [position, sum_add_distrib, ← mul_sum]
  linear_combination h

private theorem two_mul_energy (n : ZMod a → ℤ) : 2 * a * energy n =
    ∑ i, position n i * (position n i - a) - ∑ i : ZMod a, (i.val : ℤ) * (i.val - a) := by
  rw [energy, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [position]
  linear_combination (a : ℤ) * two_mul_thetaExp (i.val : ℤ) a (n i)

private theorem sum_shift (N : ℤ) (n : ZMod a → ℤ) : ∑ i, shift N n i = ∑ i, n i + N := by
  have h : ∑ i, position (shift N n) i = ∑ i, position n i + a * N := by
    simp only [position_shift, sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.subRight (N : ZMod a)) _ (position n) fun _ => rfl
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (modulus_ne_zero (a := a)))
  linear_combination 2 * h - two_mul_sum_position (shift N n) + two_mul_sum_position n

private theorem energy_shift (N : ℤ) (n : ZMod a → ℤ) :
    energy (shift N n) = energy n + N * ∑ i, n i + thetaExp 0 1 N := by
  have h1 : ∑ i, position (shift N n) i * (position (shift N n) i - a) =
      ∑ i, (position n i + N) * (position n i + N - a) := by
    simp only [position_shift]
    exact Fintype.sum_equiv (Equiv.subRight (N : ZMod a)) _
      (fun i => (position n i + N) * (position n i + N - a)) fun _ => rfl
  have h2 : ∑ i, (position n i + N) * (position n i + N - a) =
      ∑ i, position n i * (position n i - a) + 2 * N * ∑ i, position n i + a * (N * (N - a)) := by
    have : (a : ℤ) * (N * (N - a)) = ∑ _i : ZMod a, N * (N - a) := by simp
    rw [mul_sum, this, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (modulus_ne_zero (a := a)))
  linear_combination two_mul_energy (shift N n) - two_mul_energy n + h1 + h2 +
    N * two_mul_sum_position n - a * two_mul_thetaExp 0 1 N

/-- The vectors with coordinate sum zero. -/
private abbrev ZeroSum (a : ℕ) [NeZero a] := {n : ZMod a → ℤ // ∑ i, n i = 0}

/-- A summable family that is multiplied by `τ N` when a vector with coordinate sum zero is shifted
by `N` is summed by summing `τ` and the vectors with coordinate sum zero. -/
private theorem hasSum_orbit {g : (ZMod a → ℤ) → ℤ⟦X⟧} {τ : ℤ → ℤ⟦X⟧} {G t : ℤ⟦X⟧}
    (hg : HasSum g G) (hτ : HasSum τ t)
    (h : ∀ N n, ∑ i, n i = 0 → g (shift N n) = τ N * g n) :
    G = t * ∑' n : ZeroSum a, g n := by
  let e : ℤ × ZeroSum a ≃ (ZMod a → ℤ) :=
    { toFun := fun p => shift p.1 p.2
      invFun := fun n => (∑ i, n i, ⟨shift (-∑ i, n i) n, by rw [sum_shift, add_neg_cancel]⟩)
      left_inv := by
        rintro ⟨N, n, hn⟩
        have h1 : ∑ i, shift N n i = N := by rw [sum_shift, hn, zero_add]
        exact Prod.ext h1 (Subtype.ext (by simp only [h1, shift_shift, neg_add_cancel, shift_zero]))
      right_inv := fun n => by simp only [shift_shift, add_neg_cancel, shift_zero] }
  have h0 := (hg.summable.comp_injective
    (Subtype.val_injective (p := fun n : ZMod a → ℤ => ∑ i, n i = 0))).hasSum
  refine (e.hasSum_iff.mpr hg).unique ((hτ.mul_of_nonarchimedean h0).congr_fun ?_)
  rintro ⟨N, n, hn⟩
  exact h N n hn

/-- A product of one-dimensional theta series as a sum over vectors. -/
private theorem hasSum_prod_theta (r t : ZMod a → ℤ) (s : ℤ)
    (h : ∀ i, HasSum (thetaTerm (r i) s (t i)) (theta (r i) s (t i)))
    (h0 : ∀ i n, 0 ≤ thetaExp (r i) s n + t i) :
    HasSum (fun n : ZMod a → ℤ => (monomial (∑ i, (thetaExp (r i) s (n i) + t i)).toNat
      ((∑ i, n i).negOnePow : ℤ) : ℤ⟦X⟧)) (∏ i, theta (r i) s (t i)) := by
  have key : HasSum (fun n : ZMod a → ℤ => ∏ i, thetaTerm (r i) s (t i) (n i))
      (∏ i, theta (r i) s (t i)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne a)
    exact hasSum_fin_prod (k + 1) (fun i => thetaTerm (r i) s (t i)) _ h
  refine key.congr_fun fun n => ?_
  suffices H : ∀ u : Finset (ZMod a), (monomial (∑ i ∈ u, (thetaExp (r i) s (n i) + t i)).toNat
      ((∑ i ∈ u, n i).negOnePow : ℤ) : ℤ⟦X⟧) = ∏ i ∈ u, thetaTerm (r i) s (t i) (n i) from H univ
  intro u
  induction u using Finset.cons_induction with
  | empty => simp
  | cons i u hi ih =>
    rw [prod_cons, ← ih, thetaTerm, monomial_mul_monomial, sum_cons, sum_cons, Int.negOnePow_add,
      Units.val_mul, Int.toNat_add (h0 i _) (sum_nonneg fun j _ => h0 j _)]

/-! ### Two theta function identities -/

/-- The theta function identity without a marked coordinate: the sum over the vectors with
coordinate sum zero is a quotient of theta series. -/
private theorem unmarked_identity : ∏ i : ZMod a, theta (2 * (i.val : ℤ) + 1) (2 * a) 0 =
    theta 1 2 0 * ∑' n : ZeroSum a, monomial (2 * energy n.1).toNat (1 : ℤ) := by
  have hv (i : ZMod a) : 2 * (i.val : ℤ) + 1 ≤ 2 * a := by have := ZMod.val_lt i; omega
  have hg := hasSum_prod_theta (a := a) (fun i => 2 * (i.val : ℤ) + 1) (fun _ => 0) (2 * a)
    (fun i => hasSum_theta (by positivity) (hv i) (by have := NeZero.pos a; omega))
    (fun i n => by simpa using thetaExp_nonneg (by positivity) (hv i) n)
  have hW (n : ZMod a → ℤ) : ∑ i, (thetaExp (2 * (i.val : ℤ) + 1) (2 * a) (n i) + 0) =
      2 * energy n + ∑ i, n i := by
    rw [energy, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [thetaExp]; ring
  rw [hasSum_orbit hg (hasSum_theta (r := 1) (s := 2) (by norm_num) (by norm_num) (by norm_num))]
  · congr 1
    refine tsum_congr fun n => ?_
    rw [hW, n.2, add_zero, Int.negOnePow_zero, Units.val_one]
  · intro N n hn
    simp only [hW]
    rw [thetaTerm, monomial_mul_monomial, energy_shift, sum_shift, hn, zero_add,
      Int.negOnePow_zero, Units.val_one, mul_one,
      ← Int.toNat_add (by simpa using thetaExp_nonneg (by norm_num) (by norm_num) N)
        (by simpa using energy_nonneg n)]
    congr 3
    linarith [two_mul_thetaExp 0 1 N, two_mul_thetaExp 1 2 N]

/-- With one marked coordinate the exponent is a nonnegative combination of nonnegative terms. -/
private theorem thetaExp_marked (M j v b n : ℤ) :
    thetaExp (M * v + b * j) (M * b) n + j * v =
      (M - j) * thetaExp v b n + j * thetaExp v b (n + 1) := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
  linear_combination two_mul_thetaExp (M * v + b * j) (M * b) n -
    (M - j) * two_mul_thetaExp v b n - j * two_mul_thetaExp v b (n + 1)

/-- The multidimensional theta function identity: the sum over the vectors with coordinate sum zero,
weighted by `X ^ j` to the power of each position, is a quotient of theta series. -/
private theorem marked_identity {M j : ℤ} (hj : 0 ≤ j) (hjM : j ≤ M) (hM : 1 ≤ M) :
    theta (a * j) (M * a) 0 * ∏ i ∈ univ.erase (0 : ZMod a), theta (M * (i.val : ℤ)) (M * a) 0 =
      theta j M 0 *
        ∑' n : ZeroSum a, ∑ i, monomial (M * energy n.1 + j * position n.1 i).toNat (1 : ℤ) := by
  have ha : (1 : ℤ) ≤ a := by exact_mod_cast NeZero.pos a
  have hMa : 1 ≤ M * a := one_le_mul_of_one_le_of_one_le hM ha
  have hv0 (i : ZMod a) : (0 : ℤ) ≤ i.val := by positivity
  have hv (i : ZMod a) : (i.val : ℤ) ≤ a := by exact_mod_cast (ZMod.val_lt i).le
  let r (i k : ZMod a) : ℤ := M * k.val + if k = i then a * j else 0
  let t (i k : ZMod a) : ℤ := if k = i then j * k.val else 0
  have h0 (i k : ZMod a) (n : ℤ) : 0 ≤ thetaExp (r i k) (M * a) n + t i k := by
    by_cases hk : k = i
    · simp only [r, t, hk, ite_true, thetaExp_marked]
      exact add_nonneg (mul_nonneg (by omega) (thetaExp_nonneg (hv0 _) (hv _) _))
        (mul_nonneg hj (thetaExp_nonneg (hv0 _) (hv _) _))
    · simp only [r, t, hk, ite_false, add_zero]
      exact thetaExp_nonneg (by have := hv0 k; positivity)
        (mul_le_mul_of_nonneg_left (hv _) (by omega)) _
  have hs (i k : ZMod a) :
      HasSum (thetaTerm (r i k) (M * a) (t i k)) (theta (r i k) (M * a) (t i k)) := by
    by_cases hk : k = i
    · refine hasSum_theta_of_bound 2 fun n => ?_
      simp only [r, t, hk, ite_true, thetaExp_marked]
      have h1 := abs_le_thetaExp (hv0 i) (hv i) ha n
      have h2 := abs_le_thetaExp (hv0 i) (hv i) ha (n + 1)
      have h3 := thetaExp_nonneg (hv0 i) (hv i) n
      have h4 := thetaExp_nonneg (hv0 i) (hv i) (n + 1)
      have h5 : |n| ≤ |n + 1| + 1 := by simpa using abs_add_le (n + 1) (-1)
      push_cast
      rcases hjM.lt_or_eq with h | rfl
      · linarith [mul_nonneg hj h4, mul_nonneg (show 0 ≤ M - j - 1 by omega) h3]
      · linarith [mul_nonneg (show 0 ≤ j - 1 by omega) h4]
    · simp only [r, t, hk, ite_false, add_zero]
      exact hasSum_theta (by have := hv0 k; positivity)
        (mul_le_mul_of_nonneg_left (hv _) (by omega)) hMa
  have hW (i : ZMod a) (n : ZMod a → ℤ) : ∑ k, (thetaExp (r i k) (M * a) (n k) + t i k) =
      M * energy n + j * position n i := by
    have e (k : ZMod a) : thetaExp (r i k) (M * a) (n k) + t i k =
        M * thetaExp k.val a (n k) + if k = i then j * position n k else 0 := by
      by_cases hk : k = i
      · simp only [r, t, hk, ite_true, thetaExp, position]
        ring
      · simp only [r, t, hk, ite_false, thetaExp]
        ring
    rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_ite_eq' univ i, ite_eq_left (mem_univ i),
      energy, mul_sum]
  have hg := hasSum_sum fun i (_ : i ∈ (univ : Finset (ZMod a))) =>
    hasSum_prod_theta (r i) (t i) (M * a) (hs i) (h0 i)
  simp only [hW] at hg
  -- the summand with marked coordinate `i ≠ 0` contains the vanishing factor `theta 0 (M * a) 0`
  have hG : ∑ i, ∏ k, theta (r i k) (M * a) (t i k) = theta (a * j) (M * a) 0 *
      ∏ i ∈ univ.erase (0 : ZMod a), theta (M * (i.val : ℤ)) (M * a) 0 := by
    rw [sum_eq_single 0, ← mul_prod_erase univ _ (mem_univ (0 : ZMod a))]
    · congr 1
      · simp [r, t]
      · refine prod_congr rfl fun k hk => ?_
        simp [r, t, ne_of_mem_erase hk]
    · intro i _ hi
      refine prod_eq_zero (mem_univ 0) ?_
      simp only [r, t, hi.symm, ite_false, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
      exact theta_zero hMa
    · simp
  rw [← hG, hasSum_orbit hg (hasSum_theta hj hjM hM)]
  · congr 1
    refine tsum_congr fun n => sum_congr rfl fun i _ => ?_
    rw [n.2, Int.negOnePow_zero, Units.val_one]
  · intro N n hn
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight (N : ZMod a)) _ _ fun i => ?_
    rw [thetaTerm, monomial_mul_monomial, energy_shift, sum_shift, hn, zero_add,
      Int.negOnePow_zero, Units.val_one, mul_one,
      ← Int.toNat_add (by simpa using thetaExp_nonneg hj hjM N)
        (by rw [← hW]; exact sum_nonneg fun k _ => h0 _ k _), position_shift, Equiv.subRight_apply]
    congr 3
    apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
    linear_combination M * two_mul_thetaExp 0 1 N - two_mul_thetaExp j M N

end Shift

/-! ### The Jacobi triple product -/

/-- The finite `q`-binomial theorem in homogeneous form. -/
private theorem prod_add_mul_pow {R : Type*} [CommRing R] (q x y : R) (n : ℕ) :
    ∏ i ∈ range n, (y + x * q ^ i) =
      ∑ p ∈ antidiagonal n, x ^ p.1 * y ^ p.2 * q ^ p.1.choose 2 * gaussBinom q n p.1 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    let g (k l : ℕ) : R := (x * q) ^ k * y ^ l * q ^ k.choose 2 * gaussBinom q n k
    have h1 : ∏ i ∈ range (n + 1), (y + x * q ^ i) =
        (∑ p ∈ antidiagonal n, g p.1 p.2) * (y + x) := by
      rw [prod_range_succ', pow_zero, mul_one, ← ih]
      congr 1
      exact prod_congr rfl fun i _ => by ring
    have h2 : g 0 (n + 1) + ∑ p ∈ antidiagonal n, g (p.1 + 1) p.2 =
        ∑ p ∈ antidiagonal n, g p.1 (p.2 + 1) := by
      rw [← Nat.sum_antidiagonal_succ (f := fun p => g p.1 p.2), Nat.sum_antidiagonal_succ']
      simp [g, gaussBinom_eq_zero_of_lt q n (n + 1) n.lt_succ_self]
    have h3 (k l : ℕ) : x ^ (k + 1) * y ^ l * q ^ (k + 1).choose 2 * gaussBinom q (n + 1) (k + 1) =
        g k l * x + g (k + 1) l := by
      simp only [g, gaussBinom_succ_succ, Nat.choose_succ_succ' k 1, Nat.choose_one_right]
      ring
    have h4 : (∑ p ∈ antidiagonal n, g p.1 p.2) * y = ∑ p ∈ antidiagonal n, g p.1 (p.2 + 1) := by
      rw [sum_mul]
      exact sum_congr rfl fun p _ => by simp only [g]; ring
    rw [h1, mul_add, h4, ← h2, Nat.sum_antidiagonal_succ]
    simp only [h3, sum_add_distrib, ← sum_mul]
    simp only [g, pow_zero, Nat.choose_zero_succ, gaussBinom_zero_right]
    ring

/-- The finite Jacobi triple product. -/
private theorem finite_triple_product (r s n : ℕ) (hr : r ≤ s) :
    (∏ i ∈ range n, (1 - X ^ (r + s * i))) * ∏ i ∈ range n, (1 - X ^ (s - r + s * i)) =
      ∑ k ∈ range (2 * n + 1),
        thetaTerm r s 0 ((k : ℤ) - n) * gaussBinom (X ^ s : ℤ⟦X⟧) (2 * n) k := by
  have h := prod_add_mul_pow (X ^ s : ℤ⟦X⟧) (-X ^ r) (X ^ (s * n)) (2 * n)
  have h1 : ∏ i ∈ range n, (X ^ (s * n) + -X ^ r * (X ^ s : ℤ⟦X⟧) ^ i) =
      (-1) ^ n * X ^ (r * n + s * n.choose 2) * ∏ i ∈ range n, (1 - X ^ (s - r + s * i)) := by
    have e : ((-1) ^ n * X ^ (r * n + s * n.choose 2) : ℤ⟦X⟧) =
        ∏ i ∈ range n, -X ^ (r + s * i) := by
      rw [prod_neg, card_range, prod_pow_eq_pow_sum, sum_add_distrib, ← mul_sum, sum_range_id,
        Nat.choose_two_right, sum_const, card_range, smul_eq_mul, mul_comm n r]
    rw [e, ← prod_range_reflect (fun i => (-X ^ (r + s * i) : ℤ⟦X⟧)),
      ← prod_range_reflect (fun i => X ^ (s * n) + -X ^ r * (X ^ s : ℤ⟦X⟧) ^ i),
      ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + i := ⟨n - 1 - i, by have := mem_range.mp hi; omega⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [show m + 1 + i - 1 - i = m by omega, Nat.add_sub_cancel_left]
    ring
  have h2 : ∏ i ∈ range n, (X ^ (s * n) + -X ^ r * (X ^ s : ℤ⟦X⟧) ^ (n + i)) =
      X ^ (s * n * n) * ∏ i ∈ range n, (1 - X ^ (r + s * i)) := by
    rw [pow_mul X (s * n) n, ← card_range n, ← prod_const, card_range, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  rw [two_mul, prod_range_add, h1, h2, ← two_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have hc : ((-1) ^ n * X ^ (r * n + s * n.choose 2 + s * n * n) : ℤ⟦X⟧) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ X_ne_zero)
  apply mul_left_cancel₀ hc
  trans ((-1) ^ n * X ^ (r * n + s * n.choose 2) * ∏ i ∈ range n, (1 - X ^ (s - r + s * i))) *
    (X ^ (s * n * n) * ∏ i ∈ range n, (1 - X ^ (r + s * i)))
  · ring
  rw [h, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_assoc]
  congr 1
  have hk : k ≤ 2 * n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hs : ((((k : ℤ) - n).negOnePow : ℤˣ) : ℤ) = (-1) ^ n * (-1) ^ k := by
    rw [Int.negOnePow_sub, Units.val_mul, Int.coe_negOnePow_natCast, Int.coe_negOnePow_natCast,
      mul_comm]
  have he : r * n + s * n.choose 2 + s * n * n + (thetaExp r s ((k : ℤ) - n) + 0).toNat =
      r * k + s * n * (2 * n - k) + s * k.choose 2 := by
    have h3 (m : ℕ) : 2 * (m.choose 2 : ℤ) = m * (m - 1) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
        push_cast
        linear_combination ih
    zify [hk]
    rw [add_zero, Int.toNat_of_nonneg
      (thetaExp_nonneg (by positivity) (by exact_mod_cast hr) ((k : ℤ) - n))]
    apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
    linear_combination two_mul_thetaExp r s ((k : ℤ) - n) + s * h3 n - s * h3 k
  rw [thetaTerm, hs, monomial_eq_C_mul_X_pow, neg_pow, ← pow_mul, ← pow_mul]
  trans (-1) ^ k * X ^ (r * k + s * n * (2 * n - k) + s * k.choose 2)
  · ring
  rw [← he, map_mul, map_pow, map_pow, map_neg, map_one]
  trans ((-1) ^ n * (-1) ^ n) * (-1) ^ k * X ^ (r * n + s * n.choose 2 + s * n * n +
    (thetaExp r s ((k : ℤ) - n) + 0).toNat)
  · rw [← mul_pow]
    simp
  · ring

/-- If the factors with index at least `m₀` are `1` modulo `X ^ K`, an infinite product agrees with
its first `m₀` factors modulo `X ^ K`. -/
private theorem dvd_sub_of_hasProd {g : ℕ → ℤ⟦X⟧} {P : ℤ⟦X⟧} (h : HasProd g P) (K m₀ : ℕ)
    (hg : ∀ m, m₀ ≤ m → X ^ K ∣ g m - 1) : X ^ K ∣ P - ∏ m ∈ range m₀, g m := by
  have key : ∀ m, m₀ ≤ m → X ^ K ∣ ∏ i ∈ range m, g i - ∏ i ∈ range m₀, g i := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [prod_range_succ]
      convert dvd_add ih ((hg m hm).mul_left (∏ i ∈ range m, g i)) using 1
      ring
  refine X_pow_dvd_iff.mpr fun d hd => ?_
  have h1 := (WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mp h.tendsto_prod_nat d
  have h2 : Tendsto (fun m => coeff d (∏ i ∈ range m, g i)) atTop
      (𝓝 (coeff d (∏ i ∈ range m₀, g i))) :=
    tendsto_atTop_of_eventually_const (i₀ := m₀) fun m hm => by
      have := X_pow_dvd_iff.mp (key m hm) d hd
      rwa [map_sub, sub_eq_zero] at this
  rw [map_sub, tendsto_nhds_unique h1 h2, sub_self]

/-- A Gaussian binomial coefficient times the infinite Euler product is `1` up to high order. -/
private theorem dvd_gaussBinom_mul_sub_one (s n k : ℕ) (hs : 1 ≤ s) (hk : k ≤ n) :
    X ^ (s * (min k (n - k) + 1)) ∣ gaussBinom (X ^ s : ℤ⟦X⟧) n k * qEulerProduct s - 1 := by
  set K := s * (min k (n - k) + 1)
  set E := qEulerProduct s with hE
  have hP (m : ℕ) (hm : min k (n - k) ≤ m) : X ^ K ∣ E - qPochFin (X ^ s) m := by
    have := dvd_sub_of_hasProd (hasProd_qEulerProduct s (by omega)) K m fun i hi => by
      rw [sub_sub_cancel_left, dvd_neg]
      exact pow_dvd_pow _ (Nat.mul_le_mul_left _ (by omega))
    simpa only [qPochFin, ← pow_mul] using this
  have h := gaussBinom_mul_qPochFin_mul_qPochFin (X ^ s : ℤ⟦X⟧) n k hk
  have hE1 : IsUnit E := PowerSeries.isUnit_iff_constantCoeff.mpr
    (by simp [hE, constantCoeff_qEulerProduct hs])
  refine hE1.dvd_mul_left.mp ?_
  set B := gaussBinom (X ^ s : ℤ⟦X⟧) n k
  rw [show E * (B * E - 1) = B * E * (E - qPochFin (X ^ s) k) +
      B * qPochFin (X ^ s) k * (E - qPochFin (X ^ s) (n - k)) - (E - qPochFin (X ^ s) n) by
    linear_combination h]
  exact dvd_sub (dvd_add ((hP _ (min_le_left _ _)).mul_left _)
    ((hP _ (min_le_right _ _)).mul_left _)) (hP _ ((min_le_left _ _).trans hk))

/-- The Jacobi triple product as an identity of formal power series. -/
private theorem triple_product (r s : ℕ) (hr : r ≤ s) (hs : 1 ≤ s) {P Q : ℤ⟦X⟧}
    (hP : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (r + s * i)) P)
    (hQ : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (s - r + s * i)) Q) :
    P * Q * qEulerProduct s = theta r s 0 := by
  have hr0 : (0 : ℤ) ≤ r := by positivity
  have hrs : (r : ℤ) ≤ s := by exact_mod_cast hr
  have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast hs
  let e (n : ℕ) : ℕ ↪ ℤ := ⟨fun k => (k : ℤ) - n, fun a b h => by simpa using h⟩
  have mem (n : ℕ) (x : ℤ) : x ∈ (range (2 * n + 1)).map (e n) ↔
      ∃ k < 2 * n + 1, (k : ℤ) - n = x := by
    simp only [Finset.mem_map, mem_range]
    rfl
  have h1 : Tendsto (fun n : ℕ => (range (2 * n + 1)).map (e n)) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun m n hmn x hx => ?_) fun x => ⟨x.natAbs, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := (mem m x).mp hx
      exact (mem n _).mpr ⟨k + (n - m), by omega, by omega⟩
    · exact (mem _ x).mpr ⟨(x + x.natAbs).toNat, by omega, by omega⟩
  have h2 : Tendsto (fun n : ℕ => ∑ k ∈ range (2 * n + 1), thetaTerm r s 0 ((k : ℤ) - n)) atTop
      (𝓝 (theta r s 0)) := by
    refine ((hasSum_theta hr0 hrs hs1).comp h1).congr fun n => ?_
    rw [Function.comp_apply, sum_map]
    rfl
  have h3 : Tendsto (fun n : ℕ => ∑ k ∈ range (2 * n + 1), thetaTerm r s 0 ((k : ℤ) - n) *
      (gaussBinom (X ^ s : ℤ⟦X⟧) (2 * n) k * qEulerProduct s - 1)) atTop (𝓝 0) := by
    refine (WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mpr fun d =>
      tendsto_atTop_of_eventually_const (i₀ := d + 1) fun n hn => ?_
    rw [map_zero]
    refine X_pow_dvd_iff.mp (dvd_sum fun k hk => ?_) d (Nat.lt_of_succ_le hn)
    have hk : k ≤ 2 * n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h4 : X ^ (thetaExp r s ((k : ℤ) - n) + 0).toNat ∣ thetaTerm r s 0 ((k : ℤ) - n) := by
      rw [thetaTerm, monomial_eq_C_mul_X_pow]
      exact dvd_mul_left _ _
    have h5 := mul_dvd_mul h4 (dvd_gaussBinom_mul_sub_one s (2 * n) k hs hk)
    rw [← pow_add] at h5
    refine (pow_dvd_pow X ?_).trans h5
    have h6 := abs_le_thetaExp hr0 hrs hs1 ((k : ℤ) - n)
    have h7 : min k (2 * n - k) + 1 ≤ s * (min k (2 * n - k) + 1) := Nat.le_mul_of_pos_left _ hs
    have h8 : |(k : ℤ) - n| = n - min k (2 * n - k) := by
      rcases le_total k n with h | h
      · rw [abs_of_nonpos (by omega)]
        omega
      · rw [abs_of_nonneg (by omega)]
        omega
    omega
  refine tendsto_nhds_unique
    ((hP.tendsto_prod_nat.mul hQ.tendsto_prod_nat).mul_const (qEulerProduct s)) ?_
  rw [← add_zero (theta r s 0)]
  refine (h2.add h3).congr fun n => ?_
  rw [finite_triple_product r s n hr, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

/-! ### Euler products with multiplicities -/

/-- The product `∏ (1 - X ^ n) ^ f n` over `n ≥ 1`. -/
private noncomputable def eulerProd (f : ℕ → ℕ) : ℤ⟦X⟧ :=
  ∏' n : ℕ, (1 - X ^ (n + 1)) ^ f (n + 1)

private theorem hasProd_eulerProd (f : ℕ → ℕ) :
    HasProd (fun n : ℕ => (1 - X ^ (n + 1) : ℤ⟦X⟧) ^ f (n + 1)) (eulerProd f) := by
  suffices H : Multipliable fun n : ℕ => 1 + ((1 - X ^ (n + 1) : ℤ⟦X⟧) ^ f (n + 1) - 1) by
    simp only [add_sub_cancel] at H
    exact H.hasProd
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun K => eventually_atTop.mpr ⟨K, fun n hn => ?_⟩
  have h : X ^ (n + 1) ∣ (1 - X ^ (n + 1) : ℤ⟦X⟧) ^ f (n + 1) - 1 := by
    have := sub_dvd_pow_sub_pow (1 - X ^ (n + 1) : ℤ⟦X⟧) 1 (f (n + 1))
    rwa [sub_sub_cancel_left, neg_dvd, one_pow] at this
  refine lt_of_lt_of_le ?_ (le_order _ (n + 1 : ℕ) fun i hi => X_pow_dvd_iff.mp h i ?_)
  · exact_mod_cast Nat.lt_succ_of_le hn
  · exact_mod_cast hi

private theorem eulerProd_congr {f g : ℕ → ℕ} (h : ∀ n, 1 ≤ n → f n = g n) :
    eulerProd f = eulerProd g :=
  tprod_congr fun n => by rw [h (n + 1) (by omega)]

private theorem eulerProd_add (f g : ℕ → ℕ) :
    eulerProd (fun n => f n + g n) = eulerProd f * eulerProd g :=
  (hasProd_eulerProd _).unique (((hasProd_eulerProd f).mul (hasProd_eulerProd g)).congr_fun
    fun _ => pow_add _ _ _)

private theorem eulerProd_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℕ) :
    ∏ i ∈ s, eulerProd (f i) = eulerProd fun n => ∑ i ∈ s, f i n := by
  induction s using Finset.cons_induction with
  | empty => simp [eulerProd]
  | cons i s hi ih => simp only [prod_cons, sum_cons, ih, eulerProd_add]

private theorem eulerProd_pow (f : ℕ → ℕ) (k : ℕ) :
    eulerProd f ^ k = eulerProd fun n => k * f n := by
  simpa using eulerProd_sum (range k) fun _ => f

private theorem constantCoeff_eulerProd (f : ℕ → ℕ) : constantCoeff (eulerProd f) = 1 := by
  rw [eulerProd,
    (hasProd_eulerProd f).multipliable.map_tprod _ (WithPiTopology.continuous_constantCoeff ℤ)]
  simp

private theorem eulerProd_ne_zero (f : ℕ → ℕ) : eulerProd f ≠ 0 := fun h => by
  simpa [h] using constantCoeff_eulerProd f

/-- The indicator of the residue class of `r` modulo `s`. -/
private def resInd (s r n : ℕ) : ℕ := if n % s = r % s then 1 else 0

private theorem resInd_self (s n : ℕ) : resInd s s n = resInd s 0 n := by
  by_cases h : n % s = 0 <;> simp [resInd, h]

private theorem hasProd_resInd {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (r + s * i)) (eulerProd (resInd s r)) := by
  have hinj : Function.Injective fun i : ℕ => r + s * i - 1 := fun i j hij => by
    have : s * i = s * j := by simp only at hij; omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  refine ((hinj.hasProd_iff fun n hn => ?_).mpr (hasProd_eulerProd (resInd s r))).congr_fun
    fun i => ?_
  · rw [show resInd s r (n + 1) = 0 from ite_eq_right fun h => hn ?_, pow_zero]
    have h1 : r ≤ n + 1 := by
      by_contra hlt
      rw [Nat.mod_eq_of_lt (by omega)] at h
      rcases hrs.lt_or_eq with h2 | rfl
      · rw [Nat.mod_eq_of_lt h2] at h
        omega
      · rw [Nat.mod_self] at h
        omega
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h1).mp h.symm
    exact ⟨k, by simp only; omega⟩
  · rw [Function.comp_apply, Nat.sub_add_cancel (by omega)]
    simp [resInd]

private theorem qEulerProduct_eq_eulerProd {s : ℕ} (hs : 1 ≤ s) :
    qEulerProduct s = eulerProd (resInd s 0) := by
  rw [← funext (resInd_self s)]
  refine (hasProd_qEulerProduct s (by omega)).unique
    ((hasProd_resInd hs le_rfl).congr_fun fun i => ?_)
  rw [mul_add, mul_one, add_comm]

private theorem qEulerProduct_ne_zero {s : ℕ} (hs : 1 ≤ s) : qEulerProduct s ≠ 0 :=
  qEulerProduct_eq_eulerProd hs ▸ eulerProd_ne_zero _

private theorem theta_eq_eulerProd {r s : ℕ} (hr : 1 ≤ r) (hrs : r < s) :
    theta r s 0 = eulerProd (fun n => resInd s r n + resInd s (s - r) n) * qEulerProduct s := by
  rw [← triple_product r s hrs.le (by omega) (hasProd_resInd hr hrs.le)
    (hasProd_resInd (by omega) (Nat.sub_le _ _)), eulerProd_add]

/-- A residue class modulo `M` splits into `a` residue classes modulo `M * a`. -/
private theorem sum_resInd (M a r n : ℕ) (hM : 1 ≤ M) (ha : 1 ≤ a) :
    ∑ i ∈ range a, resInd (M * a) (r + M * i) n = resInd M r n := by
  by_cases h : n % M = r % M
  · obtain ⟨k, hk⟩ : (M : ℤ) ∣ n - r := Nat.modEq_iff_dvd.mp (show r ≡ n [MOD M] from h.symm)
    have h1 := Int.emod_nonneg k (show (a : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos k (show (0 : ℤ) < a by omega)
    have hi (i : ℕ) (hi : i < a) : n % (M * a) = (r + M * i) % (M * a) ↔ i = (k % a).toNat := by
      rw [eq_comm, ← Nat.ModEq, Nat.modEq_iff_dvd]
      push_cast
      rw [show (n : ℤ) - (r + M * i) = M * (k - i) by linear_combination hk,
        mul_dvd_mul_iff_left (by exact_mod_cast (by omega : M ≠ 0))]
      constructor
      · intro hd
        have h4 : k % a = i % a :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg i) (by exact_mod_cast hi)] at h4
        omega
      · intro he
        exact ⟨k / a, by
          rw [he, Int.toNat_of_nonneg h1]
          linear_combination -Int.mul_ediv_add_emod k a⟩
    rw [sum_eq_single (k % a).toNat]
    · simp only [resInd, h, ite_true]
      exact ite_eq_left ((hi _ (by omega)).mpr rfl)
    · exact fun i hi' hne => ite_eq_right fun he => hne ((hi i (mem_range.mp hi')).mp he)
    · exact fun hne => absurd (mem_range.mpr (by omega)) hne
  · rw [resInd, ite_eq_right h]
    refine sum_eq_zero fun i _ => ite_eq_right fun he => h ?_
    simpa [Nat.mod_mul_right_mod] using congrArg (· % M) he

/-- The same for the opposite residue class. -/
private theorem sum_resInd_sub (M a r n : ℕ) (hr : r ≤ M) (hM : 1 ≤ M) (ha : 1 ≤ a) :
    ∑ i ∈ range a, resInd (M * a) (M * a - (r + M * i)) n = resInd M (M - r) n := by
  rw [← sum_resInd M a (M - r) n hM ha, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 + i := ⟨a - 1 - i, by have := mem_range.mp hi; omega⟩
  congr 1
  rw [show m + 1 + i - 1 - i = m by omega, show M * (m + 1 + i) = M * m + M + M * i by ring]
  omega

/-! ### Two families of quotients with nonnegative coefficients -/

/-- The quotient `∏ (1 - X ^ (M a n)) ^ a / (1 - X ^ (M n))` has nonnegative coefficients. -/
private theorem exists_unmarked_quotient (M a : ℕ) (hM : 1 ≤ M) (ha : 1 ≤ a) :
    ∃ G ∈ nonneg, G * qEulerProduct M = qEulerProduct (M * a) ^ a := by
  have : NeZero a := ⟨by omega⟩
  -- the identity of the previous section gives the case `M = 2`
  set G₂ : ℤ⟦X⟧ := ∑' n : ZeroSum a, monomial (2 * energy n.1).toNat (1 : ℤ)
  have h2 : G₂ * qEulerProduct 2 = qEulerProduct (2 * a) ^ a := by
    have h := unmarked_identity (a := a)
    have e (i : ZMod a) : theta (2 * (i.val : ℤ) + 1) (2 * a) 0 =
        eulerProd (fun n => resInd (2 * a) (1 + 2 * i.val) n +
          resInd (2 * a) (2 * a - (1 + 2 * i.val)) n) * qEulerProduct (2 * a) := by
      rw [← theta_eq_eulerProd (by omega) (by have := ZMod.val_lt i; omega)]
      push_cast
      ring_nf
    have e1 := theta_eq_eulerProd (r := 1) (s := 2) le_rfl (by norm_num)
    have e2 : ∏ i : ZMod a, theta (2 * (i.val : ℤ) + 1) (2 * a) 0 =
        eulerProd (fun n => resInd 2 1 n + resInd 2 (2 - 1) n) * qEulerProduct (2 * a) ^ a := by
      rw [prod_congr rfl fun i _ => e i, prod_mul_distrib, eulerProd_sum, prod_const, card_univ,
        ZMod.card]
      congr 1
      refine eulerProd_congr fun n _ => ?_
      rw [sum_val fun i => resInd (2 * a) (1 + 2 * i) n + resInd (2 * a) (2 * a - (1 + 2 * i)) n,
        sum_add_distrib, sum_resInd 2 a 1 n (by norm_num) ha,
        sum_resInd_sub 2 a 1 n (by norm_num) (by norm_num) ha]
    rw [Nat.cast_one, Nat.cast_ofNat] at e1
    rw [e1, e2, mul_assoc] at h
    rw [mul_left_cancel₀ (eulerProd_ne_zero _) h, mul_comm]
  -- replacing `X` by `X ^ 2` turns the quotient for `M = 1` into `G₂`
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp
    ((PowerSeries.isUnit_iff_constantCoeff (φ := qEulerProduct 1)).mpr
      (by simp [constantCoeff_qEulerProduct le_rfl]))
  have hF : qEulerProduct a ^ a * u * qEulerProduct 1 = qEulerProduct a ^ a := by
    rw [mul_assoc, mul_comm u, hu, mul_one]
  have hE : expand 2 two_ne_zero (qEulerProduct a ^ a * u) = G₂ := by
    have h := congrArg (expand 2 two_ne_zero) hF
    rw [map_mul, map_pow, expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 a two_ne_zero (by omega), mul_one, ← h2] at h
    exact mul_right_cancel₀ (qEulerProduct_ne_zero (by norm_num)) h
  have hpos (d : ℕ) : 0 ≤ coeff d (qEulerProduct a ^ a * u) := by
    rw [← coeff_expand_mul 2 two_ne_zero, hE]
    exact mem_nonneg.mp (tsum_mem_nonneg fun _ => monomial_mem_nonneg _) _
  refine ⟨expand M (by omega) (qEulerProduct a ^ a * u), mem_nonneg.mpr fun d => ?_, ?_⟩
  · rw [coeff_expand]
    split_ifs
    · exact hpos _
    · exact le_rfl
  · have h := congrArg (expand M (by omega)) hF
    rwa [map_mul, map_pow, expand_qEulerProduct M 1 (by omega) one_ne_zero,
      expand_qEulerProduct M a (by omega) (by omega), mul_one] at h

/-- The quotient belonging to a pair `± r` of residue classes modulo `M`. -/
private theorem exists_marked_quotient (M a r : ℕ) (hr : 1 ≤ r) (hrM : r < M) (ha : 1 ≤ a) :
    ∃ H ∈ nonneg, H * eulerProd (fun n => resInd M r n + resInd M (M - r) n) =
      eulerProd (fun n => resInd (M * a) (a * r) n + resInd (M * a) (M * a - a * r) n) *
        qEulerProduct (M * a) ^ (2 * (a - 1)) := by
  have : NeZero a := ⟨by omega⟩
  have hM : 1 ≤ M := by omega
  have hMa : 1 ≤ M * a := Nat.mul_pos hM ha
  obtain ⟨G, hG, hG'⟩ := exists_unmarked_quotient M a hM ha
  set F : ℤ⟦X⟧ :=
    ∑' n : ZeroSum a, ∑ i, monomial ((M : ℤ) * energy n.1 + r * position n.1 i).toNat (1 : ℤ)
  have hF : F ∈ nonneg := tsum_mem_nonneg fun n => sum_mem fun i _ => monomial_mem_nonneg _
  refine ⟨F * G, mul_mem hF hG, ?_⟩
  have h := marked_identity (a := a) (M := M) (j := r) (by positivity) (by exact_mod_cast hrM.le)
    (by exact_mod_cast hM)
  have e2 : theta ((a : ℤ) * r) (M * a) 0 =
      eulerProd (fun n => resInd (M * a) (a * r) n + resInd (M * a) (M * a - a * r) n) *
        qEulerProduct (M * a) := by
    rw [← theta_eq_eulerProd (Nat.mul_pos ha hr)
      (by rw [mul_comm M a]; exact Nat.mul_lt_mul_of_pos_left hrM ha)]
    push_cast
    rfl
  have e3 : (∏ i ∈ univ.erase (0 : ZMod a), theta ((M : ℤ) * i.val) (M * a) 0) *
      qEulerProduct (M * a) ^ 2 = qEulerProduct M ^ 2 * qEulerProduct (M * a) ^ (a - 1) := by
    have h1 (i : ZMod a) (hi : i ∈ univ.erase (0 : ZMod a)) : theta ((M : ℤ) * i.val) (M * a) 0 =
        eulerProd (fun n => resInd (M * a) (0 + M * i.val) n +
          resInd (M * a) (M * a - (0 + M * i.val)) n) * qEulerProduct (M * a) := by
      have h2 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr fun h => ne_of_mem_erase hi
        ((ZMod.val_eq_zero i).mp h)
      rw [← theta_eq_eulerProd (by rw [zero_add]; exact Nat.mul_pos hM h2)
        (by rw [zero_add]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt i) hM), zero_add]
      push_cast
      rfl
    rw [prod_congr rfl h1, prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ _), card_univ,
      ZMod.card, mul_right_comm]
    congr 1
    rw [eulerProd_sum, qEulerProduct_eq_eulerProd hMa, qEulerProduct_eq_eulerProd hM,
      eulerProd_pow, eulerProd_pow, ← eulerProd_add]
    refine eulerProd_congr fun n _ => ?_
    have h2 := sum_resInd M a 0 n hM ha
    have h3 := sum_resInd_sub M a 0 n (Nat.zero_le _) hM ha
    rw [← sum_val fun i => resInd (M * a) (0 + M * i) n, ← add_sum_erase univ _ (mem_univ 0),
      ZMod.val_zero, mul_zero, add_zero] at h2
    rw [← sum_val fun i => resInd (M * a) (M * a - (0 + M * i)) n,
      ← add_sum_erase univ _ (mem_univ 0), ZMod.val_zero, mul_zero, add_zero, Nat.sub_zero,
      Nat.sub_zero, resInd_self, resInd_self] at h3
    rw [sum_add_distrib]
    linarith
  rw [theta_eq_eulerProd hr hrM, e2] at h
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [Nat.add_sub_cancel] at e3 ⊢
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 (qEulerProduct_ne_zero hM))
    (pow_ne_zero 2 (qEulerProduct_ne_zero hMa)))
  set x := qEulerProduct M
  set y := qEulerProduct (M * (b + 1))
  set c := eulerProd fun n => resInd (M * (b + 1)) ((b + 1) * r) n +
    resInd (M * (b + 1)) (M * (b + 1) - (b + 1) * r) n
  set W := ∏ i ∈ univ.erase (0 : ZMod (b + 1)), theta ((M : ℤ) * i.val) (M * (b + 1 : ℕ)) 0
  linear_combination (-(G * x * y ^ 2)) * h + c * y * W * y ^ 2 * hG' + c * y * y ^ (b + 1) * e3

/-! ### The product over the integers coprime to `h` -/

/-- The indicator of the integers coprime to `h`. -/
private def coprimeInd (h n : ℕ) : ℕ := if n.Coprime h then 1 else 0

/-- One residue from each pair `± r` of residues coprime to `M`. -/
private def halfUnits (M : ℕ) : Finset ℕ := {r ∈ range M | r.Coprime M ∧ 2 * r < M}

private theorem mem_halfUnits {M r : ℕ} (hM : 3 ≤ M) :
    r ∈ halfUnits M ↔ 1 ≤ r ∧ 2 * r < M ∧ r.Coprime M := by
  simp only [halfUnits, mem_filter, mem_range]
  refine ⟨fun h => ⟨Nat.one_le_iff_ne_zero.mpr fun h0 => ?_, h.2.2, h.2.1⟩,
    fun h => ⟨by omega, h.2.2, h.2.1⟩⟩
  rw [h0, Nat.coprime_zero_left] at h
  omega

private theorem sum_halfUnits (M n : ℕ) (hM : 3 ≤ M) :
    ∑ r ∈ halfUnits M, (resInd M r n + resInd M (M - r) n) = coprimeInd M n := by
  have hlt : n % M < M := Nat.mod_lt _ (by omega)
  have hcop : n.Coprime M ↔ (n % M).Coprime M := by
    rw [Nat.Coprime, Nat.Coprime, (Nat.mod_modEq n M).gcd_eq]
  have hsub {r : ℕ} (hr : r ≤ M) : (M - r).Coprime M ↔ r.Coprime M := by
    rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm, Nat.gcd_comm r, Nat.gcd_self_sub_right hr]
  have hi {r : ℕ} (hr : r ∈ halfUnits M) : resInd M r n + resInd M (M - r) n =
      if n % M = r ∨ n % M = M - r then 1 else 0 := by
    obtain ⟨h1, h2, -⟩ := (mem_halfUnits hM).mp hr
    rw [resInd, resInd, Nat.mod_eq_of_lt (by omega : r < M),
      Nat.mod_eq_of_lt (by omega : M - r < M)]
    split_ifs <;> omega
  rw [sum_congr rfl fun r hr => hi hr, coprimeInd]
  by_cases h : n.Coprime M
  · rw [ite_eq_left h]
    have hc := hcop.mp h
    have hne : 2 * (n % M) ≠ M := fun h2 => by
      rw [Nat.Coprime, Nat.gcd_eq_left ⟨2, by omega⟩] at hc
      omega
    have h0 : n % M ≠ 0 := fun h0 => by
      rw [h0, Nat.coprime_zero_left] at hc
      omega
    rcases Nat.lt_or_ge (2 * (n % M)) M with h1 | h1
    · rw [sum_eq_single (n % M), ite_eq_left (Or.inl rfl)]
      · intro r hr hne'
        obtain ⟨-, h2, -⟩ := (mem_halfUnits hM).mp hr
        exact ite_eq_right (by omega)
      · exact fun h2 => absurd ((mem_halfUnits hM).mpr ⟨by omega, h1, hc⟩) h2
    · rw [sum_eq_single (M - n % M), ite_eq_left (Or.inr (by omega))]
      · intro r hr hne'
        obtain ⟨-, h2, -⟩ := (mem_halfUnits hM).mp hr
        exact ite_eq_right (by omega)
      · exact fun h2 => absurd
          ((mem_halfUnits hM).mpr ⟨by omega, by omega, (hsub hlt.le).mpr hc⟩) h2
  · rw [ite_eq_right h]
    refine sum_eq_zero fun r hr => ite_eq_right ?_
    obtain ⟨-, h2, h3⟩ := (mem_halfUnits hM).mp hr
    rintro (h4 | h4)
    · exact h (hcop.mpr (h4 ▸ h3))
    · exact h (hcop.mpr (h4 ▸ (hsub (by omega)).mpr h3))

private theorem two_mul_card_halfUnits (M : ℕ) (hM : 3 ≤ M) :
    2 * #(halfUnits M) = M.totient := by
  have h : ∑ n ∈ range M, coprimeInd M n = M.totient := by
    rw [Nat.totient_eq_card_coprime, card_filter]
    exact sum_congr rfl fun n _ => by simp only [coprimeInd, Nat.coprime_comm]
  have h1 {r : ℕ} (hr : r < M) : ∑ n ∈ range M, resInd M r n = 1 := by
    rw [sum_eq_single r (fun n hn hne => ?_) fun h => absurd (mem_range.mpr hr) h]
    · simp [resInd]
    · rw [resInd, Nat.mod_eq_of_lt (mem_range.mp hn), Nat.mod_eq_of_lt hr, ite_eq_right hne]
  rw [← h, ← sum_congr rfl fun n _ => sum_halfUnits M n hM, sum_comm, mul_comm, ← smul_eq_mul,
    ← sum_const]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨h2, h3, -⟩ := (mem_halfUnits hM).mp hr
  rw [sum_add_distrib, h1 (by omega), h1 (by omega)]

/-- The class of `p r` modulo `M p` consists of the multiples `p m` with `m` in the class of `r`
modulo `M`. -/
private theorem resInd_mul (p M r n : ℕ) (hp : 1 ≤ p) :
    resInd (M * p) (p * r) n = if p ∣ n then resInd M r (n / p) else 0 := by
  by_cases h : p ∣ n
  · obtain ⟨m, rfl⟩ := h
    have h1 : p * m % (M * p) = p * r % (M * p) ↔ m % M = r % M := by
      rw [mul_comm M p, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mul_right_inj (by omega)]
    rw [ite_eq_left (dvd_mul_right p m), Nat.mul_div_cancel_left m (by omega)]
    by_cases h2 : m % M = r % M
    · rw [resInd, resInd, ite_eq_left h2, ite_eq_left (h1.mpr h2)]
    · rw [resInd, resInd, ite_eq_right h2, ite_eq_right (mt h1.mp h2)]
  · rw [ite_eq_right h, resInd]
    refine ite_eq_right fun he => h ?_
    have h1 := (Nat.mod_mod_of_dvd n (dvd_mul_left p M)).symm
    rw [he, Nat.mod_mod_of_dvd _ (dvd_mul_left p M), Nat.mul_mod_right] at h1
    exact Nat.dvd_of_mod_eq_zero h1

/-- The step from `M` to `M p`, for a prime `p` that does not divide `M`. -/
private theorem exists_quotient_of_not_dvd {M p : ℕ} (hM : 3 ≤ M) (hp : p.Prime) (hpM : ¬p ∣ M) :
    ∃ S ∈ nonneg, S * eulerProd (coprimeInd (M * p)) =
      qEulerProduct (M * p) ^ ((p - 1) * M.totient) := by
  have hf (r : halfUnits M) := exists_marked_quotient M p r ((mem_halfUnits hM).mp r.2).1
    (by have := (mem_halfUnits hM).mp r.2; omega) hp.one_lt.le
  choose H hH hH' using hf
  refine ⟨∏ r, H r, prod_mem fun r _ => hH r, ?_⟩
  have h1 : eulerProd (coprimeInd M) = ∏ r : halfUnits M,
      eulerProd fun n => resInd M r n + resInd M (M - r) n := by
    rw [eulerProd_sum]
    exact eulerProd_congr fun n _ => by
      rw [← sum_halfUnits M n hM, ← sum_coe_sort (halfUnits M)]
  have h2 : eulerProd (coprimeInd M) = eulerProd (coprimeInd (M * p)) * ∏ r : halfUnits M,
      eulerProd fun n => resInd (M * p) (p * r) n + resInd (M * p) (M * p - p * r) n := by
    rw [eulerProd_sum, ← eulerProd_add]
    refine eulerProd_congr fun n _ => ?_
    have h3 (r : ℕ) : resInd (M * p) (p * r) n + resInd (M * p) (M * p - p * r) n =
        if p ∣ n then resInd M r (n / p) + resInd M (M - r) (n / p) else 0 := by
      rw [mul_comm p r, ← Nat.sub_mul, mul_comm r p, mul_comm (M - r) p,
        resInd_mul p M _ n hp.one_lt.le, resInd_mul p M _ n hp.one_lt.le]
      split_ifs <;> rfl
    simp only [h3]
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have h4 : ¬(p * m).Coprime (M * p) := fun h =>
        hp.one_lt.ne' ((Nat.coprime_self p).mp
          (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp h).2).1)
      have h5 : (p * m).Coprime M ↔ m.Coprime M := by
        rw [Nat.coprime_mul_iff_left]
        exact ⟨fun h => h.2, fun h => ⟨hp.coprime_iff_not_dvd.mpr hpM, h⟩⟩
      simp only [dvd_mul_right, ite_true, Nat.mul_div_cancel_left m hp.pos]
      rw [sum_coe_sort (halfUnits M) fun r => resInd M r m + resInd M (M - r) m,
        sum_halfUnits M m hM]
      simp only [coprimeInd, h4, ite_false, zero_add, h5]
    · have h4 : n.Coprime (M * p) ↔ n.Coprime M := by
        rw [Nat.coprime_mul_iff_right]
        exact ⟨fun h => h.1, fun h => ⟨h, (hp.coprime_iff_not_dvd.mpr hd).symm⟩⟩
      simp only [hd, ite_false, sum_const_zero, add_zero, coprimeInd, h4]
  have h3 := prod_congr rfl fun r (_ : r ∈ univ) => hH' r
  rw [prod_mul_distrib, prod_mul_distrib, ← h1, h2, prod_const, ← pow_mul, card_univ,
    Fintype.card_coe] at h3
  apply mul_right_cancel₀ (prod_ne_zero_iff.mpr fun (r : halfUnits M) (_ : r ∈ univ) =>
    eulerProd_ne_zero fun n => resInd (M * p) (p * r) n + resInd (M * p) (M * p - p * r) n)
  rw [mul_assoc, h3, ← two_mul_card_halfUnits M hM, mul_comm (qEulerProduct (M * p) ^ _)]
  congr 2
  ring

/-- Saito's eta product with its denominator written as a product over the integers coprime to
`h`: the quotient has nonnegative coefficients. -/
private theorem exists_quotient (h : ℕ) (hh : 1 ≤ h) :
    ∃ S ∈ nonneg, S * eulerProd (coprimeInd h) = qEulerProduct h ^ h.totient := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  rcases hh.eq_or_lt with rfl | h1
  · refine ⟨1, one_mem _, ?_⟩
    rw [one_mul, Nat.totient_one, pow_one, qEulerProduct_eq_eulerProd le_rfl]
    exact eulerProd_congr fun n _ => by simp [coprimeInd, resInd, Nat.mod_one]
  have hp : h.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨M, hM⟩ := h.minFac_dvd
  set p := h.minFac
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    rw [h0, mul_zero] at hM
    omega
  have hMp : M * p = h := by rw [hM, mul_comm]
  by_cases hpM : p ∣ M
  · -- `h` and `M` have the same prime factors
    obtain ⟨S, hS, hS'⟩ := ih M (by rw [hM]; exact lt_mul_left hM1 hp.one_lt) hM1
    obtain ⟨G, hG, hG'⟩ := exists_unmarked_quotient M p hM1 hp.one_lt.le
    refine ⟨S * G ^ M.totient, mul_mem hS (pow_mem hG _), ?_⟩
    have h2 : eulerProd (coprimeInd h) = eulerProd (coprimeInd M) := eulerProd_congr fun n _ => by
      have : n.Coprime h ↔ n.Coprime M := by
        rw [hM, Nat.coprime_mul_iff_right]
        exact ⟨fun h => h.2, fun h => ⟨h.coprime_dvd_right hpM, h⟩⟩
      simp only [coprimeInd, this]
    rw [h2, mul_right_comm, hS', ← mul_pow, mul_comm (qEulerProduct M), hG', hMp, ← pow_mul,
      ← Nat.totient_mul_of_dvd hpM, ← hM]
  have hφ : h.totient = (p - 1) * M.totient := by
    rw [hM, Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hpM), Nat.totient_prime hp]
  rcases Nat.lt_or_ge M 3 with hM3 | hM3
  · -- `M = 2` would make `2` the smallest prime factor of `h`, so `h = p` is prime
    have hM' : M = 1 := by
      by_contra hne
      obtain rfl : M = 2 := by omega
      have h2 : p ≤ 2 := Nat.minFac_le_of_dvd le_rfl ⟨p, by rw [hM, mul_comm]⟩
      exact hpM (by rw [le_antisymm h2 hp.two_le])
    subst hM'
    obtain ⟨G, hG, hG'⟩ := exists_unmarked_quotient 1 p le_rfl hp.one_lt.le
    have h2 : qEulerProduct 1 = eulerProd (coprimeInd h) * qEulerProduct h := by
      rw [qEulerProduct_eq_eulerProd le_rfl, qEulerProduct_eq_eulerProd hh, ← eulerProd_add]
      refine eulerProd_congr fun n _ => ?_
      have h3 : n.Coprime h ↔ ¬h ∣ n := by
        rw [Nat.coprime_comm, hM, mul_one]
        exact hp.coprime_iff_not_dvd
      by_cases h4 : h ∣ n
      · simp [resInd, coprimeInd, Nat.mod_one, h3, h4, Nat.mod_eq_zero_of_dvd h4]
      · simp [resInd, coprimeInd, Nat.mod_one, h3, h4, mt Nat.dvd_of_mod_eq_zero h4]
    refine ⟨G, hG, mul_right_cancel₀ (qEulerProduct_ne_zero hh) ?_⟩
    rw [mul_assoc, ← h2, hG', hMp, hφ, Nat.totient_one, mul_one, ← pow_succ,
      Nat.sub_add_cancel hp.one_lt.le]
  · rw [hφ, ← hMp]
    exact exists_quotient_of_not_dvd hM3 hp hpM

/-! ### The truncated products defining `saitoCoeff` -/

/-- The factors `1 - X ^ (d m)` over the divisors `d` of `h` with `μ(d) = c`. -/
private noncomputable def moebiusProd (h : ℕ) (c : ℤ) (m : ℕ) : ℤ⟦X⟧ :=
  ∏ d ∈ h.divisors, if ArithmeticFunction.moebius d = c then 1 - X ^ (d * m) else 1

/-- The number of common divisors `d` of `h` and `n` with `μ(d) = c`. -/
private def moebiusCount (h : ℕ) (c : ℤ) (n : ℕ) : ℕ :=
  ∑ d ∈ h.divisors, if ArithmeticFunction.moebius d = c then resInd d 0 n else 0

private theorem hasProd_moebiusProd (h : ℕ) (c : ℤ) :
    HasProd (fun m : ℕ => moebiusProd h c (m + 1)) (eulerProd (moebiusCount h c)) := by
  rw [show eulerProd (moebiusCount h c) = _ from (eulerProd_sum _ _).symm]
  refine hasProd_prod fun d hd => ?_
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  by_cases h2 : ArithmeticFunction.moebius d = c
  · simp only [h2, ite_true]
    rw [show (fun n => resInd d 0 n) = resInd d 0 from rfl, ← qEulerProduct_eq_eulerProd hd1]
    exact hasProd_qEulerProduct d (by omega)
  · simp [h2, eulerProd]

/-- Möbius inversion for the indicator of the integers coprime to `h`. -/
private theorem moebiusCount_one (h n : ℕ) (hh : 1 ≤ h) :
    moebiusCount h 1 n = moebiusCount h (-1) n + coprimeInd h n := by
  have h1 : ∑ d ∈ (h.gcd n).divisors, ArithmeticFunction.moebius d = coprimeInd h n := by
    have := congrArg (fun f : ArithmeticFunction ℤ => f (h.gcd n))
      ArithmeticFunction.coe_zeta_mul_moebius
    simp only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply] at this
    rw [this, coprimeInd, Nat.gcd_comm]
    split_ifs <;> simp_all
  have h2 : (h.gcd n).divisors = {d ∈ h.divisors | d ∣ n} := by
    ext d
    simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.1.1, by omega⟩, h.1.2⟩,
      fun h => ⟨⟨h.1.1, h.2⟩, Nat.gcd_ne_zero_left (by omega)⟩⟩
  zify
  rw [← h1, h2, sum_filter, moebiusCount, moebiusCount]
  push_cast
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  have h3 : resInd d 0 n = if d ∣ n then 1 else 0 := by
    by_cases h : d ∣ n
    · simp [resInd, h, Nat.mod_eq_zero_of_dvd h]
    · simp [resInd, h, mt Nat.dvd_of_mod_eq_zero h]
  rw [h3]
  rcases ArithmeticFunction.moebius_eq_or d with h4 | h4 | h4 <;>
    by_cases h5 : d ∣ n <;> simp [h4, h5]

private theorem dvd_prod_sub_one {ι : Type*} (s : Finset ι) {g : ι → ℤ⟦X⟧} {K : ℕ}
    (hg : ∀ i ∈ s, X ^ K ∣ g i - 1) : X ^ K ∣ ∏ i ∈ s, g i - 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [prod_cons]
    convert dvd_add ((hg i (mem_cons_self i s)).mul_right (∏ i ∈ s, g i))
      (ih fun k hk => hg k (mem_cons_of_mem hk)) using 1
    ring

private theorem dvd_one_sub_X_pow_sub_one {d j m : ℕ} (hd : 1 ≤ d) (hm : j ≤ m) :
    X ^ (j + 1) ∣ (1 - X ^ (d * (m + 1)) : ℤ⟦X⟧) - 1 := by
  rw [sub_sub_cancel_left, dvd_neg]
  exact pow_dvd_pow _ ((Nat.succ_le_succ hm).trans (Nat.le_mul_of_pos_left _ hd))

private theorem dvd_moebiusProd_sub_one (h : ℕ) (c : ℤ) {j m : ℕ} (hm : j ≤ m) :
    X ^ (j + 1) ∣ moebiusProd h c (m + 1) - 1 := by
  refine dvd_prod_sub_one _ fun d hd => ?_
  split_ifs
  · exact dvd_one_sub_X_pow_sub_one (Nat.pos_of_mem_divisors hd) hm
  · simp

private theorem moebiusFactor_mul (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) :
    moebiusFactor d m * PowerSeries.map (Int.castRingHom ℚ)
      (if ArithmeticFunction.moebius d = 1 then 1 - X ^ (d * m) else 1) =
    PowerSeries.map (Int.castRingHom ℚ)
      (if ArithmeticFunction.moebius d = -1 then 1 - X ^ (d * m) else 1) := by
  have h0 : constantCoeff (1 - X ^ (d * m) : ℚ⟦X⟧) ≠ 0 := by
    simp [(Nat.mul_pos hd hm).ne']
  rcases ArithmeticFunction.moebius_eq_or d with h | h | h
  · simp [moebiusFactor, h]
  · simp [moebiusFactor, h, PowerSeries.inv_mul_cancel _ h0]
  · simp [moebiusFactor, h]

/--
Resolved true: Berkovich and Garvan proved Saito's conjecture for every positive integer `N`, by a
multidimensional theta function identity (earlier: Saito for small `N`, Ibukiyama for prime powers,
Saito and Yasuda for `gcd(N, 6) > 1`). Source: T. Ibukiyama, in Gitter und Anwendungen, Oberwolfach
Reports 2 (2005), no. 1, pp. 54-55, DOI 10.4171/OWR/2005/01; resolution: A. Berkovich and F. G.
Garvan, K. Saito's conjecture for nonnegative eta products and analogous results for other infinite
products, J. Number Theory 128 (2008), arXiv:math/0607606, Conjecture 1.1 (K. Saito): for every
positive integer N, η(Nτ)^{φ(N)} / ∏_{d | N} η(dτ)^{μ(d)} has nonnegative Fourier coefficients;
Section 1: 'We prove the conjecture for general N', https://arxiv.org/abs/math/0607606.
-/
public theorem saitoEtaProductNonnegative_holds : saitoEtaProductNonnegative := by
  intro h hh j
  obtain ⟨S, hS, hS'⟩ := exists_quotient h hh
  suffices H : saitoCoeff h j = coeff j S by
    rw [H]
    exact_mod_cast mem_nonneg.mp hS j
  let κ := PowerSeries.map (Int.castRingHom ℚ)
  set P : ℚ⟦X⟧ := ∏ m ∈ range j, ((1 - X ^ (h * (m + 1))) ^ h.totient *
    ∏ d ∈ h.divisors, moebiusFactor d (m + 1)) with hP
  set U : ℤ⟦X⟧ := ∏ m ∈ range j, moebiusProd h 1 (m + 1) with hU
  set V : ℤ⟦X⟧ := ∏ m ∈ range j, ((1 - X ^ (h * (m + 1))) ^ h.totient *
    moebiusProd h (-1) (m + 1)) with hV
  have h1 : P * κ U = κ V := by
    rw [hP, hU, hV, map_prod, map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun m _ => ?_
    rw [map_mul, map_pow, map_sub, map_one, map_pow, map_X, mul_assoc]
    congr 1
    rw [moebiusProd, moebiusProd, map_prod, map_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun d hd => moebiusFactor_mul d (m + 1) (Nat.pos_of_mem_divisors hd)
      (Nat.succ_pos m)
  have h2 : X ^ (j + 1) ∣ eulerProd (moebiusCount h 1) - U :=
    dvd_sub_of_hasProd (hasProd_moebiusProd h 1) _ j fun m hm => dvd_moebiusProd_sub_one h 1 hm
  have h3 : X ^ (j + 1) ∣ qEulerProduct h ^ h.totient * eulerProd (moebiusCount h (-1)) - V := by
    have h4 : HasProd (fun m : ℕ => (1 - X ^ (h * (m + 1)) : ℤ⟦X⟧) ^ h.totient)
        (qEulerProduct h ^ h.totient) := by
      simpa using hasProd_prod (s := range h.totient) fun _ _ => hasProd_qEulerProduct h (by omega)
    refine dvd_sub_of_hasProd (h4.mul (hasProd_moebiusProd h (-1))) _ j fun m hm => ?_
    have h5 := dvd_prod_sub_one (range h.totient) fun _ _ =>
      dvd_one_sub_X_pow_sub_one (d := h) hh hm
    rw [prod_const, card_range] at h5
    convert dvd_add (h5.mul_right (moebiusProd h (-1) (m + 1)))
      (dvd_moebiusProd_sub_one h (-1) hm) using 1
    ring
  have h4 : S * eulerProd (moebiusCount h 1) =
      qEulerProduct h ^ h.totient * eulerProd (moebiusCount h (-1)) := by
    rw [eulerProd_congr fun n _ => moebiusCount_one h n hh, eulerProd_add, mul_left_comm, hS',
      mul_comm]
  have h5 : X ^ (j + 1) ∣ κ U * (P - κ S) := by
    have h6 : X ^ (j + 1) ∣ V - S * U := by
      convert dvd_sub (h2.mul_left S) h3 using 1
      linear_combination -h4
    have h7 := map_dvd κ h6
    rw [map_pow, map_X, map_sub, map_mul, ← h1] at h7
    convert h7 using 1
    ring
  have h6 : IsUnit (κ U) := by
    refine (PowerSeries.isUnit_iff_constantCoeff (φ := U).mpr ?_).map κ
    have h7 := X_pow_dvd_iff.mp (dvd_prod_sub_one (range j) (K := 1) fun m _ =>
      dvd_moebiusProd_sub_one h 1 (Nat.zero_le m)) 0 one_pos
    rw [map_sub, coeff_zero_eq_constantCoeff, map_one, sub_eq_zero, ← hU] at h7
    rw [h7]
    exact isUnit_one
  have h7 := X_pow_dvd_iff.mp (h6.dvd_mul_left.mp h5) j (Nat.lt_succ_self j)
  rw [map_sub, sub_eq_zero] at h7
  rw [saitoCoeff, ← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  simp only [Nat.add_comm 1]
  rw [← hP, h7]
  simp [κ]

end MathlibExt.NumberTheory.SaitoEtaProductNonnegativeOWR782Problem007Wanted
