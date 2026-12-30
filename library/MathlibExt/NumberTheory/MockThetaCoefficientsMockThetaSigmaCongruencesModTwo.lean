/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
public import MathlibExt.NumberTheory.MockThetaCoefficients
public import MathlibExt.NumberTheory.MockThetaCoefficientsEulerProductPDissection
public import MathlibExt.NumberTheory.MockThetaCoefficientsEulerProductCubePDissection
public import MathlibExt.NumberTheory.MockThetaCoefficientsMockThetaVCoeffSixMulAddFiveModThree
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.NumberTheory.ModularForms.QExpansion
import MathlibExt.NumberTheory.ModularForms.QParamProduct
import
  MathlibExt.Combinatorics.Enumerative.Partition.SlaterOrderEighteenThetaRamanujanThetaEtaQuotients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Congruences modulo two for the sixth-order mock theta function sigma

`MetaMathlibExt.mockThetaSigma_congruences_mod_two` establishes the generating-series congruence
and the vanishing progressions at primes for which `-2` is a quadratic nonresidue.
A characteristic-two transformation evaluates the odd-indexed generating series.
A binary quadratic form counts its coefficients and controls the prime-power progressions.

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Theorem 6.
-/

open PowerSeries Filter
open scoped PowerSeries.WithPiTopology Topology

namespace MetaMathlibExt

local notation "𝔽" => ZMod 2
local notation "𝕊" => PowerSeries 𝔽
local notation "𝔣" => qEulerProduct

local instance instTopologyTwo : TopologicalSpace 𝔽 := ⊥
local instance instDiscreteTwo : DiscreteTopology 𝔽 := ⟨rfl⟩

private noncomputable def reduceTwo : ℤ⟦X⟧ →+* 𝕊 :=
  PowerSeries.map (Int.castRingHom 𝔽)

private noncomputable def factor (a : ℕ) : 𝕊 := 1 - X ^ a

private noncomputable def pochhammer (a d n : ℕ) : 𝕊 :=
  ∏ k ∈ Finset.range n, factor (a + d * k)

private noncomputable def tail (a d : ℕ) : 𝕊 :=
  ∏' k : ℕ, factor (a + d * k)

private noncomputable def reciprocal (F : 𝕊) : 𝕊 := invOfUnit F 1

private theorem mul_reciprocal {F : 𝕊} (hF : constantCoeff F = 1) :
    F * reciprocal F = 1 := mul_invOfUnit F 1 hF

private theorem reciprocal_mul {F G : 𝕊} (hF : constantCoeff F = 1)
    (hG : constantCoeff G = 1) :
    reciprocal (F * G) = reciprocal F * reciprocal G := by
  have hne : F * G ≠ 0 := by
    intro h
    have hc := congrArg (constantCoeff (R := 𝔽)) h
    simp [hF, hG] at hc
  apply mul_left_cancel₀ hne
  calc
    _ = 1 := mul_reciprocal (by simp [hF, hG])
    _ = (F * reciprocal F) * (G * reciprocal G) := by
      rw [mul_reciprocal hF, mul_reciprocal hG, one_mul]
    _ = _ := by ring

private theorem constantCoeff_factor {a : ℕ} (ha : a ≠ 0) :
    constantCoeff (factor a) = 1 := by
  simp [factor, zero_pow ha]

private theorem constantCoeff_pochhammer {a : ℕ} (ha : 0 < a) (d n : ℕ) :
    constantCoeff (pochhammer a d n) = 1 := by
  rw [pochhammer, map_prod]
  exact Finset.prod_eq_one fun k _ => constantCoeff_factor (by omega)

private theorem factor_succ_pochhammer (a d n : ℕ) :
    pochhammer a d (n + 1) = pochhammer a d n * factor (a + d * n) := by
  simp [pochhammer, Finset.prod_range_succ]

private theorem hasProd_tail (a d : ℕ) (hd : 0 < d) :
    HasProd (fun k : ℕ => factor (a + d * k)) (tail a d) := by
  apply Multipliable.hasProd
  simp only [factor, sub_eq_add_neg]
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => eventually_atTop.mpr ⟨n + 1, ?_⟩
  intro m hm
  rw [order_neg, order_X_pow]
  norm_cast
  nlinarith

private theorem constantCoeff_tail {a d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    constantCoeff (tail a d) = 1 := by
  have h := (hasProd_tail a d hd).map (constantCoeff (R := 𝔽))
    (WithPiTopology.continuous_constantCoeff 𝔽)
  have hc (i : ℕ) : constantCoeff (factor (a + d * i)) = 1 :=
    constantCoeff_factor (by omega)
  simp only [Function.comp_def, hc] at h
  exact h.unique hasProd_one

private theorem tail_step (a d : ℕ) (hd : 0 < d) :
    tail a d = factor a * tail (a + d) d := by
  let f (n : ℕ) := factor (a + d * n)
  have ht : HasProd (fun n => f (n + 1)) (tail (a + d) d) := by
    apply (hasProd_tail (a + d) d hd).congr_fun
    intro n
    exact congrArg factor (by ring)
  change (∏' n, f n) = _
  rw [tprod_eq_zero_mul' (f := f) ht.multipliable, ht.tprod_eq]
  simp only [f, Nat.mul_zero, Nat.add_zero]

private theorem tail_prefix (a d n : ℕ) (hd : 0 < d) :
    tail a d = pochhammer a d n * tail (a + d * n) d := by
  induction n with
  | zero => simp [pochhammer]
  | succ n ih =>
    rw [ih, tail_step (a + d * n) d hd, ← mul_assoc, factor_succ_pochhammer]
    congr 2
    ring

private theorem summable_shifted {R ι : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] (e : ι → ℕ) (F : ι → PowerSeries R)
    (he : ∀ m, {i | e i ≤ m}.Finite) :
    Summable (fun i => X ^ e i * F i) := by
  refine (WithPiTopology.summable_iff_summable_coeff _).mpr fun m => ?_
  classical
  apply (hasSum_sum_of_ne_finset_zero (s := (he m).toFinset) ?_).summable
  intro i hi
  have h : ¬ e i ≤ m := by simpa using hi
  simp [coeff_X_pow_mul', h]

private theorem summable_shifted_nat (e : ℕ → ℕ) (F : ℕ → 𝕊) (he : ∀ n, n ≤ e n) :
    Summable (fun n => X ^ e n * F n) :=
  summable_shifted e F fun m => (Set.finite_Iic m).subset fun n hn => (he n).trans hn

private theorem continuous_reduceTwo : Continuous reduceTwo := by
  rw [continuous_iff_continuousAt]
  intro F
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  have hc : ContinuousAt (fun z : ℤ => (z : 𝔽)) (coeff n F) :=
    continuous_of_discreteTopology.continuousAt
  simpa only [reduceTwo, coeff_map, Function.comp_def, Int.coe_castRingHom, ContinuousAt] using
    hc.comp (WithPiTopology.continuous_coeff ℤ n).continuousAt

private noncomputable def weighted (c : ℕ → 𝕊) (t : ℕ) : 𝕊 :=
  ∑' n : ℕ, X ^ (t * n) * c n

private theorem summable_weight (c : ℕ → 𝕊) {t : ℕ} (ht : 0 < t) :
    Summable (fun n => X ^ (t * n) * c n) :=
  summable_shifted_nat _ _ fun n => by nlinarith

private theorem tendsto_weighted (c : ℕ → 𝕊) :
    Tendsto (weighted c) atTop (𝓝 (c 0)) := by
  rw [WithPiTopology.tendsto_iff_coeff_tendsto]
  intro m
  apply tendsto_const_nhds.congr'
  refine eventually_atTop.mpr ⟨m + 1, fun t ht => ?_⟩
  symm
  have hs := (WithPiTopology.hasSum_iff_hasSum_coeff _).mp
    (summable_weight c (show 0 < t by omega)).hasSum m
  apply hs.unique
  refine (hasSum_ite_eq 0 (coeff m (c 0))).congr_fun fun n => ?_
  rcases n with _ | n
  · simp
  · have h : m < t * (n + 1) := by nlinarith
    simp [coeff_X_pow_mul', Nat.not_le.mpr h]

private theorem weighted_difference (c : ℕ → 𝕊) {t d : ℕ} (ht : 0 < t) :
    weighted c t - weighted c (t + d) =
      X ^ t * weighted (fun n => factor (d * (n + 1)) * c (n + 1)) t := by
  calc
    _ = weighted (fun n => factor (d * n) * c n) t := by
      simp only [weighted]
      rw [← (summable_weight c ht).tsum_sub (summable_weight c (by omega))]
      exact tsum_congr fun n => by rw [Nat.add_mul, pow_add, factor]; ring
    _ = _ := by
      simp only [weighted]
      rw [(summable_weight _ ht).tsum_eq_zero_add, ← (summable_weight _ ht).tsum_mul_left]
      simp [factor, Nat.mul_succ, pow_add, mul_assoc, mul_left_comm]

private theorem tail_unique {G : ℕ → 𝕊} {a d : ℕ} (hd : 0 < d)
    (hG : ∀ n, G n = factor (a + d * n) * G (n + 1))
    (hlim : Tendsto G atTop (𝓝 1)) : G 0 = tail a d := by
  have hp (n : ℕ) : G 0 = pochhammer a d n * G n := by
    induction n with
    | zero => simp [pochhammer]
    | succ n ih => rw [factor_succ_pochhammer, mul_assoc, ← hG, ← ih]
  have ht := (hasProd_tail a d hd).tendsto_prod_nat.mul hlim
  exact tendsto_nhds_unique tendsto_const_nhds
    ((by simpa [pochhammer] using ht :
        Tendsto (fun n => pochhammer a d n * G n) atTop (𝓝 (tail a d))).congr
      fun n => (hp n).symm)

private theorem two_series_zero : (2 : 𝕊) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (C (R := 𝔽)) (show (2 : 𝔽) = 0 by decide)

private theorem add_self_series (F : 𝕊) : F + F = 0 := by
  rw [← two_mul, two_series_zero, zero_mul]

private theorem factor_sq (a : ℕ) : factor a ^ 2 = factor (2 * a) := by
  simp only [factor]
  rw [Nat.mul_comm 2 a, pow_mul]
  linear_combination (((X : 𝕊) ^ a) ^ 2 - X ^ a) * two_series_zero

private noncomputable def invP (d n : ℕ) : 𝕊 := reciprocal (pochhammer d d n)

private theorem invP_zero (d : ℕ) : invP d 0 = 1 := by
  have h : constantCoeff (pochhammer d d 0) = 1 := by simp [pochhammer]
  simpa [invP, pochhammer] using mul_reciprocal h

private theorem factor_mul_invP (d n : ℕ) (hd : 0 < d) :
    factor (d * (n + 1)) * invP d (n + 1) = invP d n := by
  have h : d + d * n = d * (n + 1) := by ring
  rw [invP, factor_succ_pochhammer, h, reciprocal_mul (constantCoeff_pochhammer hd d n)
    (constantCoeff_factor (by positivity)), mul_left_comm, mul_reciprocal
    (constantCoeff_factor (by positivity)), mul_one]
  rfl

private theorem tendsto_arithmetic (a d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => a + d * n) atTop atTop :=
  tendsto_atTop_atTop.mpr fun n => ⟨n, fun m hm => by nlinarith⟩

private theorem euler_sum {t d : ℕ} (ht : 0 < t) (hd : 0 < d) :
    weighted (fun n => X ^ (d * n.choose 2) * invP d n) t = tail t d := by
  let c (n : ℕ) : 𝕊 := X ^ (d * n.choose 2) * invP d n
  have ht' (n : ℕ) : 0 < t + d * n := by omega
  have hs (n : ℕ) : factor (d * (n + 1)) * c (n + 1) = X ^ (d * n) * c n := by
    have he : (n + 1).choose 2 = n.choose 2 + n := by
      simp [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    dsimp only [c]
    rw [he, Nat.mul_add d (n.choose 2) n, pow_add]
    calc
      _ = X ^ (d * n.choose 2) * X ^ (d * n) *
          (factor (d * (n + 1)) * invP d (n + 1)) := by ring
      _ = _ := by rw [factor_mul_invP d n hd]; ring
  have hr (a : ℕ) (ha : 0 < a) :
      weighted c a = factor a * weighted c (a + d) := by
    have h := weighted_difference c (d := d) ha
    simp_rw [hs] at h
    have he : weighted (fun n => X ^ (d * n) * c n) a = weighted c (a + d) := by
      simp only [weighted]
      exact tsum_congr fun n => by rw [Nat.add_mul, pow_add, mul_assoc]
    rw [he] at h
    rw [factor]
    linear_combination h + X ^ a * add_self_series (weighted c (a + d))
  have hc : c 0 = 1 := by simp [c, invP_zero]
  have hl := (tendsto_weighted c).comp (tendsto_arithmetic t d hd)
  rw [hc] at hl
  simpa [c] using (tail_unique (G := fun n => weighted c (t + d * n)) hd
    (fun n => by rw [hr _ (ht' n)]; congr 2; ring) hl)

private theorem qbinomial {a t d : ℕ} (ht : 0 < t) (hd : 0 < d) :
    weighted (fun n => pochhammer a d n * invP d n) t * tail t d = tail (t + a) d := by
  let c (n : ℕ) : 𝕊 := pochhammer a d n * invP d n
  have hc : c 0 = 1 := by simp [c, pochhammer, invP_zero]
  have hs (n : ℕ) :
      factor (d * (n + 1)) * c (n + 1) = factor (a + d * n) * c n := by
    simp only [c, factor_succ_pochhammer]
    calc
      _ = (pochhammer a d n * factor (a + d * n)) *
          (factor (d * (n + 1)) * invP d (n + 1)) := by ring
      _ = _ := by rw [factor_mul_invP _ _ hd]; ring
  have hr (u : ℕ) (hu : 0 < u) :
      factor u * weighted c u = factor (u + a) * weighted c (u + d) := by
    have h := weighted_difference c (d := d) hu
    simp_rw [hs] at h
    have hrep :
        weighted (fun n => factor (a + d * n) * c n) u =
          weighted c u - X ^ a * weighted c (u + d) := by
      simp only [weighted]
      have hs := summable_weight c (show 0 < u + d by omega)
      rw [← hs.tsum_mul_left (X ^ a), ← (summable_weight c hu).tsum_sub (hs.mul_left _)]
      exact tsum_congr fun n => by rw [Nat.add_mul, pow_add, factor, pow_add]; ring
    rw [hrep] at h
    simp only [factor, pow_add]
    linear_combination h
  let G (n : ℕ) : 𝕊 := weighted c (t + d * n) * tail (t + d * n) d
  have ht' (n : ℕ) : 0 < t + d * n := by omega
  have htlim : Tendsto (fun n => tail (t + d * n) d) atTop (𝓝 1) := by
    simp_rw [← euler_sum (ht' _) hd]
    have hl := (tendsto_weighted (fun n => X ^ (d * n.choose 2) * invP d n)).comp
      (tendsto_arithmetic t d hd)
    simpa [Function.comp_def, invP_zero] using hl
  have hlim : Tendsto G atTop (𝓝 1) := by
    have hw := (tendsto_weighted c).comp (tendsto_arithmetic t d hd)
    simpa [G, Function.comp_def, hc] using hw.mul htlim
  have step (n : ℕ) : t + d * (n + 1) = t + d * n + d := by ring
  have hG (n : ℕ) : G n = factor (t + a + d * n) * G (n + 1) := by
    simp only [G, step]
    rw [tail_step _ _ hd, ← mul_assoc, mul_comm (weighted c _), hr _ (ht' n)]
    rw [mul_assoc]
    congr 2
    ring
  simpa [G, c] using tail_unique hd hG hlim

private theorem inverse_series {t d : ℕ} (ht : 0 < t) (hd : 0 < d) :
    weighted (invP d) t * tail t d = 1 := by
  have hr (u : ℕ) (hu : 0 < u) :
      factor u * weighted (invP d) u = weighted (invP d) (u + d) := by
    have h := weighted_difference (invP d) (d := d) hu
    simp_rw [factor_mul_invP _ _ hd] at h
    rw [factor]
    linear_combination h
  let G (n : ℕ) : 𝕊 := weighted (invP d) (t + d * n) * tail (t + d * n) d
  have ht' (n : ℕ) : 0 < t + d * n := by omega
  have hG (n : ℕ) : G n = G (n + 1) := by
    simp only [G, Nat.mul_succ, ← Nat.add_assoc]
    rw [tail_step (t + d * n) _ hd, ← mul_assoc, mul_comm (weighted _ _), hr _ (ht' n)]
  have hconst (n : ℕ) : G n = G 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hG n).symm.trans ih
  have htlim : Tendsto (fun n => tail (t + d * n) d) atTop (𝓝 1) := by
    simp_rw [← euler_sum (ht' _) hd]
    have hl := (tendsto_weighted (fun n => X ^ (d * n.choose 2) * invP d n)).comp
      (tendsto_arithmetic t d hd)
    simpa [Function.comp_def, invP_zero] using hl
  have hl : Tendsto G atTop (𝓝 1) := by
    simpa [G, Function.comp_def, invP_zero] using
      ((tendsto_weighted (invP d)).comp (tendsto_arithmetic t d hd)).mul htlim
  simpa [G] using tendsto_nhds_unique (tendsto_const_nhds.congr
    (fun n => (hconst n).symm) : Tendsto G atTop (𝓝 (G 0))) hl

private theorem nonzero_of_const_one {F : 𝕊} (hF : constantCoeff F = 1) :
    F ≠ 0 := by
  intro h
  simp [h] at hF

private theorem reciprocal_map (F : ℤ⟦X⟧) (hF : constantCoeff F = 1) :
    reduceTwo (invOfUnit F 1) = reciprocal (reduceTwo F) := by
  have hm : constantCoeff (reduceTwo F) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply] at hF ⊢
    simp [reduceTwo, coeff_map, hF]
  apply mul_left_cancel₀ (nonzero_of_const_one hm)
  rw [mul_reciprocal hm, ← map_mul, mul_invOfUnit F 1 hF, map_one]

private theorem reduce_euler {d : ℕ} (hd : 0 < d) :
    reduceTwo (𝔣 d) = tail d d := by
  have h := (hasProd_qEulerProduct d (by omega)).map reduceTwo continuous_reduceTwo
  apply h.unique
  simpa [Function.comp_def, reduceTwo, factor, Nat.mul_succ, Nat.add_comm] using
    hasProd_tail d d hd

private theorem tail_split (a d k : ℕ) (hd : 0 < d) [NeZero k] :
    tail a d = ∏ i : Fin k, tail (a + d * i.val) (d * k) := by
  let e := (Equiv.prodComm (Fin k) ℕ).trans (Nat.divModEquiv k).symm
  have hp := e.hasProd_iff.mpr (hasProd_tail a d hd)
  have h := hp.prod_fiberwise (g := fun i : Fin k => tail (a + d * i.val) (d * k))
    (fun i => (hasProd_tail _ _ (Nat.mul_pos hd (Nat.pos_of_ne_zero (NeZero.ne k)))).congr_fun
      fun n => by simp [Function.comp_def, e]; congr 1; ring)
  exact h.unique (hasProd_fintype _)

private theorem tail_euler_split :
    tail 1 1 = tail 1 2 * tail 2 2 := by
  simpa [Fin.prod_univ_two] using tail_split 1 1 2 (by decide)

private theorem tail_sq (a d : ℕ) (hd : 0 < d) :
    tail a d ^ 2 = tail (2 * a) (2 * d) := by
  refine ((hasProd_tail a d hd).pow 2).unique ((hasProd_tail _ _ (by omega)).congr_fun ?_)
  intro k
  rw [factor_sq]
  congr 1
  ring

private theorem pochhammer_sq (a d n : ℕ) :
    pochhammer a d n ^ 2 = pochhammer (2 * a) (2 * d) n := by
  simp only [pochhammer, ← Finset.prod_pow, factor_sq, Nat.mul_add, Nat.mul_assoc]

private theorem invP_four (n : ℕ) : invP 4 n = invP 2 n ^ 2 := by
  have h : pochhammer 2 2 n ^ 2 = pochhammer 4 4 n := pochhammer_sq 2 2 n
  have hc := constantCoeff_pochhammer (a := 2) (by decide) 2 n
  rw [invP, ← h, pow_two, reciprocal_mul hc hc, ← pow_two]
  rfl

private theorem pochhammer_odds_evens (n : ℕ) :
    pochhammer 1 1 (2 * n) = pochhammer 1 2 n * pochhammer 2 2 n := by
  induction n with
  | zero => simp [pochhammer]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, factor_succ_pochhammer,
      factor_succ_pochhammer, ih, factor_succ_pochhammer, factor_succ_pochhammer]
    simp only [one_mul, show 1 + (2 * n + 1) = 2 + 2 * n by omega]
    ring

private theorem tail_mul_invPrefix (a d n : ℕ) (ha : 0 < a) (hd : 0 < d) :
    tail a d * reciprocal (pochhammer a d n) = tail (a + d * n) d := by
  rw [tail_prefix a d n hd, mul_right_comm, mul_reciprocal (constantCoeff_pochhammer ha _ _),
    one_mul]

private theorem weighted_mul (F : 𝕊) (c : ℕ → 𝕊) {t : ℕ} (ht : 0 < t) :
    F * weighted c t = weighted (fun n => F * c n) t := by
  simp only [weighted, ← (summable_weight c ht).tsum_mul_left]
  exact tsum_congr fun n => by ring

private theorem weighted_swap (c f : ℕ → 𝕊) {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) :
    weighted (fun n => c n * weighted f (a + d * n)) b =
      weighted (fun k => f k * weighted c (b + d * k)) a := by
  let F (n k : ℕ) := X ^ (b * n) * c n * (X ^ ((a + d * n) * k) * f k)
  have hrow (n : ℕ) : Summable (F n) :=
    (summable_weight f (show 0 < a + d * n by omega)).mul_left _
  have htrans (n k : ℕ) :
      F n k = (X ^ (a * k) * f k) * (X ^ ((b + d * k) * n) * c n) := by
    simp only [F, Nat.add_mul, pow_add]
    rw [show d * n * k = d * k * n by ring]
    ring
  have hcol (k : ℕ) : Summable (fun n => F n k) := by
    simp_rw [htrans]
    exact (summable_weight c (show 0 < b + d * k by omega)).mul_left _
  have hF : Summable (Function.uncurry F) := by
    convert summable_shifted (fun p : ℕ × ℕ => b * p.1 + (a + d * p.1) * p.2)
      (fun p => c p.1 * f p.2) ?_ using 1
    · funext p
      simp only [Function.uncurry, F, pow_add]
      ac_rfl
    · intro m
      refine ((Set.finite_Iic m).prod (Set.finite_Iic m)).subset ?_
      rintro ⟨n, k⟩ hn
      change b * n + (a + d * n) * k ≤ m at hn
      simp only [Set.mem_prod, Set.mem_Iic]
      have hn' : n ≤ b * n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ b by omega)
      have hk' : k ≤ (a + d * n) * k := by
        simpa using Nat.mul_le_mul_right k (show 1 ≤ a + d * n by omega)
      omega
  simp only [weighted]
  calc
    _ = ∑' n, ∑' k, F n k := tsum_congr fun n => by
      rw [← mul_assoc, ← (summable_weight f (show 0 < a + d * n by omega)).tsum_mul_left]
    _ = ∑' k, ∑' n, F n k := (Summable.tsum_comm' hF hrow hcol).symm
    _ = _ := tsum_congr fun k => by
      simp_rw [htrans]
      rw [(summable_weight c (show 0 < b + d * k by omega)).tsum_mul_left, mul_assoc]

private noncomputable def sigmaNumerator (n : ℕ) : 𝕊 :=
  pochhammer 1 1 n * reciprocal (pochhammer 1 2 (n + 1))

private theorem sigma_sum :
    reduceTwo mockThetaSigma = X * weighted (fun n => X ^ n.choose 2 * sigmaNumerator n) 2 := by
  have hd (n : ℕ) : (n + 1) * (n + 2) / 2 = 1 + 2 * n + n.choose 2 := by
    have he : (n + 2).choose 2 = (n + 1) * (n + 2) / 2 := by
      rw [Nat.choose_two_right, Nat.mul_comm, show n + 2 - 1 = n + 1 by omega]
    have h₁ : (n + 1).choose 2 = n.choose 2 + n := by
      simp [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    have h₂ : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
      simp [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    omega
  have hterm (n : ℕ) :
      reduceTwo (X ^ ((n + 1) * (n + 2) / 2) *
        (∏ k ∈ Finset.range n, (1 + X ^ (k + 1))) *
        invOfUnit (∏ k ∈ Finset.range (n + 1), (1 - X ^ (2 * k + 1))) 1) =
        X ^ ((n + 1) * (n + 2) / 2) * sigmaNumerator n := by
    have hc : constantCoeff (∏ k ∈ Finset.range (n + 1),
        (1 - X ^ (2 * k + 1) : ℤ⟦X⟧)) = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun k _ => by simp [zero_pow (show 2 * k + 1 ≠ 0 by omega)]
    rw [map_mul, map_mul, reciprocal_map _ hc, sigmaNumerator]
    simp only [pochhammer, factor, reduceTwo, map_pow, map_X, map_prod, map_one, map_sub, map_add]
    simp only [one_mul, Nat.add_comm 1]
    have h (i : ℕ) : (1 : 𝕊) + X ^ (i + 1) = 1 - X ^ (i + 1) := by
      linear_combination X ^ (i + 1) * two_series_zero
    simp only [h, mul_assoc]
  ext m
  simp only [reduceTwo, coeff_map, mockThetaSigma, coeff_mk]
  change coeff m (reduceTwo (∑ n ∈ Finset.range (m + 1),
    X ^ ((n + 1) * (n + 2) / 2) * (∏ k ∈ Finset.range n, (1 + X ^ (k + 1))) *
      invOfUnit (∏ k ∈ Finset.range (n + 1), (1 - X ^ (2 * k + 1))) 1)) = _
  rw [map_sum, map_sum]
  simp_rw [hterm]
  have hs := (summable_weight (fun n => X ^ n.choose 2 * sigmaNumerator n)
    (show 0 < 2 by decide)).hasSum.mul_left (X : 𝕊)
  have hs' : HasSum (fun n => X ^ ((n + 1) * (n + 2) / 2) * sigmaNumerator n)
      (X * weighted (fun n => X ^ n.choose 2 * sigmaNumerator n) 2) := hs.congr_fun fun n => by
    rw [hd, pow_add, pow_add, pow_one]
    ring
  symm
  apply ((WithPiTopology.hasSum_iff_hasSum_coeff _).mp hs' m).unique
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  have hlt : m < (n + 1) * (n + 2) / 2 := by
    rw [hd]
    simp only [Finset.mem_range, not_lt] at hn
    omega
  simp [coeff_X_pow_mul', Nat.not_le.mpr hlt]

private noncomputable def sigmaAux (n : ℕ) : 𝕊 :=
  invP 4 n * reciprocal (factor (2 * n + 1))

private theorem sigma_transform :
    reduceTwo mockThetaSigma = X * (tail 4 4 * weighted sigmaAux 2) := by
  let c (n : ℕ) := pochhammer 1 2 n * invP 2 n
  let f (n : ℕ) := X ^ n.choose 2 * invP 1 n
  have hleft (n : ℕ) : tail 1 1 * sigmaAux n = c n * tail (2 + 2 * n) 1 := by
    have h := tail_prefix 1 1 (2 * n + 1) (by decide)
    simp only [factor_succ_pochhammer, pochhammer_odds_evens, one_mul] at h
    rw [show 1 + 2 * n = 2 * n + 1 by omega, show 1 + (2 * n + 1) = 2 + 2 * n by omega] at h
    rw [h, sigmaAux, invP_four]
    dsimp only [c]
    have hi := mul_reciprocal (constantCoeff_pochhammer (a := 2) (by decide) 2 n)
    have hj := mul_reciprocal (constantCoeff_factor (a := 2 * n + 1) (by omega))
    change pochhammer 2 2 n * invP 2 n = 1 at hi
    calc
      _ = (pochhammer 2 2 n * invP 2 n) *
          (factor (2 * n + 1) * reciprocal (factor (2 * n + 1))) *
          (pochhammer 1 2 n * invP 2 n * tail (2 + 2 * n) 1) := by ring
      _ = _ := by rw [hi, hj, one_mul, one_mul]
  have hright (n : ℕ) :
      tail 2 2 * (f n * weighted c (2 + 2 * n)) =
        tail 1 2 * (X ^ n.choose 2 * sigmaNumerator n) := by
    have hb := qbinomial (a := 1) (t := 2 + 2 * n) (d := 2) (by omega) (by decide)
    change weighted c (2 + 2 * n) * tail (2 + 2 * n) 2 =
      tail (2 + 2 * n + 1) 2 at hb
    have h1 := tail_prefix 2 2 n (by decide)
    have h2 := tail_mul_invPrefix 1 2 (n + 1) (by decide) (by decide)
    rw [show 1 + 2 * (n + 1) = 2 + 2 * n + 1 by omega] at h2
    have hi : pochhammer 2 2 n * invP 1 n = pochhammer 1 1 n := by
      have ht : pochhammer 1 1 n ^ 2 = pochhammer 2 2 n := pochhammer_sq 1 1 n
      rw [← ht, pow_two, mul_assoc]
      change pochhammer 1 1 n * (pochhammer 1 1 n * reciprocal (pochhammer 1 1 n)) = _
      rw [mul_reciprocal (constantCoeff_pochhammer (by decide) _ _), mul_one]
    rw [← h2] at hb
    rw [h1, sigmaNumerator]
    dsimp only [f]
    calc
      _ = weighted c (2 + 2 * n) * tail (2 + 2 * n) 2 *
          (pochhammer 2 2 n * invP 1 n) * X ^ n.choose 2 := by ring
      _ = _ := by rw [hb, hi]; ring
  rw [sigma_sum]
  congr 1
  symm
  apply mul_left_cancel₀ (nonzero_of_const_one (constantCoeff_tail (by decide) (by decide)) :
    tail 1 2 ≠ 0)
  calc
    _ = tail 2 2 * (tail 1 1 * weighted sigmaAux 2) := by
      have ht : tail 2 2 ^ 2 = tail 4 4 := tail_sq 2 2 (by decide)
      rw [tail_euler_split, ← ht]
      ring
    _ = tail 2 2 * weighted (fun n => c n * weighted f (2 + 2 * n)) 2 := by
      rw [weighted_mul _ _ (by decide)]
      congr 1
      refine congrArg (fun g => weighted g 2) (funext fun n => (hleft n).trans ?_)
      have he : weighted f (2 + 2 * n) = tail (2 + 2 * n) 1 := by
        simpa [f] using euler_sum (t := 2 + 2 * n) (d := 1) (by omega) (by decide)
      rw [he]
    _ = tail 1 2 * weighted (fun n => X ^ n.choose 2 * sigmaNumerator n) 2 := by
      rw [weighted_swap c f (d := 2) (by decide) (by decide), weighted_mul _ _ (by decide),
        weighted_mul _ _ (by decide)]
      exact congrArg (fun g => weighted g 2) (funext hright)

private noncomputable abbrev expandTwo : 𝕊 →ₐ[𝔽] 𝕊 := expand 2 two_ne_zero

private theorem expandTwo_continuous : Continuous expandTwo := by
  rw [continuous_iff_continuousAt]
  intro F
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  by_cases h : 2 ∣ n
  · simpa [expandTwo, coeff_expand, h] using (WithPiTopology.continuous_coeff 𝔽 (n / 2)).tendsto F
  · simp [expandTwo, coeff_expand, h]

private theorem expandTwo_factor (a : ℕ) : expandTwo (factor a) = factor (2 * a) := by
  simp [expandTwo, factor, pow_mul]

private theorem expandTwo_tail (a d : ℕ) (hd : 0 < d) :
    expandTwo (tail a d) = tail (2 * a) (2 * d) := by
  have h := (hasProd_tail a d hd).map expandTwo expandTwo_continuous
  refine h.unique ((hasProd_tail _ _ (by omega)).congr_fun fun n => ?_)
  simp [expandTwo_factor, Nat.mul_add, Nat.mul_assoc]

private theorem expandTwo_invP (d n : ℕ) (hd : 0 < d) :
    expandTwo (invP d n) = invP (2 * d) n := by
  have he : expandTwo (pochhammer d d n) = pochhammer (2 * d) (2 * d) n := by
    simp [pochhammer, expandTwo_factor, Nat.mul_add, Nat.mul_assoc]
  have hc := constantCoeff_pochhammer (show 0 < 2 * d by omega) (2 * d) n
  apply mul_left_cancel₀ (nonzero_of_const_one hc)
  rw [invP, invP, ← he, ← map_mul, mul_reciprocal (constantCoeff_pochhammer hd _ _), map_one,
    he, mul_reciprocal hc]

private theorem reciprocal_factor_expand (a : ℕ) (ha : 0 < a) :
    reciprocal (factor a) = factor a * expandTwo (reciprocal (factor a)) := by
  have hc := constantCoeff_factor (a := a) (by omega)
  apply mul_left_cancel₀ (nonzero_of_const_one hc)
  rw [mul_reciprocal hc, ← mul_assoc, ← pow_two, factor_sq, ← expandTwo_factor, ← map_mul,
    mul_reciprocal hc, map_one]

private noncomputable def oddAux (n : ℕ) : 𝕊 :=
  invP 2 n * reciprocal (factor (2 * n + 1))

set_option maxHeartbeats 1000000 in
-- Comparing coefficients requires normalizing two nested products of power series.
private theorem same_odd_coeff (m : ℕ) :
    coeff (2 * m + 1) (reduceTwo mockThetaSigma) =
      coeff m (tail 2 2 * weighted oddAux 1) := by
  rw [sigma_transform]
  let a (k : ℕ) := tail 2 2 * (X ^ (1 * k) * oddAux k)
  let b (k : ℕ) := X * tail 4 4 * (X ^ (2 * k) * sigmaAux k)
  have hb : HasSum b (X * (tail 4 4 * weighted sigmaAux 2)) := by
    rw [← mul_assoc, weighted]
    exact HasSum.mul_left (X * tail 4 4) (summable_weight sigmaAux (by decide : 0 < 2)).hasSum
  have ha : HasSum a (tail 2 2 * weighted oddAux 1) := by
    rw [weighted]
    exact HasSum.mul_left (tail 2 2) (summable_weight oddAux (by decide : 0 < 1)).hasSum
  refine ((WithPiTopology.hasSum_iff_hasSum_coeff _).mp hb (2 * m + 1)).unique
    (((WithPiTopology.hasSum_iff_hasSum_coeff _).mp ha m).congr_fun fun k => ?_)
  have he (F : 𝕊) : coeff (2 * m + 1) (X * expandTwo F) = coeff m F := by
    rw [show 2 * m + 1 = (2 * m).succ by rfl, coeff_succ_X_mul]
    exact coeff_expand_mul 2 two_ne_zero F m
  have hf (F : 𝕊) : coeff (2 * m + 1) (expandTwo F) = 0 :=
    coeff_expand_of_not_dvd _ _ _ (by omega)
  have h (k : ℕ) :
      b k = X * expandTwo (a k) - expandTwo (X ^ (k + 1) * a k) := by
    have ht : expandTwo (tail 2 2) = tail 4 4 := expandTwo_tail 2 2 (by decide)
    have hi : expandTwo (invP 2 k) = invP 4 k := expandTwo_invP 2 k (by decide)
    have hx (e : ℕ) : expandTwo ((X : 𝕊) ^ e) = X ^ (2 * e) := by
      simp only [map_pow, expandTwo, expand_X, pow_mul]
    calc
      b k = (X * expandTwo (a k)) * factor (2 * k + 1) := by
        dsimp only [a, b, sigmaAux, oddAux, one_mul]
        simp only [map_mul, hx, ht, hi]
        conv_lhs => rw [reciprocal_factor_expand (2 * k + 1) (by omega)]
        ring
      _ = _ := by
        simp only [factor, map_mul, hx]
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_add, pow_one]
        ring
  rw [h, map_sub, he, hf, sub_zero]

private theorem geometric_reciprocal {a : ℕ} (ha : 0 < a) :
    reciprocal (factor a) = weighted (fun _ => 1) a := by
  have hc := constantCoeff_factor (a := a) (by omega)
  apply mul_left_cancel₀ (nonzero_of_const_one hc)
  rw [mul_reciprocal hc]
  have hs := summable_weight (fun _ => (1 : 𝕊)) ha
  have hh : weighted (fun _ => 1) a = 1 + X ^ a * weighted (fun _ => 1) a := by
    unfold weighted
    rw [← hs.tsum_mul_left (X ^ a), hs.tsum_eq_zero_add]
    simp only [Nat.mul_zero, pow_zero, one_mul]
    congr 1
    exact tsum_congr fun n => by rw [Nat.mul_succ, pow_add]; ring
  rw [factor, sub_mul, one_mul]
  linear_combination -hh

private theorem oddAux_diagonal :
    tail 1 2 * weighted oddAux 1 = weighted (pochhammer 1 2) 1 := by
  have he : oddAux = fun n => invP 2 n * weighted (fun _ => 1) (1 + 2 * n) := by
    funext n
    rw [oddAux, geometric_reciprocal (by omega), Nat.add_comm 1]
  rw [he, weighted_swap (d := 2) _ _ (by decide) (by decide), weighted_mul _ _ (by decide)]
  refine congrArg (fun g => weighted g 1) (funext fun n => ?_)
  rw [one_mul, tail_prefix 1 2 n (by decide), mul_assoc, mul_comm (tail _ _) (weighted _ _),
    inverse_series (by omega) (by decide), mul_one]

private theorem weighted_poch_step (a d : ℕ) {t : ℕ} (ht : 0 < t) :
    weighted (pochhammer a d) t = 1 + X ^ t * factor a * weighted (pochhammer (a + d) d) t := by
  have hp (n : ℕ) : pochhammer a d (n + 1) = factor a * pochhammer (a + d) d n := by
    simp only [pochhammer, Finset.prod_range_succ', mul_zero, add_zero]
    rw [mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun k _ => by congr 1; ring
  simp only [weighted]
  rw [(summable_weight (pochhammer a d) ht).tsum_eq_zero_add,
    ← (summable_weight (pochhammer (a + d) d) ht).tsum_mul_left]
  simp only [Nat.mul_zero, pow_zero, one_mul, pochhammer, Finset.prod_range_zero]
  congr 1
  apply tsum_congr
  intro n
  change X ^ (t * (n + 1)) * pochhammer a d (n + 1) =
    X ^ t * factor a * (X ^ (t * n) * pochhammer (a + d) d n)
  rw [Nat.mul_succ, pow_add, hp]
  ring

private theorem diagonal_step {t : ℕ} (ht : 0 < t) :
    weighted (pochhammer t 2) t =
      1 + X ^ t - X ^ (3 * t + 2) * weighted (pochhammer (t + 2) 2) (t + 2) := by
  have h := (summable_weight (pochhammer t 2) ht).tsum_eq_zero_add
  have hs := summable_weight (pochhammer t 2) (show 0 < t + 2 by omega)
  have hh : weighted (pochhammer t 2) t =
      1 + X ^ t * weighted (pochhammer t 2) t -
        X ^ (t + t) * weighted (pochhammer t 2) (t + 2) := by
    unfold weighted
    rw [← (summable_weight _ ht).tsum_mul_left, ← hs.tsum_mul_left]
    rw [add_sub_assoc, ← ((summable_weight _ ht).mul_left _).tsum_sub (hs.mul_left _)]
    rw [h]
    simp only [mul_zero, pow_zero, one_mul, pochhammer, Finset.prod_range_zero]
    congr 1
    apply tsum_congr
    intro n
    change X ^ (t * (n + 1)) * pochhammer t 2 (n + 1) =
      X ^ t * (X ^ (t * n) * pochhammer t 2 n) -
        X ^ (t + t) * (X ^ ((t + 2) * n) * pochhammer t 2 n)
    rw [factor_succ_pochhammer, factor, Nat.mul_succ, Nat.add_mul,
      pow_add, pow_add, pow_add, pow_add]
    ring
  rw [weighted_poch_step t 2 (show 0 < t + 2 by omega)] at hh
  have hc := nonzero_of_const_one (constantCoeff_factor (a := t) (by omega))
  apply mul_left_cancel₀ hc
  simp only [factor, show 3 * t = t + (t + t) by ring, pow_add] at hh ⊢
  linear_combination hh

private def degreePlus (n : ℕ) : ℕ := 3 * n * n + 2 * n

private theorem diagonal_sum :
    weighted (pochhammer 1 2) 1 =
      ∑' n : ℕ, X ^ degreePlus n * (1 + X ^ (2 * n + 1)) := by
  let term (n : ℕ) : 𝕊 := X ^ degreePlus n * (1 + X ^ (2 * n + 1))
  let rem (n : ℕ) : 𝕊 := X ^ degreePlus n *
    weighted (pochhammer (2 * n + 1) 2) (2 * n + 1)
  have hstep (n : ℕ) : rem n = term n + rem (n + 1) := by
    dsimp only [rem, term]
    rw [diagonal_step (by omega)]
    have hd : degreePlus (n + 1) = degreePlus n + (3 * (2 * n + 1) + 2) := by
      unfold degreePlus
      ring
    simp only [hd, pow_add, show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega]
    linear_combination -(X : 𝕊) ^ degreePlus n * X ^ (3 * (2 * n + 1)) * X ^ 2 *
      add_self_series (weighted (pochhammer (2 * n + 1 + 2) 2) (2 * n + 1 + 2))
  have hp (n : ℕ) : rem 0 = (∑ k ∈ Finset.range n, term k) + rem n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, add_assoc, ← hstep, ih]
  have hlim : Tendsto rem atTop (𝓝 0) := by
    rw [WithPiTopology.tendsto_iff_coeff_tendsto]
    intro m
    apply tendsto_const_nhds.congr'
    refine eventually_atTop.mpr ⟨m + 1, fun n hn => ?_⟩
    have hd : m < degreePlus n := by unfold degreePlus; nlinarith
    simp [rem, coeff_X_pow_mul', Nat.not_le.mpr hd]
  have hs := (summable_shifted_nat degreePlus (fun n => 1 + X ^ (2 * n + 1))
    (fun n => by unfold degreePlus; nlinarith)).hasSum.tendsto_sum_nat
  have ht : Tendsto (fun n => (∑ k ∈ Finset.range n, term k) + rem n)
      atTop (𝓝 (∑' n, term n)) := by simpa only [add_zero, term] using hs.add hlim
  have he := tendsto_nhds_unique tendsto_const_nhds (ht.congr fun n => (hp n).symm)
  simpa [rem, term, degreePlus] using he

private def thetaDegree (j : ℤ) : ℕ := (3 * j * j + 2 * j).toNat

private theorem theta_exponent (j : ℤ) :
    ramanujanThetaExponent 5 1 j = 3 * j * j + 2 * j := by
  have h := two_mul_ramanujanThetaExponent 5 1 j
  norm_num at h
  linarith only [h]

private theorem thetaDegree_cast (j : ℤ) :
    (thetaDegree j : ℤ) = 3 * j * j + 2 * j := by
  have h := sq_le_ramanujanThetaExponent (a := 5) (b := 1) (by decide) (by decide) j
  rw [theta_exponent] at h
  exact Int.toNat_of_nonneg ((sq_nonneg j).trans h)

private theorem thetaDegree_inj : Function.Injective thetaDegree := by
  intro j k hj
  have h : (thetaDegree j : ℤ) = (thetaDegree k : ℤ) := congrArg Int.ofNat hj
  rw [thetaDegree_cast j, thetaDegree_cast k] at h
  have hzero : (j - k) * (3 * (j + k) + 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hzero with h | h <;> omega

private theorem thetaDegree_pos (n : ℕ) : thetaDegree n = degreePlus n := by
  apply Int.ofNat.inj
  change (thetaDegree (n : ℤ) : ℤ) = (degreePlus n : ℤ)
  rw [thetaDegree_cast]
  simp [degreePlus]

private theorem thetaDegree_neg (n : ℕ) :
    thetaDegree (Int.negSucc n) = degreePlus n + (2 * n + 1) := by
  apply Int.ofNat.inj
  change (thetaDegree (Int.negSucc n) : ℤ) = ((degreePlus n + (2 * n + 1) : ℕ) : ℤ)
  rw [thetaDegree_cast]
  simp only [Int.negSucc_eq, degreePlus, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

private def intSplit : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim Int.ofNat Int.negSucc
  invFun
    | .ofNat n => Sum.inl n
    | .negSucc n => Sum.inr n
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private noncomputable def thetaSeries : ℤ⟦X⟧ :=
  ∑' j : ℤ, X ^ thetaDegree j * C ((-1) ^ thetaDegree j)

private theorem hasSum_thetaSeries :
    HasSum (fun j : ℤ => (X : ℤ⟦X⟧) ^ thetaDegree j * C ((-1) ^ thetaDegree j))
      thetaSeries :=
  (summable_shifted thetaDegree _ fun m => (Set.finite_Iic m).preimage
    thetaDegree_inj.injOn).hasSum

private theorem coeff_thetaSeries (j : ℤ) :
    coeff (thetaDegree j) thetaSeries = (-1) ^ thetaDegree j := by
  have h := (WithPiTopology.hasSum_iff_hasSum_coeff _).mp hasSum_thetaSeries (thetaDegree j)
  refine h.unique ((hasSum_ite_eq j _).congr_fun fun k => ?_)
  rw [mul_comm, coeff_C_mul, coeff_X_pow]
  by_cases hkj : k = j
  · subst k
    simp
  · have hd : thetaDegree k ≠ thetaDegree j := fun h => hkj (thetaDegree_inj h)
    simp [hkj, hd.symm]

private theorem coeff_thetaSeries_off {m : ℕ} (hm : m ∉ Set.range thetaDegree) :
    coeff m thetaSeries = 0 := by
  have h := (WithPiTopology.hasSum_iff_hasSum_coeff _).mp hasSum_thetaSeries m
  refine h.unique (hasSum_zero.congr_fun fun j => ?_)
  rw [mul_comm, coeff_C_mul, coeff_X_pow]
  have he : thetaDegree j ≠ m := fun h => hm ⟨j, h⟩
  simp [he.symm]

private theorem reduce_thetaSeries : reduceTwo thetaSeries = weighted (pochhammer 1 2) 1 := by
  have h := hasSum_thetaSeries.map reduceTwo.toAddMonoidHom continuous_reduceTwo
  have h' : HasSum (fun j : ℤ => (X : 𝕊) ^ thetaDegree j) (reduceTwo thetaSeries) := by
    have hsign : (-1 : 𝔽) = 1 := by decide
    have hneg : (-1 : 𝕊) = 1 := by linear_combination -two_series_zero
    simpa [Function.comp_def, reduceTwo, map_C, map_pow, map_mul, map_X, hsign, hneg] using h
  rw [diagonal_sum]
  have hs₁ := summable_shifted_nat degreePlus (fun _ => 1)
    (fun n => by unfold degreePlus; nlinarith)
  have hs₂ := summable_shifted_nat (fun n => degreePlus n + (2 * n + 1)) (fun _ => 1)
    (fun n => by unfold degreePlus; nlinarith)
  have he := HasSum.sum (f := fun j : ℕ ⊕ ℕ => (X : 𝕊) ^ thetaDegree (intSplit j))
    (by simpa [Function.comp_def, intSplit, thetaDegree_pos] using hs₁.hasSum)
    (by simpa [Function.comp_def, intSplit, thetaDegree_neg] using hs₂.hasSum)
  rw [h'.unique (intSplit.hasSum_iff.mp he)]
  simp only [mul_one] at hs₁ hs₂ ⊢
  rw [← hs₁.tsum_add hs₂]
  exact tsum_congr fun n => by rw [pow_add, mul_add, mul_one]

private theorem thetaSeries_sum {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ => ((coeff m thetaSeries : ℤ) : ℂ) * q ^ m)
      (ramanujanThetaRaw ((-q) ^ 5) (-q)) := by
  let f (j : ℤ) : ℂ := (-1) ^ thetaDegree j * q ^ thetaDegree j
  have hterm (j : ℤ) : f j = ramanujanThetaTerm ((-q) ^ 5) (-q) j := by
    have h₁ : 0 ≤ j * (j + 1) / 2 := by
      apply Int.ediv_nonneg _ (by decide)
      by_cases hj : 0 ≤ j
      · exact mul_nonneg hj (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have h₂ : 0 ≤ j * (j - 1) / 2 := by
      apply Int.ediv_nonneg _ (by decide)
      by_cases hj : 1 ≤ j
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hd : 5 * (j * (j + 1) / 2).toNat + (j * (j - 1) / 2).toNat = thetaDegree j := by
      apply Int.ofNat.inj
      change ((5 * (j * (j + 1) / 2).toNat + (j * (j - 1) / 2).toNat : ℕ) : ℤ) =
        (thetaDegree j : ℤ)
      push_cast
      rw [Int.toNat_of_nonneg h₁, Int.toNat_of_nonneg h₂, thetaDegree_cast, ← theta_exponent]
      simp [ramanujanThetaExponent]
    simp only [ramanujanThetaTerm, ← pow_mul, ← pow_add, hd]
    rw [neg_eq_neg_one_mul q, mul_pow]
  have hgeom := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hs : Summable f := by
    refine Summable.of_norm_bounded (hgeom.comp_injective thetaDegree_inj) fun j => ?_
    simp [f, norm_pow]
  refine (thetaDegree_inj.hasSum_iff ?_).mp ?_
  · exact fun m hm => by rw [coeff_thetaSeries_off hm, Int.cast_zero, zero_mul]
  · have hf : ∑' j, f j = ramanujanThetaRaw ((-q) ^ 5) (-q) := tsum_congr hterm
    rw [← hf]
    refine hs.hasSum.congr_fun fun j => ?_
    simp [f, coeff_thetaSeries]

open QPochhammer in
private theorem theta_evaluation {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanThetaRaw ((-q) ^ 5) (-q) * (eulerFunction (q ^ 2) * eulerFunction (q ^ 3)) =
      eulerFunction q * eulerFunction (q ^ 6) ^ 2 := by
  have ht := ramanujanTheta_one_five (q := -q) (by simpa using hq)
  have hp (n : ℕ) (hn : n ≠ 0) : ‖q ^ n‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hn
  have he₁ := (ramanujanTheta_eta_quotients hq).2.2.2.2.2.2
  have he₃ := (ramanujanTheta_eta_quotients (hp 3 (by decide))).2.1
  have hneg : -(-q) ^ 3 = q ^ 3 := by ring
  rw [hneg, neg_sq, neg_neg] at ht
  rw [qPochhammerInfRaw_eq_eulerFunction (hp 2 (by decide)),
    qPochhammerInfRaw_eq_eulerFunction hq] at he₁
  have hq₃₂ : (q ^ 3) ^ 2 = q ^ 6 := by rw [← pow_mul]
  rw [hq₃₂, qPochhammerInfRaw_eq_eulerFunction (hp 3 (by decide)),
    qPochhammerInfRaw_eq_eulerFunction (hp 6 (by decide))] at he₃
  rw [ramanujanThetaRaw_symm, ht, ← he₁, ← he₃]
  ring

private theorem euler_coeff_sum (k : ℕ) (hk : k ≠ 0) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ => ((coeff m (𝔣 k) : ℤ) : ℂ) * q ^ m) (eulerFunction (q ^ k)) := by
  have hp : ‖q ^ k‖ < 1 := by
    simpa only [norm_pow] using pow_lt_one₀ (norm_nonneg q) hq hk
  rw [qEulerProduct_eq_expand k hk]
  have inj : Function.Injective (k * ·) := mul_right_injective₀ hk
  refine (inj.hasSum_iff ?_).mp ((hasSum_eulerFunction_pentagonalSeries hp).congr_fun ?_)
  · intro m hm
    have hk' : ¬ k ∣ m := fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩
    simp [coeff_expand_of_not_dvd _ _ _ hk']
  · intro m
    simp only [Function.comp_apply, coeff_expand_mul, pow_mul]
    by_cases h : m ∈ Set.range pentagonal
    · obtain ⟨j, rfl⟩ := h
      simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    · simp [coeff_pentagonalSeries_eq_zero _ h]

private theorem thetaSeries_euler :
    thetaSeries * (𝔣 2 * 𝔣 3) = 𝔣 1 * 𝔣 6 ^ 2 := by
  let ι := Int.castRingHom ℂ
  let q (τ : UpperHalfPlane) := Function.Periodic.qParam 1 (τ : ℂ)
  have hq (τ : UpperHalfPlane) : ‖q τ‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have e (k : ℕ) (hk : k ≠ 0) (τ : UpperHalfPlane) :
      HasSum (fun n : ℕ => coeff n (map ι (𝔣 k)) * q τ ^ n) (eulerFunction (q τ ^ k)) := by
    simpa only [coeff_map, ι, Int.coe_castRingHom] using euler_coeff_sum k hk (hq τ)
  have th (τ : UpperHalfPlane) :
      HasSum (fun n : ℕ => coeff n (map ι thetaSeries) * q τ ^ n)
        (ramanujanThetaRaw ((-q τ) ^ 5) (-q τ)) := by
    simpa only [coeff_map, ι, Int.coe_castRingHom] using thetaSeries_sum (hq τ)
  let mult := ModularCurve.hasSum_qParam_mul 1 one_pos
  have lhs := mult _ _ _ _ th (mult _ _ _ _ (e 2 two_ne_zero) (e 3 (by decide)))
  have rhs := mult _ _ _ _ (e 1 one_ne_zero) (mult _ _ _ _ (e 6 (by decide)) (e 6 (by decide)))
  let D := thetaSeries * (𝔣 2 * 𝔣 3) - 𝔣 1 * 𝔣 6 ^ 2
  have zero_sum (τ : UpperHalfPlane) :
      HasSum (fun n : ℕ => ((coeff n D : ℤ) : ℂ) • q τ ^ n) (0 : ℂ) := by
    have hd := (lhs τ).sub (rhs τ)
    rw [pow_one, ← pow_two (eulerFunction (q τ ^ 6)), theta_evaluation (hq τ), sub_self] at hd
    simpa only [D, pow_two, smul_eq_mul, map_sub, Int.cast_sub, sub_mul, ← map_mul, coeff_map,
      ι, Int.coe_castRingHom] using hd
  apply sub_eq_zero.mp
  ext n
  have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (0 : UpperHalfPlane → ℂ)) 0 := by
    have hz : UpperHalfPlane.cuspFunction 1 (0 : UpperHalfPlane → ℂ) = 0 := by
      simp [UpperHalfPlane.cuspFunction, Pi.zero_comp, Function.Periodic.cuspFunction_zero]
    rw [hz, Pi.zero_def]
    exact analyticAt_const
  have h := UpperHalfPlane.qExpansion_coeff_unique (0 : C(UpperHalfPlane, ℂ)) one_pos han
    zero_sum n
  have hz : ((coeff n D : ℤ) : ℂ) = 0 := by
    simpa only [ContinuousMap.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero] using h
  simpa only [map_zero] using (Int.cast_eq_zero.mp hz)

private noncomputable def triThree : ℤ⟦X⟧ := expand 3 (by decide) triangularThetaSeries

private theorem triThree_mul : triThree * 𝔣 3 = 𝔣 6 ^ 2 := by
  have h := congrArg (expand 3 (by decide) : ℤ⟦X⟧ →ₐ[ℤ] ℤ⟦X⟧)
    triangularThetaSeries_mul_pentagonal
  simp only [map_mul, map_pow, ← qEulerProduct_eq_expand 3 (by decide),
    ← qEulerProduct_eq_expand 2 two_ne_zero] at h
  rw [expand_qEulerProduct 3 2 (by decide) two_ne_zero] at h
  exact h

private theorem oddAux_eq :
    weighted oddAux 1 = reduceTwo triThree := by
  have h := congrArg reduceTwo thetaSeries_euler
  simp only [map_mul, map_pow, reduce_thetaSeries, reduce_euler (d := 1) (by decide),
    reduce_euler (d := 2) (by decide), ← oddAux_diagonal, tail_euler_split] at h
  have htri := congrArg reduceTwo triThree_mul
  simp only [map_mul, map_pow] at htri
  rw [← htri] at h
  have h' : (tail 1 2 * tail 2 2 * reduceTwo (𝔣 3)) * weighted oddAux 1 =
      (tail 1 2 * tail 2 2 * reduceTwo (𝔣 3)) * reduceTwo triThree := by
    calc
      _ = (tail 1 2 * weighted oddAux 1) * (tail 2 2 * reduceTwo (𝔣 3)) := by ring
      _ = _ := by rw [h]; ring
  apply mul_left_cancel₀ _ h'
  apply nonzero_of_const_one
  rw [map_mul, map_mul, constantCoeff_tail (by decide) (by decide),
    constantCoeff_tail (by decide) (by decide), one_mul, one_mul]
  rw [reduce_euler (by decide)]
  exact constantCoeff_tail (by decide) (by decide)

private theorem sigma_base (m : ℕ) :
    coeff (2 * m + 1) (reduceTwo mockThetaSigma) = coeff m (reduceTwo (𝔣 2 * triThree)) := by
  rw [same_odd_coeff, oddAux_eq, reduceTwo.map_mul, reduce_euler (by decide)]

private theorem sigma_norm_dvd (p : ℕ) [Fact p.Prime]
    (hleg : legendreSym p (-2) = -1) (x y : ℤ) (h : (p : ℤ) ∣ 2 * x ^ 2 + y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have hz : (2 : ZMod p) * (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 = 0 := by
    rcases h with ⟨k, hk⟩
    have hh := congrArg (fun z : ℤ => (z : ZMod p)) hk
    push_cast at hh
    simpa using hh
  have hx : (x : ZMod p) = 0 := by
    by_contra hx
    apply (legendreSym.eq_neg_one_iff p).mp hleg
    refine ⟨(y : ZMod p) / (x : ZMod p), ?_⟩
    push_cast
    field_simp
    linear_combination -hz
  have hy : (y : ZMod p) = 0 := by
    simpa [hx, pow_two, mul_eq_zero] using hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

private def triangularIndex (n : ℕ) : ℕ := n * (n + 1) / 2

private theorem triangularIndex_choose (n : ℕ) : triangularIndex n = (n + 1).choose 2 := by
  simp [triangularIndex, Nat.choose_two_right, Nat.mul_comm]

private theorem triangularIndex_inj : Function.Injective triangularIndex :=
  (strictMono_nat_of_lt_succ fun n => by
    have hstep : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
      simp [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    simp only [triangularIndex_choose, hstep]
    omega).injective

private theorem le_triangularIndex (n : ℕ) : n ≤ triangularIndex n := by
  induction n with
  | zero => norm_num [triangularIndex]
  | succ n ih =>
    have h : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
      simp [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    rw [triangularIndex_choose, h, ← triangularIndex_choose]
    omega

open scoped Classical in
private theorem coeff_eulerTwo (m : ℕ) :
    coeff m (reduceTwo (𝔣 2)) = if ∃ j : ℤ, 2 * pentagonal j = m then 1 else 0 := by
  rw [qEulerProduct_eq_expand 2 (by decide), reduceTwo, coeff_map]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    have hneg : (-1 : 𝔽) = 1 := by decide
    rw [coeff_expand_mul, coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    simp only [Int.coe_castRingHom, Int.cast_pow, Int.cast_neg, Int.cast_one, hneg, one_pow]
  · rw [coeff_expand]
    by_cases hd : 2 ∣ m
    · rw [ite_eq_left hd, coeff_pentagonalSeries_eq_zero]
      · exact map_zero _
      · rintro ⟨j, hj⟩
        exact h ⟨j, by rw [hj, Nat.mul_div_cancel' hd]⟩
    · rw [ite_eq_right hd, map_zero]

open scoped Classical in
private theorem coeff_psiThree (m : ℕ) :
    coeff m (reduceTwo triThree) = if ∃ j : ℕ, 3 * triangularIndex j = m then 1 else 0 := by
  rw [reduceTwo, coeff_map, triThree, coeff_expand]
  by_cases h : 3 ∣ m
  · rw [ite_eq_left h, coeff_triangularThetaSeries]
    have he : (m / 3 ∈ (Finset.range (m / 3 + 1)).image triangularIndex) ↔
        ∃ j : ℕ, 3 * triangularIndex j = m := by
      constructor
      · intro hm
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
        exact ⟨j, by rw [hj, Nat.mul_div_cancel' h]⟩
      · rintro ⟨j, hj⟩
        have hj' : triangularIndex j = m / 3 := by omega
        exact Finset.mem_image.mpr
          ⟨j, Finset.mem_range.mpr (by have := le_triangularIndex j; omega), hj'⟩
    change Int.castRingHom 𝔽 (if m / 3 ∈ (Finset.range (m / 3 + 1)).image triangularIndex
      then 1 else 0) = _
    rw [if_congr he rfl rfl]
    split_ifs <;> simp
  · have hn : ¬ ∃ j : ℕ, 3 * triangularIndex j = m := by
      rintro ⟨j, rfl⟩
      exact h (dvd_mul_right _ _)
    simp [h, hn]

private def representation (M : ℤ) :=
  {xy : ℤ × ℤ // xy.1 % 6 = 5 ∧ xy.2 % 6 = 3 ∧ 0 < xy.2 ∧ 2 * xy.1 ^ 2 + xy.2 ^ 2 = M}

private theorem triangular_twice (y : ℕ) : 2 * triangularIndex y = y * (y + 1) := by
  rw [triangularIndex]
  exact Nat.mul_div_cancel' (by
    rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _)

private theorem norm_coordinates (x : ℤ) (y : ℕ) :
    2 * (6 * x - 1) ^ 2 + (6 * (y : ℤ) + 3) ^ 2 =
      24 * ((2 * pentagonal x + 3 * triangularIndex y : ℕ) : ℤ) + 11 := by
  have hx := two_mul_natCast_pentagonal x
  have hy : 2 * (triangularIndex y : ℤ) = (y : ℤ) * ((y : ℤ) + 1) := by
    exact_mod_cast triangular_twice y
  push_cast
  nlinarith only [hx, hy]


open scoped Classical in
private noncomputable def supportedPairs (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.antidiagonal m).filter fun uv =>
    (∃ j : ℤ, 2 * pentagonal j = uv.1) ∧ (∃ k : ℕ, 3 * triangularIndex k = uv.2)

open scoped Classical in
private noncomputable def supportedEquiv (m : ℕ) :
    ↥(supportedPairs m) ≃ representation (24 * (m : ℤ) + 11) := by
  let J (uv : ↥(supportedPairs m)) := (Finset.mem_filter.mp uv.property).2
  let x (uv : ↥(supportedPairs m)) : ℤ := (J uv).1.choose
  let y (uv : ↥(supportedPairs m)) : ℕ := (J uv).2.choose
  have hx (uv : ↥(supportedPairs m)) : 2 * pentagonal (x uv) = uv.val.1 := (J uv).1.choose_spec
  have hy (uv : ↥(supportedPairs m)) : 3 * triangularIndex (y uv) = uv.val.2 :=
    (J uv).2.choose_spec
  have hm (uv : ↥(supportedPairs m)) : uv.val.1 + uv.val.2 = m :=
    Finset.mem_antidiagonal.mp (Finset.mem_filter.mp uv.property).1
  let f (uv : ↥(supportedPairs m)) : representation (24 * (m : ℤ) + 11) :=
    ⟨(6 * x uv - 1, 6 * (y uv : ℤ) + 3), by
      refine ⟨by omega, by omega, by omega, ?_⟩
      dsimp only
      rw [norm_coordinates, hx, hy, hm]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro uv ab he
    have h := congrArg Subtype.val he
    change (6 * x uv - 1, 6 * (y uv : ℤ) + 3) = (6 * x ab - 1, 6 * (y ab : ℤ) + 3) at h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have h₁' : x uv = x ab := by omega
    have h₂' : y uv = y ab := by omega
    apply Subtype.ext
    apply Prod.ext
    · rw [← hx, ← hx, h₁']
    · rw [← hy, ← hy, h₂']
  · rintro ⟨⟨a, b⟩, ha, hb, hbpos, hab⟩
    let i : ℤ := (a + 1) / 6
    let j : ℕ := (b / 6).toNat
    have hi : a = 6 * i - 1 := by dsimp [i]; omega
    have hj : b = 6 * (j : ℤ) + 3 := by dsimp [j]; omega
    have hsum : 2 * pentagonal i + 3 * triangularIndex j = m := by
      have hn := norm_coordinates i j
      rw [← hi, ← hj] at hn
      change 2 * a ^ 2 + b ^ 2 = 24 * (m : ℤ) + 11 at hab
      exact_mod_cast (show ((2 * pentagonal i + 3 * triangularIndex j : ℕ) : ℤ) = (m : ℤ)
        by omega)
    let uv : ↥(supportedPairs m) :=
      ⟨(2 * pentagonal i, 3 * triangularIndex j), Finset.mem_filter.mpr
        ⟨Finset.mem_antidiagonal.mpr hsum, ⟨i, rfl⟩, ⟨j, rfl⟩⟩⟩
    have hix : x uv = i := by
      apply pentagonal_injective
      have h := hx uv
      change 2 * pentagonal (x uv) = 2 * pentagonal i at h
      omega
    have hjy : y uv = j := by
      apply triangularIndex_inj
      have h := hy uv
      change 3 * triangularIndex (y uv) = 3 * triangularIndex j at h
      omega
    refine ⟨uv, Subtype.ext ?_⟩
    change (6 * x uv - 1, 6 * (y uv : ℤ) + 3) = (a, b)
    rw [hix, hjy, ← hi, ← hj]

open scoped Classical in
private theorem eulerPsi_card (m : ℕ) :
    coeff m (reduceTwo (𝔣 2 * triThree)) =
      (Nat.card (representation (24 * (m : ℤ) + 11)) : 𝔽) := by
  rw [← Nat.card_congr (supportedEquiv m), Nat.card_eq_fintype_card, Fintype.card_coe,
    map_mul, coeff_mul]
  simp only [coeff_eulerTwo, coeff_psiThree]
  rw [supportedPairs, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp_all

private theorem prime_mod_six (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (p : ℤ) % 6 = 1 ∨ (p : ℤ) % 6 = 5 := by
  have hprime : p.Prime := Fact.out
  have hodd := hprime.eq_two_or_odd
  have hthree : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hprime).mp h with h | h <;> omega
  have hp2 : p % 2 = 1 := hodd.resolve_left (by omega)
  have hp3 : p % 3 ≠ 0 := fun h => hthree (Nat.dvd_of_mod_eq_zero h)
  omega

private noncomputable def representation_scale (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hleg : legendreSym p (-2) = -1) (M : ℤ) :
    representation M ≃ representation ((p : ℤ) ^ 2 * M) := by
  let P : ℤ := p
  have hP : 0 < P := by dsimp [P]; omega
  have hmod : P % 6 = 1 ∨ P % 6 = 5 := prime_mod_six p hp
  let s : ℤ := if P % 6 = 1 then P else -P
  have hsmod : s % 6 = 1 := by
    dsimp [s]
    rcases hmod with h | h
    · simp [h]
    · have hne : ¬ 6 ∣ P := by omega
      simp [h, Int.neg_emod, hne]
  have hssq : s ^ 2 = P ^ 2 := by
    dsimp [s]
    split_ifs <;> ring
  have hs : s ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hssq
    nlinarith
  have hy_mod (b : ℤ) : (P * b) % 6 = 3 ↔ b % 6 = 3 := by
    rw [Int.mul_emod]
    rcases hmod with h | h
    · rw [h, one_mul, Int.emod_emod]
    · rw [h]
      have hb := Int.emod_nonneg b (by decide : (6 : ℤ) ≠ 0)
      have hb' := Int.emod_lt_of_pos b (by decide : (0 : ℤ) < 6)
      omega
  let f (z : representation M) : representation (P ^ 2 * M) :=
    ⟨(s * z.val.1, P * z.val.2), by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := z.property
      simp only
      refine ⟨by rw [Int.mul_emod, hsmod, h₁]; decide,
        (hy_mod z.val.2).2 h₂, mul_pos hP h₃, ?_⟩
      rw [mul_pow, mul_pow, hssq]
      linear_combination P ^ 2 * h₄⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro u v huv
    have h : (s * u.val.1, P * u.val.2) = (s * v.val.1, P * v.val.2) :=
      congrArg Subtype.val huv
    exact Subtype.ext (Prod.ext (mul_left_cancel₀ hs (Prod.mk.inj h).1)
      (mul_left_cancel₀ hP.ne' (Prod.mk.inj h).2))
  · rintro ⟨⟨a, b⟩, ha, hb, hbpos, hab⟩
    have hd : P ∣ 2 * a ^ 2 + b ^ 2 := ⟨P * M, by rw [hab]; ring⟩
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := sigma_norm_dvd p hleg a b hd
    let w := if P % 6 = 1 then u else -u
    have hw : a = s * w := by
      rw [hu]
      dsimp [s, w]
      split_ifs <;> ring
    have hwm : w % 6 = 5 := by
      rw [hw, Int.mul_emod, hsmod, one_mul, Int.emod_emod] at ha
      exact ha
    have hvpos : 0 < v := by
      rw [hv] at hbpos
      exact pos_of_mul_pos_right hbpos hP.le
    have hvm : v % 6 = 3 := (hy_mod v).mp (hv ▸ hb)
    have he : 2 * w ^ 2 + v ^ 2 = M := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hP.ne')
      rw [hw, hv, mul_pow, hssq, mul_pow] at hab
      linear_combination hab
    exact ⟨⟨(w, v), hwm, hvm, hvpos, he⟩, Subtype.ext (Prod.ext hw.symm hv.symm)⟩

private theorem representation_card_pow (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hleg : legendreSym p (-2) = -1) (α : ℕ) (M : ℤ) :
    Nat.card (representation ((p : ℤ) ^ (2 * α) * M)) =
      Nat.card (representation M) := by
  induction α with
  | zero => simp
  | succ α ih =>
    rw [Nat.mul_succ, pow_add, mul_comm ((p : ℤ) ^ (2 * α)), mul_assoc, ← ih]
    exact (Nat.card_congr (representation_scale p hp hleg _)).symm

private theorem representation_no_row (p j : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hleg : legendreSym p (-2) = -1) (hj : 1 ≤ j) (hj' : j ≤ p - 1) (M : ℤ) :
    Nat.card (representation ((p : ℤ) * ((p : ℤ) * M + 24 * (j : ℤ)))) = 0 := by
  have hprime : p.Prime := Fact.out
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have hnot : ¬ p ∣ 24 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 24) h
    exact (show ∀ r : Fin 25, 5 ≤ r.val → r.val.Prime → ¬ r.val ∣ 24 by decide)
      ⟨p, by omega⟩ hp hprime h
  have instLocalAuto1 : IsEmpty (representation ((p : ℤ) * ((p : ℤ) * M + 24 * (j : ℤ)))) := by
    constructor
    rintro ⟨⟨a, b⟩, _, _, _, hab⟩
    have hd : (p : ℤ) ∣ 2 * a ^ 2 + b ^ 2 := ⟨_, hab⟩
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := sigma_norm_dvd p hleg a b hd
    rw [hu, hv, mul_pow, mul_pow] at hab
    have he : (p : ℤ) * (2 * u ^ 2 + v ^ 2) = (p : ℤ) * M + 24 * (j : ℤ) := by
      apply mul_left_cancel₀ hp0
      linear_combination hab
    have hdj : p ∣ 24 * j := by
      have hi : (p : ℤ) ∣ 24 * (j : ℤ) :=
        ⟨2 * u ^ 2 + v ^ 2 - M, by linear_combination -he⟩
      exact_mod_cast hi
    have hdiv := (hprime.dvd_mul.mp hdj).resolve_left hnot
    have := Nat.le_of_dvd (by omega : 0 < j) hdiv
    omega
  exact Nat.card_of_isEmpty

private theorem prime_power_mod (p α : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    p ^ (2 * α) % 24 = 1 := by
  have hm := prime_mod_six p hp
  have h : ∀ r : Fin 24, (r.val % 6 = 1 ∨ r.val % 6 = 5) → r.val ^ 2 % 24 = 1 := by
    decide
  have hs : p ^ 2 % 24 = 1 := by
    rw [Nat.pow_mod]
    apply h ⟨p % 24, Nat.mod_lt p (by decide)⟩
    change p % 24 % 6 = 1 ∨ p % 24 % 6 = 5
    omega
  rw [pow_mul, Nat.pow_mod, hs, one_pow]
  decide

private theorem index_identity {s : ℕ} (hs : s % 24 = 1) (n t : ℕ) :
    let m := s * n + t + 11 * (s / 24)
    2 * s * n + 2 * t + (11 * s + 1) / 12 = 2 * m + 1 ∧
      (24 * (m : ℤ) + 11) = (s : ℤ) * (24 * (n : ℤ) + 11) + 24 * (t : ℤ) := by
  have h : s = 24 * (s / 24) + 1 := by omega
  dsimp only
  constructor
  · have hd : (11 * s + 1) / 12 = 22 * (s / 24) + 1 := by omega
    rw [hd]
    ring
  · have hi : (s : ℤ) = 24 * ((s / 24 : ℕ) : ℤ) + 1 := by exact_mod_cast h
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination -11 * hi

/-- **Congruences modulo 2 for the mock theta function $\sigma$.** Write
$\sigma(q) = \sum_{n \ge 0} P_\sigma(n) q^n$ for the sixth-order mock theta function $\sigma$ and
let $f_k = \prod_{m \ge 1} (1 - q^{km})$. Let $p \ge 5$ be a prime with Legendre symbol
$\left(\frac{-2}{p}\right) = -1$ and let $\alpha \ge 0$ be an integer. Then, coefficientwise,
$$
f_3 \sum_{n \ge 0} P_\sigma\Bigl(2 p^{2\alpha} n + \frac{11 p^{2\alpha} + 1}{12}\Bigr) q^n
\equiv f_2 f_6^2 \pmod 2,
$$
and for all integers $n \ge 0$ and all integers $j$ with $1 \le j \le p - 1$,
$$
P_\sigma\Bigl(2 p^{2\alpha+2} n + 2 p^{2\alpha+1} j + \frac{11 p^{2\alpha+2} + 1}{12}\Bigr)
\equiv 0 \pmod 2.
$$

Since $f_2 f_6^2 / f_3 = f_2 \psi(q^3)$ with $\psi(q) = \sum_{n \ge 0} q^{n(n+1)/2}$, the first
congruence says that the series of $P_\sigma(2 p^{2\alpha} n + (11 p^{2\alpha} + 1)/12)$ is
congruent to $f_2 \psi(q^3)$ modulo $2$. The division by $12$ is exact since
$p^2 \equiv 1 \pmod{24}$.

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Theorem 6 (`integers-2025-A72-thm-6`). -/
public theorem mockThetaSigma_congruences_mod_two (p α : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hleg : legendreSym p (-2) = -1) :
    (∀ i, coeff i (𝔣 3 * PowerSeries.mk (fun n =>
        coeff (2 * p ^ (2 * α) * n + (11 * p ^ (2 * α) + 1) / 12) mockThetaSigma)) ≡
      coeff i (𝔣 2 * 𝔣 6 ^ 2) [ZMOD 2]) ∧
    ∀ j n, 1 ≤ j → j ≤ p - 1 →
      coeff (2 * p ^ (2 * α + 2) * n + 2 * p ^ (2 * α + 1) * j +
        (11 * p ^ (2 * α + 2) + 1) / 12) mockThetaSigma ≡ 0 [ZMOD 2]
    := by
  have main (n : ℕ) : coeff
      (2 * p ^ (2 * α) * n + (11 * p ^ (2 * α) + 1) / 12) (reduceTwo mockThetaSigma) =
      coeff n (reduceTwo (𝔣 2 * triThree)) := by
    let s := p ^ (2 * α)
    let m := s * n + 11 * (s / 24)
    have h := index_identity (prime_power_mod p α hp) n 0
    simp only [add_zero, Nat.cast_zero, mul_zero] at h
    change 2 * s * n + (11 * s + 1) / 12 = 2 * m + 1 ∧
      24 * (m : ℤ) + 11 = (s : ℤ) * (24 * (n : ℤ) + 11) at h
    rw [h.1, sigma_base, eulerPsi_card, eulerPsi_card, h.2]
    simp only [s, Nat.cast_pow, representation_card_pow p hp hleg]
  constructor
  · intro i
    let S : ℤ⟦X⟧ := PowerSeries.mk fun n =>
      coeff (2 * p ^ (2 * α) * n + (11 * p ^ (2 * α) + 1) / 12) mockThetaSigma
    have hS : reduceTwo S = reduceTwo (𝔣 2 * triThree) := by
      ext n
      simpa only [S, reduceTwo, coeff_map, coeff_mk] using main n
    have he : reduceTwo (𝔣 3 * S) = reduceTwo (𝔣 2 * 𝔣 6 ^ 2) := by
      rw [map_mul, hS, ← map_mul, mul_left_comm, mul_comm (𝔣 3), triThree_mul]
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
    simpa only [S, reduceTwo, coeff_map, Int.coe_castRingHom] using congrArg (coeff i) he
  · intro j n hj hj'
    let s := p ^ (2 * α + 2)
    let t := p ^ (2 * α + 1) * j
    let m := s * n + t + 11 * (s / 24)
    have hs : s % 24 = 1 := by
      simpa only [s, Nat.mul_succ] using prime_power_mod p (α + 1) hp
    have h := index_identity hs n t
    change 2 * s * n + 2 * t + (11 * s + 1) / 12 = 2 * m + 1 ∧ _ at h
    have hk : 24 * (m : ℤ) + 11 = (p : ℤ) ^ (2 * α) *
        ((p : ℤ) * ((p : ℤ) * (24 * (n : ℤ) + 11) + 24 * (j : ℤ))) := by
      rw [h.2]
      simp only [s, t, Nat.cast_pow, Nat.cast_mul, pow_add, pow_one]
      ring
    have hzero : coeff (2 * s * n + 2 * t + (11 * s + 1) / 12)
        (reduceTwo mockThetaSigma) = 0 := by
      rw [h.1, sigma_base, eulerPsi_card, hk, representation_card_pow p hp hleg,
        representation_no_row p j hp hleg hj hj', Nat.cast_zero]
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
    simpa only [reduceTwo, coeff_map, Int.coe_castRingHom, Int.cast_zero, s, t, mul_assoc] using
      hzero

end MetaMathlibExt
