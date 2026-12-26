/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtensionMinimalExtensionNoBoundaryQuotient
import MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtensionConstantCoefficient
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Ring

/-!
# Goodness of the Hodge filtration on the minimal extension

Local frames make the ranks of the extended filtration constant on the disk. Thus one
pure fiber supplies bounds for the completed Hodge lattices. The Leibniz rule then lets
us pass from iterated derivatives of generators to the whole power-series span.

Sources: M. Saito, *Modules de Hodge polarisables*, Publ. RIMS 24 (1988),
§3.2; C. Schnell, https://arxiv.org/abs/1405.3096, §§11 and 18,
especially the lattice and filtration formulas in Part 1 of §18.
-/

noncomputable section

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures
open MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtension
open scoped Topology

namespace MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtension

-- The Euler operator preserves supports up to inclusion, so all three coefficient
-- sums can be taken over the same finite antidiagonal.
private theorem laurent_derivative_mul (x y : LocalMeromorphicSeries) :
    LaurentSeries.derivative ℂ (x * y) =
      LaurentSeries.derivative ℂ x * y + x * LaurentSeries.derivative ℂ y := by
  let t : LocalMeromorphicSeries := HahnSeries.single 1 1
  let D := fun f : LocalMeromorphicSeries ↦ t * LaurentSeries.derivative ℂ f
  have coeff (f : LocalMeromorphicSeries) (n : ℤ) : (D f).coeff n = (n : ℂ) * f.coeff n := by
    simp [D, t, HahnSeries.coeff_single_mul, LaurentSeries.hasseDeriv_coeff, zsmul_eq_mul]
  have support (f : LocalMeromorphicSeries) : (D f).support ⊆ f.support := by
    intro i hi
    rw [HahnSeries.mem_support, coeff] at hi
    exact right_ne_zero_of_mul hi
  have hd : D (x * y) = D x * y + x * D y := by
    ext n
    rw [coeff, HahnSeries.coeff_add, HahnSeries.coeff_mul,
      HahnSeries.coeff_mul_left' x.isPWO_support (support x),
      HahnSeries.coeff_mul_right' y.isPWO_support (support y), Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [coeff, coeff, ← (Finset.mem_antidiagonal.mp hij).2.2, Int.cast_add]
    ring
  apply mul_left_cancel₀ (show t ≠ 0 from HahnSeries.single_ne_zero one_ne_zero)
  rw [mul_add, ← mul_assoc, mul_left_comm t x]
  exact hd

private theorem laurent_derivative_coe (a : LocalPowerSeries) :
    LaurentSeries.derivative ℂ (a : LocalMeromorphicSeries) =
      (PowerSeries.derivative a : LocalMeromorphicSeries) := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    rw [← Nat.cast_succ, LaurentSeries.coeff_coe_powerSeries,
      LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_derivative]
    push_cast
    exact mul_comm _ _
  · rw [PowerSeries.coeff_coe _ n, ite_eq_left (by omega : n < 0)]
    by_cases h : n + 1 = 0
    · simp [h]
    · rw [PowerSeries.coeff_coe, ite_eq_left (by omega : n + 1 < 0), mul_zero]

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V} {r : ℕ}
  {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  {H : PolarizedPeriodVariation C e w} {b : ℕ}

private theorem connection_smul (H : PolarizedPeriodVariation C e w) (b : ℕ)
    (a : LocalPowerSeries) (v : Fin r → LocalMeromorphicSeries) :
    formalConnection C e H b (a • v) =
      PowerSeries.derivative a • v + a • formalConnection C e H b v := by
  funext i
  simp only [formalConnection, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
    Pi.add_apply, Algebra.smul_def, LaurentSeries.coe_algebraMap, laurent_derivative_mul,
    laurent_derivative_coe]
  simp_rw [mul_left_comm _ (HahnSeries.ofPowerSeries ℤ ℂ a)]
  rw [← Finset.mul_sum]
  ring

private theorem image_span_le {S : Set (Fin r → LocalMeromorphicSeries)}
    {P : Submodule LocalPowerSeries (Fin r → LocalMeromorphicSeries)}
    (h : Submodule.span LocalPowerSeries S ≤ P)
    (hd : ∀ v ∈ S, formalConnection C e H b v ∈ P) :
    connectionImage C e H b (Submodule.span LocalPowerSeries S) ≤ P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hv, rfl⟩
  induction hv using Submodule.span_induction with
  | mem v hv => exact hd v hv
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact P.add_mem hx hy
  | smul a x hx ih =>
    rw [connection_smul]
    exact P.add_mem (P.smul_mem _ (h hx)) (P.smul_mem _ ih)

private theorem image_fg (H : PolarizedPeriodVariation C e w) (b : ℕ)
    {P : Submodule LocalPowerSeries (Fin r → LocalMeromorphicSeries)} (hp : P.FG) :
    (connectionImage C e H b P).FG := by
  obtain ⟨S, hs, rfl⟩ := Submodule.fg_def.mp hp
  apply (hp.sup (Submodule.fg_span (hs.image (formalConnection C e H b)))).of_le
  exact image_span_le le_sup_left fun v hv ↦
    Submodule.mem_sup_right (Submodule.subset_span ⟨v, hv, rfl⟩)

variable (E : PeriodExtension C e H b)

private theorem fiber_antitone (t : ℂ) (ht : ‖t‖ < 1) : Antitone (E.F t) := by
  by_cases h : t = 0
  · subst t
    exact E.limit_filtration
  let z := Complex.log t / (2 * Real.pi * Complex.I)
  have hz : 0 < z.im := by
    unfold z
    rw [← div_div, Complex.div_I, Complex.neg_im, Complex.mul_I_im,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.div_ofReal_re, Complex.log_re]
    exact neg_pos.mpr (div_neg_of_neg_of_pos (Real.log_neg (norm_pos_iff.mpr h) ht)
      (by positivity))
  have ht' : Complex.exp (2 * Real.pi * Complex.I * z) = t := by
    unfold z
    rw [mul_div_cancel₀ _ (by exact mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero), Complex.exp_log h]
  obtain ⟨A, hA⟩ := H.pure z hz
  intro p q hpq
  rw [← ht', E.normalized z hz, E.normalized z hz, ← hA]
  exact Submodule.map_mono (A.antitone hpq)

private theorem fiber_rank (p : ℤ) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Module.finrank ℂ (E.F x p) = Module.finrank ℂ (E.F y p) := by
  let f := fun t ↦ Module.finrank ℂ (E.F t p)
  have hc : ContinuousOn f (Metric.ball 0 1) := by
    intro t ht
    obtain ⟨ε, hε, _, n, s, _, hs⟩ := E.holomorphic t (by simpa using ht) p
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := Fintype.card (Fin n))).congr
    filter_upwards [Metric.ball_mem_nhds t hε] with u hu
    change _ = Module.finrank ℂ (E.F u p)
    rw [← e.finrank_map_eq, (hs u hu).2, finrank_span_eq_card (hs u hu).1]
  exact (convex_ball (0 : ℂ) 1).isPreconnected.constant hc (by simpa using hx) (by simpa using hy)

private theorem fiber_bounds [FiniteDimensional ℚ V] (hb : 0 < b)
    (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0) :
    ∃ p q : ℤ, ∀ t : ℂ, ‖t‖ < 1 → E.F t p = ⊤ ∧ E.F t q = ⊥ := by
  let _ : FiniteDimensional ℂ C.complexSpace := C.baseChange.equiv.finiteDimensional
  have hI : 0 < Complex.I.im := by simp
  obtain ⟨A, hA⟩ := H.pure Complex.I hI
  obtain ⟨p, hp⟩ := A.exhaustive
  let q := w + 1 - p
  have hq : A.F q = ⊥ := by
    have hd := (A.opposed q).inf_eq_bot
    rw [show w + 1 - q = p by unfold q; omega, hp, Submodule.map_top,
      C.conjugation.range, inf_top_eq] at hd
    exact hd
  -- At a single point on the cover the untwisting is a unit: its constant term
  -- is one and the remaining commuting terms are nilpotent.
  have hu : IsUnit (truncatedExp C (truncatedComplexLog C e H b) b (-Complex.I)) := by
    have hN := log_nilpotent V C r e w H b hb hT
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
    rw [truncatedExp, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_zero, one_smul]
    apply IsNilpotent.isUnit_add_one
    apply Commute.isNilpotent_sum
    · exact fun i _ ↦ (hN.pow_of_pos (Nat.succ_ne_zero i)).smul _
    · exact fun i j _ _ ↦ ((Commute.refl _).pow_pow _ _).smul_left _ |>.smul_right _
  let u := Complex.exp (2 * Real.pi * Complex.I * Complex.I)
  have hu' : ‖u‖ < 1 := (exponentialCover ⟨Complex.I, hI⟩).2.2
  refine ⟨p, q, fun t ht ↦ ⟨Submodule.eq_top_of_finrank_eq ?_, Submodule.finrank_eq_zero.mp ?_⟩⟩
  · rw [fiber_rank E p ht hu', show E.F u p = _ from E.normalized _ hI p, ← hA, hp,
      Submodule.map_top, LinearMap.range_eq_top.mpr ((Module.End.isUnit_iff _).mp hu).2]
    simp
  · rw [fiber_rank E q ht hu', show E.F u q = _ from E.normalized _ hI q, ← hA, hq,
      Submodule.map_bot]
    simp

private theorem lattice_mono : Monotone (hodgeLattice C e H b E) := by
  intro p q hpq
  apply Submodule.span_mono
  rintro v ⟨ε, hε, hU, s, hs, hF, rfl⟩
  exact ⟨ε, hε, hU, s, hs, fun t ht ↦
    fiber_antitone E t (hU ht) (neg_le_neg hpq) (hF t ht), rfl⟩

private theorem filtration_mono : Monotone (hodgeFiltration C e H b E) := by
  intro p q hpq
  apply Submodule.span_mono
  rintro v ⟨i, u, hu, rfl⟩
  exact ⟨i, u, lattice_mono E (by omega : p - (i : ℤ) ≤ q - i) hu, rfl⟩

private theorem lattice_le_step (p : ℤ) :
    hodgeLattice C e H b E p ≤ hodgeFiltration C e H b E p := by
  intro v hv
  exact Submodule.subset_span ⟨0, v, by simpa using hv, rfl⟩

private theorem step_bot {q : ℤ} (hq : ∀ t : ℂ, ‖t‖ < 1 → E.F t q = ⊥) :
    hodgeFiltration C e H b E (-q) = ⊥ := by
  have hL : hodgeLattice C e H b E (-q) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ε, hε, hU, s, _, hs, rfl⟩
    have hzero : taylorSection s = 0 := by
      funext i
      have hi : (fun t ↦ s t i) =ᶠ[𝓝 0] fun _ ↦ 0 := by
        filter_upwards [Metric.ball_mem_nhds 0 hε] with t ht
        have hv := hs t ht
        rw [neg_neg, hq t (hU ht), Submodule.mem_bot] at hv
        have he : s t = 0 := e.symm.injective (hv.trans (map_zero _).symm)
        simp [he]
      ext n
      simp [taylorSection, hi.iteratedDeriv_eq n]
    rw [hzero, map_zero]
    exact Submodule.zero_mem _
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨i, v, hv, rfl⟩
  have hz : v = 0 := hL (lattice_mono E (by omega : -q - i ≤ -q) hv)
  rw [hz, Function.iterate_fixed (map_zero _) i]
  exact Submodule.zero_mem _

private theorem lattice_le_of_full_fiber {p : ℤ} (hp : ∀ t : ℂ, ‖t‖ < 1 → E.F t p = ⊤) :
    deligneLattice r ≤ hodgeFiltration C e H b E (-p) := by
  refine le_trans ?_ (lattice_le_step E (-p))
  rw [deligneLattice, ← Submodule.map_top, ← (Pi.basisFun LocalPowerSeries (Fin r)).span_eq,
    Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  rw [Pi.basisFun_apply, SetLike.mem_coe]
  have hU : Metric.ball (0 : ℂ) 1 ⊆ {t : ℂ | ‖t‖ < 1} := fun t ht ↦ by simpa using ht
  convert latticeEmbedding_const_mem_hodgeLattice C e E (-p)
    (e.symm (EuclideanSpace.single i 1)) zero_lt_one hU
    (fun t ht ↦ by rw [neg_neg, hp t (hU ht)]; exact Submodule.mem_top) using 1
  congr 1
  funext j
  by_cases hj : j = i <;> simp [EuclideanSpace.single, hj]

private theorem image_le_succ (p : ℤ) :
    connectionImage C e H b (hodgeFiltration C e H b E p) ≤
      hodgeFiltration C e H b E (p + 1) := by
  apply image_span_le (filtration_mono E (show p ≤ p + 1 by omega))
  rintro _ ⟨i, u, hu, rfl⟩
  apply Submodule.subset_span
  refine ⟨i + 1, u, ?_, (Function.iterate_succ_apply' _ _ _).symm⟩
  rwa [show p + 1 - ↑(i + 1) = p - i by omega]

-- Split the spanning set into sections of order zero and positive-order images.
private theorem succ_le (p : ℤ) :
    hodgeFiltration C e H b E (p + 1) ≤ hodgeLattice C e H b E (p + 1) ⊔
      connectionImage C e H b (hodgeFiltration C e H b E p) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, u, hu, rfl⟩
  cases i with
  | zero => exact Submodule.mem_sup_left (by simpa using hu)
  | succ i =>
    apply Submodule.mem_sup_right
    apply Submodule.subset_span
    refine ⟨(formalConnection C e H b)^[i] u, ?_, Function.iterate_succ_apply' _ _ _⟩
    rw [show p + 1 - ↑(i + 1) = p - i by omega] at hu
    exact Submodule.subset_span ⟨i, u, hu, rfl⟩

private theorem step_fg {m : ℤ} (hm : hodgeFiltration C e H b E m = ⊥) (p : ℤ) :
    (hodgeFiltration C e H b E p).FG := by
  have hL : (deligneLattice r).FG := Submodule.fg_range (latticeEmbedding r)
  have h (n : ℕ) : (hodgeFiltration C e H b E (m + n)).FG := by
    induction n with
    | zero => simpa [hm] using (Submodule.fg_bot (R := LocalPowerSeries)
        (M := Fin r → LocalMeromorphicSeries))
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ((hL.of_le (hodgeLattice_le_lattice C e H b E _)).sup (image_fg H b ih)).of_le
        (succ_le E _)
  exact (h (p - m).toNat).of_le (filtration_mono E (by omega))

private theorem exhaustive_of_lattice_le {m : ℤ}
    (hm : deligneLattice r ≤ hodgeFiltration C e H b E m) :
    (⨆ p : ℤ, hodgeFiltration C e H b E p) = minimalModule C e H b := by
  refine le_antisymm (iSup_le (hodgeFiltration_le_minimal C e H b E)) ?_
  apply sInf_le
  refine ⟨hm.trans (le_iSup _ m), ?_⟩
  intro v hv
  obtain ⟨p, hp⟩ := (Submodule.mem_iSup_of_directed _ (filtration_mono E).directed_le).mp hv
  apply le_iSup (hodgeFiltration C e H b E) (p + 1)
  exact image_le_succ E p (Submodule.subset_span ⟨v, hp, rfl⟩)

end MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtension

namespace WantedExt.AlgebraicGeometry.HodgeModuleCurveExtensionWanted

/-- Let `H` be a polarized period variation of weight `w` on the complexification of a
finite-dimensional rational vector space, in fixed complex coordinates `e`. Suppose `b > 0`
and `(T - 1)^b = 0` for the rational deck operator `T`, and let `E` be a given holomorphic
extension of the untwisted filtration to the unit disk.

The induced Hodge filtration on the minimal extension is increasing, vanishes below some
index, has finitely generated steps over `ℂ[[t]]` and exhausts the minimal extension.
The `ℂ[[t]]`-span of the connection image of each step is contained in the next step.
From some index on, the next step equals the sum of the current step and that span. -/
public theorem minimal_extension_good_hodge_filtration
    (V : ModuleCat.{0} ℚ) [FiniteDimensional ℚ V]
    (C : RationalComplexification V) (r : ℕ)
    (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)) (w : ℤ)
    (H : PolarizedPeriodVariation C e w) (b : ℕ) (hb : 0 < b)
    (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0)
    (E : PeriodExtension C e H b) : GoodHodgeFiltration C e H b E := by
  obtain ⟨p, q, hpq⟩ := fiber_bounds E hb hT
  have hbot := step_bot E (q := q) fun t ht ↦ (hpq t ht).2
  have hfull := lattice_le_of_full_fiber E (p := p) fun t ht ↦ (hpq t ht).1
  refine ⟨filtration_mono E, ⟨-q, fun k hk ↦ ?_⟩, step_fg E hbot,
    exhaustive_of_lattice_le E hfull, image_le_succ E, ⟨-p, fun k hk ↦ ?_⟩⟩
  · exact bot_unique ((filtration_mono E hk.le).trans hbot.le)
  · apply le_antisymm
    · exact (succ_le E k).trans (sup_le_sup
        ((hodgeLattice_le_lattice C e H b E _).trans (hfull.trans (filtration_mono E hk))) le_rfl)
    · exact sup_le (filtration_mono E (by omega)) (image_le_succ E k)

end WantedExt.AlgebraicGeometry.HodgeModuleCurveExtensionWanted
