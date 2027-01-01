/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Polynomial.Eisenstein.DiscreteValuationRingRoot
public import MathlibExt.RingTheory.DiscreteValuationRing.TraceOfMaximalIdealPow
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic

namespace MetaMathlibExt
open Polynomial IsLocalRing Algebra
open scoped Polynomial PowerSeries LaurentSeries nonZeroDivisors
private abbrev A (p : ℕ) := PowerSeries (ZMod p)
private abbrev K (p : ℕ) := LaurentSeries (ZMod p)
private noncomputable abbrev t (p : ℕ) : A p := PowerSeries.X
private noncomputable def tri (p n : ℕ) : (A p)[X] := X ^ p + C (t p ^ n) * X + C (t p)
variable {p n : ℕ} [Fact p.Prime]
private lemma trinomialData (hn : 0 < n) : (tri p n).Monic ∧ (tri p n).natDegree = p ∧
    (tri p n).IsEisensteinAt (maximalIdeal (A p)) ∧ (tri p n).derivative = C (t p ^ n) := by
  have hp := (Fact.out : Nat.Prime p).one_lt
  have lt : (C (t p ^ n) * X + C (t p)).natDegree < p := by
    apply lt_of_le_of_lt (natDegree_add_le ..)
    exact max_lt (lt_of_le_of_lt (natDegree_C_mul_le ..) (by simpa using hp))
      (by simpa using (show 0 < p by omega))
  have mon : (tri p n).Monic := by
    rw [tri, add_assoc]
    apply (monic_X_pow _).add_of_left
    rw [degree_X_pow]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr lt)
  have deg : (tri p n).natDegree = p := by
    rw [tri, add_assoc, natDegree_add_eq_left_of_natDegree_lt (by simpa using lt), natDegree_X_pow]
  refine ⟨mon, deg, ?_, ?_⟩
  · rw [PowerSeries.maximalIdeal_eq_span_X]
    refine ⟨?_, ?_, ?_⟩
    · rw [mon.leadingCoeff, Ideal.mem_span_singleton, isUnit_iff_dvd_one.symm]
      exact PowerSeries.irreducible_X.not_isUnit
    · intro j hj; rw [deg] at hj
      simp only [tri, coeff_add, coeff_X_pow, (show j ≠ p by omega),
        coeff_C_mul, coeff_X, coeff_C, Ideal.mem_span_singleton]
      split_ifs <;> simp_all [t, Nat.ne_of_gt hn]
    · simp only [tri, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_zero, mul_zero, add_zero,
        (show 0 ≠ p by omega), coeff_C_zero, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      intro h
      apply (PowerSeries.irreducible_X (R := ZMod p)).not_isUnit
      apply isUnit_iff_dvd_one.mpr
      apply (mul_dvd_mul_iff_left (PowerSeries.X_ne_zero (R := ZMod p))).mp
      simpa [pow_two, t] using h
  · have h : (p : (A p)[X]) = 0 := by
      exact (map_natCast (Polynomial.C.comp (PowerSeries.C (R := ZMod p))) p).symm.trans (by simp)
    simp only [tri, derivative_add, derivative_C_mul_X, derivative_C, derivative_X_pow,
      Polynomial.C_eq_natCast, h,
      zero_mul, zero_add, add_zero]


private noncomputable abbrev B {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra (A p) L]
    (x : L) :=
  Algebra.adjoin (A p) {x}
private abbrev gen {L : Type*} [Field L] [Algebra (A p) L] (x : L) : B (p := p) x :=
  ⟨x, Algebra.self_mem_adjoin_singleton _ _⟩
private lemma closureData {L : Type*} [Field L] [Algebra (A p) L] [Algebra (K p) L]
    [IsScalarTower (A p) (K p) L] (x : L) (hx : aeval x (tri p n) = 0)
    (hgen : Algebra.adjoin (K p) {x} = ⊤) (hn : 0 < n) :
    IsIntegralClosure (B (p := p) x) (A p) L ∧ Algebra.IsSeparable (K p) L ∧
    Module.finrank (K p) L = p ∧
    ∃ (_ : IsDiscreteValuationRing (B (p := p) x)), Irreducible (gen (p := p) x) := by
  obtain ⟨mon, deg, eis, der⟩ := trinomialData (p := p) hn
  obtain ⟨_, mf, rk, dvr, ir, int⟩ :=
    IsDiscreteValuationRing.adjoin_root_of_isEisensteinAt_properties (F := K p) eis mon
      (by rw [deg]; exact (Fact.out : p.Prime).pos) hx
  have top : IntermediateField.adjoin (K p) {x} = ⊤ := by
    apply top_unique; intro z _; have hz : z ∈ Algebra.adjoin (K p) {x} := by rw [hgen]; trivial
    exact Algebra.adjoin_le (fun y hy => IntermediateField.subset_adjoin _ _ hy) hz
  have sep : IsSeparable (K p) x := by
    rw [IsSeparable, Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible
      (show IsIntegral (K p) x from ⟨_, mon.map _, (aeval_map_algebraMap ..).trans hx⟩)),
      ← mf, derivative_map, der, map_C]
    exact C_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective (A p) (K p))).mpr
      (pow_ne_zero _ PowerSeries.X_ne_zero))
  refine ⟨⟨Subtype.val_injective, fun {z} => ?_⟩, ?_, ?_, dvr, ir⟩
  · rw [int z (by rw [top]; trivial)]; exact ⟨fun h => ⟨⟨z,h⟩,rfl⟩,fun ⟨a,ha⟩ => ha ▸ a.2⟩
  · have h := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (K p) L).mpr sep
    rw [top] at h
    exact ⟨fun z => IntermediateField.isSeparable_of_mem_isSeparable (K p) L (x := z)
      (show z ∈ (⊤ : IntermediateField (K p) L) from trivial)⟩
  · rw [top, IntermediateField.finrank_top', deg] at rk; exact rk

private lemma localFormula {L : Type*} [Field L] [Algebra (A p) L] [Algebra (K p) L]
    [IsScalarTower (A p) (K p) L] (x : L) (hx : aeval x (tri p n) = 0)
    (hn : 0 < n) [IsDiscreteValuationRing (B (p := p) x)] (hi : Irreducible (gen (p := p) x)) :
    (maximalIdeal (A p)).map (algebraMap _ (B (p := p) x)) = maximalIdeal _ ^ p := by
  let y := gen (p := p) x
  let u : B (p := p) x := algebraMap _ _ (t p)
  have eq : y ^ p + u ^ n * y + u = 0 := by
    apply Subtype.ext; simpa [y, u, gen, tri] using hx
  let v := u ^ (n - 1) * y + 1
  have unitv : IsUnit v := by
    apply notMem_maximalIdeal.mp; intro bad
    have h := (maximalIdeal (B (p := p) x)).mul_mem_left (u ^ (n - 1))
      ((mem_maximalIdeal _).mpr hi.not_isUnit)
    exact (maximalIdeal.isMaximal (B (p := p) x)).ne_top ((Ideal.eq_top_iff_one _).mpr (by
      change (1 : B (p := p) x) ∈ _
      convert (maximalIdeal (B (p := p) x)).sub_mem bad h using 1; dsimp [v,y]; ring))
  have assoc : Associated u (y ^ p) := by
    refine ⟨-unitv.unit,?_⟩; change u * -v = y ^ p
    have hh : u ^ (n - 1) * u = u ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
    dsimp [v]; linear_combination -eq - y * hh
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.map_span, Set.image_singleton, hi.maximalIdeal_eq,
    Ideal.span_singleton_pow]; exact Ideal.span_singleton_eq_span_singleton.mpr assoc


private noncomputable abbrev traceLattice (p : ℕ) [Fact p.Prime] {L : Type*} [Field L]
    [Algebra (A p) L] [Algebra (K p) L] [IsScalarTower (A p) (K p) L] (x : L)
    [IsDiscreteValuationRing (B (p := p) x)] [IsFractionRing (B (p := p) x) L] (r : ℤ) :=
  Submodule.map ((Algebra.trace (K p) L).restrictScalars (A p))
    ((((maximalIdeal (B (p := p) x) : FractionalIdeal (B (p := p) x)⁰ L) ^ r :
       FractionalIdeal (B (p := p) x)⁰ L) : Submodule (B (p := p) x) L).restrictScalars (A p))
private noncomputable abbrev baseLattice (p : ℕ) [Fact p.Prime] (s : ℤ) : Submodule (A p) (K p) :=
  ((maximalIdeal (A p) : FractionalIdeal (A p)⁰ (K p)) ^ s : FractionalIdeal (A p)⁰ (K p))
private instance wildBaseTorsionFree {L : Type*} [Field L] [Algebra (A p) L] [Algebra (K p) L]
    [IsScalarTower (A p) (K p) L] (x : L) : Module.IsTorsionFree (A p) (B (p := p) x) := by
  apply Module.isTorsionFree_iff_algebraMap_injective.mpr
  have inj : Function.Injective (algebraMap (A p) L) := by
    rw [IsScalarTower.algebraMap_eq (A p) (K p) L]
    exact (algebraMap (K p) L).injective.comp (IsFractionRing.injective _ _)
  exact fun _ _ h => inj (congrArg Subtype.val h)
private lemma computed {L : Type*} [Field L] [Algebra (A p) L] [Algebra (K p) L]
    [IsScalarTower (A p) (K p) L] (x : L) (hx : aeval x (tri p n) = 0)
    (hgen : Algebra.adjoin (K p) {x} = ⊤) (hn : 0 < n) [IsDiscreteValuationRing (B (p := p) x)]
    [IsIntegralClosure (B (p := p) x) (A p) L] [IsFractionRing (B (p := p) x) L]
    [FiniteDimensional (K p) L] [Algebra.IsSeparable (K p) L]
    (hi : Irreducible (gen (p := p) x)) :
    (maximalIdeal (B (p := p) x)).ramificationIdx (A p) = p ∧
    differentIdeal (A p) (B (p := p) x) = maximalIdeal _ ^ (p * n) ∧
    ∀ r : ℤ, traceLattice p x r = baseLattice p (n + r / p) := by
  let S := B (p := p) x
  let y : S := gen (p := p) x
  obtain ⟨mon, deg, eis, der⟩ := trinomialData (p := p) hn
  have hpow := localFormula x hx hn hi
  have hM : maximalIdeal S ≠ (0 : Ideal S) := by
    rw [hi.maximalIdeal_eq]; exact Ideal.span_singleton_eq_bot.not.mpr hi.ne_zero
  have hLies : (maximalIdeal S).LiesOver (maximalIdeal (A p)) := by
    constructor; apply (maximalIdeal.isMaximal _).eq_of_le
    · exact Ideal.comap_ne_top _ (maximalIdeal.isMaximal S).ne_top
    · apply Ideal.map_le_iff_le_comap.mp; rw [hpow]
      exact Ideal.pow_le_self (Fact.out : p.Prime).ne_zero
  have ram : (maximalIdeal S).ramificationIdx (A p) = p := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (maximalIdeal (A p)) _
      (by rw [hpow]; exact pow_ne_zero _ hM), hpow, multiplicity_pow_self hM
        (Ideal.isUnit_iff.not.mpr (maximalIdeal.isMaximal S).ne_top)]
  have mp : minpoly (A p) y = tri p n := by
    rw [← minpoly.algHom_eq (B (p := p) x).val Subtype.val_injective]
    exact (IsDiscreteValuationRing.adjoin_root_of_isEisensteinAt_properties (F := K p) eis mon
      (by rw [deg]; exact (Fact.out : p.Prime).pos) hx).1
  have own : Algebra.adjoin (A p) {y} = ⊤ := by
    apply top_unique; rintro ⟨z,hz⟩ _
    change z ∈ Algebra.adjoin (A p) {x} at hz
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz ⊢
    obtain ⟨f,hf⟩ := hz
    exact ⟨f, Subtype.ext ((Polynomial.aeval_algHom_apply (B (p := p) x).val y f).symm.trans hf)⟩
  have different := conductor_mul_differentIdeal (A p) (K p) L y hgen
  rw [conductor_eq_top_of_adjoin_eq_top own, Ideal.top_mul, mp, der, aeval_C] at different
  have df : differentIdeal (A p) S = maximalIdeal S ^ (p*n) := by
    rw [different, map_pow, ← Ideal.span_singleton_pow, pow_mul, ← hpow,
      PowerSeries.maximalIdeal_eq_span_X, Ideal.map_span, Set.image_singleton]
  refine ⟨ram,df,fun r => ?_⟩
  have h := IsDiscreteValuationRing.map_trace_maximalIdeal_zpow (A p) (K p) L S _ df r
  rw [ram, Rat.floor_intCast_div_natCast, Nat.cast_mul, Int.mul_add_ediv_left _ _
    (by exact_mod_cast (Fact.out : p.Prime).ne_zero)] at h
  exact h


private lemma zeroLevel {L : Type*} [Field L] [Algebra (A p) L] [Algebra (K p) L]
    [IsScalarTower (A p) (K p) L] (x : L) (hx : aeval x (tri p n) = 0)
    (hgen : Algebra.adjoin (K p) {x} = ⊤) (hn : 0 < n) :
    {z | ∃ b : L, IsIntegral (A p) b ∧ Algebra.trace (K p) L b = z} =
      ((baseLattice p n : Submodule (A p) (K p)) : Set (K p)) := by
  obtain ⟨cl, sp, rk, dv, ir⟩ := closureData x hx hgen hn
  have fin : FiniteDimensional (K p) L := Module.finite_of_finrank_pos (by
    rw [rk]; exact (Fact.out : p.Prime).pos)
  have fr := IsIntegralClosure.isFractionRing_of_finite_extension (A p) (K p) L (B (p := p) x)
  have tr := (computed x hx hgen hn ir).2.2 0
  simp only [Int.zero_ediv, add_zero] at tr
  rw [← tr]; ext z
  change (∃ b : L, IsIntegral (A p) b ∧ _ = z) ↔ ∃ b : L, _ ∧ _ = z
  simp only [zpow_zero]
  change (∃ b : L, IsIntegral (A p) b ∧ _ = z) ↔
    ∃ b : L, b ∈ (1 : FractionalIdeal (B (p := p) x)⁰ L) ∧ _ = z
  simp only [FractionalIdeal.mem_one_iff,
    IsIntegralClosure.isIntegral_iff (A := B (p := p) x) (R := A p) (B := L)]
  rfl

private lemma distinctLevels {m : ℕ} (h : baseLattice p n = baseLattice p m) : n = m := by
  have h' : ((maximalIdeal (A p) ^ n : Ideal (A p)) : FractionalIdeal (A p)⁰ (K p)) =
      ((maximalIdeal (A p) ^ m : Ideal (A p)) : FractionalIdeal (A p)⁰ (K p)) := by
    apply FractionalIdeal.coeToSubmodule_injective
    simpa only [FractionalIdeal.coeIdeal_pow, baseLattice, zpow_natCast] using h
  have e := FractionalIdeal.coeIdeal_injective h'
  have ne : maximalIdeal (A p) ≠ (0 : Ideal (A p)) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.span_singleton_eq_bot.not.mpr PowerSeries.X_ne_zero
  have nu := Ideal.isUnit_iff.not.mpr (maximalIdeal.isMaximal (A p)).ne_top
  simpa only [multiplicity_pow_self ne nu] using congrArg (multiplicity (maximalIdeal (A p))) e

private lemma changedLevel {L M : Type*} [Field L] [Field M] [Algebra (A p) L] [Algebra (K p) L]
    [IsScalarTower (A p) (K p) L] [Algebra (A p) M] [Algebra (K p) M]
    [IsScalarTower (A p) (K p) M] {m : ℕ} (x : L) (y : M) (hx : aeval x (tri p n) = 0)
    (hy : aeval y (tri p m) = 0) (gx : Algebra.adjoin (K p) {x} = ⊤)
    (gy : Algebra.adjoin (K p) {y} = ⊤) (hn : 0 < n) (hm : 0 < m) (e : L ≃ₐ[K p] M) : n = m := by
  apply distinctLevels (p := p); apply SetLike.coe_injective
  rw [← zeroLevel x hx gx hn, ← zeroLevel y hy gy hm]; ext z
  constructor
  · rintro ⟨b,hb,rfl⟩; exact ⟨e b, hb.map (e.restrictScalars (A p)).toAlgHom,
      Algebra.trace_eq_of_algEquiv e _⟩
  · rintro ⟨b,hb,rfl⟩; exact ⟨e.symm b, hb.map (e.symm.restrictScalars (A p)).toAlgHom,
      Algebra.trace_eq_of_algEquiv e.symm _⟩


private lemma discSpan (hn : 0 < n) :
    Ideal.span {(tri p n).discr} = maximalIdeal (A p) ^ (p*n) := by
  obtain ⟨mon,deg,_,der⟩ := trinomialData (p := p) hn
  have e := resultant_deriv (f := tri p n) (natDegree_pos_iff_degree_pos.mp
    (deg.trans_gt (Fact.out : p.Prime).pos))
  rw [der, resultant_C_right, ← leadingCoeff, mon.leadingCoeff, one_pow, one_mul, mul_one, deg,
    ← pow_mul, mul_comm n p] at e
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow, e]
  apply Ideal.span_singleton_eq_span_singleton.mpr
  exact ⟨(-1 : (A p)ˣ) ^ (p*(p-1)/2), by simp [mul_comm]⟩

/-- **Wild trinomial extensions with prescribed different and trace levels.**
Over the Laurent series field of characteristic $p$ with $p$ elements in its residue field,
let $n>0$ and let $x$ generate a root field of $X^p+t^nX+t$. It is separable and totally
ramified of degree $p$. The power series ring with $x$ adjoined is the full integer ring,
a discrete valuation ring with uniformizer $x$. Its different has exponent $pn$ and the
power basis discriminant generates the ideal $(t^{pn})$. For every integer $r$, the trace
of the $r$-th power of the maximal ideal is $(t)^{n+\lfloor r/p\rfloor}$. Different positive
parameters give nonisomorphic extensions of the Laurent series field.

Source: posed as an exercise in Andrew Sutherland, MIT 18.785 Number Theory I, Fall 2021,
Problem Set 6, Problem 1(f)–(g), p. 2,
<https://math.mit.edu/classes/18.785/2021fa/ProblemSet6.pdf#page=2>. The exact different,
discriminant, trace filtration and distinction of the fields are derived here. -/
public theorem wild_eisenstein_trinomials_different_and_trace_levels {p n : ℕ} [Fact p.Prime]
    (hn : 0 < n) (L : Type*) [Field L] [Algebra (PowerSeries (ZMod p)) L]
    [Algebra (LaurentSeries (ZMod p)) L]
    [IsScalarTower (PowerSeries (ZMod p)) (LaurentSeries (ZMod p)) L] (x : L)
    (hx : aeval x (X ^ p + C (PowerSeries.X ^ n) * X + C PowerSeries.X :
      (PowerSeries (ZMod p))[X]) = 0)
    (gx : Algebra.adjoin (LaurentSeries (ZMod p)) {x} = ⊤) :
    let R := PowerSeries (ZMod p)
    let F := LaurentSeries (ZMod p)
    let O := Algebra.adjoin R {x}
    Algebra.IsSeparable F L ∧ Module.finrank F L = p ∧
    Ideal.span {(X ^ p + C (PowerSeries.X ^ n) * X + C PowerSeries.X : Polynomial R).discr} =
      maximalIdeal R ^ (p * n) ∧
    (∃ (_cl : IsIntegralClosure O R L)
       (_dv : IsDiscreteValuationRing O) (_fr : IsFractionRing O L)
       (_tf : Module.IsTorsionFree R O),
       Irreducible (⟨x, Algebra.self_mem_adjoin_singleton R x⟩ : O) ∧
       (maximalIdeal O).ramificationIdx R = p ∧
       differentIdeal R O = maximalIdeal _ ^ (p * n) ∧
       ∀ r : ℤ, Submodule.map ((Algebra.trace F L).restrictScalars R)
         ((((maximalIdeal O : FractionalIdeal O⁰ L) ^ r : FractionalIdeal O⁰ L) :
           Submodule O L).restrictScalars R) =
         (((maximalIdeal R : FractionalIdeal R⁰ F) ^ ((n : ℤ) + r / p) : FractionalIdeal R⁰ F) :
           Submodule R F)) ∧
    ∀ {m : ℕ} (M : Type*) [Field M] [Algebra R M] [Algebra F M]
      [IsScalarTower R F M] (y : M), 0 < m →
      aeval y (X ^ p + C (PowerSeries.X ^ m) * X + C PowerSeries.X : Polynomial R) = 0 →
      Algebra.adjoin F {y} = ⊤ → (L ≃ₐ[F] M) → n = m := by
  dsimp only
  obtain ⟨cl,sp,rk,dv,ir⟩ := closureData x hx gx hn
  have fin : FiniteDimensional (LaurentSeries (ZMod p)) L := Module.finite_of_finrank_pos (by
    rw [rk]; exact (Fact.out : p.Prime).pos)
  have fr := IsIntegralClosure.isFractionRing_of_finite_extension (A p) (K p) L (B (p := p) x)
  refine ⟨sp, rk, discSpan hn, ⟨cl,dv,fr,wildBaseTorsionFree x,ir,computed x hx gx hn ir⟩, ?_⟩
  intro m M instF instA instK instT y hm hy gy e
  exact changedLevel x y hx hy gx gy hn hm e

end MetaMathlibExt
