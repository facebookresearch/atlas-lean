/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import MathlibExt.NumberTheory.NumberField.Place
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Dirichlet's `S`-unit theorem

Start with the fundamental units of the ring of integers and adjoin one finite place at a time.
Its valuation on the enlarged group has nonzero cyclic image: a power of the corresponding
prime ideal is principal. Lifting a generator splits off one copy of `ℤ`. Its logarithm is
nonzero in the new coordinate, where all previous generators vanish.
-/

@[expose] public section

namespace NumberField

open IsDedekindDomain
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private noncomputable abbrev sUnits (T : Finset (FinitePlace K)) : Subgroup Kˣ :=
  {v : HeightOneSpectrum (𝓞 K) | FinitePlace.mk v ∈ T}.unit K

private noncomputable def logVector (S : Finset (Place K)) : Additive Kˣ →ₗ[ℤ] (S → ℝ) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun x v ↦ Real.log ((Sum.elim (fun w a ↦ w a ^ w.mult) fun w a ↦ w a :
      Place K → K → ℝ) v.val (x.toMul : K))
    map_zero' := by
      funext ⟨w, hw⟩
      rcases w with w | w <;> simp
    map_add' := by
      intro x y
      funext ⟨w, hw⟩
      rcases w with w | w <;> simp [mul_pow, Real.log_mul, Units.ne_zero] }

private noncomputable abbrev sLog (S : Finset (Place K)) (T : Finset (FinitePlace K)) :=
  (logVector S).comp (sUnits T).subtype.toAdditive.toIntLinearMap

private noncomputable def exponentAt (v : FinitePlace K) : Additive Kˣ →ₗ[ℤ] ℤ :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun x ↦ WithZero.log (v.maximalIdeal.valuation K (x.toMul : K))
    map_zero' := by simp
    map_add' := by intro x y; simp [WithZero.log_mul, Units.ne_zero] }

private theorem exponent_zero_iff (v : FinitePlace K) (x : Additive Kˣ) :
    exponentAt v x = 0 ↔ v.maximalIdeal.valuation K (x.toMul : K) = 1 := by
  change WithZero.log _ = 0 ↔ _
  rw [← WithZero.exp_eq_one, WithZero.exp_log (by simp [Units.ne_zero])]

private theorem log_finite_eq (v : FinitePlace K) (x : Additive Kˣ) :
    Real.log (v (x.toMul : K)) = (exponentAt v x : ℝ) * Real.log v.residueNorm := by
  conv_lhs => rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply,
    FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ (by simp [Units.ne_zero]),
    NNReal.coe_zpow, Real.log_zpow]
  rfl

private theorem log_finite_zero (v : FinitePlace K) (x : Additive Kˣ) :
    Real.log (v (x.toMul : K)) = 0 ↔ exponentAt v x = 0 := by
  have h : (1 : ℝ) < v.residueNorm := by
    unfold FinitePlace.residueNorm
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  rw [log_finite_eq, mul_eq_zero, or_iff_left (Real.log_pos h).ne', Int.cast_eq_zero]

local notation "unitMap" F:max => _root_.Units.map (RingHom.toMonoidHom (algebraMap (𝓞 F) F))

private theorem integerUnitsHom_range : (unitMap K).range = sUnits ∅ := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩ v _
    apply v.valuation_eq_one_iff_notMem.mpr
    exact fun h ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit)
  · intro hx
    have h (v : HeightOneSpectrum (𝓞 K)) : v.valuation K (x : K) = 1 := hx v (by simp)
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (x : K)
      (fun v ↦ (h v).le)
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K ((x : K)⁻¹)
      (fun v ↦ by simp [map_inv₀, h v])
    have hab : a * b = 1 := (IsFractionRing.injective (𝓞 K) K) (by simp [map_mul, ha, hb])
    exact ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, _root_.Units.ext ha⟩

private noncomputable def ordinaryEquiv : (𝓞 K)ˣ ≃* sUnits (∅ : Finset (FinitePlace K)) :=
  (MonoidHom.ofInjective (f := unitMap K)
    (_root_.Units.map_injective (RingOfIntegers.coe_injective (K := K)))).trans
    (MulEquiv.subgroupCongr integerUnitsHom_range)

private theorem logVector_torsion (S : Finset (Place K)) {x : Kˣ}
    (hx : x ∈ CommGroup.torsion Kˣ) : logVector S (Additive.ofMul x) = 0 := by
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.1 ((CommGroup.mem_torsion _).1 hx)
  have h : n • logVector S (Additive.ofMul x) = 0 := by
    rw [← map_nsmul, ← ofMul_pow, he, ofMul_one, map_zero]
  exact (smul_eq_zero.mp h).resolve_left hn.ne'

private noncomputable def projectInfinite (S : Finset (Place K))
    (hS : ∀ w : InfinitePlace K, Place.infinitePlace w ∈ S) :
    (S → ℝ) →ₗ[ℝ] Units.dirichletUnitTheorem.logSpace K :=
  LinearMap.pi fun w ↦ LinearMap.proj ⟨Place.infinitePlace w.1, hS w.1⟩

private theorem project_log (S : Finset (Place K))
    (hS : ∀ w : InfinitePlace K, Place.infinitePlace w ∈ S) (u : (𝓞 K)ˣ) :
    projectInfinite S hS (logVector S (Additive.ofMul ((unitMap K) u))) =
      Units.logEmbedding K (Additive.ofMul u) := by
  funext w
  exact Real.log_pow _ _

-- Principalize a power of a prime, without requiring the prime itself to be principal.
private theorem isolated_element (p : FinitePlace K) :
    ∃ x : Kˣ, ∀ q : FinitePlace K, exponentAt q (Additive.ofMul x) = 0 ↔ q ≠ p := by
  let v := p.maximalIdeal
  let I : (Ideal (𝓞 K))⁰ := ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  have hclass : ClassGroup.mk0 (I ^ classNumber K) = 1 := by
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨a, ha⟩ := (ClassGroup.mk0_eq_one_iff (I ^ classNumber K).2).mp hclass
  change v.asIdeal ^ classNumber K = Ideal.span {a} at ha
  have ha0 : a ≠ 0 := by
    intro h
    exact pow_ne_zero _ v.ne_bot (by simpa [h] using ha)
  refine ⟨_root_.Units.mk0 (algebraMap (𝓞 K) K a) ((map_ne_zero_iff _
    (IsFractionRing.injective (𝓞 K) K)).2 ha0), fun q ↦ ?_⟩
  rw [exponent_zero_iff]
  change q.maximalIdeal.valuation K (algebraMap (𝓞 K) K a) = 1 ↔ _
  rw [q.maximalIdeal.valuation_eq_one_iff_notMem]
  apply not_congr
  rw [← q.maximalIdeal.asIdeal.span_singleton_le_iff_mem, ← ha,
    Ideal.IsPrime.pow_le_iff (classNumber_ne_zero K)]
  constructor
  · intro h
    apply FinitePlace.maximalIdeal_injective
    exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le q.maximalIdeal.isPrime.ne_top h).symm
  · rintro rfl; exact le_rfl

private def logStage {A E : Type*} [AddCommGroup A] [AddCommGroup E] [Module ℝ E]
    (f : A →ₗ[ℤ] E) (n : ℕ) : Prop :=
  Module.Finite ℤ A ∧ Module.finrank ℤ A = n ∧
    ∃ b : Fin n → E, LinearIndependent ℝ b ∧ LinearMap.range f = Submodule.span ℤ (Set.range b)

private theorem baseStage (S : Finset (Place K))
    (hS : ∀ w : InfinitePlace K, Place.infinitePlace w ∈ S) :
    logStage (sLog S ∅) (Units.rank K) := by
  classical
  let e : Additive (𝓞 K)ˣ ≃ₗ[ℤ] Additive (sUnits (∅ : Finset (FinitePlace K))) :=
    (ordinaryEquiv (K := K)).toAdditive.toIntLinearEquiv
  let f := (sLog S ∅).comp e.toLinearMap
  let b := fun i ↦ f (Additive.ofMul (Units.fundSystem K i))
  refine ⟨Module.Finite.equiv e, e.finrank_eq.symm.trans (Units.finrank_eq K), b, ?_, ?_⟩
  · apply LinearIndependent.of_comp (projectInfinite S hS)
    have H := Units.isMaxRank_fundSystem K
    have heq : (projectInfinite S hS) ∘ b =
        (fun i ↦ Units.logEmbedding K (Additive.ofMul (Units.fundSystem K i))) :=
      funext fun _ ↦ project_log S hS _
    exact heq.symm ▸ H
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨u, rfl⟩ := e.surjective x
      obtain ⟨⟨ζ, c⟩, hu⟩ := (Units.exist_unique_eq_mul_prod K u.toMul).exists
      have hζm : (unitMap K) (ζ : (𝓞 K)ˣ) ∈ CommGroup.torsion Kˣ :=
        (CommGroup.le_comap_torsion (unitMap K)) ζ.property
      have hζ := logVector_torsion S hζm
      change f (Additive.ofMul (ζ : (𝓞 K)ˣ)) = 0 at hζ
      change f (Additive.ofMul u.toMul) ∈ _
      rw [hu, ofMul_mul, ofMul_prod, map_add, map_sum, hζ, zero_add]
      apply Submodule.sum_mem
      intro j _
      rw [ofMul_zpow, map_zsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
    · exact Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ ⟨_, rfl⟩

-- A nonzero homomorphism to ℤ has cyclic image. Lift its generator and split off the kernel.
private theorem splitExponent {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (i : A →ₗ[ℤ] B) (hi : Function.Injective i) (p : B →ₗ[ℤ] ℤ)
    (hk : LinearMap.range i = LinearMap.ker p) (hp : ∃ y, p y ≠ 0) :
    ∃ t : B, p t ≠ 0 ∧ ∃ e : (A × ℤ) ≃ₗ[ℤ] B, ∀ a z, e (a, z) = i a + z • t := by
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := p.toAddMonoidHom.range)
  obtain ⟨t, ht⟩ := g.property
  have gen (y : B) : ∃ z : ℤ, z * p t = p y := by
    obtain ⟨z, hz⟩ := hg ⟨p y, y, rfl⟩
    change p t = g.val at ht
    exact ⟨z, by rw [ht]; exact congrArg Subtype.val hz⟩
  have ht0 : p t ≠ 0 := by
    obtain ⟨y, hy⟩ := hp
    obtain ⟨z, hz⟩ := gen y
    intro h; exact hy (by simpa [h] using hz.symm)
  let l := i.coprod (LinearMap.toSpanSingleton ℤ B t)
  have hpi (a : A) : p (i a) = 0 := by
    have h := LinearMap.mem_range_self i a
    rw [hk] at h
    exact h
  refine ⟨t, ht0, LinearEquiv.ofBijective l ⟨?_, ?_⟩, fun _ _ ↦ rfl⟩
  · apply (injective_iff_map_eq_zero l).mpr
    rintro ⟨a, z⟩ h
    change i a + z • t = 0 at h
    have hz : z * p t = 0 := by simpa [hpi] using congrArg p h
    obtain rfl := (mul_eq_zero.mp hz).resolve_right ht0
    have ha : a = 0 := hi (by simpa using h)
    simp [ha]
  · intro y
    obtain ⟨z, hz⟩ := gen y
    have hker : y - z • t ∈ LinearMap.ker p := by
      simp [LinearMap.mem_ker, hz]
    rw [← hk] at hker
    obtain ⟨a, ha⟩ := hker
    exact ⟨(a, z), by change i a + z • t = y; rw [ha, sub_add_cancel]⟩

private theorem extendStage {A B E : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup E] [Module ℝ E] {n : ℕ} (f : B →ₗ[ℤ] E) (i : A →ₗ[ℤ] B)
    (t : B) (e : (A × ℤ) ≃ₗ[ℤ] B) (he : ∀ a z, e (a, z) = i a + z • t)
    (ev : E →ₗ[ℝ] ℝ) (hz : ∀ a, ev (f (i a)) = 0) (hn : ev (f t) ≠ 0)
    (h : logStage (f.comp i) n) : logStage f (n + 1) := by
  classical
  obtain ⟨hfin, hr, b, hli, hb⟩ := h
  have hold : ∀ j, b j ∈ LinearMap.range (f.comp i) := fun j ↦ hb ▸
    Submodule.subset_span (Set.mem_range_self j)
  have hspan : Submodule.span ℝ (Set.range b) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨a, ha⟩ := hold j
    exact ha ▸ hz a
  refine ⟨Module.Finite.equiv e, ?_, Fin.cons (f t) b, hli.finCons (fun h ↦ hn (hspan h)), ?_⟩
  · let proj := LinearMap.fst ℤ A ℤ
    have hq := (proj.quotKerEquivOfSurjective LinearMap.fst_surjective).finrank_eq
    have h := proj.ker.finrank_quotient_add_finrank
    rw [hq, hr] at h
    change n + Module.finrank ℤ (LinearMap.ker (LinearMap.fst ℤ A ℤ)) = _ at h
    rw [LinearMap.ker_fst, LinearMap.finrank_range_of_inj LinearMap.inr_injective,
      Module.finrank_self] at h
    exact e.finrank_eq.symm.trans h.symm
  · have hle : Submodule.span ℤ (Set.range b) ≤ Submodule.span ℤ (Set.range (Fin.cons (f t) b)) :=
      Submodule.span_mono fun _ ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      obtain ⟨⟨a, z⟩, rfl⟩ := e.surjective y
      rw [he, map_add, map_smul]
      exact Submodule.add_mem _ (hle (hb ▸ LinearMap.mem_range_self (f.comp i) a))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · exact ⟨t, rfl⟩
      · obtain ⟨a, ha⟩ := hold k
        exact ⟨i a, ha⟩

private theorem stages (S : Finset (Place K))
    (hS : ∀ w : InfinitePlace K, Place.infinitePlace w ∈ S)
    (T : Finset (FinitePlace K)) (hT : ∀ p ∈ T, Place.finitePlace p ∈ S) :
    logStage (sLog S T) (Units.rank K + T.card) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using baseStage S hS
  | @insert v T hv ih =>
    let U := sUnits (insert v T)
    have hle : sUnits T ≤ U := fun a ha q hq ↦ ha q (fun h ↦ hq (Finset.mem_insert_of_mem h))
    let i := (Subgroup.inclusion hle).toAdditive.toIntLinearMap
    let p := (exponentAt v).comp U.subtype.toAdditive.toIntLinearMap
    have old (a : sUnits T) : exponentAt v (Additive.ofMul a.val) = 0 :=
      (exponent_zero_iff ..).2 (a.property v.maximalIdeal (by simpa using hv))
    have hk : LinearMap.range i = LinearMap.ker p := by
      ext y
      constructor
      · rintro ⟨a, rfl⟩; exact old a.toMul
      · intro hy
        have hz := (exponent_zero_iff v (Additive.ofMul y.toMul.val)).1 hy
        have hm : y.toMul.val ∈ sUnits T := by
          intro q hq
          by_cases h : FinitePlace.mk q = v
          · simpa [← h, FinitePlace.maximalIdeal_mk] using hz
          · exact y.toMul.property q (by simpa [Finset.mem_insert, h] using hq)
        exact ⟨Additive.ofMul ⟨y.toMul.val, hm⟩, rfl⟩
    obtain ⟨a, ha⟩ := isolated_element v
    have hm : a ∈ U := by
      intro q hq
      have hne : FinitePlace.mk q ≠ v := fun h ↦ hq (Finset.mem_insert.mpr (Or.inl h))
      simpa [FinitePlace.maximalIdeal_mk] using
        (exponent_zero_iff ..).1 ((ha (FinitePlace.mk q)).2 hne)
    have hp : ∃ y, p y ≠ 0 :=
      ⟨Additive.ofMul ⟨a, hm⟩, fun h ↦ (ha v).1 h rfl⟩
    have hi : Function.Injective i := (Subgroup.inclusion_injective hle)
    obtain ⟨t, ht, e, he⟩ := splitExponent i hi p hk hp
    let w : S := ⟨Place.finitePlace v, hT v (Finset.mem_insert_self ..)⟩
    rw [Finset.card_insert_of_notMem hv, ← Nat.add_assoc]
    apply extendStage (sLog S (insert v T)) i t e he (LinearMap.proj w)
    · intro a; exact (log_finite_zero ..).2 (old a.toMul)
    · exact fun h ↦ ht ((log_finite_zero ..).1 h)
    · exact ih fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)

private theorem kernel_log (S : Finset (Place K))
    (hS : ∀ w : InfinitePlace K, Place.infinitePlace w ∈ S)
    (T : Finset (FinitePlace K)) (hT : ∀ p ∈ T, Place.finitePlace p ∈ S) (a : sUnits T) :
    sLog S T (Additive.ofMul a) = 0 ↔ a.val ∈ CommGroup.torsion Kˣ := by
  refine ⟨fun h ↦ ?_, logVector_torsion S⟩
  have hmem : a.val ∈ sUnits (∅ : Finset (FinitePlace K)) := by
    intro q _
    by_cases hq : FinitePlace.mk q ∈ T
    · have hz := congrFun h ⟨Place.finitePlace (FinitePlace.mk q), hT _ hq⟩
      simpa [FinitePlace.maximalIdeal_mk] using
        (exponent_zero_iff (FinitePlace.mk q) (Additive.ofMul a.val)).1
          ((log_finite_zero (FinitePlace.mk q) (Additive.ofMul a.val)).1 hz)
    · exact a.property q hq
  rw [← integerUnitsHom_range] at hmem
  obtain ⟨u, hu⟩ := hmem
  have hz : logVector S (Additive.ofMul ((unitMap K) u)) = 0 := by rwa [hu]
  have hlog : Units.logEmbedding K (Additive.ofMul u) = 0 := by
    rw [← project_log S hS, hz, map_zero]
  rw [← hu]
  exact (CommGroup.le_comap_torsion (unitMap K))
    (Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff.mp hlog)


private theorem torsion_le_sUnits (S : Finset (Place K)) :
    CommGroup.torsion Kˣ ≤
      {v : HeightOneSpectrum (𝓞 K) | Place.finitePlace (FinitePlace.mk v) ∈ S}.unit K := by
  intro ζ hζ v _
  obtain ⟨n, hn, hζn⟩ := isOfFinOrder_iff_pow_eq_one.1 ((CommGroup.mem_torsion _).1 hζ)
  have h : (v.valuation K (ζ : K)) ^ n = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hζn, Units.val_one, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le hn.ne').1 h

private theorem log_sum_zero (S : Finset (Place K))
    (hS : ∀ w : InfinitePlace K, Place.infinitePlace w ∈ S)
    (a : {v : HeightOneSpectrum (𝓞 K) | Place.finitePlace (FinitePlace.mk v) ∈ S}.unit K) :
    ∑ v : S, Real.log ((Sum.elim (fun w x ↦ w x ^ w.mult) fun v x ↦ v x : Place K → K → ℝ)
      (v : Place K) ((a : Kˣ) : K)) = 0 := by
  let S' : Finset (InfinitePlace K ⊕ FinitePlace K) := S
  set x : K := ((a : Kˣ) : K)
  have hx : x ≠ 0 := Units.ne_zero _
  let f : InfinitePlace K ⊕ FinitePlace K → ℝ := fun v ↦
    Sum.elim (fun w x ↦ w x ^ w.mult) (fun v x ↦ v x) v x
  have hf : ∀ v, f v ≠ 0 := by
    rintro (w | v)
    · exact pow_ne_zero _ ((map_ne_zero w).2 hx)
    · exact (map_ne_zero v).2 hx
  change ∑ v : S', Real.log (f v) = 0
  rw [Finset.sum_coe_sort S' (fun v ↦ Real.log (f v)), ← Real.log_prod fun v _ ↦ hf v]
  suffices h : ∏ v ∈ S', f v = 1 by rw [h, Real.log_one]
  have hleft : S'.toLeft = Finset.univ := by
    ext w
    simp only [Finset.mem_toLeft, Finset.mem_univ, iff_true]
    exact hS w
  have hfin : ∏ᶠ w : FinitePlace K, w x = ∏ w ∈ S'.toRight, w x := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦ ?_
    by_contra hwS
    refine hw ?_
    have hv : w.maximalIdeal ∉
        {v : HeightOneSpectrum (𝓞 K) | Place.finitePlace (FinitePlace.mk v) ∈ S} := by
      intro h
      have h' : Place.finitePlace (FinitePlace.mk w.maximalIdeal) ∈ S := h
      rw [FinitePlace.mk_maximalIdeal] at h'
      exact hwS (Finset.mem_toRight.2 h')
    change w x = 1
    rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply, FinitePlace.norm_embedding',
      a.property _ hv, map_one, NNReal.coe_one]
  have hpf := prod_abs_eq_one hx
  rw [hfin] at hpf
  rw [← Finset.toLeft_disjSum_toRight (u := S'), Finset.prod_disjSum, hleft]
  exact hpf

/-- **Dirichlet's $S$-unit theorem.** Let $K$ be a number field and $S$ a finite set of places of
$K$ containing every infinite place. Let $U(S)$ be the group of $S$-units, the elements
$a \in K^\times$ with $\mathrm{ord}_{\mathfrak{p}}(a) = 0$ for every finite place
$\mathfrak{p} \notin S$, and let $\mu(K)$ be the group of roots of unity in $K$, the torsion
subgroup of $K^\times$. Then $U(S)$ is finitely generated, its torsion subgroup is $\mu(K)$, and
its rank is $|S| - 1$. For $a \in U(S)$ let
$\lambda(a) = (\log |a|_v)_{v \in S} \in \mathbb{R}^S$, where $|a|_v$ is the normalized absolute
value: $|a|_v = |a|_w^{m_w}$ at an infinite place $w$, with $|\cdot|_w$ the absolute value induced
by an embedding of $K$ into $\mathbb{C}$ and $m_w = 1$ if $w$ is real and $m_w = 2$ if $w$ is
complex, and $|a|_v = N(\mathfrak{p}_v)^{-\mathrm{ord}_{\mathfrak{p}_v}(a)}$ at a finite place $v$
with prime ideal $\mathfrak{p}_v$ of norm $N(\mathfrak{p}_v)$. Then $\lambda(a) = 0$ if and only
if $a \in \mu(K)$, and the image of $\lambda$ is a full lattice in the hyperplane
$H = \{x \in \mathbb{R}^S : \sum_{v \in S} x_v = 0\}$: it is the subgroup generated by $|S| - 1$
vectors of $H$ that are linearly independent over $\mathbb{R}$, which form a basis of $H$.

Since $S$ contains an infinite place, $|S| \ge 1$, so the natural-number subtraction $|S| - 1$ is
not truncated.

Source: J. S. Milne, *Algebraic Number Theory*, version 3.08 (2020), Theorem 5.11 (the rank) and
the sentence before it (the torsion subgroup), and Proposition 5.8 and Theorem 5.9 (the
logarithmic image for $S$ the set of infinite places); J. S. Milne, *Class Field Theory*, version
4.03 (2020), Section VII.3 (the logarithmic image is a lattice in the hyperplane) and Section VII.6
($U(S) \approx \mathbb{Z}^{|S| - 1} \times U(S)_{\mathrm{tors}}$). -/
theorem dirichlet_sUnit_theorem (S : Finset (Place K))
    (hS : ∀ w : InfinitePlace K, Place.infinitePlace w ∈ S) :
    let U : Subgroup Kˣ :=
      {v : HeightOneSpectrum (𝓞 K) | Place.finitePlace (FinitePlace.mk v) ∈ S}.unit K
    let absValue : Place K → K → ℝ := Sum.elim (fun w x ↦ w x ^ w.mult) fun v x ↦ v x
    let logMap : U → S → ℝ := fun a v ↦ Real.log (absValue v ((a : Kˣ) : K))
    Group.FG U ∧ (CommGroup.torsion U).map U.subtype = CommGroup.torsion Kˣ ∧
      Module.finrank ℤ (Additive U) = S.card - 1 ∧
      (∀ a : U, logMap a = 0 ↔ (a : Kˣ) ∈ CommGroup.torsion Kˣ) ∧
      ∃ b : Fin (S.card - 1) → S → ℝ, LinearIndependent ℝ b ∧ (∀ i, ∑ v, b i v = 0) ∧
        Set.range logMap = Submodule.span ℤ (Set.range b) := by
  classical
  let S' : Finset (InfinitePlace K ⊕ FinitePlace K) := S
  let T := S'.toRight
  have hT (p) (hp : p ∈ T) : Place.finitePlace p ∈ S := Finset.mem_toRight.mp hp
  have hleft : S'.toLeft = Finset.univ := Finset.eq_univ_of_forall fun w ↦
    Finset.mem_toLeft.mpr (hS w)
  have hc := Finset.card_toLeft_add_card_toRight (u := S')
  rw [hleft, Finset.card_univ] at hc
  have hpos := Fintype.card_pos (α := InfinitePlace K)
  have hrank : Units.rank K + T.card = S.card - 1 := by
    change Fintype.card (InfinitePlace K) - 1 + S'.toRight.card = S'.card - 1
    omega
  have hset : {v : HeightOneSpectrum (𝓞 K) | Place.finitePlace (FinitePlace.mk v) ∈ S} =
      {v : HeightOneSpectrum (𝓞 K) | FinitePlace.mk v ∈ T} := by
    ext; exact Finset.mem_toRight.symm
  have hsum := log_sum_zero S hS
  have htors := torsion_le_sUnits S
  rw [hset] at hsum htors
  dsimp only
  rw [hset]
  obtain ⟨hfin, hr, b, hb, hspan⟩ := hrank ▸ stages S hS T hT
  refine ⟨GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp hfin), ?_, hr,
    kernel_log S hS T hT, b, hb, ?_, ?_⟩
  · refine le_antisymm (CommGroup.map_torsion_le _) (fun x hx ↦ ?_)
    let u : sUnits T := ⟨x, htors hx⟩
    refine ⟨u, ?_, rfl⟩
    rw [← CommGroup.comap_torsion_of_injective (sUnits T).subtype_injective]
    exact hx
  · intro i
    have hi := hspan ▸ Submodule.subset_span (R := ℤ) (Set.mem_range_self i)
    obtain ⟨x, hx⟩ := (show b i ∈ LinearMap.range (sLog S T) from hi)
    exact hx ▸ hsum x.toMul
  · exact congrArg SetLike.coe hspan

end NumberField
