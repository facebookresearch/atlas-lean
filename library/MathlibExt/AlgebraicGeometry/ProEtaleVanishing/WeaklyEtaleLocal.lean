/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Henselian
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Bezout
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Algebra.Algebra.Epi
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.Pure
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Valuation.LocalSubring
import MathlibExt.Algebra.TensorProduct.Domain
import MathlibExt.RingTheory.Henselian.IdempotentLifting

/-!
# Weakly étale local algebras over strictly henselian local rings

A weakly étale local homomorphism from a strictly henselian local ring to a
local ring is an isomorphism.
-/

@[expose] public section

open TensorProduct

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

section Flatness

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

-- If `S` is flat over `S ⊗[R] S`, every element of the kernel of multiplication is a multiple of
-- itself by an element of that kernel.
theorem exists_mul_eq_of_flat_lmul' (h : (Algebra.TensorProduct.lmul' R (S := S)).Flat)
    (x : S ⊗[R] S) (hx : Algebra.TensorProduct.lmul' R (S := S) x = 0) :
    ∃ e : S ⊗[R] S, Algebra.TensorProduct.lmul' R (S := S) e = 0 ∧ x * e = x := by
  algebraize [(Algebra.TensorProduct.lmul' R (S := S)).toRingHom]
  have hμ : ∀ z : S ⊗[R] S, algebraMap (S ⊗[R] S) S z =
    Algebra.TensorProduct.lmul' R (S := S) z := fun _ ↦ rfl
  have h1 : ∑ i : Fin 1, (fun _ ↦ x) i • (fun _ ↦ (1 : S)) i = 0 := by
    simp only [Finset.univ_unique, Finset.sum_singleton, Algebra.smul_def, mul_one]
    exact hx
  obtain ⟨κ, a, y, hy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h1
  refine ⟨1 - ∑ j, a 0 j * (y j ⊗ₜ[R] 1), ?_, ?_⟩
  · have h2 := hy 0
    simp only [Algebra.smul_def, hμ] at h2
    simp only [map_sub, map_one, map_sum, map_mul, Algebra.TensorProduct.lmul'_apply_tmul, mul_one]
    rw [← h2, sub_self]
  · have h3 : ∀ j, x * a 0 j = 0 := fun j ↦ by simpa using ha j
    rw [mul_sub, mul_one, Finset.mul_sum]
    simp only [← mul_assoc, h3, zero_mul, Finset.sum_const_zero, sub_zero]

-- A simultaneous version of `exists_mul_eq_of_flat_lmul'`.
theorem exists_forall_mul_eq_of_flat_lmul' (h : (Algebra.TensorProduct.lmul' R (S := S)).Flat)
    {ι : Type*} (s : Finset ι) (x : ι → S ⊗[R] S)
    (hx : ∀ i ∈ s, Algebra.TensorProduct.lmul' R (S := S) (x i) = 0) :
    ∃ e : S ⊗[R] S, Algebra.TensorProduct.lmul' R (S := S) e = 0 ∧ ∀ i ∈ s, x i * e = x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, map_zero _, by simp⟩
  | insert i s _ ih =>
    obtain ⟨e, he, hs⟩ := ih fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)
    obtain ⟨e', he', hi⟩ := exists_mul_eq_of_flat_lmul' h (x i) (hx i (Finset.mem_insert_self _ _))
    refine ⟨e + e' - e * e', by simp [he, he'], fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · linear_combination (1 - e) * hi
    · linear_combination (1 - e') * hs j hj

-- If `S` is flat over `S ⊗[R] S`, an `S`-module that is flat over `R` is flat over `S`.
theorem flat_of_flat_lmul' (h : (Algebra.TensorProduct.lmul' R (S := S)).Flat)
    (N : Type*) [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [Module.Flat R N] : Module.Flat S N := by
  classical
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx ↦ ?_
  -- the action of `S ⊗ S` on `S ⊗ N`
  let Φ : S ⊗[R] S →ₐ[R] Module.End R (S ⊗[R] N) :=
    (Module.endTensorEndAlgHom (R := R) (A := R) (M := S) (N := N)).comp
      (Algebra.TensorProduct.map (Algebra.lmul R S) (Algebra.lsmul R R N))
  have hΦ : ∀ a b s n, Φ (a ⊗ₜ b) (s ⊗ₜ n) = (a * s) ⊗ₜ (b • n) := fun a b s n ↦ rfl
  obtain ⟨e, he, hxe⟩ := exists_forall_mul_eq_of_flat_lmul' h Finset.univ
    (fun i ↦ f i ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] f i) (fun i _ ↦ by simp)
  let t : S ⊗[R] N := ∑ i, f i ⊗ₜ x i
  have ht : t = ∑ i, Φ (f i ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] f i) (1 ⊗ₜ x i) := by
    simp only [map_sub, LinearMap.sub_apply, hΦ, mul_one, one_smul, Finset.sum_sub_distrib,
      ← tmul_sum, hfx, tmul_zero, sub_zero]
    rfl
  have ht' : Φ e t = t := by
    conv_lhs => rw [ht]
    rw [map_sum, ht]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_apply_eq_comp, ← map_mul, mul_comm, hxe i (Finset.mem_univ i)]
  obtain ⟨T, rfl⟩ := TensorProduct.exists_finset e
  have hμ : ∑ p ∈ T, p.1 * p.2 = 0 := by simpa using he
  let m : Fin l ⊕ (Fin l × T) → S := Sum.elim f fun p ↦ -(p.2.1.1 * f p.1)
  let n : Fin l ⊕ (Fin l × T) → N := Sum.elim x fun p ↦ p.2.1.2 • x p.1
  have hmn : ∑ i, m i ⊗ₜ n i = (0 : S ⊗[R] N) := by
    rw [Fintype.sum_sum_type]
    simp only [m, n, Sum.elim_inl, Sum.elim_inr, neg_tmul, Finset.sum_neg_distrib]
    rw [add_neg_eq_zero, Fintype.sum_prod_type]
    refine Eq.trans ht'.symm ?_
    simp only [t, map_sum, LinearMap.sum_apply, hΦ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Finset.sum_coe_sort T fun p ↦ (p.1 * f i) ⊗ₜ[R] (p.2 • x i)).symm
  obtain ⟨K, c, y, hy, hc⟩ := vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective R
    (Module.Flat.rTensor_preserves_injective_linearMap (M := N) _
      (Submodule.injective_subtype _)) hmn
  refine ⟨K, fun i j ↦ algebraMap R S (c (.inl i) j) -
    ∑ p : T, p.1.1 * algebraMap R S (c (.inr (i, p)) j), y, fun i ↦ ?_, fun j ↦ ?_⟩
  · have h1 : x i = ∑ j, c (.inl i) j • y j := hy (.inl i)
    have h2 : ∀ p : T, p.1.2 • x i = ∑ j, c (.inr (i, p)) j • y j := fun p ↦ hy (.inr (i, p))
    have h3 : ∑ p : T, p.1.1 • p.1.2 • x i = 0 := by
      simp only [smul_smul, ← Finset.sum_smul]
      rw [Finset.sum_coe_sort T fun p ↦ p.1 * p.2, hμ, zero_smul]
    simp only [sub_smul, Finset.sum_sub_distrib, algebraMap_smul, ← h1, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, ← h2, h3, sub_zero]
  · have h1 := hc j
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h1
    simp only [m, Sum.elim_inl, Sum.elim_inr, Algebra.smul_def] at h1
    refine Eq.trans ?_ h1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_sub, sub_eq_add_neg, mul_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring

-- If `S` is flat over `S ⊗[R] S`, the kernel of multiplication is `0` as soon as it is contained in
-- every prime ideal.
theorem isEpi_of_flat_lmul' (h : (Algebra.TensorProduct.lmul' R (S := S)).Flat)
    (hP : ∀ P : Ideal (S ⊗[R] S), P.IsPrime → ∀ s : S, s ⊗ₜ[R] (1 : S) - 1 ⊗ₜ[R] s ∈ P) :
    Algebra.IsEpi R S := by
  rw [Algebra.isEpi_iff_forall_one_tmul_eq]
  intro s
  obtain ⟨e, he, hse⟩ := exists_mul_eq_of_flat_lmul' h (s ⊗ₜ[R] (1 : S) - 1 ⊗ₜ[R] s) (by simp)
  have hker : ∀ P : Ideal (S ⊗[R] S), P.IsPrime →
      RingHom.ker (Algebra.TensorProduct.lmul' R (S := S)) ≤ P := by
    intro P hPp
    have h1 := KaehlerDifferential.span_range_eq_ideal R S
    change RingHom.ker (Algebra.TensorProduct.lmul' R (S := S)) ≤ P
    refine h1.symm.le.trans (Ideal.span_le.2 ?_)
    rintro _ ⟨s, rfl⟩
    have h2 := P.neg_mem (hP P hPp s)
    rwa [neg_sub] at h2
  have hu : IsUnit (1 - e) := by
    by_contra hu
    obtain ⟨M, hM, heM⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.2 hu)
    have h1 : e ∈ M := hker M hM.isPrime he
    exact hM.ne_top (M.eq_top_iff_one.2 (by simpa using M.add_mem heM h1))
  have h2 : (s ⊗ₜ[R] (1 : S) - 1 ⊗ₜ[R] s) * (1 - e) = 0 := by rw [mul_sub, mul_one, hse, sub_self]
  exact (sub_eq_zero.1 (hu.mul_left_eq_zero.1 h2)).symm

-- A faithfully flat epimorphism of commutative rings is an isomorphism.
theorem bijective_algebraMap_of_isEpi [Module.FaithfullyFlat R S] [h : Algebra.IsEpi R S] :
    Function.Bijective (algebraMap R S) := by
  refine ⟨FaithfulSMul.algebraMap_injective R S, fun s ↦ ?_⟩
  have h1 := (Algebra.isEpi_iff_forall_one_tmul_eq R S).1 h s
  exact (Algebra.IsEffective.of_faithfullyFlat R S s).1
    (by rw [Algebra.TensorProduct.includeLeftSubRight_apply, h1, sub_self])

-- Over an algebraically closed field `K`, a nonzero algebra `F` without nontrivial idempotents
-- which is flat over `F ⊗[K] F` is `K`.
theorem bijective_algebraMap_of_isAlgClosed {K F : Type*} [Field K] [IsAlgClosed K] [CommRing F]
    [Algebra K F] [Nontrivial F] (h : (Algebra.TensorProduct.lmul' K (S := F)).Flat)
    (hF : ∀ e : F, IsIdempotentElem e → e = 0 ∨ e = 1) : Function.Bijective (algebraMap K F) := by
  have hfield : IsField F := by
    refine ⟨exists_pair_ne F, mul_comm, fun {x} hx ↦ ?_⟩
    have : (Ideal.span {x}).Pure := flat_of_flat_lmul' h (F ⧸ Ideal.span {x})
    obtain ⟨e, he, hxe⟩ := Ideal.exists_eq_mul_of_pure (Ideal.mem_span_singleton_self x)
    obtain ⟨f, rfl⟩ := Ideal.mem_span_singleton'.1 he
    rcases hF (f * x) (by unfold IsIdempotentElem; linear_combination (-f) * hxe) with h0 | h1
    · rw [h0, mul_zero] at hxe
      exact absurd hxe hx
    · exact ⟨f, by rw [mul_comm, h1]⟩
  let _ : Field F := hfield.toField
  have : IsDomain (F ⊗[K] F) := Algebra.TensorProduct.isDomain_of_isAlgClosed_of_field F F
  have : Algebra.IsEpi K F := by
    rw [Algebra.isEpi_iff_forall_one_tmul_eq]
    intro s
    obtain ⟨e, he, hse⟩ := exists_mul_eq_of_flat_lmul' h (s ⊗ₜ[K] (1 : F) - 1 ⊗ₜ[K] s) (by simp)
    have h1 : (s ⊗ₜ[K] (1 : F) - 1 ⊗ₜ[K] s) * (1 - e) = 0 := by
      rw [mul_sub, mul_one, hse, sub_self]
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact (sub_eq_zero.1 h2).symm
    · have h3 := congrArg (Algebra.TensorProduct.lmul' K (S := F)) h2
      rw [map_sub, he, map_one, map_zero, sub_zero] at h3
      exact absurd h3 one_ne_zero
  exact bijective_algebraMap_of_isEpi

-- Over a separably closed field `K`, a nonzero algebra `F` without nontrivial idempotents which is
-- flat over `F ⊗[K] F` is `K`.
theorem bijective_algebraMap_of_isSepClosed {K F : Type*} [Field K] [IsSepClosed K] [CommRing F]
    [Algebra K F] [Nontrivial F] [Algebra.WeaklyEtale K F]
    (hF : ∀ e : F, IsIdempotentElem e → e = 0 ∨ e = 1) : Function.Bijective (algebraMap K F) := by
  let Ω := AlgebraicClosure K
  have : IsPurelyInseparable K Ω := inferInstance
  have hinj : Function.Injective (algebraMap F (F ⊗[K] Ω)) :=
    FaithfulSMul.algebraMap_injective F (F ⊗[K] Ω)
  have hidem : ∀ e : Ω ⊗[K] F, IsIdempotentElem e → e = 0 ∨ e = 1 := by
    intro e he
    let c : Ω ⊗[K] F ≃ₐ[K] F ⊗[K] Ω := Algebra.TensorProduct.comm K Ω F
    have hc : IsIdempotentElem (c e) := he.map c
    obtain ⟨n, hn, f, hf⟩ := IsPurelyInseparable.exists_pow_mem_range_tensorProduct (c e)
    rw [hc.pow_eq hn.ne'] at hf
    have hf' : IsIdempotentElem f := by
      apply hinj
      rw [map_mul, hf, hc]
    rcases hF f hf' with rfl | rfl
    · left
      rw [map_zero] at hf
      exact (map_eq_zero_iff c c.injective).1 hf.symm
    · right
      rw [map_one] at hf
      exact (map_eq_one_iff c c.injective).1 hf.symm
  have h1 : Function.Bijective (algebraMap Ω (Ω ⊗[K] F)) :=
    bijective_algebraMap_of_isAlgClosed (Algebra.WeaklyEtale.flat_lmul' Ω (Ω ⊗[K] F)) hidem
  exact Module.FaithfullyFlat.bijective_of_tensorProduct h1

end Flatness

section Semihereditary

-- If every finitely generated ideal of `V` is principal and every annihilator is generated by an
-- idempotent, then submodules of flat modules are flat.
theorem flat_submodule_of_isBezout {V : Type*} [CommRing V] [IsBezout V]
    (hpp : ∀ a : V, ∃ ε : V, ε * a = a ∧ ∀ b, a * b = 0 → ε * b = 0) {M : Type*} [AddCommGroup M]
    [Module V M] [Module.Flat V M] (N : Submodule V M) : Module.Flat V N := by
  classical
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx ↦ ?_
  obtain ⟨a, ha⟩ := IsBezout.isPrincipal_of_FG (Ideal.span (Set.range f))
    ⟨Finset.univ.image f, by simp⟩
  have hf : ∀ i, ∃ d, f i = d * a := fun i ↦ by
    have h1 : f i ∈ Ideal.span (Set.range f) := Ideal.subset_span ⟨i, rfl⟩
    rw [ha] at h1
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h1
    exact ⟨d, hd.symm⟩
  choose d hd using hf
  obtain ⟨c, hc⟩ : ∃ c : Fin l → V, ∑ i, c i * f i = a := by
    have h1 : a ∈ Ideal.span (Set.range f) := by
      rw [ha]
      exact Submodule.mem_span_singleton_self a
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun V).1 h1
    exact ⟨c, hc⟩
  obtain ⟨ε, hε, hε'⟩ := hpp a
  -- the element `n = ∑ d i • x i` is killed by `a`, hence by `ε`
  have hn : a • (∑ i, d i • (x i : M)) = 0 := by
    have h1 := congrArg Subtype.val hfx
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] at h1
    rw [Finset.smul_sum, ← h1]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, hd i, mul_comm]
  have hn' : ε • (∑ i, d i • (x i : M)) = 0 := by
    have h1 : ∑ i : Fin 1, (fun _ ↦ a) i • (fun _ ↦ ∑ i, d i • (x i : M)) i = 0 := by
      simpa using hn
    obtain ⟨κ, b, y, hy, hb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h1
    have hy0 : ∑ i, d i • (x i : M) = ∑ j, b 0 j • y j := hy 0
    rw [hy0, Finset.smul_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_smul, hε' _ (by simpa using hb j), zero_smul]
  refine ⟨l, fun i j ↦ (if i = j then 1 else 0) - ε * c i * d j, x, fun i ↦ ?_, fun j ↦ ?_⟩
  · apply Subtype.ext
    simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, AddSubgroupClass.coe_sub]
    have h1 : ∑ j, (ε * c i * d j) • x j = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
      have h2 : ∀ j, (ε * c i * d j) • (x j : M) = c i • ε • d j • (x j : M) := fun j ↦ by
        rw [smul_smul, smul_smul]
        congr 1
        ring
      simp only [h2, ← Finset.smul_sum, hn', smul_zero]
    rw [h1]
    simp
  · simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h1 : ∑ i, f i * (ε * c i * d j) = ε * (∑ i, c i * f i) * d j := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, hc, hε, hd j]
    ring

-- Products of valuation rings are Bézout.
scoped instance isBezout_pi {ι : Type*} (V : ι → Type*) [∀ i, CommRing (V i)] [∀ i, IsDomain (V i)]
    [∀ i, ValuationRing (V i)] : IsBezout (∀ i, V i) := by
  classical
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro a b
  have h : ∀ i, ∃ s t u v : V i, a i = (s * a i + t * b i) * u ∧ b i = (s * a i + t * b i) * v := by
    intro i
    rcases ValuationRing.dvd_total (a i) (b i) with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact ⟨1, 0, 1, c, by ring, by rw [hc]; ring⟩
    · exact ⟨0, 1, c, 1, by rw [hc]; ring, by ring⟩
  choose s t u v hu hv using h
  refine ⟨s * a + t * b, le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)⟩
  · rintro x (rfl | rfl)
    · exact Ideal.mem_span_singleton'.2 ⟨u, funext fun i ↦ (mul_comm _ _).trans (hu i).symm⟩
    · exact Ideal.mem_span_singleton'.2 ⟨v, funext fun i ↦ (mul_comm _ _).trans (hv i).symm⟩
  · rintro x rfl
    exact Ideal.mem_span_pair.2 ⟨s, t, rfl⟩

-- In a product of domains every annihilator is generated by an idempotent.
theorem exists_support_pi {ι : Type*} (V : ι → Type*) [∀ i, CommRing (V i)] [∀ i, IsDomain (V i)]
    (a : ∀ i, V i) : ∃ ε : ∀ i, V i, ε * a = a ∧ ∀ b, a * b = 0 → ε * b = 0 := by
  classical
  refine ⟨fun i ↦ if a i = 0 then 0 else 1, funext fun i ↦ ?_, fun b hb ↦ funext fun i ↦ ?_⟩
  · by_cases h : a i = 0 <;> simp [h]
  · by_cases h : a i = 0
    · simp [h]
    · have h1 : a i * b i = 0 := congrFun hb i
      simp [h, (mul_eq_zero.1 h1).resolve_left h]

end Semihereditary

section Idempotents

-- Let `V` be a ring in which submodules of flat modules are flat, `R` a weakly étale `V`-algebra
-- and `T` a flat epimorphic extension of `R`. Then idempotents of `T` come from `R`.
theorem mem_range_of_isIdempotentElem {V R T : Type*} [CommRing V] [IsBezout V]
    (hpp : ∀ a : V, ∃ ε : V, ε * a = a ∧ ∀ b, a * b = 0 → ε * b = 0) [CommRing R] [CommRing T]
    [Algebra V R] [Algebra R T] [Algebra V T] [IsScalarTower V R T]
    (h : (Algebra.TensorProduct.lmul' V (S := R)).Flat) [Module.Flat V T] [Module.Flat R T]
    [hT : Algebra.IsEpi R T] (e : T) (he : IsIdempotentElem e) :
    e ∈ Set.range (algebraMap R T) := by
  let N : Subalgebra R T := Algebra.adjoin R {e}
  have hint : IsIntegral R e := ⟨Polynomial.X ^ 2 - Polynomial.X,
    Polynomial.monic_X_pow_sub
      ((Polynomial.degree_X_le (R := R)).trans_lt (by exact_mod_cast Nat.one_lt_two)), by
      simp [pow_two, he.eq]⟩
  have : Module.Finite R N := Algebra.finite_adjoin_simple_of_isIntegral hint
  have h1 : Module.Flat V ((Subalgebra.toSubmodule N).restrictScalars V) :=
    flat_submodule_of_isBezout hpp _
  have : Module.Flat V N := h1
  have : Module.Flat R N := flat_of_flat_lmul' h N
  have hepi : Algebra.IsEpi R N := by
    refine ⟨fun x y hxy ↦ ?_⟩
    have h2 : Function.Injective (TensorProduct.map N.val.toLinearMap N.val.toLinearMap) :=
      TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective Subtype.val_injective
    apply h2
    apply hT.injective_lift_mul
    have h3 : ∀ z : N ⊗[R] N, TensorProduct.lift (LinearMap.mul R T)
        (TensorProduct.map N.val.toLinearMap N.val.toLinearMap z) =
          N.val (TensorProduct.lift (LinearMap.mul R N) z) := by
      intro z
      induction z with
      | tmul a b => simp
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [h3, h3, hxy]
  obtain ⟨r, hr⟩ := Algebra.isEpi_iff_surjective_algebraMap_of_finite.1 hepi
    ⟨e, Algebra.self_mem_adjoin_singleton R e⟩
  exact ⟨r, congrArg Subtype.val hr⟩

-- Base change of an epimorphism of rings.
theorem isEpi_tensorProduct {V R Λ : Type*} [CommRing V] [CommRing R] [CommRing Λ] [Algebra V R]
    [Algebra V Λ] [h : Algebra.IsEpi V Λ] : Algebra.IsEpi R (R ⊗[V] Λ) := by
  rw [Algebra.isEpi_iff_forall_one_tmul_eq] at h ⊢
  intro a
  induction a with
  | add a b ha hb => rw [tmul_add, add_tmul, ha, hb]
  | tmul r l =>
    let φ : Λ ⊗[V] Λ →ₐ[V] (R ⊗[V] Λ) ⊗[R] (R ⊗[V] Λ) :=
      Algebra.TensorProduct.lift
        ((Algebra.TensorProduct.includeLeft (S := V)).comp
          (Algebra.TensorProduct.includeRight : Λ →ₐ[V] R ⊗[V] Λ))
        ((Algebra.TensorProduct.includeRight.restrictScalars V).comp
          (Algebra.TensorProduct.includeRight : Λ →ₐ[V] R ⊗[V] Λ))
        (fun _ _ ↦ Commute.all _ _)
    have h1 := congrArg φ (h l)
    simp only [φ, Algebra.TensorProduct.lift_tmul, map_one, one_mul, mul_one] at h1
    have h2 : (r ⊗ₜ[V] l : R ⊗[V] Λ) = r • (1 ⊗ₜ[V] l) := by simp [smul_tmul']
    rw [h2, tmul_smul, ← smul_tmul']
    exact congrArg (r • ·) h1

-- A localization is an epimorphism of rings.
theorem isEpi_of_isLocalization {V Λ : Type*} [CommRing V] [CommRing Λ] [Algebra V Λ]
    (M : Submonoid V) [IsLocalization M Λ] : Algebra.IsEpi V Λ := by
  rw [Algebra.isEpi_iff_forall_one_tmul_eq]
  intro l
  obtain ⟨⟨v, s⟩, hs⟩ := IsLocalization.surj M l
  obtain ⟨u, hu⟩ := IsLocalization.map_units Λ s
  have h1 : l = v • (↑u⁻¹ : Λ) := by
    rw [Algebra.smul_def, ← hs, ← hu, mul_assoc, Units.mul_inv, mul_one]
  have h2 : (s : V) • (↑u⁻¹ : Λ) = 1 := by rw [Algebra.smul_def, ← hu, Units.mul_inv]
  calc (1 : Λ) ⊗ₜ[V] l = (v • (1 : Λ)) ⊗ₜ[V] (↑u⁻¹ : Λ) := by rw [smul_tmul, ← h1]
    _ = ((s : V) • l) ⊗ₜ[V] (↑u⁻¹ : Λ) := by
        rw [Algebra.smul_def, mul_one, Algebra.smul_def, mul_comm, hs]
    _ = l ⊗ₜ[V] 1 := by rw [smul_tmul, h2]

-- Let `A → V → Λ` be ring maps such that submodules of flat `V`-modules are flat and `V → Λ` is a
-- flat epimorphism, let `L ⟶ Λ` be a map of `A`-algebras such that `A` is the preimage of `V`, and
-- let `B` be a weakly étale `A`-algebra. Then idempotents of `L ⊗[A] B` come from `B`.
theorem exists_of_isIdempotentElem_of_preimage {A V Λ L B : Type*} [CommRing A] [CommRing V]
    [CommRing Λ] [CommRing L] [CommRing B] [Algebra A V] [Algebra V Λ] [Algebra A Λ]
    [IsScalarTower A V Λ] [Algebra A L] [Algebra A B] [Algebra.WeaklyEtale A B] [IsBezout V]
    (hpp : ∀ a : V, ∃ ε : V, ε * a = a ∧ ∀ b, a * b = 0 → ε * b = 0) [Module.Flat V Λ]
    [Algebra.IsEpi V Λ] (diag : L →ₐ[A] Λ)
    (hdiag : ∀ l, diag l ∈ (algebraMap V Λ).range → l ∈ (algebraMap A L).range)
    (e : L ⊗[A] B) (he : IsIdempotentElem e) : ∃ b : B, (1 : L) ⊗ₜ[A] b = e := by
  have : Algebra.IsEpi (V ⊗[A] B) ((V ⊗[A] B) ⊗[V] Λ) := isEpi_tensorProduct
  have : Module.Flat V ((V ⊗[A] B) ⊗[V] Λ) := Module.Flat.trans _ (V ⊗[A] B) _
  let j : L ⊗[A] B →ₐ[A] (V ⊗[A] B) ⊗[V] Λ := Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeRight : Λ →ₐ[V] (V ⊗[A] B) ⊗[V] Λ).restrictScalars A).comp
      diag)
    (((Algebra.TensorProduct.includeLeft : V ⊗[A] B →ₐ[V] (V ⊗[A] B) ⊗[V] Λ).restrictScalars
      A).comp (Algebra.TensorProduct.includeRight : B →ₐ[A] V ⊗[A] B))
    (fun _ _ ↦ Commute.all _ _)
  have hj : ∀ l b, j (l ⊗ₜ b) = ((1 : V) ⊗ₜ[A] b : V ⊗[A] B) ⊗ₜ[V] diag l := by
    intro l b
    simp only [j, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
      AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one]
  obtain ⟨r, hr⟩ := mem_range_of_isIdempotentElem (V := V) (R := V ⊗[A] B)
    (T := (V ⊗[A] B) ⊗[V] Λ) hpp (Algebra.WeaklyEtale.flat_lmul' _ _) (j e) (he.map j)
  let P : Submodule V Λ := LinearMap.range (Algebra.linearMap V Λ)
  let σ : (V ⊗[A] B) ⊗[V] Λ →ₗ[V] (Λ ⧸ P) ⊗[A] B :=
    (AlgebraTensorModule.cancelBaseChange A V V (Λ ⧸ P) B).toLinearMap ∘ₗ
      (TensorProduct.comm V (V ⊗[A] B) (Λ ⧸ P)).toLinearMap ∘ₗ LinearMap.lTensor _ P.mkQ
  let ψ : L →ₗ[A] (Λ ⧸ P) := (P.mkQ.restrictScalars A) ∘ₗ diag.toLinearMap
  have hσ : ∀ z, σ (j z) = LinearMap.rTensor B ψ z := by
    intro z
    induction z with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul l b =>
      rw [hj]
      simp only [σ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
        TensorProduct.comm_tmul, LinearMap.rTensor_tmul]
      rw [AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
      rfl
  have h0 : LinearMap.rTensor B ψ e = 0 := by
    rw [← hσ, ← hr]
    have h1 : P.mkQ (1 : Λ) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨1, (algebraMap V Λ).map_one⟩
    have h2 : algebraMap (V ⊗[A] B) ((V ⊗[A] B) ⊗[V] Λ) r = r ⊗ₜ[V] (1 : Λ) := rfl
    simp only [σ, LinearMap.comp_apply, h2, LinearMap.lTensor_tmul, h1, tmul_zero, map_zero]
  have hex : Function.Exact (Algebra.linearMap A L) ψ := by
    intro l
    constructor
    · intro hl
      obtain ⟨v, hv⟩ : diag l ∈ P := (Submodule.Quotient.mk_eq_zero P).1 hl
      exact hdiag l ⟨v, hv⟩
    · rintro ⟨a, rfl⟩
      refine (Submodule.Quotient.mk_eq_zero P).2 ⟨algebraMap A V a, ?_⟩
      change algebraMap V Λ (algebraMap A V a) = diag (algebraMap A L a)
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  obtain ⟨w, hw⟩ := (Module.Flat.rTensor_exact B hex e).1 h0
  refine ⟨TensorProduct.lid A B w, ?_⟩
  rw [← hw]
  clear hw
  induction w with
  | add a b ha hb => rw [map_add, tmul_add, map_add, ha, hb]
  | tmul a b => simp [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, smul_tmul]

section Domain

variable {L : Type*} [Field L] {ι : Type*} (V : ι → ValuationSubring L)

-- The power `L ^ ι`, without the pointwise scalar actions.
def PowRing (ι L : Type*) : Type _ := ι → L

noncomputable instance instCommRingPowRing : CommRing (PowRing ι L) :=
  inferInstanceAs (CommRing (ι → L))

-- The inclusion of a product of valuation rings of `L` in a power of `L`.
abbrev valuationPiHom : (∀ i, V i) →+* PowRing ι L :=
  RingHom.pi fun i ↦ (V i).subtype.comp (Pi.evalRingHom _ i)

-- `L ^ ι` as an algebra over the product of the valuation rings.
noncomputable instance instAlgebraPowRing : Algebra (∀ i, V i) (PowRing ι L) :=
  (valuationPiHom V).toAlgebra

-- The elements of a product of valuation rings with no zero component.
def valuationPiSubmonoid : Submonoid (∀ i, V i) where
  carrier := {v | ∀ i, v i ≠ 0}
  one_mem' _ := one_ne_zero
  mul_mem' ha hb i := mul_ne_zero (ha i) (hb i)

theorem isLocalization_valuationPi :
    IsLocalization (valuationPiSubmonoid V) (PowRing ι L) := by
  have hinj : Function.Injective (algebraMap (∀ i, V i) (PowRing ι L)) := fun a b h ↦
    funext fun i ↦ Subtype.ext (congrFun h i)
  refine ⟨fun y ↦ ?_, fun z ↦ ?_, fun {x y} h ↦ ⟨1, by rw [hinj h]⟩⟩
  · exact (Pi.isUnit_iff (M := fun _ : ι ↦ L)).2 fun i ↦
      isUnit_iff_ne_zero.2 fun h ↦ y.2 i (Subtype.ext h)
  · have h : ∀ i, ∃ a b : V i, b ≠ 0 ∧ z i * b = a := fun i ↦ by
      rcases (V i).mem_or_inv_mem (z i) with h | h
      · exact ⟨⟨z i, h⟩, 1, one_ne_zero, by simp⟩
      · by_cases h0 : z i = 0
        · exact ⟨0, 1, one_ne_zero, by simp [h0]⟩
        · refine ⟨1, ⟨(z i)⁻¹, h⟩, fun h1 ↦ inv_ne_zero h0 (congrArg Subtype.val h1), ?_⟩
          simp [h0]
    choose a b hb hab using h
    exact ⟨⟨a, ⟨b, hb⟩⟩, funext hab⟩

-- If `A` is the intersection of the valuation rings `V i` in the field `L`, idempotents of `L ⊗[A]
-- B` come from `B` for every weakly étale `A`-algebra `B`.
theorem exists_of_isIdempotentElem_of_valuationPi {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A L] [Algebra A B] [Algebra.WeaklyEtale A B] [Algebra A (∀ i, V i)]
    (hAV : ∀ a i, ((algebraMap A (∀ i, V i) a i : V i) : L) = algebraMap A L a)
    (hA : ∀ l : L, (∀ i, l ∈ V i) → l ∈ (algebraMap A L).range)
    (e : L ⊗[A] B) (he : IsIdempotentElem e) : ∃ b : B, (1 : L) ⊗ₜ[A] b = e := by
  let _ : Algebra A (PowRing ι L) :=
    ((algebraMap (∀ i, V i) (PowRing ι L)).comp (algebraMap A (∀ i, V i))).toAlgebra
  have : IsScalarTower A (∀ i, V i) (PowRing ι L) := IsScalarTower.of_algebraMap_eq fun a ↦ rfl
  have hloc : IsLocalization (valuationPiSubmonoid V) (PowRing ι L) := isLocalization_valuationPi V
  have : Module.Flat (∀ i, V i) (PowRing ι L) := IsLocalization.flat _ (valuationPiSubmonoid V)
  have : Algebra.IsEpi (∀ i, V i) (PowRing ι L) :=
    isEpi_of_isLocalization (valuationPiSubmonoid V)
  let diag : L →ₐ[A] PowRing ι L :=
    { toRingHom := (RingHom.pi fun _ ↦ RingHom.id L : L →+* (ι → L))
      commutes' := fun a ↦ funext fun i ↦ (hAV a i).symm }
  refine exists_of_isIdempotentElem_of_preimage (V := ∀ i, V i) (Λ := PowRing ι L)
    (exists_support_pi fun i ↦ V i) diag (fun l hl ↦ hA l fun i ↦ ?_) e he
  obtain ⟨v, hv⟩ := hl
  have h3 : ((v i : V i) : L) = l := congrFun hv i
  rw [← h3]
  exact (v i).2

-- Let `A` be a domain, integrally closed in a field `L` containing it, and `B` a weakly étale
-- `A`-algebra. Then idempotents of `L ⊗[A] B` come from `B`.
theorem exists_of_isIdempotentElem_tensorProduct {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A L] [Algebra A B] [Algebra.WeaklyEtale A B]
    (hA : ∀ x : L, IsIntegral A x → x ∈ (algebraMap A L).range)
    (e : L ⊗[A] B) (he : IsIdempotentElem e) : ∃ b : B, (1 : L) ⊗ₜ[A] b = e := by
  classical
  let R₀ : Subring L := (algebraMap A L).range
  have hR₀ : IsIntegrallyClosedIn R₀ L := by
    rw [Subring.isIntegrallyClosedIn_iff]
    rintro x ⟨p, hp, hx⟩
    refine hA x ?_
    obtain ⟨q, hq, hq', hq''⟩ := Polynomial.lifts_and_degree_eq_and_monic
      ((Polynomial.map_surjective (algebraMap A L).rangeRestrict
        (algebraMap A L).rangeRestrict_surjective p).elim fun q hq ↦
          (Polynomial.mem_lifts p).2 ⟨q, hq⟩) hp
    refine ⟨q, hq'', ?_⟩
    rw [← hq, Polynomial.eval₂_map] at hx
    exact hx
  let ι := {x : L // x ∉ R₀}
  have hV : ∀ i : ι, ∃ V : ValuationSubring L, R₀ ≤ V.toSubring ∧ i.1 ∉ V := fun i ↦
    Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn i.2
  choose V hV₁ hV₂ using hV
  let _ : Algebra A (∀ i, V i) := (RingHom.pi fun i ↦
    (algebraMap A L).codRestrict (V i) fun a ↦ hV₁ i ⟨a, rfl⟩).toAlgebra
  exact exists_of_isIdempotentElem_of_valuationPi V (fun a i ↦ rfl) (fun l hl ↦ by
    by_contra hl'
    exact hV₂ ⟨l, hl'⟩ (hl ⟨l, hl'⟩)) e he

end Domain

end Idempotents

section Henselian

open IsLocalRing

-- An element of `I D` lies in `I S` for every large enough finitely generated subalgebra `S`.
theorem exists_finset_mem_map {A D : Type*} [CommRing A] [CommRing D] [Algebra A D] (I : Ideal A)
    (x : D) (hx : x ∈ I.map (algebraMap A D)) :
    ∃ T : Finset D, ∀ S : Subalgebra A D, (T : Set D) ⊆ S →
      ∃ y : S, (y : D) = x ∧ y ∈ I.map (algebraMap A S) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    exact ⟨∅, fun S _ ↦ ⟨algebraMap A S m, rfl, Ideal.mem_map_of_mem _ hm⟩⟩
  | zero => exact ⟨∅, fun S _ ↦ ⟨0, rfl, zero_mem _⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨T, hT⟩ := hx
    obtain ⟨T', hT'⟩ := hy
    refine ⟨T ∪ T', fun S hS ↦ ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at hS
    obtain ⟨u, rfl, hu⟩ := hT S hS.1
    obtain ⟨v, rfl, hv⟩ := hT' S hS.2
    exact ⟨u + v, rfl, add_mem hu hv⟩
  | smul c x _ hx =>
    obtain ⟨T, hT⟩ := hx
    refine ⟨insert c T, fun S hS ↦ ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff] at hS
    obtain ⟨u, rfl, hu⟩ := hT S hS.2
    exact ⟨⟨c, hS.1⟩ * u, rfl, Ideal.mul_mem_left _ _ hu⟩

-- Let `A` be a henselian local ring with maximal ideal `m` and `D` a domain integral over `A`. If
-- `a ^ 2 - a ∈ m D` then `a ∈ m D` or `1 - a ∈ m D`.
theorem mem_map_or_of_isIntegral {A D : Type*} [CommRing A] [HenselianLocalRing A] [CommRing D]
    [IsDomain D] [Algebra A D] [Algebra.IsIntegral A D] (a : D)
    (ha : a * a - a ∈ (maximalIdeal A).map (algebraMap A D)) :
    a ∈ (maximalIdeal A).map (algebraMap A D) ∨
      1 - a ∈ (maximalIdeal A).map (algebraMap A D) := by
  classical
  obtain ⟨T, hT⟩ := exists_finset_mem_map (maximalIdeal A) _ ha
  let S : Subalgebra A D := Algebra.adjoin A (insert a T : Finset D)
  have hTS : ((insert a T : Finset D) : Set D) ⊆ S := Algebra.subset_adjoin
  have : Module.Finite A S := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Finset.finite_toSet _) fun x _ ↦ Algebra.IsIntegral.isIntegral x
  obtain ⟨y, hy, hy'⟩ := hT S fun x hx ↦ hTS (by simp [Finset.mem_coe.1 hx])
  let a' : S := ⟨a, hTS (by simp)⟩
  have hya : y = a' * a' - a' := Subtype.ext hy
  have hmap : ∀ z : S, z ∈ (maximalIdeal A).map (algebraMap A S) →
      (z : D) ∈ (maximalIdeal A).map (algebraMap A D) := fun z hz ↦ by
    have h1 := Ideal.mem_map_of_mem S.val.toRingHom hz
    rw [Ideal.map_map] at h1
    exact h1
  obtain ⟨e, ⟨he, he'⟩, -⟩ := HenselianLocalRing.existsUnique_isIdempotentElem_mk_eq_of_moduleFinite
    (R := A) (S := S) (Ideal.Quotient.mk _ a') (by
      unfold IsIdempotentElem
      rw [← map_mul, Ideal.Quotient.eq, ← hya]
      exact hy')
  rw [Ideal.Quotient.eq] at he'
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 he with rfl | rfl
  · left
    have := hmap _ (neg_mem he')
    simpa [a'] using this
  · right
    have := hmap _ he'
    simpa [a'] using this

-- Let `A → B` be a weakly étale local homomorphism of local rings where the residue field of `A` is
-- separably closed. Then every element of `B` is congruent to an element of `A` modulo the
-- extension of the maximal ideal of `A`.
theorem exists_sub_mem_map {A B : Type*} [CommRing A] [IsLocalRing A]
    [IsSepClosed (ResidueField A)] [CommRing B] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Algebra.WeaklyEtale A B] (b : B) :
    ∃ a : A, b - algebraMap A B a ∈ (maximalIdeal A).map (algebraMap A B) := by
  have h1 : (maximalIdeal A).map (algebraMap A B) ≤ maximalIdeal B :=
    ((local_hom_tfae (algebraMap A B)).out 1 3).1 ‹_›
  let q : B →ₐ[A] B ⧸ (maximalIdeal A).map (algebraMap A B) := Ideal.Quotient.mkₐ A _
  let p : ResidueField A →ₐ[A] B ⧸ (maximalIdeal A).map (algebraMap A B) :=
    Ideal.Quotient.liftₐ (maximalIdeal A) (Algebra.ofId A _) fun a ha ↦
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)
  let φ : ResidueField A ⊗[A] B →ₐ[A] B ⧸ (maximalIdeal A).map (algebraMap A B) :=
    Algebra.TensorProduct.lift p q fun _ _ ↦ Commute.all _ _
  have : Nontrivial (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    Ideal.Quotient.nontrivial_iff.2 fun h ↦ (maximalIdeal.isMaximal B).ne_top
      (top_le_iff.1 (h ▸ h1))
  have : Nontrivial (ResidueField A ⊗[A] B) := φ.toRingHom.domain_nontrivial
  have hsurj : Function.Surjective
      (Algebra.TensorProduct.includeRight : B →ₐ[A] ResidueField A ⊗[A] B) := by
    intro z
    induction z with
    | add x y hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u + v, map_add _ _ _⟩
    | tmul x y =>
      obtain ⟨a, rfl⟩ := residue_surjective x
      refine ⟨a • y, ?_⟩
      rw [Algebra.TensorProduct.includeRight_apply, ← smul_tmul]
      congr 1
      exact (Algebra.smul_def _ _).trans (mul_one _)
  have : IsLocalRing (ResidueField A ⊗[A] B) := IsLocalRing.of_surjective'
    (Algebra.TensorProduct.includeRight : B →ₐ[A] ResidueField A ⊗[A] B).toRingHom hsurj
  obtain ⟨x, hx⟩ := (bijective_algebraMap_of_isSepClosed (K := ResidueField A)
    (F := ResidueField A ⊗[A] B) fun e he ↦ by
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with hu | hu
      · right
        have h2 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
        exact (sub_eq_zero.1 (hu.mul_right_eq_zero.1 h2)).symm
      · left
        have h2 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
        exact hu.mul_left_eq_zero.1 h2).2 (1 ⊗ₜ b)
  obtain ⟨a, rfl⟩ := residue_surjective x
  refine ⟨a, ?_⟩
  have h3 := congrArg φ hx
  rw [Algebra.TensorProduct.algebraMap_apply] at h3
  simp only [φ, Algebra.TensorProduct.lift_tmul, map_one, one_mul, mul_one] at h3
  exact Ideal.Quotient.eq.1 h3.symm

-- Let `A → B` be a weakly étale local homomorphism of local rings with `A` strictly henselian and
-- `D` a domain integral over `A`. Then `D ⊗[A] B` has only trivial idempotents.
theorem eq_zero_or_one_of_isIdempotentElem {A B D : Type*} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] [CommRing B] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Algebra.WeaklyEtale A B] [CommRing D] [IsDomain D]
    [Algebra A D] [Algebra.IsIntegral A D] (e : D ⊗[A] B) (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  have : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  let J : Ideal (D ⊗[A] B) := (maximalIdeal A).map (algebraMap A (D ⊗[A] B))
  have hJ : J = ((maximalIdeal A).map (algebraMap A D)).map (algebraMap D (D ⊗[A] B)) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hr : ∀ r ∈ (maximalIdeal A).map (algebraMap A B), (1 : D) ⊗ₜ[A] r ∈ J := fun r hr ↦ by
    have h1 := Ideal.mem_map_of_mem
      (Algebra.TensorProduct.includeRight : B →ₐ[A] D ⊗[A] B).toRingHom hr
    rw [Ideal.map_map] at h1
    have h2 : (Algebra.TensorProduct.includeRight : B →ₐ[A] D ⊗[A] B).toRingHom.comp
        (algebraMap A B) = algebraMap A (D ⊗[A] B) :=
      (Algebra.TensorProduct.includeRight : B →ₐ[A] D ⊗[A] B).comp_algebraMap
    rw [h2] at h1
    exact h1
  have hd : ∀ z : D ⊗[A] B, ∃ d : D, z - d ⊗ₜ[A] 1 ∈ J := by
    intro z
    induction z with
    | add x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      refine ⟨u + v, ?_⟩
      have h1 : x + y - (u + v) ⊗ₜ[A] (1 : B) = (x - u ⊗ₜ[A] 1) + (y - v ⊗ₜ[A] 1) := by
        rw [add_tmul]
        abel
      rw [h1]
      exact J.add_mem hu hv
    | tmul d b =>
      obtain ⟨a, ha⟩ := exists_sub_mem_map (A := A) b
      refine ⟨a • d, ?_⟩
      have h1 : d ⊗ₜ[A] b - (a • d) ⊗ₜ[A] (1 : B) =
          (d ⊗ₜ[A] 1) * (1 ⊗ₜ[A] (b - algebraMap A B a)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, tmul_sub, smul_tmul,
          Algebra.algebraMap_eq_smul_one]
      rw [h1]
      exact J.mul_mem_left _ (hr _ ha)
  have hjac : ∀ x ∈ J, IsUnit (1 - x) := by
    intro x hx
    by_contra hu
    obtain ⟨M, hM, hxM⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.2 hu)
    let f : B →+* D ⊗[A] B := (Algebra.TensorProduct.includeRight : B →ₐ[A] D ⊗[A] B).toRingHom
    have hf : f.IsIntegral := by
      intro z
      obtain ⟨p, hp, hz⟩ := Algebra.IsIntegral.isIntegral (R := B)
        ((Algebra.TensorProduct.comm A D B) z)
      refine ⟨p, hp, ?_⟩
      have h1 := congrArg (Algebra.TensorProduct.comm A D B).symm.toRingHom hz
      rw [Polynomial.hom_eval₂, map_zero] at h1
      refine Eq.trans ?_ h1
      congr 1
      exact ((Algebra.TensorProduct.comm A D B).symm_apply_apply z).symm
    have h1 : (M.comap f).IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal f hf M
    have h2 : J ≤ M := by
      have h3 : J = ((maximalIdeal A).map (algebraMap A B)).map f := by
        rw [Ideal.map_map]
        exact congrArg (fun g ↦ (maximalIdeal A).map g)
          ((Algebra.TensorProduct.includeRight : B →ₐ[A] D ⊗[A] B).comp_algebraMap).symm
      rw [h3, Ideal.map_le_iff_le_comap, IsLocalRing.eq_maximalIdeal h1]
      exact ((local_hom_tfae (algebraMap A B)).out 1 3).1 ‹_›
    exact hM.ne_top (M.eq_top_iff_one.2 (by simpa using M.add_mem hxM (h2 hx)))
  have hidem : ∀ x : D ⊗[A] B, IsIdempotentElem x → x ∈ J → x = 0 := fun x hx hxJ ↦
    (hjac x hxJ).mul_left_eq_zero.1 (by rw [mul_sub, mul_one, hx.eq, sub_self])
  obtain ⟨d, hd⟩ := hd e
  have h1 : (d * d - d) ⊗ₜ[A] (1 : B) ∈ J := by
    have h2 : (d * d - d) ⊗ₜ[A] (1 : B) =
        (e - d ⊗ₜ[A] 1) * (1 - e - d ⊗ₜ[A] 1) := by
      have h3 : (d ⊗ₜ[A] (1 : B)) * (d ⊗ₜ[A] 1) = (d * d) ⊗ₜ[A] 1 := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [sub_tmul, ← h3]
      linear_combination he.eq
    rw [h2]
    exact J.mul_mem_right _ hd
  have h2 : d * d - d ∈ (maximalIdeal A).map (algebraMap A D) := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := D ⊗[A] B)
      ((maximalIdeal A).map (algebraMap A D)), Ideal.mem_comap, ← hJ]
    exact h1
  have h3 : ∀ x ∈ (maximalIdeal A).map (algebraMap A D), x ⊗ₜ[A] (1 : B) ∈ J := fun x hx ↦ by
    rw [hJ]
    exact Ideal.mem_map_of_mem (algebraMap D (D ⊗[A] B)) hx
  rcases mem_map_or_of_isIntegral d h2 with h4 | h4
  · left
    refine hidem e he ?_
    have := J.add_mem hd (h3 _ h4)
    rwa [sub_add_cancel] at this
  · right
    have h5 := hidem (1 - e) he.one_sub (by
      have := J.sub_mem (h3 _ h4) hd
      rw [sub_tmul] at this
      have h6 : (1 : D) ⊗ₜ[A] (1 : B) - d ⊗ₜ[A] 1 - (e - d ⊗ₜ[A] 1) = 1 - e := by
        rw [Algebra.TensorProduct.one_def]
        abel
      rwa [h6] at this)
    exact (sub_eq_zero.1 h5).symm

-- Let `A → B` be a weakly étale local homomorphism of local rings with `A` strictly henselian and
-- `L` an algebraically closed field over `A`. Then `L ⊗[A] B = L`.
theorem bijective_algebraMap_tensorProduct {A B L : Type*} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] [CommRing B] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Algebra.WeaklyEtale A B] [Field L] [IsAlgClosed L]
    [Algebra A L] : Function.Bijective (algebraMap L (L ⊗[A] B)) := by
  have : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  let D := integralClosure A L
  let c : L ⊗[D] (D ⊗[A] B) ≃ₐ[L] L ⊗[A] B := Algebra.TensorProduct.cancelBaseChange A D L L B
  refine bijective_algebraMap_of_isAlgClosed (Algebra.WeaklyEtale.flat_lmul' L (L ⊗[A] B))
    fun e he ↦ ?_
  obtain ⟨b, hb⟩ := exists_of_isIdempotentElem_tensorProduct (A := D) (B := D ⊗[A] B) (L := L)
    (fun x hx ↦ by
      have : IsIntegral A x := isIntegral_trans (A := D) x hx
      exact ⟨⟨x, this⟩, rfl⟩) (c.symm e) (he.map c.symm)
  let κ : D ⊗[A] B →ₐ[A] L ⊗[A] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A D L) (AlgHom.id A B)
  have hκ : Function.Injective κ := Module.Flat.rTensor_preserves_injective_linearMap (M := B)
    (IsScalarTower.toAlgHom A D L).toLinearMap Subtype.val_injective
  have hc : ∀ z, c (1 ⊗ₜ z) = κ z := by
    intro z
    induction z with
    | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]
    | tmul x y =>
      simp only [c, κ, Algebra.TensorProduct.cancelBaseChange_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rw [Algebra.smul_def, mul_one]
      rfl
  have hb' : κ b = e := by rw [← hc, hb, c.apply_symm_apply]
  rcases eq_zero_or_one_of_isIdempotentElem b (hκ (by rw [map_mul, hb', he.eq])) with rfl | rfl
  · left
    rw [← hb', map_zero]
  · right
    rw [← hb', map_one]

-- A weakly étale local homomorphism from a strictly henselian local ring to
-- a local ring is an isomorphism.
theorem bijective_algebraMap_of_henselian {A B : Type*} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] [CommRing B] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Algebra.WeaklyEtale A B] :
    Function.Bijective (algebraMap A B) := by
  have : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  have : Algebra.IsEpi A B := by
    refine isEpi_of_flat_lmul' (Algebra.WeaklyEtale.flat_lmul' A B) fun P hP s ↦ ?_
    let κ := FractionRing ((B ⊗[A] B) ⧸ P)
    let L := AlgebraicClosure κ
    let g : B ⊗[A] B →+* L := (algebraMap κ L).comp
      ((algebraMap ((B ⊗[A] B) ⧸ P) κ).comp (Ideal.Quotient.mk P))
    let _ : Algebra A L := (g.comp (algebraMap A (B ⊗[A] B))).toAlgebra
    let g' : B ⊗[A] B →ₐ[A] L := { toRingHom := g, commutes' := fun a ↦ rfl }
    have hL := bijective_algebraMap_tensorProduct (A := A) (B := B) (L := L)
    have huniq : ∀ f₁ f₂ : B →ₐ[A] L, f₁ = f₂ := by
      intro f₁ f₂
      let F : (B →ₐ[A] L) → (L ⊗[A] B →ₐ[L] L) := fun f ↦
        Algebra.TensorProduct.lift (Algebra.ofId L L) f fun _ _ ↦ Commute.all _ _
      have h1 : ∀ f z, F f (1 ⊗ₜ z) = f z := fun f z ↦ by
        simp only [F, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      have h2 : F f₁ = F f₂ := by
        refine AlgHom.ext fun z ↦ ?_
        obtain ⟨l, rfl⟩ := hL.2 z
        rw [AlgHom.commutes, AlgHom.commutes]
      refine AlgHom.ext fun z ↦ ?_
      rw [← h1, h2, h1]
    have h1 := DFunLike.congr_fun (huniq (g'.comp Algebra.TensorProduct.includeLeft)
      (g'.comp Algebra.TensorProduct.includeRight)) s
    have h2 : g (s ⊗ₜ[A] (1 : B) - 1 ⊗ₜ[A] s) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact h1
    have h3 := (map_eq_zero_iff (algebraMap κ L) (algebraMap κ L).injective).1 h2
    have h4 := (map_eq_zero_iff (algebraMap ((B ⊗[A] B) ⧸ P) κ)
      (IsFractionRing.injective _ _)).1 h3
    exact Ideal.Quotient.eq_zero_iff_mem.1 h4
  exact bijective_algebraMap_of_isEpi

-- A localization is a weakly étale algebra.
theorem weaklyEtale_of_isLocalization {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] : Algebra.WeaklyEtale A B where
  flat := IsLocalization.flat B M
  flat_lmul' := by
    have h := isEpi_of_isLocalization (Λ := B) M
    refine .of_bijective ⟨fun x y hxy ↦ h.injective_lift_mul ?_, fun b ↦ ⟨b ⊗ₜ 1, by simp⟩⟩
    have h1 : ∀ z : B ⊗[A] B, TensorProduct.lift (LinearMap.mul A B) z =
        Algebra.TensorProduct.lmul' A (S := B) z := fun z ↦ rfl
    rw [h1, h1]
    exact hxy

-- A weakly étale algebra over a strictly henselian local ring with a prime over the maximal ideal
-- has a retraction.
theorem exists_retraction_of_henselian {A B : Type*} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] [CommRing B] [Algebra A B] [Algebra.WeaklyEtale A B]
    (P : Ideal B) [P.IsPrime] (hP : P.comap (algebraMap A B) = maximalIdeal A) :
    Nonempty (B →ₐ[A] A) := by
  have h1 : Algebra.WeaklyEtale B (Localization.AtPrime P) :=
    weaklyEtale_of_isLocalization P.primeCompl
  have h2 : Algebra.WeaklyEtale A (Localization.AtPrime P) := .trans A B _
  have h3 : IsLocalHom (algebraMap A (Localization.AtPrime P)) := by
    refine ((local_hom_tfae (algebraMap A (Localization.AtPrime P))).out 5 1).1 ?_
    have h4 : (maximalIdeal (Localization.AtPrime P)).comap
        (algebraMap B (Localization.AtPrime P)) = P := Localization.AtPrime.under_maximalIdeal
    rw [IsScalarTower.algebraMap_eq A B, ← Ideal.comap_comap, h4, hP]
  let e := AlgEquiv.ofBijective (Algebra.ofId A (Localization.AtPrime P))
    (bijective_algebraMap_of_henselian (A := A) (B := Localization.AtPrime P))
  exact ⟨e.symm.toAlgHom.comp (IsScalarTower.toAlgHom A B (Localization.AtPrime P))⟩

end Henselian

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
