/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MetabelianConjugacy.UnitIndependenceComplete
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Jacobson.Artinian
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Filtration

/-!
# A faithful finite-dimensional representation for independent integral units

A finite multiplicatively independent family of units of a finitely generated commutative
ring, with the units and their inverses integral over `ℤ`, remains independent under a ring
map to some finite-dimensional commutative rational algebra acting by left multiplication
(`exists_faithful`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MetabelianConjugacy.Internal.UnitIndependence

open Module

section Residual

variable (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]

/-- A nonzero element of a finitely generated commutative algebra over a field survives
in some finite-dimensional quotient. -/
private theorem residual_ideal (x : A) (hx : x ≠ 0) :
    ∃ J : Ideal A, Module.Finite K (A ⧸ J) ∧ x ∉ J := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K _
  let J : Ideal A := (LinearMap.toSpanSingleton A A x).ker
  have ha : J ≠ ⊤ := by
    intro h
    have h1 : (1 : A) ∈ J := h ▸ Submodule.mem_top
    exact hx (by simpa using (show (1 : A) * x = 0 from h1))
  obtain ⟨I, hi, hJI⟩ := Ideal.ne_top_iff_exists_maximal.mp ha
  have hh : ¬ ∀ k : ℕ, x ∈ I ^ k := by
    intro h
    obtain ⟨r, hr⟩ := (I.mem_iInf_smul_pow_eq_bot_iff x).mp (by
      rw [Submodule.mem_iInf]
      intro i
      simpa using (Submodule.smul_mem_smul (h i) (show (1 : A) ∈ (⊤ : Ideal A)
          from Submodule.mem_top)))
    have ht : 1 - (r : A) ∈ J := by
      change (1 - (r : A)) • x = 0
      rw [sub_smul, one_smul, hr, sub_self]
    apply hi.ne_top
    rw [Ideal.eq_top_iff_one]
    simpa using I.add_mem (hJI ht) r.2
  obtain ⟨k, hk⟩ := not_forall.mp hh
  let π := Ideal.Quotient.mk (I ^ k)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType K (A ⧸ I ^ k) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) hπ
  have hdim : Module.Finite K (A ⧸ I ^ k) := by
    rw [Module.finite_iff_krullDimLE_zero, Ring.krullDimLE_zero_iff]
    intro P hP
    have hPc : (P.comap π).IsPrime := hP.comap π
    have hle : I ^ k ≤ P.comap π := by
      intro z hz
      change π z ∈ P
      rw [show π z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz]
      exact P.zero_mem
    have he : I = P.comap π := hi.eq_of_le hPc.ne_top (Ideal.IsPrime.le_of_pow_le hle)
    have hmap := Ideal.map_eq_top_or_isMaximal_of_surjective π hπ
      (show (P.comap π).IsMaximal from he ▸ hi)
    rw [Ideal.map_comap_of_surjective π hπ] at hmap
    exact hmap.resolve_left hP.ne_top
  exact ⟨I ^ k, hdim, hk⟩

end Residual

section Separate

variable (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]

private theorem finite_quot_inf {J₁ J₂ : Ideal A} (h₁ : Module.Finite K (A ⧸ J₁))
    (h₂ : Module.Finite K (A ⧸ J₂)) : Module.Finite K (A ⧸ (J₁ ⊓ J₂)) := by
  let f : (A ⧸ (J₁ ⊓ J₂)) →ₗ[K] (A ⧸ J₁) × (A ⧸ J₂) :=
    (Ideal.Quotient.factorₐ K (inf_le_left : J₁ ⊓ J₂ ≤ J₁)).toLinearMap.prod
      (Ideal.Quotient.factorₐ K (inf_le_right : J₁ ⊓ J₂ ≤ J₂)).toLinearMap
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.mem_ker] at hx
    have h1 : Ideal.Quotient.mk J₁ a = 0 := by
      have := congrArg Prod.fst hx
      simpa [f] using this
    have h2 : Ideal.Quotient.mk J₂ a = 0 := by
      have := congrArg Prod.snd hx
      simpa [f] using this
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1 h2 ⊢
    exact Ideal.mem_inf.mpr ⟨h1, h2⟩
  exact Module.Finite.of_injective f hf

/-- A finite-dimensional subspace of a finitely generated commutative algebra over a field
embeds in some finite-dimensional quotient. -/
private theorem exists_separating_ideal (W : Submodule K A) [FiniteDimensional K W] :
    ∃ J : Ideal A, Module.Finite K (A ⧸ J) ∧ ∀ w ∈ W, w ∈ J → w = 0 := by
  classical
  -- minimise the dimension of `W ⊓ J`
  have hex : ∃ n : ℕ, ∃ J : Ideal A, Module.Finite K (A ⧸ J) ∧
      finrank K (W ⊓ J.restrictScalars K : Submodule K A) = n :=
    ⟨_, ⊤, by
      haveI : Subsingleton (A ⧸ (⊤ : Ideal A)) := Ideal.Quotient.subsingleton_iff.mpr rfl
      exact Module.Finite.of_finite, rfl⟩
  let n := Nat.find hex
  obtain ⟨J, hJ, hn⟩ := Nat.find_spec hex
  refine ⟨J, hJ, fun w hw hwJ => ?_⟩
  by_contra hw0
  obtain ⟨J', hJ', hwJ'⟩ := residual_ideal K w hw0
  have hJJ := finite_quot_inf K hJ hJ'
  have hlt : finrank K (W ⊓ (J ⊓ J').restrictScalars K : Submodule K A) <
      finrank K (W ⊓ J.restrictScalars K : Submodule K A) := by
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (inf_le_inf_left _ (by
      intro z hz; exact (Submodule.mem_inf.mp hz).1)) ?_
    intro heq
    have : w ∈ W ⊓ J.restrictScalars K := Submodule.mem_inf.mpr ⟨hw, hwJ⟩
    rw [← heq] at this
    exact hwJ' (Submodule.mem_inf.mp (Submodule.mem_inf.mp this).2).2
  have := Nat.find_min hex (hn ▸ hlt)
  exact this ⟨J ⊓ J', hJJ, rfl⟩

end Separate

section Faithful

open scoped TensorProduct

variable {A : Type} [CommRing A] [Algebra.FiniteType ℤ A] {s : ℕ} (u : Fin s → Aˣ)

private theorem tensor_eq_zero {x : A} (hx : (1 : ℚ) ⊗ₜ[ℤ] x = 0) : ∃ n : ℕ, 0 < n ∧ (n : A)
    * x = 0 := by
  have hb : IsBaseChange ℚ (TensorProduct.mk ℤ ℚ A 1) := TensorProduct.isBaseChange ℤ A ℚ
  have hl : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ A 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).mpr hb
  obtain ⟨⟨c, hc⟩, hcx⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ A 1)).mp hx
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have hcx' : (c : A) * x = 0 := by simpa [zsmul_eq_mul] using hcx
  rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩
  · refine ⟨n, by omega, ?_⟩
    simpa using hcx'
  · refine ⟨n, by omega, ?_⟩
    simpa using hcx'

/-- In a finite type commutative `ℤ`-algebra, a finite family of multiplicatively
independent units integral over `ℤ` in both directions stays independent in the left regular
representation of some finite-dimensional commutative `ℚ`-algebra under a suitable ring map. -/
theorem exists_faithful (hint : ∀ i, IsIntegral ℤ (u i : A) ∧ IsIntegral ℤ ((u i)⁻¹ : Aˣ).val)
    (hind : ∀ e, wp u e = 1 → e = 0) :
    ∃ (D : ℕ) (C : Type) (_ : CommRing C) (_ : Algebra ℚ C) (bC : Basis (Fin D) ℚ C)
      (π : A →+* C), ∀ e, mat ((Algebra.leftMulMatrix bC).toRingHom.comp π) u e = 1 → e = 0 := by
  classical
  set S : Set A := Set.range (fun i => (u i : A)) ∪ Set.range (fun i => ((u i)⁻¹ : Aˣ).val)
    with hS
  have hSfin : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hSint : ∀ x ∈ S, IsIntegral ℤ x := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (hint i).1
    · exact (hint i).2
  set A' := Algebra.adjoin ℤ S with hA'
  have hfg : (Subalgebra.toSubmodule A').FG := fg_adjoin_of_finite hSfin hSint
  have hwpA' : ∀ e, (wp u e : A) ∈ A' := by
    intro e
    have key : ∀ T : Finset (Fin s), ((∏ i ∈ T, u i ^ e i : Aˣ) : A) ∈ A' := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using A'.one_mem
      | insert a T ha ih =>
        rw [Finset.prod_insert ha, Units.val_mul]
        refine A'.mul_mem ?_ ih
        rcases Int.eq_nat_or_neg (e a) with ⟨n, hn | hn⟩
        · rw [hn, zpow_natCast, Units.val_pow_eq_pow_val]
          exact A'.pow_mem (Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)) n
        · rw [hn, _root_.zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
          exact A'.pow_mem (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)) n
    exact key Finset.univ
  -- base change to the rationals
  let ι : A →ₐ[ℤ] ℚ ⊗[ℤ] A := Algebra.TensorProduct.includeRight
  obtain ⟨g, hg⟩ := id hfg
  let W : Submodule ℚ (ℚ ⊗[ℤ] A) := Submodule.span ℚ (ι '' (g : Set A))
  have hWfin : FiniteDimensional ℚ W :=
    FiniteDimensional.span_of_finite ℚ ((g.finite_toSet).image _)
  have hA'W : ∀ a ∈ A', ι a ∈ W := by
    intro a ha
    have ha' : a ∈ Submodule.span ℤ (g : Set A) := by
      rw [hg]; exact ha
    clear ha
    induction ha' using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul c x _ hx =>
      rw [map_zsmul]
      exact W.smul_of_tower_mem c hx
  obtain ⟨J, hJ, hsep⟩ := exists_separating_ideal ℚ W
  let C := (ℚ ⊗[ℤ] A) ⧸ J
  let bC := Module.finBasis ℚ C
  refine ⟨finrank ℚ C, C, inferInstance, inferInstance, bC,
    (Ideal.Quotient.mk J).comp ι.toRingHom, ?_⟩
  intro e he
  have h1 : (Ideal.Quotient.mk J) (ι (wp u e : A)) = 1 := by
    apply Algebra.leftMulMatrix_injective bC
    rw [map_one]
    exact he
  -- the element `x - 1` is torsion
  set x : A := (wp u e : A) with hx
  have hx1 : (1 : ℚ) ⊗ₜ[ℤ] (x - 1) = 0 := by
    have hmem : ι (x - 1) ∈ W := hA'W _ (A'.sub_mem (hwpA' e) A'.one_mem)
    have hJmem : ι (x - 1) ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
      change (Ideal.Quotient.mk J) (ι x) - 1 = 0
      rw [h1, sub_self]
    exact hsep _ hmem hJmem
  obtain ⟨n, hn, hnx⟩ := tensor_eq_zero hx1
  -- powers of `x` differ from `1` by `n`-torsion elements of the finite `ℤ`-module `A'`
  have hA'fin : Module.Finite ℤ A' := Module.Finite.iff_fg.mpr hfg
  let T := Submodule.torsionBy ℤ A' (n : ℤ)
  have hTfin : Module.Finite ℤ T := Module.Finite.of_injective T.subtype T.injective_subtype
  have hTtors : Module.IsTorsion ℤ T := by
    intro t
    refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩, ?_⟩
    exact Subtype.ext (Submodule.mem_torsionBy_iff _ _ |>.mp t.2)
  have hTfinite : Finite T := finite_of_fg_torsion T hTtors
  have hpow : ∀ k : ℕ, (n : A) * (x ^ k - 1) = 0 := by
    intro k
    rw [← mul_geom_sum, ← mul_assoc, hnx, zero_mul]
  let F : ℕ → T := fun k => ⟨⟨x ^ k - 1, A'.sub_mem (A'.pow_mem (hwpA' e) k) A'.one_mem⟩, by
    rw [Submodule.mem_torsionBy_iff]
    apply Subtype.ext
    simp only [Submodule.coe_smul, zsmul_eq_mul, Int.cast_natCast, ZeroMemClass.coe_zero]
    exact hpow k⟩
  obtain ⟨k1, k2, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite F
  have hxk : x ^ k1 = x ^ k2 := by
    have := congrArg (fun t : T => ((t : A') : A)) heq
    simpa [F] using this
  have key : ∀ a b : ℕ, a < b → x ^ a = x ^ b → e = 0 := by
    intro a b hab hxab
    have hu : (wp u e) ^ (b - a) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      have hxu : IsUnit x := (wp u e).isUnit
      have : x ^ a * x ^ (b - a) = x ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one, hxab]
      exact (hxu.pow a).mul_left_cancel this
    have h2 := hind ((b - a) • e) (by rw [wp_nsmul, hu])
    funext i
    have h3 := congrFun h2 i
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at h3
    rcases h3 with h | h
    · omega
    · exact h
  rcases lt_or_gt_of_ne hne with h | h
  · exact key k1 k2 h hxk
  · exact key k2 k1 h hxk.symm

end Faithful

end MathlibExt.GroupTheory.MetabelianConjugacy.Internal.UnitIndependence
