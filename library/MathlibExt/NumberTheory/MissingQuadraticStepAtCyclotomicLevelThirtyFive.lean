/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic

/-! # The real compositum at levels five and seven inside the real field of level thirty-five -/

namespace MetaMathlibExt
open Polynomial IntermediateField IsCyclotomicExtension Module
private def eqField {K : Type*} [Field K] [CharZero K] (σ : K ≃ₐ[ℚ] K) : IntermediateField ℚ K where
  carrier := {x | σ x=x}
  add_mem' x y := (map_add σ _ _).trans (congrArg₂ _ x y)
  mul_mem' x y := (map_mul σ _ _).trans (congrArg₂ _ x y)
  inv_mem' _ hx := (map_inv₀ σ _).trans (congrArg Inv.inv hx)
  algebraMap_mem' r := σ.commutes r
private lemma fixed {K : Type*} [Field K] [CharZero K] (σ : K ≃ₐ[ℚ] K) (x : K) :
    σ∈(ℚ⟮x⟯).fixingSubgroup ↔ σ x=x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]; constructor
  · exact fun h ↦ h x (mem_adjoin_simple_self ℚ x)
  · intro h y Y; exact (adjoin_simple_le_iff.mpr (show x∈eqField σ from h)) Y
private noncomputable abbrev tr {K : Type*} [Field K] (x : K) := x+x⁻¹
private noncomputable abbrev im {K : Type*} [Field K] (x : K) := x-x⁻¹
private lemma trEq {K : Type*} [Field K] (x y : K) (X : x ≠ 0) (Y : y ≠ 0) :
    tr x=tr y ↔ x=y ∨ x=y⁻¹ := by
  constructor
  · intro h; change x+x⁻¹=y+y⁻¹ at h; field_simp at h
    have H : (x-y)*(x*y-1)=0 := by linear_combination h
    rcases mul_eq_zero.mp H with H|H
    · exact Or.inl (sub_eq_zero.mp H)
    · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp H))
  · rintro (rfl|rfl) <;> simp [tr,add_comm]
private abbrev cond (j : ℕ) (x : (ZMod 35)ˣ) : Prop :=
  x.val.val*j%35=j ∨ x.val.val*j%35=35-j
private lemma cardF {K : Type*} [Field K] [CharZero K] [IsGalois ℚ K] [FiniteDimensional ℚ K]
    (F : IntermediateField ℚ K) (g : (K ≃ₐ[ℚ] K) ≃* (ZMod 35)ˣ) (P : (ZMod 35)ˣ → Prop)
    (spec : ∀ σ, σ ∈ F.fixingSubgroup ↔ P (g σ)) : finrank F K=Nat.card {x // P x} := by
  rw [← IsGalois.card_fixingSubgroup_eq_finrank]; exact Nat.card_congr (g.toEquiv.subtypeEquiv spec)

public section

/-- **The real fifth and seventh fields miss a quadratic step at level thirty-five.**
Writing $\zeta_r=e^{2\pi i/r}$ and $s_r=\zeta_r+\zeta_r^{-1}$, the compositum $F=\mathbb Q(s_5,s_7)$
has degree six. The product of the two differences $ζ_r-ζ_r^{-1}$ generates the quadratic step to
$\mathbb Q(s_{35})$; the automorphism $\zeta_{35}\mapsto\zeta_{35}^{29}$ fixes $F$ and changes the
sign of that product.

Source: K. Conrad, [*Cyclotomic extensions*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf),
§3, Example 3.2, p. 6, for the real fixed field. This level-35 calculation is derived here. -/
theorem the_quadratic_step_missing_from_the_compositum_of_the_real_fifth_and_seventh_root_fields
    {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {35} ℚ K]
    (z : K) (hz : IsPrimitiveRoot z 35) :
    let u := z^7; let v := z^5; let s := u+u⁻¹; let t := v+v⁻¹
    let F := ℚ⟮s⟯ ⊔ ℚ⟮t⟯; let R := ℚ⟮z+z⁻¹⟯; let d := (u-u⁻¹)*(v-v⁻¹)
    ∃ c : F, (c:K)=(s^2-4)*(t^2-4) ∧ minpoly F d=X^2-C c ∧
      finrank ℚ F=6 ∧ finrank ℚ R=12 ∧ F < R ∧ F ⊔ ℚ⟮d⟯=R ∧
      ∃ σ : K ≃ₐ[ℚ] K, σ z=z^29 ∧ (∀ x∈F, σ x=x) ∧ σ d= -d := by
  classical
  let _ : FiniteDimensional ℚ K := (hz.powerBasis ℚ).finite
  let _ : IsGalois ℚ K := IsCyclotomicExtension.isGalois {35} ℚ K
  let u := z^7; let v := z^5; let d := im u*im v
  let F := ℚ⟮tr u⟯ ⊔ ℚ⟮tr v⟯; let R := ℚ⟮tr z⟯
  let ir := cyclotomic.irreducible_rat (by decide : 0<35); let g := autEquivPow K ir
  have spec (σ : K ≃ₐ[ℚ] K) : σ z=z^(g σ).val.val :=
    autEquivPow_apply_of_pow_eq_one K ir σ hz.pow_eq_one
  have Z : z≠0 := hz.ne_zero (by decide)
  have red (i : ℕ) : z^(i%35)=z^i := by rw [hz.eq_orderOf]; exact pow_mod_orderOf ..
  have inv (j : ℕ) (J : j≤35) : (z^j)⁻¹=z^(35-j) := by
    symm; apply eq_inv_of_mul_eq_one_left; rw [← pow_add,Nat.sub_add_cancel J,hz.pow_eq_one]
  have sp (σ : K ≃ₐ[ℚ] K) (j : ℕ) : σ (z^j)=z^((g σ).val.val*j%35) := by
    rw [map_pow,spec,← pow_mul,red]
  have atTr (σ : K ≃ₐ[ℚ] K) (j : ℕ) (J : 0<j) (U : j<35) :
      σ∈(ℚ⟮tr (z^j)⟯).fixingSubgroup ↔ cond j (g σ) := by
    rw [fixed,tr,map_add,map_inv₀,← tr,← tr,trEq _ _ (by simp [Z]) (pow_ne_zero _ Z),inv _ U.le,sp]
    exact or_congr ⟨hz.pow_inj (Nat.mod_lt _ (by decide)) U,fun e ↦ congrArg (z^·) e⟩
      ⟨hz.pow_inj (Nat.mod_lt _ (by decide)) (by omega),fun e ↦ congrArg (z^·) e⟩
  have ffix (σ) : σ∈F.fixingSubgroup ↔ cond 7 (g σ) ∧ cond 5 (g σ) := by
    dsimp only [F,u,v]; rw [fixingSubgroup_sup,Subgroup.mem_inf,atTr _ _ (by decide) (by decide),
      atTr _ _ (by decide) (by decide)]
  have rfix (σ) : σ∈R.fixingSubgroup ↔ cond 1 (g σ) := by
    simpa [R] using atTr σ 1 (by decide) (by decide)
  have nF := cardF F g (fun j ↦ cond 7 j ∧ cond 5 j) ffix; have nR := cardF R g (cond 1) rfix
  have nF' : finrank F K=4 := nF.trans (by rw [Nat.card_eq_fintype_card]; decide +kernel)
  have nR' : finrank R K=2 := nR.trans (by rw [Nat.card_eq_fintype_card]; decide +kernel)
  have nK : finrank ℚ K=24 := (IsCyclotomicExtension.finrank K ir).trans (by decide)
  have dF := Module.finrank_mul_finrank ℚ F K; rw [nF',nK] at dF
  have dR := Module.finrank_mul_finrank ℚ R K; rw [nR',nK] at dR
  have incl : F≤R := by
    rw [← IsGalois.fixedField_fixingSubgroup F,← IsGalois.fixedField_fixingSubgroup R]
    apply fixedField_le; intro σ h
    exact (ffix σ).mpr ((by decide +kernel : ∀ j : (ZMod 35)ˣ,
       cond 1 j → cond 7 j ∧ cond 5 j) _ ((rfix σ).mp h))
  have strict : F<R := lt_of_le_of_ne incl (fun h ↦ by rw [h] at dF; omega)
  let τ := g.symm (ZMod.unitOfCoprime 29 (by decide))
  have tau : (g τ).val.val=29 := by
    rw [show g τ=_ from g.apply_symm_apply _]; decide
  have TF : τ∈F.fixingSubgroup := (ffix τ).mpr (by dsimp only [cond]; rw [tau]; decide)
  have td : τ d= -d := by
    dsimp only [d,im,u,v]; rw [map_mul,map_sub,map_sub,map_inv₀,map_inv₀,sp,sp,tau]; norm_num
    rw [← inv 7 (by decide)]; simp; ring
  have nz (j : ℕ) (J : j=5 ∨ j=7) : im (z^j)≠0 := by
    rw [im,inv j (by omega),sub_ne_zero]; intro h; have := hz.pow_inj (by omega) (by omega) h; omega
  have D : d≠0 := mul_ne_zero (nz 7 (Or.inr rfl)) (nz 5 (Or.inl rfl))
  have notin : d∉F := fun H ↦ D (by
    have := ((IntermediateField.mem_fixingSubgroup_iff F τ).mp TF d H).symm.trans td
    linear_combination this/2)
  have inR : d∈R := by
    rw [← IsGalois.fixedField_fixingSubgroup R]; intro σ
    obtain h|h := (rfix σ.val).mp σ.prop
    all_goals
      change σ.val d=d; dsimp only [d,im,u,v]
      rw [map_mul,map_sub,map_sub,map_inv₀,map_inv₀,sp,sp]
    · have T : (g σ.val).val.val=1 := by
        rw [mul_one,Nat.mod_eq_of_lt (ZMod.val_lt (g σ.val).val)] at h; exact h
      rw [T]
    · have T : (g σ.val).val.val=34 := by
        rw [mul_one,Nat.mod_eq_of_lt (ZMod.val_lt (g σ.val).val)] at h; exact h
      rw [T]; norm_num; rw [← inv 7 (by decide),← inv 5 (by decide)]; simp; ring
  let M := F⊔ℚ⟮d⟯; have FM : F≤M := le_sup_left
  have MR : M≤R := sup_le incl (adjoin_simple_le_iff.mpr inR)
  have FM' : F<M := lt_of_le_of_ne FM fun e ↦
    notin (e ▸ (show d∈M from (show ℚ⟮d⟯≤M from le_sup_right)
      (mem_adjoin_simple_self ℚ d)))
  have mK := IntermediateField.finrank_dvd_of_le_left FM
  have eq : M=R := by
    apply IntermediateField.eq_of_le_of_finrank_eq' MR
    have ma : finrank M K≠finrank F K := fun e ↦
      FM'.ne (IntermediateField.eq_of_le_of_finrank_eq' FM e.symm)
    have t := IntermediateField.finrank_dvd_of_le_left MR
    rw [nF'] at ma mK; rw [nR'] at t ⊢
    have w := Nat.le_of_dvd (by decide : 0<4) mK
    exact (by decide : ∀ k : Fin 5, k.val∣4 → 2∣k.val → k.val≠4 → k.val=2)
      ⟨finrank M K,Nat.lt_succ_of_le w⟩ mK t ma
  have S : tr u∈F  := (show ℚ⟮tr u⟯≤F from le_sup_left) (mem_adjoin_simple_self ℚ _)
  have T : tr v∈F  := (show ℚ⟮tr v⟯≤F from le_sup_right) (mem_adjoin_simple_self ℚ _)
  let c : F := ⟨(tr u^2-(4:K))*(tr v^2-(4:K)),
    F.mul_mem (F.sub_mem (F.pow_mem S _) (F.natCast_mem 4))
      (F.sub_mem (F.pow_mem T _) (F.natCast_mem 4))⟩
  have sq (x : K) (X : x ≠ 0) : im x^2=tr x^2-4 := by dsimp [im,tr]; field_simp; ring
  have E : aeval d (X^2-C c)=0 := by
    simp only [map_sub,map_pow,aeval_X,aeval_C]
    change (im u*im v)^2-_=0
    rw [mul_pow,sq u (pow_ne_zero _ Z),sq v (pow_ne_zero _ Z)]
    change (tr u^2-4)*(tr v^2-4)-c.val=0; dsimp only [c]; norm_num
  have low : 2≤(minpoly F d).natDegree := by
    by_contra! h
    have X := minpoly.natDegree_eq_one_iff.mp (show (minpoly F d).natDegree=1 by
      have := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R:=F) d); omega)
    exact notin (by obtain ⟨x,X⟩ := X; exact X ▸ x.prop)
  change ∃ c : F, (c:K)=(tr u^2-4)*(tr v^2-4) ∧ minpoly F d=X^2-C c ∧ finrank ℚ F=6 ∧
    finrank ℚ R=12 ∧ F<R ∧ F⊔ℚ⟮d⟯=R ∧ ∃ σ : K ≃ₐ[ℚ] K, σ z=z^29 ∧ (∀ x∈F, σ x=x) ∧ σ d= -d
  refine ⟨c,(show c.val=(tr u^2-4)*(tr v^2-4) by dsimp only [c]; norm_num),?_,
    by omega,by omega,strict,eq,τ,(spec τ).trans (tau ▸ rfl),
    (IntermediateField.mem_fixingSubgroup_iff F τ).mp TF,td⟩
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral d))
    (by monicity!) (minpoly.dvd _ _ E)
  apply le_trans _ low; compute_degree

end

end MetaMathlibExt
