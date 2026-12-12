/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic
namespace MetaMathlibExt
open Polynomial DirichletCharacter IsCyclotomicExtension IntermediateField
private def log25 (n : ℕ) := (List.range 20).find? (fun k => 2^k%25=n%25) |>.getD 0
private def exponent100 (n : ℕ) := (17 * log25 n + if n%4=3 then 10 else 0)%20
private lemma eMul (u v : (ZMod 100)ˣ) : exponent100 ((u*v).val.val) =
    (exponent100 u.val.val+exponent100 v.val.val)%20 := by
  have core : ∀ a b : Fin 100, a.val.Coprime 100 → b.val.Coprime 100 →
      exponent100 ((a.val*b.val)%100)=(exponent100 a.val+exponent100 b.val)%20 := by decide +kernel
  change exponent100 (u.val*v.val).val=_; rw [ZMod.val_mul]
  exact core ⟨_, ZMod.val_lt _⟩ ⟨_, ZMod.val_lt _⟩ (ZMod.val_coe_unit_coprime u)
      (ZMod.val_coe_unit_coprime v)
private noncomputable def component (z : ℂˣ) (hz : IsPrimitiveRoot z 20) : (ZMod 100)ˣ →* ℂˣ where
  toFun u := z ^ exponent100 u.val.val
  map_one' := by change z^(exponent100 1)=1; rw [show exponent100 1=0 by decide,pow_zero]
  map_mul' u v := by
    rw [← pow_add,eMul,hz.eq_orderOf, pow_mod_orderOf]
private noncomputable def chi (z : ℂˣ) (hz : IsPrimitiveRoot z 20) : DirichletCharacter ℂ 100 :=
  MulChar.ofUnitHom (component z hz)
private lemma atUnit (z : ℂˣ) (hz : IsPrimitiveRoot z 20) (u : (ZMod 100)ˣ) :
    chi z hz u.val=(z^exponent100 u.val.val : ℂˣ).val := MulChar.ofUnitHom_coe ..
private lemma kernel (z : ℂˣ) (hz : IsPrimitiveRoot z 20) (u : (ZMod 100)ˣ) :
    (chi z hz).toUnitHom u=1 ↔ u.val=1 ∨ u.val= -1 := by
  change (MulChar.ofUnitHom _).toUnitHom u=1 ↔ _
  rw [MulChar.toUnitHom_eq,MulChar.ofUnitHom_eq,MulChar.equivToUnitHom.apply_symm_apply]
  change z^exponent100 u.val.val = 1 ↔ _; rw [hz.pow_eq_one_iff_dvd]
  have table : ∀ a : Fin 100, a.val.Coprime 100 → (20∣exponent100 a.val ↔ a.val=1 ∨ a.val=99) := by
    decide +kernel
  rw [table ⟨_,ZMod.val_lt _⟩ (ZMod.val_coe_unit_coprime u)]
  change (u.val.val=1 ∨ u.val.val=99) ↔ _
  rw [← show (1:ZMod 100).val=1 by decide, ← show (-1:ZMod 100).val=99 by decide]
  exact or_congr (ZMod.val_injective 100).eq_iff (ZMod.val_injective 100).eq_iff
private lemma prim (z : ℂˣ) (hz : IsPrimitiveRoot z 20) : (chi z hz).IsPrimitive := by
  let f := chi z hz; let d := f.conductor
  have hd := f.conductor_dvd_level
  have small : ∀ a : Fin 101, a.val∣100 → a.val ≠ 100 → a.val∣50 ∨ a.val∣20 := by decide +kernel
  by_contra h; have e := small ⟨d,by have := Nat.le_of_dvd (by decide : 0<100) hd; omega⟩ hd h
  have notKernel (k : ℕ) (hk : k∣100) (u : (ZMod 100)ˣ) (red : ZMod.unitsMap hk u=1)
      (nu : u.val≠1 ∧ u.val≠ -1) : ¬ f.FactorsThrough k := by
    intro hf; have kh := ((f.factorsThrough_iff_ker_unitsMap hk).mp hf) red
    exact (kernel z hz u |>.mp kh).elim nu.1 nu.2
  rcases e with dvd|dvd
  · exact (notKernel 50 (by decide) (ZMod.unitOfCoprime 51 (by decide)) (by decide +kernel)
      (by decide +kernel)) (f.factorsThrough_conductor.mono f dvd (by decide))
  · exact (notKernel 20 (by decide) (ZMod.unitOfCoprime 21 (by decide)) (by decide +kernel)
      (by decide +kernel)) (f.factorsThrough_conductor.mono f dvd (by decide))
private lemma orderValue (z : ℂˣ) (hz : IsPrimitiveRoot z 20) : orderOf (chi z hz)=20 ∧
    IntermediateField.adjoin ℚ (Set.range (chi z hz)) = ℚ⟮(z:ℂ)⟯ := by
  let f := chi z hz
  let u := ZMod.unitOfCoprime 17 (by decide : Nat.Coprime 17 100)
  have ev : f (u:ZMod 100) = z := by
    rw [atUnit,show exponent100 u.val.val=1 by decide +kernel,pow_one]
  have ord : IsPrimitiveRoot f 20 := by
    constructor
    · ext1 a; simp only [MulChar.pow_apply_coe, MulChar.one_apply_coe]
      rw [show f a.val = _ from atUnit z hz a]
      change ((z:ℂ)^exponent100 a.val.val)^20=1
      rw [← pow_mul,mul_comm,pow_mul,show (z:ℂ)^20=1 from congrArg Units.val hz.pow_eq_one,one_pow]
    · intro l h; apply hz.dvd_of_pow_eq_one; apply Units.ext
      have eq := congrArg (fun g : DirichletCharacter ℂ 100 => g (u:ZMod 100)) h
      simpa only [MulChar.pow_apply_coe, MulChar.one_apply_coe, ev,
          Units.val_pow_eq_pow_val, Units.val_one] using eq
  refine ⟨ord.eq_orderOf.symm, le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
      (IntermediateField.adjoin_le_iff.mpr ?_)⟩
  · rintro _ ⟨a,rfl⟩; by_cases h : IsUnit a
    · rw [← h.unit_spec,atUnit,Units.val_pow_eq_pow_val]
      change (z:ℂ)^exponent100 h.unit.val.val ∈ ℚ⟮(z:ℂ)⟯
      exact (ℚ⟮(z:ℂ)⟯).pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (z:ℂ))
          (exponent100 h.unit.val.val)
    · rw [MulChar.map_nonunit _ h]; exact zero_mem _
  · intro a h; rw [Set.mem_singleton_iff] at h; subst a
    rw [← ev]; exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
private abbrev down : 100 ∣ 1000 := by decide
private noncomputable def lifted (z : ℂˣ) (hz : IsPrimitiveRoot z 20) := changeLevel down (chi z hz)
private lemma biTrace {L : Type*} [Field L] (x y : L) (hx : x ≠ 0) (hy : y ≠ 0) :
    x+x⁻¹=y+y⁻¹ ↔ x=y ∨ x=y⁻¹ := by
  constructor
  · intro h; field_simp [hx,hy] at h
    have e : (x-y)*(x*y-1)=0 := by linear_combination h
    rcases mul_eq_zero.mp e with a|a
    · exact Or.inl (sub_eq_zero.mp a)
    · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp a))
  · rintro (rfl|rfl)
    · rfl
    · rw [inv_inv,add_comm]
private lemma fixed (z : ℂˣ) (hz : IsPrimitiveRoot z 20) (L : Type*) [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {1000} ℚ L] :
    let E := autEquivPow L (cyclotomic.irreducible_rat (by decide : 0<1000))
    let y := (zeta 1000 ℚ L)^10
    IntermediateField.fixedField (((lifted z hz).toUnitHom.comp E.toMonoidHom).ker)=ℚ⟮y+y⁻¹⟯ := by
  let hi := cyclotomic.irreducible_rat (by decide : 0<1000)
  let E := autEquivPow L hi
  let y := (zeta 1000 ℚ L)^10
  let M := ℚ⟮y+y⁻¹⟯
  have hy : IsPrimitiveRoot y 100 := (zeta_spec 1000 ℚ L).pow_of_dvd (by decide : 10≠0) (by decide)
  have yn := hy.ne_zero (by decide)
  have inv : y⁻¹=y^99 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', show y^100=1 from hy.pow_eq_one]
  have eqPow (a b : ℕ) : y^a=y^b ↔ (a : ZMod 100)=b := by
    rw [ZMod.natCast_eq_natCast_iff, hy.eq_orderOf]
    exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨100, by decide, hy.pow_eq_one⟩ : IsOfFinOrder
        y).pow_eq_pow_iff_modEq
  have fix (σ : L ≃ₐ[ℚ] L) : σ∈M.fixingSubgroup ↔ σ (y+y⁻¹)=y+y⁻¹ := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun h => h _ (mem_adjoin_simple_self ℚ (y+y⁻¹)),fun h t ht => ?_⟩
    change t ∈ IntermediateField.adjoin ℚ {y+y⁻¹} at ht
    induction ht using IntermediateField.adjoin_induction with
    | mem a ha => rw [Set.mem_singleton_iff.mp ha]; exact h
    | algebraMap a => exact σ.commutes a
    | add _ _ _ _ h₁ h₂ => rw [map_add,h₁,h₂]
    | inv _ _ h₁ => rw [map_inv₀,h₁]
    | mul _ _ _ _ h₁ h₂ => rw [map_mul,h₁,h₂]
  have same : ((lifted z hz).toUnitHom.comp E.toMonoidHom).ker=M.fixingSubgroup := by
    ext σ; let u := E σ
    have red : ((ZMod.unitsMap down u : (ZMod 100)ˣ) : ZMod 100)=(u.val.val : ZMod 100) := by
      change ZMod.cast u.val = _; rw [ZMod.cast_eq_val]
    have ey : σ y=y^u.val.val := by
      change σ ((zeta 1000 ℚ L)^10)=_
      rw [map_pow,autEquivPow_spec L hi,←pow_mul, mul_comm, pow_mul]
    rw [fix, map_add,map_inv₀,biTrace _ _ ((map_ne_zero_iff σ σ.injective).mpr yn) yn,ey,inv]
    change (lifted z hz).toUnitHom u=1 ↔ _
    rw [lifted,changeLevel_toUnitHom,MonoidHom.comp_apply,kernel,red]
    have e1 := eqPow u.val.val 1; rw [pow_one] at e1
    rw [e1,eqPow]; norm_num; rfl
  change IntermediateField.fixedField _=M
  have gal := IsCyclotomicExtension.isGalois {1000} ℚ L
  have fin := IsCyclotomicExtension.finiteDimensional {1000} ℚ L
  rw [same,IsGalois.fixedField_fixingSubgroup]
private lemma highValue (z : ℂˣ) (hz : IsPrimitiveRoot z 20) : orderOf (lifted z hz)=20 ∧
    IntermediateField.adjoin ℚ (Set.range (lifted z hz)) = ℚ⟮(z:ℂ)⟯ := by
  have nz100 : Fact (1 < (100:ℕ)) := ⟨by decide⟩
  have nz1000 : Fact (1 < (1000:ℕ)) := ⟨by decide⟩
  have eq := orderValue z hz
  refine ⟨(orderOf_injective _ (changeLevel_injective down) _).trans eq.1,?_⟩
  rw [← eq.2]; congr 1; ext v
  constructor
  · rintro ⟨a,rfl⟩; by_cases h : IsUnit a
    · refine ⟨((ZMod.unitsMap down h.unit : (ZMod 100)ˣ) : ZMod 100),?_⟩
      exact ((changeLevel_eq_cast_of_dvd (chi z hz) down h.unit).symm).trans (congrArg
          (lifted z hz) h.unit_spec)
    · exact ⟨0,by rw [MulChar.map_nonunit _ h,MulChar.map_nonunit _ not_isUnit_zero]⟩
  · rintro ⟨a,rfl⟩; by_cases h : IsUnit a
    · obtain ⟨u,eu⟩ := ZMod.unitsMap_surjective down h.unit
      refine ⟨(u:ZMod 1000),?_⟩; rw [lifted, changeLevel_eq_cast_of_dvd,←h.unit_spec,←eu]; rfl
    · exact ⟨0,by rw [MulChar.map_nonunit _ h,MulChar.map_nonunit _ not_isUnit_zero]⟩
private def log125 (n : ℕ) := ((List.range 100).find? (fun k => 2^k % 125=n%125)).getD 0
private lemma labelTable : log125 7=85 ∧ log25 47=17 ∧
    ∀ b : Fin 125, b.val.Coprime 125 → 2^(log125 b.val)%125=b.val ∧
      (log125 b.val)%20=log25 (b.val%25) := by decide +kernel
private lemma highAt (z : ℂˣ) (hz : IsPrimitiveRoot z 20) (u : (ZMod 1000)ˣ) :
    lifted z hz u.val = (z:ℂ) ^ ((17 * log125 u.val.val + if u.val.val%4=3 then 10 else 0)%20) := by
  let v := ZMod.unitsMap down u
  have ev : lifted z hz u.val = (z:ℂ)^exponent100 v.val.val :=
    (changeLevel_eq_cast_of_dvd (chi z hz) down u).trans (atUnit z hz v |>.trans
        (Units.val_pow_eq_pow_val ..))
  have red : v.val.val=u.val.val%100 := by
    change (ZMod.cast u.val : ZMod 100).val=_; rw [ZMod.cast_eq_val,ZMod.val_natCast]
  rw [ev,red]; congr 1
  have t : ∀ i : Fin 1000, i.val.Coprime 1000 → exponent100 (i.val%100)=
      (17 * log125 i.val + if i.val%4=3 then 10 else 0)%20 := by decide +kernel
  exact t ⟨_,ZMod.val_lt _⟩ (ZMod.val_coe_unit_coprime u)
/-- **The Conrey character of label seven at level one thousand.**
This even character has order twenty and conductor one hundred. It is induced by label
forty-seven at level one hundred. With two as the generator at five, seven has discrete
logarithm 85 modulo 125, and forty-seven has logarithm 17 modulo 25. At two both labels give
the sign character modulo four. The values generate the twentieth cyclotomic field. Inside
the thousandth cyclotomic field the fixed field is the maximal real subfield of the hundredth
cyclotomic field, generated by a primitive hundredth root plus its inverse.
Source: posed as an exercise in Andrew Sutherland, MIT 18.785 Number Theory I, Fall 2021,
Problem Set 9, Problem 3(h), p. 5,
<https://math.mit.edu/classes/18.785/2021fa/ProblemSet9.pdf#page=5>. The primitive label, character
values, kernel and field identifications are derived here. -/
public theorem conrey_seven_modulo_one_thousand_fields_and_primitive_label :
    let z := Complex.exp (2 * Real.pi * Complex.I / 20)
    let logg (q d n : ℕ) := ((List.range d).find? fun k => 2^k%q=n%q).getD 0
    logg 125 100 7=85 ∧ logg 25 20 47=17 ∧ 7%8=7 ∧ 47%4=3 ∧
    ∃ (χ : DirichletCharacter ℂ 1000) (ψ : DirichletCharacter ℂ 100),
      (∀ u : (ZMod 1000)ˣ, χ u.val=z^((17*logg 125 100 u.val.val+
        (if u.val.val%4=3 then 10 else 0))%20)) ∧
      (∀ u : (ZMod 100)ˣ, ψ u.val=z^((17*logg 25 20 u.val.val+
        (if u.val.val%4=3 then 10 else 0))%20)) ∧
      χ.Even ∧ orderOf χ=20 ∧ χ.conductor=100 ∧ ψ.IsPrimitive ∧ χ=changeLevel (by decide) ψ ∧
      IntermediateField.adjoin ℚ (Set.range χ)=ℚ⟮z⟯ ∧
      ∀ (L : Type*) [Field L] [Algebra ℚ L] [IsCyclotomicExtension {1000} ℚ L],
        let E := autEquivPow L (cyclotomic.irreducible_rat (by decide : 0<1000))
        let y := (zeta 1000 ℚ L)^10
        IntermediateField.fixedField ((χ.toUnitHom.comp E.toMonoidHom).ker)=ℚ⟮y+y⁻¹⟯ := by
  let z := Complex.exp (2*Real.pi*Complex.I/20)
  let u := Units.mk0 z (Complex.exp_ne_zero _)
  have h : IsPrimitiveRoot u 20 := by
    exact IsPrimitiveRoot.coe_units_iff.mp (Complex.isPrimitiveRoot_exp 20 (by decide))
  have val := highValue u h
  refine ⟨labelTable.1,labelTable.2.1,by decide,by decide,lifted u h,chi u h,highAt u h,?_,?_,
    val.1,conductor_changeLevel (chi u h) down |>.trans (prim u h),prim u h,rfl,val.2,fixed u h⟩
  · intro a; exact (atUnit u h a).trans (Units.val_pow_eq_pow_val ..)
  · change lifted u h (-1)=1; let b := (-1:(ZMod 1000)ˣ)
    have hex : (17*log125 b.val.val+(if b.val.val%4=3 then 10 else 0))%20=0 := by decide +kernel
    exact (highAt u h b).trans (by rw [hex,pow_zero])
end MetaMathlibExt
