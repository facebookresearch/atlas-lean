/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic

namespace MetaMathlibExt
open Matrix Module Algebra
open scoped MatrixGroups commutatorElement
noncomputable section
variable (k E : Type*) [Field k] [Field E] [Fintype k] [Finite E] [Algebra k E]
    [IsQuadraticExtension k E]
local notation "bar" => FiniteField.frobeniusAlgEquivOfAlgebraic k E
private lemma square_bar (z : E) : bar (bar z)=z := by
  let finiteEnum : Fintype E := Fintype.ofFinite E
  change (z^Fintype.card k)^Fintype.card k=z
  rw [←pow_mul,←sq,←IsQuadraticExtension.finrank_eq_two k E,
    ←Module.card_eq_pow_finrank,FiniteField.pow_card]
private lemma trace_expr (z : E) : algebraMap k E (Algebra.trace k E z)=z+bar z := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,IsQuadraticExtension.finrank_eq_two,
    Finset.sum_range_succ,
    Finset.sum_range_one,pow_zero,pow_one,pow_one,Nat.card_eq_fintype_card]; rfl
private lemma trace_one : ∃ t : E, t+bar t=1 := by
  obtain ⟨t,ht⟩ := Algebra.trace_surjective k E 1
  exact ⟨t,by rw [←trace_expr,ht,map_one]⟩
private lemma moved : ∃ t : E, bar t≠t := by
  by_contra! eq
  have h : FiniteField.frobeniusAlgHom k E=1 := by ext x; exact eq x
  have o := FiniteField.orderOf_frobeniusAlgHom k E
  rw [h,orderOf_one,IsQuadraticExtension.finrank_eq_two] at o; contradiction

/-- Coordinates for the short-root matrices in the unitary group of a hyperbolic plane and line. -/
@[ext] public structure conradUnitaryRoot where
  v : E
  w : E
  normTrace : w + bar w = -(bar v*v)
local notation "𝕌" => conradUnitaryRoot k E

public instance conradRootOne : One 𝕌 := ⟨⟨0,0,by simp⟩⟩
public instance conradRootMul : Mul 𝕌 := ⟨fun x y ↦ ⟨x.v+y.v,x.w+y.w-bar x.v*y.v,by
  rw [map_sub,map_add,map_mul,square_bar,map_add]; linear_combination x.normTrace + y.normTrace⟩⟩
public instance conradRootInv : Inv 𝕌 := ⟨fun x ↦ ⟨-x.v,bar x.w,by
  rw [square_bar,map_neg]; linear_combination x.normTrace⟩⟩
public instance conradRootGroup : Group 𝕌 := Group.ofLeftAxioms
  (fun x y z ↦ by
    ext
    · exact add_assoc ..
    · change x.w+y.w-bar x.v*y.v+z.w-bar (x.v+y.v)*z.v =
        x.w+(y.w+z.w-bar y.v*z.v)-bar x.v*(y.v+z.v)
      rw [map_add]; ring)
  (fun x ↦ by
    ext
    · exact zero_add _
    · change 0+x.w-bar 0*x.v=x.w; simp)
  (fun x ↦ by
    ext
    · exact neg_add_cancel _
    · change bar x.w+x.w-bar (-x.v)*x.v=0
      rw [map_neg]; linear_combination x.normTrace)

omit [Finite E] in
private lemma v_one : (1 : 𝕌).v=0 := rfl
omit [Finite E] in
private lemma w_one : (1 : 𝕌).w=0 := rfl
private lemma v_mul (x y : 𝕌) : (x*y).v=x.v+y.v := rfl
private lemma w_mul (x y : 𝕌) : (x*y).w=x.w+y.w-bar x.v*y.v := rfl
private def mat (v w : E) : Matrix (Fin 3) (Fin 3) E := !![1,w,-bar v;0,1,0;0,v,1]

/-- The defining determinant-one matrix. -/
public def conradRootMatrix : 𝕌 →* SL(3,E) where
  toFun g := ⟨mat k E g.v g.w,by simp [mat,Matrix.det_fin_three]⟩
  map_one' := by
    apply Subtype.ext; change mat k E _ _=1; rw [v_one,w_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat]
  map_mul' x y := by
    apply Subtype.ext; change mat k E _ _=mat k E _ _*mat k E _ _
    rw [v_mul,w_mul]; unfold mat; rw [map_add]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_three]; ring

/-- The additive short-root coordinate, written multiplicatively to define its kernel. -/
public def conradRootProjection : 𝕌 →* Multiplicative E where
  toFun g := Multiplicative.ofAdd g.v
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma coordinates (z : E) : ∃ x : 𝕌, x.v=z := by
  obtain ⟨t,ht⟩ := trace_one k E
  refine ⟨⟨z,-(bar z*z)*t,?_⟩,rfl⟩
  rw [map_mul,map_neg,map_mul,square_bar]; linear_combination -(bar z*z)*ht
private lemma comm (x y : 𝕌) : ⁅x,y⁆.v=0 ∧ ⁅x,y⁆.w=bar y.v*x.v-bar x.v*y.v := by
  simp only [commutatorElement_def]; constructor
  · change x.v+y.v+ -x.v+ -y.v=0; ring
  · change x.w+y.w-bar x.v*y.v + bar x.w - bar (x.v+y.v)* -x.v + bar y.w
      - bar (x.v+y.v+ -x.v)* -y.v = _
    simp only [map_add,map_neg]; linear_combination x.normTrace+y.normTrace
private lemma center : Subgroup.center 𝕌=(conradRootProjection k E).ker := by
  ext x; rw [Subgroup.mem_center_iff]; change (∀ y : 𝕌, y*x=x*y) ↔ x.v=0
  constructor
  · intro cen; by_contra nz; obtain ⟨t,ht⟩ := moved k E
    obtain ⟨y,hy⟩ := coordinates k E (x.v*t)
    have h := congrArg conradUnitaryRoot.w (cen y)
    change y.w+x.w-bar y.v*x.v=x.w+y.w-bar x.v*y.v at h
    rw [hy,map_mul] at h
    have z : (bar t-t)*(bar x.v*x.v)=0 := by linear_combination -h
    exact (mul_ne_zero (sub_ne_zero.mpr ht) (mul_ne_zero ((map_ne_zero (f:=bar)).mpr nz) nz)) z
  · intro h y; ext
    · change y.v+x.v=x.v+y.v; ring
    · change y.w+x.w-bar y.v*x.v=x.w+y.w-bar x.v*y.v; rw [h,map_zero]; ring
private lemma derived : commutator 𝕌=(conradRootProjection k E).ker := by
  apply le_antisymm (Group.Abelianization.commutator_le_ker _)
  intro z hz; change z.v=0 at hz
  have tr := z.normTrace; rw [hz,map_zero,mul_zero,neg_zero] at tr
  obtain ⟨t,ht⟩ := trace_one k E
  obtain ⟨x,hx⟩ := coordinates k E 1
  obtain ⟨y,hy⟩ := coordinates k E (-(z.w*t))
  have eq : ⁅x,y⁆=z := by
    ext
    · rw [(comm k E x y).1,hz]
    · rw [(comm k E x y).2,hx,hy,map_one,map_neg,map_mul]
      linear_combination z.w*ht - bar t*tr
  rw [←eq]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
private def anti : AddSubgroup E := (Algebra.trace k E).ker.toAddSubgroup
private lemma anti_iff (x : E) : x ∈ anti k E ↔ x+bar x=0 := by
  change Algebra.trace k E x=0 ↔ _
  rw [←(algebraMap k E).injective.eq_iff,trace_expr,map_zero]
omit [Finite E] [Fintype k] in
private lemma card_anti [Finite k] : Nat.card (anti k E)=Nat.card k := by
  let f := (Algebra.trace k E).toAddMonoidHom
  have t := AddSubgroup.card_mul_index f.ker
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr (Algebra.trace_surjective k E),
    Nat.card_congr AddSubgroup.topEquiv.toEquiv,(Module.natCard_eq_pow_finrank (K:=k) (V:=E)),
    IsQuadraticExtension.finrank_eq_two] at t
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=k)); exact t.trans (sq _)
private lemma kernel_card : Nat.card (conradRootProjection k E).ker=Nat.card k := by
  let e : (conradRootProjection k E).ker ≃ anti k E :=
    { toFun z := ⟨z.val.w,(anti_iff k E _).2 (by
        have h := z.val.normTrace; have eq : z.val.v=0 := z.2; simpa [eq] using h)⟩
      invFun w := ⟨⟨0,w.val,by simpa using (anti_iff k E _).mp w.2⟩,rfl⟩
      left_inv z := Subtype.ext (conradUnitaryRoot.ext
        (show 0=z.val.v from (show z.val.v=0 from z.2).symm) rfl)
      right_inv _ := rfl }
  exact (Nat.card_congr e).trans (card_anti k E)

/-- **The finite unitary short-root group is a nonsplit central extension of order $q^3$.**
Over a finite field $\mathbb F_q$, let $U\subset\mathrm{SU}_3$ be the short-root group for the
Hermitian form on $\mathbb F_{q^2}^3$ given by a hyperbolic plane and a unit line. The projection
has trace-zero kernel, which equals both the center and the derived group. Conjugating by the split
diagonal torus scales the two coordinates with weights one and two.

Source: Brian Conrad, *Examples of relative roots*, Math 249B, Example 4.2, pp. 5–6,
<https://math.stanford.edu/~conrad/249BW16Page/handouts/relroots.pdf#page=5>. The finite-field
orders, the identification of the kernel with the center, full commutator image and nonsplitting
on rational points are derived here. -/
public theorem finite_unitary_short_root_extension :
    let ρ := conradRootMatrix k E
    let π := conradRootProjection k E
    let herm (x y : Fin 3 → E) := x 0*bar (y 1)+x 1*bar (y 0)+x 2*bar (y 2)
    (∀ g, (ρ g).val=!![1,g.w,-bar g.v;0,1,0;0,g.v,1]) ∧ Function.Injective ρ ∧
    (∀ (g : 𝕌) (x y), herm ((ρ g).val *ᵥ x) ((ρ g).val *ᵥ y)=herm x y) ∧
    Function.Surjective π ∧ π.ker=Subgroup.center 𝕌 ∧ π.ker=commutator 𝕌 ∧
    Nat.card π.ker=Nat.card k ∧ Nat.card 𝕌=(Nat.card k)^3 ∧
    (∀ g : 𝕌, g ∈ π.ker ↔ g.v=0 ∧ g.w+bar g.w=0) ∧
    (¬∃ s : Multiplicative E →* 𝕌, π.comp s=MonoidHom.id _) ∧
    ∀ (t : kˣ) (g : 𝕌), ∃ g' : 𝕌, g'.v=algebraMap k E t * g.v ∧
      g'.w=(algebraMap k E t)^2*g.w ∧
      (ρ g').val = Matrix.diagonal ![algebraMap k E t,algebraMap k E (t⁻¹:kˣ),1] * (ρ g).val *
        Matrix.diagonal ![algebraMap k E (t⁻¹:kˣ),algebraMap k E t,1] := by
  classical
  intro ρ π herm
  have sur : Function.Surjective π := fun v ↦ by
    obtain ⟨x,h⟩ := coordinates k E v.toAdd; exact ⟨x,h⟩
  have size := Subgroup.card_mul_index π.ker
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr sur,Nat.card_congr Subgroup.topEquiv.toEquiv,
    kernel_card] at size
  change Nat.card k*Nat.card E=Nat.card 𝕌 at size
  rw [(Module.natCard_eq_pow_finrank (K:=k) (V:=E)),IsQuadraticExtension.finrank_eq_two] at size
  refine ⟨fun _ ↦ rfl,?_,?_,sur,(center k E).symm,(derived k E).symm,kernel_card k E,
    size.symm.trans (by ring),?_,?_,?_⟩
  · intro a b h; exact conradUnitaryRoot.ext (congrArg (fun m : SL(3,E) ↦ m 2 1) h)
      (congrArg (fun m : SL(3,E) ↦ m 0 1) h)
  · intro g x y
    change herm (mat k E g.v g.w *ᵥ x) (mat k E g.v g.w *ᵥ y)=herm x y
    have act (z : Fin 3 → E) : mat k E g.v g.w *ᵥ z =
        ![z 0+g.w*z 1-bar g.v*z 2,z 1,g.v*z 1+z 2] := by
      ext i; fin_cases i <;> simp [mat,Matrix.mulVec,dotProduct,Fin.sum_univ_three]; ring
    rw [act,act]
    change (x 0+g.w*x 1-bar g.v*x 2)*bar (y 1) + x 1*bar (y 0+g.w*y 1-bar g.v*y 2)
      + (g.v*x 1+x 2)*bar (g.v*y 1+y 2) = x 0*bar (y 1)+x 1*bar (y 0)+x 2*bar (y 2)
    simp only [map_add,map_sub,map_mul,square_bar]
    linear_combination (x 1 * bar (y 1))*g.normTrace
  · intro g; change g.v=0 ↔ _
    exact ⟨fun h ↦ ⟨h,by simpa only [h,map_zero,mul_zero,neg_zero] using g.normTrace⟩,And.left⟩
  · rintro ⟨s,hs⟩; obtain ⟨t,ht⟩ := moved k E
    let f (v : E) := s (Multiplicative.ofAdd v)
    have v (x : E) : (f x).v=x := congrArg Multiplicative.toAdd
      (DFunLike.congr_fun hs (Multiplicative.ofAdd x))
    have e : f 1*f t=f t*f 1 := by
      exact (s.map_mul _ _).symm.trans ((congrArg s (mul_comm _ _)).trans (s.map_mul _ _))
    have z := congrArg conradUnitaryRoot.w e
    rw [w_mul,w_mul,v,v,map_one] at z
    exact ht (by linear_combination z)
  · intro t g; let u := algebraMap k E (t:k)
    have fix : bar u=u := (bar).commutes _
    let g' : 𝕌 := ⟨u*g.v,u^2*g.w,by
      rw [map_mul,map_pow,fix,map_mul,fix]; linear_combination u^2*g.normTrace⟩
    refine ⟨g',rfl,rfl,?_⟩
    have inv : u*algebraMap k E ((t⁻¹:kˣ):k)=1 := by rw [←map_mul,Units.mul_inv,map_one]
    change mat k E (u*g.v) (u^2*g.w)=_ * mat k E g.v g.w * _
    let v := algebraMap k E ((t⁻¹:kˣ):k)
    change mat k E (u*g.v) (u^2*g.w) = diagonal ![u,v,1]*mat k E g.v g.w*diagonal ![v,u,1]
    unfold mat; rw [map_mul,fix]
    have vu : v*u=1 := (mul_comm ..).trans inv
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.diagonal_mul,Matrix.mul_diagonal,vu] <;> ring
    exact inv.symm

end
end MetaMathlibExt
