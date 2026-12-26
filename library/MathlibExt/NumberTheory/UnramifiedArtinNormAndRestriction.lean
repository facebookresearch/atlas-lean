/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic

/-!
# Both unramified reciprocity diagrams for constant-field towers

A coefficient automorphism acts on Laurent series without changing the order of the
first nonzero coefficient. The coefficient Galois group is also a Galois group for the
extension of Laurent series fields. Taking the product of the conjugates therefore
multiplies this order by the degree of the constant-field extension.
-/

namespace MathlibExt.NumberTheory
open HahnSeries
noncomputable section

private def lift {k E : Type*} [Field k] [Field E] (f : k →+* E) :
    LaurentSeries k →+* LaurentSeries E where
  toFun x := x.map f
  map_zero' := by ext; simp
  map_one' := by ext; simp [coeff_one,apply_ite]
  map_add' x y := by ext; simp
  map_mul' x y := HahnSeries.map_mul f.toNonUnitalRingHom
private def perm {k : Type*} [Field k] (g : k ≃+* k) : LaurentSeries k ≃+* LaurentSeries k :=
  RingEquiv.ofRingHom (lift g.toRingHom) (lift g.symm.toRingHom)
    (by ext x i; exact g.apply_symm_apply _) (by ext x i; exact g.symm_apply_apply _)
private lemma orderLift {k E : Type*} [Field k] [Field E] (f : k →+* E) (x : LaurentSeries k)
    (hx : x ≠ 0) :
    (lift f x).order=x.order := by
  have hy : f (x.coeff x.order)≠0 := (map_ne_zero f).mpr (coeff_order_eq_zero.not.mpr hx)
  have pos : lift f x≠0 := (map_ne_zero (lift f)).mpr hx
  apply le_antisymm (order_le_of_coeff_ne_zero (show (lift f x).coeff x.order≠0 from hy))
  apply order_le_of_coeff_ne_zero; intro z; apply (coeff_order_eq_zero.not.mpr pos)
  change f (x.coeff _)=0; rw [z,map_zero]
private def ord {k : Type*} [Field k] : (LaurentSeries k)ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd u.val.order
  map_one' := congrArg Multiplicative.ofAdd order_one
  map_mul' x y := congrArg Multiplicative.ofAdd (order_mul x.ne_zero y.ne_zero)
private def symbol {k E : Type*} [Field k] [Fintype k] [Field E] [Algebra k E] [Finite E] :
    (LaurentSeries k)ˣ →* (LaurentSeries E ≃+* LaurentSeries E) :=
  (zpowersHom _ (perm (FiniteField.frobeniusAlgEquivOfAlgebraic k E).toRingEquiv)).comp ord

private lemma normOrd (k E : Type*) [Field k] [Finite k] [Field E] [Finite E] [Algebra k E]
    (x : (LaurentSeries E)ˣ) :
    let := (lift (algebraMap k E)).toAlgebra
    ((Algebra.norm (LaurentSeries k) x.val)).order=(Module.finrank k E:ℤ)*x.val.order := by
  classical
  let := (lift (algebraMap k E)).toAlgebra
  let := Fintype.ofFinite k; let := Fintype.ofFinite E
  let G := E ≃ₐ[k] E
  let act : MulSemiringAction G (LaurentSeries E) := {
    smul g x := lift g.toRingHom x
    one_smul x := by ext; rfl
    mul_smul a b x := by ext; rfl
    smul_zero g := map_zero _
    smul_add g := map_add _
    smul_one g := map_one _
    smul_mul g := map_mul _ }
  let grp : IsGaloisGroup G (LaurentSeries k) (LaurentSeries E) := {
    faithful := ⟨fun {g h} eq ↦ AlgEquiv.ext (fun a ↦ by
      have H := congrArg (fun z : LaurentSeries E ↦ z.coeff 0) (eq (single 0 a));
      change g ((single 0 a : LaurentSeries E).coeff 0)=
        h ((single 0 a : LaurentSeries E).coeff 0) at H
      simpa using H)⟩
    commutes := ⟨fun g a b ↦ by
      change lift g.toRingHom (lift (algebraMap k E) a*b)=lift (algebraMap k E) a*_
      rw [map_mul]; congr 1; ext; apply g.commutes⟩
    isInvariant := ⟨fun b fix ↦ by
      choose f hf using fun i ↦ Algebra.IsInvariant.isInvariant (A := k) (G := G) (b.coeff i)
        (fun g ↦ by
          have h := congrArg (fun z : LaurentSeries E ↦ z.coeff i) (fix g)
          change g (b.coeff i) = b.coeff i at h
          rw [AlgEquiv.smul_def]
          exact h)
      have h : Function.support f ⊆ b.support := fun i hi ↦ by
        intro bz; exact hi ((algebraMap k E).injective (by rw [hf,map_zero]; exact bz))
      exact ⟨⟨f,b.isPWO_support.mono h⟩,HahnSeries.ext (funext hf)⟩⟩ }
  let := IsGaloisGroup.finiteDimensional G (LaurentSeries k) (LaurentSeries E)
  let := IsGaloisGroup.isGalois G (LaurentSeries k) (LaurentSeries E)
  let e := IsGaloisGroup.mulEquivAlgEquiv G (LaurentSeries k) (LaurentSeries E)
  have prod := Algebra.norm_eq_prod_automorphisms (K := LaurentSeries k)
    (L := LaurentSeries E) x.val
  rw [← e.toEquiv.prod_comp] at prod
  have eq : Units.map (lift (algebraMap k E)).toMonoidHom
      (Units.map (Algebra.norm (LaurentSeries k)) x) =
      ∏ g : G, Units.map (lift g.toRingHom).toMonoidHom x := by
    apply Units.ext; rw [Units.coe_prod]; exact prod
  have o := congrArg (ord (k := E)) eq
  rw [map_prod] at o
  have same (g : G) : ord (Units.map (lift g.toRingHom).toMonoidHom x)=ord x :=
    congrArg Multiplicative.ofAdd (orderLift g.toRingHom x.val x.ne_zero)
  simp_rw [same,Finset.prod_const,Finset.card_univ] at o
  have Z := congrArg Multiplicative.toAdd o
  change (lift _ _).order= (Fintype.card G:ℤ)*x.val.order at Z
  rwa [orderLift _ _ (Units.ne_zero (Units.map (Algebra.norm (LaurentSeries k)) x)),
    ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank] at Z

private def autoLift {E : Type*} [Field E] :
    (E ≃+* E) →* (LaurentSeries E ≃+* LaurentSeries E) where
  toFun := perm
  map_one' := by ext x i; rfl
  map_mul' _ _ := by ext x i; rfl
private lemma lifted {k E : Type*} [Field k] [Fintype k] [Field E] [Algebra k E] [Finite E]
    (x : (LaurentSeries k)ˣ) (y : LaurentSeries E) (n : ℤ) :
    (symbol x y).coeff n =
      ((FiniteField.frobeniusAlgEquivOfAlgebraic k E)^x.val.order) (y.coeff n) := by
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic k E
  let e : (E ≃ₐ[k] E) →* (E ≃+* E) :=
      {toFun := AlgEquiv.toRingEquiv, map_mul' := by intros; rfl, map_one' := rfl}
  change (((autoLift (e F))^x.val.order) y).coeff n=_
  rw [← map_zpow,← map_zpow]; rfl
private lemma compatible {E L : Type*} [Field E] [Field L] (i : E →+* L) (g : E ≃+* E) (h : L ≃+* L)
    (eq : ∀ x, h (i x) = i (g x)) (z : ℤ) : ∀ x, (h^z) (i x)=i ((g^z) x) := by
  induction z using Int.induction_on with
  | zero => intro x; simp
  | succ n ih =>
    intro x; rw [zpow_add_one,zpow_add_one]; exact (congrArg (h^n) (eq x)).trans (ih (g x))
  | pred n ih =>
    intro x; rw [zpow_sub_one,zpow_sub_one]
    have v : h.symm (i x)=i (g.symm x) := h.injective (by simp [eq])
    exact (congrArg (h^(-(n:ℤ))) v).trans (ih (g.symm x))

/-- **Norm and restriction commute with unramified Artin symbols in a constant-field tower.**
In a tower of finite fields form Laurent series in a common parameter. The symbols on
units of the Laurent series fields are the powers of coefficientwise arithmetic Frobenius
with exponent the Laurent order. Passing from the middle field to its norm in the bottom
field gives the same automorphism on the top field. Restricting the upper symbol to the
middle Laurent series field gives the lower one. The tower hypothesis `IsScalarTower k E L`
follows the source's setting; the proof does not use it.

Source: Andrew V. Sutherland, MIT 18.786 *Number Theory II*, Spring 2018, Lecture 31,
Lemma 31.5, p. 3 (both diagrams, for towers of finite Galois extensions of nonarchimedean
local fields; the second is left as an exercise there), specialized to unramified
constant-field towers, with the symbols in the Frobenius form of Theorem 31.7, p. 4,
<https://math.mit.edu/classes/18.786/2018/LectureNotes31.pdf>. -/
public theorem unramified_artin_norm_and_restriction (k E L : Type*) [Field k] [Fintype k]
    [Field E] [Fintype E] [Field L] [Finite L] [Algebra k E] [Algebra E L] [Algebra k L]
    [_h : IsScalarTower k E L] :
    ∃ (j : LaurentSeries k →+* LaurentSeries E) (i : LaurentSeries E →+* LaurentSeries L),
    (∀ x n, (j x).coeff n=algebraMap k E (x.coeff n)) ∧
    (∀ x n, (i x).coeff n=algebraMap E L (x.coeff n)) ∧
    letI := j.toAlgebra
    ∃ (a : (LaurentSeries k)ˣ →* (LaurentSeries E ≃+* LaurentSeries E))
      (b : (LaurentSeries k)ˣ →* (LaurentSeries L ≃+* LaurentSeries L))
      (c : (LaurentSeries E)ˣ →* (LaurentSeries L ≃+* LaurentSeries L)),
      (∀ x y n, (a x y).coeff n =
        ((FiniteField.frobeniusAlgEquivOfAlgebraic k E)^x.val.order) (y.coeff n)) ∧
      (∀ x y n, (b x y).coeff n =
        ((FiniteField.frobeniusAlgEquivOfAlgebraic k L)^x.val.order) (y.coeff n)) ∧
      (∀ x y n, (c x y).coeff n =
        ((FiniteField.frobeniusAlgEquivOfAlgebraic E L)^x.val.order) (y.coeff n)) ∧
      (∀ x, b (Units.map (Algebra.norm (LaurentSeries k)) x)=c x) ∧ ∀ x y, b x (i y)=i (a x y) := by
  classical
  refine ⟨lift (algebraMap k E),lift (algebraMap E L),fun _ _ ↦ rfl,fun _ _ ↦ rfl,?_⟩
  let := (lift (algebraMap k E)).toAlgebra
  refine ⟨symbol,symbol,symbol,?_,?_,?_,?_,?_⟩
  · exact lifted
  · exact lifted
  · exact lifted
  · intro x; ext y n; rw [lifted,lifted]
    have z := normOrd k E x
    change (Algebra.norm (LaurentSeries k) x.val).order=_ at z
    change ((FiniteField.frobeniusAlgEquivOfAlgebraic k L)^
      (Algebra.norm (LaurentSeries k) x.val).order) _=_
    rw [z,zpow_mul,zpow_natCast]
    let f := FiniteField.frobeniusAlgEquivOfAlgebraic k L
    let h := FiniteField.frobeniusAlgEquivOfAlgebraic E L
    have same : (f^Module.finrank k E).toRingEquiv=h.toRingEquiv := by
      ext a; change (f^Module.finrank k E) a=a^(Fintype.card E)
      rw [AlgEquiv.coe_pow]; dsimp only [f]
      rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
        Module.card_eq_pow_finrank (K := k) (V := E)]
    let liftK : (L ≃ₐ[k] L) →* (L ≃+* L) :=
      {toFun := AlgEquiv.toRingEquiv,map_one' := rfl,map_mul' := by intros; rfl}
    let liftE : (L ≃ₐ[E] L) →* (L ≃+* L) :=
      {toFun := AlgEquiv.toRingEquiv,map_one' := rfl,map_mul' := by intros; rfl}
    change (liftK ((f^_)^_) : L ≃+* L) _=(liftE (h^_) : L ≃+* L) _
    rw [map_zpow,map_zpow]; rw [show liftK (f^Module.finrank k E)=liftE h from same]
  · intro x y; ext n; rw [lifted]; change _=algebraMap E L ((symbol x y).coeff n); rw [lifted]
    let f := FiniteField.frobeniusAlgEquivOfAlgebraic k E
    let g := FiniteField.frobeniusAlgEquivOfAlgebraic k L
    let gE : (E ≃ₐ[k] E) →* (E ≃+* E) :=
      {toFun := AlgEquiv.toRingEquiv,map_one' := rfl,map_mul' := by intros; rfl}
    let gL : (L ≃ₐ[k] L) →* (L ≃+* L) :=
      {toFun := AlgEquiv.toRingEquiv,map_one' := rfl,map_mul' := by intros; rfl}
    change (gL (g^_) : L ≃+* L) (algebraMap E L _) = algebraMap E L ((gE (f^_) : E ≃+* E) _)
    rw [map_zpow,map_zpow]; exact compatible _ _ _ (fun a ↦ (map_pow _ a _).symm) _ _

end
end MathlibExt.NumberTheory
