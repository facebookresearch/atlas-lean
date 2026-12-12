/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.AlgebraicGeometry.EllipticCurve.CoordinateRingDVR
import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionCardinality
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic

/-! # Three-torsion ideal classes on the affine cubic -/

namespace MetaMathlibExt
namespace CubicFlex
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing Polynomial
open scoped nonZeroDivisors
noncomputable section
private abbrev W : Affine ℂ :=
  ⟨0, 0, 0, 0, -1⟩

private abbrev A :=
  W.CoordinateRing

private abbrev P :=
  W.Point

private abbrev Cl :=
  Additive (ClassGroup A)

private instance elliptic : W.IsElliptic := by
  constructor; apply isUnit_iff_ne_zero.mpr;
  norm_num [W, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]

private instance dedekind : IsDedekindDomain A := by
  refine (isDedekindDomain_iff_isDiscreteValuationRing_atPrime).mpr ⟨?_, ?_⟩
  · infer_instance
  · intro I hi hP; exact isDiscreteValuationRing_localization hi

private abbrev cl : P →+ Cl :=
  Point.toClass

private lemma onto : Function.Surjective cl := by
  classical
  intro z; obtain ⟨J, Z⟩ := ClassGroup.mk0_surjective z.toMul
  have aux (I : Ideal A) :
    ∀ hI : I ≠ 0,
      Additive.ofMul
          (ClassGroup.mk0 (⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩ : (Ideal A)⁰)) ∈
        cl.range := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ I unit =>
      intro hi
      have U : I = 1 := (Ideal.isUnit_iff.mp unit).trans Ideal.one_eq_top.symm
      subst I
      refine ⟨0, ?_⟩
      change cl 0 = Additive.ofMul (ClassGroup.mk0 (1 : (Ideal A)⁰))
      rw [map_zero, map_one]; rfl
    | h₃ I Q hI prime ih =>
      intro hN; have : Q.IsPrime := Ideal.isPrime_of_prime prime
      obtain ⟨x, y, hxy, eq⟩ := exists_eq_XYIdeal (W := W) prime.ne_zero
      let q : (Ideal A)⁰ := ⟨Q, mem_nonZeroDivisors_iff_ne_zero.mpr prime.ne_zero⟩
      let i : (Ideal A)⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
      have qmem : Additive.ofMul (ClassGroup.mk0 q) ∈ cl.range := by
        let h := W.equation_iff_nonsingular.mp hxy
        refine ⟨.some x y h, ?_⟩;
        change ClassGroup.mk W.FunctionField (XYIdeal' h) = ClassGroup.mk0 q
        rw [← ClassGroup.mk_mk0 W.FunctionField]; congr 1; apply Units.ext;
        change
          (XYIdeal W x (C y) : FractionalIdeal A⁰ W.FunctionField) =
            (Q : FractionalIdeal A⁰ W.FunctionField);
        rw [eq]
      change Additive.ofMul (ClassGroup.mk0 (q * i)) ∈ cl.range; rw [map_mul];
      exact cl.range.add_mem qmem (ih hI)
  obtain ⟨p, hp⟩ := aux J.val (mem_nonZeroDivisors_iff_ne_zero.mp J.2);
  exact ⟨p, hp.trans (congrArg Additive.ofMul Z)⟩

private lemma equation (x y : ℂ) : W.Equation x y ↔ y ^ 2 = x ^ 3 - 1 := by
  simp [equation_iff, W]; ring_nf

private lemma kill {x y : ℂ} (h : W.Nonsingular x y) :
    (3 : ℤ) • (Point.some x y h) = 0 ↔ x = 0 ∨ x ^ 3 = 4 := by
  rw [Point.smul_some_eq_zero_iff W h, ψ_three, evalEval_C]
  have E : W.Ψ₃.eval x = 3 * x * (x ^ 3 - 4) := by simp [Ψ₃, b₂, b₄, b₆, b₈]; ring
  rw [E]; simp [mul_eq_zero, sub_eq_zero]

private lemma killCl {x y : ℂ} (h : W.Nonsingular x y) :
    (3 : ℤ) • cl (.some x y h) = 0 ↔ x = 0 ∨ x ^ 3 = 4 := by
  rw [← map_zsmul, ← cl.map_zero, Point.toClass_injective.eq_iff]; exact kill h

private lemma flexCube {x y : ℂ} (h : W.Nonsingular x y) (hx : x = 0 ∨ x ^ 3 = 4) :
    XYIdeal W x (C y) ^ 3 = YIdeal W (linePolynomial x y (3 * x ^ 2 / (2 * y))) := by
  classical
  have E : y ^ 2 = x ^ 3 - 1 := (equation x y).mp h.1
  have y0 : y ≠ 0 := by
    rcases hx with hx | hx <;> intro H <;> rw [H] at E <;> rw [hx] at E <;> norm_num at E
  have ny : y ≠ W.negY x y := by
    change y ≠ -y - 0 * x - 0; intro eq; apply y0;
    linear_combination eq / 2
  let l := W.slope x x y y
  have den : l * (2 * y) = 3 * x ^ 2 := by
    dsimp [l]; rw [slope_of_Y_ne rfl ny];
    simp [negY]; field_simp; ring
  have slope : l = 3 * x ^ 2 / (2 * y) := (eq_div_iff (mul_ne_zero (by norm_num) y0)).mpr den
  have f : x * (x ^ 3 - 4) = 0 := by rcases hx with h | h <;> rw [h] <;> ring
  have L : l ^ 2 = 3 * x := by
    apply
      (mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) y0)) (b :=
        l ^ 2) (c := 3 * x));
    linear_combination (l * (2 * y) + 3 * x ^ 2) * den - 12 * x * E - 3 * f
  have ax : W.addX x x l = x := by simp [addX]; linear_combination L
  have ay : W.addY x x y l = W.negY x y := by
    rw [addY, negAddY, ax, sub_self, mul_zero, zero_add]
  have B := XYIdeal_mul_XYIdeal h.1 h.1 (fun H ↦ ny H.2);
  change
    XIdeal W (W.addX x x l) * (XYIdeal W x (C y) * XYIdeal W x (C y)) =
      YIdeal W (linePolynomial x y l) * XYIdeal W (W.addX x x l) (C (W.addY x x y l)) at B;
  rw [ax, ay, ← XYIdeal_neg_mul h] at B
  have nz : XYIdeal W x (C (W.negY x y)) ≠ 0 := by
    intro H;
    have m :=
      Ideal.subset_span (s := ({XClass W x, YClass W (C (W.negY x y))} : Set A))
        (Set.mem_insert _ _);
    change XClass W x ∈ XYIdeal W x (C (W.negY x y)) at m; rw [H] at m;
    exact XClass_ne_zero x m
  rw [← slope]; apply mul_left_cancel₀ nz; convert B using 1 <;> ring

private abbrev T :=
  Submodule.torsionBy ℤ Cl (3 : ℤ)

private lemma cardT : Nat.card T = 9 := by
  classical
  let E := AddEquiv.ofBijective cl ⟨Point.toClass_injective, onto⟩
  let equiv : (Submodule.torsionBy ℤ P (3 : ℤ)) ≃ T :=
    E.toEquiv.subtypeEquiv
      (fun x ↦ by
        change (3 : ℤ) • x = 0 ↔ (3 : ℤ) • E x = 0
        rw [← map_zsmul, ← E.map_zero, E.injective.eq_iff])
  rw [← Nat.card_congr equiv];
  have Q := WeierstrassCurve.card_torsion_of_isAlgClosed (K := ℂ) W (n := 3) (by norm_num)
  have base : W.baseChange ℂ = W := by
    ext <;> simp [W, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  rw [base] at Q; exact Q

private lemma curveP {x y : ℂ} (h : y ^ 2 = x ^ 3 - 1) : W.Nonsingular x y :=
  W.equation_iff_nonsingular.mp ((equation x y).mpr h)

private def cyc {G : Type*} [AddCommGroup G] (x : G) (h : (3 : ℤ) • x = 0) : ZMod 3 →+ G :=
  ZMod.lift 3 ⟨zmultiplesHom G x, h⟩

private lemma cycVal {G : Type*} [AddCommGroup G] (x : G) (h : (3 : ℤ) • x = 0) (v : ZMod 3) :
    cyc x h v = v.val • x := by
  have H := ZMod.lift_coe 3 (⟨zmultiplesHom G x, h⟩) (v.val : ℤ);
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at H; exact H.trans (natCast_zsmul x _)

private lemma basisMap {G : Type*} [AddCommGroup G] (p q : G) (hp : (3 : ℤ) • p = 0)
    (hq : (3 : ℤ) • q = 0) (p0 : p ≠ 0) (q0 : q ≠ 0) (ne : p ≠ q) (nn : p ≠ -q) :
    ∃ f : (ZMod 3 × ZMod 3) →+ G, Function.Injective f ∧ f (1, 0) = p ∧ f (0, 1) = q := by
  classical
  let f := (cyc p hp).coprod (cyc q hq)
  have one (x : G) (h : (3 : ℤ) • x = 0) : cyc x h 1 = x := by
    rw [cycVal, show (1 : ZMod 3).val = 1 by decide, one_nsmul]
  have ev (i j : ZMod 3) : f (i, j) = cyc p hp i + cyc q hq j := rfl
  have cases3 : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = -1 := by decide +kernel
  refine ⟨f, ?_, by rw [ev, one, map_zero, add_zero], by rw [ev, map_zero, one, zero_add]⟩
  apply (injective_iff_map_eq_zero f).mpr; rintro ⟨i, j⟩ h; rw [ev] at h
  rcases cases3 i with rfl | rfl | rfl <;> rcases cases3 j with rfl | rfl | rfl <;>
    simp only [map_zero, map_neg, one, zero_add, add_zero, neg_eq_zero,
      add_eq_zero_iff_eq_neg, neg_neg, neg_inj] at h
  · rfl
  · exact (q0 h).elim
  · exact (q0 h).elim
  · exact (p0 h).elim
  · exact (nn h).elim
  · exact (ne h).elim
  · exact (p0 h).elim
  · exact (ne h).elim
  · exact (nn (neg_eq_iff_eq_neg.mp h)).elim

private lemma generators (p q : T) (p0 : p ≠ 0) (q0 : q ≠ 0) (ne : p ≠ q) (nn : p ≠ -q) :
    ∃ E : (ZMod 3 × ZMod 3) ≃+ T, E (1, 0) = p ∧ E (0, 1) = q := by
  classical
  have H (x : T) : (3 : ℤ) • x = 0 := Subtype.ext x.2
  obtain ⟨f, inj, A, B⟩ := basisMap p q (H p) (H q) p0 q0 ne nn
  have pos : 0 < Nat.card T := by rw [cardT]; decide
  have : Finite T := Nat.finite_of_card_ne_zero pos.ne'
  let _ := Fintype.ofFinite T
  have equal : Fintype.card (ZMod 3 × ZMod 3) = Fintype.card T := by
    rw [← Nat.card_eq_fintype_card (α := T), cardT]; decide
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, equal⟩
  exact ⟨AddEquiv.ofBijective f bij, A, B⟩

end
end CubicFlex
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing Polynomial
open CubicFlex

/-- **The flex ideals of the cubic curve with equation $y^2=x^3-1$.**

Over $\mathbb{C}$, the nonidentity ideal classes killed by three are the point classes at $x=0$, $y^2=-1$ and
at $x^3=4$, $y^2=3$. The cube of each point ideal is the principal ideal of the tangent
line, whose slope is $3x^2/(2y)$.

Source: Keith Conrad, [Ideal Factorization](https://kconrad.math.uconn.edu/blurbs/gradnumthy/idealfactor.pdf#page=10),
Examples 5.1 and 5.4, gives the affine integral closure and its Dedekind property.
The flex ideals and the tangent generators are derived here. -/
public theorem flex_ideal_cubes_affine_cubic_minus_one :
    let E : Affine ℂ := ⟨0, 0, 0, 0, -1⟩
    ∀ z : Additive (ClassGroup E.CoordinateRing),
      (3 : ℤ) • z = 0 ↔
        z = 0 ∨
          ∃ (x y : ℂ) (h : E.Nonsingular x y),
            ((x = 0 ∧ y ^ 2 = -1) ∨ (x ^ 3 = 4 ∧ y ^ 2 = 3)) ∧
              Point.toClass (.some x y h) = z ∧
                XYIdeal E x (C y) ^ 3 = YIdeal E (linePolynomial x y (3 * x ^ 2 / (2 * y))) := by
  intro E z
  constructor
  · intro hz; obtain ⟨p, rfl⟩ := onto z
    cases p with
    | zero => exact Or.inl cl.map_zero
    | some x y h =>
      have xy : x = 0 ∨ x ^ 3 = 4 := (killCl h).mp hz
      refine Or.inr ⟨x, y, h, ?_, rfl, flexCube h xy⟩
      have e := (equation x y).mp h.1
      rcases xy with rfl | q
      · left; exact ⟨rfl, by simpa using e⟩
      · right; exact ⟨q, by rw [e, q]; norm_num⟩
  · rintro (rfl | ⟨x, y, h, hxy, rfl, _⟩)
    · simp
    · exact (killCl h).mpr (hxy.imp And.left And.left)

/-- **Two independent generators for the three-torsion of the affine cubic.**

Over $\mathbb{C}$, the subgroup of ideal classes killed by three has order nine. For $u^3=4$ and $v^2=3$,
the point ideals at $(0,i)$ and $(u,v)$ give a basis over the field of three elements.

Source: Keith Conrad, [Ideal Factorization](https://kconrad.math.uconn.edu/blurbs/gradnumthy/idealfactor.pdf#page=11),
Example 5.4, supplies the coordinate ring. The generators and the classification of its
three-torsion use the point-to-class map and the order of torsion on an elliptic curve. -/
public theorem three_torsion_ideal_basis_affine_cubic_minus_one :
    let E : Affine ℂ := ⟨0, 0, 0, 0, -1⟩
    let D := Submodule.torsionBy ℤ (Additive (ClassGroup E.CoordinateRing)) (3 : ℤ)
    Nat.card D = 9 ∧
      ∀ u v : ℂ,
        u ^ 3 = 4 →
          v ^ 2 = 3 →
            ∃ (h : E.Nonsingular 0 Complex.I) (k : E.Nonsingular u v) (f :
              (ZMod 3 × ZMod 3) ≃+ D),
              (f (1, 0)).val = Point.toClass (.some 0 Complex.I h) ∧
                (f (0, 1)).val = Point.toClass (.some u v k) := by
  intro E D; refine ⟨cardT, ?_⟩; intro u v U V
  have h : W.Nonsingular 0 Complex.I := curveP (by norm_num [Complex.I_sq])
  have k : W.Nonsingular u v := curveP (by rw [U, V]; norm_num)
  let p : P := .some 0 Complex.I h; let q : P := .some u v k
  let a : T := ⟨cl p, (killCl h).mpr (Or.inl rfl)⟩;
  let b : T := ⟨cl q, (killCl k).mpr (Or.inr U)⟩
  have nz : u ≠ 0 := by rintro rfl; norm_num at U
  have A : a ≠ 0 := by
    intro H; apply (Point.some_ne_zero h); apply Point.toClass_injective;
    exact (congrArg Subtype.val H).trans cl.map_zero.symm
  have B : b ≠ 0 := by
    intro H; apply (Point.some_ne_zero k); apply Point.toClass_injective;
    exact (congrArg Subtype.val H).trans cl.map_zero.symm
  have N : a ≠ b := by
    intro H;
    have Q : p = q := Point.toClass_injective (congrArg Subtype.val H);
    exact nz ((Point.some.inj Q).1.symm)
  have M : a ≠ -b := by
    intro H; have e : cl p = -cl q := congrArg Subtype.val H; rw [← map_neg] at e;
    have Q := Point.toClass_injective e
    change Point.some 0 Complex.I h = -Point.some u v k at Q; rw [Point.neg_some] at Q;
    exact nz (Point.some.inj Q).1.symm
  obtain ⟨f, F, G⟩ := generators a b A B N M;
  exact ⟨h, k, f, congrArg Subtype.val F, congrArg Subtype.val G⟩

end MetaMathlibExt
