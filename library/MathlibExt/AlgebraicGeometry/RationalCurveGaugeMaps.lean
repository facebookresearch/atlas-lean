/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeRationalCurveRealizations
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Horizontal rational matrices act on solution sheaves -/

public noncomputable section

namespace WantedExt.AlgebraicGeometry.NativeRationalCurveRealizationWanted

open _root_.CategoryTheory _root_.Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.RegularSingularConnections
open MathlibExt.AlgebraicGeometry.NativeRationalCurveRealizations

private lemma eval_ne_of_dvd {p q : Polynomial ℂ} {z : ℂ}
    (h : p ∣ q) (hq : q.eval z ≠ 0) : p.eval z ≠ 0 := by
  obtain ⟨k, rfl⟩ := h
  exact fun e ↦ hq (by rw [Polynomial.eval_mul, e, zero_mul])

private def regular (z : ℂ) : Subring RationalFunctions where
  carrier := {x | x.denom.eval z ≠ 0}
  one_mem' := by simp
  zero_mem' := by simp
  add_mem' {f g} hf hg := eval_ne_of_dvd (RatFunc.denom_add_dvd f g)
    (by rw [Polynomial.eval_mul]; exact mul_ne_zero hf hg)
  mul_mem' {f g} hf hg := eval_ne_of_dvd (RatFunc.denom_mul_dvd f g)
    (by rw [Polynomial.eval_mul]; exact mul_ne_zero hf hg)
  neg_mem' {f} hf := eval_ne_of_dvd (denom_neg_dvd f) hf

private def ev (z : ℂ) : regular z →+* ℂ where
  toFun x := RatFunc.eval (.id ℂ) z x.1
  map_zero' := RatFunc.eval_zero _ _
  map_one' := RatFunc.eval_one _ _
  map_add' f g := RatFunc.eval_add (f := .id ℂ) (a := z)
    (by rw [Polynomial.eval₂_id]; exact f.2) (by rw [Polynomial.eval₂_id]; exact g.2)
  map_mul' f g := RatFunc.eval_mul (f := .id ℂ) (a := z)
    (by rw [Polynomial.eval₂_id]; exact f.2) (by rw [Polynomial.eval₂_id]; exact g.2)

private lemma eval_fraction {x : RationalFunctions} {p q : Polynomial ℂ} {z : ℂ}
    (hx : x = algebraMap _ _ p / algebraMap _ _ q) (hq : q.eval z ≠ 0) :
    RatFunc.eval (.id ℂ) z x = p.eval z / q.eval z := by
  have h0 : q ≠ 0 := fun h ↦ hq (by simp [h])
  have hn := eval_ne_of_dvd ((RatFunc.denom_dvd h0).2 ⟨p, hx⟩) hq
  have he := congrArg (Polynomial.eval z) ((RatFunc.num_mul_eq_mul_denom_iff h0).2 hx)
  simpa only [RatFunc.eval, Polynomial.eval₂_id, div_eq_div_iff hn hq, Polynomial.eval_mul]
    using he

private lemma eval_hasDerivAt (δ : RationalDerivative) (x : RationalFunctions) (z : ℂ)
    (hz : x.denom.eval z ≠ 0) : HasDerivAt (fun w ↦ RatFunc.eval (.id ℂ) w x)
      (RatFunc.eval (.id ℂ) z (δ.derivation x)) z := by
  let P := x.num.derivative * x.denom - x.num * x.denom.derivative
  have D (p : Polynomial ℂ) : δ.derivation (algebraMap _ _ p) =
      algebraMap (Polynomial ℂ) RationalFunctions p.derivative := by
    simpa only [RatFunc.aeval_X_left_eq_algebraMap, δ.coordinate, smul_eq_mul, mul_one]
      using δ.derivation.comp_aeval_eq (RatFunc.X : RationalFunctions) p
  have he : δ.derivation x = algebraMap _ _ P / algebraMap _ _ (x.denom ^ 2) := by
    conv_lhs => rw [← RatFunc.num_div_denom x, Derivation.leibniz_div, D, D]
    simp [P, div_eq_mul_inv, mul_comm, inv_pow]
  rw [eval_fraction he (by simpa using pow_ne_zero 2 hz)]
  simpa [RatFunc.eval, P] using (x.num.hasDerivAt z).fun_div (x.denom.hasDerivAt z) hz

private def liftMatrix {m n : ℕ} (z : ℂ) (A : Matrix (Fin m) (Fin n) RationalFunctions)
    (h : ∀ i j, (A i j).denom.eval z ≠ 0) : Matrix (Fin m) (Fin n) (regular z) :=
  fun i j ↦ ⟨A i j, h i j⟩

private lemma horizontal_eval (δ : RationalDerivative) {r s : ℕ}
    {A : Matrix (Fin r) (Fin r) RationalFunctions} {B : Matrix (Fin s) (Fin s) RationalFunctions}
    {G : Matrix (Fin s) (Fin r) RationalFunctions} (h : HorizontalMatrix δ A B G) (z : ℂ)
    (ha : ∀ i j, (A i j).denom.eval z ≠ 0) (hb : ∀ i j, (B i j).denom.eval z ≠ 0)
    (hg : ∀ i j, (G i j).denom.eval z ≠ 0) (i : Fin s) (j : Fin r) :
    HasDerivAt (fun w ↦ evaluated G w i j)
      ((evaluated B z * evaluated G z - evaluated G z * evaluated A z) i j) z := by
  let a := liftMatrix z A ha
  let b := liftMatrix z B hb
  let g := liftMatrix z G hg
  let t := (b * g - g * a) i j
  have cast : (t : RationalFunctions) = (B * G - G * A) i j := by
    simp [t, a, b, g, liftMatrix, Matrix.mul_apply]
  have value : ev z t = (evaluated B z * evaluated G z - evaluated G z * evaluated A z) i j := by
    dsimp only [t]
    simp only [Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, map_mul]
    rfl
  have hd := eval_hasDerivAt δ (G i j) z (hg i j)
  rw [h i j, ← cast] at hd
  exact value ▸ hd

variable {S : Finset ℂ} {r s : ℕ} {A : Matrix (Fin r) (Fin r) RationalFunctions}
  {B : Matrix (Fin s) (Fin s) RationalFunctions} {G : Matrix (Fin s) (Fin r) RationalFunctions}

private def act (hA : PolesWithin S A) (hB : PolesWithin S B) (hG : PolesWithin S G)
    (δ : RationalDerivative) (h : HorizontalMatrix δ A B G) (U : Opens (puncturedLine S)) :
    solutionSections S A hA U →ₗ[ℂ] solutionSections S B hB U where
  toFun v := ⟨fun z ↦ WithLp.toLp 2 ((evaluated G z).mulVec (v.1 z)), by
    constructor
    · intro z hz
      simp [v.2.1 z hz]
    · intro z hz i
      have hout : z ∉ S := by obtain ⟨x, _, rfl⟩ := hz; exact x.property
      have he := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun j _ ↦
        ((horizontal_eval δ h z (hA z hout) (hB z hout) (hG z hout) i j).hasDerivWithinAt).mul
          (v.2.2 z hz j))
      convert he using 1
      · funext t; rfl
      change (evaluated B z).mulVec ((evaluated G z).mulVec (v.1 z)) i = _
      rw [Finset.sum_add_distrib]
      change _ = (evaluated B z * evaluated G z - evaluated G z * evaluated A z).mulVec
        (v.1 z) i + (evaluated G z).mulVec ((evaluated A z).mulVec (v.1 z)) i
      simp [Matrix.sub_mulVec, Matrix.mulVec_mulVec]⟩
  map_add' v w := by ext z i; simp [Matrix.mulVec_add]
  map_smul' c v := by ext z i; simp [Matrix.mulVec_smul]

private def actNat (hA : PolesWithin S A) (hB : PolesWithin S B) (hG : PolesWithin S G)
    (δ : RationalDerivative) (h : HorizontalMatrix δ A B G) :
    solutionPresheaf S A hA ⟶ solutionPresheaf S B hB where
  app U := ModuleCat.ofHom (act hA hB hG δ h U.unop)
  naturality {U V} f := by
    classical
    ext v
    apply Subtype.ext
    funext z
    change WithLp.toLp 2 ((evaluated G z).mulVec
      (if z ∈ ambientOpen S V.unop then v.1 z else 0).ofLp) =
      (if z ∈ ambientOpen S V.unop then WithLp.toLp 2 ((evaluated G z).mulVec (v.1 z)) else 0)
    by_cases hz : z ∈ ambientOpen S V.unop <;> simp [hz]

private def actSheaf (hA : PolesWithin S A) (hB : PolesWithin S B) (hG : PolesWithin S G)
    (δ : RationalDerivative) (h : HorizontalMatrix δ A B G) : solutionSheaf S A hA ⟶
      solutionSheaf S B hB :=
  (presheafToSheaf _ _).map (actNat hA hB hG δ h)

private theorem actValues (hA : PolesWithin S A) (hB : PolesWithin S B) (hG : PolesWithin S G)
    (δ : RationalDerivative) (h : HorizontalMatrix δ A B G) :
    InducedByMatrix S A B hA hB (actSheaf hA hB hG δ h) G hG := by
  intro U v
  refine ⟨act hA hB hG δ h U v, fun _ _ _ ↦ rfl, ?_⟩
  exact (congrArg (fun f ↦ (f.app (op U)) v)
    ((sheafificationAdjunction (Opens.grothendieckTopology (puncturedLine S)) _).unit.naturality
      (actNat hA hB hG δ h))).symm

variable (S) (A)

def actual_curve_horizontal_matrix_maps (δ : RationalDerivative)
    {s : ℕ} (B : Matrix (Fin s) (Fin s) RationalFunctions)
    (G : Matrix (Fin s) (Fin r) RationalFunctions)
    (hA : PolesWithin S A) (hB : PolesWithin S B) (hG : PolesWithin S G)
    (hHorizontal : HorizontalMatrix δ A B G) : CurveGaugeSource S A hA B hB G hG where
  drMap := actSheaf hA hB hG δ hHorizontal
  drValues := actValues hA hB hG δ hHorizontal
  solMap := actSheaf hB.neg_transpose hA.neg_transpose hG.transpose δ
    (horizontal_reversed_transpose A B G δ hHorizontal)
  solValues := actValues hB.neg_transpose hA.neg_transpose hG.transpose δ
    (horizontal_reversed_transpose A B G δ hHorizontal)

end WantedExt.AlgebraicGeometry.NativeRationalCurveRealizationWanted
