/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicEllipticConstant
public import MathlibExt.AlgebraicGeometry.Internal.MotivicQuinticModel
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Testing rational functions on a line

Over an infinite field `k`, restrict rational functions to a line joining a suitable `k`-point to
the generic point. This reduces the constancy test to one variable. We apply it to the cubic when
`a ≠ 0` and `model a` is elliptic.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal

open MvPolynomial

variable {k σ K L : Type} [Field k] [Field K] [Field L]

private theorem line_eval (j : MvPolynomial σ k →+* L) (b : σ → k) :
    ∃ g : MvPolynomial σ k →+* Polynomial L,
      (∀ c, g (C c) = Polynomial.C (j (C c))) ∧
      (∀ p, (g p).eval 0 = j (C (eval b p))) ∧ (∀ p, (g p).eval 1 = j p) := by
  let z := fun t => Polynomial.C (j (C (b t))) +
    Polynomial.X * Polynomial.C (j (X t) - j (C (b t)))
  let g := eval₂Hom (Polynomial.C.comp (j.comp C)) z
  have hg : ∀ c, g (C c) = Polynomial.C (j (C c)) := fun c => eval₂Hom_C _ _ _
  refine ⟨g, hg, ?_, ?_⟩
  · intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [hg, Polynomial.eval_C, eval_C]
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p t hp =>
      have hX : g (X t) = z t := by simp [g]
      simp [hX, hp, z]
  · intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [hg, Polynomial.eval_C]
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p t hp =>
      have hX : g (X t) = z t := by simp [g]
      simp [hX, hp, z]

/-- Let `K` be a rational function field over infinite `k` and fix an embedding `j : K →+* L`. If
every embedding into `RatFunc L` agreeing with `j` on `k` sends `x` to a constant, then `x` belongs
to `k`. -/
theorem line_test [Infinite k] [Algebra (MvPolynomial σ k) K]
    [IsFractionRing (MvPolynomial σ k) K] (j : K →+* L) (x : K)
    (hx : ∀ f : K →+* RatFunc L, (∀ c : k, f (algebraMap (MvPolynomial σ k) K (C c)) =
      RatFunc.C (j (algebraMap (MvPolynomial σ k) K (C c)))) → ∃ a, f x = RatFunc.C a) :
    ∃ c : k, x = algebraMap (MvPolynomial σ k) K (C c) := by
  let R := MvPolynomial σ k
  let i := algebraMap R K
  let e := j.comp i
  have hi : Function.Injective i := IsFractionRing.injective R K
  have hei : Function.Injective e := j.injective.comp hi
  obtain ⟨p, q, hq, hpq⟩ := IsFractionRing.div_surjective R x
  have hq' : i q ≠ 0 := (map_ne_zero_iff i hi).mpr (nonZeroDivisors.ne_zero hq)
  have hex : ∃ b : σ → k, eval b q ≠ 0 := by
    by_contra! hn
    exact nonZeroDivisors.ne_zero hq (MvPolynomial.funext fun b => by rw [hn, map_zero])
  obtain ⟨b, hb⟩ := hex
  obtain ⟨g, hc, h₀, h₁⟩ := line_eval e b
  let l := algebraMap (Polynomial L) (RatFunc L)
  have hl : Function.Injective l := IsFractionRing.injective _ _
  have hg : Function.Injective g := fun a b h => hei (by rw [← h₁, h, h₁])
  let f : K →+* RatFunc L := IsFractionRing.lift (g := l.comp g) (hl.comp hg)
  have hf : ∀ p, f (i p) = l (g p) := fun p => IsFractionRing.lift_algebraMap _ p
  obtain ⟨a, ha⟩ := hx f (fun c => by
    change f (i (C c)) = RatFunc.C (e (C c))
    rw [hf, hc]; exact RatFunc.algebraMap_C _)
  have heq : g p = Polynomial.C a * g q := by
    apply hl
    rw [map_mul, ← hf, ← hf, show l (Polynomial.C a) = RatFunc.C a from RatFunc.algebraMap_C _,
      ← ha, ← map_mul]
    exact congrArg f ((div_eq_iff hq').mp hpq)
  have he₀ := congrArg (Polynomial.eval 0) heq
  rw [h₀, Polynomial.eval_mul, Polynomial.eval_C, h₀] at he₀
  have he₁ := congrArg (Polynomial.eval 1) heq
  rw [h₁, Polynomial.eval_mul, Polynomial.eval_C, h₁] at he₁
  have ha' : e (C (eval b p / eval b q)) = a := by
    change (e.comp C) (eval b p / eval b q) = a
    rw [map_div₀]
    exact (div_eq_iff ((_root_.map_ne_zero (e.comp C)).mpr hb)).mpr he₀
  refine ⟨eval b p / eval b q, ?_⟩
  apply j.injective
  rw [← hpq, map_div₀]
  change e p / e q = e (C _)
  rw [ha', he₁, mul_div_cancel_right₀ _ ((map_ne_zero_iff e hei).mpr
    (nonZeroDivisors.ne_zero hq))]

namespace Quintic

/-- Over infinite `k`, for `a ≠ 0` and elliptic `model a`, the first coordinate of any solution of
the common cubic in `Ambient k σ` belongs to `k`. -/
theorem cubic_constant [Infinite k] {a : k} (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    {x y : Ambient k σ} (h : cubic (algebraMap k (Ambient k σ) a) x y = 0) :
    ∃ c : k, x = algebraMap k (Ambient k σ) c := by
  let M := CoordRing k σ
  let K := Ambient k σ
  let L := AlgebraicClosure K
  let i := algebraMap k K
  let j := algebraMap K L
  have hm : ∀ c : k, i c = algebraMap M K (C c) :=
    fun c => IsScalarTower.algebraMap_apply k M K c
  suffices ∃ c : k, x = algebraMap M K (C c) by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, hc.trans (hm c).symm⟩
  apply line_test j
  intro f hf
  let A := j (i a)
  let B := RatFunc.C A
  have hA : A ≠ 0 := (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr ha)
  have hB : B ≠ 0 := (_root_.map_ne_zero _).mpr hA
  have he : f (i a) = B := by rw [hm]; exact (hf a).trans (by rw [← hm])
  have hE : (model A).IsElliptic := by
    refine ⟨?_⟩
    have hd := hΔ.isUnit.map (j.comp i)
    rw [model_discriminant] at hd ⊢
    simpa only [map_mul, map_sub, map_pow, map_one, map_ofNat, RingHom.comp_apply] using hd
  have hxy : cubic B (f x) (f y) = 0 := by
    have h' := congrArg f h
    change f (cubic (i a) x y) = f 0 at h'
    simpa only [cubic, map_zero, map_mul, map_sub, map_add, map_one, map_pow, he] using h'
  have hbase : (model A).toAffine.Equation 0 0 := by
    rw [WeierstrassCurve.Affine.equation_iff']
    simp [model]
  have hcurve : ((model A).toAffine.map (algebraMap L (RatFunc L))).Equation
      (-B * f x) (B * f y) := by
    rw [WeierstrassCurve.Affine.equation_iff']
    have eq := model_eq B (f x) (f y)
    rw [hxy, mul_zero] at eq
    simpa only [WeierstrassCurve.map, model, map_zero, map_one, map_add, map_pow,
      RatFunc.algebraMap_eq_C] using eq
  obtain ⟨c, hc⟩ := elliptic_constant hbase hcurve
  refine ⟨c / -A, ?_⟩
  rw [map_div₀, map_neg, ← hc]
  exact (mul_div_cancel_left₀ _ (neg_ne_zero.mpr hB)).symm

end Quintic

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal
