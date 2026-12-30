/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ScalarRaising
open Polynomial IntermediateField WeierstrassCurve
open scoped Polynomial
public local instance primeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
public local instance primeNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
/-- The two cubics in scaled coordinates on the nonidentity two-torsion. -/
@[expose] public def cubic (K : Type*) [CommRing K] (j : Bool) : Cubic K :=
  if j then ⟨1,0,0,-2⟩ else ⟨1,-3,304,-2048⟩
private noncomputable abbrev P (K : Type*) [CommRing K] (j : Bool) := (cubic K j).toPoly
private lemma eq0 (K : Type*) [CommRing K] : P K false = X^3-3*X^2+304*X-2048 := by
  simp [cubic,Cubic.toPoly,Polynomial.C_ofNat]; ring
private lemma eq1 (K : Type*) [CommRing K] : P K true = X^3-2 := by
  simp [cubic,Cubic.toPoly,Polynomial.C_ofNat]; ring
private lemma dg (K : Type*) [Field K] (j : Bool) : (P K j).natDegree=3 := by
  cases j <;> first | rw [eq0]; compute_degree! | rw [eq1]; compute_degree!
public local instance splitFact {K : Type*} [Field K] (f : K[X]) :
    Fact ((f.map (algebraMap K f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
private lemma degreeSix {K : Type*} [Field K] [CharZero K] (c : Cubic K) (ha : c.a ≠ 0)
    (hi : Irreducible c.toPoly) (hd : c.toPoly.natDegree = 3) (hs : ∀ x : K, x ^ 2 ≠ c.discr) :
    Module.finrank K c.toPoly.SplittingField=6 ∧ Nat.card c.toPoly.Gal=6 ∧
    Function.Bijective (Polynomial.Gal.galActionHom c.toPoly c.toPoly.SplittingField) := by
  classical
  let f := c.toPoly; let L := f.SplittingField; let φ := algebraMap K L
  have sp : (f.map φ).Splits := SplittingField.splits f
  have rt : Fintype.card (f.rootSet L)=3 :=
    (Polynomial.card_rootSet_eq_natDegree hi.separable sp).trans hd
  let splitLocal : Fact ((f.map (algebraMap K L)).Splits) := ⟨sp⟩
  have inj : Function.Injective (Polynomial.Gal.galActionHom f L) :=
    Polynomial.Gal.galActionHom_injective f L
  have cp : Nat.card (Equiv.Perm (f.rootSet L))=6 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,rt]; decide
  have le : Nat.card f.Gal ≤ 6 := cp ▸ Nat.card_le_card_of_injective _ inj
  have d3 : 3∣Nat.card f.Gal := hd ▸ Polynomial.Gal.prime_degree_dvd_card hi (hd ▸ Nat.prime_three)
  obtain ⟨x,y,z,hh⟩ := (Cubic.splits_iff_roots_eq_three (φ:=φ) ha).mp sp
  let r := φ c.a*φ c.a*(x-y)*(x-z)*(y-z)
  have sq : r^2=φ c.discr := (Cubic.discr_eq_prod_three_roots ha hh).symm
  have ir := irreducible_X_pow_sub_C_of_prime Nat.prime_two hs
  have prim : IsPrimitiveRoot (-1:L) 2  := IsPrimitiveRoot.neg_one 0 (by decide)
  have spl : ((X^2-C c.discr).map φ).Splits := by
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot prim sq
  have d2 := ir.natDegree_dvd_finrank spl
  rw [natDegree_X_pow_sub_C,←Polynomial.Gal.card_of_separable hi.separable] at d2
  change 2∣Nat.card f.Gal at d2
  have pos := Nat.card_pos (α:=f.Gal)
  have sz : Nat.card f.Gal=6 := by omega
  exact ⟨(Polynomial.Gal.card_of_separable hi.separable).symm.trans sz,sz,
    (Nat.bijective_iff_injective_and_card _).mpr ⟨inj,sz.trans cp.symm⟩⟩
private lemma irrQ (j : Bool) : Irreducible (P ℚ j) := by
  let prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have mon : (P ℤ j).Monic := by cases j <;> first | rw [eq0]; monicity! | rw [eq1]; monicity!
  have r : Irreducible ((P ℤ j).map (Int.castRingHom (ZMod 7))) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [Finset.mem_Icc,mon.natDegree_map]; have hd : (P ℤ j).natDegree=3 := by
        cases j <;> first | rw [eq0]; compute_degree! | rw [eq1]; compute_degree!
      rw [hd]; decide
    · intro a; cases j
      · rw [eq0]
        simp only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
          map_X,Polynomial.map_ofNat,IsRoot,eval_add,eval_sub,eval_pow,eval_mul,eval_ofNat,eval_X]
        exact (by decide +kernel : ∀ a : ZMod 7,a^3-3*a^2+304*a-2048≠0) a
      · rw [eq1]; simp only [Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_ofNat,
          IsRoot,eval_sub,eval_pow,eval_ofNat,eval_X]
        exact (by decide +kernel : ∀ a : ZMod 7,a^3-2≠0) a
  have e := (mon.irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp
    (mon.irreducible_of_irreducible_map _ _ r)
  cases j <;> simpa only [eq0,eq1,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,map_X,Polynomial.map_ofNat] using e
private lemma ratDegree (j : Bool) : Module.finrank ℚ (P ℚ j).SplittingField=6 ∧
    Nat.card (P ℚ j).Gal=6 ∧ Function.Bijective (Polynomial.Gal.galActionHom (P ℚ j)
      (P ℚ j).SplittingField) := by
  apply degreeSix (cubic ℚ j) (by cases j <;> decide) (irrQ j) (dg ℚ j)
  have h : (cubic ℚ j).discr<0 := by cases j <;> decide +kernel
  intro x e; linarith [sq_nonneg x]
private lemma cube2 (x : ℚ_[2]) : x^3≠2 := by
  intro h; have v := congrArg (Padic.valuation (p:=2)) h
  rw [Padic.valuation_pow] at v
  have t : Padic.valuation (2:ℚ_[2])=1 := Padic.valuation_p
  rw [t] at v; omega
private lemma disc2 (x : ℚ_[2]) : x^2 ≠ (cubic ℚ_[2] true).discr := by
  have dc : (cubic ℚ_[2] true).discr = -108 := by norm_num [Cubic.discr,cubic]
  rw [dc]; intro h; let y := x/6
  have eq : y^2= -3 := by unfold y; field_simp; linear_combination h
  have yn : ‖y‖≤1 := by
    have e := congrArg norm eq; rw [norm_pow,norm_neg] at e
    have n : ‖(3:ℚ_[2])‖=1 := (Padic.norm_natCast_eq_one_iff (n:=3)).mpr (by decide)
    rw [n] at e; nlinarith [norm_nonneg y]
  let Y : ℤ_[2] := ⟨y,yn⟩; have E : Y^2= -3 := Subtype.ext eq
  have r := congrArg (PadicInt.toZModPow 3) E
  rw [map_pow,map_neg,map_ofNat] at r
  exact (by decide +kernel : ∀ z : ZMod (2^3),z^2≠ -3) _ r
private lemma dyadicDegree : Module.finrank ℚ_[2] (P ℚ_[2] true).SplittingField=6 ∧
    Nat.card (P ℚ_[2] true).Gal=6 ∧ Function.Bijective (Polynomial.Gal.galActionHom
      (P ℚ_[2] true) (P ℚ_[2] true).SplittingField) := by
  apply degreeSix (cubic ℚ_[2] true) (by simp [cubic]) _ (dg _ _) disc2
  change Irreducible (P ℚ_[2] true); rw [eq1]
  simpa only [map_ofNat] using irreducible_X_pow_sub_C_of_prime Nat.prime_three cube2


private abbrev Z₂ := ℤ_[2]
private abbrev Q₂ := ℚ_[2]
private lemma normAt {p : ℕ} [Fact p.Prime] (z c : ℤ) (k : ℕ) (hc : IsCoprime c p)
    (e : z = (p : ℤ) ^ k * c) : ‖(z : ℤ_[p])‖ = (p : ℝ)⁻¹ ^ k := by
  rw [e,Int.cast_mul,Int.cast_pow,Int.cast_natCast,norm_mul,norm_pow,PadicInt.norm_p,
    PadicInt.norm_intCast_eq_one_iff.mpr hc,mul_one]
private def center : Fin 3 → ℤ := ![0,1,16]
private def vf : Fin 3 → ℕ := ![11,1,11]
private def vd : Fin 3 → ℕ := ![4,0,4]
private def evalF (x : ℤ) := x^3-3*x^2+304*x-2048
private def evalD (x : ℤ) := 3*x^2-6*x+304
private lemma evalAt {p : ℕ} [Fact p.Prime] (c : ℤ) :
    (P ℤ false).aeval (c:ℤ_[p])=(evalF c:ℤ) ∧
      (P ℤ false).derivative.aeval (c:ℤ_[p])=(evalD c:ℤ) := by
  rw [eq0]; simp [evalF,evalD,derivative_sub,derivative_add,derivative_mul,derivative_pow,
    map_ofNat]; ring
private lemma hn (i : Fin 3) : ‖(P ℤ false).aeval (center i:Z₂)‖=(2:ℝ)⁻¹^(vf i) ∧
    ‖(P ℤ false).derivative.aeval (center i:Z₂)‖=(2:ℝ)⁻¹^(vd i) := by
  rw [(evalAt _).1,(evalAt _).2]
  have h (i : Fin 3) : IsCoprime ((evalF (center i))/2^(vf i)) 2 ∧
      evalF (center i)=2^(vf i)*(evalF (center i)/2^(vf i)) ∧
      IsCoprime ((evalD (center i))/2^(vd i)) 2 ∧
      evalD (center i)=2^(vd i)*(evalD (center i)/2^(vd i)) := by fin_cases i <;> decide
  exact ⟨normAt _ _ _ (h i).1 (h i).2.1,normAt _ _ _ (h i).2.2.1 (h i).2.2.2⟩
private lemma roots2 : ∃ r : Fin 3 → Z₂,Function.Injective r ∧
    ∀ i, (P ℤ false).aeval (r i)=0 ∧ ‖r i-(center i:Z₂)‖<(2:ℝ)⁻¹^(vd i) := by
  have s (i : Fin 3) := hensels_lemma (F:=P ℤ false) (a:=(center i:Z₂)) (by
    rw [(hn i).1,(hn i).2]; fin_cases i <;> norm_num [vf,vd])
  choose r h using s
  have dist (i j : Fin 3) (ne : i≠j) :
      max ((2:ℝ)⁻¹^(vd i)) (2⁻¹^(vd j)) ≤ ‖((center i-center j:ℤ):Z₂)‖ := by
    have n16 : ‖(16:Z₂)‖=1/16 := by
      simpa using normAt (p:=2) 16 1 4 (by decide) (by decide) |>.trans (by norm_num)
    have n15 : ‖(15:Z₂)‖=1 := (PadicInt.norm_natCast_eq_one_iff (n:=15)).mpr (by decide)
    fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [center,vd,n16,n15]
  refine ⟨r,?_,fun i => ⟨(h i).1, (hn i).2 ▸ (h i).2.1⟩⟩
  intro i j e; by_contra ne
  have a := (h i).2.1; have b := (h j).2.1; rw [(hn i).2] at a; rw [(hn j).2] at b
  have bound := PadicInt.nonarchimedean ((center i:Z₂)-r i) (r i-(center j:Z₂))
  rw [sub_add_sub_cancel] at bound
  have flip : ‖(center i:Z₂)-r i‖=‖r i-(center i:Z₂)‖ := norm_sub_rev ..
  rw [flip] at bound; rw [←e] at b
  have c := dist i j ne; rw [Int.cast_sub] at c
  exact (not_lt_of_ge (c.trans bound)) (max_lt_max a b)
private lemma splitThree {K : Type*} [Field K] (f : K[X]) (hd : f.natDegree = 3)
    (r : Fin 3 → K) (inj : Function.Injective r) (hr : ∀ i, f.IsRoot (r i)) : f.Splits := by
  classical
  have hf : f≠0 := fun e => by rw [e,natDegree_zero] at hd; contradiction
  have subset : Finset.univ.image r ⊆ f.roots.toFinset := fun x hx => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hf).mpr (hr i))
  have c := (Finset.card_le_card subset).trans (Multiset.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ,Fintype.card_fin] at c
  exact splits_iff_card_roots.mpr (le_antisymm f.card_roots' (hd ▸ c))
private lemma split2071 : (P Q₂ false).Splits := by
  obtain ⟨r,inj,hr⟩ := roots2
  apply splitThree _ (dg _ _) (fun i => (r i:Q₂)) ((Subtype.val_injective).comp inj)
  intro i; have e := (hr i).1; rw [eq0] at e ⊢
  simp only [IsRoot,eval_sub,eval_add,eval_pow,eval_mul,eval_X,eval_ofNat]
  simp only [map_sub,map_add,map_pow,map_mul,aeval_X,map_ofNat] at e
  have q := congrArg (fun z : Z₂ => (z:Q₂)) e; push_cast at q; exact q
private lemma lowDegree : Module.finrank Q₂ (P Q₂ false).SplittingField=1 := by
  let f := P Q₂ false
  have spl : (f.map (algebraMap Q₂ Q₂)).Splits := by simpa using split2071
  let g := IsSplittingField.lift f.SplittingField f spl
  have h := LinearMap.finrank_le_finrank_of_injective (f:=g.toLinearMap) g.injective
  rw [Module.finrank_self] at h; exact le_antisymm h Module.finrank_pos


private lemma nineteenRoot : ∃ r : ℤ_[19], (P ℤ false).aeval r=0 ∧ ‖r-18‖<1 := by
  have v : ‖(P ℤ false).aeval (18:ℤ_[19])‖ = (19:ℝ)⁻¹ := by
    have e := (evalAt (p:=19) 18).1
    have h := normAt (p:=19) 8284 436 1 (by decide) (by decide)
    change (P ℤ false).aeval ((18:ℤ):ℤ_[19])=(8284:ℤ) at e; simpa using (congrArg norm e).trans h
  have w : ‖(P ℤ false).derivative.aeval (18:ℤ_[19])‖=1 := by
    have e := (evalAt (p:=19) 18).2
    change (P ℤ false).derivative.aeval ((18:ℤ):ℤ_[19])=(1168:ℤ) at e
    exact (congrArg norm e).trans (PadicInt.norm_intCast_eq_one_iff.mpr (by decide))
  obtain ⟨r,h,d,_⟩ := hensels_lemma (F:=P ℤ false) (a:=(18:ℤ_[19])) (by rw [v,w]; norm_num)
  exact ⟨r,h,w ▸ d⟩
private lemma squareInSplit {K : Type*} [Field K] (c : Cubic K) (ha : c.a ≠ 0) {L : Type*}
    [Field L] [Algebra K L] (sp : (c.toPoly.map (algebraMap K L)).Splits) :
    ∃ d : L, d^2=algebraMap K L c.discr := by
  obtain ⟨a,b,z,h⟩ := (Cubic.splits_iff_roots_eq_three ha).mp sp
  exact ⟨_,(Cubic.discr_eq_prod_three_roots ha h).symm⟩
private abbrev K₁₉ := ℚ_[19]
private lemma valD : ((cubic K₁₉ false).discr).valuation=3 := by
  have e : (cubic K₁₉ false).discr=((-191393536:ℤ):K₁₉) := by norm_num [cubic,Cubic.discr]
  rw [e,Padic.valuation_intCast]; change ((multiplicity 19 191393536 : ℕ):ℤ)=3
  rw [Nat.multiplicity_eq_factorization (by decide : Nat.Prime 19)]; decide +kernel
private lemma nineteen : Module.finrank K₁₉ (P K₁₉ false).SplittingField=2 ∧
    ∃ d : (P K₁₉ false).SplittingField, d^2=algebraMap K₁₉ _ (cubic K₁₉ false).discr := by
  classical
  obtain ⟨r,hr,_⟩ := nineteenRoot
  let c := cubic K₁₉ false; let f := c.toPoly; let L := f.SplittingField
  obtain ⟨d,dd⟩ := squareInSplit c (by simp [c,cubic]) (SplittingField.splits f)
  have nd (x : K₁₉) : x^2≠c.discr := fun e => by
    have h := congrArg (Padic.valuation (p:=19)) e; rw [Padic.valuation_pow,valD] at h; omega
  have ir := irreducible_X_pow_sub_C_of_prime Nat.prime_two nd
  have sp : ((X^2-C c.discr).map (algebraMap K₁₉ L)).Splits := by
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C]; exact
      X_pow_sub_C_splits_of_isPrimitiveRoot (IsPrimitiveRoot.neg_one 0 (by decide)) dd
  have div := ir.natDegree_dvd_finrank sp; rw [natDegree_X_pow_sub_C] at div
  let t : K₁₉ := r
  have rootEq : t^3-3*t^2+304*t-2048=0 := by
    rw [eq0] at hr; simp only [map_sub,map_add,map_pow,map_mul,aeval_X,map_ofNat] at hr
    exact congrArg (fun z : ℤ_[19] => (z:K₁₉)) hr
  let q : K₁₉[X] := X^2+C (t-3)*X+C (t^2-3*t+304)
  have decomp : f=(X-C t)*q := by
    change P K₁₉ false=_; rw [eq0]; unfold q
    have h := congrArg (C (R:=K₁₉)) rootEq
    simp only [map_zero,map_add,map_sub,map_mul,map_pow,map_ofNat] at h ⊢; linear_combination h
  let F := q.SplittingField; let φ := algebraMap K₁₉ F
  have psp : (f.map φ).Splits := by
    rw [decomp,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C]
    exact (Splits.X_sub_C _).mul (SplittingField.splits q)
  let h := IsSplittingField.lift L f psp
  have bound := LinearMap.finrank_le_finrank_of_injective (f:=h.toLinearMap) h.injective
  have dq : q.natDegree=2 := by unfold q; compute_degree!
  have mon : q.Monic := by unfold q; monicity!
  have qs : q.Separable := by
    have hd : c.discr ≠ 0 := by intro H; apply nd 0; rw [H]; ring
    have non : f ≠ 0 := Cubic.ne_zero_of_a_ne_zero (by simp [c,cubic])
    have pr : f.Separable := (nodup_aroots_iff_of_splits non (SplittingField.splits f)).mp (by
      have d := (Cubic.discr_ne_zero_iff_roots_nodup (by simp [c,cubic] : c.a≠0)
        (SplittingField.splits f)).mp hd
      rw [Cubic.map_roots] at d; exact d)
    exact pr.of_dvd (decomp ▸ dvd_mul_left _ _)
  have a := Polynomial.Gal.galActionHom_injective q F
  have h2 := Nat.card_le_card_of_injective _ a
  have eqC : Fintype.card (q.rootSet F)=2 :=
    (card_rootSet_eq_natDegree qs (SplittingField.splits q)).trans dq
  have pc : Nat.card (Equiv.Perm (q.rootSet F))=2 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,eqC]; decide
  rw [pc,Polynomial.Gal.card_of_separable qs] at h2
  have dpos : 0<Module.finrank K₁₉ L := Module.finrank_pos
  change 2∣Module.finrank K₁₉ L at div
  exact ⟨le_antisymm (bound.trans h2) (Nat.le_of_dvd dpos div),d,dd⟩

/-- The two elliptic models of conductors 2071 and 27. -/
@[expose] public def curve (R : Type*) [CommRing R] (j : Bool) : WeierstrassCurve R :=
  if j then ⟨0,0,1,0,-7⟩ else ⟨1,-1,0,19,-32⟩
private lemma torsion {K : Type*} [Field K] [DecidableEq K] [CharZero K] (j : Bool) (x y : K) :
    let W := (curve K j).toAffine
    (∃ h : W.Nonsingular x y, Affine.Point.some x y h+Affine.Point.some x y h=0) ↔
      if j then (2*x/3)^3=2 ∧ y= -1/2 else
        (4*x)^3-3*(4*x)^2+304*(4*x)-2048=0 ∧ y= -x/2 := by
  let W := (curve K j).toAffine
  have eqneg (h : W.Nonsingular x y) (H : Affine.Point.some x y h+Affine.Point.some x y h=0) :
      y=W.negY x y := by
    by_contra hn; rw [Affine.Point.add_self_of_Y_ne hn] at H; exact Affine.Point.some_ne_zero _ H
  have nE : W.Δ≠0 := by cases j <;> norm_num [W,curve,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
  constructor
  · rintro ⟨h,H⟩; have hy := eqneg h H; have hx := (Affine.equation_iff ..).mp h.1
    cases j <;> simp only [W,curve,Affine.negY, Bool.false_eq_true, ↓reduceIte,
      one_mul,zero_mul,add_zero,neg_mul] at hy hx ⊢
    · have e : y= -x/2 := by linear_combination hy/2
      rw [e] at hx; exact ⟨by linear_combination -64*hx,e⟩
    · have e : y= -1/2 := by linear_combination hy/2
      rw [e] at hx; exact ⟨by linear_combination -8/27*hx,e⟩
  · intro e
    have h : W.Equation x y := by
      rw [Affine.equation_iff]
      cases j <;> simp only [W,curve, Bool.false_eq_true, ↓reduceIte,one_mul,zero_mul,
        add_zero,neg_one_mul] at e ⊢
      · rw [e.2]; linear_combination -e.1/64
      · rw [e.2]; linear_combination -27/8*e.1
    refine ⟨(Affine.equation_iff_nonsingular_of_Δ_ne_zero nE).mp h,Affine.Point.add_self_of_Y_eq ?_⟩
    cases j <;> simp only [curve,Affine.negY,Bool.false_eq_true,↓reduceIte] at e ⊢ <;>
      rw [e.2] <;> ring
private lemma finiteCheck :
    (∀ x : ZMod 73,x^3-3*x^2+304*x-2048=0 ↔ x=32 ∨ x=58 ∨ x=59) ∧
    (∀ x : ZMod 31,x^3=2 ↔ x=4 ∨ x=7 ∨ x=20) ∧
    (∀ x : ZMod 19,x^3-3*x^2+304*x-2048=0 ↔ x=2 ∨ x=18) ∧
    ((Finset.univ : Finset (ZMod 73 × ZMod 73)).filter (fun u =>
      u.2^2+u.1*u.2=u.1^3-u.1^2+19*u.1-32)).card=87 ∧
    ((Finset.univ : Finset (ZMod 31 × ZMod 31)).filter (fun u => u.2^2+u.2=u.1^3-7)).card=35 := by
  decide +kernel

private lemma dyadicParts : let f := P Q₂ true; let L := f.SplittingField
    ∃ t z : L, t^3=2 ∧ z^2+z+1=0 ∧
      Module.finrank Q₂ Q₂⟮t⟯=3 ∧ Module.finrank Q₂ Q₂⟮z⟯=2 ∧ Q₂⟮t,z⟯=⊤ := by
  classical
  let c := cubic Q₂ true; let f := P Q₂ true; let L := f.SplittingField
  have sp := SplittingField.splits f
  obtain ⟨t,b,d,rs⟩ := (Cubic.splits_iff_roots_eq_three (P:=c) (by simp [c,cubic])).mp sp
  have ne := (Cubic.discr_ne_zero_iff_roots_ne (P:=c) (by simp [c,cubic]) rs).mp
    (by norm_num [c,cubic,Cubic.discr])
  have pow' (a : L) (h : a∈(Cubic.map (algebraMap Q₂ L) c).roots) : a^3=2 := by
    rw [Cubic.map_roots] at h; change a∈(f.map (algebraMap Q₂ L)).roots at h
    have e := isRoot_of_mem_roots h; change (f.map (algebraMap Q₂ L)).eval a=0 at e
    apply sub_eq_zero.mp
    simpa [f,eq1,Polynomial.map_sub,Polynomial.map_pow,map_ofNat,eval_ofNat] using e
  have ht : t^3=2 := pow' _ (rs ▸ (by simp))
  have hb : b^3=2 := pow' _ (rs ▸ (by simp))
  have tn : t≠0 := by rintro rfl; norm_num at ht
  let z := b/t
  have z3 : z^3=1 := by rw [show z^3=b^3/t^3 from div_pow ..,hb,ht,div_self (by norm_num)]
  have zn : z-1≠0 := sub_ne_zero.mpr (fun e => ne.1 ((div_eq_one_iff_eq tn).mp e).symm)
  have hz : z^2+z+1=0 :=
    (mul_eq_zero.mp (show (z-1)*(z^2+z+1)=0 by linear_combination z3)).resolve_left zn
  have irr3 := irreducible_X_pow_sub_C_of_prime Nat.prime_three cube2
  have i3 : IsIntegral Q₂ t := .of_finite Q₂ t
  have e3 := minpoly.eq_of_irreducible_of_monic irr3 (x:=t) (by simp [ht,map_ofNat])
    (monic_X_pow_sub_C _ (by decide))
  have deg3 : Module.finrank Q₂ Q₂⟮t⟯=3 := by rw [adjoin.finrank i3,←e3,natDegree_X_pow_sub_C]
  let q := (X^2+X+1 : Q₂[X])
  have irr2 : Irreducible q := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [Finset.mem_Icc]; have eq : q.natDegree=2 := by unfold q; compute_degree!
      rw [eq]; decide
    · intro a h; have e : a^2+a+1=0 := by simpa [q,IsRoot] using h
      apply disc2 (6*(2*a+1))
      have k : (cubic Q₂ true).discr= -108 := by norm_num [Cubic.discr,cubic]
      rw [k]; linear_combination 144*e
  have i2 : IsIntegral Q₂ z := .of_finite Q₂ z
  have e2 := minpoly.eq_of_irreducible_of_monic irr2 (x:=z) (by simpa [q] using hz)
    (by unfold q; monicity!)
  have deg2 : Module.finrank Q₂ Q₂⟮z⟯=2 := by rw [adjoin.finrank i2,←e2]; unfold q; compute_degree!
  refine ⟨t,z,ht,hz,deg3,deg2,?_⟩
  let J := Q₂⟮t,z⟯
  have divides (a : L) (h : a∈J) : Module.finrank Q₂ Q₂⟮a⟯ ∣ Module.finrank Q₂ J := by
    let K := Q₂⟮a⟯; have inc : K≤J := adjoin_simple_le_iff.mpr h
    let alg : Algebra K J := (inclusion inc).toAlgebra
    have tower : IsScalarTower Q₂ K J := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact ⟨Module.finrank K J,(Module.finrank_mul_finrank Q₂ K J).symm⟩
  have d2 := divides z (subset_adjoin _ _ (by simp))
  have d3 := divides t (subset_adjoin _ _ (by simp))
  rw [deg2] at d2; rw [deg3] at d3
  have tower := Module.finrank_mul_finrank Q₂ J L
  have total : Module.finrank Q₂ L=6 := dyadicDegree.1
  have pos : 0<Module.finrank Q₂ J := Module.finrank_pos
  have upper := LinearMap.finrank_le_finrank_of_injective (f:=J.val.toLinearMap) J.val.injective
  rw [total] at upper tower; have sz : Module.finrank Q₂ J=6 := by omega
  change J=⊤; apply IntermediateField.finrank_eq_one_iff_eq_top.mp
  change Module.finrank J L=1; rw [sz] at tower; omega

/-- The trace from the reduced equation at a prime of good reduction, counting infinity. -/
public def traceAt (j : Bool) (p : ℕ) : ℤ := if hp : p.Prime then
  let _modulusPositive : NeZero p := ⟨hp.ne_zero⟩
  let W := curve (ZMod p) j
  (p:ℤ)-((Finset.univ : Finset (ZMod p × ZMod p)).filter fun u =>
    u.2^2+W.a₁*u.1*u.2+W.a₃*u.2=u.1^3+W.a₂*u.1^2+W.a₄*u.1+W.a₆).card
  else 0
private lemma traces : traceAt false 73 = -14 ∧ traceAt true 31 = -4 := by decide +kernel
private lemma raises (j : Bool) (occurs : ℕ → Prop)
    (initial : occurs (if j then 27 else 2071))
    (raise : ∀ p : ℕ, p.Prime → ¬p ∣ 2*(if j then 27 else 2071) →
      (traceAt j p:ZMod 2)=(p+1:ℕ) → occurs (p*(if j then 27 else 2071))) :
    occurs (if j then 27 else 2071) ∧ occurs (if j then 837 else 151183) := by
  refine ⟨initial,?_⟩; cases j
  · exact raise 73 (by decide) (by decide) (by rw [traces.1]; decide)
  · exact raise 31 (by decide) (by decide) (by rw [traces.2]; decide)
public local instance prime73 : Fact (Nat.Prime 73) := ⟨by decide⟩
public local instance prime31 : Fact (Nat.Prime 31) := ⟨by decide⟩
private lemma fixed73 (K : Type*) [Field K] [Algebra (ZMod 73) K] (u : K)
    (h : u ^ 3 - 3 * u ^ 2 + 304 * u - 2048 = 0) : u ^ 73 = u := by
  have eq : (u-32)*(u-58)*(u-59)=0 := by
    have z : (73:K)=0 := by
      simpa only [map_ofNat,map_zero] using
        congrArg (algebraMap (ZMod 73) K) (by decide : (73:ZMod 73)=0)
    linear_combination h+(-2*u^2+94*u-1472)*z
  have fe (a : ZMod 73) : (algebraMap (ZMod 73) K a)^73=algebraMap (ZMod 73) K a := by
    rw [←map_pow, ZMod.pow_card]
  rcases mul_eq_zero.mp eq with e|e
  · rcases mul_eq_zero.mp e with e|e
    · rw [sub_eq_zero.mp e]; simpa only [map_ofNat] using fe 32
    · rw [sub_eq_zero.mp e]; simpa only [map_ofNat] using fe 58
  · rw [sub_eq_zero.mp e]; simpa only [map_ofNat] using fe 59
private lemma fixed31 (K : Type*) [Field K] [Algebra (ZMod 31) K] (t : K)
    (h : t ^ 3 = 2) : t ^ 31 = t := by
  have e : (2:K)^10=1 := by
    simpa only [map_pow,map_ofNat,map_one] using
      congrArg (algebraMap (ZMod 31) K) (by decide +kernel : (2:ZMod 31)^10=1)
  change t^(3*10+1)=_; rw [pow_succ,pow_mul,h,e,one_mul]
private lemma residueQuad : Irreducible (X^2+X+1 : (ZMod 2)[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc]; have d : (X^2+X+1 : (ZMod 2)[X]).natDegree=2 := by compute_degree!
    rw [d]; decide
  · intro x; change (X^2+X+1 : (ZMod 2)[X]).eval x≠0; simp only [eval_add,eval_pow,eval_X,eval_one]
    exact (by decide : ∀ t : ZMod 2, t^2+t+1≠0) x
private lemma ramNineteen : let f := cubic K₁₉ false; let L := f.toPoly.SplittingField
    ∀ (v : L → ℤ) (e : ℕ), 0<e → e≤2 →
    (∀ {x : L}, x≠0 → v (x^2)=2*v x) →
    (∀ x : K₁₉, v (algebraMap K₁₉ L x)=e*x.valuation) → e=2 := by
  dsimp only
  intro v e hpos bound hs he
  obtain ⟨r,hr⟩ := nineteen.2
  have nz : r≠0 := by
    rintro rfl; rw [zero_pow (by decide),eq_comm,map_eq_zero] at hr
    have h := valD; rw [hr] at h; norm_num at h
  have h := he (cubic K₁₉ false).discr; rw [←hr, hs nz, valD] at h; omega
private lemma ramThree : ∀ (t : (P Q₂ true).SplittingField) (v : (P Q₂ true).SplittingField → ℤ)
    (e : ℕ), t^3=2 → 0<e → e≤3 → v (t^3)=3*v t → v 2=e → e=3 := by
  intro t v e h pos bound hv he; rw [h,he] at hv; omega
end ScalarRaising
open ScalarRaising WeierstrassCurve IntermediateField Polynomial
attribute [local instance] ScalarRaising.primeTwo ScalarRaising.primeNineteen
attribute [local instance] ScalarRaising.splitFact
attribute [local instance] ScalarRaising.prime73 ScalarRaising.prime31

/-- **Two scalar level-raising primes with different dyadic decomposition groups.**
For y²+xy=x³−x²+19x−32 the three nonzero two-torsion points are parametrized by u=4x,
y=−x/2, with u³−3u²+304u−2048=0. For y²+y=x³−7 they are (3t/2,−1/2), t³=2.
In each case the rational Galois group permutes the three points as the full symmetric group.
At 73 in the first case and 31 in the second all three points are rational after reduction:
Frobenius fixes each of them. The respective good traces are −14 and −4. Over the dyadic
field the first cubic splits; in the second case the decomposition group is computed here to
have order 6. Its splitting field is generated by a cube root of 2 and a primitive cube root
of unity. The cubic is Eisenstein at two, and the quadratic for the cube root of unity
remains irreducible modulo two. At 19 the first model has a ramified quadratic splitting field;
19 exactly divides
2071, while no odd prime exactly divides 27. For the modular interpretation assume the two
representations arise from weight-two newforms at 2071 and 27, and apply the mod-two
level-raising theorem for absolutely irreducible representations at good odd primes whose
trace agrees with p+1 modulo two. The resulting levels are 151183 and 837, respectively.

Source: K. Ribet and W. Stein, *Lectures on Serre’s conjectures*,
[Theorem 3.11 and §§3.7.1–3.7.2, pp. 41–42](https://wstein.org/papers/serre/ribet-stein.pdf#page=45).
The local degrees and the finite splitting and trace tests are calculated here. -/
public theorem two_scalar_level_raising_primes_with_different_dyadic_decomposition_groups :
    (∀ (K : Type) [Field K] [DecidableEq K] [CharZero K] j (x y : K), let W := (curve K j).toAffine
      (∃ h : W.Nonsingular x y, Affine.Point.some x y h+Affine.Point.some x y h=0) ↔
        if j then (2*x/3)^3=2 ∧ y= -1/2 else
          (4*x)^3-3*(4*x)^2+304*(4*x)-2048=0 ∧ y= -x/2) ∧
    (∀ j,let f := (cubic ℚ j).toPoly
      Module.finrank ℚ f.SplittingField=6 ∧ Nat.card f.Gal=6 ∧
      Function.Bijective (Polynomial.Gal.galActionHom f f.SplittingField)) ∧
    (let f := (cubic ℚ_[2] false).toPoly; f.Splits ∧ Module.finrank ℚ_[2] f.SplittingField=1) ∧
    (let f := (cubic ℚ_[2] true).toPoly; let L := f.SplittingField
      Module.finrank ℚ_[2] L=6 ∧ Nat.card f.Gal=6 ∧
      Function.Bijective (Polynomial.Gal.galActionHom f L) ∧
      ∃ t z : L, t^3=2 ∧ z^2+z+1=0 ∧ Module.finrank ℚ_[2] ℚ_[2]⟮t⟯=3 ∧
        Module.finrank ℚ_[2] ℚ_[2]⟮z⟯=2 ∧ ℚ_[2]⟮t,z⟯=⊤) ∧
    (let f := cubic ℚ_[19] false; let L := f.toPoly.SplittingField
      Module.finrank ℚ_[19] L=2 ∧ f.discr.valuation=3 ∧
        ∃ d : L, d^2=algebraMap ℚ_[19] L f.discr) ∧
    (let f := cubic ℚ_[19] false; let L := f.toPoly.SplittingField
      ∀ (v : L → ℤ) (e : ℕ), 0<e → e≤2 → (∀ {x : L}, x≠0 → v (x^2)=2*v x) →
        (∀ x : ℚ_[19], v (algebraMap ℚ_[19] L x)=e*x.valuation) → e=2) ∧
    Irreducible (X^2+X+1 : (ZMod 2)[X]) ∧
    (let L := (cubic ℚ_[2] true).toPoly.SplittingField
      ∀ (t : L) (v : L → ℤ) (e : ℕ), t^3=2 → 0<e → e≤3 → v (t^3)=3*v t → v 2=e → e=3) ∧
    (∀ x : ZMod 73,x^3-3*x^2+304*x-2048=0 ↔ x=32 ∨ x=58 ∨ x=59) ∧
    (∀ x : ZMod 31,x^3=2 ↔ x=4 ∨ x=7 ∨ x=20) ∧
    (∀ x : ZMod 19,x^3-3*x^2+304*x-2048=0 ↔ x=2 ∨ x=18) ∧
    ((Finset.univ : Finset (ZMod 73 × ZMod 73)).filter (fun u =>
      u.2^2+u.1*u.2=u.1^3-u.1^2+19*u.1-32)).card=87 ∧
    ((Finset.univ : Finset (ZMod 31 × ZMod 31)).filter (fun u => u.2^2+u.2=u.1^3-7)).card=35 ∧
    (19 ∣ 2071 ∧ ¬19^2 ∣ (2071:ℕ) ∧ ∀ p : ℕ, p.Prime → p ∣ 27 → p^2 ∣ 27) ∧
    (∀ (K : Type) [Field K] [Algebra (ZMod 73) K] (u : K),
      u^3-3*u^2+304*u-2048=0 → u^73=u) ∧
    (∀ (K : Type) [Field K] [Algebra (ZMod 31) K] (t : K), t^3=2 → t^31=t) ∧
    (traceAt false 73,traceAt true 31)=(-14,-4) ∧
    ∀ (j : Bool) (occurs : ℕ → Prop), let N := if j then 27 else 2071
      occurs N → (∀ p : ℕ, p.Prime → ¬p∣2*N → (traceAt j p:ZMod 2)=(p+1:ℕ) → occurs (p*N)) →
        occurs N ∧ occurs (if j then 837 else 151183) := by
  refine ⟨fun _ _ _ _ => torsion,ratDegree,⟨split2071,lowDegree⟩,
    ⟨dyadicDegree.1,dyadicDegree.2.1,dyadicDegree.2.2,dyadicParts⟩,
    ⟨nineteen.1,valD,nineteen.2⟩,ramNineteen,residueQuad,ramThree,
    finiteCheck.1,finiteCheck.2.1,finiteCheck.2.2.1,
    finiteCheck.2.2.2.1,finiteCheck.2.2.2.2,⟨by decide,by decide,?_⟩,fixed73,fixed31,
    Prod.ext traces.1 traces.2,raises⟩
  · intro p hp hd; have h := hp.dvd_of_dvd_pow (show p∣3^3 from hd)
    have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h; subst p; decide

end MetaMathlibExt
