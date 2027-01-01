/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.GaloisRepresentation
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.GroupTheory.Index
public import MathlibExt.AlgebraicGeometry.EllipticCurve.DivisionPolynomialZSMul
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FourteenGap
open Matrix
public abbrev F := ZMod 3
public abbrev Mat := Matrix (Fin 2) (Fin 2) F
public abbrev GroupAt := Matˣ
public abbrev Vec := Fin 2 → F
public abbrev GG := Field.absoluteGaloisGroup ℚ
@[expose] public local instance prime : Fact (Nat.Prime 3) := ⟨by decide⟩
private def unit (x y : Mat) (h : x * y = 1 ∧ y * x = 1) : GroupAt := ⟨x, y, h.1, h.2⟩
private def grp {m : ℕ} (gs : Fin m → GroupAt) := Subgroup.closure (Set.range gs)
private def word {m : ℕ} (gs : Fin m → GroupAt) (w : List (Fin m)) := (w.map gs).prod
private lemma wordMem {m : ℕ} (gs : Fin m → GroupAt) (w : List (Fin m)) : word gs w ∈ grp gs := by
  induction w with
  | nil => exact (grp gs).one_mem
  | cons j w h => exact (grp gs).mul_mem (Subgroup.subset_closure ⟨j,rfl⟩) h
private lemma enumerate {n m : ℕ} [NeZero n] (gs : Fin m → GroupAt) (f : Fin n → GroupAt)
    (w : Fin n → List (Fin m)) (step : Fin n → Fin m → Fin n) (one : f 0 = 1)
    (reach : ∀ i, f i = word gs (w i)) (next : ∀ i j, f i * gs j = f (step i j)) :
    (grp gs:Set GroupAt)=Set.range f := by
  ext g; constructor
  · intro hg; have mem : g∈Submonoid.closure (Set.range gs) :=
      Subgroup.closure_toSubmonoid_of_finite (s:=Set.range gs) ▸ hg
    clear hg; induction mem using Submonoid.closure_induction_right with
    | one => exact ⟨0,one⟩
    | mul_right x _ y hy ih =>
      obtain ⟨j,rfl⟩ := hy; obtain ⟨i,rfl⟩ := ih; exact ⟨step i j,(next i j).symm⟩
  · rintro ⟨i,rfl⟩; rw [reach]; exact wordMem gs _
private noncomputable def enumEquiv {n : ℕ} (H : Subgroup GroupAt) (f : Fin n → GroupAt)
    (eq : (H : Set GroupAt) = Set.range f) (inj : Function.Injective f) : Fin n ≃ H :=
  Equiv.ofBijective (fun i => ⟨f i,by change f i∈(H:Set GroupAt); rw [eq]; exact ⟨i,rfl⟩⟩) ⟨
    fun _ _ h => inj (congrArg Subtype.val h),by
      intro g; have m : g.val∈(H:Set GroupAt) := g.prop; rw [eq] at m
      obtain ⟨i,h⟩ := m; exact ⟨i,Subtype.ext h⟩⟩
private lemma ambient : Nat.card GroupAt=48 := by
  rw [Matrix.card_GL_field (𝔽:=F) 2,ZMod.card,Fin.prod_univ_two]; decide
private def HG0 : GroupAt := unit !![2, 0; 0, 1] !![2, 0; 0, 1] (by decide +kernel)
private def HG1 : GroupAt := unit !![1, 1; 0, 1] !![1, 2; 0, 1] (by decide +kernel)
private def HGs : Fin 2→GroupAt := ![HG0, HG1]
/-- The conductor-fourteen upper triangular image. -/
public def H := grp HGs
private def HW : Fin 6 → List (Fin 2) :=
  ![[],
    [0],
    [1],
    [0, 1],
    [1, 0],
    [1, 1]]
private def HT (i : Fin 6) := word HGs (HW i)
private def HStep : Fin 6 → Fin 2→Fin 6 :=
  ![![1, 2],
    ![0, 3],
    ![4, 5],
    ![5, 4],
    ![2, 1],
    ![3, 0]]
private lemma HSet : (H:Set GroupAt)=Set.range HT :=
  enumerate HGs HT HW HStep (by decide +kernel) (fun _ => rfl) (by decide +kernel)
private lemma HInj : Function.Injective HT := by decide +kernel
private noncomputable def HE := enumEquiv H HT HSet HInj
private lemma HSize : Nat.card H=6 := (Nat.card_congr HE.symm).trans (Nat.card_fin _)
private lemma HIndex : H.index=8 := by
  have h := H.index_mul_card; rw [HSize,ambient] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide) h

/-- The matrix signature: determinant, trace and dimension of the fixed subspace. -/
public def sig (g : GroupAt) : F×F×ℕ := (g.val.det,g.val.trace,
  if g=1 then 2 else if (g.val-1).det=0 then 1 else 0)
/-- The orbit of a torsion vector. -/
public def pts (H : Subgroup GroupAt) (v : Vec) := Set.range (fun g : H => g.val.val.mulVec v)
/-- Action on the projective line of slopes, including infinity. -/
public def line (g : GroupAt) (l : Option F) : Option F :=
  let v : Vec := l.elim ![0,1] (fun z => ![1,z]); let u := g.val.mulVec v
  if u 0=0 then none else some (u 1/u 0)
/-- The orbit of a cyclic isogeny kernel. -/
public def lines (H : Subgroup GroupAt) (l : Option F) := Set.range (fun g : H => line g.val l)
private lemma tabulate {I H X : Type*} [Fintype I] [DecidableEq X] (e : I ≃ H)
    (f : H → X) (g : I → X)
      (h : ∀ i, f (e i) = g i) : Set.range f = (Finset.univ.image g:Set X) := by
  ext x; simp only [Set.mem_range,Finset.mem_coe,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨u,rfl⟩; obtain ⟨i,rfl⟩ := e.surjective u; exact ⟨i,(h i).symm⟩
  · rintro ⟨i,rfl⟩; exact ⟨e i,h i⟩
private lemma tally {H : Subgroup GroupAt} {n : ℕ} (e : Fin n ≃ H) (f : Fin n → GroupAt)
    (he : ∀ i, (e i).val = f i) (P : GroupAt → Prop) [DecidablePred P] :
    Nat.card {g : H // P g.val}=(Finset.univ.filter (fun i => P (f i))).card := by
  let q := e.subtypeEquiv (p:=fun i => P (f i)) (q:=fun g => P g.val) (fun i => by rw [he])
  rw [←Nat.card_congr q,Nat.card_eq_fintype_card,Fintype.card_subtype]
private lemma HPts (v : Vec) : pts H v=(Finset.univ.image (fun i => (HT i).val.mulVec v):Set
    Vec) := tabulate HE _ _ (fun _ => rfl)
private lemma HLines (l : Option F) : lines H l=(Finset.univ.image (fun i => line
    (HT i) l):Set (Option F)) := tabulate HE _ _ (fun _ => rfl)
private lemma HSig : Set.range (fun g : H => sig g.val)=(Finset.univ.image (fun i => sig
    (HT i)):Set (F×F×ℕ)) := tabulate HE _ _ (fun _ => rfl)
private lemma HFreq (P : GroupAt → Prop) [DecidablePred P] : Nat.card {g : H // P
    g.val}=(Finset.univ.filter (fun i => P (HT i))).card := tally HE HT (fun _ => rfl) P
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
public abbrev K := AlgebraicClosure ℚ
public noncomputable local instance eqK : DecidableEq K := Classical.decEq _
/-- The conductor-fourteen equation with image 3B.1.2. -/
@[expose] public def E : WeierstrassCurve ℚ := ⟨1,0,1,-171,-874⟩
/-- The cubic factor of the three-division polynomial, irreducible over ℚ and modulo 13. -/
public def f (R : Type*) [CommRing R] : R[X] := X^3-6*X^2-303*X-1576
private def value {R : Type*} [CommRing R] (x : R) := x^3-6*x^2-303*x-1576
private lemma native : E.Ψ₃=(3*X+19)*f ℚ := by
  simp [E,WeierstrassCurve.Ψ₃,b₂,b₄,b₆,b₈,f,map_ofNat]; ring
private local instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩
private lemma deg (R : Type*) [CommRing R] [Nontrivial R] : (f R).natDegree=3 := by
  unfold f; compute_degree!
private lemma mon (R : Type*) [CommRing R] [Nontrivial R] : (f R).Monic := by unfold f; monicity!
private lemma ir : Irreducible (f ℚ) := by
  have r : Irreducible (f (ZMod 13)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [Finset.mem_Icc,deg]; decide
    · intro x; simp only [f,IsRoot.def,eval_sub,eval_pow,eval_X,eval_mul,eval_ofNat]
      exact (by decide +kernel : ∀ v : ZMod 13,value v≠0) x
  have z : Irreducible (f ℤ) := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 13)) _ (mon ℤ)
    simpa [f,map_ofNat] using r
  simpa [f,map_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (mon ℤ).isPrimitive).mp z
private abbrev W := (E.baseChange K).toAffine
private local instance elE : E.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr
    (by decide +kernel))
private local instance elW : W.IsElliptic := (isElliptic_iff _).mpr (by
  change IsUnit ((E.map (algebraMap ℚ K)).Δ); rw [map_Δ]; exact ((isElliptic_iff _).mp elE).map _)
/-- Affine points of order three in the algebraic closure. -/
public def T (x y : K) := ∃ h : W.Nonsingular x y,(3:ℕ) • Point.some x y h=0
/-- The complete three-division field. -/
public def field := IntermediateField.adjoin ℚ {v | ∃ x y,T x y ∧ (v=x ∨ v=y)}
/-- The splitting field of the cubic, embedded in the algebraic closure. -/
public def L := IntermediateField.adjoin ℚ ((f ℚ).rootSet K)
private local instance split : (f ℚ).IsSplittingField ℚ L :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
private lemma geom (x y : K) : T x y ↔ y^2+x*y+y=x^3-171*x-874 ∧ (x= -19/3 ∨ value x=0) := by
  have eq : W.Nonsingular x y ↔ y^2+x*y+y=x^3-171*x-874 := by
    rw [←Affine.equation_iff_nonsingular,equation_iff]
    constructor <;> intro h <;> simp [W,E] at * <;> linear_combination h
  have F : W.Ψ₃.eval x=(3*x+19)*value x := by
    simp [W,E,WeierstrassCurve.Ψ₃,b₂,b₄,b₆,b₈,value,map_ofNat]; ring
  have law (h : W.Nonsingular x y) : (3:ℕ) • Point.some x y h=0 ↔ x= -19/3 ∨ value x=0 := by
    rw [←natCast_zsmul (Point.some x y h) 3,Point.smul_some_eq_zero_iff W]
    have w := W.evalEval_ψ_sq h.1 3; rw [WeierstrassCurve.ΨSq_three,eval_pow,F] at w
    change (W.ψ (3:ℤ)).evalEval x y=0 ↔ _; rw [←sq_eq_zero_iff,w,sq_eq_zero_iff,mul_eq_zero]
    apply or_congr_left; constructor
    · intro t; linear_combination t/3
    · intro t; linear_combination 3*t
  constructor
  · rintro ⟨h,k⟩; exact ⟨eq.mp h,(law h).mp k⟩
  · rintro ⟨on,k⟩; exact ⟨eq.mpr on,(law (eq.mpr on)).mpr k⟩
private lemma special (z y : K)
    (h : z ^ 2 = -3) : T (-19 / 3) y ↔ y = 8 / 3 + 32 * z / 9 ∨ y = 8 / 3 - 32 * z / 9 := by
  rw [geom]
  have fac : (y-(8/3+32*z/9))*(y-(8/3-32*z/9))=y^2+(-19/3)*y+y-((-19/3)^3-171*(-19/3)-874) := by
    linear_combination -1024*h/81
  rw [←sub_eq_zero,←fac,mul_eq_zero,sub_eq_zero,sub_eq_zero]; simp
private lemma lower : L≤field := by
  apply IntermediateField.adjoin_le_iff.mpr; intro x hx
  have t : value x=0 := by simpa [value,f,map_ofNat] using (mem_rootSet_of_ne ir.ne_zero).mp hx
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq ((x+1)^2+4*(x^3-171*x-874)) (by decide : 0<2)
  let y := (u-x-1)/2; have on : T x y := (geom ..).mpr ⟨by dsimp [y]; linear_combination hu/4,
    Or.inr t⟩
  exact IntermediateField.subset_adjoin _ _ ⟨_,_,on,Or.inl rfl⟩
private def cub : Cubic ℚ := ⟨1,-6,-303,-1576⟩
private lemma multiple : 2∣Module.finrank ℚ L ∧ 3∣Module.finrank ℚ L := by
  have fd : FiniteDimensional ℚ L := IsSplittingField.finiteDimensional _ (f ℚ)
  have sp := IsSplittingField.splits L (f ℚ)
  have three := ir.natDegree_dvd_finrank sp; rw [deg] at three
  have ident : cub.toPoly=f ℚ := by simp [cub,Cubic.toPoly,f,map_ofNat]; ring
  have nz : cub.a≠0 := by decide +kernel
  rw [←ident] at sp; obtain ⟨a,b,c,rr⟩ := (Cubic.splits_iff_roots_eq_three nz).mp sp
  have disc := Cubic.discr_eq_prod_three_roots nz rr; norm_num [cub,Cubic.discr] at disc
  let z := (a-b)*(a-c)*(b-c)/1344; have z2 : z^2= -3 := by
    dsimp [z]; linear_combination -disc/1344^2
  let q : ℚ[X] := X^2+3; have dq : q.natDegree=2 := by dsimp [q]; compute_degree!
  have iq : Irreducible q := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [Finset.mem_Icc,dq]; decide
    · intro x; change q.eval x≠0; simp [q,eval_ofNat]; nlinarith [sq_nonneg x]
  have fac : q.map (algebraMap ℚ L)=(X-C z)*(X+C z) := by
    simp only [q,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_ofNat]
    have e := congrArg (C (R:=L)) z2; simp only [map_pow,map_neg,map_ofNat] at e
    linear_combination e
  have qs : (q.map (algebraMap ℚ L)).Splits := by
    rw [fac]; exact (Splits.X_sub_C z).mul (Splits.X_add_C z)
  exact ⟨dq ▸ iq.natDegree_dvd_finrank qs,three⟩
public abbrev Frame := Vec ≃ₗ[F] torsionPts E 3
private abbrev Pt := (E.baseChange K).toAffine.Point
/-- The Galois matrix represents coordinatewise conjugation on geometric torsion. -/
public def Compatible (e : Frame) (r : GG →* GroupAt) := ∀ g v, e
    ((r g).val.mulVec v)=galLinearMap E 3 g (e v)
private def xy (b : Bool) : Pt→K
  | .zero => 0
  | .some x y _ => if b then y else x
private def family (e : Frame) (k : Bool × Vec) := xy k.1 (e k.2).val
private lemma fieldFam (e : Frame) : field=IntermediateField.adjoin ℚ
    (Set.range (family e)) := by
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · rintro a ⟨x,y,⟨h,n⟩,ax|ay⟩
    · subst a; let z : torsionPts E 3 := ⟨Point.some x y h,(mem_torsionPts_iff ..).mpr n⟩
      exact IntermediateField.subset_adjoin _ _ ⟨(false,e.symm z),by simp [family,z,xy]⟩
    · subst a; let z : torsionPts E 3 := ⟨Point.some x y h,(mem_torsionPts_iff ..).mpr n⟩
      exact IntermediateField.subset_adjoin _ _ ⟨(true,e.symm z),by simp [family,z,xy]⟩
  · rintro _ ⟨⟨b,v⟩,rfl⟩; let p := (e v).val; have hz := (mem_torsionPts_iff ..).mp (e v).prop
    change (3:ℕ) • p=0 at hz; change xy b p∈field; revert hz; cases p with
    | zero => intro _; exact (field).zero_mem
    | some x y h =>
      intro hz; apply IntermediateField.subset_adjoin
      cases b <;> first | exact ⟨x,y,⟨h,hz⟩,Or.inl rfl⟩ | exact ⟨x,y,⟨h,hz⟩,Or.inr rfl⟩
private lemma degreeFamily {I : Type} [Finite I] (f : I → K) : Module.finrank ℚ
    (IntermediateField.adjoin ℚ (Set.range f))=Nat.card (Set.range (fun g : GG => fun i =>
      galAlgEquiv g (f i))) := by
  classical
  let L := IntermediateField.adjoin ℚ (Set.range f)
  let fd : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let gen (i : I) : L := ⟨f i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  let emb (h : L→ₐ[ℚ]K) := fun i => h (gen i)
  have inj : Function.Injective emb := by
    intro a b eq; apply IntermediateField.adjoin_algHom_ext; rintro _ ⟨i,rfl⟩; exact congrFun eq i
  have same : Set.range emb=Set.range (fun g : GG => fun i => galAlgEquiv g (f i)) := by
    ext v; constructor
    · rintro ⟨h,rfl⟩; let a := h.liftNormal K
      let g : GG := AlgEquiv.ofBijective a (AlgHom.normal_bijective ℚ K K a)
      refine ⟨g,?_⟩; funext i; exact h.liftNormal_commutes K (gen i)
    · rintro ⟨g,rfl⟩; exact ⟨(galAlgEquiv g).toAlgHom.comp L.val,rfl⟩
  rw [←same,Nat.card_range_of_injective inj,Nat.card_eq_fintype_card]
  exact (AlgHom.card ℚ L K).symm
private lemma degreeRep (e : Frame) (r : GG →* GroupAt) (cmp : Compatible e r)
    : Module.finrank ℚ (field)=Nat.card r.range := by
  let p (v : Vec) := (e v).val
  have ij : Function.Injective p := fun _ _ h => e.injective (Subtype.ext h)
  have pn {v : Vec} (n : v≠0) : p v≠0 := fun k => n (ij (k.trans (congrArg Subtype.val
    (map_zero e)).symm))
  let q (a : GroupAt) (k : Bool×Vec) := xy k.1 (p (a.val.mulVec k.2))
  have inj : Function.Injective q := by
    intro a b h; apply Units.ext; apply Matrix.mulVec_injective; funext v; by_cases nv : v=0
    · simp [nv]
    have nz (a : GroupAt) : a.val.mulVec v≠0 := by
      intro w; apply nv; have z := congrArg ((a⁻¹).val.mulVec) w
      simpa only [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec,Matrix.mulVec_zero] using z
    have same {P Q : Pt} (p : P≠0) (q : Q≠0) (x : xy false P=xy false Q) (y : xy true P=xy
      true Q) : P=Q := by
      cases P with
      | zero => exact (p rfl).elim
      | some a b e => cases Q with
        | zero => exact (q rfl).elim
        | some X Y f => exact (Point.some.injEq ..).mpr ⟨x,y⟩
    apply ij; exact same (pn (nz a)) (pn (nz b)) (congrFun h (false,v)) (congrFun h (true,v))
  have c (g : GG) (b : Bool) (P : Pt) : xy b (galPointHom E g P)=galAlgEquiv g (xy b P) := by
    cases P with
    | zero => exact (map_zero _).symm
    | some x y h => cases b <;> rfl
  have eq : (fun (g : GG) j => galAlgEquiv g (family e j))=q ∘ r := by
    funext g k; dsimp only [family,q,Function.comp_def,p]; rw [←c]
    exact congrArg (xy k.1) (congrArg Subtype.val (cmp g k.2)).symm
  rw [fieldFam e,degreeFamily,eq,Set.range_comp,Nat.card_coe_set_eq,
    Set.ncard_image_of_injective _ inj]; rfl

private lemma equality (e : Frame) (r : GG →* GroupAt) (cmp : Compatible e r) (im : r.range = H)
    : L=field ∧ Module.finrank ℚ field=6 := by
  classical
  have fd : FiniteDimensional ℚ field := by
    rw [fieldFam e]
    exact IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have d := degreeRep e r cmp; rw [im,HSize] at d
  have le := LinearMap.finrank_le_finrank_of_injective (f:=(IntermediateField.inclusion
    lower).toLinearMap) (IntermediateField.inclusion lower).injective
  have v : FiniteDimensional ℚ L := IsSplittingField.finiteDimensional _ (f ℚ)
  have pos := Module.finrank_pos (R:=ℚ) (M:=L); obtain ⟨a,b⟩ := multiple
  exact ⟨IntermediateField.eq_of_le_of_finrank_eq lower (by omega),d⟩
private lemma noRat (x y : ℚ) : ¬T (x:K) (y:K) := by
  rw [geom]; rintro ⟨ec,h|h⟩
  · have k : x= -19/3 := by exact_mod_cast h
    have eq : y^2+x*y+y=x^3-171*x-874 := by exact_mod_cast ec
    rw [k] at eq; nlinarith [sq_nonneg (y-8/3)]
  · have v : value x=0 := by unfold value at *; exact_mod_cast h
    have ev : (f ℚ).IsRoot x := by simpa [IsRoot.def,f,value,eval_ofNat] using v
    exact (ir.not_isRoot_of_natDegree_ne_one (by rw [deg]; decide)) ev
/-- The three nonzero-point orbits and the fixed kernel line. -/
public def Orbits := (pts H ![1, 0]).ncard = 2 ∧ (pts H ![0, 1]).ncard = 3
    ∧ (pts H ![0, 2]).ncard = 3 ∧
  (∀ v : Vec,v≠0 ↔ v∈pts H ![1,0] ∨ v∈pts H ![0,1] ∨ v∈pts H ![0,2]) ∧
  (lines H (some 0)).ncard=1 ∧ (lines H none).ncard=3 ∧ (∀ l,l∈lines H (some 0) ∨ l∈lines H none)
private lemma orbs : Orbits := by
  unfold Orbits; simp only [HPts,HLines,Set.ncard_coe_finset,Finset.mem_coe]; decide +kernel
private lemma minus : -(1:GroupAt)∉H := by
  change -(1:GroupAt)∉(H:Set GroupAt); rw [HSet]; exact (by decide +kernel : ¬∃ i,HT i= -1)
end
end FourteenGap
open FourteenGap

/-- **A rational abscissa without a rational three-torsion point at conductor fourteen.**
For E: y²+xy+y=x³−171x−874, the division polynomial is (3x+19)(x³−6x²−303x−1576).
The cubic is irreducible modulo 13 and its discriminant is −3·1344². Above x=−19/3
the two ordinates are 8/3±32√(−3)/9. Thus a linear abscissa factor occurs but no
nonzero ternary point is rational. The full ternary division field is already the splitting
field of the cubic: it contains the abscissas, and this splitting field contains a cubic
root and a square root of −3. Both fields have degree six.

The classified image 3B.1.2 is generated by $\begin{pmatrix}2&0\\0&1\end{pmatrix}$ and
$\begin{pmatrix}1&1\\0&1\end{pmatrix}$. It lacks −I and has order six, index eight.
The point orbit lengths are 2,3,3, whereas the abscissa orbit lengths are 1,3.
Thus the least point degree is twice the least abscissa degree despite the absence of −I.

Source: A. V. Sutherland, *Computing images of Galois representations attached to elliptic
curves*, [Lemma 5.17 through Example 5.19, p. 28](https://arxiv.org/pdf/1504.07618#page=28)
and [Table 3, p. 37](https://arxiv.org/pdf/1504.07618#page=37). The image identification is
an input; the factorization, cubic field calculation and point orbits are proved here. -/
public theorem a_rational_abscissa_without_a_rational_three_torsion_point_at_conductor_fourteen
    (e : Frame) (r : GG →* GroupAt) (cmp : Compatible e r) (im : r.range = H) (z : K)
      (h : z ^ 2 = -3) :
    E.Ψ₃=(3*Polynomial.X+19)*f ℚ ∧ Irreducible (f ℚ) ∧ L=field ∧ Module.finrank ℚ field=6 ∧
    Nat.card r.range=6 ∧ r.range.index=8 ∧ -(1:GroupAt)∉r.range ∧ Orbits ∧
    (∀ y : K,T (-19/3) y ↔ y=8/3+32*z/9 ∨ y=8/3-32*z/9) ∧
    (∀ x y : ℚ,¬T (x:K) (y:K)) ∧ E.c₄^3/E.Δ= -548347731625/1835008 := by
  have eq := equality e r cmp im; rw [im]
  exact ⟨native,ir,eq.1,eq.2,HSize,HIndex,minus,orbs,fun y => special z y h,noRat,by decide +kernel⟩
end MetaMathlibExt
