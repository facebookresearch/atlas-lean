/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.GaloisRepresentation
public import MathlibExt.AlgebraicGeometry.EllipticCurve.DivisionPolynomialZSMul
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic

namespace MetaMathlibExt
namespace TernaryZero
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
noncomputable section
public abbrev K := AlgebraicClosure ℚ
/-- The five constant terms in the j-zero family. -/
@[expose] public def d : Fin 5→ℚ := ![16,2,1,-3,3]
/-- The rational elliptic curve y²=x³+d. -/
@[expose] public def E (i : Fin 5) : WeierstrassCurve ℚ := ⟨0,0,0,0,d i⟩
@[expose] public noncomputable local instance el (i : Fin 5) : (E i).IsElliptic :=
    (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr ((by decide +kernel : ∀ i,(E i).Δ≠0) i))
private lemma nz (i : Fin 5) : (d i:K)≠0 := Rat.cast_ne_zero.mpr ((by decide +kernel : ∀ i,d i≠0) i)
/-- Nonzero geometric three-torsion, specified by coordinates and native point multiplication. -/
@[expose] public noncomputable local instance elK (i : Fin 5) : ((E i).baseChange
    K).IsElliptic := inferInstanceAs (((E i).baseChange K).IsElliptic)
public noncomputable local instance eqK : DecidableEq K := Classical.decEq _
public def T (i : Fin 5) (x y : K) := ∃ h : ((E i).baseChange K).toAffine.Nonsingular x y,
    (3:ℕ) • (Point.some x y h : ((E i).baseChange K).toAffine.Point)=0
private lemma psi (i : Fin 5) (x y : K) : T i x y ↔ y^2=x^3+d i ∧ (x=0 ∨ x^3= -4*(d i:K)) := by
  classical
  let W := ((E i).baseChange K).toAffine
  have eq (h : W.Nonsingular x y) : y^2=x^3+d i := by simpa [W,E,equation_iff] using h.1
  have F : W.Ψ₃.eval x=3*x*(x^3+4*(d i:K)) := by simp [W,E,WeierstrassCurve.Ψ₃,b₂,b₄,b₆,b₈]; ring
  have iff (h : W.Nonsingular x y) : (3:ℕ) • Point.some x y h=0 ↔ x=0 ∨ x^3= -4*(d i:K) := by
    rw [←natCast_zsmul (Point.some x y h) 3,Point.smul_some_eq_zero_iff W]
    have e := W.evalEval_ψ_sq h.1 3; rw [WeierstrassCurve.ΨSq_three,eval_pow,F] at e
    change (W.ψ (3:ℤ)).evalEval x y=0 ↔ _
    rw [←sq_eq_zero_iff,e]; simp only [sq_eq_zero_iff,mul_eq_zero,OfNat.ofNat_ne_zero,false_or]
    constructor <;> rintro (h|h)
    · exact Or.inl h
    · exact Or.inr (by linear_combination h)
    · exact Or.inl h
    · exact Or.inr (by linear_combination h)
  constructor
  · rintro ⟨h,k⟩; exact ⟨eq h,(iff h).mp k⟩
  · rintro ⟨ec,r⟩; have elliptic : W.IsElliptic := inferInstanceAs (((E i).baseChange K).IsElliptic)
    have h : W.Nonsingular x y := Affine.equation_iff_nonsingular.mp (by simpa [W,E,
      equation_iff] using ec)
    exact ⟨h,(iff h).mpr r⟩
/-- All coordinates of the nonzero geometric three-torsion. -/
public def field (i : Fin 5) : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ {v | ∃ x y,T i x y ∧ (v=x ∨ v=y)}
private lemma charts (i : Fin 5) {s c a : K} (hs : s ^ 2 = d i) (hc : c ^ 3 = 4 * (d i : K))
    (ha : a ^ 2 = -3) (x y : K) :
    T i x y ↔ ((x=0 ∧ (y=s ∨ y= -s)) ∨ ((x= -c ∨ x= -c*((-1+a)/2) ∨ x= -c*((-1+a)/2)^2) ∧
      (y=a*s ∨ y= -(a*s)))) := by
  let z := (-1+a)/2
  have q : z^2+z+1=0 := by dsimp [z]; linear_combination ha/4
  have z3 : z^3=1 := by linear_combination (z-1)*q
  have fac : (x+c)*(x+c*z)*(x+c*z^2)=x^3+4*(d i:K) := by
    linear_combination (c*x^2+c^2*x*z)*q+c^3*z3+hc
  have roots : x^3= -4*(d i:K) ↔ x= -c ∨ x= -c*z ∨ x= -c*z^2 := by
    have move : x^3= -4*(d i:K) ↔ x^3+4*(d i:K)=0 := by
      constructor <;> intro h <;> linear_combination h
    rw [move,←fac,mul_eq_zero,mul_eq_zero,or_assoc]
    constructor <;> rintro (h|h|h) <;> first
    | exact Or.inl (by linear_combination h)
    | exact Or.inr (Or.inl (by linear_combination h))
    | exact Or.inr (Or.inr (by linear_combination h))
  have hyy : (a*s)^2= -3*(d i:K) := by linear_combination s^2*ha-3*hs
  rw [psi]; constructor
  · rintro ⟨h,x0|xc⟩
    · left; refine ⟨x0,sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩; rw [x0] at h; linear_combination h-hs
    · right; refine ⟨roots.mp xc,sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩; linear_combination h+xc-hyy
  · rintro (⟨rfl,h|h⟩|⟨h,v|v⟩)
    · rw [h]; exact ⟨by linear_combination hs,Or.inl rfl⟩
    · rw [h]; exact ⟨by linear_combination hs,Or.inl rfl⟩
    · have e := roots.mpr h; rw [v]; exact ⟨by linear_combination hyy-e,Or.inr e⟩
    · have e := roots.mpr h; rw [v]; exact ⟨by linear_combination hyy-e,Or.inr e⟩
private lemma fields (i : Fin 5) {s c a : K} (hs : s ^ 2 = d i) (hc : c ^ 3 = 4 * (d i : K))
    (ha : a ^ 2 = -3) :
    field i=IntermediateField.adjoin ℚ {s,c,a} := by
  let L := IntermediateField.adjoin ℚ ({s,c,a}:Set K)
  have memS : s∈L := IntermediateField.subset_adjoin _ _ (by simp)
  have memC : c∈L := IntermediateField.subset_adjoin _ _ (by simp)
  have memA : a∈L := IntermediateField.subset_adjoin _ _ (by simp)
  have z : (-1+a)/2∈L := L.div_mem (L.add_mem (L.neg_mem L.one_mem) memA) (L.natCast_mem 2)
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr; rintro _ ⟨x,y,t,rfl|rfl⟩ <;>
      rcases (charts i hs hc ha _ _).mp t with ⟨hx,hy⟩|⟨hx,hy⟩
    · rw [hx]; exact L.zero_mem
    · rcases hx with rfl|rfl|rfl
      · exact L.neg_mem memC
      · exact L.mul_mem (L.neg_mem memC) z
      · exact L.mul_mem (L.neg_mem memC) (by simpa only [pow_two] using L.mul_mem z z)
    · rcases hy with rfl|rfl
      · exact memS
      · exact L.neg_mem memS
    · rcases hy with rfl|rfl
      · exact L.mul_mem memA memS
      · exact L.neg_mem (L.mul_mem memA memS)
  · have t := (charts i hs hc ha 0 s).mpr (Or.inl ⟨rfl,Or.inl rfl⟩)
    have u := (charts i hs hc ha (-c) (a*s)).mpr (Or.inr ⟨Or.inl rfl,Or.inl rfl⟩)
    have coord {x y : K} (h : T i x y) : x∈field i ∧ y∈field i :=
      ⟨IntermediateField.subset_adjoin _ _ ⟨_,_,h,Or.inl rfl⟩,IntermediateField.subset_adjoin
        _ _ ⟨_,_,h,Or.inr rfl⟩⟩
    have sn : s≠0 := fun e => nz i (by rw [←hs,e]; ring)
    have cm : c∈field i := by simpa using (field i).neg_mem (coord u).1
    have am : a∈field i := by simpa [sn] using (field i).div_mem (coord u).2 (coord t).2
    apply IntermediateField.adjoin_le_iff.mpr; simp [Set.insert_subset_iff,cm,am,(coord t).2]

public abbrev F := ZMod 3
public abbrev Vec := Fin 2→F
public abbrev Mat := Matrix (Fin 2) (Fin 2) F
public abbrev GroupAt := Matˣ
public abbrev GG := Field.absoluteGaloisGroup ℚ
public abbrev Frame (i : Fin 5) := Vec ≃ₗ[F] torsionPts (E i) 3
private abbrev Pt (i : Fin 5) := ((E i).baseChange K).toAffine.Point
/-- The Galois matrix represents coordinatewise conjugation on geometric torsion. -/
public def Compatible (i : Fin 5) (e : Frame i) (r : GG →* GroupAt) := ∀ g v, e
    ((r g).val.mulVec v)=galLinearMap (E i) 3 g (e v)
private def xy {i : Fin 5} (b : Bool) : Pt i→K
  | .zero => 0
  | .some x y _ => if b then y else x
private def family (i : Fin 5) (e : Frame i) (k : Bool × Vec) := xy (i:=i) k.1 (e k.2).val
private lemma fieldFam (i : Fin 5) (e : Frame i) : field i=IntermediateField.adjoin ℚ
    (Set.range (family i e)) := by
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · rintro a ⟨x,y,⟨h,n⟩,ax|ay⟩
    · subst a; let z : torsionPts (E i) 3 := ⟨Point.some x y h,(mem_torsionPts_iff ..).mpr n⟩
      exact IntermediateField.subset_adjoin _ _ ⟨(false,e.symm z),by simp [family,z,xy]⟩
    · subst a; let z : torsionPts (E i) 3 := ⟨Point.some x y h,(mem_torsionPts_iff ..).mpr n⟩
      exact IntermediateField.subset_adjoin _ _ ⟨(true,e.symm z),by simp [family,z,xy]⟩
  · rintro _ ⟨⟨b,v⟩,rfl⟩; let p := (e v).val; have hz := (mem_torsionPts_iff ..).mp (e v).prop
    change (3:ℕ) • p=0 at hz; change xy b p∈field i; revert hz; cases p with
    | zero => intro _; exact (field i).zero_mem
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
private lemma degreeRep (i : Fin 5) (e : Frame i) (r : GG →* GroupAt) (cmp : Compatible i e r)
    : Module.finrank ℚ (field i)=Nat.card r.range := by
  let p (v : Vec) := (e v).val
  have ij : Function.Injective p := fun _ _ h => e.injective (Subtype.ext h)
  have pn {v : Vec} (n : v≠0) : p v≠0 := fun k => n (ij (k.trans (congrArg Subtype.val
    (map_zero e)).symm))
  let q (a : GroupAt) (k : Bool×Vec) := xy (i:=i) k.1 (p (a.val.mulVec k.2))
  have inj : Function.Injective q := by
    intro a b h; apply Units.ext; apply Matrix.mulVec_injective; funext v; by_cases nv : v=0
    · simp [nv]
    have nz (a : GroupAt) : a.val.mulVec v≠0 := by
      intro w; apply nv; have z := congrArg ((a⁻¹).val.mulVec) w
      simpa only [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec,Matrix.mulVec_zero] using z
    have same {P Q : Pt i} (p : P≠0) (q : Q≠0) (x : xy false P=xy false Q) (y : xy true P=xy
      true Q) : P=Q := by
      cases P with
      | zero => exact (p rfl).elim
      | some a b e => cases Q with
        | zero => exact (q rfl).elim
        | some X Y f => exact (Point.some.injEq ..).mpr ⟨x,y⟩
    apply ij; exact same (pn (nz a)) (pn (nz b)) (congrFun h (false,v)) (congrFun h (true,v))
  have c (g : GG) (b : Bool) (P : Pt i) : xy b (galPointHom (E i) g P)=galAlgEquiv g (xy b P) := by
    cases P with
    | zero => exact (map_zero _).symm
    | some x y h => cases b <;> rfl
  have eq : (fun (g : GG) j => galAlgEquiv g (family i e j))=q ∘ r := by
    funext g k; dsimp only [family,q,Function.comp_def,p]; rw [←c]
    exact congrArg (xy k.1) (congrArg Subtype.val (cmp g k.2)).symm
  rw [fieldFam i e,degreeFamily,eq,Set.range_comp,Nat.card_coe_set_eq,
    Set.ncard_image_of_injective _ inj]; rfl

private def cube (x : ℚ) := ∃ q : ℚ,q^3=x
private lemma cubeTest (i : Fin 5) : cube (4*d i) ↔ i=0 ∨ i=1 := by
  constructor
  · rintro ⟨v,ev⟩; have n := congrArg Rat.num ev; rw [Rat.num_pow] at n
    have z := congrArg (fun k : ℤ => (k:ZMod 7)) n; simp only [Int.cast_pow] at z
    exact (by decide +kernel : ∀ (i : Fin 5) (z : ZMod 7),z^3=((4*d i).num:ZMod 7) → i=0 ∨
      i=1) i _ z
  · rintro (rfl|rfl)
    · exact ⟨4,by decide +kernel⟩
    · exact ⟨2,by decide +kernel⟩
private lemma squareTest (x : ℚ) : IsSquare x ↔ IsSquare x.num ∧ IsSquare x.den := Rat.isSquare_iff
/-- The five alternatives in the square-and-cube classification of the j-zero action. -/
public noncomputable def kind (q : ℚ) : Fin 5 := by
  classical
  exact if cube (4*q) then (if IsSquare q ∨ IsSquare (-3*q) then 0 else 1) else if IsSquare q
    then 2 else if IsSquare (-3*q) then 3 else 4
private lemma kindD (i : Fin 5) : kind (d i)=i := by
  unfold kind; simp only [cubeTest,squareTest]; exact (by decide +kernel : ∀ i : Fin 5,
    (if i=0 ∨ i=1 then (if (IsSquare (d i).num ∧ IsSquare (d i).den) ∨ (IsSquare (-3*d i).num ∧
      IsSquare (-3*d i).den) then (0:Fin 5) else 1) else if IsSquare (d i).num ∧ IsSquare
        (d i).den then 2 else if IsSquare (-3*d i).num ∧ IsSquare (-3*d i).den then 3 else 4)=i) i
/-- Matrix conditions in a basis adapted to a rational order-three kernel. -/
public def form (k : Fin 5) (m : Mat) : Prop := m.det≠0 ∧ m 1 0=0 ∧
  (if k=0 then m 0 1=0 ∧ m 0 0=1 else if k=1 then m 0 1=0 else if k=2 then m 0 0=1 else if
    k=3 then m 1 1=1 else True)
private local instance formDec (k : Fin 5) (m : Mat) : Decidable (form k m) := by
  unfold form; infer_instance
/-- Classification input for the actual geometric action, without group sizes or orbit data. -/
public def Classified (i : Fin 5) (r : GG →* GroupAt) := Set.range (fun g => (r g).val) = {m |
    form (kind (d i)) m}
private def members (i : Fin 5) := Finset.univ.filter (form i)
private lemma asSet (i : Fin 5) {r : GG →* GroupAt} (input : Classified i r) : Set.range
    (fun g => (r g).val)=(members i:Set Mat) := by
  unfold Classified at input; rw [input,kindD]; ext m; simp [members]
private lemma imageCard (i : Fin 5) (r : GG →* GroupAt) (cls : Classified i r) : Nat.card
    r.range=(![2,4,6,6,12] : Fin 5→ℕ) i := by
  have inj : Function.Injective (fun g : r.range => g.val.val) := fun _ _ h => Subtype.ext
    (Units.ext h)
  have all : Set.range (fun g : r.range => g.val.val)=Set.range (fun g => (r g).val) := by
    ext m; constructor
    · rintro ⟨⟨v,⟨g,rfl⟩⟩,rfl⟩; exact ⟨g,rfl⟩
    · rintro ⟨g,rfl⟩; exact ⟨⟨r g,⟨g,rfl⟩⟩,rfl⟩
  rw [←Set.ncard_range_of_injective inj,all,asSet i cls,Set.ncard_coe_finset]
  exact (by decide +kernel : ∀ i : Fin 5,(members i).card=(![2,4,6,6,12] : Fin 5→ℕ) i) i
private lemma index (i : Fin 5) (r : GG →* GroupAt) (cls : Classified i r) :
    r.range.index=(![24,12,8,8,4] : Fin 5→ℕ) i := by
  have c : Nat.card GroupAt=48 := by
    rw [Matrix.card_GL_field (𝔽:=F) 2,ZMod.card,Fin.prod_univ_two]; decide
  have eq := r.range.index_mul_card; rw [imageCard i r cls,c] at eq
  fin_cases i <;> dsimp at * <;> omega
/-- The orbit of v under the actual representation, which is {0} for v = 0. The multiset `lengths`
below uses only nonzero vectors. -/
public def orb (r : GG →* GroupAt) (v : Vec) := Set.range (fun g => (r g).val.mulVec v)
private def tab (i : Fin 5) (v : Vec) := (members i).image (fun m => m.mulVec v)
private lemma orbitTab (i : Fin 5) (r : GG →* GroupAt) (input : Classified i r) (v : Vec) : orb
    r v=(tab i v:Set Vec) := by
  change Set.range ((fun m : Mat => m.mulVec v) ∘ (fun g => (r g).val))=_
  rw [Set.range_comp,asSet i input,tab,Finset.coe_image]
/-- The canonical multiset obtained by taking each distinct nonzero orbit once. -/
public noncomputable def lengths (r : GG →* GroupAt) : Multiset ℕ := by
  classical
  exact (((Finset.univ.erase (0:Vec)).image (orb r)).val.map Set.ncard)
/-- The point-orbit lengths in the five cases. -/
public def profile (i : Fin 5) : Multiset ℕ := (![([1,1,2,2,2]:List ℕ),[2,2,4],[1,1,6],[2,3,
    3],[2,6]] : Fin 5→List ℕ) i
private lemma lengthsEq (i : Fin 5) (r : GG →* GroupAt) (cls : Classified i r) : lengths
    r=profile i := by
  classical
  let S := (Finset.univ.erase (0:Vec)).image (tab i)
  have eq : (Finset.univ.erase (0:Vec)).image (orb r)=S.map ⟨(↑),Finset.coe_injective⟩ := by
    ext v; simp [S,Finset.mem_image,orbitTab i r cls]
  rw [lengths,eq,Finset.map_val,Multiset.map_map]
  change S.val.map (fun a : Finset Vec => (a:Set Vec).ncard)=_
  simp only [Set.ncard_coe_finset]
  exact (by decide +kernel : ∀ i : Fin 5,((Finset.univ.erase (0:Vec)).image (tab i)).val.map
    Finset.card=profile i) i
end
end TernaryZero
open TernaryZero

/-- **Five ternary torsion actions on curves with j equal to zero.**
On E: y²=x³+d take d=16,2,1,−3,3 in that order. The division polynomial 3x(x³+4d) gives
(0,±s) and (−cζⁱ,±as) for i=0,1,2, where s²=d, c³=4d, a²=−3 and ζ=(−1+a)/2.
Their coordinates generate exactly ℚ(s,c,a). Conversely s and −c occur as coordinates,
and a is the quotient of the ordinate a·s by s. The five field degrees and image orders
are 2,4,6,6,12, and the indices in GL₂(𝔽₃) are 24,12,8,8,4. Classification in a suitable
basis uses whether d or −3d is a square, and whether 4d is a cube. Given a compatible frame
and this classified description of the image, the five numerical outputs are computed: the image
classification is an assumption, the numerical sizes are not.

The orbit lengths on the eight nonzero points are respectively (1,1,2,2,2), (2,2,4),
(1,1,6), (2,3,3) and (2,6). In particular the two order-six images are distinguished by
rational points even though each preserves a single cyclic subgroup of order three.

Source: D. Zywina, *On the possible images of the mod ℓ representations associated to elliptic
curves over ℚ*, [Proposition 1.16(v), p. 12](https://arxiv.org/pdf/1508.07660#page=12) and
[§7.4.1, p. 44](https://arxiv.org/pdf/1508.07660#page=44), gives the square-and-cube classification
and torsion coordinates. The exact fields, degrees and point orbit lengths are derived here. -/
public theorem five_ternary_torsion_actions_on_curves_with_j_equal_to_zero (i : Fin 5)
    (e : Frame i) (r : GG →* GroupAt) (cmp : Compatible i e r) (cls : Classified i r)
    (s c a : K) (hs : s ^ 2 = d i) (hc : c ^ 3 = 4 * (d i : K)) (ha : a ^ 2 = -3) :
    field i=IntermediateField.adjoin ℚ {s,c,a} ∧ Module.finrank ℚ (field i)=(![2,4,6,6,
      12] : Fin 5→ℕ) i ∧
    Nat.card r.range=(![2,4,6,6,12] : Fin 5→ℕ) i ∧ r.range.index=(![24,12,8,8,4] : Fin 5→ℕ) i ∧
      lengths r=profile i ∧
    (∀ x y,T i x y ↔ ((x=0 ∧ (y=s ∨ y= -s)) ∨ ((x= -c ∨ x= -c*((-1+a)/2) ∨
      x= -c*((-1+a)/2)^2) ∧ (y=a*s ∨ y= -(a*s))))) :=
  ⟨fields i hs hc ha,(degreeRep i e r cmp).trans (imageCard i r cls),imageCard i r cls,
    index i r cls,lengthsEq i r cls,charts i hs hc ha⟩
end MetaMathlibExt
