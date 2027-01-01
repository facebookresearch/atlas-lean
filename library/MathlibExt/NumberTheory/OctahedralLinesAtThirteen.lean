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
import Mathlib.Tactic

namespace MetaMathlibExt
namespace OctahedralThirteen
open Matrix
public abbrev F := ZMod 13
public abbrev Vec := Fin 2→F
public abbrev Mat := Matrix (Fin 2) (Fin 2) F
public abbrev GroupAt := Matˣ
@[expose] public local instance prime : Fact (Nat.Prime 13) := ⟨by decide⟩
private def un (a b : Mat) (e : a * b = 1 ∧ b * a = 1) : GroupAt := ⟨a, b, e.1, e.2⟩
private def g0 : GroupAt := un !![2, 0; 0, 2] !![7, 0; 0, 7] (by decide +kernel)
private def g1 : GroupAt := un !![2, 0; 0, 3] !![7, 0; 0, 9] (by decide +kernel)
private def g2 : GroupAt := un !![0, 1; 12, 0] !![0, 12; 1, 0] (by decide +kernel)
private def g3 : GroupAt := un !![1, 1; 12, 1] !![7, 6; 7, 7] (by decide +kernel)
private def gs : Fin 4→GroupAt := ![g0,g1,g2,g3]
/-- The finite subgroup in the exceptional mod-thirteen classification. -/
public def H := Subgroup.closure (Set.range gs)
private def word (w : List (Fin 4)) := (w.map gs).prod
private lemma wordMem (w : List (Fin 4)) : word w∈H := by
  induction w with
  | nil => exact H.one_mem
  | cons j w h => exact H.mul_mem (Subgroup.subset_closure ⟨j,rfl⟩) h
private def words : Fin 24 → List (Fin 4) :=
  ![[],
    [1],
    [2],
    [3],
    [1, 1],
    [1, 2],
    [1, 3],
    [2, 1],
    [2, 3],
    [3, 1],
    [1, 1, 1],
    [1, 1, 2],
    [1, 1, 3],
    [1, 2, 3],
    [1, 3, 1],
    [2, 1, 3],
    [2, 3, 1],
    [3, 1, 1],
    [3, 1, 2],
    [1, 1, 1, 3],
    [1, 2, 3, 1],
    [1, 3, 1, 2],
    [2, 1, 3, 1],
    [2, 3, 1, 2]]
private def rep (i : Fin 24) := word (words i)
private abbrev Ix := Fin 12 × Fin 24
private def tab (z : Ix) := g0^z.1.val*rep z.2
private lemma tabMem (i : Ix) : tab i∈H := H.mul_mem (H.pow_mem (Subgroup.subset_closure
    (show g0∈Set.range gs from ⟨0,rfl⟩)) _) (wordMem _)
private def next : Fin 24 → Fin 4→Ix :=
  ![![(1, 0), (0, 1), (0, 2), (0, 3)],
    ![(1, 1), (0, 4), (0, 5), (0, 6)],
    ![(1, 2), (0, 7), (6, 0), (0, 8)],
    ![(1, 3), (0, 9), (0, 8), (1, 2)],
    ![(1, 4), (0, 10), (0, 11), (0, 12)],
    ![(1, 5), (5, 2), (6, 1), (0, 13)],
    ![(1, 6), (0, 14), (0, 13), (1, 5)],
    ![(1, 7), (6, 11), (7, 10), (0, 15)],
    ![(1, 8), (0, 16), (6, 3), (7, 0)],
    ![(1, 9), (0, 17), (0, 18), (4, 14)],
    ![(1, 10), (4, 0), (11, 7), (0, 19)],
    ![(1, 11), (5, 5), (6, 4), (6, 17)],
    ![(1, 12), (5, 18), (6, 17), (1, 11)],
    ![(1, 13), (0, 20), (6, 6), (7, 1)],
    ![(1, 14), (5, 15), (0, 21), (9, 18)],
    ![(1, 15), (0, 22), (7, 19), (8, 10)],
    ![(1, 16), (6, 12), (0, 23), (4, 22)],
    ![(1, 17), (5, 23), (0, 12), (1, 4)],
    ![(1, 18), (5, 8), (6, 9), (4, 21)],
    ![(1, 19), (5, 21), (11, 15), (0, 7)],
    ![(1, 20), (6, 19), (0, 22), (9, 16)],
    ![(1, 21), (5, 13), (6, 14), (3, 9)],
    ![(1, 22), (11, 6), (6, 20), (9, 23)],
    ![(1, 23), (11, 3), (6, 16), (10, 20)]]
private lemma g0pow (n : ℕ) : g0^(n%12)=g0^n := by
  have h := congrArg (fun v : ℕ => g0^v) (Nat.mod_add_div n 12)
  simpa only [pow_add,pow_mul,show g0^12=1 from by decide +kernel,one_pow,mul_one] using h
private lemma normal : (H:Set GroupAt)=Set.range tab := by
  ext g; constructor
  · intro h
    have c : g∈Submonoid.closure (Set.range gs) := Subgroup.closure_toSubmonoid_of_finite
      (s:=Set.range gs) ▸ h
    clear h; induction c using Submonoid.closure_induction_right with
    | one => exact ⟨(0,0),by decide +kernel⟩
    | mul_right x _ y hy ih =>
      obtain ⟨j,rfl⟩ := hy; obtain ⟨⟨e,i⟩,rfl⟩ := ih
      have rule := (by decide +kernel : ∀ (i : Fin 24) (j : Fin 4),rep i*gs j=tab (next i j)) i j
      refine ⟨(e+(next i j).1,(next i j).2),?_⟩
      change g0^((e.val+(next i j).1.val)%12)*rep _=(g0^e.val*rep i)*gs j
      rw [g0pow,pow_add,mul_assoc,mul_assoc,rule]; rfl
  · rintro ⟨i,rfl⟩; exact tabMem i
private def tag (v : Mat) : Mat := let r := if v 0 0≠0 then v 0 0 else v 0 1; r⁻¹ • v
private lemma inj : Function.Injective tab := by
  intro u v h
  have norm := congrArg (fun g : GroupAt => tag g.val) h
  have rule := (by decide +kernel : ∀ u : Ix,tag (tab u).val=tag (rep u.2).val)
  rw [rule,rule] at norm
  have ident : Function.Injective (fun i => tag (rep i).val) := by decide +kernel
  have snd := ident norm; obtain ⟨a,i⟩ := u; obtain ⟨b,j⟩ := v; change i=j at snd; subst j
  change g0^a.val*rep i=g0^b.val*rep i at h
  obtain rfl := (by decide +kernel : Function.Injective (fun i : Fin 12 => g0^i.val))
    (mul_right_cancel h); rfl
private noncomputable def equiv : Ix ≃ H := Equiv.ofBijective (fun i => ⟨tab i,tabMem i⟩) ⟨
  fun _ _ e => inj (congrArg Subtype.val e),by
    intro g; have m : g.val∈(H:Set GroupAt) := g.prop; rw [normal] at m; obtain ⟨i,e⟩ := m
    exact ⟨i,Subtype.ext e⟩⟩
private lemma elem (i : Ix) : (equiv i).val=tab i := rfl
private lemma size : Nat.card H=288 := by
  rw [←Nat.card_congr equiv,Nat.card_prod,Nat.card_fin,Nat.card_fin]
private lemma idx : H.index=91 := by
  have e := H.index_mul_card; rw [size] at e
  have c : Nat.card GroupAt=26208 := by
    rw [Matrix.card_GL_field (𝔽:=F) 2,ZMod.card,Fin.prod_univ_two]; decide
  rw [c] at e; exact Nat.eq_of_mul_eq_mul_right (by decide) e
private def action : Fin 24 → Fin 4→Fin 4 :=
  ![![0, 1, 2, 3],
    ![1, 2, 3, 0],
    ![1, 0, 3, 2],
    ![3, 2, 0, 1],
    ![2, 3, 0, 1],
    ![2, 1, 0, 3],
    ![0, 3, 1, 2],
    ![0, 3, 2, 1],
    ![2, 3, 1, 0],
    ![2, 0, 1, 3],
    ![3, 0, 1, 2],
    ![3, 2, 1, 0],
    ![1, 0, 2, 3],
    ![3, 0, 2, 1],
    ![3, 1, 2, 0],
    ![1, 2, 0, 3],
    ![3, 1, 0, 2],
    ![0, 1, 3, 2],
    ![0, 2, 3, 1],
    ![2, 1, 3, 0],
    ![0, 2, 1, 3],
    ![1, 3, 0, 2],
    ![2, 0, 3, 1],
    ![1, 3, 2, 0]]
private def back : Fin 24 → Fin 4→Fin 4 :=
  ![![0, 1, 2, 3],
    ![3, 0, 1, 2],
    ![1, 0, 3, 2],
    ![2, 3, 1, 0],
    ![2, 3, 0, 1],
    ![2, 1, 0, 3],
    ![0, 2, 3, 1],
    ![0, 3, 2, 1],
    ![3, 2, 0, 1],
    ![1, 2, 0, 3],
    ![1, 2, 3, 0],
    ![3, 2, 1, 0],
    ![1, 0, 2, 3],
    ![1, 3, 2, 0],
    ![3, 1, 2, 0],
    ![2, 0, 1, 3],
    ![2, 1, 3, 0],
    ![0, 1, 3, 2],
    ![0, 3, 1, 2],
    ![3, 1, 0, 2],
    ![0, 2, 1, 3],
    ![2, 0, 3, 1],
    ![1, 3, 0, 2],
    ![3, 0, 2, 1]]
private def small (i : Fin 24) : Equiv.Perm (Fin 4) where
  toFun := action i
  invFun := back i
  left_inv := (by decide +kernel : ∀ i j,back i (action i j)=j) i
  right_inv := (by decide +kernel : ∀ i j,action i (back i j)=j) i
/-- Slopes in the projective torsion line, with 13 standing for the vertical direction. -/
public def repLine (i : Fin 14) : Vec := if i.val=13 then ![0,1] else ![1,i.val]
private def which (v : Vec) : Fin 14 :=
  if v 0=0 then 13 else ⟨(v 1/v 0).val,by have z := ZMod.val_lt (v 1/v 0); omega⟩
private def line (M : Mat) (i : Fin 14) := which (M.mulVec (repLine i))
private lemma normRep (v : Vec) (h : v ≠ 0) : ∃ c : F, c ≠ 0 ∧ v = c • repLine (which v) :=
  (by decide +kernel : ∀ x : Vec,x≠0 → ∃ c : F,c≠0 ∧ x=c • repLine (which x)) v h
private lemma scale (c : F) (h : c ≠ 0) (v : Vec) : which (c • v) = which v :=
  (by decide +kernel : ∀ a : F,a≠0 → ∀ v : Vec,which (a • v)=which v) c h v
private lemma nonzero (M : GroupAt) {v : Vec} (h : v ≠ 0) : M.val.mulVec v ≠ 0 := by
  intro z; apply h; have e := congrArg ((M⁻¹).val.mulVec) z
  simpa only [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec,Matrix.mulVec_zero] using e
private lemma comp (A B : GroupAt) (i : Fin 14) : line (A*B).val i=line A.val (line B.val i) := by
  have nz : repLine i≠0 := (by decide +kernel : ∀ j : Fin 14,repLine j≠0) i
  obtain ⟨c,nc,hc⟩ := normRep _ (nonzero B nz)
  change which ((A.val*B.val).mulVec (repLine i))=_
  rw [←Matrix.mulVec_mulVec,hc,Matrix.mulVec_smul,scale c nc]
  rfl
private lemma idLine (i : Fin 14) : line (1:Mat) i=i := (by decide +kernel : ∀ j : Fin 14,line
    (1:Mat) j=j) i
/-- The permutation of the fourteen one-dimensional subspaces induced by a matrix. -/
public def perm : GroupAt →* Equiv.Perm (Fin 14) where
  toFun A := {toFun := line A.val, invFun := line (A⁻¹).val,
              left_inv := fun i => by rw [←comp,inv_mul_cancel]; exact idLine i,
              right_inv := fun i => by rw [←comp,mul_inv_cancel]; exact idLine i}
  map_one' := Equiv.ext idLine
  map_mul' A B := Equiv.ext (comp A B)
private def big (i : Fin 24) := perm (rep i)
/-- The projective permutation image of the classified linear group. -/
public def Proj := H.map perm
private lemma bigMem (i : Fin 24) : big i∈Proj := ⟨rep i,wordMem _,rfl⟩
private lemma scalar (i : Ix) : perm (tab i)=big i.2 :=
  (by decide +kernel : ∀ i : Ix,perm (tab i)=big i.2) i
private lemma cover (g : Proj) : ∃ i,big i=g.val := by
  obtain ⟨a,ha,h⟩ := g.prop; change a∈(H:Set GroupAt) at ha; rw [normal] at ha
  obtain ⟨i,rfl⟩ := ha; exact ⟨i.2,(scalar i).symm.trans h⟩
private lemma distinct : Function.Injective big := by decide +kernel
private noncomputable def eb : Fin 24 ≃ Proj := Equiv.ofBijective (fun i => ⟨big i,bigMem i⟩) ⟨
  fun _ _ e => distinct (congrArg Subtype.val e),by intro g; obtain ⟨i,h⟩ := cover g; exact
    ⟨i,Subtype.ext h⟩⟩
private lemma es : Function.Bijective small := by
  have ij : Function.Injective small := by decide +kernel
  exact ⟨ij,(Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq
    (by rw [Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]; decide))).mp ij⟩
private def prodAt : Fin 24 → Fin 24→Fin 24 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
    ![1, 4, 5, 6, 10, 11, 12, 2, 13, 14, 0, 7, 19, 17, 18, 8, 20, 15, 21, 3, 23, 9, 16, 22],
    ![2, 7, 0, 8, 11, 10, 15, 1, 3, 16, 5, 4, 17, 19, 22, 6, 9, 12, 23, 13, 21, 20, 14, 18],
    ![3, 9, 8, 2, 17, 18, 14, 16, 0, 7, 23, 12, 4, 21, 15, 22, 1, 11, 10, 20, 13, 19, 6, 5],
    ![4, 10, 11, 12, 0, 7, 19, 5, 17, 18, 1, 2, 3, 15, 21, 13, 23, 8, 9, 6, 22, 14, 20, 16],
    ![5, 2, 1, 13, 7, 0, 8, 4, 6, 20, 11, 10, 15, 3, 16, 12, 14, 19, 22, 17, 9, 23, 18, 21],
    ![6, 14, 13, 5, 15, 21, 18, 20, 1, 2, 22, 19, 10, 9, 8, 16, 4, 7, 0, 23, 17, 3, 12, 11],
    ![7, 11, 10, 15, 5, 4, 17, 0, 19, 22, 2, 1, 13, 12, 23, 3, 21, 6, 20, 8, 18, 16, 9, 14],
    ![8, 16, 3, 0, 12, 23, 22, 9, 2, 1, 18, 17, 11, 20, 6, 14, 7, 4, 5, 21, 19, 13, 15, 10],
    ![9, 17, 18, 14, 23, 12, 4, 8, 21, 15, 3, 16, 20, 11, 10, 0, 13, 22, 19, 2, 5, 7, 1, 6],
    ![10, 0, 7, 19, 1, 2, 3, 11, 15, 21, 4, 5, 6, 8, 9, 17, 22, 13, 14, 12, 16, 18, 23, 20],
    ![11, 5, 4, 17, 2, 1, 13, 10, 12, 23, 7, 0, 8, 6, 20, 19, 18, 3, 16, 15, 14, 22, 21, 9],
    ![12, 18, 17, 11, 8, 9, 21, 23, 4, 5, 16, 3, 0, 14, 13, 20, 10, 2, 1, 22, 15, 6, 19, 7],
    ![13, 20, 6, 1, 19, 22, 16, 14, 5, 4, 21, 15, 7, 23, 12, 18, 2, 10, 11, 9, 3, 17, 8, 0],
    ![14, 15, 21, 18, 22, 19, 10, 13, 9, 8, 6, 20, 23, 7, 0, 1, 17, 16, 3, 5, 11, 2, 4, 12],
    ![15, 22, 19, 10, 6, 20, 23, 21, 7, 0, 14, 13, 5, 16, 3, 9, 11, 1, 2, 18, 12, 8, 17, 4],
    ![16, 12, 23, 22, 18, 17, 11, 3, 20, 6, 8, 9, 21, 4, 5, 2, 19, 14, 13, 0, 10, 1, 7, 15],
    ![17, 23, 12, 4, 3, 16, 20, 18, 11, 10, 9, 8, 2, 22, 19, 21, 5, 0, 7, 14, 6, 15, 13, 1],
    ![18, 8, 9, 21, 16, 3, 0, 17, 14, 13, 12, 23, 22, 2, 1, 4, 15, 20, 6, 11, 7, 5, 10, 19],
    ![19, 21, 15, 7, 13, 14, 9, 22, 10, 11, 20, 6, 1, 18, 17, 23, 0, 5, 4, 16, 8, 12, 3, 2],
    ![20, 19, 22, 16, 21, 15, 7, 6, 23, 12, 13, 14, 9, 10, 11, 5, 3, 18, 17, 1, 0, 4, 2, 8],
    ![21, 13, 14, 9, 20, 6, 1, 15, 18, 17, 19, 22, 16, 5, 4, 10, 8, 23, 12, 7, 2, 11, 0, 3],
    ![22, 6, 20, 23, 14, 13, 5, 19, 16, 3, 15, 21, 18, 1, 2, 7, 12, 9, 8, 10, 4, 0, 11, 17],
    ![23, 3, 16, 20, 9, 8, 2, 12, 22, 19, 17, 18, 14, 0, 7, 11, 6, 21, 15, 4, 1, 10, 5, 13]]
private noncomputable def iso : Proj ≃* Equiv.Perm (Fin 4) where
  toEquiv := eb.symm.trans (Equiv.ofBijective small es)
  map_mul' x y := by
    obtain ⟨i,rfl⟩ := eb.surjective x; obtain ⟨j,rfl⟩ := eb.surjective y
    have h : eb i*eb j=eb (prodAt i j) := Subtype.ext ((by decide +kernel : ∀ i j,
      big i*big j=big (prodAt i j)) i j)
    change small (eb.symm (eb i*eb j))=_; rw [h,eb.symm_apply_apply]
    change _=small (eb.symm (eb i))*small (eb.symm (eb j))
    rw [eb.symm_apply_apply,eb.symm_apply_apply]
    exact (by decide +kernel : ∀ i j,small (prodAt i j)=small i*small j) i j
/-- Cyclic subgroups accessible from the given line in the chosen torsion basis. -/
public def lineOrbit (i : Fin 14) := Set.range (fun g : Proj => g.val i)
/-- The linear orbit of `v`, computed in the linear rather than the projective image. It is used
below with nonzero representatives. -/
public def pointOrbit (v : Vec) := Set.range (fun g : H => g.val.val.mulVec v)
private lemma imageFin {T I U : Type*} [Fintype I] [DecidableEq U] (e : I ≃ T) (f : T → U)
    (g : I → U) (h : ∀ i, f (e i) = g i) : Set.range f = (Finset.univ.image g:Set U) := by
  ext z; simp only [Set.mem_range,Finset.mem_coe,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨t,rfl⟩; obtain ⟨i,rfl⟩ := e.surjective t; exact ⟨i,(h i).symm⟩
  · rintro ⟨i,rfl⟩; exact ⟨e i,h i⟩
private def lines (j : Fin 14) := Finset.univ.image (fun i => big i j)
private def pts (v : Vec) := Finset.univ.image (fun i => (tab i).val.mulVec v)
private lemma eqL (j : Fin 14) : lineOrbit j=(lines j:Set _) := imageFin eb _ _ (fun _ => rfl)
private lemma eqP (v : Vec) : pointOrbit v=(pts v:Set _) := imageFin equiv _ _ (fun _ => rfl)
/-- The two orbits on lines and the two orbits on nonzero vectors. -/
public def OrbitData := (∀ i, i ∈ lineOrbit 0 ∨ i ∈ lineOrbit 2) ∧ (lineOrbit 0).ncard = 6 ∧
    (lineOrbit 2).ncard = 8 ∧
  (∀ v : Vec,v≠0 ↔ v∈pointOrbit ![0,1] ∨ v∈pointOrbit ![1,2]) ∧ (pointOrbit ![0,1]).ncard=72 ∧
    (pointOrbit ![1,2]).ncard=96
private lemma orbitData : OrbitData := by
  unfold OrbitData; simp only [eqL,eqP,Set.ncard_coe_finset,Finset.mem_coe]; decide +kernel
/-- The exceptional modular plane quartic. -/
public def quart (x y z : ℤ) :=
    4*x^3*y-3*x^2*y^2+3*x*y^3-x^3*z+16*x^2*y*z-11*x*y^2*z+5*y^3*z
      +3*x^2*z^2+9*x*y*z^2+y^2*z^2+x*z^3+2*y*z^3
/-- Primitive coordinates with the first nonzero coordinate positive. -/
public def canonical (x y z : ℤ) := Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs)=1 ∧
  (0<x ∨ (x=0 ∧ 0<y) ∨ (x=0 ∧ y=0 ∧ 0<z))
/-- The four normalized projective triples in the bounded census. -/
public def four (x y z : ℤ) := (x=0 ∧ y=0 ∧ z=1) ∨ (x=0 ∧ y=1 ∧ z=0) ∨ (x=1 ∧ y=0 ∧ z=0) ∨
    (x=1 ∧ y=3 ∧ z= -2)
private lemma census (x y z : ℤ) (hx : x.natAbs ≤ 12) (hy : y.natAbs ≤ 12) (hz : z.natAbs ≤ 12)
    (can : canonical x y z) : quart x y z=0 ↔ four x y z := by
  let idx (a : ℤ) (h : a.natAbs≤12) : Fin 25 := ⟨(a+12).toNat,by omega⟩
  have small := (by unfold canonical four; decide +kernel : ∀ a b c : Fin 25,
    let x := (a.val:ℤ)-12; let y := (b.val:ℤ)-12; let z := (c.val:ℤ)-12
    canonical x y z → (quart x y z=0 ↔ four x y z)) (idx x hx) (idx y hy) (idx z hz)
  dsimp only at small; have k (a : ℤ) (h : a.natAbs≤12) : ((idx a h).val:ℤ)-12=a := by
    dsimp [idx]; omega
  rw [k x hx,k y hy,k z hz] at small; exact small can
/-- The elliptic specialization with the first exceptional j-invariant of level thirteen. -/
public def jStar : ℚ := 2^4*5*13^4*17^3/3^13
@[expose] public def E : WeierstrassCurve ℚ := let k := jStar/(jStar-1728); ⟨0,0,0,-3*k,-2*k⟩
private def period (i : Fin 24) : ℕ := if small i=1 then 1 else if small i^2=1 then 2 else if
    small i^3=1 then 3 else 4
private lemma smallOrder (i : Fin 24) : orderOf (small i)=period i := by
  have h := (by decide +kernel : ∀ i : Fin 24,0<period i ∧ period i≤4 ∧ small i^(period i)=1 ∧
    ∀ j : Fin 4,j.val<period i → 0<j.val → small i^j.val≠1) i
  apply (orderOf_eq_iff h.1).mpr; exact ⟨h.2.2.1,fun n hn pos => h.2.2.2 ⟨n,by omega⟩ hn pos⟩
private lemma profile (k : ℕ) : Nat.card {g : Proj // orderOf g=k}=(Finset.univ.filter
    (fun i : Fin 24 => period i=k)).card := by
  have h (i : Fin 24) : iso (eb i)=small i := by
    change small (eb.symm (eb i))=small i; rw [eb.symm_apply_apply]
  let e := eb.subtypeEquiv (p:=fun i => period i=k) (q:=fun g => orderOf g=k) (fun i => by
      rw [←iso.orderOf_eq (eb i),h,smallOrder])
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype]
private lemma permOrders : ∀ k∈([1,2,3,4]:List ℕ),Nat.card {g : Proj // orderOf g=k}=(![1,9,8,
    6] : Fin 4→ℕ) ⟨(k-1)%4,by omega⟩ := by
  intro k h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> rw [profile] <;> decide +kernel
end OctahedralThirteen
open OctahedralThirteen

/-- **Six and eight torsion lines on the octahedral curve of level thirteen.**
For j₀=2⁴·5·13⁴·17³/3¹³ and k=j₀/(j₀−1728), let E: y²=x³−3kx−2k. The classification
identifies its mod-thirteen image with the subgroup generated by
$\begin{pmatrix}2&0\\0&2\end{pmatrix}$, $\begin{pmatrix}2&0\\0&3\end{pmatrix}$,
$\begin{pmatrix}0&1\\-1&0\end{pmatrix}$ and $\begin{pmatrix}1&1\\-1&1\end{pmatrix}$.
Its order is 288 and index 91. Dividing by the 12 scalars gives S₄, with 1,9,8,6
elements of orders 1,2,3,4. The fourteen lines have orbit sizes 6 and 8, hence six is
the least degree over ℚ of a field over which a cyclic subgroup of order 13 of E is defined
as a subgroup. This does not make its points rational over that field, and it concerns only
isogenies with cyclic kernel of order 13. The nonzero vectors have orbit sizes 72 and 96.

The modular quartic is 4x³y−3x²y²+3xy³−x³z+16x²yz−11xy²z+5y³z+3x²z²+9xyz²+y²z²+xz³+2yz³=0.
Only (0:0:1), (0:1:0), (1:0:0), (1:3:−2) occur in primitive normalized coordinates of
height max(|x|,|y|,|z|) at most 12. This is an exhaustive bounded calculation, not a claim
that there are no other rational points.

Source: D. Zywina, *On the possible images of the mod ℓ representations associated to elliptic
curves over ℚ*, [Theorem 1.8(iv), pp. 7–9](https://arxiv.org/pdf/1508.07660#page=8), gives
the image identification and the exceptional modular curve. The action and bounded census
are computed from the generators and quartic. -/
public theorem six_and_eight_torsion_lines_on_the_octahedral_curve_of_level_thirteen
    (e : torsionPts E 13 ≃ₗ[F] Vec) (r : Field.absoluteGaloisGroup ℚ →* GroupAt)
    (_coords : ∀ σ v, e (galLinearMap E 13 σ v) = (r σ).val.mulVec (e v)) (image : r.range = H) :
    Nat.card r.range=288 ∧ r.range.index=91 ∧ Nonempty (Proj ≃* Equiv.Perm (Fin 4)) ∧ OrbitData ∧
    (∀ k∈([1,2,3,4]:List ℕ),Nat.card {g : Proj // orderOf g=k}=(![1,9,8,6] : Fin 4→ℕ)
      ⟨(k-1)%4,by omega⟩) ∧
    (∀ x y z : ℤ,x.natAbs≤12 → y.natAbs≤12 → z.natAbs≤12 → canonical x y z →
      (quart x y z=0 ↔ four x y z)) ∧ E.c₄^3/E.Δ=jStar := by
  rw [image]; exact ⟨size,idx,⟨iso⟩,orbitData,permOrders,census,by decide +kernel⟩
end MetaMathlibExt
