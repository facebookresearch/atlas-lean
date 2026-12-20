/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.Bockstein
import MathlibExt.AlgebraicTopology.SingularCohomology.Relative
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic

open CategoryTheory Limits HomologicalComplex Opposite AlgebraicTopology CohomologyBockstein
open scoped ZeroObject

noncomputable section

private abbrev Z := AddCommGrpCat.of ℤ
private abbrev M (m : ℕ) := AddCommGrpCat.of (ZMod m)
private abbrev H := homCochainComplexHomologyFunctor AddCommGrpCat.{0}

-- The elementary Moore chain complex Z --d--> Z in degrees one and zero.
private abbrev two (d : ℕ) : ChainComplex AddCommGrpCat.{0} ℕ :=
  ChainComplex.mk Z Z (0 : AddCommGrpCat) (d • 𝟙 Z) 0 (by simp) (fun _ ↦ ⟨0, 0, by simp⟩)

private instance projectiveZ : Projective Z := by
  change Projective ((forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (ModuleCat.of ℤ ℤ))
  infer_instance

private instance projectiveTwo (d n : ℕ) : Projective ((two d).X n) := by
  rcases n with _ | _ | _ | n
  · exact projectiveZ
  · exact projectiveZ
  · exact (isZero_zero AddCommGrpCat).projective
  · exact ((isZero_zero AddCommGrpCat).of_iso (ChainComplex.mkXIso _ _ _ _ _ _ _ n)).projective

private abbrev co (d : ℕ) := (homCochainComplexFunctor AddCommGrpCat.{0} Z).obj (op (two d))
private abbrev kHom (d : ℕ) := (co d).sc' 0 1 2

private lemma differential (d : ℕ) (f : Z ⟶ Z) : (kHom d).f.hom f = (d • 𝟙 Z) ≫ f := by
  change (two d).d 1 0 ≫ f = _
  rw [ChainComplex.mk_d_1_0]
  rfl

private lemma eval_one (f : ℤ →+ ℤ) (z : ℤ) : f z = z • f 1 := by
  simpa using f.map_zsmul z (1 : ℤ)

-- Read a degree-one integral cocycle at the generator and reduce modulo d. Its kernel is
-- precisely the actual incoming coboundaries, rather than a stipulated presentation of H¹.
private def actualH1 (d : ℕ) : (H (two d) 1).obj Z ≃+ ZMod d := by
  let S := kHom d
  let Q := S.g.hom.ker
  let read : Q →+ ZMod d := AddMonoidHom.mk' (fun z ↦ ((z.val.hom (1 : ℤ) : ℤ) : ZMod d)) (by
    intro a b
    change ((a.val.hom (1 : ℤ) + b.val.hom (1 : ℤ) : ℤ) : ZMod d) = _
    rw [Int.cast_add])
  have mk (e : Z ⟶ Z) : e ∈ Q := by
    change (two d).d 2 1 ≫ e = 0
    rw [ChainComplex.mk_d_2_1]
    exact zero_comp
  let scale (t : ℤ) := t • 𝟙 Z
  have hs (t : ℤ) : (scale t).hom 1 = t := by change t • (1 : ℤ) = t; simp
  have surj : Function.Surjective read := by
    intro y
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨⟨scale t, mk _⟩, congrArg (Int.cast : ℤ → ZMod d) (hs t)⟩
  have ker : read.ker = S.abToCycles.range := by
    ext x
    constructor
    · intro hx
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (x.val.hom (1 : ℤ)) d).mp
        (show ((x.val.hom (1 : ℤ) : ℤ) : ZMod d) = 0 from hx)
      obtain ⟨a, ha⟩ := hz
      refine ⟨scale a, Subtype.ext ?_⟩
      change (kHom d).f.hom (scale a) = x.val
      rw [differential]
      apply ConcreteCategory.hom_ext
      intro z
      let g : ℤ →+ ℤ := (x.val : Z ⟶ Z).hom
      change a * ((d : ℤ) * z) = g z
      change g 1 = (d : ℤ) * a at ha
      rw [eval_one g z, ha]
      change _ = z * (d * a)
      ring
    · rintro ⟨f, rfl⟩
      let g : Z ⟶ Z := f
      let ev (c : Z ⟶ Z) : ZMod d := (c.hom 1 : ℤ)
      change ev ((kHom d).f.hom g) = 0
      refine (congrArg ev (differential d g)).trans ?_
      change ((g.hom (d • (1 : ℤ)) : ℤ) : ZMod d) = 0
      rw [map_nsmul]
      simp
  let e := (co d).homologyIsoSc' 0 1 2 (by simp) (by simp)
  exact (e ≪≫ S.abHomologyIso).addCommGroupIsoToAddEquiv.trans
    ((QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective read surj))

private abbrev red (d : ℕ) :=
  ((H (two d) 1).map (AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2)))).hom
private abbrev liftMap (d : ℕ) :=
  ((H (two d) 0).map (AddCommGrpCat.ofHom
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom)).hom

-- Multiplication by two and multiplication by four behave differently: for the former the
-- mod-two Bockstein has a nonzero value and not all classes lift modulo four.
example : ∃ x : (H (two 2) 0).obj (M 2), (beta (two 2) 2 0).hom x ≠ 0 ∧ x ∉ (liftMap 2).range := by
  let e := actualH1 2
  let z := e.symm 1
  have hz : 2 • z = 0 := by
    apply e.injective
    rw [map_nsmul, map_zero]
    exact ZModModule.char_nsmul_eq_zero 2 _
  have hn : z ≠ 0 := by intro h; have := congrArg e h; simp [z] at this
  have hno (v : (H (two 2) 1).obj Z) : addOrderOf v ≠ 2 ^ 2 := by
    have hd := addOrderOf_dvd_natCard (e v)
    rw [e.addOrderOf_eq, Nat.card_zmod] at hd
    intro hh
    rw [hh] at hd
    exact (by decide : ¬4 ∣ 2) hd
  have hinj := (reduction_injOn_primary_iff (two 2) 2 1).mpr hno
  have nz : red 2 z ≠ 0 := fun h ↦ hn (hinj ⟨1, by simpa using hz⟩
    (AddCommGroup.primaryComponent _ 2).zero_mem (h.trans (map_zero _).symm))
  have im := (reduction_ker_and_beta_range (two 2) 2 0).2
  have hm : red 2 z ∈ (beta (two 2) 2 0).hom.range := by rw [im]; exact ⟨z, hz, rfl⟩
  obtain ⟨x, hx⟩ := hm
  refine ⟨x, hx ▸ nz, fun hl ↦ ?_⟩
  have hk : x ∈ (beta (two 2) 2 0).hom.ker := (ker_beta (two 2) 2 0).symm ▸ hl
  exact nz (hx.symm.trans hk)

-- For the four-relation all classes lift: every integral class killed by two is twice a class,
-- hence reduces to zero. The integral class of coordinate one has order four.
example : (∃ z : (H (two 4) 1).obj Z, addOrderOf z = 4) ∧ Function.Surjective (liftMap 4) := by
  let e := actualH1 4
  refine ⟨⟨e.symm 1, (e.symm.addOrderOf_eq _).trans (ZMod.addOrderOf_one 4)⟩, fun x ↦ ?_⟩
  apply (SetLike.ext_iff.mp (ker_beta (two 4) 2 0) x).mp
  obtain ⟨hk, hi⟩ := reduction_ker_and_beta_range (two 4) 2 0
  let y := (beta (two 4) 2 0).hom x
  have hy : y ∈ (beta (two 4) 2 0).hom.range := ⟨x, rfl⟩
  obtain ⟨z, hz, he⟩ := (SetLike.ext_iff.mp hi y).mp hy
  have hz' : 2 • e z = 0 := (map_nsmul e _ _).symm.trans ((congrArg e hz).trans e.map_zero)
  have all (a : ZMod 4) : 2 • a = 0 → ∃ b, 2 • b = a := by revert a; decide
  obtain ⟨b, hb⟩ := all (e z) hz'
  have hz0 : z ∈ (red 4).ker := by
    rw [hk]
    refine ⟨e.symm b, e.injective ?_⟩
    change e (2 • e.symm b) = e z
    rw [map_nsmul, e.apply_symm_apply]
    exact hb
  change y = 0
  exact he.symm.trans hz0

private abbrev sing (G : AddCommGrpCat.{0}) (n : ℕ) := singularIntegralChainFunctor.{0}.op ⋙
  homCochainComplexFunctor AddCommGrpCat.{0} G ⋙ homologyFunctor AddCommGrpCat.{0} (.up ℕ) n

-- The singular operation has the usual absolute cohomology groups, also accessible from
-- the existing relative cohomology API by taking the marked subspace to be empty.
example (G : AddCommGrpCat.{0}) (n : ℕ) (X : TopCat.{0}) :
    (relativeSingularCohomologyFunctor G n).obj (op (TopPair.ofTopCat X)) ≅
      (sing G n).obj (op X) := by
  have : IsEmpty (TopPair.ofTopCat X).snd := inferInstanceAs (IsEmpty PEmpty)
  exact relativeSingularCohomologyEmptyIso G n (TopPair.ofTopCat X)

-- Pulling a class back along a retraction cannot remove a nonzero Bockstein obstruction.
example {X Y : TopCat.{0}} (i : X ⟶ Y) (r : Y ⟶ X) (hr : i ≫ r = 𝟙 X) (m n : ℕ) [NeZero m]
    (x : (sing (M m) n).obj (op X)) (hx : ((singularBeta m n).app (op X)).hom x ≠ 0) :
    ((singularBeta m n).app (op Y)).hom (((sing (M m) n).map r.op).hom x) ≠ 0 := by
  intro h
  have square := ConcreteCategory.congr_hom ((singularBeta m n).naturality r.op) x
  let G := sing (M m) (n + 1)
  let z := ((singularBeta m n).app (op X)).hom x
  have hz : (G.map r.op).hom z = 0 := square.symm.trans h
  have split : G.map r.op ≫ G.map i.op = 𝟙 _ := by
    rw [← G.map_comp, ← op_comp, hr, op_id, G.map_id]
  have hz0 := ConcreteCategory.congr_hom split z
  change (G.map i.op).hom ((G.map r.op).hom z) = z at hz0
  exact hx (hz0.symm.trans (by rw [hz, map_zero]))

end
