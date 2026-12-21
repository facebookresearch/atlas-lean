/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.MobiusSeam.Gluing
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# The band is the simplicial coequalizer of two edges of a triangle
-/

public noncomputable section
open CategoryTheory Limits SimplexCategory Opposite
open scoped Simplicial
namespace MobiusSeam

abbrev front : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ 2
abbrev back : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ 0
abbrev chart (b : Bool) : (Δ[2] : SSet.{0}) ⟶ K (oneBand b) :=
  SSet.yonedaEquiv.symm (cell (oneBand b) 2 (just b))

private lemma eqBand (b : Bool) : pieces (oneBand b) = bandSub b := by
  apply le_antisymm
  · intro n x hx; obtain h | ⟨i,h⟩ := (mem_pieces _ _).mp hx
    · exact seam_le b _ h
    · simpa only [Subtype.ext (a2 := just b) i.property] using h
  · intro n x h; exact (mem_pieces _ _).mpr (Or.inr ⟨just b,h⟩)

private lemma onto (b : Bool) (m : SimplexCategoryᵒᵖ) : Function.Surjective ((chart b).app m) := by
  rintro ⟨x,hx⟩; rw [eqBand] at hx
  obtain ⟨f,hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).mp hx
  exact ⟨SSet.stdSimplex.objEquiv.symm f,Subtype.ext hf⟩

lemma chart_fold (b : Bool) : front ≫ chart b = back ≫ chart b := by
  apply SSet.yonedaEquiv.injective; apply Subtype.ext
  exact (face_read b).2.2.trans (face_read b).1.symm

private def diff (b : Bool) (i j : Fin 3) : ZMod 4 :=
  if h : i ≤ j then Multiplicative.toAdd (show Label from (face b).map (homOfLE h)) else 0

private lemma offsets (b : Bool) (i j u v : Fin 3) (h : i ≤ j) (k : u ≤ v) :
    ((face b).map (homOfLE h) : Label) = (face b).map (homOfLE k) →
      j.val+u.val = v.val+i.val := by
  have check : ∀ (t : Bool) (a d e f : Fin 3), a ≤ d → e ≤ f →
      diff t a d = diff t e f → d.val+e.val = f.val+a.val := by decide +kernel
  intro he; apply check b i j u v h k; simpa only [diff, dite_eq_left h, dite_eq_left k] using
    congrArg (fun z : Label => (Multiplicative.toAdd z : ZMod 4)) he

private abbrev pre {n : SimplexCategory} (f : n ⟶ ⦋2⦌) : n ⟶ ⦋1⦌ := f ≫ σ 1

private lemma step {n : SimplexCategory} (f g : n ⟶ ⦋2⦌)
    (h : ∀ i, (g.toOrderHom i).val = (f.toOrderHom i).val + 1) :
    pre f ≫ δ 2 = f ∧ pre f ≫ δ 0 = g := by
  have sm (x y : Fin 3) (h : y.val = x.val+1) :
      (δ (2 : Fin 3)).toOrderHom ((σ 1).toOrderHom x) = x ∧
      (δ (0 : Fin 3)).toOrderHom ((σ 1).toOrderHom x) = y := by decide +revert +kernel
  constructor
  · ext i : 3; exact (sm _ _ (h i)).1
  · ext i : 3; exact (sm _ _ (h i)).2

private lemma shift_rule {n : SimplexCategory} {B : Type} (w : (n ⟶ ⦋2⦌) → B)
    (hw : ∀ t : n ⟶ ⦋1⦌, w (t ≫ δ 2) = w (t ≫ δ 0)) (f g : n ⟶ ⦋2⦌)
    (e : ∀ i, (f.toOrderHom i).val+(g.toOrderHom 0).val =
      (g.toOrderHom i).val+(f.toOrderHom 0).val) : w f = w g := by
  wlog h : (f.toOrderHom 0).val ≤ (g.toOrderHom 0).val generalizing f g
  · exact (this g f (fun i => by simpa [eq_comm] using e i) (by omega)).symm
  by_cases same : f.toOrderHom 0 = g.toOrderHom 0
  · congr 1; ext i : 3; apply Fin.ext; have := e i; rw [same] at this; omega
  have oneStep (s t : n ⟶ ⦋2⦌) (hs : ∀ i, (t.toOrderHom i).val = (s.toOrderHom i).val + 1) :
      w s = w t := by
    obtain ⟨h₁,h₂⟩ := step s t hs; exact h₁ ▸ h₂ ▸ hw (pre s)
  by_cases near : (g.toOrderHom 0).val = (f.toOrderHom 0).val+1
  · exact oneStep f g fun i => by have := e i; omega
  · let c := SimplexCategory.const n ⦋2⦌ 1
    have bounds (i) : (g.toOrderHom i).val < 3 := (g.toOrderHom i).isLt
    have := bounds 0
    have span : (g.toOrderHom 0).val = (f.toOrderHom 0).val+2 := by omega
    have s (i) := e i
    exact (oneStep f c fun i => by change 1 = _+1; have := s i; have := bounds i; omega).trans
      (oneStep c g fun i => by change _ = 1+1; have := s i; have := bounds i; omega)

private lemma compatible (b : Bool) (C : Cofork front back) {n : SimplexCategoryᵒᵖ}
    {x y : Δ[2].obj n} (h : (chart b).app n x = (chart b).app n y) : C.π.app n x = C.π.app n y := by
  let f := SSet.stdSimplex.objEquiv x; let g := SSet.stdSimplex.objEquiv y
  apply shift_rule (fun t => C.π.app n (SSet.stdSimplex.objEquiv.symm t)) _ f g
  · intro i
    have H := congrArg (fun z : K (oneBand b) |>.obj n =>
      (z.val.map (homOfLE (Fin.zero_le i)) : Label)) h
    exact offsets b _ _ _ _ (f.toOrderHom.monotone (Fin.zero_le i))
      (g.toOrderHom.monotone (Fin.zero_le i)) H
  · intro t; exact ConcreteCategory.congr_hom (congrArg (fun p => NatTrans.app p n) C.condition)
      (SSet.stdSimplex.objEquiv.symm t)

private def desc (b : Bool) (C : Cofork front back) : K (oneBand b) ⟶ C.pt where
  app n := ↾fun x => C.π.app n ((onto b n x).choose)
  naturality {a n} g := by
    apply ConcreteCategory.hom_ext; intro x
    let q := (onto b a x).choose; have hq : (chart b).app a q = x := (onto b a x).choose_spec
    let r := (onto b n ((K (oneBand b)).map g x)).choose
    have hr : (chart b).app n r = (K (oneBand b)).map g x := (onto b n _).choose_spec
    have h := ConcreteCategory.congr_hom ((chart b).naturality g) q
    change (chart b).app n (Δ[2].map g q) = (K (oneBand b)).map g ((chart b).app a q) at h
    rw [hq] at h
    change C.π.app n r = C.pt.map g (C.π.app a q)
    exact (compatible b C (x := r) (y := Δ[2].map g q) (hr.trans h.symm)).trans
      (ConcreteCategory.congr_hom (C.π.naturality g) q)

/-- **The single-band simplicial set is the folded triangle quotient.** A map from the
band to any simplicial set is determined by one triangle whose initial and final edges
agree. Equivalently the characteristic triangle is the coequalizer of the two short-edge
inclusions; this accounts for the identifications in every simplicial degree.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed pp. 150–151, for the Möbius bands.
The simplicial quotient presentation is derived here. -/
def chartColimit (b : Bool) : IsColimit (Cofork.ofπ (chart b) (chart_fold b)) :=
  Cofork.IsColimit.mk _ (desc b) (fun C => by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
    exact compatible b C (onto b n _).choose_spec) (fun C f hf => by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
    let q := (onto b n x).choose; have he := ConcreteCategory.congr_hom
      (congrArg (fun p => NatTrans.app p n) hf) q
    change f.app n ((chart b).app n q) = C.π.app n q at he
    have hq : (chart b).app n q = x := (onto b n x).choose_spec
    rw [hq] at he; exact he)

end MobiusSeam
