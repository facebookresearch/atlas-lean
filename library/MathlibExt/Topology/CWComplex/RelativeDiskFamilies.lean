/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.CWComplex.ProductDiskBoundary
public import Mathlib.Topology.CWComplex.Abstract.Basic
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.Topology.CompactOpen
import Mathlib.Tactic

/-! # Extension of disk families over a relative CW complex

The private lifting-from-cells argument is adapted from ATLAS #32688,
`Topology/CWComplex/CellularExtension.lean`.
-/
noncomputable section
universe u
open TopCat Set Topology Function CategoryTheory Limits HomotopicalAlgebra

namespace DiskFamily

private instance t2D (n : ℕ) : T2Space (disk.{u} n) := inferInstanceAs (T2Space (ULift _))

private instance t2B (n : ℕ) : T2Space (diskBoundary.{u} n) := inferInstanceAs (T2Space (ULift _))

private abbrev Shell (r j : ℕ) :=
  {p : disk.{u} r × disk.{u} j // p.1 ∈ range (diskBoundaryInclusion.{u} r) ∨ p.2 ∈ range
    (diskBoundaryInclusion.{u} j)}

private abbrev Faces (r j : ℕ) :=
  (diskBoundary.{u} r × disk.{u} j) ⊕ (disk.{u} r × diskBoundary.{u} j)

private def joinFaces (r j : ℕ) : C(Faces.{u} r j, Shell.{u} r j) := by
  let l (p : diskBoundary.{u} r × disk.{u} j) : Shell r j :=
    ⟨(diskBoundaryInclusion.{u} r p.1, p.2), Or.inl ⟨_, rfl⟩⟩
  let h (p : disk.{u} r × diskBoundary.{u} j) : Shell r j :=
    ⟨(p.1, diskBoundaryInclusion.{u} j p.2), Or.inr ⟨_, rfl⟩⟩
  have cr := (diskBoundaryInclusion.{u} r).hom.continuous
  have cl : Continuous l := ((cr.comp continuous_fst).prodMk continuous_snd).subtype_mk _
  have cj := (diskBoundaryInclusion.{u} j).hom.continuous
  have ch : Continuous h := (continuous_fst.prodMk (cj.comp continuous_snd)).subtype_mk _
  exact ⟨Sum.elim l h, cl.sumElim ch⟩

private lemma glue {r j : ℕ} {Y : TopCat.{u}}
    (l : C(diskBoundary.{u} r × disk.{u} j, Y)) (s : C(disk.{u} r × diskBoundary.{u} j, Y))
    (agreement : ∀ x y, l (x, diskBoundaryInclusion.{u} j y) = s
      (diskBoundaryInclusion.{u} r x, y)) : ∃ f : C(Shell.{u} r j, Y),
      (∀ x y, f ⟨(diskBoundaryInclusion.{u} r x, y), Or.inl ⟨_, rfl⟩⟩ = l (x, y)) ∧
      ∀ x y, f ⟨(x, diskBoundaryInclusion.{u} j y), Or.inr ⟨_, rfl⟩⟩ = s (x, y) := by
  let q := joinFaces.{u} r j
  have onto : Surjective q := by
    rintro ⟨⟨x, y⟩, hx | hy⟩
    · obtain ⟨a, ha⟩ := hx; exact ⟨.inl (a, y), Subtype.ext (Prod.ext ha rfl)⟩
    · obtain ⟨b, hb⟩ := hy; exact ⟨.inr (x, b), Subtype.ext (Prod.ext rfl hb)⟩
  let hq := IsQuotientMap.of_surjective_continuous onto q.continuous
  let g : C(Faces r j, Y) := ⟨Sum.elim l s, l.continuous.sumElim s.continuous⟩
  -- A point on both faces has just the two representatives identified by the corner law.
  have kernel : FactorsThrough g q := by
    rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) eq <;> have e := congrArg Subtype.val eq
    · change (diskBoundaryInclusion.{u} r a, b) = (diskBoundaryInclusion.{u} r c, d) at e
      obtain rfl :=
        (TopCat.mono_iff_injective (diskBoundaryInclusion.{u} r)).mp inferInstance
        (congrArg Prod.fst e)
      obtain rfl := congrArg Prod.snd e; rfl
    · change (diskBoundaryInclusion.{u} r a, b) = (c, diskBoundaryInclusion.{u} j d) at e
      have e1 : diskBoundaryInclusion.{u} r a = c := congrArg Prod.fst e
      have e2 : b = diskBoundaryInclusion.{u} j d := congrArg Prod.snd e; subst c; subst b
      exact agreement a d
    · change (a, diskBoundaryInclusion.{u} j b) = (diskBoundaryInclusion.{u} r c, d) at e
      have e1 : a = diskBoundaryInclusion.{u} r c := congrArg Prod.fst e
      have e2 : diskBoundaryInclusion.{u} j b = d := congrArg Prod.snd e; subst a; subst d
      exact (agreement c b).symm
    · change (a, diskBoundaryInclusion.{u} j b) = (c, diskBoundaryInclusion.{u} j d) at e
      obtain rfl := congrArg Prod.fst e
      obtain rfl :=
        (TopCat.mono_iff_injective (diskBoundaryInclusion.{u} j)).mp inferInstance
        (congrArg Prod.snd e)
      rfl
  exact ⟨hq.lift g kernel, fun x y ↦ DFunLike.congr_fun (hq.lift_comp g kernel) (.inl (x, y)),
    fun x y ↦ DFunLike.congr_fun (hq.lift_comp g kernel) (.inr (x, y))⟩

private lemma rectangle {Y : TopCat.{u}} (r j : ℕ)
    (l : C(diskBoundary.{u} r × disk.{u} j, Y)) (s : C(disk.{u} r × diskBoundary.{u} j, Y))
    (agree : ∀ x y, l (x, diskBoundaryInclusion.{u} j y) = s (diskBoundaryInclusion.{u} r x, y))
    (fill : ∀ b : C(diskBoundary.{u} (r + j), Y), ∃ d : C(disk.{u} (r + j), Y), ∀ x, d
      (diskBoundaryInclusion.{u} _ x) = b x) :
    ∃ G : C(disk.{u} r × disk.{u} j, Y), (∀ x y, G (diskBoundaryInclusion.{u} r x, y) = l (x, y)) ∧
      ∀ x y, G (x, diskBoundaryInclusion.{u} j y) = s (x, y) := by
  obtain ⟨e, he⟩ := product_pair.{u} r j
  obtain ⟨f, fl, fs⟩ := glue (r := r) (j := j) (Y := Y) l s agree
  let b : C(diskBoundary.{u} (r + j), Shell r j) :=
    ⟨fun x ↦ ⟨e.symm (diskBoundaryInclusion.{u} _ x), (he _).mp (by simp)⟩,
    (e.symm.continuous.comp (diskBoundaryInclusion.{u} _).hom.continuous).subtype_mk _⟩
  obtain ⟨d, hd⟩ := fill (f.comp b)
  have read (x : Shell r j) : d (e x.val) = f x := by
    obtain ⟨t, ht⟩ := (he x.val).mpr x.2
    have eq : b t = x := Subtype.ext (by
      change e.symm (diskBoundaryInclusion.{u} _ t) = x.val; rw [ht, e.symm_apply_apply])
    rw [← ht, hd]; exact congrArg f eq
  exact ⟨d.comp ⟨e, e.continuous⟩, fun x y ↦ (read ⟨_, Or.inl ⟨x, rfl⟩⟩).trans (fl x y),
    fun x y ↦ (read ⟨_, Or.inr ⟨y, rfl⟩⟩).trans (fs x y)⟩

/-- **The exact filling obstruction on one product cell.**
For every target, the property that every compatible pair of maps on the two faces
of $D^r\times D^j$ extends to the product is equivalent to the property that every map
from the boundary of a single $(r+j)$-disk extends across that disk.

Source: Derived here from the disk extension test in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§4.1, pp. 346, 348. -/
public theorem rectangle_iff (r j : ℕ) (Y : TopCat.{u}) :
    (∀ (l : C(diskBoundary.{u} r × disk.{u} j, Y)) (s : C(disk.{u} r × diskBoundary.{u} j, Y)),
      (∀ x y, l (x, diskBoundaryInclusion.{u} j y) = s (diskBoundaryInclusion.{u} r x, y)) →
      ∃ G : C(disk.{u} r × disk.{u} j, Y), (∀ x y, G (diskBoundaryInclusion.{u} r x, y) = l
        (x, y)) ∧
        ∀ x y, G (x, diskBoundaryInclusion.{u} j y) = s (x, y)) ↔
    ∀ b : C(diskBoundary.{u} (r + j), Y), ∃ d : C(disk.{u} (r + j), Y),
      ∀ x, d (diskBoundaryInclusion.{u} (r + j) x) = b x := by
  constructor
  · intro extendAll b
    obtain ⟨e, he⟩ := product_pair.{u} r j
    have mem (z : Shell.{u} r j) : (e z.val).down.val ∈ Metric.sphere 0 1 := by
      obtain ⟨v, hv⟩ := (he z.val).mpr z.2
      rw [← hv]; exact v.down.property
    let side : C(Shell.{u} r j, diskBoundary.{u} (r + j)) :=
      ⟨fun z ↦ ULift.up ⟨(e z.val).down.val, mem z⟩,
      continuous_uliftUp.comp (((continuous_subtype_val.comp continuous_uliftDown).comp
        (e.continuous.comp continuous_subtype_val)).subtype_mk mem)⟩
    let data := (b.comp side).comp (joinFaces.{u} r j)
    let l := data.comp (⟨Sum.inl, continuous_inl⟩ : C(diskBoundary.{u} r × disk.{u} j, _))
    let s := data.comp (⟨Sum.inr, continuous_inr⟩ : C(disk.{u} r × diskBoundary.{u} j, _))
    obtain ⟨G, Gl, Gs⟩ := extendAll l s (fun _ _ ↦ rfl)
    let d := G.comp ⟨e.symm, e.symm.continuous⟩
    refine ⟨d, fun v ↦ ?_⟩
    let p := e.symm (diskBoundaryInclusion.{u} _ v)
    have ep : e p = diskBoundaryInclusion.{u} _ v := e.apply_symm_apply _
    have bound := (he p).mp (ep ▸ mem_range_self v)
    let z : Shell.{u} r j := ⟨p, bound⟩
    have sv : side z = v := by
      apply ULift.ext; apply Subtype.ext; exact congrArg (fun w : disk.{u} (r + j) ↦ w.down.val) ep
    change G p = b v; rw [← sv]
    rcases p with ⟨x, y⟩; rcases bound with hx | hy
    · obtain ⟨a, ea⟩ := hx; change diskBoundaryInclusion.{u} r a = x at ea; subst x; exact Gl a y
    · obtain ⟨a, ea⟩ := hy; change diskBoundaryInclusion.{u} j a = y at ea; subst y; exact Gs x a
  · intro fill l s h; exact rectangle r j l s h fill

private theorem lift_cells {A X T Z : TopCat.{u}} {inc : A ⟶ X} (c : RelativeCWComplex inc)
    (p : T ⟶ Z) (h : ∀ γ : c.Cells, HasLiftingProperty (diskBoundaryInclusion.{u} γ.j) p) :
    HasLiftingProperty inc p := by
  let W := MorphismProperty.ofHoms (fun γ : c.Cells ↦ diskBoundaryInclusion.{u} γ.j)
  have hc := c.transfiniteCompositionOfShape' (I := W) (fun γ ↦ MorphismProperty.ofHoms.mk γ)
  apply (W.transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp ℕ _ ⟨hc⟩) p
  rintro _ _ _ ⟨γ⟩; exact h γ

private def restriction (r : ℕ) (Y : TopCat.{u}) :
    TopCat.of C(disk.{u} r, Y) ⟶ TopCat.of C(diskBoundary.{u} r, Y) :=
  TopCat.ofHom ⟨fun f ↦ f.comp (diskBoundaryInclusion.{u} r).hom,
    ContinuousMap.continuous_precomp _⟩

private lemma cell_lift (r j : ℕ) (Y : TopCat.{u})
    (fill : ∀ b : C(diskBoundary.{u} (r + j), Y), ∃ d : C(disk.{u} (r + j), Y), ∀ x, d
      (diskBoundaryInclusion.{u} _ x) = b x) :
    HasLiftingProperty (diskBoundaryInclusion.{u} j) (restriction r Y) := by
  constructor; intro top bot sq
  let l : C(diskBoundary.{u} r × disk.{u} j, Y) := bot.hom.uncurry.comp ContinuousMap.prodSwap
  let s : C(disk.{u} r × diskBoundary.{u} j, Y) := top.hom.uncurry.comp ContinuousMap.prodSwap
  have corner (x y) : l (x, diskBoundaryInclusion.{u} j y) = s (diskBoundaryInclusion.{u} r x, y) :=
    (DFunLike.congr_fun (ConcreteCategory.congr_hom sq.w y) x).symm
  obtain ⟨G, G1, G2⟩ := rectangle r j l s corner fill
  let H : disk.{u} j ⟶ TopCat.of C(disk.{u} r, Y) :=
    TopCat.ofHom ((G.comp ContinuousMap.prodSwap).curry)
  exact CommSq.HasLift.mk' ⟨H, ConcreteCategory.hom_ext _ _ fun y ↦ ContinuousMap.ext
    fun x ↦ G2 x y,
    ConcreteCategory.hom_ext _ _ fun y ↦ ContinuousMap.ext fun x ↦ G1 x y⟩

/-- **Extending a disk family with its whole boundary prescribed across a relative CW complex.**
Let $X$ be built from $A$ by attaching cells. Prescribe maps on $\partial D^r\times X$
and $D^r\times A$ that agree on their common boundary. They extend simultaneously to
$D^r\times X$ if every sphere bounding a disk of dimension $r+j$ fills in the target
for every occurring relative cell dimension $j$. A zero-dimensional disk filling simply
chooses a target point. No bound on the number of cells is needed.

Source: Derived here from the cellwise extension lemma of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§4.1, Lemma 4.7, p. 348. -/
public theorem extend {A X Y : TopCat.{u}} {inc : A ⟶ X} (c : RelativeCWComplex inc) (r : ℕ)
    (l : C(diskBoundary.{u} r × X, Y)) (s : C(disk.{u} r × A, Y))
    (corner : ∀ t a, l (t, inc a) = s (diskBoundaryInclusion.{u} r t, a))
    (fill : ∀ γ : c.Cells, ∀ b : C(diskBoundary.{u} (r + γ.j), Y), ∃ d : C(disk.{u} (r + γ.j), Y),
      ∀ x, d (diskBoundaryInclusion.{u} _ x) = b x) :
    ∃ G : C(disk.{u} r × X, Y), (∀ t x, G (diskBoundaryInclusion.{u} r t, x) = l (t, x)) ∧
      ∀ t a, G (t, inc a) = s (t, a) := by
  -- Curry in the disk variable, not the CW variable: the source complex need not be
  -- locally compact for a compact disk and its boundary to serve as parameters.
  let top : A ⟶ TopCat.of C(disk.{u} r, Y) := TopCat.ofHom ((s.comp ContinuousMap.prodSwap).curry)
  let bot : X ⟶ TopCat.of C(diskBoundary.{u} r, Y) :=
    TopCat.ofHom ((l.comp ContinuousMap.prodSwap).curry)
  have sq : CommSq top inc (restriction r Y) bot :=
    ⟨ConcreteCategory.hom_ext _ _ fun a ↦ ContinuousMap.ext fun t ↦ (corner t a).symm⟩
  have := lift_cells c (restriction r Y) (fun γ ↦ cell_lift r γ.j Y (fill γ))
  refine ⟨sq.lift.hom.uncurry.comp ContinuousMap.prodSwap, ?_, ?_⟩
  · intro t x; exact DFunLike.congr_fun (ConcreteCategory.congr_hom sq.fac_right x) t
  · intro t a; exact DFunLike.congr_fun (ConcreteCategory.congr_hom sq.fac_left a) t

end DiskFamily
end
