/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.FiniteCellCofibrancy

/-!
# Full faithfulness of finite-cell realization

Realization induces a bijection on homogeneous maps in every degree from a one-sided finite cell
to any twisted cell.
-/

public noncomputable section

open CategoryTheory Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open CochainComplex.HomComplex
namespace MathlibExt.DGPerfectExtension
universe u v w
variable {k : Type u} [CommRing k] {C : DGCat k} {E : Type v} [DGCategory k E] {E' : Type w}
    [DGCategory k E']

/-- The realization is bijective on graded maps with this fixed source. -/
abbrev FullFrom (F : EnrichedFunctor (Cochains k) E E') (X : E) :=
  ∀ (Z : E) (n : ℤ), Function.Bijective (F.dgMap n (X := X) (Y := Z))

private theorem fullShift (F : EnrichedFunctor (Cochains k) E E') {X Y : E} {p q : ℤ}
    (e : GrIso (k := k) X Y p q) (h : FullFrom F X) : FullFrom F Y := by
  have hp := e.degree
  intro Z n
  constructor
  · intro a b hab
    have eq : dgComp k e.hom a rfl = dgComp k e.hom b rfl := (h Z (p + n)).1 <| by
      rw [F.dgMap_dgComp, F.dgMap_dgComp, hab]
    exact (e.symm.cancel a rfl).symm.trans ((congrArg (fun t : DGHom k
        (p + n) X Z => dgComp k e.inv t (by omega)) eq).trans (e.symm.cancel b rfl))
  · intro b
    obtain ⟨a, ha⟩ := (h Z (p + n)).2 (dgComp k (F.dgMap _ e.hom) b rfl)
    refine ⟨dgComp k e.inv a (show q + (p + n) = n by omega), ?_⟩
    rw [F.dgMap_dgComp, ha]
    exact (e.map F).symm.cancel b rfl

private theorem fullAttach (F : EnrichedFunctor (Cochains k) E E') {U V T : E}
    (s : Attachment (k := k) U V T)
    (hU : FullFrom F U) (hV : FullFrom F V) : FullFrom F T := by
  intro Z n
  constructor
  · intro a b h
    apply s.ext
    · apply (hU Z n).1
      rw [pre, F.dgMap_dgComp, pre, F.dgMap_dgComp, h]
    · apply (hV Z n).1
      rw [pre, F.dgMap_dgComp, pre, F.dgMap_dgComp, h]
  · intro b
    let t := s.map F
    obtain ⟨x, hx⟩ := (hU Z n).2 (pre t.i b)
    obtain ⟨y, hy⟩ := (hV Z n).2 (pre t.j b)
    refine ⟨s.assemble x y, ?_⟩
    calc F.dgMap n (s.assemble x y) = t.assemble (F.dgMap n x) (F.dgMap n y) :=
           (map_add ..).trans (congrArg₂ (· + ·) (F.dgMap_dgComp ..) (F.dgMap_dgComp ..))
         _ = b := (congrArg₂ t.assemble hx hy).trans (t.split b)

private theorem zeroOf {A B : E} (h : dgId k A = 0) {n : ℤ} (a : DGHom k n A B) : a = 0 :=
  (dgId_dgComp k a).symm.trans ((congrArg (pre · a) h).trans (zero_dgComp k ..))

private theorem fullEmpty (F : EnrichedFunctor (Cochains k) E E') {X : E} (hX : dgId k X = 0) :
    FullFrom F X := by
  intro Z n
  exact ⟨fun a b _ => (zeroOf hX a).trans (zeroOf hX b).symm,
    fun b => ⟨0, (map_zero _).trans (zeroOf ((F.dgMap_dgId X).symm.trans ((congrArg _ hX).trans
        (map_zero _))) b).symm⟩⟩

private theorem fullGenerator (c : C) : FullFrom (rawCell C) ((rawCellEmbedding C).obj c) := by
  let F := rawCell C
  let E := rawCellEmbedding C
  let X := E.obj c
  let e : GrIso (k := k) (generator c).obj (F.obj X) 0 0 := grOfIso (generatorIso c)
  intro Z n
  let eval (a : DGHom k n (F.obj X) (F.obj Z)) :=
    dgRepresentableHomEquiv k c (F.obj Z).toEnrichedFunctor n (pre e.hom a)
  have inj : Function.Injective eval := by
    intro a b he
    have h := (dgRepresentableHomEquiv k c (F.obj Z).toEnrichedFunctor n).injective he
    exact (e.symm.cancel a (zero_add n)).symm.trans
      ((congrArg (fun t => pre e.inv t) h).trans (e.symm.cancel b (zero_add n)))
  have left (g : DGHom k n X Z) : eval (F.dgMap n g) = g := by
    unfold eval
    rw [dgRepresentableHomEquiv_apply]
    let Y := op c
    change ((DGFunctor.dgApp k n Y (pre e.hom (F.dgMap n g)) : Cochain _ _ n).v 0 n
        (zero_add n)).hom (dgId k c) = g
    rw [pre, DGFunctor.dgApp_dgComp, dgComp_v k _ _ _ 0 0 n rfl (zero_add n), zero_mul,
        Int.negOnePow_zero, one_smul]
    have hval : ((DGFunctor.dgApp k 0 Y e.hom : Cochain _ _ 0).v 0 0 rfl).hom (dgId k c) =
        dgId k X := by
      change ((DGFunctor.dgApp k 0 (op c) (asCycle (generatorIso c).hom).val :
        Cochain _ _ 0).v 0 0 rfl).hom (dgId k c) = dgId k X
      rw [generatorIso_hom]
      erw [asCycle_app (intoCell c) (op c)]
      change ((moduleComponent (intoCell c) (op c)).f 0).hom (dgId k c) = _
      rw [intoCell_component]
      exact (E.dgMap_apply (dgId k c)).symm.trans (E.dgMap_dgId c)
    change ((DGFunctor.dgApp k n Y (F.dgMap n g) : Cochain _ _ n).v 0 n (zero_add n)).hom _ = g
    refine (congrArg ((DGFunctor.dgApp k n Y (F.dgMap n g) : Cochain _ _ n).v 0 n
        (zero_add n)).hom hval).trans ?_
    change ((DGFunctor.dgApp k n (op c) ((realize E).dgMap n g) : Cochain _ _ n).v 0 n
        (zero_add n)).hom (dgId k X) = g
    rw [realize_app]
    exact (dgPostcomp_v k X g 0 n (zero_add n) (dgId k X)).trans (by rw [zero_mul,
        Int.negOnePow_zero, one_smul, dgId_dgComp])
  exact ⟨fun a b he => (left a).symm.trans ((congrArg eval he).trans (left b)), fun b => ⟨eval b,
      inj (left (eval b))⟩⟩

/-- Realization induces a bijection in each Hom degree from a one-sided cell to any twisted cell.
-/
theorem cell_fullyFaithful (P : FiniteCellDG C) : FullFrom (rawCell C) P.obj := by
  let F := rawCell C
  apply finiteCellInduction (FullFrom F) _ _ _ _ P
  · intro U h
    exact fullEmpty F (emptyId U)
  · intro U hU
    rcases isEmpty_or_nonempty U.ι with h | h
    · exact fullEmpty F (emptyId _)
    · obtain ⟨i⟩ := h
      exact fullShift F (singleFrame U i) (fullGenerator _)
  · intro U V g hg hu hv
    exact fullAttach F (Attachment.native g hg) hu hv
  · intro U V a b da db ab ba hv
    let e : GrIso (k := k) U V 0 0 := ⟨rfl, a, b, da, db, ab, ba⟩
    exact fullShift F e.symm hv

end MathlibExt.DGPerfectExtension
