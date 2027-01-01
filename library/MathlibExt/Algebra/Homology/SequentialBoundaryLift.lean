/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Lifting compatible boundaries to a sequential limit

A stagewise boundary admits compatible primitives if cycles in the primitive
degree are boundaries and the successor maps one degree lower are surjective.
The resulting primitive is read in the given limiting cone.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u w

namespace HomologicalComplex

set_option Elab.async false

variable {ι : Type w} {shape : ComplexShape ι}
variable {K L : HomologicalComplex AddCommGrpCat.{u} shape}

private theorem differential_map_apply (f : K ⟶ L) (i j : ι) (x : K.X i) :
    (L.d i j).hom ((f.f i).hom x) = (f.f j).hom ((K.d i j).hom x) :=
  congrArg (fun g : K.X i ⟶ L.X j => g.hom x) (f.comm i j)

/-- A stagewise boundary lifts to the given limit if the primitive cycles bound and the
successor map is surjective in the degree of boundary corrections. -/
theorem exists_boundary_of_sequentialLimit
    (T : ℕᵒᵖ ⥤ HomologicalComplex AddCommGrpCat.{u} shape) (c : Cone T) (hc : IsLimit c)
    (prev i next : ι) (x : c.pt.X next)
    (hboundary : ∀ m : ℕ, ∃ y : (T.obj (op m)).X i,
      ((T.obj (op m)).d i next).hom y = ((c.π.app (op m)).f next).hom x)
    (hcycles : ∀ (m : ℕ) (z : (T.obj (op m)).X i),
      ((T.obj (op m)).d i next).hom z = 0 →
        ∃ w : (T.obj (op m)).X prev, ((T.obj (op m)).d prev i).hom w = z)
    (hsurj : ∀ m : ℕ,
      Function.Surjective ((T.map (homOfLE (Nat.le_add_right m 1)).op).f prev).hom) :
    ∃ y : c.pt.X i, (c.pt.d i next).hom y = x := by
  classical
  let R (m : ℕ) := T.obj (op m)
  let step (m : ℕ) : R (m + 1) ⟶ R m := T.map (homOfLE (Nat.le_add_right m 1)).op
  let xStage (m : ℕ) : (R m).X next := ((c.π.app (op m)).f next).hom x
  have hx (m : ℕ) : ((step m).f next).hom (xStage (m + 1)) = xStage m :=
    congrArg (fun f : c.pt ⟶ R m => (f.f next).hom x)
      (c.w (homOfLE (Nat.le_add_right m 1)).op)
  let b (m : ℕ) : (R m).X i := Classical.choose (hboundary m)
  have hb (m : ℕ) : ((R m).d i next).hom (b m) = xStage m :=
    Classical.choose_spec (hboundary m)
  let B (m : ℕ) := {y : (R m).X i // ((R m).d i next).hom y = xStage m}
  have liftStep (m : ℕ) (y : B m) :
      ∃ z : B (m + 1), ((step m).f i).hom z.1 = y.1 := by
    let δ := y.1 - ((step m).f i).hom (b (m + 1))
    have hd : ((R m).d i next).hom δ = 0 := by
      change ((R m).d i next).hom (y.1 - ((step m).f i).hom (b (m + 1))) = 0
      rw [map_sub, y.2, differential_map_apply, hb, hx, sub_self]
    obtain ⟨w, hw⟩ := hcycles m δ hd
    obtain ⟨w', hw'⟩ := hsurj m w
    have hdd : ((R (m + 1)).d i next).hom (((R (m + 1)).d prev i).hom w') = 0 :=
      congrArg (fun f : (R (m + 1)).X prev ⟶ (R (m + 1)).X next => f.hom w')
        ((R (m + 1)).d_comp_d prev i next)
    refine ⟨⟨b (m + 1) + ((R (m + 1)).d prev i).hom w', ?_⟩, ?_⟩
    · rw [map_add, hb, hdd, add_zero]
    · change ((step m).f i).hom (b (m + 1) + ((R (m + 1)).d prev i).hom w') = y.1
      rw [map_add, ← differential_map_apply (step m), hw', hw]
      change ((step m).f i).hom (b (m + 1)) + (y.1 - ((step m).f i).hom (b (m + 1))) = y.1
      rw [add_comm, sub_add_cancel]
  let z : ∀ m, B m := Nat.rec ⟨b 0, hb 0⟩ (fun m y => Classical.choose (liftStep m y))
  have hz (m : ℕ) : ((step m).f i).hom (z (m + 1)).1 = (z m).1 :=
    Classical.choose_spec (liftStep m (z m))
  let E (j : ι) := HomologicalComplex.eval AddCommGrpCat.{u} shape j ⋙
    CategoryTheory.forget AddCommGrpCat.{u}
  let s : Cone (T ⋙ E i) :=
    { pt := (PUnit : Type u)
      π := NatTrans.ofOpSequence (fun m => ↾(fun _ : PUnit => (z m).1)) (fun m => by
        ext t
        exact (hz m).symm) }
  let hi := isLimitOfPreserves (E i) hc
  let y : c.pt.X i := hi.lift s PUnit.unit
  have hy (m : ℕ) : ((c.π.app (op m)).f i).hom y = (z m).1 :=
    ConcreteCategory.congr_hom (hi.fac s (op m)) PUnit.unit
  refine ⟨y, ?_⟩
  let c' := (E next).mapCone c
  let hd := isLimitOfPreserves (E next) hc
  let u : (PUnit : Type u) ⟶ c'.pt := ↾(fun _ => (c.pt.d i next).hom y)
  let v : (PUnit : Type u) ⟶ c'.pt := ↾(fun _ => x)
  have huv : u = v := by
    apply hd.hom_ext
    intro j
    obtain ⟨m⟩ := j
    ext t
    change ((c.π.app (op m)).f next).hom ((c.pt.d i next).hom y) = xStage m
    exact (differential_map_apply (c.π.app (op m)) i next y).symm.trans
      ((congrArg ((R m).d i next).hom (hy m)).trans (z m).2)
  exact ConcreteCategory.congr_hom huv PUnit.unit

end HomologicalComplex
