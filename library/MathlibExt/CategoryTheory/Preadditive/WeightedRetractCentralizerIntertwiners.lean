/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedRetractEndCompression

/-!
# The actual inclusion and retraction intertwine the compressed centralizer action

For a native retract $X\triangleleft Y$ in a preadditive category, with original
$s:X\to Y$, $t:Y\to X$ and $t\circ s=1_X$, an endomorphism commuting with
$p=s\circ t$ acts on $X$ by $t\circ a\circ s$. The inclusion and retraction
are actual intertwiners. These two squares are earned from centralizer membership and the
original retract identity, rather than supplied as action-compatibility assumptions.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {X Y : C} (r : Retract X Y)
variable (a : Subring.centralizer ({retractEndProjector r} : Set (End Y)))

/-- **The original inclusion intertwines the compressed action with the larger action.**
For $X\triangleleft Y$ and $a$ in the centralizer of the actual projector $s\circ t$,
the original inclusion satisfies $a\circ s=s\circ c(a)$, where $c(a)=t\circ a\circ s$.
Only the original commutation and retract identity are used.

Source: derived here.
-/
@[reassoc] theorem retractCentralizerAction_inclusion :
    (retractCentralizerAction r a).asHom ≫ r.i = r.i ≫ a.val.asHom := by
  have hc : a.val.asHom ≫ (r.r ≫ r.i) = (r.r ≫ r.i) ≫ a.val.asHom :=
    congrArg End.asHom ((Subring.mem_centralizer_iff.mp a.property)
      (retractEndProjector r) (by simp))
  change (r.i ≫ a.val.asHom ≫ r.r) ≫ r.i = r.i ≫ a.val.asHom
  calc
    (r.i ≫ a.val.asHom ≫ r.r) ≫ r.i = r.i ≫ (a.val.asHom ≫ (r.r ≫ r.i)) := by
      simp only [Category.assoc]
    _ = r.i ≫ ((r.r ≫ r.i) ≫ a.val.asHom) := by rw [hc]
    _ = r.i ≫ a.val.asHom := by
      simp only [Category.assoc, Retract.retract_assoc, Category.id_comp]

/-- **The original retraction intertwines the larger action with its compressed action.**
For an actual retract and a centralizer endomorphism, $t\circ a=c(a)\circ t$.
The original projection therefore respects the earned smaller action without a separate
compatibility premise or a chosen inverse isomorphism.

Source: derived here.
-/
@[reassoc] theorem retractCentralizerAction_retraction :
    a.val.asHom ≫ r.r = r.r ≫ (retractCentralizerAction r a).asHom := by
  have hc : a.val.asHom ≫ (r.r ≫ r.i) = (r.r ≫ r.i) ≫ a.val.asHom :=
    congrArg End.asHom ((Subring.mem_centralizer_iff.mp a.property)
      (retractEndProjector r) (by simp))
  change a.val.asHom ≫ r.r = r.r ≫ (r.i ≫ a.val.asHom ≫ r.r)
  symm
  calc
    r.r ≫ (r.i ≫ a.val.asHom ≫ r.r) = ((r.r ≫ r.i) ≫ a.val.asHom) ≫ r.r := by
      simp only [Category.assoc]
    _ = (a.val.asHom ≫ (r.r ≫ r.i)) ≫ r.r := by rw [← hc]
    _ = a.val.asHom ≫ r.r := by simp only [Category.assoc, r.retract, Category.comp_id]

end CategoryTheory.Limits.WeightedKernel
