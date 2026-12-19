/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Native pre-map naturality with only the four actual diagram limits

The original and reindexed endpoints each have an actual chosen limit.
Their projections prove naturality of limit.pre for an arbitrary diagram
coefficient. No limits-of-shape class or initial-functor premise is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor

universe uJ vJ uK vK uC vC

namespace CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J] {K : Type uK} [Category.{vK} K]
  {C : Type uC} [Category.{vC} C]
  (E : K ⥤ J) {A B : J ⥤ C}
  [HasLimit A] [HasLimit B] [HasLimit (E ⋙ A)] [HasLimit (E ⋙ B)]

/-- **An arbitrary original diagram coefficient gives the actual pre-map square.**
Let \(J,K,C\) be categories with independent universes, \(E:K\to J\),
\(A,B:J\to C\), and \(\alpha:A\to B\). Assume only existence of the
four actual limits \(\lim A,\lim B,\lim(EA),\lim(EB)\). Then
\[\lim(\alpha);\operatorname{pre}_{B,E}
 =\operatorname{pre}_{A,E};\lim(E\alpha).\]
The original coefficient at \(E(k)\) appears on both projected sides.
No initiality, limit preservation or expected comparison square is assumed.

Source: derived here.
-/
theorem limit_pre_diagram_coefficient (α : A ⟶ B) :
    limMap α ≫ limit.pre B E = limit.pre A E ≫ limMap (whiskerLeft E α) := by
  apply limit.hom_ext
  intro k
  calc
    (limMap α ≫ limit.pre B E) ≫ limit.π (E ⋙ B) k =
        limit.π A (E.obj k) ≫ α.app (E.obj k) := by
      rw [Category.assoc, limit.pre_π, limMap_π]
    _ = (limit.pre A E ≫ limMap (whiskerLeft E α)) ≫ limit.π (E ⋙ B) k := by
      rw [Category.assoc, limMap_π, ← Category.assoc, limit.pre_π]

/-- **The same actual pre-map square has a coordinate at every reindexed object.**
For \(J,K,C,E,A,B,\alpha\) and the four endpoint limits in the preceding
setting, every \(k\in K\) satisfies
\[(\lim\alpha;\operatorname{pre}_{B,E});\pi_{EB,k}
 =\pi_{A,E(k)};\alpha_{E(k)}.\]
This retains the original diagram component rather than an independently
chosen naturality witness or an assumed endpoint isomorphism.

Source: derived here.
-/
theorem limit_pre_diagram_coefficient_coordinate (α : A ⟶ B) (k : K) :
    (limMap α ≫ limit.pre B E) ≫ limit.π (E ⋙ B) k =
      limit.π A (E.obj k) ≫ α.app (E.obj k) := by
  rw [Category.assoc, limit.pre_π, limMap_π]

end CategoryTheory.Limits
