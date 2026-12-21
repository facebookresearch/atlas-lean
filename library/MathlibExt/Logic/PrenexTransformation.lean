/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.PrenexReduction

/-!
# Prenex transformation preserves equivalence

Waldmann's Theorem 3.9(i) for closed formulas, as a corollary of
`FirstOrder.Language.PrenexFormula.realize_iff_of_prenex_reduction`.
-/

@[expose] public section

namespace MathlibExt.Logic.PrenexTransformation

open FirstOrder.Language

/-- **Prenex transformation preserves equivalence.** If a closed formula `F` reaches a
formula `G` by a finite sequence of contextual prenex rewrites (`G` need not yet be in prenex
form), they have the same truth value in every nonempty first-order structure. Closedness is
represented by the empty free-variable type and zero bound variables in scope.
`PrenexFormula.Step` includes all the prenex rules and replacement under every connective and
binder; its bound-index renaming keeps moved binders fresh.

Waldmann (Theorem 3.9(i)) states this for a prenex target `G`; the result for any formula `G`
reached by prenex rewrites is derived here.

Source: U. Waldmann, *Automated Reasoning*, winter semester 2019/20, §3.5 and Theorem 3.9(i),
pp. 55–56, https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf. Waldmann assumes that
first-order structures have nonempty universes. -/
public theorem prenex_transformation_preserves_equivalence
    (L : FirstOrder.Language) (F G : PrenexFormula L Empty 0)
    (h_reduction : Relation.ReflTransGen PrenexFormula.Step F G)
    (M : Type*) [L.Structure M] [Nonempty M] :
    F.toBoundedFormula.Realize (Empty.elim : Empty → M) (Fin.elim0 : Fin 0 → M) ↔
      G.toBoundedFormula.Realize (Empty.elim : Empty → M) (Fin.elim0 : Fin 0 → M) := by
  exact FirstOrder.Language.PrenexFormula.realize_iff_of_prenex_reduction
    h_reduction Empty.elim Fin.elim0

end MathlibExt.Logic.PrenexTransformation
