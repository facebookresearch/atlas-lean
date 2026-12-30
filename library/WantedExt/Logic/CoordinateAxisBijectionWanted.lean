/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.ModelTheory.Semantics

public section

namespace WantedExt.Logic.CoordinateAxisBijectionWanted

universe u v

/-- **A definable bijection between coordinate axes.** There is a single first-order
formula $\varphi(\ell_0,m_0,Z_0,x,y)$ in incidence and equality with the following
property. Suppose two distinct points determine a unique line, each line contains at
least two distinct points, there are three noncollinear points, and through a point
off a line there is exactly one line disjoint from it. Call lines parallel if they
are equal or disjoint.

Let distinct axes $\ell_0$ and $m_0$ meet at $O$, let $Z_0$ lie on neither axis,
and let $d$ be the line through $O$ and $Z_0$. For $x\in\ell_0$, the parallel to
$m_0$ through $x$ meets $d$ at a point $t$. The parallel to $\ell_0$ through $t$
then meets $m_0$ at $y$. This construction gives a bijection $f:\ell_0\to m_0$,
and $\varphi(\ell_0,m_0,Z_0,x,y)$ holds precisely for the point pairs in its graph.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, “Axiomatizing origami
planes” (2024), doi:10.1007/978-3-031-47921-2_12; arXiv:2012.03250v2, §4,
Lemma 1, pp. 11–12. -/
theorem_wanted exists_formula_coordinateAxisBijection :
    let S : FirstOrder.Language.{0, 0} :=
      { Functions := fun _ => Empty
        Relations := fun n => PLift (2 = n) }
    ∃ φ : S.Formula (Fin 5),
      ∀ (P : Type u) (L : Type v) (I : P → L → Prop),
        letI : S.Structure (P ⊕ L) :=
          { funMap := fun {_} s _ => Empty.elim s
            RelMap := fun {_} r a =>
              match a (Fin.cast (PLift.down r) (0 : Fin 2)),
                    a (Fin.cast (PLift.down r) (1 : Fin 2)) with
              | .inl p, .inr l => I p l
              | _, _ => False }
        let disjointLines := fun a b : L => ¬ ∃ p : P, I p a ∧ I p b
        let areParallel := fun a b : L => a = b ∨ disjointLines a b
        ∀ (_join : ∀ p q : P, p ≠ q → ∃! a : L, I p a ∧ I q a)
          (_twoOnLine : ∀ a : L, ∃ p q : P, p ≠ q ∧ I p a ∧ I q a)
          (_triangle : ∃ p q r : P, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
            ¬ ∃ a : L, I p a ∧ I q a ∧ I r a)
          (_parallelPostulate : ∀ (p : P) (a : L), ¬ I p a →
            ∃! b : L, I p b ∧ disjointLines b a)
          (l₀ m₀ : L) (O Z₀ : P)
          (_distinctAxes : l₀ ≠ m₀) (_origin : I O l₀ ∧ I O m₀)
          (_offAxes : ¬ I Z₀ l₀ ∧ ¬ I Z₀ m₀)
          (d : L) (_diagonal : I O d ∧ I Z₀ d),
          let graphAt (x y : P) : Prop :=
            φ.Realize (![Sum.inr l₀, Sum.inr m₀, Sum.inl Z₀, Sum.inl x, Sum.inl y] :
              Fin 5 → P ⊕ L)
          ∃ f : {x : P // I x l₀} ≃ {y : P // I y m₀},
            ∀ x y : P,
              (graphAt x y ↔ I x l₀ ∧ I y m₀ ∧
                ∃ (a : L) (t : P) (b : L),
                  I x a ∧ areParallel a m₀ ∧ I t a ∧ I t d ∧
                  I t b ∧ areParallel b l₀ ∧ I y b) ∧
              (graphAt x y ↔ ∃ hx : I x l₀, (f ⟨x, hx⟩).val = y)

end WantedExt.Logic.CoordinateAxisBijectionWanted
