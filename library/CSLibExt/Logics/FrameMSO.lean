/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.StandardTranslation
public import CSLibExt.Logics.MonadicOrder

/-!
# Monadic second-order logic with one binary relation

`MonadicOrder.Formula Empty` has the syntax of MSO with one binary symbol and no unary
predicate symbols. Here its `lt` atom denotes the frame relation, not necessarily an order.
The two independent de Bruijn scopes count individuals and sets, with index zero for the
most recent binder of each sort. `Entails` uses full set semantics on nonempty frames.
-/

@[expose] public section

namespace Cslib.Logic.FrameMSO

universe u

abbrev Formula := MonadicOrder.Formula Empty

abbrev Sentence := MonadicOrder.Sentence Empty

-- Only the interpretation of the binary symbol is supplied by the frame.
def Realize {W : Type u} (r : W → W → Prop) :
    {n m : ℕ} → Formula n m → (Fin n → W) → (Fin m → Set W) → Prop
  | _, _, .bot, _, _ => False
  | _, _, .eq i j, x, _ => x i = x j
  | _, _, .lt i j, x, _ =>
      (Modal.frameStructure.{u, 0} r).RelMap Modal.FrameRelations.relR ![x i, x j]
  | _, _, .pred p _, _, _ => p.elim
  | _, _, .mem i j, x, P => x i ∈ P j
  | _, _, .imp φ ψ, x, P => Realize r φ x P → Realize r ψ x P
  | _, _, .all φ, x, P => ∀ a : W, Realize r φ (Fin.cons a x) P
  | _, _, .allSet φ, x, P => ∀ s : Set W, Realize r φ x (Fin.cons s P)

def Holds {W : Type u} (r : W → W → Prop) (φ : Sentence) : Prop :=
  Realize r φ Fin.elim0 Fin.elim0

/-- **Monadic second-order logic with one binary relation.** In $\mathrm{MSO}(r)$, individual
and set variables each have a countable supply, indexed in separate finite scopes of arbitrary
size. The atoms are $x=y$, $r(x,y)$ and $P(x)$. Falsity and implication generate the Boolean
connectives, and each sort has a universal quantifier. A sentence has both scopes empty.

For sentences $\varphi$ and $\psi$, $\varphi\models\psi$ means that for every nonempty $W$ in
the given universe and every binary relation $r$ on $W$, if $(W,r)$ satisfies $\varphi$ then
it satisfies $\psi$. Individuals range over $W$ and sets over all subsets of $W$, with no
restriction to finite structures or trees.

Source: The repository page *Monadic second-order logic with one binary relation*
(`monadic-second-order-logic-one-binary-relation.md` in `monadic-second-order-theories`
under `graph/roadmap/Logic/model-theory/undecidable-theories`) states this definition and credits
[P. A. Bonatti, C. Lutz and F. Wolter, *The Complexity of Circumscription in Description Logic*
(§5, pp. 745–746, Theorem 20)][bonatti2009circumscription] (not read; unverified). -/
def Entails (φ ψ : Sentence) : Prop :=
  ∀ (W : Type u), Nonempty W → ∀ r : W → W → Prop, Holds r φ → Holds r ψ

end Cslib.Logic.FrameMSO
