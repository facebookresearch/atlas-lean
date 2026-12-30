/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.CategoryTheory.Galois.Basic
public import Mathlib.Topology.Connected.Clopen
public import MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius

/-!
# Connected finite étale coverings

A finite étale covering of a scheme `X` is a connected object of the category of finite étale
coverings of `X` exactly when its source scheme is connected. Over a connected `X`, every finite
étale covering has finitely many connected components, each open and closed, and is their
coproduct, both as a scheme and as a finite étale covering of `X`.

## References

* The Stacks Project, Lemma 58.5.5 (Tag 0BNB) and Lemma 5.7.7 (Tag 07VB).
-/

@[expose] public section

namespace WantedExt.AlgebraicGeometry.ConnectedFiniteEtaleCoveringsWanted

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius

universe u

/-- **Connected finite étale coverings.** Let $X$ be a scheme and $\mathrm{F\acute{E}t}_X$ the
category `FiniteEtaleOver X` of finite étale coverings of $X$. Call an object $Y$ of
$\mathrm{F\acute{E}t}_X$ connected if it is not initial and every monomorphism $Y'\to Y$ of
$\mathrm{F\acute{E}t}_X$ with $Y'$ not initial is an isomorphism, Mathlib's
`CategoryTheory.PreGaloisCategory.IsConnected`. Then:

1. An object $Y$ of $\mathrm{F\acute{E}t}_X$ is connected exactly when the scheme $Y$ (its source
   scheme `Y.left`) is connected, in particular nonempty (`ConnectedSpace`).
2. If $X$ is connected, every object $Y$ of $\mathrm{F\acute{E}t}_X$ has finitely many connected
   components, each open and closed, and is their coproduct, both as a scheme and in
   $\mathrm{F\acute{E}t}_X$: there are open subschemes $V_c$ of $Y$, one for each connected
   component $c$, with underlying set $c$, each closed and finite étale over $X$ through
   $V_c\to Y\to X$, such that the inclusions $V_c\to Y$ make $Y$ the coproduct of the $V_c$ in
   schemes and in $\mathrm{F\acute{E}t}_X$.

Source: The Stacks Project, <https://stacks.math.columbia.edu>, at commit
`a04446e57ec1fbc252a871afcec7752fb2807b14`: Lemma 58.5.5 (Tag 0BNB) and its proof, with
Definition 58.3.6 (Tag 0BMY); Lemma 5.7.7 (Tag 07VB). -/
theorem_wanted isConnected_iff_and_coproduct_of_components :
    (∀ (X : Scheme.{u}) (Y : FiniteEtaleOver X),
      PreGaloisCategory.IsConnected Y ↔ ConnectedSpace Y.left) ∧
    ∀ (X : Scheme.{u}), ConnectedSpace X → ∀ Y : FiniteEtaleOver X,
      Finite (ConnectedComponents Y.left) ∧
      ∃ V : ConnectedComponents Y.left → Y.left.Opens,
        (∀ c, (V c : Set Y.left) = ConnectedComponents.mk ⁻¹' {c} ∧
          IsClosed (V c : Set Y.left)) ∧
        Nonempty (IsColimit (Cofan.mk (f := fun c => ((V c : Y.left.Opens) : Scheme.{u}))
          Y.left fun c => (V c).ι)) ∧
        ∃ h : ∀ c, finiteEtale ((V c).ι ≫ Y.hom),
          Nonempty (IsColimit (Cofan.mk Y fun c =>
            (MorphismProperty.Over.homMk (V c).ι rfl trivial :
              MorphismProperty.Over.mk ⊤ ((V c).ι ≫ Y.hom) (h c) ⟶ Y)))

end WantedExt.AlgebraicGeometry.ConnectedFiniteEtaleCoveringsWanted
