/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Local embeddings of smooth morphisms
-/

namespace AlgebraicGeometry.Smooth

open CategoryTheory

universe u

/-- **Local embeddings of smooth morphisms.** Kollár states that if $k$ is an infinite field,
$X$, $Y$ and $A_X$ are finite-type $k$-schemes, $h : Y \to X$ is smooth, and
$i : X \hookrightarrow A_X$ is a closed immersion, then for each point $y$ of $Y$ there are
open neighbourhoods $V$ of $y$ and $U$ of $i(h(y))$ such that $h(V) \subseteq i^{-1}(U)$.
There are a scheme $A_Y^0$, a closed immersion $j : V \hookrightarrow A_Y^0$, and a smooth
morphism $h_A : A_Y^0 \to U$ such that $j$ and the restriction of $h$ exhibit $V$ as the
fibre product of $A_Y^0$ and $i^{-1}(U)$ over $U$, using the restriction of $i$.

Source: [J. Kollár, *Resolution of singularities – Seattle lecture*
(Lemma 41, p. 27, v3)][kollar2005seattle] (not read; unverified). -/
theorem_wanted exists_local_closedImmersion_isPullback (k : Type u) [Field k] [Infinite k]
    {X Y Aₓ : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [LocallyOfFiniteType Aₓ.hom] [QuasiCompact Aₓ.hom]
    (h : Y ⟶ X) [Smooth h.left] (i : X ⟶ Aₓ) [IsClosedImmersion i.left] (y : Y.left) :
    ∃ (U : Aₓ.left.Opens) (V : Y.left.Opens)
      (e : V ≤ h.left ⁻¹ᵁ (i.left ⁻¹ᵁ U)) (Aᵧ : Scheme.{u})
      (j : V.toScheme ⟶ Aᵧ) (hA : Aᵧ ⟶ U.toScheme),
      y ∈ V ∧ i.left (h.left y) ∈ U ∧ IsClosedImmersion j ∧ Smooth hA ∧
        IsPullback (h.left.resLE (i.left ⁻¹ᵁ U) V e) j (i.left ∣_ U) hA

end AlgebraicGeometry.Smooth
