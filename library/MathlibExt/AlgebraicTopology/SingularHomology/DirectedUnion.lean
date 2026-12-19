/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import MathlibExt.Topology.Category.TopCat.Subspace
public import Mathlib.Algebra.Category.Grp.AB
import MathlibExt.Algebra.Homology.ExactColimits
import MathlibExt.AlgebraicTopology.SimplicialSet.ChainComplexColimits
import MathlibExt.AlgebraicTopology.SingularSet.Simplex

/-!
# Singular homology of a directed union

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3,
  Proposition 3.33, p. 244, and the proof of Theorem 3.35, p. 248. Page numbers here are
  those of that edition.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

universe u v

namespace TopCat

variable {X : TopCat.{u}} {ι : Type v} [Preorder ι] (U : ι →o Set X)

/-- **Diagram of an increasing family of subspaces.** For a space $X$ and a preorder $I$,
let $U_i\subseteq X$ be subspaces with $U_i\subseteq U_j$ whenever $i\le j$. Take $U_i$ at
index $i$ and the subspace inclusion from $U_i$ to $U_j$ for $i\le j$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, setup for Proposition 3.33, p. 244, for directed families. -/
def subspaceDiagram : ι ⥤ TopCat.{u} where
  obj i := TopCat.of (U i)
  map f := subspaceInclOfSubset (U.monotone (leOfHom f))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Ambient inclusions for a subspace diagram.** For an increasing family of subspaces
$(U_i)_{i\in I}$ of $X$ indexed by a preorder, the maps $U_i\hookrightarrow X$ form a cocone
with vertex $X$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, setup for Proposition 3.33, p. 244, for directed families. -/
def subspaceCocone : Cocone (subspaceDiagram U) where
  pt := X
  ι := { app := fun i => subspaceIncl (U i) }

end TopCat

namespace AlgebraicTopology

variable {X : TopCat.{u}} {ι : Type u} [Preorder ι] [IsDirectedOrder ι] (U : ι →o Set X)

private def singularSetColimit
    (hU : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ U i) :
    IsColimit (TopCat.toSSet.mapCocone (TopCat.subspaceCocone U)) := by
  apply evaluationJointlyReflectsColimits
  intro n
  apply Types.FilteredColimit.isColimitOf'
  · intro σ
    let f := X.toSSetObjEquiv n σ
    obtain ⟨i, hi⟩ := hU (Set.range f) (isCompact_range f.continuous)
    let g : C(_, U i) := ⟨fun x => ⟨f x, hi ⟨x, rfl⟩⟩, f.continuous.subtype_mk _⟩
    refine ⟨i, ((TopCat.of (U i)).toSSetObjEquiv n).symm g, ?_⟩
    apply (X.toSSetObjEquiv n).injective
    ext x
    change f x = X.toSSetObjEquiv n (((TopCat.toSSet.map (TopCat.subspaceIncl (U i))).app n)
      (((TopCat.of (U i)).toSSetObjEquiv n).symm g)) x
    rw [TopCat.toSSetObjEquiv_map_apply, Equiv.apply_symm_apply]
    rfl
  · intro i x y h
    refine ⟨i, 𝟙 i, ?_⟩
    have e : x = y := by
      apply ((TopCat.of (U i)).toSSetObjEquiv n).injective
      ext t
      exact congrArg (fun σ => X.toSSetObjEquiv n σ t) h
    rw [e]

/-- **Singular homology of a directed union.** Let $(U_i)$ be an increasing family of subspaces
of a space $X$ indexed by a directed preorder. Suppose each compact subset of $X$ is contained
in some $U_i$. For every abelian group $G$ and degree $n\ge 0$, the homomorphism
$\varinjlim_i H_n(U_i;G)\to H_n(X;G)$ induced by the inclusions is an isomorphism.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Proposition 3.33, p. 244. -/
theorem isIso_singularHomology_directedUnion
    (hU : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ U i) (G : AddCommGrpCat.{u}) (n : ℕ) :
    IsIso (colimit.desc _ (((singularHomologyFunctor.{u} AddCommGrpCat.{u} n).obj G).mapCocone
      (TopCat.subspaceCocone U))) := by
  obtain ⟨i, _⟩ := hU ∅ isCompact_empty
  let : Nonempty ι := ⟨i⟩
  let h := isColimitOfPreserves ((SSet.chainComplexFunctor.{u} AddCommGrpCat.{u}).obj G)
    (singularSetColimit U hU)
  let h' := isColimitOfPreserves (HomologicalComplex.homologyFunctor AddCommGrpCat (.down ℕ) n) h
  exact (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) h').isIso_hom

/-- **Singular homology of a directed open cover.** Let $(U_i)$ be an increasing open cover of
a space $X$ indexed by a nonempty directed preorder. For each abelian group $G$ and degree
$n\ge 0$, the inclusions induce an isomorphism $\varinjlim_i H_n(U_i;G)\to H_n(X;G)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Proposition 3.33, p. 244, for the compact-subset criterion; the proof
of Theorem 3.35, step (B), p. 248, uses increasing open sets in a manifold. The stated
open-cover form for arbitrary spaces is deduced here. -/
theorem isIso_singularHomology_directedOpenCover [Nonempty ι]
    (hopen : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = Set.univ) (G : AddCommGrpCat.{u}) (n : ℕ) :
    IsIso (colimit.desc _ (((singularHomologyFunctor.{u} AddCommGrpCat.{u} n).obj G).mapCocone
      (TopCat.subspaceCocone U))) :=
  isIso_singularHomology_directedUnion U (fun K hK =>
    hK.elim_directed_cover U hopen (by simp [hcover]) U.monotone.directed_le) G n

end AlgebraicTopology
