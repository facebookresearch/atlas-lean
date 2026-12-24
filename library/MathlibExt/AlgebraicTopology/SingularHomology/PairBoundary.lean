/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ConcreteCategory

/-!
# Chain representatives for the singular boundary of a pair

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  pp. 115–117, and §2.2, p. 153. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace AlgebraicTopology.SingularPairBoundary

universe u

variable (G : AddCommGrpCat.{u}) (P : TopPair.{u})

/-- **Chain representatives of the connecting homomorphism of a pair.**
For a pair of spaces $(X,A)$, an abelian coefficient group $G$, and $n\geq 0$, let
$h\in H_{n+1}(X,A;G)$ and $k\in H_n(A;G)$. A chain $c\in C_{n+1}(X;G)$ represents the
pair $(h,k)$ if its image in $C_{n+1}(X,A;G)$ is a cycle of class $h$ and its boundary
is the inclusion of a cycle in $A$ of class $k$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, pp. 116–117 and §2.2, p. 153. -/
@[expose] def Represents (n : ℕ) (h : (relativeSingularHomologyFunctor _ G (n + 1)).obj P)
    (k : ((singularHomologyFunctor _ n).obj G).obj P.snd)
    (c : (((singularChainComplexFunctor _).obj G).obj P.fst).X (n + 1)) : Prop :=
  let S := (singularPairShortComplexFunctor AddCommGrpCat.{u} G).obj P
  ∃ (z : S.X₃.cycles (n + 1)) (a : S.X₁.cycles n),
    S.g.f (n + 1) c = S.X₃.iCycles (n + 1) z ∧
    S.f.f n (S.X₁.iCycles n a) = S.X₂.d (n + 1) n c ∧
    S.X₃.homologyπ (n + 1) z = h ∧ S.X₁.homologyπ n a = k

-- Use the concrete connecting-map formula with the identity functor on abelian groups.
section Representatives

local instance : HasForget₂ AddCommGrpCat.{u} AddCommGrpCat.{u} := ⟨𝟭 _, rfl⟩

local instance : (forget₂ AddCommGrpCat.{u} AddCommGrpCat.{u}).Additive :=
  inferInstanceAs (𝟭 AddCommGrpCat.{u}).Additive

local instance : (forget₂ AddCommGrpCat.{u} AddCommGrpCat.{u}).PreservesHomology :=
  inferInstanceAs (𝟭 AddCommGrpCat.{u}).PreservesHomology

private lemma boundary_eq_of_represents {n : ℕ} {h k c} (hc : Represents G P n h k c) :
    (relativeSingularBoundary _ G n).app P h = k := by
  let S := (singularPairShortComplexFunctor AddCommGrpCat.{u} G).obj P
  obtain ⟨z, a, hz, ha, rfl, rfl⟩ := hc
  let x := S.X₃.iCycles (n + 1) z
  let y := S.X₁.iCycles n a
  have hx : S.X₃.d (n + 1) n x = 0 := ConcreteCategory.congr_hom (S.X₃.iCycles_d _ _) z
  have e := (singularPairShortComplex_shortExact _ G P).δ_apply (n + 1) n (by simp)
    x hx c hz y ha _ rfl
  have hz' : S.X₃.cyclesMk x n (by simp) hx = z := by
    apply (AddCommGrpCat.mono_iff_injective (S.X₃.iCycles (n + 1))).mp inferInstance
    exact S.X₃.i_cyclesMk x n (by simp) hx
  have ha' : ∀ hy, S.X₁.cyclesMk y _ rfl hy = a := by
    intro hy
    apply (AddCommGrpCat.mono_iff_injective (S.X₁.iCycles n)).mp inferInstance
    exact S.X₁.i_cyclesMk y _ rfl hy
  change (relativeSingularBoundary _ G n).app P
    (S.X₃.homologyπ (n + 1) (S.X₃.cyclesMk x n (by simp) hx)) =
    S.X₁.homologyπ n (S.X₁.cyclesMk y _ rfl _) at e
  rw [hz', ha'] at e
  exact e

private lemma exists_representative (n : ℕ)
    (h : (relativeSingularHomologyFunctor _ G (n + 1)).obj P) :
    ∃ c, Represents G P n h ((relativeSingularBoundary _ G n).app P h) c := by
  let S := (singularPairShortComplexFunctor AddCommGrpCat.{u} G).obj P
  have se := singularPairShortComplex_shortExact _ G P
  obtain ⟨z, hz⟩ := (AddCommGrpCat.epi_iff_surjective (S.X₃.homologyπ (n + 1))).mp inferInstance h
  obtain ⟨c, hc⟩ := (se.map_of_exact (eval _ _ (n + 1))).ab_surjective_g (S.X₃.iCycles (n + 1) z)
  change S.g.f (n + 1) c = S.X₃.iCycles (n + 1) z at hc
  have hd : S.g.f n (S.X₂.d (n + 1) n c) = 0 := by
    have he := ConcreteCategory.congr_hom (S.g.comm (n + 1) n) c
    change S.X₃.d (n + 1) n (S.g.f (n + 1) c) = S.g.f n (S.X₂.d (n + 1) n c) at he
    rw [← he, hc]
    exact ConcreteCategory.congr_hom (S.X₃.iCycles_d _ _) z
  obtain ⟨b, hb⟩ := (ShortComplex.ab_exact_iff _).mp (se.map_of_exact (eval _ _ n)).exact _ hd
  change S.f.f n b = S.X₂.d (n + 1) n c at hb
  let j := (ComplexShape.down ℕ).next n
  have hb' : S.X₁.d n j b = 0 := se.d_eq_zero_of_f_eq_d_apply (n + 1) n c b hb j
  let a := S.X₁.cyclesMk b j rfl hb'
  have ha : S.X₁.iCycles n a = b := S.X₁.i_cyclesMk b j rfl hb'
  have hr : Represents G P n h (S.X₁.homologyπ n a) c :=
    ⟨z, a, hc, (congrArg (fun t => S.f.f n t) ha).trans hb, hz, rfl⟩
  exact ⟨c, (boundary_eq_of_represents G P hr).symm ▸ hr⟩

end Representatives

/-- **Long exact sequence of singular homology for a pair with coefficients.**
Let $A$ be a subspace of $X$ and $G$ an abelian group. For every $n\geq0$ the sequence
$H_{n+1}(A;G)\to H_{n+1}(X;G)\to H_{n+1}(X,A;G)\to H_n(A;G)\to H_n(X;G)\to H_n(X,A;G)$
is exact, and $H_0(X;G)\to H_0(X,A;G)$ is surjective. The degree-preserving maps come from
$A\to X$ and $(X,\varnothing)\to(X,A)$. For $h\in H_{n+1}(X,A;G)$ and $k\in H_n(A;G)$,
the connecting map sends $h$ to $k$ exactly when some chain in $X$ represents $h$ modulo $A$
and its boundary in $A$ represents $k$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, pp. 115–117 (in particular Theorem 2.16) and §2.2, p. 153. -/
theorem exact_pair_with_coefficients {X : TopCat.{u}} (A : Set X) :
    let P := TopPair.ofSubset A
    let i := fun m => ((singularHomologyFunctor _ m).obj G).map P.map
    let j := fun m => (singularHomologyEmptyPairIso _ G m).hom.app P.fst ≫
      (relativeSingularHomologyFunctor _ G m).map (TopPair.j P)
    let δ := fun m => (relativeSingularBoundary _ G m).app P
    (∀ n, (ComposableArrows.mk₅ (i (n + 1)) (j (n + 1)) (δ n) (i n) (j n)).Exact) ∧
      Function.Surjective (j 0) ∧ (∀ n h k, δ n h = k ↔ ∃ c, Represents G P n h k c) := by
  intro P i j δ
  dsimp only [j]
  simp only [← singularHomologyPairQuotientMap_eq_app_comp_j]
  let S := (singularPairShortComplexFunctor AddCommGrpCat.{u} G).obj P
  have se := singularPairShortComplex_shortExact _ G P
  refine ⟨fun n => HomologySequence.composableArrows₅_exact se (n + 1) n (by simp), ?_, ?_⟩
  · have := se.epi_g
    exact (AddCommGrpCat.epi_iff_surjective _).mp
      (epi_homologyMap_of_epi_of_not_rel S.g 0 (by simp))
  · intro n h k
    constructor
    · rintro rfl
      exact exists_representative G P n h
    · rintro ⟨c, hc⟩
      exact boundary_eq_of_represents G P hc

end AlgebraicTopology.SingularPairBoundary
