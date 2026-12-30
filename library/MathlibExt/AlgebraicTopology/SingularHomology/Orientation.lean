/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology

/-!
# Homological orientations and fundamental classes

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3,
  pp. 234–236 (local consistency, ring coefficients and fundamental classes) and p. 241
  (fundamental class for a prescribed orientation). Page numbers here are those of that edition.
-/

@[expose] public noncomputable section

open CategoryTheory Set TopologicalSpace

universe u

namespace AlgebraicTopology.HomologicalOrientation

variable (R : Type u) [Ring R] (M : TopCat.{u}) (n : ℕ)

-- The complement reverses the inclusion; relative homology itself is covariant.
abbrev atSet (B : Set M) : ModuleCat R :=
  (relativeSingularHomologyFunctor.{u} (ModuleCat R) (ModuleCat.of R R) n).obj
    (TopPair.ofSubset (X := M) Bᶜ)

private def inclusionPair {B V : Set M} (h : B ⊆ V) :
    TopPair.ofSubset (X := M) Vᶜ ⟶ TopPair.ofSubset (X := M) Bᶜ :=
  TopPair.ofHom (𝟙 M) (TopCat.ofHom (ContinuousMap.inclusion (compl_subset_compl.mpr h))) rfl

/-- **Restriction of local homology.** For a space $M$, a ring $R$ with identity, a degree
$n\ge0$, and $B\subseteq V\subseteq M$, the inclusion of complement pairs gives a map
$H_n(M,M\setminus V;R)\to H_n(M,M\setminus B;R)$. The ring need not be commutative; the
source's case of a commutative ring is a special case.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 234–235, for restrictions from coordinate balls to points;
the nested-set form uses the same inclusions of pairs. -/
@[no_expose] def restrict {B V : Set M} (h : B ⊆ V) : atSet R M n V ⟶ atSet R M n B :=
  (relativeSingularHomologyFunctor.{u} (ModuleCat R) (ModuleCat.of R R) n).map (inclusionPair M h)

lemma restrict_comp {A B V : Set M} (hab : A ⊆ B) (hbv : B ⊆ V) :
    restrict R M n hbv ≫ restrict R M n hab = restrict R M n (hab.trans hbv) :=
  ((relativeSingularHomologyFunctor.{u} (ModuleCat R) (ModuleCat.of R R) n).map_comp
    (inclusionPair M hbv) (inclusionPair M hab)).symm

abbrev localize (B : Set M) :=
  singularHomologyPairQuotientMap (ModuleCat R) (ModuleCat.of R R) (TopPair.ofSubset (X := M) Bᶜ) n

set_option backward.isDefEq.respectTransparency false in
lemma localize_restrict {B V : Set M} (h : B ⊆ V) :
    localize R M n V ≫ restrict R M n h = localize R M n B := by
  have e := singularHomologyPairQuotientMap_naturality (ModuleCat R) (ModuleCat.of R R) n
    (inclusionPair M h)
  let F := (singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj (ModuleCat.of R R)
  change _ = F.map (𝟙 M) ≫ _ at e
  rw [F.map_id M, Category.id_comp] at e
  exact e

variable {M n} in
abbrev chartBall {U : Opens M} (e : U ≃ₜ EuclideanSpace ℝ (Fin n)) (x : U) (r : ℝ) : Set M :=
  Subtype.val '' (e ⁻¹' Metric.ball (e x) r)

-- The ball condition already includes the existence of a Euclidean chart at each point.
/-- **Homological orientation of a manifold.** For a space $M$, dimension $n\ge0$
and a ring $R$ with identity, an $R$-orientation assigns to each $x$ a class
$\mu_x\in H_n(M,M\setminus\{x\};R)$ for which $s\mapsto s\mu_x$ is a bijection from $R$.
At each $x$ there must be an open neighborhood homeomorphic to $\mathbb R^n$ and an open ball
of positive finite radius centered at $x$ in those coordinates. On this ball $B$, all the
$\mu_y$ are restrictions of a single class in $H_n(M,M\setminus B;R)$. The chart condition
requires $M$ to be locally Euclidean of dimension $n$. Neither Hausdorffness nor
commutativity of $R$ is assumed; the source's definition, for a Hausdorff manifold and a
commutative ring, is the special case.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 234–235, definitions of orientation and $R$-orientation. -/
@[ext] structure Orientation where
  localClass : (x : M) → atSet R M n {x}
  basisAt (x : M) : Function.Bijective (fun s : R => s • localClass x)
  consistent (x : M) : ∃ (U : Opens M) (hx : x ∈ U) (e : U ≃ₜ EuclideanSpace ℝ (Fin n))
      (r : ℝ) (_ : 0 < r) (b : atSet R M n (chartBall e ⟨x, hx⟩ r)),
      ∀ (y : M) (hy : y ∈ chartBall e ⟨x, hx⟩ r),
        (restrict R M n (singleton_subset_iff.mpr hy)).hom b = localClass y

/-- **Orientability with ring coefficients.** For a space $M$, a dimension $n\ge0$ and a ring
$R$ with identity, $R$-orientability means that a locally consistent choice of generators of
the local $R$-homology modules exists; by the chart condition of an orientation this forces
$M$ to be locally Euclidean of dimension $n$. With $R=\mathbb Z$ this is ordinary
orientability. The source's notion, for a Hausdorff topological manifold and a commutative
ring, is the special case.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 234–235. -/
abbrev IsOrientable := Nonempty (Orientation R M n)

variable {R M n}

/-- **Fundamental class for a prescribed orientation.** For a space $M$ with an
$R$-orientation $o$ in dimension $n$ over a ring $R$ with identity (so $M$ is locally
Euclidean of dimension $n$), a class $c\in H_n(M;R)$ is fundamental for $o$ if at every
point $x$ its image in $H_n(M,M\setminus\{x\};R)$ equals the local generator chosen by $o$.
Neither connectedness nor nonemptiness is required, and neither compactness, Hausdorffness nor
commutativity of $R$ is assumed; the source's definition, for a closed (compact Hausdorff)
manifold and a commutative ring, is the special case.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 236 following Theorem 3.26 and p. 241 at Theorem 3.30, for a
fundamental class and its induced local orientations. -/
def IsFundamentalClass (o : Orientation R M n)
    (c : ((singularHomologyFunctor.{u} (ModuleCat R) n).obj (ModuleCat.of R R)).obj M) : Prop :=
  ∀ x : M, (localize R M n {x}).hom c = o.localClass x

/-- **Orientation induced by a global homology class.** Let $M$ be a space covered by open
neighborhoods homeomorphic to $\mathbb R^n$, and let $R$ be a ring with identity. If
$c\in H_n(M;R)$ restricts at each point $x$ to an $R$-basis element of
$H_n(M,M\setminus\{x\};R)$, its local images form an $R$-orientation of $M$. The source's
case of a Hausdorff manifold and a commutative ring is a special case.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 236, discussion following Theorem 3.26. -/
@[no_expose] def ofGlobalClass
    (charts : ∀ x : M, ∃ U : Opens M, x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)))
    (c : ((singularHomologyFunctor.{u} (ModuleCat R) n).obj (ModuleCat.of R R)).obj M)
    (hc : ∀ x : M, Function.Bijective (fun s : R => s • (localize R M n {x}).hom c)) :
    Orientation R M n where
  localClass x := (localize R M n {x}).hom c
  basisAt := hc
  consistent x := by
    obtain ⟨U, hx, ⟨e⟩⟩ := charts x
    let B := chartBall e ⟨x, hx⟩ 1
    refine ⟨U, hx, e, 1, zero_lt_one, (localize R M n B).hom c, ?_⟩
    intro y hy
    exact ConcreteCategory.congr_hom (localize_restrict R M n (singleton_subset_iff.mpr hy)) c

/-- **A fundamental class determines its orientation.** On a space $M$, in dimension $n$
and over a ring $R$ with identity, if a homology class in degree $n$
is fundamental for each of two $R$-orientations, the orientations agree. The source's case
of a closed (compact Hausdorff) manifold and a commutative ring is a special case.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 236, for the local orientation assigned by a fundamental class;
the uniqueness formulation is derived here. -/
theorem eq_of_isFundamentalClass {o₁ o₂ : Orientation R M n}
    {c : ((singularHomologyFunctor.{u} (ModuleCat R) n).obj (ModuleCat.of R R)).obj M}
    (h₁ : IsFundamentalClass o₁ c) (h₂ : IsFundamentalClass o₂ c) : o₁ = o₂ := by
  ext x
  exact (h₁ x).symm.trans (h₂ x)

/-- **Criterion for a class to induce an orientation.** Let $M$ be a space covered by open
neighborhoods homeomorphic to $\mathbb R^n$ and $c\in H_n(M;R)$, for a ring $R$ with
identity. There is a unique $R$-orientation for which $c$ is fundamental if and only if its
local image at every point is a basis element of the local homology module. The source's case
of a closed (compact Hausdorff) manifold and a commutative ring is a special case.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 236 after Theorem 3.26, for the orientation given by the local
images; the unique-existence formulation is derived here. -/
theorem existsUnique_orientation_iff
    (charts : ∀ x : M, ∃ U : Opens M, x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)))
    (c : ((singularHomologyFunctor.{u} (ModuleCat R) n).obj (ModuleCat.of R R)).obj M) :
    (∃! o : Orientation R M n, IsFundamentalClass o c) ↔
      ∀ x : M, Function.Bijective (fun s : R => s • (localize R M n {x}).hom c) := by
  constructor
  · rintro ⟨o, ho, _⟩ x
    rw [ho x]
    exact o.basisAt x
  · intro hc
    refine ⟨ofGlobalClass charts c hc, fun _ => rfl, ?_⟩
    exact fun o ho => eq_of_isFundamentalClass ho (fun _ => rfl)

end AlgebraicTopology.HomologicalOrientation
