/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.OfQuotient
public import MathlibExt.Algebra.Category.ModuleCat.Topology.Homology
public import Mathlib.Topology.Algebra.Group.Quotient
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.H1Iso
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.InflationRestriction

import Mathlib.Tactic.Group

/-!
# Inflation and restriction in degree one

Let `G` be a group with a topology, `H` a normal subgroup of `G`, and `M` a group with a topology on
which `G` acts by group automorphisms; `M` is written multiplicatively and need not be abelian.
This file defines

* `ContinuousCohomology.nonabelianOneCocycles G M`: the continuous maps `a : G → M` with
  `a (g * g') = a g * g • a g'` (for a monoid `G`);
* `ContinuousCohomology.nonabelianCohomologous G M`: the relation `a' g = m⁻¹ * a g * g • m` on
  them; the quotient by it is the pointed set `H¹_cont(G, M)`, pointed by the class of the trivial
  cocycle;
* `ContinuousCohomology.nonabelianInflation H`: inflation `H¹_cont(G ⧸ H, M^H) → H¹_cont(G, M)`,
  for Mathlib's action of `G ⧸ H` on the fixed points `M^H = FixedPoints.subgroup H M`;
* `ContinuousCohomology.nonabelianRestriction H`: restriction `H¹_cont(G, M) → H¹_cont(H, M)`, for
  any subgroup `H`,

and proves `ContinuousCohomology.inflation_restriction_exact_one`:

* inflation has trivial kernel, and restriction sends every inflated class to the trivial class;
* if the multiplication of `M` is continuous and every orbit map `g ↦ g • m` is continuous, every
  class that restricts to the trivial class is inflated;
* if `G` is a topological group and `A` a topological representation of `G` over a commutative
  topological ring `k` on which `G` acts jointly continuously, then in Mathlib's continuous
  cohomology the inflation map `ContinuousCohomology.inflation H A 1` is injective and its range is
  the kernel of the restriction map `ContinuousCohomology.restriction H A 1`.
-/

-- The pointed sets are new: Mathlib's `groupCohomology` and `continuousCohomology` take
-- coefficients in a module, and `groupCohomology.H1InfRes_exact` is the degree-one sequence for
-- representations of discrete groups. For coefficients in a module the last item reuses Mathlib's
-- continuous cohomology and the inflation and restriction maps of `InflationRestriction.lean`,
-- computed on cocycles through `ContinuousCohomology.h1Equiv`.

public section

set_option autoImplicit false

universe u u' v w

open CategoryTheory

namespace ContinuousCohomology

section Nonabelian

variable (G : Type v) (M : Type w) [Monoid G] [TopologicalSpace G] [Group M] [TopologicalSpace M]
  [MulDistribMulAction G M]

/-- **Continuous non-abelian 1-cocycles.** Let $G$ be a monoid and $M$ a group, both with a
topology, and let $G$ act on $M$ by monoid endomorphisms, written $m \mapsto g \cdot m$. The
continuous non-abelian $1$-cocycles of $G$ with values in $M$ are the continuous maps
$a \colon G \to M$, written $g \mapsto a_g$, with $a_{g g'} = a_g \, (g \cdot a_{g'})$ for all
$g, g' \in G$. Here $M$ is written multiplicatively and need not be abelian.

The page takes $G$ and $M$ to be topological groups, with a continuous action of $G$ on $M$ by group
automorphisms; the definition does not require $G$ to be a group, $G$ or $M$ to be a topological
group, or the action to be continuous.

Source: as defined on the repository page [Inflation–restriction in degree one for continuous
cocycles](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/NumberTheory/algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/period-rings/sen-theory/inflation-restriction-in-degree-one-for-continuous-cocycles.md),
which credits J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft
(PDF of 2022-05-26), §1.5, p. 44 (restriction and inflation for a closed normal subgroup of a
topological group) (not read; unverified), and O. Brinon and B. Conrad, *CMI summer school notes on
p-adic Hodge theory* (preliminary version, 2009), §14.1, p. 234 (the left exact sequence for
$\mathrm{GL}_d$ and Serre's conventions for non-abelian $H^1$) (not read; unverified). -/
def nonabelianOneCocycles : Set C(G, M) :=
  {a | ∀ g g' : G, a (g * g') = a g * g • a g'}

variable {G M}

theorem mem_nonabelianOneCocycles_iff (a : C(G, M)) :
    a ∈ nonabelianOneCocycles G M ↔ ∀ g g' : G, a (g * g') = a g * g • a g' :=
  Iff.rfl

theorem one_mem_nonabelianOneCocycles : (1 : C(G, M)) ∈ nonabelianOneCocycles G M := by
  intro g g'
  simp

theorem nonabelianOneCocycles_apply_one (a : nonabelianOneCocycles G M) : a.1 1 = 1 := by
  have h := a.2 1 1
  rw [one_mul, one_smul] at h
  exact mul_left_cancel (a := a.1 1) (by rw [mul_one]; exact h.symm)

variable (G M) in
/-- **Cohomologous continuous non-abelian 1-cocycles.** Let $G$ be a monoid and $M$ a group, both
with a topology, and let $G$ act on $M$ by monoid endomorphisms, written $m \mapsto g \cdot m$. Two
continuous non-abelian $1$-cocycles $a$ and $a'$ of $G$ with values in $M$, continuous maps
$g \mapsto a_g$ with $a_{g g'} = a_g \, (g \cdot a_{g'})$, are cohomologous when there is an
$m \in M$ with $a'_g = m^{-1} a_g \, (g \cdot m)$ for all $g \in G$; this is an equivalence
relation. The set of its classes is the degree-one continuous cohomology
$H^1_{\mathrm{cont}}(G, M)$, a set pointed by the class of the trivial cocycle $g \mapsto 1$.

The page takes $G$ and $M$ to be topological groups, with a continuous action of $G$ on $M$ by group
automorphisms; the definition does not require $G$ to be a group, $G$ or $M$ to be a topological
group, or the action to be continuous.

Source: as defined on the repository page [Inflation–restriction in degree one for continuous
cocycles](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/NumberTheory/algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/period-rings/sen-theory/inflation-restriction-in-degree-one-for-continuous-cocycles.md),
which credits J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft
(PDF of 2022-05-26), §1.5, p. 44 (restriction and inflation for a closed normal subgroup of a
topological group) (not read; unverified), and O. Brinon and B. Conrad, *CMI summer school notes on
p-adic Hodge theory* (preliminary version, 2009), §14.1, p. 234 (the left exact sequence for
$\mathrm{GL}_d$ and Serre's conventions for non-abelian $H^1$) (not read; unverified). -/
def nonabelianCohomologous : Setoid (nonabelianOneCocycles G M) where
  r a b := ∃ m : M, ∀ g : G, b.1 g = m⁻¹ * a.1 g * g • m
  iseqv :=
    { refl := fun a ↦ ⟨1, fun g ↦ by simp⟩
      symm := by
        rintro a b ⟨m, hm⟩
        refine ⟨m⁻¹, fun g ↦ ?_⟩
        rw [hm g, inv_inv, smul_inv']
        group
      trans := by
        rintro a b c ⟨m, hm⟩ ⟨n, hn⟩
        refine ⟨m * n, fun g ↦ ?_⟩
        rw [hn g, hm g, smul_mul', mul_inv_rev]
        group }

theorem mk_eq_mk_iff_nonabelianCohomologous (a b : nonabelianOneCocycles G M) :
    Quotient.mk (nonabelianCohomologous G M) a = Quotient.mk (nonabelianCohomologous G M) b ↔
      ∃ m : M, ∀ g : G, b.1 g = m⁻¹ * a.1 g * g • m :=
  Quotient.eq

instance : One (Quotient (nonabelianCohomologous G M)) :=
  ⟨Quotient.mk _ ⟨1, one_mem_nonabelianOneCocycles⟩⟩

theorem one_eq_mk_nonabelianCohomologous :
    (1 : Quotient (nonabelianCohomologous G M)) =
      Quotient.mk _ ⟨1, one_mem_nonabelianOneCocycles⟩ :=
  rfl

section Group

variable {G : Type v} [Group G] [TopologicalSpace G] {M : Type w} [Group M] [TopologicalSpace M]
  [MulDistribMulAction G M]

-- The inflation `g ↦ a (g H)` of a continuous map `a : G ⧸ H → M^H`, as a map to `M`.
private def inflationMap (H : Subgroup G) (a : C(G ⧸ H, FixedPoints.subgroup H M)) :
    C(G, M) :=
  ⟨fun g ↦ (a (g : G ⧸ H) : M),
    continuous_subtype_val.comp (a.continuous.comp QuotientGroup.continuous_mk)⟩

private theorem inflationMap_mem (H : Subgroup G) [H.Normal]
    (a : nonabelianOneCocycles (G ⧸ H) (FixedPoints.subgroup H M)) :
    inflationMap H a.1 ∈ nonabelianOneCocycles G M := by
  intro g g'
  have h := a.2 (g : G ⧸ H) (g' : G ⧸ H)
  change ((a.1 ((g * g' : G) : G ⧸ H)) : M) = (a.1 (g : G ⧸ H) : M) * g • (a.1 (g' : G ⧸ H) : M)
  rw [QuotientGroup.mk_mul, h]
  rfl

-- The restriction of a continuous map `a : G → M` to the subgroup `H`.
private def restrictionMap (H : Subgroup G) (a : C(G, M)) : C(H, M) :=
  a.comp ⟨Subtype.val, continuous_subtype_val⟩

private theorem restrictionMap_mem (H : Subgroup G) (a : nonabelianOneCocycles G M) :
    restrictionMap H a.1 ∈ nonabelianOneCocycles H M :=
  fun h h' ↦ a.2 h h'

/-- **Inflation in degree one.** Let $G$ be a group with a topology, $H$ a normal subgroup of $G$,
and $M$ a group with a topology on which $G$ acts by group automorphisms, written
$m \mapsto g \cdot m$. Let $M^H$ be the subgroup of the elements of $M$ fixed by $H$, with the
subspace topology, and let the quotient group $G/H$, with the quotient topology, act on it by
$gH \cdot m = g \cdot m$. For the pointed sets $H^1_{\mathrm{cont}}$ of classes of continuous
non-abelian $1$-cocycles (continuous maps $a$ with $a_{x y} = a_x \, (x \cdot a_y)$, modulo
$a'_x = m^{-1} a_x \, (x \cdot m)$), inflation
$H^1_{\mathrm{cont}}(G/H, M^H) \to H^1_{\mathrm{cont}}(G, M)$ sends the class of a cocycle $a$ of
$G/H$ to the class of $g \mapsto a_{gH}$.

The page takes $G$ and $M$ to be topological groups, $H$ to be closed, and the action to be
continuous; the definition does not require them.

Source: as defined on the repository page [Inflation–restriction in degree one for continuous
cocycles](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/NumberTheory/algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/period-rings/sen-theory/inflation-restriction-in-degree-one-for-continuous-cocycles.md),
which credits J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft
(PDF of 2022-05-26), §1.5, p. 44 (restriction and inflation for a closed normal subgroup of a
topological group) (not read; unverified), and O. Brinon and B. Conrad, *CMI summer school notes on
p-adic Hodge theory* (preliminary version, 2009), §14.1, p. 234 (the left exact sequence for
$\mathrm{GL}_d$ and Serre's conventions for non-abelian $H^1$) (not read; unverified). -/
def nonabelianInflation (H : Subgroup G) [H.Normal] :
    Quotient (nonabelianCohomologous (G ⧸ H) (FixedPoints.subgroup H M)) →
      Quotient (nonabelianCohomologous G M) :=
  Quotient.map (fun a ↦ ⟨inflationMap H a.1, inflationMap_mem H a⟩) (by
    rintro a b ⟨m, hm⟩
    exact ⟨(m : M), fun g ↦ congrArg Subtype.val (hm (g : G ⧸ H))⟩)

/-- **Restriction in degree one.** Let $G$ be a group with a topology, $H$ a subgroup of $G$ with
the subspace topology, and $M$ a group with a topology on which $G$ acts by group automorphisms,
written $m \mapsto g \cdot m$, so that $H$ acts on $M$ by restriction. For the pointed sets
$H^1_{\mathrm{cont}}$ of classes of continuous non-abelian $1$-cocycles (continuous maps $a$ with
$a_{x y} = a_x \, (x \cdot a_y)$, modulo $a'_x = m^{-1} a_x \, (x \cdot m)$), restriction
$H^1_{\mathrm{cont}}(G, M) \to H^1_{\mathrm{cont}}(H, M)$ sends the class of a cocycle $a$ of $G$ to
the class of its restriction $h \mapsto a_h$ to $H$.

The page takes $G$ and $M$ to be topological groups, $H$ to be closed and normal, and the action to
be continuous; the definition does not require them.

Source: as defined on the repository page [Inflation–restriction in degree one for continuous
cocycles](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/NumberTheory/algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/period-rings/sen-theory/inflation-restriction-in-degree-one-for-continuous-cocycles.md),
which credits J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft
(PDF of 2022-05-26), §1.5, p. 44 (restriction and inflation for a closed normal subgroup of a
topological group) (not read; unverified), and O. Brinon and B. Conrad, *CMI summer school notes on
p-adic Hodge theory* (preliminary version, 2009), §14.1, p. 234 (the left exact sequence for
$\mathrm{GL}_d$ and Serre's conventions for non-abelian $H^1$) (not read; unverified). -/
def nonabelianRestriction (H : Subgroup G) :
    Quotient (nonabelianCohomologous G M) → Quotient (nonabelianCohomologous H M) :=
  Quotient.map (fun a ↦ ⟨restrictionMap H a.1, restrictionMap_mem H a⟩) (by
    rintro a b ⟨m, hm⟩
    exact ⟨m, fun h ↦ hm h⟩)

theorem nonabelianInflation_mk (H : Subgroup G) [H.Normal]
    (a : nonabelianOneCocycles (G ⧸ H) (FixedPoints.subgroup H M))
    (b : nonabelianOneCocycles G M) (hb : ∀ g : G, b.1 g = (a.1 (g : G ⧸ H) : M)) :
    nonabelianInflation H (Quotient.mk _ a) = Quotient.mk _ b := by
  have e : (⟨inflationMap H a.1, inflationMap_mem H a⟩ : nonabelianOneCocycles G M) = b :=
    Subtype.ext (ContinuousMap.ext fun g ↦ (hb g).symm)
  rw [← e]
  rfl

theorem nonabelianRestriction_mk (H : Subgroup G) (a : nonabelianOneCocycles G M)
    (b : nonabelianOneCocycles H M) (hb : ∀ h : H, b.1 h = a.1 h) :
    nonabelianRestriction H (Quotient.mk _ a) = Quotient.mk _ b := by
  have e : (⟨restrictionMap H a.1, restrictionMap_mem H a⟩ : nonabelianOneCocycles H M) = b :=
    Subtype.ext (ContinuousMap.ext fun h ↦ (hb h).symm)
  rw [← e]
  rfl

-- Item 1: inflation has trivial kernel.
private theorem nonabelianInflation_eq_one (H : Subgroup G) [H.Normal]
    (x : Quotient (nonabelianCohomologous (G ⧸ H) (FixedPoints.subgroup H M)))
    (hx : nonabelianInflation H x = 1) : x = 1 := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  rw [nonabelianInflation_mk H a ⟨inflationMap H a.1, inflationMap_mem H a⟩ (fun _ ↦ rfl),
    one_eq_mk_nonabelianCohomologous, mk_eq_mk_iff_nonabelianCohomologous] at hx
  obtain ⟨m, hm⟩ := hx
  have hfix : m ∈ FixedPoints.subgroup H M := by
    intro h
    have e := hm h
    change (1 : M) = m⁻¹ * (a.1 ((h : G) : G ⧸ H) : M) * (h : G) • m at e
    rw [(QuotientGroup.eq_one_iff (h : G)).2 h.2, nonabelianOneCocycles_apply_one] at e
    have e' : (h : G) • m = m := by
      have := congrArg (m * ·) e
      simpa using this.symm
    exact e'
  rw [one_eq_mk_nonabelianCohomologous, mk_eq_mk_iff_nonabelianCohomologous]
  refine ⟨⟨m, hfix⟩, fun q ↦ ?_⟩
  induction q using QuotientGroup.induction_on with
  | H g =>
    apply Subtype.ext
    exact hm g

-- Item 2, first half: restriction kills the image of inflation.
private theorem nonabelianRestriction_nonabelianInflation (H : Subgroup G) [H.Normal]
    (x : Quotient (nonabelianCohomologous (G ⧸ H) (FixedPoints.subgroup H M))) :
    nonabelianRestriction H (nonabelianInflation H x) = 1 := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  rw [nonabelianInflation_mk H a ⟨inflationMap H a.1, inflationMap_mem H a⟩ (fun _ ↦ rfl),
    nonabelianRestriction_mk H _ ⟨1, one_mem_nonabelianOneCocycles⟩ ?_]
  · rfl
  · intro h
    change (1 : M) = (a.1 ((h : G) : G ⧸ H) : M)
    rw [(QuotientGroup.eq_one_iff (h : G)).2 h.2, nonabelianOneCocycles_apply_one]
    rfl

-- Item 2, second half: a class that restricts to the trivial class is inflated.
private theorem exists_nonabelianInflation_eq [ContinuousMul M] (H : Subgroup G) [H.Normal]
    (hcont : ∀ m : M, Continuous fun g : G ↦ g • m) (y : Quotient (nonabelianCohomologous G M))
    (hy : nonabelianRestriction H y = 1) : ∃ x, nonabelianInflation H x = y := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep y
  rw [nonabelianRestriction_mk H a ⟨restrictionMap H a.1, restrictionMap_mem H a⟩ (fun _ ↦ rfl),
    one_eq_mk_nonabelianCohomologous, mk_eq_mk_iff_nonabelianCohomologous] at hy
  obtain ⟨m, hm⟩ := hy
  -- the cohomologous cocycle `b g = m⁻¹ * a g * g • m`, trivial on `H`
  let b : C(G, M) := ⟨fun g ↦ m⁻¹ * a.1 g * g • m,
    (continuous_const.mul a.1.continuous).mul (hcont m)⟩
  have hb : b ∈ nonabelianOneCocycles G M := by
    intro g g'
    change m⁻¹ * a.1 (g * g') * (g * g') • m =
      m⁻¹ * a.1 g * g • m * g • (m⁻¹ * a.1 g' * g' • m)
    rw [a.2 g g', smul_mul', smul_mul', smul_inv', mul_smul]
    group
  have hbH : ∀ h ∈ H, b h = 1 := fun h hh ↦ (hm ⟨h, hh⟩).symm
  have hbc : ∀ g : G, ∀ h ∈ H, b (g * h) = b g := by
    intro g h hh
    rw [hb g h, hbH h hh, smul_one, mul_one]
  have hbfix : ∀ g : G, b g ∈ FixedPoints.subgroup H M := by
    intro g h
    have e1 : b ((h : G) * g) = (h : G) • b g := by rw [hb, hbH _ h.2, one_mul]
    have e2 : b ((h : G) * g) = b g := by
      rw [show (h : G) * g = g * (g⁻¹ * h * g) by group]
      exact hbc g _ (‹H.Normal›.conj_mem' (h : G) h.2 g)
    exact e1.symm.trans e2
  -- `b` descends to a continuous map `G ⧸ H → M^H`
  let c₀ : G ⧸ H → FixedPoints.subgroup H M := fun q ↦
    Quotient.liftOn' q (fun g ↦ (⟨b g, hbfix g⟩ : FixedPoints.subgroup H M)) (by
      intro g g' hgg'
      apply Subtype.ext
      change b g = b g'
      rw [show g' = g * (g⁻¹ * g') by group]
      exact (hbc g _ (QuotientGroup.leftRel_apply.1 hgg')).symm)
  have hc₀ : Continuous c₀ :=
    (QuotientGroup.isQuotientMap_mk H).continuous_iff.2
      (Continuous.subtype_mk b.continuous _)
  let c : C(G ⧸ H, FixedPoints.subgroup H M) := ⟨c₀, hc₀⟩
  have hc : c ∈ nonabelianOneCocycles (G ⧸ H) (FixedPoints.subgroup H M) := by
    intro q q'
    induction q using QuotientGroup.induction_on with
    | H g =>
      induction q' using QuotientGroup.induction_on with
      | H g' =>
        apply Subtype.ext
        exact hb g g'
  refine ⟨Quotient.mk _ ⟨c, hc⟩, ?_⟩
  rw [nonabelianInflation_mk H ⟨c, hc⟩ ⟨b, hb⟩ (fun _ ↦ rfl), mk_eq_mk_iff_nonabelianCohomologous]
  refine ⟨m⁻¹, fun g ↦ ?_⟩
  change a.1 g = m⁻¹⁻¹ * (m⁻¹ * a.1 g * g • m) * g • m⁻¹
  rw [smul_inv']
  group

end Group

end Nonabelian

section Abelian

open TopRep

variable {k : Type u} [CommRing k] [TopologicalSpace k]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

-- The compatible pair of inflation: the projection `G → G ⧸ H` and the inclusion `A^H → A`.
private abbrev inflationHom (H : Subgroup G) [H.Normal] : G →ₜ* G ⧸ H :=
  ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩

private noncomputable abbrev inflationCoeff (H : Subgroup G) [H.Normal] (A : TopRep k G) :
    TopRep.res (inflationHom H) (A.quotientToInvariants H) ⟶ A :=
  TopRep.ofHom ⟨Submodule.subtypeL
    (Representation.invariants (A.ρ.toRepresentation.comp H.subtype)), fun _ ↦ by
      ext
      rfl⟩

-- The compatible pair of restriction: the inclusion `H → G` and the identity of `A`.
private abbrev restrictionHom (H : Subgroup G) : H →ₜ* G :=
  ⟨H.subtype, continuous_subtype_val⟩

-- Inflation of the class of a cycle is the class of the inflated cycle (this instance of
-- `π_map` is stated once: elaborating it is expensive).
private theorem inflation_π (H : Subgroup G) [H.Normal] (A : TopRep k G)
    (z : cocycles (A.quotientToInvariants H) 1) :
    (inflation H A 1).hom ((π (A.quotientToInvariants H) 1).hom z) =
      (π A 1).hom ((cocyclesMap (inflationHom H) (inflationCoeff H A) 1).hom z) :=
  ConcreteCategory.congr_hom (π_map _ _ 1) z

-- Restriction of the class of a cycle is the class of the restricted cycle (stated once, as
-- above).
private theorem restriction_π (H : Subgroup G) (A : TopRep k G) (z : cocycles A 1) :
    (restriction H A 1).hom ((π A 1).hom z) =
      (π (TopRep.res H.subtype A) 1).hom ((cocyclesMap (restrictionHom H) (𝟙 _) 1).hom z) :=
  ConcreteCategory.congr_hom (π_map _ _ 1) z

-- Item 3, injectivity: inflation is injective in degree one.
private theorem inflation_one_injective (H : Subgroup G) [H.Normal] (A : TopRep k G)
    (hA : Continuous fun p : G × A ↦ A.ρ p.1 p.2) :
    Function.Injective (inflation H A 1).hom := by
  have hQ : Continuous fun p : (G ⧸ H) × A.quotientToInvariants H ↦
      (A.quotientToInvariants H).ρ p.1 p.2 := by
    rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
    exact Continuous.subtype_mk
      (hA.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨z, rfl⟩ : ∃ z, (π (A.quotientToInvariants H) 1).hom z = c :=
    (homogeneousCochains (A.quotientToInvariants H)).homologyπ_surjective 0 1 (by simp) c
  rw [inflation_π, ← (h1Equiv hA).map_eq_zero_iff, h1Equiv_π_apply hA,
    Submodule.Quotient.mk_eq_zero] at hc
  obtain ⟨m, hm⟩ := (mem_oneCoboundaries_iff A _).1 (Submodule.mem_comap.1 hc)
  -- the inflated cocycle is `g ↦ σ 1 (g H)`, for the homogeneous cocycle `σ` of `z`
  have hw : ∀ g : G,
      Subtype.val ((((homogeneousCochains (A.quotientToInvariants H)).iCycles 1).hom z).1 1
        (g : G ⧸ H)) = A.ρ g m - m := fun g ↦ by
    rw [← hm g]
    exact (congrArg (fun σ ↦ σ.1 1 g) (ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (cochainsMap (inflationHom H) (inflationCoeff H A)) 1)
      z)).symm
  have h0 : ((oneCocyclesEquiv hQ ⟨_, iCycles_mem_ker (A.quotientToInvariants H) z⟩ :
      oneCocycles (A.quotientToInvariants H)) : C(G ⧸ H, A.quotientToInvariants H)) 1 = 0 := by
    simpa using (mem_oneCocycles_iff _ _).1 (Subtype.prop
      (oneCocyclesEquiv hQ ⟨_, iCycles_mem_ker (A.quotientToInvariants H) z⟩)) 1 1
  have hfix : m ∈ Representation.invariants (A.ρ.toRepresentation.comp H.subtype) := by
    intro h
    have e := hw h
    rw [(QuotientGroup.eq_one_iff (h : G)).2 h.2] at e
    have e0 : Subtype.val ((((homogeneousCochains (A.quotientToInvariants H)).iCycles 1).hom z).1
        1 1) = (0 : A) := congrArg Subtype.val h0
    rw [e0] at e
    exact (sub_eq_zero.1 e.symm)
  rw [← (h1Equiv hQ).map_eq_zero_iff, h1Equiv_π_apply hQ, Submodule.Quotient.mk_eq_zero]
  refine Submodule.mem_comap.2 ((mem_oneCoboundaries_iff _ _).2 ⟨⟨m, hfix⟩, fun q ↦ ?_⟩)
  induction q using QuotientGroup.induction_on with
  | H g =>
    apply Subtype.ext
    exact hw g

-- Item 3, first half of exactness: restriction kills the image of inflation.
private theorem restriction_inflation_one (H : Subgroup G) [H.Normal] (A : TopRep k G)
    (hA : Continuous fun p : G × A ↦ A.ρ p.1 p.2)
    (c : continuousCohomology 1 (A.quotientToInvariants H)) :
    (restriction H A 1).hom ((inflation H A 1).hom c) = 0 := by
  have hQ : Continuous fun p : (G ⧸ H) × A.quotientToInvariants H ↦
      (A.quotientToInvariants H).ρ p.1 p.2 := by
    rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
    exact Continuous.subtype_mk
      (hA.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  have hH : Continuous fun p : H × TopRep.res H.subtype A ↦ (TopRep.res H.subtype A).ρ p.1 p.2 :=
    hA.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨z, rfl⟩ : ∃ z, (π (A.quotientToInvariants H) 1).hom z = c :=
    (homogeneousCochains (A.quotientToInvariants H)).homologyπ_surjective 0 1 (by simp) c
  rw [inflation_π, restriction_π, ← (h1Equiv hH).map_eq_zero_iff, h1Equiv_π_apply hH,
    Submodule.Quotient.mk_eq_zero]
  refine Submodule.mem_comap.2 ((mem_oneCoboundaries_iff _ _).2 ⟨0, fun h ↦ ?_⟩)
  have h0 : ((oneCocyclesEquiv hQ ⟨_, iCycles_mem_ker (A.quotientToInvariants H) z⟩ :
      oneCocycles (A.quotientToInvariants H)) : C(G ⧸ H, A.quotientToInvariants H)) 1 = 0 := by
    simpa using (mem_oneCocycles_iff _ _).1 (Subtype.prop
      (oneCocyclesEquiv hQ ⟨_, iCycles_mem_ker (A.quotientToInvariants H) z⟩)) 1 1
  have e1 := congrArg (fun σ ↦ σ.1 1 h) (ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap (restrictionHom H) (𝟙 _)) 1)
    ((cocyclesMap (inflationHom H) (inflationCoeff H A) 1).hom z))
  have e2 := congrArg (fun σ ↦ σ.1 1 (h : G)) (ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap (inflationHom H) (inflationCoeff H A)) 1) z)
  have e4 : Subtype.val ((((homogeneousCochains (A.quotientToInvariants H)).iCycles 1).hom z).1
      1 ((h : G) : G ⧸ H)) = (0 : A) := by
    rw [(QuotientGroup.eq_one_iff (h : G)).2 h.2]
    exact congrArg Subtype.val h0
  simp only [map_zero, sub_zero]
  exact e1.trans (e2.trans e4)

-- Item 3, second half of exactness: a class that restricts to zero is inflated.
private theorem exists_inflation_one_eq (H : Subgroup G) [H.Normal] (A : TopRep k G)
    (hA : Continuous fun p : G × A ↦ A.ρ p.1 p.2) (c : continuousCohomology 1 A)
    (hc : (restriction H A 1).hom c = 0) : ∃ x, (inflation H A 1).hom x = c := by
  have hQ : Continuous fun p : (G ⧸ H) × A.quotientToInvariants H ↦
      (A.quotientToInvariants H).ρ p.1 p.2 := by
    rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
    exact Continuous.subtype_mk
      (hA.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  have hH : Continuous fun p : H × TopRep.res H.subtype A ↦ (TopRep.res H.subtype A).ρ p.1 p.2 :=
    hA.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨z, rfl⟩ : ∃ z, (π A 1).hom z = c :=
    (homogeneousCochains A).homologyπ_surjective 0 1 (by simp) c
  -- the inhomogeneous cocycle `a` of `z`
  set a : oneCocycles A := oneCocyclesEquiv hA ⟨_, iCycles_mem_ker A z⟩ with ha
  rw [restriction_π, ← (h1Equiv hH).map_eq_zero_iff, h1Equiv_π_apply hH,
    Submodule.Quotient.mk_eq_zero] at hc
  obtain ⟨m, hm⟩ := (mem_oneCoboundaries_iff _ _).1 (Submodule.mem_comap.1 hc)
  have haH : ∀ h : H, (a : C(G, A)) h = A.ρ h m - m := fun h ↦
    (congrArg (fun σ ↦ σ.1 1 h) (ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (cochainsMap (restrictionHom H) (𝟙 _)) 1) z)).symm.trans
      (hm h)
  -- the cohomologous cocycle `b = a - (g ↦ g • m - m)`, zero on `H`
  let e : C(G, A) := ⟨fun g ↦ A.ρ g m - m,
    (hA.comp (continuous_id.prodMk continuous_const)).sub continuous_const⟩
  have he : e ∈ oneCoboundaries A := ⟨m, fun _ ↦ rfl⟩
  let b : oneCocycles A := ⟨(a : C(G, A)) - e,
    (oneCocycles A).sub_mem a.2 (oneCoboundaries_le_oneCocycles A he)⟩
  have hb : ∀ g g' : G, (b : C(G, A)) (g * g') = (b : C(G, A)) g + A.ρ g ((b : C(G, A)) g') :=
    (mem_oneCocycles_iff A _).1 b.2
  have hbH : ∀ h ∈ H, (b : C(G, A)) h = 0 := fun h hh ↦ by
    change (a : C(G, A)) h - (A.ρ h m - m) = 0
    rw [sub_eq_zero]
    exact haH ⟨h, hh⟩
  have hbc : ∀ g : G, ∀ h ∈ H, (b : C(G, A)) (g * h) = (b : C(G, A)) g := by
    intro g h hh
    rw [hb g h, hbH h hh, map_zero, add_zero]
  have hbfix : ∀ g : G, (b : C(G, A)) g ∈
      Representation.invariants (A.ρ.toRepresentation.comp H.subtype) := by
    intro g h
    have e1 : (b : C(G, A)) ((h : G) * g) = A.ρ h ((b : C(G, A)) g) := by
      rw [hb, hbH _ h.2, zero_add]
    have e2 : (b : C(G, A)) ((h : G) * g) = (b : C(G, A)) g := by
      rw [show (h : G) * g = g * (g⁻¹ * h * g) by group]
      exact hbc g _ (‹H.Normal›.conj_mem' (h : G) h.2 g)
    exact e1.symm.trans e2
  -- `b` descends to a continuous cocycle `G ⧸ H → A^H`
  let c₀ : G ⧸ H → A.quotientToInvariants H := fun q ↦
    Quotient.liftOn' q (fun g ↦ (⟨(b : C(G, A)) g, hbfix g⟩ : A.quotientToInvariants H)) (by
      intro g g' hgg'
      apply Subtype.ext
      change (b : C(G, A)) g = (b : C(G, A)) g'
      rw [show g' = g * (g⁻¹ * g') by group]
      exact (hbc g _ (QuotientGroup.leftRel_apply.1 hgg')).symm)
  have hc₀ : Continuous c₀ :=
    (QuotientGroup.isQuotientMap_mk H).continuous_iff.2
      (Continuous.subtype_mk (b : C(G, A)).continuous _)
  have hbar : (⟨c₀, hc₀⟩ : C(G ⧸ H, A.quotientToInvariants H)) ∈
      oneCocycles (A.quotientToInvariants H) := by
    intro q q'
    induction q using QuotientGroup.induction_on with
    | H g =>
      induction q' using QuotientGroup.induction_on with
      | H g' =>
        apply Subtype.ext
        exact hb g g'
  -- a cycle `w` whose class has inhomogeneous cocycle cohomologous to `b̄`
  obtain ⟨w, hw⟩ : ∃ w, (π (A.quotientToInvariants H) 1).hom w =
      (h1Equiv hQ).symm (Submodule.Quotient.mk ⟨_, hbar⟩) :=
    (homogeneousCochains (A.quotientToInvariants H)).homologyπ_surjective 0 1 (by simp) _
  refine ⟨(π (A.quotientToInvariants H) 1).hom w, ?_⟩
  have hw' := congrArg (h1Equiv hQ) hw
  rw [LinearEquiv.apply_symm_apply, h1Equiv_π_apply hQ, Submodule.Quotient.eq] at hw'
  obtain ⟨n, hn⟩ := (mem_oneCoboundaries_iff _ _).1 (Submodule.mem_comap.1 hw')
  apply (h1Equiv hA).injective
  set xw : oneCocycles A := oneCocyclesEquiv hA ⟨_, iCycles_mem_ker A
    ((cocyclesMap (inflationHom H) (inflationCoeff H A) 1).hom w)⟩ with hxw
  rw [inflation_π, h1Equiv_π_apply hA, h1Equiv_π_apply hA, Submodule.Quotient.eq]
  refine Submodule.mem_comap.2 ((mem_oneCoboundaries_iff _ _).2 ⟨Subtype.val n - m, fun g ↦ ?_⟩)
  have e1 : (xw : C(G, A)) g = Subtype.val ((((homogeneousCochains
      (A.quotientToInvariants H)).iCycles 1).hom w).1 1 (g : G ⧸ H)) :=
    congrArg (fun σ ↦ σ.1 1 g) (ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (cochainsMap (inflationHom H) (inflationCoeff H A)) 1) w)
  have e2 := congrArg Subtype.val (hn (g : G ⧸ H))
  change Subtype.val ((((homogeneousCochains (A.quotientToInvariants H)).iCycles 1).hom w).1
    1 (g : G ⧸ H)) - ((a : C(G, A)) g - (A.ρ g m - m)) =
      A.ρ g (Subtype.val n) - Subtype.val n at e2
  change (xw : C(G, A)) g - (a : C(G, A)) g = _
  rw [e1, map_sub]
  linear_combination (norm := abel) e2

end Abelian

section Exact

variable {G : Type v} [Group G] [TopologicalSpace G] (H : Subgroup G) [H.Normal]
  {M : Type w} [Group M] [TopologicalSpace M] [MulDistribMulAction G M]

/-- **Inflation–restriction exact sequence in degree one.** Let $G$ be a group with a topology, $H$
a normal subgroup of $G$, and $M$ a group with a topology on which $G$ acts by group automorphisms,
written $m \mapsto g \cdot m$; let $M^H$ be the subgroup of the elements of $M$ fixed by $H$, on
which $G/H$ acts by $gH \cdot m = g \cdot m$. For the pointed sets $H^1_{\mathrm{cont}}$ of classes
of continuous non-abelian $1$-cocycles (continuous maps $a$ with $a_{x y} = a_x \, (x \cdot a_y)$,
modulo $a'_x = m^{-1} a_x \, (x \cdot m)$), each pointed by the class $1$ of the trivial cocycle,
let $\mathrm{Inf} \colon H^1_{\mathrm{cont}}(G/H, M^H) \to H^1_{\mathrm{cont}}(G, M)$ send the class
of $a$ to the class of $g \mapsto a_{gH}$, and let
$\mathrm{res} \colon H^1_{\mathrm{cont}}(G, M) \to H^1_{\mathrm{cont}}(H, M)$ restrict cocycles to
$H$.

1. Inflation has trivial kernel: if $\mathrm{Inf}(x) = 1$, then $x = 1$.
2. $\mathrm{res}(\mathrm{Inf}(x)) = 1$ for every $x$.
3. If the multiplication of $M$ is continuous and every orbit map $g \mapsto g \cdot m$ is
   continuous, then every $y$ with $\mathrm{res}(y) = 1$ is $\mathrm{Inf}(x)$ for some $x$.
4. Let $G$ be a topological group, $k$ a commutative topological ring and $A$ a topological
   representation of $G$ over $k$ on which $G$ acts jointly continuously, and let $A^H$ be the
   elements of $A$ fixed by $H$, a topological representation of $G/H$. Then in continuous
   cohomology the inflation map $H^1(G/H, A^H) \to H^1(G, A)$ is injective, and its image is the
   kernel of the restriction map $H^1(G, A) \to H^1(H, A)$.

So, under the hypotheses of item 3, the sequence of pointed sets
$1 \to H^1_{\mathrm{cont}}(G/H, M^H) \to H^1_{\mathrm{cont}}(G, M) \to H^1_{\mathrm{cont}}(H, M)$ is
exact. The page's abelian case is read as item 4 with $k = \mathbb{Z}$: an abelian topological group
$M$ on which $G$ acts jointly continuously by group automorphisms, written additively, is a
topological representation of $G$ over $\mathbb{Z}$, and item 4 then gives the exact sequence of
abelian groups $0 \to H^1(G/H, M^H) \to H^1(G, M) \to H^1(H, M)$ in continuous cohomology.

The page takes $G$ and $M$ to be topological groups, $H$ to be closed, and the action to be
continuous. The theorem does not require $H$ to be closed, nor, in items 1 and 2, $G$ or $M$ to be a
topological group or the action to be continuous, nor, in item 3, more than the continuity of the
multiplication of $M$ and of the orbit maps.

Source: as stated on the repository page [Inflation–restriction in degree one for continuous
cocycles](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/NumberTheory/algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/period-rings/sen-theory/inflation-restriction-in-degree-one-for-continuous-cocycles.md),
which credits J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft
(PDF of 2022-05-26), Proposition 1.113 ((1.82)), p. 44, with its proof, p. 45
(not read; unverified), and O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge
theory* (preliminary version, 2009), §14.1, p. 234 (the left exact sequence for $\mathrm{GL}_d$ and
Serre's conventions for non-abelian $H^1$); proof of Theorem 14.3.4, p. 253 ("the usual proof of
inflation-restriction in degree 1 works with continuous 1-cocycles to give a left exact sequence",
for $\hat K_\infty(\eta)$) (not read; unverified). -/
theorem inflation_restriction_exact_one :
    (∀ x : Quotient (nonabelianCohomologous (G ⧸ H) (FixedPoints.subgroup H M)),
      nonabelianInflation H x = 1 → x = 1) ∧
    (∀ x : Quotient (nonabelianCohomologous (G ⧸ H) (FixedPoints.subgroup H M)),
      nonabelianRestriction H (nonabelianInflation H x) = 1) ∧
    (∀ [ContinuousMul M], (∀ m : M, Continuous fun g : G ↦ g • m) →
      ∀ y : Quotient (nonabelianCohomologous G M),
        nonabelianRestriction H y = 1 → ∃ x, nonabelianInflation H x = y) ∧
    (∀ [IsTopologicalGroup G] {k : Type u} [CommRing k] [TopologicalSpace k]
      (A : TopRep.{max v u'} k G), (Continuous fun p : G × A ↦ A.ρ p.1 p.2) →
        Function.Injective (inflation H A 1).hom ∧
          ∀ c : continuousCohomology 1 A,
            (restriction H A 1).hom c = 0 ↔ ∃ y, (inflation H A 1).hom y = c) :=
  ⟨nonabelianInflation_eq_one H, nonabelianRestriction_nonabelianInflation H,
    fun hcont y hy ↦ exists_nonabelianInflation_eq H hcont y hy,
    fun A hA ↦ ⟨inflation_one_injective H A hA, fun c ↦
      ⟨exists_inflation_one_eq H A hA c,
        fun ⟨y, hy⟩ ↦ hy ▸ restriction_inflation_one H A hA y⟩⟩⟩

end Exact

end ContinuousCohomology
