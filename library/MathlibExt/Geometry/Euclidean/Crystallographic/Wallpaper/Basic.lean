/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.CrystallographicShared
public import MathlibExt.Geometry.Euclidean.Crystallographic.Basic

/-!
# Crystallographic groups up to affine equivalence

This file connects the crystallographic-group API of
`MathlibExt.Geometry.CrystallographicShared` with `AffineIsometryEquiv.IsCrystallographic`, shows
that affine equivalence is an equivalence relation, and reduces the count of crystallographic
groups up to affine equivalence to a classification by a finite list of pairwise inequivalent
groups.

* `isDiscrete_iff_discreteTopology`: the proper-discontinuity condition `IsDiscrete` is
  discreteness of the group in the topology of pointwise convergence.
* `isCrystallographicGroup_iff`: `IsCrystallographicGroup G` holds if and only if `G` is
  crystallographic in the sense of `AffineIsometryEquiv.IsCrystallographic`.
* `affinelyEquivalent_iff_image_eq`: two groups of isometries are affinely equivalent exactly when
  conjugation by an affine automorphism maps the affine maps of one
  (`MathlibExt.Geometry.Wallpaper.toAff`) onto those of the other;
  hence `AffinelyEquivalent` is reflexive, symmetric and transitive
  (`affinelyEquivalent_equivalence`).
* `crystallographicCount_eq_of_classification`: if finitely many crystallographic groups are
  pairwise inequivalent and every crystallographic group is equivalent to one of them, then
  `crystallographicCount d` is their number.
-/

@[expose] public section

open Module

namespace MathlibExt.Geometry.CrystallographicShared

variable {d : ℕ}

/-! ### Translations, discreteness and crystallographic groups -/

/-- **Translations as isometries.** Let $d$ be a natural number, $g$ an isometry of $\mathbb{R}^d$
and $v \in \mathbb{R}^d$. Then $g x = x + v$ for every $x \in \mathbb{R}^d$ if and only if $g$ is
the translation $x \mapsto v + x$ by $v$.

An isometry of $\mathbb{R}^d$ is here an affine bijection of $\mathbb{R}^d$ onto itself that
preserves the Euclidean distance. -/
theorem isTranslationBy_iff {g : EuclideanIsom d} {v : E d} :
    IsTranslationBy g v ↔ g = AffineIsometryEquiv.constVAdd ℝ (E d) v := by
  constructor
  · intro h
    ext x
    simp [h x, add_comm]
  · rintro rfl x
    simp [add_comm]

/-- **Discrete groups of isometries.** Let $d$ be a natural number and $G$ a group of isometries of
$\mathbb{R}^d$. Then for every point $x \in \mathbb{R}^d$ and every $\varepsilon > 0$ only finitely
many $g \in G$ satisfy $\operatorname{dist}(g x, x) \le \varepsilon$ if and only if $G$ is discrete
in the topology of pointwise convergence on the isometries of $\mathbb{R}^d$.

An isometry of $\mathbb{R}^d$ is here an affine bijection of $\mathbb{R}^d$ onto itself that
preserves the Euclidean distance. -/
theorem isDiscrete_iff_discreteTopology (G : Subgroup (EuclideanIsom d)) :
    IsDiscrete G ↔ DiscreteTopology G := by
  rw [AffineIsometryEquiv.discreteTopology_iff_finite_dist_le]
  refine ⟨fun h x r ↦ ?_, fun h x ε _ ↦ h x ε⟩
  rcases lt_or_ge 0 r with hr | hr
  · exact h x r hr
  · exact (h x 1 one_pos).subset fun g hg ↦ ⟨hg.1, hg.2.trans (hr.trans zero_le_one)⟩

/-- **Two definitions of crystallographic groups agree.** Let $d$ be a natural number and $G$ a
group of isometries of $\mathbb{R}^d$. The following are equivalent:

- for every point $x \in \mathbb{R}^d$ and every $\varepsilon > 0$ only finitely many $g \in G$
  satisfy $\operatorname{dist}(g x, x) \le \varepsilon$, and $G$ contains the translations by $d$
  linearly independent vectors;
- $G$ is discrete in the topology of pointwise convergence on the isometries of $\mathbb{R}^d$, and
  some compact subset of $\mathbb{R}^d$ meets every orbit of $G$.

An isometry of $\mathbb{R}^d$ is here an affine bijection of $\mathbb{R}^d$ onto itself that
preserves the Euclidean distance. -/
theorem isCrystallographicGroup_iff (G : Subgroup (EuclideanIsom d)) :
    IsCrystallographicGroup G ↔ AffineIsometryEquiv.IsCrystallographic G := by
  rw [AffineIsometryEquiv.isCrystallographic_iff, ← isDiscrete_iff_discreteTopology]
  constructor
  · rintro ⟨hd, v, hv, hvG⟩
    refine ⟨hd, eq_top_iff.2 ?_⟩
    have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
      hv.span_eq_top_of_card_eq_finrank' (by simp)
    rw [← hspan]
    refine Submodule.span_mono (Set.range_subset_iff.2 fun i ↦ ?_)
    obtain ⟨g, hg, hgv⟩ := hvG i
    rw [isTranslationBy_iff] at hgv
    subst hgv
    exact hg
  · rintro ⟨hd, hspan⟩
    refine ⟨hd, ?_⟩
    obtain ⟨s, hsL, hss, hli⟩ :=
      exists_linearIndependent ℝ (AffineIsometryEquiv.translationLattice G : Set (E d))
    let b : Basis s ℝ (E d) := Basis.mk hli (by rw [Subtype.range_coe, hss, hspan])
    let _ : Fintype s := FiniteDimensional.fintypeBasisIndex b
    let e : s ≃ Fin d := Fintype.equivFinOfCardEq (by
      rw [← Module.finrank_eq_card_basis b, finrank_euclideanSpace_fin])
    refine ⟨fun i ↦ b (e.symm i), b.linearIndependent.comp _ e.symm.injective, fun i ↦ ?_⟩
    refine ⟨AffineIsometryEquiv.constVAdd ℝ (E d) (b (e.symm i)), ?_, isTranslationBy_iff.2 rfl⟩
    rw [← AffineIsometryEquiv.mem_translationLattice, Basis.mk_apply]
    exact hsL (e.symm i).2

/-! ### Affine equivalence -/

end MathlibExt.Geometry.CrystallographicShared

namespace MathlibExt.Geometry.Wallpaper

open MathlibExt.Geometry.CrystallographicShared

variable {d : ℕ}

/-- **Isometries as affine maps.** For a natural number $d$, the group homomorphism from the group
of isometries of $\mathbb{R}^d$ to the group of invertible affine maps of $\mathbb{R}^d$ that sends
an isometry to itself, viewed as an affine map.

An isometry of $\mathbb{R}^d$ is here an affine bijection of $\mathbb{R}^d$ onto itself that
preserves the Euclidean distance. -/
def toAffHom : EuclideanIsom d →* AffineGroup d where
  toFun g := g.toAffineEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- **The affine maps of a group of isometries.** For a natural number $d$ and a group $G$ of
isometries of $\mathbb{R}^d$, the group of invertible affine maps of $\mathbb{R}^d$ formed by the
elements of $G$, viewed as affine maps.

An isometry of $\mathbb{R}^d$ is here an affine bijection of $\mathbb{R}^d$ onto itself that
preserves the Euclidean distance. -/
noncomputable def toAff (G : Subgroup (EuclideanIsom d)) : Subgroup (AffineGroup d) :=
  G.map toAffHom

end MathlibExt.Geometry.Wallpaper

namespace MathlibExt.Geometry.CrystallographicShared

variable {d : ℕ}

/-- **Affine equivalence through the affine maps of the groups.** Let $d$ be a natural number and
$G_1$, $G_2$ groups of isometries of $\mathbb{R}^d$, and write $\Gamma_1$, $\Gamma_2$ for the groups
of their elements viewed as affine maps. Then $G_1$ and $G_2$ are affinely equivalent if and only if
some invertible affine map $\varphi$ of $\mathbb{R}^d$ satisfies
$\{\varphi h \varphi^{-1} : h \in \Gamma_1\} = \Gamma_2$.

Groups $G_1$, $G_2$ of isometries of $\mathbb{R}^d$ are called affinely equivalent if some
invertible affine map $\varphi$ of $\mathbb{R}^d$ satisfies
$\{\varphi g \varphi^{-1} : g \in G_1\} = \{g : g \in G_2\}$ as sets of affine maps. An isometry of
$\mathbb{R}^d$ is here an affine bijection of $\mathbb{R}^d$ onto itself that preserves the
Euclidean distance. -/
theorem affinelyEquivalent_iff_image_eq {G₁ G₂ : Subgroup (EuclideanIsom d)} :
    AffinelyEquivalent G₁ G₂ ↔
      ∃ φ : AffineGroup d, (fun h ↦ φ * h * φ⁻¹) '' (Wallpaper.toAff G₁ : Set (AffineGroup d)) =
        Wallpaper.toAff G₂ := by
  refine exists_congr fun φ ↦ ?_
  have : {h : AffineGroup d | ∃ g ∈ G₁, h = φ * g.toAffineEquiv * φ⁻¹} =
      (fun h ↦ φ * h * φ⁻¹) '' (Wallpaper.toAff G₁ : Set (AffineGroup d)) := by
    ext h
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g.toAffineEquiv, ⟨g, hg, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨g, hg, rfl⟩
  have h₂ : {h : AffineGroup d | ∃ g ∈ G₂, h = g.toAffineEquiv} =
      (Wallpaper.toAff G₂ : Set (AffineGroup d)) := by
    ext h
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg, rfl⟩
  rw [this, ← h₂]

/-- **Affine equivalence is reflexive.** For a natural number $d$, every group of isometries of
$\mathbb{R}^d$ is affinely equivalent to itself.

Groups $G_1$, $G_2$ of isometries of $\mathbb{R}^d$ are called affinely equivalent if some
invertible affine map $\varphi$ of $\mathbb{R}^d$ satisfies
$\{\varphi g \varphi^{-1} : g \in G_1\} = \{g : g \in G_2\}$ as sets of affine maps. An isometry of
$\mathbb{R}^d$ is here an affine bijection of $\mathbb{R}^d$ onto itself that preserves the
Euclidean distance. -/
theorem affinelyEquivalent_refl (G : Subgroup (EuclideanIsom d)) : AffinelyEquivalent G G :=
  affinelyEquivalent_iff_image_eq.2 ⟨1, by simp⟩

/-- **Affine equivalence is symmetric.** Let $d$ be a natural number and $G_1$, $G_2$ groups of
isometries of $\mathbb{R}^d$. If $G_1$ is affinely equivalent to $G_2$, then $G_2$ is affinely
equivalent to $G_1$.

Groups $G_1$, $G_2$ of isometries of $\mathbb{R}^d$ are called affinely equivalent if some
invertible affine map $\varphi$ of $\mathbb{R}^d$ satisfies
$\{\varphi g \varphi^{-1} : g \in G_1\} = \{g : g \in G_2\}$ as sets of affine maps. An isometry of
$\mathbb{R}^d$ is here an affine bijection of $\mathbb{R}^d$ onto itself that preserves the
Euclidean distance. -/
theorem AffinelyEquivalent.symm {G₁ G₂ : Subgroup (EuclideanIsom d)}
    (h : AffinelyEquivalent G₁ G₂) : AffinelyEquivalent G₂ G₁ := by
  obtain ⟨φ, hφ⟩ := affinelyEquivalent_iff_image_eq.1 h
  refine affinelyEquivalent_iff_image_eq.2 ⟨φ⁻¹, ?_⟩
  rw [← hφ, Set.image_image]
  simp [mul_assoc]

/-- **Affine equivalence is transitive.** Let $d$ be a natural number and $G_1$, $G_2$, $G_3$ groups
of isometries of $\mathbb{R}^d$. If $G_1$ is affinely equivalent to $G_2$ and $G_2$ to $G_3$, then
$G_1$ is affinely equivalent to $G_3$.

Groups $G_1$, $G_2$ of isometries of $\mathbb{R}^d$ are called affinely equivalent if some
invertible affine map $\varphi$ of $\mathbb{R}^d$ satisfies
$\{\varphi g \varphi^{-1} : g \in G_1\} = \{g : g \in G_2\}$ as sets of affine maps. An isometry of
$\mathbb{R}^d$ is here an affine bijection of $\mathbb{R}^d$ onto itself that preserves the
Euclidean distance. -/
theorem AffinelyEquivalent.trans {G₁ G₂ G₃ : Subgroup (EuclideanIsom d)}
    (h₁₂ : AffinelyEquivalent G₁ G₂) (h₂₃ : AffinelyEquivalent G₂ G₃) :
    AffinelyEquivalent G₁ G₃ := by
  obtain ⟨φ, hφ⟩ := affinelyEquivalent_iff_image_eq.1 h₁₂
  obtain ⟨ψ, hψ⟩ := affinelyEquivalent_iff_image_eq.1 h₂₃
  refine affinelyEquivalent_iff_image_eq.2 ⟨ψ * φ, ?_⟩
  rw [← hψ, ← hφ, Set.image_image]
  simp [mul_assoc]

/-- **Affine equivalence is an equivalence relation.** For a natural number $d$, affine equivalence
is reflexive, symmetric and transitive on the groups of isometries of $\mathbb{R}^d$.

Groups $G_1$, $G_2$ of isometries of $\mathbb{R}^d$ are called affinely equivalent if some
invertible affine map $\varphi$ of $\mathbb{R}^d$ satisfies
$\{\varphi g \varphi^{-1} : g \in G_1\} = \{g : g \in G_2\}$ as sets of affine maps. An isometry of
$\mathbb{R}^d$ is here an affine bijection of $\mathbb{R}^d$ onto itself that preserves the
Euclidean distance. -/
theorem affinelyEquivalent_equivalence :
    Equivalence (AffinelyEquivalent : Subgroup (EuclideanIsom d) → _ → Prop) :=
  ⟨affinelyEquivalent_refl, AffinelyEquivalent.symm, AffinelyEquivalent.trans⟩

/-! ### Counting classes -/

/-- **Counting crystallographic groups by a classification.** Let $d$ be a natural number, $I$ a
finite set and $M_i$, for $i \in I$, crystallographic groups of isometries of $\mathbb{R}^d$ such
that $M_i$ is affinely equivalent to $M_j$ only when $i = j$, and such that for every
crystallographic group $G$ of isometries of $\mathbb{R}^d$ some $M_i$ is affinely equivalent to $G$.
Then the number of affine equivalence classes of crystallographic groups of isometries of
$\mathbb{R}^d$, counted in $\mathbb{N} \cup \{\infty\}$, is the number of elements of $I$.

A group $G$ of isometries of $\mathbb{R}^d$ is crystallographic if for every point $x$ and every
$\varepsilon > 0$ only finitely many $g \in G$ satisfy
$\operatorname{dist}(g x, x) \le \varepsilon$, and if $G$ contains the translations by $d$ linearly
independent vectors. An isometry of $\mathbb{R}^d$ is here an affine bijection of $\mathbb{R}^d$
onto itself that preserves the Euclidean distance. Groups $G_1$, $G_2$ of isometries of
$\mathbb{R}^d$ are called affinely equivalent if some invertible affine map $\varphi$ of
$\mathbb{R}^d$ satisfies $\{\varphi g \varphi^{-1} : g \in G_1\} = \{g : g \in G_2\}$ as sets of
affine maps. -/
theorem crystallographicCount_eq_of_classification {ι : Type*} [Fintype ι]
    (M : ι → CrystallographicGroup d)
    (hinj : ∀ i j, AffinelyEquivalent (M i).1 (M j).1 → i = j)
    (hsurj : ∀ G : CrystallographicGroup d, ∃ i, AffinelyEquivalent (M i).1 G.1) :
    crystallographicCount d = Fintype.card ι := by
  let cls : CrystallographicGroup d → Set (CrystallographicGroup d) :=
    fun G₀ ↦ {H | AffinelyEquivalent G₀.1 H.1}
  have hcls {A B : CrystallographicGroup d} (h : AffinelyEquivalent A.1 B.1) : cls A = cls B := by
    ext H
    exact ⟨fun hH ↦ h.symm.trans hH, fun hH ↦ h.trans hH⟩
  have hset : {S : Set (CrystallographicGroup d) | ∃ G₀ : CrystallographicGroup d,
      S = {H : CrystallographicGroup d | AffinelyEquivalent G₀.1 H.1}} =
      Set.range (cls ∘ M) := by
    ext S
    constructor
    · rintro ⟨G₀, rfl⟩
      obtain ⟨i, hi⟩ := hsurj G₀
      exact ⟨i, hcls hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨M i, rfl⟩
  have hinj' : Function.Injective (cls ∘ M) := by
    intro i j h
    have hj : M j ∈ cls (M i) := by
      rw [show cls (M i) = cls (M j) from h]
      exact affinelyEquivalent_refl _
    exact hinj i j hj
  rw [crystallographicCount, hset, hinj'.encard_range]
  simp

end MathlibExt.Geometry.CrystallographicShared
