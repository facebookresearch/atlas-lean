/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Algebra.Order.Pi
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith

/-!
# Matroid independence and base polytopes

For a matroid `M` on a type `α`, the independence polytope `M.independencePolytope` is the convex
hull in `α → ℝ` of the incidence vectors `I.indicator 1` of the independent sets `I` of `M`, and
the base polytope `M.basePolytope` is the convex hull of the incidence vectors of its bases.

## Main results

* `Matroid.independencePolytope_subset_Icc`: every point `x` of the independence polytope
  satisfies `0 ≤ x ≤ M.E.indicator 1`, so it lies in the unit cube on the ground set.
* `Matroid.nonneg_and_finsum_mem_le_of_mem_independencePolytope`: for a finite matroid, every
  point `x` of the independence polytope satisfies `0 ≤ x` and `∑ᶠ e ∈ S, x e ≤ (M.eRk S).toNat`
  for every `S ⊆ M.E`.
* `Matroid.basePolytope_eq_independencePolytope_inter`: for a finite matroid, the base polytope
  is the set of points `x` of the independence polytope with
  `∑ᶠ e ∈ M.E, x e = (M.eRk M.E).toNat`.

## Implementation notes

Vectors are functions `α → ℝ` on the whole type `α`, which may be larger than the ground set
`M.E`. The rank of a set `S` of a finite matroid is the natural number `(M.eRk S).toNat`, the
`ℕ∞`-valued rank `Matroid.eRk` read in `ℕ`.
-/

public section

namespace Matroid

variable {α : Type*}

/-- **Matroid independence polytope.** Let $M$ be a matroid on a type $\alpha$. For a set
$I \subseteq \alpha$, its incidence vector $\chi^I \in \mathbb{R}^\alpha$ has coordinates
$\chi^I_e = 1$ for $e \in I$ and $\chi^I_e = 0$ for $e \notin I$. The independence polytope (or
matroid polytope) of $M$ is the convex hull of the incidence vectors of the independent sets of
$M$:

$$
P(M) = \operatorname{conv} \{ \chi^I : I \text{ is an independent set of } M \}
\subseteq \mathbb{R}^\alpha.
$$

The coordinates range over all of $\alpha$, which may be larger than the ground set of $M$.

Source: introduced here for matroids on any ground set, finite or infinite; for a matroid on a
finite ground set, with the coordinates outside the ground set left out, this is the matroid
independence polytope of item 1 of the ATLAS roadmap page *Matroid independence and base
polytopes*. -/
noncomputable def independencePolytope (M : Matroid α) : Set (α → ℝ) :=
  convexHull ℝ ((fun I : Set α ↦ I.indicator 1) '' {I | M.Indep I})

/-- **Matroid base polytope.** Let $M$ be a matroid on a type $\alpha$. For a set
$B \subseteq \alpha$, its incidence vector $\chi^B \in \mathbb{R}^\alpha$ has coordinates
$\chi^B_e = 1$ for $e \in B$ and $\chi^B_e = 0$ for $e \notin B$. The base polytope of $M$ is the
convex hull of the incidence vectors of the bases (maximal independent sets) of $M$:

$$
B(M) = \operatorname{conv} \{ \chi^B : B \text{ is a base of } M \} \subseteq \mathbb{R}^\alpha.
$$

The coordinates range over all of $\alpha$, which may be larger than the ground set of $M$.

Source: introduced here for matroids on any ground set, finite or infinite; for a matroid on a
finite ground set, with the coordinates outside the ground set left out, this is the matroid base
polytope of item 2 of the ATLAS roadmap page *Matroid independence and base polytopes*. -/
noncomputable def basePolytope (M : Matroid α) : Set (α → ℝ) :=
  convexHull ℝ ((fun B : Set α ↦ B.indicator 1) '' {B | M.IsBase B})

/-- A linear functional `f` that is at most `c` on a set `s` takes the value `c` at a point of the
convex hull of `s` only if that point lies in the convex hull of the points of `s` where `f`
equals `c`. `MathlibExt.Geometry.Polytope.eq_convexHull_inter_of_mem_faces` gives this for the
exposed faces of the convex hull of a finite set in a normed space; here the space `α → ℝ` need
not be normed, as `α` may be infinite. -/
private lemma mem_convexHull_inter_of_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {s : Set V}
    {f : V → ℝ} (hf : IsLinearMap ℝ f) {c : ℝ} (hs : ∀ y ∈ s, f y ≤ c) {x : V}
    (hx : x ∈ convexHull ℝ s) (hfx : f x = c) : x ∈ convexHull ℝ (s ∩ {y | f y = c}) := by
  classical
  obtain ⟨ι, _, w, z, hw₀, hw₁, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hx
  have hval : ∑ i, w i * f (z i) = c := by
    have h := map_sum (hf.mk' f) (fun i ↦ w i • z i) Finset.univ
    simp only [IsLinearMap.mk'_apply, hf.map_smul, smul_eq_mul] at h
    rw [← hfx, h]
  -- the weighted gaps `w i * (c - f (z i))` are nonnegative and add up to `0`
  have hgap : ∑ i, w i * (c - f (z i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul, hval, sub_self]
  have heq : ∀ i, w i ≠ 0 → f (z i) = c := fun i hi ↦ by
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hw₀ j) (sub_nonneg.2 (hs _ (hz j)))).1 hgap i (Finset.mem_univ i)
    linarith [(mul_eq_zero.1 h).resolve_left hi]
  rw [← Finset.centerMass_eq_of_sum_1 _ _ hw₁, ← Finset.centerMass_filter_ne_zero]
  refine Finset.centerMass_mem_convexHull _ (fun i _ ↦ hw₀ i) ?_
    fun i hi ↦ ⟨hz i, heq i (Finset.mem_filter.1 hi).2⟩
  rw [Finset.sum_filter_ne_zero, hw₁]
  exact one_pos

/-- Summing the coordinates of a vector over a finite set is linear. -/
private lemma isLinearMap_finsum_mem {S : Set α} (hS : S.Finite) :
    IsLinearMap ℝ fun x : α → ℝ ↦ ∑ᶠ e ∈ S, x e :=
  ⟨fun _ _ ↦ finsum_mem_add_distrib hS, fun c x ↦ (mul_finsum_mem x c).symm⟩

/-- The coordinates of the incidence vector of `I` add up to `|S ∩ I|` over a finite set `S`. -/
private lemma finsum_mem_indicator_one {S : Set α} (hS : S.Finite) (I : Set α) :
    ∑ᶠ e ∈ S, I.indicator (1 : α → ℝ) e = ((S ∩ I).ncard : ℝ) := by
  rw [finsum_mem_def, Set.indicator_indicator, ← finsum_mem_def, ← finsum_one,
    Nat.cast_finsum_mem (hS.inter_of_left I)]
  simp

/-- **The matroid independence polytope lies in the unit cube.** Let $M$ be a matroid on a type
$\alpha$ with ground set $E$, and let $P(M) \subseteq \mathbb{R}^\alpha$ be the convex hull of the
incidence vectors $\chi^I$ of the independent sets $I$ of $M$, where $\chi^I_e$ is $1$ for
$e \in I$ and $0$ for $e \notin I$. Every $x \in P(M)$ satisfies $0 \le x_e \le 1$ for $e \in E$
and $x_e = 0$ for $e \notin E$; that is, $0 \le x \le \chi^E$ coordinatewise. So $P(M)$ lies in the
cube $[0, 1]^E$, viewed in $\mathbb{R}^\alpha$ by extending vectors by zero off $E$.

Source: derived here. -/
theorem independencePolytope_subset_Icc (M : Matroid α) :
    M.independencePolytope ⊆ Set.Icc 0 (M.E.indicator 1) := by
  refine convexHull_min ?_ (convex_Icc _ _)
  rintro _ ⟨I, hI, rfl⟩
  exact ⟨Set.indicator_nonneg fun _ _ ↦ zero_le_one,
    Set.indicator_le_indicator_of_subset hI.subset_ground fun _ ↦ zero_le_one⟩

variable {M : Matroid α}

/-- **Rank inequalities on the matroid polytope.** Let $M$ be a matroid on a type $\alpha$ with
finite ground set $E$, and let $P(M) \subseteq \mathbb{R}^\alpha$ be the convex hull of the
incidence vectors $\chi^I$ of the independent sets $I$ of $M$, where $\chi^I_e$ is $1$ for
$e \in I$ and $0$ for $e \notin I$. For $S \subseteq E$ let $r_M(S)$ be the rank of $S$, the
largest size of an independent set contained in $S$, and let $x(S) = \sum_{e \in S} x_e$. Every
$x \in P(M)$ satisfies $x \ge 0$, that is $x_e \ge 0$ for every $e \in \alpha$, and
$x(S) \le r_M(S)$ for every $S \subseteq E$.

Source: derived here. -/
theorem nonneg_and_finsum_mem_le_of_mem_independencePolytope [M.Finite] {x : α → ℝ}
    (hx : x ∈ M.independencePolytope) :
    0 ≤ x ∧ ∀ S ⊆ M.E, ∑ᶠ e ∈ S, x e ≤ (M.eRk S).toNat := by
  refine ⟨(M.independencePolytope_subset_Icc hx).1, fun S hS ↦ ?_⟩
  refine convexHull_min ?_
    (convex_halfSpace_le (isLinearMap_finsum_mem (M.ground_finite.subset hS)) _) hx
  rintro _ ⟨I, hI, rfl⟩
  rw [Set.mem_ofPred_eq, finsum_mem_indicator_one (M.ground_finite.subset hS), Nat.cast_le,
    Set.ncard_def]
  exact ENat.toNat_le_toNat
    ((hI.subset Set.inter_subset_right).encard_le_eRk_of_subset Set.inter_subset_left)
    (M.isRkFinite_set S).eRk_lt_top.ne

/-- **The matroid base polytope and the rank hyperplane.** Let $M$ be a matroid on a type $\alpha$
with finite ground set $E$, and let $r_M(E)$ be its rank, the largest size of an independent set
of $M$. Let $P(M) \subseteq \mathbb{R}^\alpha$ and $B(M) \subseteq \mathbb{R}^\alpha$ be the
convex hulls of the incidence vectors $\chi^I$ of the independent sets $I$ of $M$ and of the
incidence vectors $\chi^B$ of the bases $B$ of $M$, respectively, where $\chi^I_e$ is $1$ for
$e \in I$ and $0$ for $e \notin I$. With $x(E) = \sum_{e \in E} x_e$,

$$
B(M) = P(M) \cap \{ x \in \mathbb{R}^\alpha : x(E) = r_M(E) \}.
$$

Source: derived here. -/
theorem basePolytope_eq_independencePolytope_inter (M : Matroid α) [M.Finite] :
    M.basePolytope =
      M.independencePolytope ∩ {x | ∑ᶠ e ∈ M.E, x e = (M.eRk M.E).toNat} := by
  have hL := isLinearMap_finsum_mem (α := α) M.ground_finite
  have hne : M.eRk M.E ≠ ⊤ := (M.isRkFinite_set M.E).eRk_lt_top.ne
  -- the incidence vector of a subset `I` of `E` sums to `|I|` over `E`
  have hsum (I : Set α) (hI : I ⊆ M.E) :
      ∑ᶠ e ∈ M.E, I.indicator (1 : α → ℝ) e = (I.ncard : ℝ) := by
    rw [finsum_mem_indicator_one M.ground_finite, Set.inter_eq_right.2 hI]
  -- an independent set `I` has `|I| ≤ r(E)`, with equality exactly for the bases
  have hle (I : Set α) (hI : M.Indep I) : I.ncard ≤ (M.eRk M.E).toNat := by
    rw [Set.ncard_def]
    exact ENat.toNat_le_toNat (hI.encard_le_eRk_of_subset hI.subset_ground) hne
  have hbase (I : Set α) (hI : M.Indep I) : I.ncard = (M.eRk M.E).toNat ↔ M.IsBase I := by
    refine ⟨fun h ↦ hI.isBase_of_eRk_ge hI.finite ?_, fun hB ↦ ?_⟩
    · rw [hI.eRk_eq_encard, ← hI.finite.cast_ncard_eq, h, ← eRk_ground,
        ENat.natCast_toNat hne]
    · rw [Set.ncard_def, hB.encard_eq_eRank, eRk_ground]
  refine Set.Subset.antisymm (Set.subset_inter (convexHull_mono ?_)
    (convexHull_min ?_ (convex_hyperplane hL _))) ?_
  · rintro _ ⟨B, hB, rfl⟩
    exact ⟨B, hB.indep, rfl⟩
  · rintro _ ⟨B, hB, rfl⟩
    rw [Set.mem_ofPred_eq, hsum B hB.subset_ground, (hbase B hB.indep).2 hB]
  · rintro x ⟨hxP, hxE⟩
    refine convexHull_mono ?_ (mem_convexHull_inter_of_eq hL ?_ hxP hxE)
    · rintro _ ⟨⟨I, hI, rfl⟩, hIE⟩
      rw [Set.mem_ofPred_eq, hsum I hI.subset_ground, Nat.cast_inj] at hIE
      exact ⟨I, (hbase I hI).1 hIE, rfl⟩
    · rintro _ ⟨I, hI, rfl⟩
      rw [hsum I hI.subset_ground, Nat.cast_le]
      exact hle I hI

end Matroid
