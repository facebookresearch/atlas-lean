/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedSimplicialFaceLaws
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Localizing vertex functions to the links of a weighted simplicial complex

Let `X` be a pure weighted complex of dimension `d ≥ 2` and `f` a real function on its vertices.
Garland's method writes `⟨f, f⟩` and `⟨M f, f⟩`, where `M` is the random walk on the 1-skeleton of
`X`, as averages over the vertices `v` of the same quantities for the restriction of `f` to the
link of `v` (`garland_localization`). Eigenvalue bounds for the walks on the links therefore bound
the quadratic form of `M` on the functions whose restrictions they control.

## Main definitions

* `PureWeightedComplex.vertexInner`: the inner product of vertex functions weighted by the vertex
  distribution.
* `PureWeightedComplex.skeletonWalk`: the random walk on the 1-skeleton.
* `PureWeightedComplex.restrictToLink`: the restriction of a vertex function to a link.

## Implementation notes

The proofs express every probability through the total mass `star X s` of the top faces that
contain a set `s`: a `k`-vertex face `τ` has probability `star X τ / (d + 1).choose k`, the link of
`τ` gives `s` the mass `star X (s ∪ τ) / star X τ`, and each top face containing `s` contributes
once for each of its `d + 1 - |s|` further vertices.

## References

* H. Garland, "p-adic curvature and the cohomology of discrete subgroups of p-adic groups",
  Annals of Mathematics 97 (1973), 375–423 (not read; unverified).
* [I. Oppenheim, *Local spectral expansion approach to high dimensional expanders Part I: Descent
  of spectral gaps*][oppenheim2018descent] (not read; unverified).
-/

@[expose] public noncomputable section

namespace MathlibExt.Combinatorics

open RationalSimplicialHomologyShared (facesOfCard)
open RationalSimplicialHomologyShared renaming link → linkFamily
open Matrix

namespace PureWeightedComplex

variable {K : Finset (Finset ℕ)} {d k : ℕ}

/-- For a pure weighted complex `X` of dimension `d` and real functions `f` and `g` on its vertices,
the inner product `⟨f, g⟩ = ∑_u Π_0(u) f(u) g(u)` weighted by the vertex distribution `Π_0` of `X`.
The sum runs over the vertices `u`, given as one-element faces, and `Π_0(u)` is the probability
of drawing `u` when a top face is drawn from the weighting of `X` and then a uniform vertex of that
face. -/
def vertexInner (X : PureWeightedComplex K d) (f g : facesOfCard K 1 → ℝ) : ℝ :=
  ∑ u, (X.faceLaw (Nat.le_add_left 1 d) u).toReal * f u * g u

/-- For a pure weighted complex `X` of dimension `d ≥ 1`, the transition matrix `M` of the random
walk on its 1-skeleton, with the current vertex indexing rows, so that
`(M f)(u) = ∑_w M(u, w) f(w)` for a function `f` on the vertices. From a vertex `u` the walk moves
to `w` with probability proportional to the induced probability `Π_1({u, w})` if `{u, w}` is an
edge of `X`, and with probability `0` otherwise. As `X` is the link of its empty face, this is the
walk of that link, read on the vertices of `X`. -/
def skeletonWalk (X : PureWeightedComplex K d) (hd : 0 < d) :
    Matrix (facesOfCard K 1) (facesOfCard K 1) ℝ :=
  let toLink (u : facesOfCard K 1) : facesOfCard (linkFamily K X.emptyFace.val) 1 :=
    ⟨u.val, by
      have hu := Finset.mem_filter.mp u.property
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu.1, Finset.disjoint_empty_right _,
        (Finset.union_empty u.val).symm ▸ hu.1⟩, hu.2⟩⟩
  (X.link X.emptyFace hd).operator.submatrix toLink toLink

/-- For a finite family `K` of finite subsets of `ℕ`, a real function `f` on its one-element members
and a finite set `τ`, the restriction `f_τ` of `f` to the vertices of the link of `τ` in `K`. These
are the one-element members `{a}` of `K` with `a ∉ τ` and `{a} ∪ τ ∈ K`, and
`f_τ({a}) = f({a})`. -/
def restrictToLink (f : facesOfCard K 1 → ℝ) (τ : Finset ℕ) :
    facesOfCard (linkFamily K τ) 1 → ℝ := fun u =>
  f ⟨u.val, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp u.property).1).1,
    (Finset.mem_filter.mp u.property).2⟩⟩

-- The vertex distribution `Π_0`.
private def vertexMass (X : PureWeightedComplex K d) (u : facesOfCard K 1) : ℝ :=
  (X.faceLaw (Nat.le_add_left 1 d) u).toReal

-- The total mass of the top faces containing `s`.
private def star {r : ℕ} (X : PureWeightedComplexOfRank K r) (s : Finset ℕ) : ℝ :=
  ∑ σ : facesOfCard K r with s ⊆ σ.val, (X.topLaw σ).toReal

private theorem faceLaw_eq_star {r : ℕ} (X : PureWeightedComplexOfRank K r) (hk : k ≤ r)
    (τ : facesOfCard K k) : (X.faceLaw hk τ).toReal = star X τ.val / (r.choose k : ℝ) :=
  X.faceLaw_toReal hk τ

private theorem star_eq_zero {r : ℕ} (X : PureWeightedComplexOfRank K r) {s : Finset ℕ}
    (hs : s ∉ K) : star X s = 0 := by
  rw [star, Finset.filter_false_of_mem, Finset.sum_empty]
  exact fun σ _ h => hs (X.simplicial _ (Finset.mem_filter.mp σ.property).1 _ h)

private theorem star_pos {r : ℕ} (X : PureWeightedComplexOfRank K r) {s : Finset ℕ}
    (hs : s ∈ K) : 0 < star X s := by
  obtain ⟨σ, hσ⟩ := X.covers s hs
  exact Finset.sum_pos' (fun _ _ => ENNReal.toReal_nonneg)
    ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩,
      ENNReal.toReal_pos (X.top_pos σ).ne' (X.topLaw.apply_ne_top σ)⟩

private theorem star_empty {r : ℕ} (X : PureWeightedComplexOfRank K r) : star X ∅ = 1 := by
  have h := X.sum_faceLaw_toReal (le_refl r)
  rw [X.faceLaw_top] at h
  simpa [star] using h

-- Each top face containing `s` has `r - |s|` further vertices.
private theorem sum_star_union {r : ℕ} (X : PureWeightedComplexOfRank K r) (s : Finset ℕ) (a : ℝ) :
    (∑ v : facesOfCard K 1, if Disjoint s v.val then star X (s ∪ v.val) * a else 0) =
      ((r - s.card : ℕ) : ℝ) * star X s * a := by
  have step (v : facesOfCard K 1) : (if Disjoint s v.val then star X (s ∪ v.val) else 0) =
      ∑ σ : facesOfCard K r, if Disjoint s v.val ∧ s ∪ v.val ⊆ σ.val then
        (X.topLaw σ).toReal else 0 := by
    split_ifs with h
    · simp only [star, Finset.sum_filter, h, true_and]
    · simp only [h, false_and, ite_false, Finset.sum_const_zero]
  simp_rw [← ite_zero_mul, ← Finset.sum_mul, step]
  congr 1
  rw [Finset.sum_comm, star, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  obtain ⟨hσ, hc⟩ := Finset.mem_filter.mp σ.property
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  split_ifs with hs
  · congr 2
    calc _ = ((σ.val \ s).powersetCard 1).card := by
          refine Finset.card_nbij (·.val) (fun v hv => ?_) (fun _ _ _ _ h => Subtype.ext h)
            fun t ht => ?_
          · obtain ⟨hd, hu⟩ := (Finset.mem_filter.mp hv).2
            exact Finset.mem_powersetCard.mpr ⟨Finset.subset_sdiff.mpr
              ⟨Finset.subset_union_right.trans hu, hd.symm⟩, (Finset.mem_filter.mp v.property).2⟩
          · obtain ⟨ht, h1⟩ := Finset.mem_powersetCard.mp ht
            obtain ⟨hts, hd⟩ := Finset.subset_sdiff.mp ht
            exact ⟨⟨t, Finset.mem_filter.mpr ⟨X.simplicial _ hσ _ hts, h1⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.symm, Finset.union_subset hs hts⟩, rfl⟩
      _ = r - s.card := by
          rw [Finset.card_powersetCard, Nat.choose_one_right, Finset.card_sdiff_of_subset hs, hc]
  · rw [Finset.filter_false_of_mem fun v _ h => hs (Finset.subset_union_left.trans h.2)]
    simp

section Link

variable (X : PureWeightedComplex K d) (τ : facesOfCard K k) (hk : k < d)

-- Top faces of the link containing `s` are the top faces containing `s ∪ τ`, with `τ` removed.
include X in
private theorem sum_linkAmbientFacet (s : Finset ℕ) (hs : Disjoint s τ.val)
    (g : facesOfCard K (d + 1) → ℝ) :
    (∑ t : facesOfCard (linkFamily K τ.val) (d - k + 1) with s ⊆ t.val,
      g (linkAmbientFacet τ hk t)) = ∑ σ : facesOfCard K (d + 1) with s ∪ τ.val ⊆ σ.val, g σ := by
  have hdis (t : facesOfCard (linkFamily K τ.val) (d - k + 1)) : Disjoint t.val τ.val :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp t.property).1).2.1
  refine Finset.sum_nbij (linkAmbientFacet τ hk) (fun t ht => ?_) (fun t _ t' _ h => ?_)
    (fun σ hσ => ?_) fun _ _ => rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.union_subset_union_left (Finset.mem_filter.mp ht).2⟩
  · have h' : t.val ∪ τ.val = t'.val ∪ τ.val := congrArg Subtype.val h
    exact Subtype.ext (by rw [← Finset.union_sdiff_cancel_right (hdis t), h',
      Finset.union_sdiff_cancel_right (hdis t')])
  · obtain ⟨hsσ, hτσ⟩ := Finset.union_subset_iff.mp (Finset.mem_filter.mp hσ).2
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp σ.property
    refine ⟨⟨σ.val \ τ.val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨X.simplicial _ hm _ Finset.sdiff_subset, Finset.sdiff_disjoint,
        (Finset.sdiff_union_of_subset hτσ).symm ▸ hm⟩, ?_⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_sdiff.mpr ⟨hsσ, hs⟩⟩,
      Subtype.ext (Finset.sdiff_union_of_subset hτσ)⟩
    rw [Finset.card_sdiff_of_subset hτσ, hc, (Finset.mem_filter.mp τ.property).2]
    omega

private theorem star_link (s : Finset ℕ) (hs : Disjoint s τ.val) :
    star (X.link τ hk).complex s = star X (s ∪ τ.val) / star X τ.val := by
  have htop (t) : ((X.link τ hk).complex.topLaw t).toReal =
      (X.topLaw (linkAmbientFacet τ hk t)).toReal / star X τ.val := by
    change (X.topLaw (linkAmbientFacet τ hk t) *
      (∑' t', X.topLaw (linkAmbientFacet τ hk t'))⁻¹).toReal = _
    have h := X.sum_linkAmbientFacet τ hk ∅ (Finset.disjoint_empty_left _)
      fun σ => (X.topLaw σ).toReal
    simp only [Finset.empty_subset, Finset.filter_true, Finset.empty_union] at h
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => X.topLaw.apply_ne_top _, h, div_eq_mul_inv, star]
  rw [star, Finset.sum_congr rfl fun t _ => htop t, ← Finset.sum_div,
    X.sum_linkAmbientFacet τ hk s hs fun σ => (X.topLaw σ).toReal, ← star]

private theorem vertexMass_eq_star : X.vertexMass = fun u => star X u.val / (d + 1 : ℝ) := by
  ext u
  rw [vertexMass, faceLaw_eq_star, Nat.choose_one_right, Nat.cast_add, Nat.cast_one]

private theorem disjoint_link (u : facesOfCard (linkFamily K τ.val) 1) : Disjoint u.val τ.val :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp u.property).1).2.1

private theorem vertexMass_link (u : facesOfCard (linkFamily K τ.val) 1) :
    (X.link τ hk).complex.vertexMass u =
      star X (u.val ∪ τ.val) / (star X τ.val * ((d - k : ℕ) + 1)) := by
  simp only [vertexMass_eq_star, star_link X τ hk _ (disjoint_link τ u), div_div]

-- The joint law of a stationary step of the link's walk.
private theorem vertexMass_mul_operator (u w : facesOfCard (linkFamily K τ.val) 1) :
    (X.link τ hk).complex.vertexMass u * (X.link τ hk).operator u w =
      if Disjoint u.val w.val then star X (u.val ∪ w.val ∪ τ.val) /
        (star X τ.val * ((d - k : ℕ) + 1) * (d - k : ℕ)) else 0 := by
  set Y := (X.link τ hk).complex
  have h₂ : 2 ≤ d - k + 1 := by omega
  have hc : (0 : ℝ) < (d - k + 1).choose 2 := Nat.cast_pos.mpr (Nat.choose_pos h₂)
  have he : (0 : ℝ) < (d - k : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  have hgraph (w : facesOfCard (linkFamily K τ.val) 1) : ((X.link τ hk).graph u w).toReal =
      (if Disjoint u.val w.val then star Y (u.val ∪ w.val) else 0) /
        ((d - k + 1).choose 2 : ℝ) := by
    change (if he : u.val ∪ w.val ∈ facesOfCard (linkFamily K τ.val) 2 then
      Y.faceLaw h₂ ⟨_, he⟩ else 0).toReal = _
    have hu := (Finset.mem_filter.mp u.property).2
    have hw := (Finset.mem_filter.mp w.property).2
    split_ifs with h h' h'
    · exact faceLaw_eq_star Y h₂ _
    · have hcard := Finset.card_union_add_card_inter u.val w.val
      have := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp h')
      have := (Finset.mem_filter.mp h).2
      omega
    · rw [star_eq_zero Y fun hm => h (Finset.mem_filter.mpr ⟨hm, by
        rw [Finset.card_union_of_disjoint h', hu, hw]⟩), zero_div, ENNReal.toReal_zero]
    · rw [zero_div, ENNReal.toReal_zero]
  have hop : (X.link τ hk).operator u w = ((X.link τ hk).graph u w).toReal /
      ∑ w', ((X.link τ hk).graph u w').toReal := by
    have hne (w') : (X.link τ hk).graph u w' ≠ ⊤ := by
      change (if he : u.val ∪ w'.val ∈ facesOfCard (linkFamily K τ.val) 2 then
        Y.faceLaw h₂ ⟨_, he⟩ else 0) ≠ ⊤
      split_ifs
      · exact (Y.faceLaw h₂).apply_ne_top _
      · exact ENNReal.zero_ne_top
    change ((X.link τ hk).graph u w * (∑' w', (X.link τ hk).graph u w')⁻¹).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, tsum_fintype,
      ENNReal.toReal_sum fun w' _ => hne w', div_eq_mul_inv]
  have hu : 0 < star Y u.val := star_pos Y (Finset.mem_filter.mp u.property).1
  have hsum := sum_star_union Y u.val 1
  simp only [mul_one, (Finset.mem_filter.mp u.property).2, Nat.add_sub_cancel] at hsum
  rw [hop, Finset.sum_congr rfl fun w' _ => hgraph w', ← Finset.sum_div, hsum, hgraph,
    vertexMass_eq_star]
  split_ifs with h
  · rw [star_link X τ hk _ (Finset.disjoint_union_left.mpr
      ⟨disjoint_link τ u, disjoint_link τ w⟩)]
    have hτ : 0 < star X τ.val := star_pos X (Finset.mem_filter.mp τ.property).1
    field_simp
  · simp

-- A sum over the vertices of the link, extended by zero to the vertices of the complex.
private theorem sum_restrictToLink (H : facesOfCard K 1 → ℝ)
    (hH : ∀ u : facesOfCard K 1, u.val ∪ τ.val ∉ K → H u = 0) :
    ∑ u, restrictToLink H τ.val u = ∑ u, if Disjoint u.val τ.val then H u else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij_ne_zero (fun u _ _ => ⟨u.val, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp u.property).1).1,
        (Finset.mem_filter.mp u.property).2⟩⟩)
    (fun u _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, disjoint_link τ u⟩)
    (fun u _ _ u' _ _ h => Subtype.ext (Subtype.mk.inj h)) (fun u hu hne => ?_)
    fun _ _ _ => rfl
  obtain ⟨hK, h1⟩ := Finset.mem_filter.mp u.property
  exact ⟨⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hK, (Finset.mem_filter.mp hu).2,
    not_not.mp fun h => hne (hH u h)⟩, h1⟩⟩, Finset.mem_univ _, hne, rfl⟩

end Link

private theorem vertexMass_mul_skeletonWalk (X : PureWeightedComplex K d) (hd : 0 < d)
    (u w : facesOfCard K 1) : X.vertexMass u * X.skeletonWalk hd u w =
      if Disjoint u.val w.val then star X (u.val ∪ w.val) / ((d + 1) * d : ℝ) else 0 := by
  have h0 : X.emptyFace.val = ∅ := rfl
  have hu := Finset.mem_filter.mp u.property
  have hw := Finset.mem_filter.mp w.property
  have key := X.vertexMass_mul_operator X.emptyFace hd
    ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu.1, Finset.disjoint_empty_right _,
        (Finset.union_empty u.val).symm ▸ hu.1⟩, hu.2⟩⟩
    ⟨w.val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw.1, Finset.disjoint_empty_right _,
        (Finset.union_empty w.val).symm ▸ hw.1⟩, hw.2⟩⟩
  simp only [vertexMass_link, h0, Finset.union_empty, star_empty, one_mul, Nat.sub_zero] at key
  rw [vertexMass_eq_star]
  exact key

/-- For a pure weighted complex `X` of dimension `d ≥ 1` and vertices `u` and `w`, the walk on the
1-skeleton of `X` moves from `u` to `w` with probability `Π_1({u, w}) / (2 Π_0(u))` if `{u, w}` is
an edge of `X`, and with probability `0` otherwise, in particular if `u = w`. Here `Π_0` and `Π_1`
are the induced distributions on the vertices and on the edges of `X`.

Source: derived here. -/
theorem skeletonWalk_apply (X : PureWeightedComplex K d) (hd : 0 < d) (u w : facesOfCard K 1) :
    X.skeletonWalk hd u w = if h : u.val ∪ w.val ∈ facesOfCard K 2 then
      (X.faceLaw (Nat.succ_le_succ hd) ⟨_, h⟩).toReal /
        (2 * (X.faceLaw (Nat.le_add_left 1 d) u).toReal) else 0 := by
  have hu : 0 < X.vertexMass u := X.faceLaw_toReal_pos _ u
  have h1 := (Finset.mem_filter.mp u.property).2
  have h2 := (Finset.mem_filter.mp w.property).2
  refine mul_left_cancel₀ hu.ne' ?_
  rw [vertexMass_mul_skeletonWalk, ← vertexMass]
  have hc : ((d + 1).choose 2 : ℝ) = (d + 1) * d / 2 := by
    rw [Nat.cast_choose_two]
    push_cast
    ring
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_cases h : Disjoint u.val w.val
  · by_cases hK : u.val ∪ w.val ∈ K
    · have hf : u.val ∪ w.val ∈ facesOfCard K 2 := Finset.mem_filter.mpr
        ⟨hK, by rw [Finset.card_union_of_disjoint h, h1, h2]⟩
      rw [ite_eq_left h, dite_eq_left hf, faceLaw_eq_star, hc]
      field_simp
    · have hf : u.val ∪ w.val ∉ facesOfCard K 2 := fun hf => hK (Finset.mem_filter.mp hf).1
      rw [ite_eq_left h, dite_eq_right hf, star_eq_zero X hK, zero_div, mul_zero]
  · rw [ite_eq_right h, dite_eq_right, mul_zero]
    intro hf
    have := Finset.card_union_add_card_inter u.val w.val
    have := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp h)
    have := (Finset.mem_filter.mp hf).2
    omega

private theorem vertexInner_mulVec (X : PureWeightedComplex K d)
    (A : Matrix (facesOfCard K 1) (facesOfCard K 1) ℝ) (f g : facesOfCard K 1 → ℝ) :
    X.vertexInner (A *ᵥ f) g = ∑ u, ∑ w, X.vertexMass u * A u w * (f w * g u) := by
  simp only [vertexInner, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by rw [vertexMass]; ring

section Garland

variable (X : PureWeightedComplex K d) (hd : 2 ≤ d) (f : facesOfCard K 1 → ℝ)

private theorem inner_eq_sum_link : X.vertexInner f f = ∑ v, X.vertexMass v *
    (X.link v hd).complex.vertexInner (restrictToLink f v.val) (restrictToLink f v.val) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h1 (v : facesOfCard K 1) : X.vertexMass v *
      (X.link v hd).complex.vertexInner (restrictToLink f v.val) (restrictToLink f v.val) =
      ∑ u : facesOfCard K 1, if Disjoint u.val v.val then
        star X (u.val ∪ v.val) * (f u ^ 2 / ((d + 1) * d)) else 0 := by
    have hv : 0 < star X v.val := star_pos X (Finset.mem_filter.mp v.property).1
    rw [← sum_restrictToLink v (fun u => star X (u.val ∪ v.val) * (f u ^ 2 / ((d + 1) * d)))
      fun u h => by rw [star_eq_zero X h, zero_mul], vertexInner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← vertexMass, vertexMass_link, vertexMass_eq_star, Nat.cast_pred (by omega), sub_add_cancel,
      restrictToLink, restrictToLink]
    field_simp
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm, vertexInner]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_star_union, (Finset.mem_filter.mp u.property).2, Nat.add_sub_cancel, ← vertexMass,
    vertexMass_eq_star]
  field_simp

private theorem inner_skeletonWalk_eq_sum_link :
    X.vertexInner (X.skeletonWalk (Nat.zero_lt_of_lt hd) *ᵥ f) f = ∑ v, X.vertexMass v *
      (X.link v hd).complex.vertexInner
        ((X.link v hd).operator *ᵥ restrictToLink f v.val) (restrictToLink f v.val) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let F (u w v : facesOfCard K 1) : ℝ := if Disjoint u.val w.val then
    star X (u.val ∪ w.val ∪ v.val) * (f w * f u / ((d + 1) * d * (d - 1))) else 0
  have h1 (v : facesOfCard K 1) : X.vertexMass v *
      (X.link v hd).complex.vertexInner
        ((X.link v hd).operator *ᵥ restrictToLink f v.val) (restrictToLink f v.val) =
      ∑ u : facesOfCard K 1, ∑ w : facesOfCard K 1,
        if Disjoint (u.val ∪ w.val) v.val then F u w v else 0 := by
    have hv : 0 < star X v.val := star_pos X (Finset.mem_filter.mp v.property).1
    have hF (u w : facesOfCard K 1) (h : u.val ∪ v.val ∉ K ∨ w.val ∪ v.val ∉ K) :
        F u w v = 0 := by
      have : u.val ∪ w.val ∪ v.val ∉ K := fun hm => h.elim
        (fun h => h (X.simplicial _ hm _
          (Finset.union_subset_union_left Finset.subset_union_left)))
        fun h => h (X.simplicial _ hm _
          (Finset.union_subset_union_left Finset.subset_union_right))
      simp only [F, star_eq_zero X this, zero_mul, ite_self]
    have h2 (u : facesOfCard K 1) : ∑ w, restrictToLink (F u · v) v.val w =
        ∑ w, if Disjoint w.val v.val then F u w v else 0 :=
      sum_restrictToLink v _ fun w h => hF u w (.inr h)
    have h3 := sum_restrictToLink v (fun u => ∑ w, restrictToLink (F u · v) v.val w)
      fun u h => Finset.sum_eq_zero fun w _ => hF u _ (.inl h)
    refine Eq.trans ?_ (h3.trans (Finset.sum_congr rfl fun u _ => ?_))
    · rw [vertexInner_mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, restrictToLink]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [vertexMass_mul_operator, vertexMass_eq_star, Nat.cast_pred (by omega),
        sub_add_cancel]
      simp only [restrictToLink, F]
      split_ifs
      · field_simp
      · simp
    · simp only [h2, Finset.disjoint_union_left, ite_and]
      split_ifs with h
      · rfl
      · simp
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm, vertexInner_mulVec]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [vertexMass_mul_skeletonWalk]
  simp only [F]
  split_ifs with h
  · rw [sum_star_union, Finset.card_union_of_disjoint h, (Finset.mem_filter.mp u.property).2,
      (Finset.mem_filter.mp w.property).2, Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  · simp

end Garland

-- Diagonalize a self-adjoint operator to bound its quadratic form by its eigenvalues.
private theorem inner_apply_le {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (B : InnerProductSpace.Core ℝ E) (T : E →ₗ[ℝ] E)
    (hT : ∀ x y, B.inner (T x) y = B.inner x (T y)) (c : ℝ)
    (hc : ∀ x ≠ 0, ∀ μ : ℝ, T x = μ • x → μ ≤ c) (x : E) :
    B.inner (T x) x ≤ c * B.inner x x := by
  let _ : NormedAddCommGroup E := B.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ E := InnerProductSpace.ofCore B.toCore
  have hs : T.IsSymmetric := hT
  let b := hs.eigenvectorBasis rfl
  change inner ℝ (T x) x ≤ c * inner ℝ x x
  rw [← b.sum_inner_mul_inner (T x) x, ← b.sum_inner_mul_inner x x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hb := hs.apply_eigenvectorBasis rfl i
  rw [hs x (b i), hb, inner_smul_right, mul_assoc]
  refine mul_le_mul_of_nonneg_right (hc (b i) (b.orthonormal.ne_zero i) _ hb) ?_
  rw [real_inner_comm]
  exact mul_self_nonneg _

-- `vertexInner` as an inner product on a space of vertex functions.
private abbrev vertexCore (X : PureWeightedComplex K d) (W : Submodule ℝ (facesOfCard K 1 → ℝ)) :
    InnerProductSpace.Core ℝ W where
  inner f g := X.vertexInner f g
  conj_inner_symm f g := Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  re_inner_nonneg f := Finset.sum_nonneg fun u _ => by
    rw [mul_assoc]
    exact mul_nonneg ENNReal.toReal_nonneg (mul_self_nonneg _)
  add_left f g h := by
    simp only [vertexInner, Submodule.coe_add, Pi.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib]
  smul_left f g r := by
    simp only [vertexInner, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, conj_trivial,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  definite f hf := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => by
      rw [mul_assoc]
      exact mul_nonneg ENNReal.toReal_nonneg (mul_self_nonneg _)).mp hf
    ext u
    have hu := h u (Finset.mem_univ _)
    rw [mul_assoc] at hu
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left (X.faceLaw_toReal_pos _ u).ne')

-- For a self-adjoint `A`, a bound on its eigenvalues on an invariant subspace `W` bounds its
-- quadratic form on `W`.
private theorem vertexInner_mulVec_le (X : PureWeightedComplex K d)
    (A : Matrix (facesOfCard K 1) (facesOfCard K 1) ℝ)
    (hA : ∀ u w, X.vertexMass u * A u w = X.vertexMass w * A w u)
    (W : Submodule ℝ (facesOfCard K 1 → ℝ)) (hW : ∀ g ∈ W, A *ᵥ g ∈ W) (c : ℝ)
    (hc : ∀ g ∈ W, g ≠ 0 → ∀ μ : ℝ, A *ᵥ g = μ • g → μ ≤ c) (g) (hg : g ∈ W) :
    X.vertexInner (A *ᵥ g) g ≤ c * X.vertexInner g g := by
  refine inner_apply_le (X.vertexCore W) (A.mulVecLin.restrict hW) (fun f g => ?_) c
    (fun g hg μ h => hc g g.property (fun h0 => hg (Subtype.ext h0)) μ (congrArg Subtype.val h))
    ⟨g, hg⟩
  change X.vertexInner (A *ᵥ f.val) g.val = X.vertexInner f.val (A *ᵥ g.val)
  rw [vertexInner_mulVec, show X.vertexInner f.val (A *ᵥ g.val) = X.vertexInner (A *ᵥ g.val) f.val
    from Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _, vertexInner_mulVec,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  rw [hA w u, mul_comm (f.val u)]

/-- **Garland's method: localization to the vertex links.** Let `X` be a pure weighted complex of
dimension `d ≥ 2`: a finite family of finite subsets of `ℕ`, closed under taking subsets, in which
every member lies in a top face, a member with `d + 1` elements, together with a probability
distribution on the top faces that gives each of them positive mass. Let `f` be a real function on
the vertices of `X`, `Π_0` the induced distribution on the vertices, `⟨·, ·⟩` the inner product
weighted by `Π_0`, and `M` the random walk on the 1-skeleton of `X`, which sends `f` to its average
after one step. For a vertex `v`, let `X_v` be the link of `v`, whose top faces `σ ∖ v`, for the
top faces `σ` of `X` that contain `v`, have probabilities proportional to those of `σ`. Let `f_v`
be the restriction of `f` to the vertices of `X_v`, `⟨·, ·⟩_v` the inner product weighted by the
vertex distribution of `X_v`, and `M_v` the random walk on the 1-skeleton of `X_v`. Then

* `⟨f, f⟩ = ∑_v Π_0(v) ⟨f_v, f_v⟩_v`;
* `⟨M f, f⟩ = ∑_v Π_0(v) ⟨M_v f_v, f_v⟩_v`;
* bounds on the eigenvalues of the walks `M_v` transfer to `M`. Let `c` be a real number and, for
  each vertex `v`, let `W_v` be a linear subspace of the real functions on the vertices of `X_v`
  that `M_v` maps into itself, and suppose that `f_v ∈ W_v` for every `v`. If for every `v` each
  real eigenvalue of `M_v` with an eigenfunction in `W_v` is at most `c`, then
  `⟨M f, f⟩ ≤ c ⟨f, f⟩`. If instead each of them is at least `c`, then `c ⟨f, f⟩ ≤ ⟨M f, f⟩`.

The last clause states which functions `f` a bound on the links controls: those whose restriction
to every link lies in the part of the function space that the bound covers. When every `W_v` is the
whole space, it applies to every `f`.

Source: H. Garland, "p-adic curvature and the cohomology of discrete subgroups of p-adic groups",
Annals of Mathematics 97 (1973), 375–423 (not read; unverified), and [I. Oppenheim, *Local spectral
expansion approach to high dimensional expanders Part I: Descent of spectral
gaps*][oppenheim2018descent] (not read; unverified). The proof, and the form of the last clause
with the subspaces `W_v`, are derived here. -/
theorem garland_localization (X : PureWeightedComplex K d) (hd : 2 ≤ d)
    (f : facesOfCard K 1 → ℝ) :
    X.vertexInner f f = ∑ v, (X.faceLaw (Nat.le_add_left 1 d) v).toReal *
        (X.link v hd).complex.vertexInner (restrictToLink f v.val) (restrictToLink f v.val) ∧
    X.vertexInner (X.skeletonWalk (Nat.zero_lt_of_lt hd) *ᵥ f) f =
      ∑ v, (X.faceLaw (Nat.le_add_left 1 d) v).toReal *
        (X.link v hd).complex.vertexInner
          ((X.link v hd).operator *ᵥ restrictToLink f v.val) (restrictToLink f v.val) ∧
    ∀ (W : ∀ v : facesOfCard K 1, Submodule ℝ (facesOfCard (linkFamily K v.val) 1 → ℝ)) (c : ℝ),
      (∀ v, ∀ g ∈ W v, (X.link v hd).operator *ᵥ g ∈ W v) →
      (∀ v, restrictToLink f v.val ∈ W v) →
      ((∀ v, ∀ g ∈ W v, g ≠ 0 → ∀ μ : ℝ, (X.link v hd).operator *ᵥ g = μ • g → μ ≤ c) →
        X.vertexInner (X.skeletonWalk (Nat.zero_lt_of_lt hd) *ᵥ f) f ≤ c * X.vertexInner f f) ∧
      ((∀ v, ∀ g ∈ W v, g ≠ 0 → ∀ μ : ℝ, (X.link v hd).operator *ᵥ g = μ • g → c ≤ μ) →
        c * X.vertexInner f f ≤ X.vertexInner (X.skeletonWalk (Nat.zero_lt_of_lt hd) *ᵥ f) f) := by
  have h1 := X.inner_eq_sum_link hd f
  have h2 := X.inner_skeletonWalk_eq_sum_link hd f
  refine ⟨h1, h2, fun W c hW hf => ?_⟩
  have hsymm (v u w) : (X.link v hd).complex.vertexMass u * (X.link v hd).operator u w =
      (X.link v hd).complex.vertexMass w * (X.link v hd).operator w u := by
    simp only [vertexMass_mul_operator, disjoint_comm (a := u.val), Finset.union_comm u.val]
  rw [h1, h2, Finset.mul_sum]
  refine ⟨fun hc => ?_, fun hc => ?_⟩ <;> refine Finset.sum_le_sum fun v _ => ?_ <;>
    rw [mul_left_comm] <;> refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  · exact vertexInner_mulVec_le _ _ (hsymm v) (W v) (hW v) c (hc v) _ (hf v)
  -- the lower bound is the upper bound for `-M_v`
  · have h := vertexInner_mulVec_le (X.link v hd).complex (-(X.link v hd).operator)
      (fun u w => by
        change _ * -((X.link v hd).operator u w) = _ * -((X.link v hd).operator w u)
        rw [mul_neg, mul_neg, hsymm v u w]) (W v)
      (fun g hg => by rw [neg_mulVec]; exact (W v).neg_mem (hW v g hg)) (-c)
      (fun g hg h0 μ h => le_neg.mpr (hc v g hg h0 (-μ) (by
        rw [neg_smul, ← h, neg_mulVec, neg_neg]))) _ (hf v)
    simp only [neg_mulVec, vertexInner, Pi.neg_apply, mul_neg, neg_mul,
      Finset.sum_neg_distrib, neg_le_neg_iff] at h
    exact h

end PureWeightedComplex

end MathlibExt.Combinatorics
