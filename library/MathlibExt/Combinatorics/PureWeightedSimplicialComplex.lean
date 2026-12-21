/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RationalSimplicialHomologyShared
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset

/-!
# Full support and normalization of face distributions

`faceDistribution_isWeighting` proves that the downward rule gives a full-support probability
distribution at each rank up to the top rank of a pure weighted simplicial complex.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PureWeightedSimplicialComplexWanted

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared (IsSimplicialComplex facesOfCard)
open scoped BigOperators

/-- **Pure simplicial complex of dimension `d`.** A finite family `K` of finite subsets of `ℕ` is
pure of dimension `d` when it is a simplicial complex (`IsSimplicialComplex`: `σ ∈ K` and `τ ⊆ σ`
imply `τ ∈ K`) and every face `σ ∈ K` is contained in some member of `facesOfCard K (d + 1)`, a face
with `d + 1` vertices.

Remarks.

**The source's claims beyond the statement above.** Lubotzky (ICM 2018, §2.1) sets "d = dim X =
max{i | X(i) ≠ ∅}" and assumes that "X is a pure simplicial complex of dimension d, i.e., for every
F ∈ X, there exists G ∈ X(d) with F ⊆ G". Here `d` is a parameter rather than the largest dimension
of a face, so the empty family is pure of every dimension.

A consequence, not part of the definition: downward closure puts `∅` in every nonempty `K`, so
`facesOfCard K 0 = {∅}`, the sources' convention `X(-1) = {∅}`. -/
def IsPure (K : Finset (Finset ℕ)) (d : ℕ) : Prop :=
  IsSimplicialComplex K ∧ ∀ σ ∈ K, ∃ τ ∈ facesOfCard K (d + 1), σ ⊆ τ

/-- **Full-support probability distribution on faces with `k` vertices.** A function
`prob : Finset ℕ → ℝ` is a weighting of the faces of `K` with `k` vertices when `prob σ = 0` for
`σ ∉ facesOfCard K k`, `prob σ > 0` for `σ ∈ facesOfCard K k`, and
`∑ σ ∈ facesOfCard K k, prob σ = 1`.

If `K` is pure of dimension `d`, a weighting at `k = d + 1` is a top weighting. At lower ranks
the predicate describes any full-support law on that rank, not necessarily the one induced from a
given top law.

Remarks.

**The source's claims beyond the statement above.** Dinur and Kaufman (FOCS 2017, §3.1) take `X`
to be "a pure simplicial complex of dimension d" and `D_d` to be "an arbitrary probability
distribution on X(d)", a distribution on the top faces. This predicate applies instead to any real
function at a single rank `k`; when `K` is pure of dimension `d`, a weighting at `k = d + 1` is such
a top distribution, with full support.

A consequence, not part of the definition: the sum condition forces `facesOfCard K k` to be
nonempty. -/
def IsWeighting (K : Finset (Finset ℕ)) (k : ℕ) (prob : Finset ℕ → ℝ) : Prop :=
  (∀ σ ∉ facesOfCard K k, prob σ = 0) ∧
    (∀ σ ∈ facesOfCard K k, 0 < prob σ) ∧
    (∑ σ ∈ facesOfCard K k, prob σ = 1)

/-- **Uniform weighting.** The function that gives each face with `d + 1` vertices of `K` the mass
`1 / |facesOfCard K (d + 1)|` and every other finite set `0`. It is a weighting when that face set
is nonempty (`uniformWeighting_isWeighting`).

Remarks.

**The source's claims beyond the statement above.** Lubotzky (ICM 2018, §3.2) gives a finite pure
simplicial complex of dimension `d` the weight
`w(F) = |{G ∈ X(d) : G ⊇ F}| / (|X(d)| · C(d + 1, i + 1))` for `F ∈ X(i)`, which at the top rank is
`1/|X(d)|`. Here the top-rank formula is applied to any family and is identically `0` when `K` has
no face with `d + 1` vertices. -/
noncomputable def uniformWeighting (K : Finset (Finset ℕ)) (d : ℕ) :
    Finset ℕ → ℝ :=
  fun σ => if σ ∈ facesOfCard K (d + 1) then
    1 / ((facesOfCard K (d + 1)).card : ℝ) else 0

/-- **Uniform weighting is a weighting.** For a finite family `K` of finite subsets of `ℕ` whose
face set `facesOfCard K (d + 1)` is nonempty, `uniformWeighting K d` is a full-support probability
distribution on that face set (`IsWeighting K (d + 1)`): each face gets mass `1` over the positive
number of faces, and the masses sum to `1`. This discharges the top-distribution hypothesis of
`faceDistribution_isWeighting` for the page's default `Π_d` (uniform on `X(d)`).

Remarks.

**The source's claims beyond the statement above.** Lubotzky (ICM 2018, §3.2) notes that his weight
"is a probability measure on X(i)"; at the top rank of a finite pure complex of dimension `d` this
is the statement above. Here only a nonempty top rank is needed. -/
theorem uniformWeighting_isWeighting (K : Finset (Finset ℕ)) (d : ℕ)
    (hne : (facesOfCard K (d + 1)).Nonempty) :
    IsWeighting K (d + 1) (uniformWeighting K d) := by
  have hcard : 0 < ((facesOfCard K (d + 1)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hval : ∀ σ ∈ facesOfCard K (d + 1),
      uniformWeighting K d σ = 1 / ((facesOfCard K (d + 1)).card : ℝ) := by
    intro σ hσ
    simp only [uniformWeighting, hσ, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ
    simp only [uniformWeighting, hσ, ↓reduceIte]
  · intro σ hσ
    rw [hval σ hσ]
    exact one_div_pos.mpr hcard
  · rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel (ne_of_gt hcard)

/-- **Induced face distribution (downward rule).** Given `probTop : Finset ℕ → ℝ`, the function on
finite sets that sends `τ ∈ facesOfCard K k` to
`(1 / C(d + 1, k)) * ∑ σ ∈ facesOfCard K (d + 1), τ ⊆ σ, probTop σ` and every other finite set to
`0`.

Remarks.

**The source's claims beyond the statement above.** Dinur and Kaufman (FOCS 2017, §3.1) start from a
pure complex of dimension `d` and "an arbitrary probability distribution" `D_d` on `X(d)`, choose
"s_d ∈ X(d) according to the distribution D_d, and then s_{d−1} ⊂ s_d by removing a random element
from s_d", inductively down to a vertex `s_0`, and note that the probability of `r ∈ X(i)` "is
directly proportional to the weight of top faces s ∈ X(d) that contain it". Oppenheim (Definition
2.1) calls a positive weight `m` balanced when, for `−1 ≤ j < n` and `τ ∈ X^(j)`,
`∑_{σ ∈ X^(j+1), σ ⊃ τ} m(σ) = m(τ)`; such weights are unnormalized, so they are not these
probabilities.

The source's chain stops at a vertex; the definition also allows `k = 0`. -/
noncomputable def faceDistribution (K : Finset (Finset ℕ)) (d k : ℕ)
    (probTop : Finset ℕ → ℝ) : Finset ℕ → ℝ :=
  fun τ => if τ ∈ facesOfCard K k then
    (1 / ((d + 1).choose k : ℝ)) *
      ∑ σ ∈ (facesOfCard K (d + 1)).filter (fun σ => τ ⊆ σ), probTop σ
    else 0

section Helpers

private theorem filter_facesOfCard_subset_eq_powersetCard {K : Finset (Finset ℕ)}
    (hK : IsSimplicialComplex K) {σ : Finset ℕ} (hσ : σ ∈ K) (k : ℕ) :
    (facesOfCard K k).filter (fun τ => τ ⊆ σ) = σ.powersetCard k := by
  ext τ
  simp only [facesOfCard, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun ⟨⟨_, hcard⟩, hsub⟩ => ⟨hsub, hcard⟩,
    fun ⟨hsub, hcard⟩ => ⟨⟨hK σ hσ τ hsub, hcard⟩, hsub⟩⟩

end Helpers

/-- **Face distributions are full-support probability distributions.** Let `K` be pure of
dimension `d` (`IsPure`) with a full-support probability distribution `probTop` on its `d`-faces
(`IsWeighting K (d+1)`). Then for every `k ≤ d + 1` (that is, `-1 ≤ i ≤ d` with `k = i + 1`),
the downward-rule distribution `faceDistribution K d k probTop` is a full-support probability
distribution on the faces with `k` vertices. Purity and the top full support force every lower
face set to be nonempty, so no extra nonemptiness hypothesis is needed.

At the `k = 0` endpoint (`i = -1`), `facesOfCard K 0 = {∅}` because `IsSimplicialComplex` is
downward-closed and `IsWeighting K (d+1)` forces `K` nonempty; the downward rule then gives the
empty face mass one (`Π_{-1}(∅) = 1` in the page's dimension notation). With
`probTop := uniformWeighting K d` (a weighting by `uniformWeighting_isWeighting` when the `d`-faces
are nonempty), this is the page's default uniform `Π_d`.

Sources: I. Oppenheim, "Local spectral expansion approach to high dimensional expanders
Part I: Descent of spectral gaps", Discrete & Computational Geometry 59 (2018) 293-330,
arXiv:1709.04431; I. Dinur, T. Kaufman, "High dimensional expanders imply agreement
expanders", FOCS (2017), ECCC TR17-089; A. Lubotzky, "High dimensional expanders",
Proceedings of the ICM (2018), arXiv:1712.02526. -/
public theorem faceDistribution_isWeighting
    (K : Finset (Finset ℕ)) (d k : ℕ) (probTop : Finset ℕ → ℝ)
    (hK : IsPure K d) (hProb : IsWeighting K (d + 1) probTop)
    (hk : k ≤ d + 1) :
    IsWeighting K k (faceDistribution K d k probTop)
    := by
  have hchoose : 0 < ((d + 1).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  refine ⟨?_, ?_, ?_⟩
  · intro τ hτ
    simp [faceDistribution, hτ]
  · intro τ hτ
    obtain ⟨σ, hσ, hsub⟩ := hK.2 τ (Finset.mem_filter.mp hτ).1
    rw [faceDistribution, ite_eq_left hτ]
    refine mul_pos (one_div_pos.mpr hchoose) (Finset.sum_pos ?_ ?_)
    · intro ρ hρ
      exact hProb.2.1 ρ (Finset.mem_filter.mp hρ).1
    · exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hsub⟩⟩
  · have hsum :
        (∑ τ ∈ facesOfCard K k,
          ∑ σ ∈ (facesOfCard K (d + 1)).filter (fun σ => τ ⊆ σ), probTop σ) =
          ∑ σ ∈ facesOfCard K (d + 1), ((d + 1).choose k : ℝ) * probTop σ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have ⟨hσK, hcard⟩ := Finset.mem_filter.mp hσ
      rw [← Finset.sum_filter, filter_facesOfCard_subset_eq_powersetCard hK.1 hσK,
        Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hcard]
    calc
      (∑ τ ∈ facesOfCard K k, faceDistribution K d k probTop τ) =
          (1 / ((d + 1).choose k : ℝ)) *
            ∑ τ ∈ facesOfCard K k,
              ∑ σ ∈ (facesOfCard K (d + 1)).filter (fun σ => τ ⊆ σ), probTop σ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ hτ => ite_eq_left hτ
      _ = 1 := by
        rw [hsum, ← Finset.mul_sum, hProb.2.2, mul_one, one_div_mul_cancel (ne_of_gt hchoose)]

end MathlibExt.Combinatorics.PureWeightedSimplicialComplexWanted
