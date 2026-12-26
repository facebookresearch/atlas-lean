/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BinaryCochain
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

/-!
# Coboundary expansion, cosystolic expansion, and topological overlap

This module defines coboundary and cosystolic expansion over `ℤ₂` for pure weighted simplicial
complexes (`MathlibExt.Combinatorics.BinaryCochain`), the complete `d`-dimensional complex on `n`
vertices, and the geometric realization and topological overlap property.

Main definitions:

* `coboundaryDist`, `coboundaryExpansion`, `IsCoboundaryExpander`: distance of a binary cochain
  to the coboundary subspace, the coboundary expansion constant $h^i(X)$ for $0 \le i < d$, and
  the $\varepsilon$-coboundary expander predicate.
* `cocycleDist`, `cocycleExpansion`, `cosystole`, `IsCosystolicExpanderAt`, `IsCosystolicExpander`:
  distance to cocycles, the cocycle expansion constant, the $i$-th cosystole (`EReal`, equal to
  `⊤` when $Z^i = B^i$), and the per-degree and global $(\varepsilon, \mu)$-cosystolic expander
  predicates.
* `completeComplexFaces`, `completeComplex`: the skeleton of dimension at most $d$ on
  `Finset.range n`, and the $d$-complex $\Delta_n^{(d)}$ with uniform top-face law when
  $d + 1 \le n$.
* `simplicialRealization`, `closedSimplex`, `vertexPoint`, `HasTopologicalOverlap`,
  `HasUniformTopologicalOverlap`: the barycentric geometric realization $|K|$ of a finite simplicial
  complex `K` and the weighted-mass and uniform-fraction $c$-topological overlap properties for
  continuous maps $|K| \to \mathbb{R}^d$.

Deferred results (`linial_meshulam_complete`, `gromov_topological_overlap`,
`gromov_topological_overlap_uniform`) live in
`WantedExt.Combinatorics.CoboundaryExpansionWanted`.

## References

* [N. Linial and R. Meshulam][linial2006homological],
  *Homological connectivity of random 2-complexes*, Combinatorica 26 (2006), 475–487.
* [R. Meshulam and N. Wallach][meshulam2006homologicalv1],
  *Homological connectivity of random $k$-dimensional complexes*,
  arXiv:math/0609773v1 (Random Structures Algorithms 34 (2009), 408–417).
* [M. Gromov][gromov2010singularities],
  *Singularities, expanders and topology of maps. Part 2*, Geom. Funct. Anal. 20 (2010), 416–526.
* [D. Dotterrer, T. Kaufman, and U. Wagner][dotterrer2016expansion],
  *On Expansion and Topological Overlap*, SoCG 2016 / arXiv:1506.04558.
* [S. Evra and T. Kaufman][evra2016bounded],
  *Bounded degree cosystolic expanders of every dimension*, STOC 2016 / arXiv:1510.00839.
* [T. Kaufman, D. Kazhdan, and A. Lubotzky][kaufman2014ramanujanv1],
  *Ramanujan Complexes and bounded degree topological expanders*,
  arXiv:1408.6351v1 (FOCS 2014, 484–493).
* [A. Lubotzky][lubotzky2018high],
  *High dimensional expanders*, Proc. ICM 2018 / arXiv:1712.02526.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Combinatorics.CoboundaryExpansion

open MathlibExt.Combinatorics
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MathlibExt.Combinatorics.BinaryCochain

section BasicCochains

private theorem nonempty_of_facesOfCard {K : Finset (Finset ℕ)} {d : ℕ}
    (X : PureWeightedComplex K d) : (facesOfCard K (d + 1)).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have : IsEmpty (facesOfCard K (d + 1)) := ⟨fun σ => by simpa [h] using σ.2⟩
  have h1 := X.topLaw.tsum_coe
  rw [tsum_fintype, Finset.univ_eq_empty, Finset.sum_empty] at h1
  exact zero_ne_one h1

private theorem boundaryMatrix_eq_zero_iff {K : Finset (Finset ℕ)} {k : ℕ}
    (τ : facesOfCard K k) (σ : facesOfCard K (k + 1)) :
    boundaryMatrix K k τ σ = 0 ↔ ¬ τ.1 ⊆ σ.1 := by
  have hτc : τ.1.card = k := (Finset.mem_filter.mp τ.2).2
  have hσc : σ.1.card = k + 1 := (Finset.mem_filter.mp σ.2).2
  by_cases hsub : τ.1 ⊆ σ.1
  · have hdiff : (σ.1 \ τ.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hσc, hτc]
      omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdiff
    have hvσ : v ∈ σ.1 :=
      (Finset.sdiff_subset (s := σ.1) (t := τ.1)) (hv ▸ Finset.mem_singleton_self v)
    have hvτ : v ∉ τ.1 := fun h => by
      have : v ∈ σ.1 \ τ.1 := hv ▸ Finset.mem_singleton_self v
      exact (Finset.mem_sdiff.mp this).2 h
    have herase_eq : ∀ x ∈ σ.1, (σ.1.erase x = τ.1) ↔ x = v := by
      intro x hxσ
      constructor
      · intro her
        have hxτ : x ∉ τ.1 := her ▸ Finset.notMem_erase x σ.1
        have hx_diff : x ∈ σ.1 \ τ.1 := Finset.mem_sdiff.mpr ⟨hxσ, hxτ⟩
        simpa [hv] using hx_diff
      · rintro rfl
        have hsd := Finset.union_sdiff_of_subset hsub
        rw [hv, Finset.union_comm, Finset.singleton_union] at hsd
        rw [← hsd, Finset.erase_insert hvτ]
    have hbm : boundaryMatrix K k τ σ = (-1 : ℚ) ^ {x ∈ σ.1 | x < v}.card := by
      unfold boundaryMatrix
      rw [Finset.sum_eq_single v]
      · simp [(herase_eq v hvσ).mpr rfl]
      · intro x hxσ hxv
        have hne : σ.1.erase x ≠ τ.1 := fun h => hxv ((herase_eq x hxσ).mp h)
        simp [hne]
      · intro hnot
        exact absurd hvσ hnot
    have hbm_ne : boundaryMatrix K k τ σ ≠ 0 := by
      rw [hbm]
      exact pow_ne_zero _ (by norm_num)
    simp [hsub, hbm_ne]
  · have hbm : boundaryMatrix K k τ σ = 0 := by
      unfold boundaryMatrix
      apply Finset.sum_eq_zero
      intro x hxσ
      have hne : σ.1.erase x ≠ τ.1 := fun h =>
        hsub (h ▸ Finset.erase_subset x σ.1)
      simp [hne]
    simp [hsub, hbm]

private theorem coboundary_apply {K : Finset (Finset ℕ)} {k : ℕ}
    (f : BinaryCochain K k) (σ : facesOfCard K (k + 1)) :
    coboundary K k f σ =
      (Finset.univ.filter fun τ : facesOfCard K k => τ.1 ⊆ σ.1).sum f := by
  change ((boundaryMatrix K k).transpose.map
    fun a => if a = 0 then (0 : ZMod 2) else 1).mulVecLin f σ = _
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.map_apply, Matrix.transpose_apply,
    dotProduct]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hsub : τ.1 ⊆ σ.1
  · have hne : boundaryMatrix K k τ σ ≠ 0 :=
      (boundaryMatrix_eq_zero_iff τ σ).not.mpr (by simp [hsub])
    simp [hsub, hne]
  · have heq : boundaryMatrix K k τ σ = 0 := (boundaryMatrix_eq_zero_iff τ σ).mpr hsub
    simp [hsub, heq]

private theorem card_powersetCard_inter_pair {σ ρ : Finset ℕ} {k : ℕ}
    (hρ : ρ ⊆ σ) (hσ : σ.card = k + 2) (hρc : ρ.card = k) :
    ((σ.powersetCard (k + 1)).filter fun τ => ρ ⊆ τ).card = 2 := by
  have hsub : (σ \ ρ).card = 2 := by
    rw [Finset.card_sdiff_of_subset hρ, hσ, hρc]
    omega
  obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hsub
  have haσ : a ∈ σ :=
    (Finset.sdiff_subset (s := σ) (t := ρ)) (hpair ▸ Finset.mem_insert_self a {b})
  have hbσ : b ∈ σ :=
    (Finset.sdiff_subset (s := σ) (t := ρ)) (hpair ▸ by simp)
  have haρ : a ∉ ρ := fun h => by
    have : a ∈ σ \ ρ := hpair ▸ Finset.mem_insert_self a {b}
    exact (Finset.mem_sdiff.mp this).2 h
  have hbρ : b ∉ ρ := fun h => by
    have : b ∈ σ \ ρ := hpair ▸ by simp
    exact (Finset.mem_sdiff.mp this).2 h
  have hset :
      (σ.powersetCard (k + 1)).filter (fun τ => ρ ⊆ τ) = {insert a ρ, insert b ρ} := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hτσ, hτc⟩, hρτ⟩
      have hdiff_sub : τ \ ρ ⊆ σ \ ρ := Finset.sdiff_subset_sdiff hτσ le_rfl
      have hdiff_card : (τ \ ρ).card = 1 := by
        rw [Finset.card_sdiff_of_subset hρτ, hτc, hρc]
        omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff_card
      have hx_mem : x ∈ σ \ ρ := hdiff_sub (hx ▸ Finset.mem_singleton_self x)
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hx_mem
      have hτ_eq : τ = insert x ρ := by
        have := Finset.union_sdiff_of_subset hρτ
        rw [hx, Finset.union_comm, Finset.singleton_union] at this
        exact this.symm
      rcases hx_mem with rfl | rfl
      · exact Or.inl hτ_eq
      · exact Or.inr hτ_eq
    · rintro (rfl | rfl)
      · refine ⟨⟨Finset.insert_subset_iff.mpr ⟨haσ, hρ⟩, ?_⟩,
          Finset.subset_insert a ρ⟩
        rw [Finset.card_insert_of_notMem haρ, hρc]
      · refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hbσ, hρ⟩, ?_⟩,
          Finset.subset_insert b ρ⟩
        rw [Finset.card_insert_of_notMem hbρ, hρc]
  rw [hset, Finset.card_pair]
  intro heq
  apply hab
  have : a ∈ insert b ρ := heq ▸ Finset.mem_insert_self a ρ
  simpa [haρ] using this

/-- **Coboundary of a coboundary vanishes.** In binary simplicial cohomology, $\delta_{k+1} \circ
\delta_k = 0$ because every codimension-$2$ face $\rho \subset \sigma$ lies in exactly two
codimension-$1$ faces of $\sigma$, which cancel modulo $2$.

Sources:
- [R. Meshulam and N. Wallach, §1, printed p. 2][meshulam2006homologicalv1].
- [A. Lubotzky, §2.1][lubotzky2018high]. -/
theorem coboundary_coboundary {K : Finset (Finset ℕ)} (hK : IsSimplicialComplex K)
    (k : ℕ) (f : BinaryCochain K k) :
    coboundary K (k + 1) (coboundary K k f) = 0 := by
  ext ⟨σ, hσ⟩
  have hσK : σ ∈ K := (Finset.mem_filter.mp hσ).1
  have hσc : σ.card = k + 2 := (Finset.mem_filter.mp hσ).2
  simp only [Pi.zero_apply]
  rw [coboundary_apply]
  simp_rw [coboundary_apply]
  rw [Finset.sum_comm' (t' := Finset.univ)
    (s' := fun ρ : facesOfCard K k =>
      Finset.univ.filter fun τ : facesOfCard K (k + 1) => ρ.1 ⊆ τ.1 ∧ τ.1 ⊆ σ)]
  · apply Finset.sum_eq_zero
    intro ρ _
    have hcard : (Finset.univ.filter fun τ : facesOfCard K (k + 1) =>
        ρ.1 ⊆ τ.1 ∧ τ.1 ⊆ σ).card = if ρ.1 ⊆ σ then 2 else 0 := by
      split_ifs with hρσ
      · have hρc : ρ.1.card = k := (Finset.mem_filter.mp ρ.2).2
        have hinj : Finset.image Subtype.val
            (Finset.univ.filter fun τ : facesOfCard K (k + 1) => ρ.1 ⊆ τ.1 ∧ τ.1 ⊆ σ) =
            (σ.powersetCard (k + 1)).filter fun τ => ρ.1 ⊆ τ := by
          ext τ
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_powersetCard, Subtype.exists]
          constructor
          · rintro ⟨τ', hτ'K, ⟨hρτ', hτ'σ⟩, rfl⟩
            exact ⟨⟨hτ'σ, (Finset.mem_filter.mp hτ'K).2⟩, hρτ'⟩
          · rintro ⟨⟨hτσ, hτc⟩, hρτ⟩
            exact ⟨τ, Finset.mem_filter.mpr ⟨hK σ hσK τ hτσ, hτc⟩,
              ⟨hρτ, hτσ⟩, rfl⟩
        rw [← Finset.card_image_of_injective _ Subtype.coe_injective, hinj]
        exact card_powersetCard_inter_pair hρσ hσc hρc
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro τ _ h
        exact hρσ (h.1.trans h.2)
    rw [Finset.sum_const, hcard]
    split_ifs
    · generalize f ρ = a
      fin_cases a <;> rfl
    · simp
  · intro τ ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto

/-- **Coboundaries are cocycles.** $B^i(K; \mathbb{F}_2) \subseteq Z^i(K; \mathbb{F}_2)$. -/
theorem coboundaries_le_cocycles {K : Finset (Finset ℕ)} (hK : IsSimplicialComplex K)
    (i : ℕ) : coboundaries K i ≤ cocycles K i := by
  rintro f ⟨g, rfl⟩
  exact coboundary_coboundary hK i g

/-- **Augmented $0$-coboundaries are constant.** On any simplicial complex `K`, `coboundaries K 0`
consists solely of the constant `0` and constant `1` cochains.

Sources:
- [D. Dotterrer, T. Kaufman, and U. Wagner, §1 ("Cellular Cochains")][dotterrer2016expansion],
  eq. (2) and footnote 2. -/
theorem coboundaries_zero_eq (K : Finset (Finset ℕ)) (hK : IsSimplicialComplex K) :
    (coboundaries K 0 : Set (BinaryCochain K 1)) = {0, 1} := by
  by_cases hne : K.Nonempty
  · have hempty : ∅ ∈ facesOfCard K 0 := by
      obtain ⟨σ, hσ⟩ := hne
      exact Finset.mem_filter.mpr ⟨hK σ hσ ∅ (Finset.empty_subset σ), Finset.card_empty⟩
    ext f
    simp only [SetLike.mem_coe, coboundaries, LinearMap.mem_range,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, rfl⟩
      have hval : ∀ v : facesOfCard K 1, coboundary K 0 c v = c ⟨∅, hempty⟩ := by
        intro v
        rw [coboundary_apply]
        have huniq : (Finset.univ.filter fun τ : facesOfCard K 0 => τ.1 ⊆ v.1) =
            {⟨∅, hempty⟩} := by
          ext ⟨τ, hτ⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Subtype.mk.injEq]
          rw [Finset.card_eq_zero.mp (Finset.mem_filter.mp hτ).2]
          exact ⟨fun _ => rfl, fun _ => Finset.empty_subset _⟩
        rw [huniq, Finset.sum_singleton]
      have hc : c ⟨∅, hempty⟩ = 0 ∨ c ⟨∅, hempty⟩ = 1 := by
        generalize c ⟨∅, hempty⟩ = x
        fin_cases x
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hc with hc | hc
      · left
        ext v
        simpa [hc] using hval v
      · right
        ext v
        simpa [hc] using hval v
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · refine ⟨fun _ => 1, ?_⟩
        ext v
        rw [coboundary_apply]
        have huniq : (Finset.univ.filter fun τ : facesOfCard K 0 => τ.1 ⊆ v.1) =
            {⟨∅, hempty⟩} := by
          ext ⟨τ, hτ⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Subtype.mk.injEq]
          rw [Finset.card_eq_zero.mp (Finset.mem_filter.mp hτ).2]
          exact ⟨fun _ => rfl, fun _ => Finset.empty_subset _⟩
        rw [huniq, Finset.sum_singleton]
        rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsub : Subsingleton (BinaryCochain K 1) := by
      refine ⟨fun _ _ => ?_⟩
      ext ⟨_, hv⟩
      exfalso
      have hmem := (Finset.mem_filter.mp hv).1
      simp [hne] at hmem
    ext f
    simp only [SetLike.mem_coe, coboundaries, LinearMap.mem_range,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro _
      exact Or.inl (Subsingleton.elim f 0)
    · rintro (rfl | rfl)
      · exact ⟨0, Subsingleton.elim _ 0⟩
      · exact ⟨0, Subsingleton.elim _ 1⟩

theorem weightedNorm_nonneg {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) (f : BinaryCochain K (i + 1)) :
    0 ≤ weightedNorm X hi f := by
  classical
  unfold weightedNorm
  apply Finset.sum_nonneg
  intro σ _
  exact ENNReal.toReal_nonneg

theorem weightedNorm_eq_zero_iff {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) (f : BinaryCochain K (i + 1)) :
    weightedNorm X hi f = 0 ↔ f = 0 := by
  classical
  unfold weightedNorm
  have hpos : ∀ σ : facesOfCard K (i + 1),
      0 < (X.faceLaw (by omega : i + 1 ≤ d + 1) σ).toReal :=
    fun σ => X.faceLaw_toReal_pos (by omega : i + 1 ≤ d + 1) σ
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => ENNReal.toReal_nonneg)]
  constructor
  · intro h
    ext σ
    by_contra hne
    have h0 := h σ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    exact absurd h0 (ne_of_gt (hpos σ))
  · rintro rfl σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, Pi.zero_apply, ne_eq, not_true_eq_false,
      and_false] at hσ

theorem weightedNorm_add_le {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) (f g : BinaryCochain K (i + 1)) :
    weightedNorm X hi (f + g) ≤ weightedNorm X hi f + weightedNorm X hi g := by
  classical
  unfold weightedNorm
  let s := Finset.univ.filter fun σ : facesOfCard K (i + 1) => f σ ≠ 0
  let t := Finset.univ.filter fun σ : facesOfCard K (i + 1) => g σ ≠ 0
  have hsub :
      (Finset.univ.filter fun σ : facesOfCard K (i + 1) => (f + g) σ ≠ 0) ⊆ s ∪ t := by
    intro σ hσ
    simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Pi.add_apply] at hσ ⊢
    by_contra hboth
    push Not at hboth
    exact hσ (by simp [hboth.1, hboth.2])
  have hui := Finset.sum_union_inter (s₁ := s) (s₂ := t)
    (f := fun σ => (X.faceLaw (by omega : i + 1 ≤ d + 1) σ).toReal)
  have hinter :
      0 ≤ (s ∩ t).sum (fun σ => (X.faceLaw (by omega : i + 1 ≤ d + 1) σ).toReal) :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  calc
    (Finset.univ.filter fun σ => (f + g) σ ≠ 0).sum
        (fun σ => (X.faceLaw (by omega : i + 1 ≤ d + 1) σ).toReal)
      ≤ (s ∪ t).sum (fun σ => (X.faceLaw (by omega : i + 1 ≤ d + 1) σ).toReal) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ENNReal.toReal_nonneg)
    _ ≤ s.sum (fun σ => (X.faceLaw (by omega : i + 1 ≤ d + 1) σ).toReal) +
          t.sum (fun σ => (X.faceLaw (by omega : i + 1 ≤ d + 1) σ).toReal) := by
        linarith

/-- **Non-cocycle cochains exist below top dimension.** When $i < d$, the indicator of any
$i$-face inside a top $d$-face has nonzero coboundary, so $C^i \setminus Z^i$ and
$C^i \setminus B^i$ are nonempty. -/
theorem exists_not_mem_cocycles {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i < d) :
    ∃ f : BinaryCochain K (i + 1), f ∉ cocycles K i := by
  obtain ⟨σ, hσ⟩ := nonempty_of_facesOfCard X
  have hσK : σ ∈ K := (Finset.mem_filter.mp hσ).1
  have hσc : σ.card = d + 1 := (Finset.mem_filter.mp hσ).2
  have hle2 : i + 2 ≤ σ.card := by omega
  obtain ⟨ρ, hρσ, hρc⟩ := Finset.exists_subset_card_eq hle2
  have hle1 : i + 1 ≤ ρ.card := by omega
  obtain ⟨τ, hτρ, hτc⟩ := Finset.exists_subset_card_eq hle1
  have hρK : ρ ∈ facesOfCard K (i + 2) :=
    Finset.mem_filter.mpr ⟨X.simplicial σ hσK ρ hρσ, hρc⟩
  have hτK : τ ∈ facesOfCard K (i + 1) :=
    Finset.mem_filter.mpr ⟨X.simplicial ρ (Finset.mem_filter.mp hρK).1 τ hτρ, hτc⟩
  let f : BinaryCochain K (i + 1) := fun τ' => if τ'.1 = τ then 1 else 0
  refine ⟨f, ?_⟩
  intro hf
  have h0 : coboundary K (i + 1) f ⟨ρ, hρK⟩ = 0 := by
    change coboundary K (i + 1) f = 0 at hf
    simp [hf]
  have hsum : coboundary K (i + 1) f ⟨ρ, hρK⟩ = 1 := by
    rw [coboundary_apply]
    have hfilt : (Finset.univ.filter fun τ' : facesOfCard K (i + 1) => τ'.1 ⊆ ρ).filter
        (fun τ' : facesOfCard K (i + 1) => τ'.1 = τ) = {⟨τ, hτK⟩} := by
      ext τ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Subtype.ext_iff]
      constructor
      · exact fun h => h.2
      · rintro rfl
        exact ⟨hτρ, rfl⟩
    dsimp only [f]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hfilt,
      Finset.card_singleton, one_smul]
  rw [hsum] at h0
  exact one_ne_zero h0

theorem exists_not_mem_coboundaries {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i < d) :
    ∃ f : BinaryCochain K (i + 1), f ∉ coboundaries K i := by
  obtain ⟨f, hf⟩ := exists_not_mem_cocycles X hi
  exact ⟨f, fun hmem => hf (coboundaries_le_cocycles X.simplicial i hmem)⟩

end BasicCochains

section CoboundaryExpansionDefs

/-- **Distance to coboundaries.** For $0 \le i \le d$, `coboundaryDist X hi f` is the minimum
weighted norm $\|f - g\|_i$ over $g \in B^i(K; \mathbb{F}_2)$, written $\operatorname{dist}(f, B^i)$
or $\|[f]\|$.

Sources:
- [D. Dotterrer, T. Kaufman, and U. Wagner, §1, eq. (4)][dotterrer2016expansion].
- [S. Evra and T. Kaufman, §2.4, Definition 2.12][evra2016bounded]. -/
noncomputable def coboundaryDist {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) (f : BinaryCochain K (i + 1)) : ℝ :=
  ⨅ g : coboundaries K i, weightedNorm X hi (f - g.1)

theorem coboundaryDist_nonneg {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) (f : BinaryCochain K (i + 1)) :
    0 ≤ coboundaryDist X hi f :=
  le_ciInf fun _ => weightedNorm_nonneg X hi _

theorem coboundaryDist_le_weightedNorm {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) (f : BinaryCochain K (i + 1))
    {g : BinaryCochain K (i + 1)} (hg : g ∈ coboundaries K i) :
    coboundaryDist X hi f ≤ weightedNorm X hi (f - g) :=
  @ciInf_le ℝ (coboundaries K i) _ (fun h : coboundaries K i => weightedNorm X hi (f - h.1))
    ⟨0, Set.forall_mem_range.mpr fun _ => weightedNorm_nonneg X hi _⟩ ⟨g, hg⟩

theorem exists_eq_coboundaryDist {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) (f : BinaryCochain K (i + 1)) :
    ∃ g ∈ coboundaries K i, coboundaryDist X hi f = weightedNorm X hi (f - g) := by
  have : Nonempty (coboundaries K i) := ⟨⟨0, Submodule.zero_mem _⟩⟩
  have : Finite (coboundaries K i) := Subtype.finite
  obtain ⟨⟨g, hg⟩, h⟩ := @exists_eq_ciInf_of_finite (coboundaries K i) ℝ _ _ _
    (fun g : coboundaries K i => weightedNorm X hi (f - g.1))
  exact ⟨g, hg, h.symm⟩

theorem coboundaryDist_eq_zero_iff {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) (f : BinaryCochain K (i + 1)) :
    coboundaryDist X hi f = 0 ↔ f ∈ coboundaries K i := by
  constructor
  · intro h0
    obtain ⟨g, hg, hdist⟩ := exists_eq_coboundaryDist X hi f
    rw [h0] at hdist
    have hsub : f - g = 0 := (weightedNorm_eq_zero_iff X hi _).mp hdist.symm
    rwa [sub_eq_zero.mp hsub]
  · intro hf
    apply le_antisymm _ (coboundaryDist_nonneg X hi f)
    calc
      coboundaryDist X hi f ≤ weightedNorm X hi (f - f) :=
        coboundaryDist_le_weightedNorm X hi f hf
      _ = 0 := by rw [sub_self, (weightedNorm_eq_zero_iff X hi 0).mpr rfl]

theorem coboundaryDist_pos_of_not_mem {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) {f : BinaryCochain K (i + 1)}
    (hf : f ∉ coboundaries K i) : 0 < coboundaryDist X hi f :=
  lt_of_le_of_ne (coboundaryDist_nonneg X hi f)
    (Ne.symm ((coboundaryDist_eq_zero_iff X hi f).not.mpr hf))

theorem coboundaryDist_add_coboundary {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) (f : BinaryCochain K (i + 1))
    {h : BinaryCochain K (i + 1)} (hh : h ∈ coboundaries K i) :
    coboundaryDist X hi (f + h) = coboundaryDist X hi f := by
  apply le_antisymm
  · obtain ⟨g, hg, hfg⟩ := exists_eq_coboundaryDist X hi f
    rw [hfg]
    have hgh : g + h ∈ coboundaries K i := Submodule.add_mem _ hg hh
    simpa [sub_add_eq_sub_sub, add_sub_right_comm] using
      coboundaryDist_le_weightedNorm X hi (f + h) hgh
  · obtain ⟨g, hg, hfgh⟩ := exists_eq_coboundaryDist X hi (f + h)
    rw [hfgh]
    have hgh : g - h ∈ coboundaries K i := Submodule.sub_mem _ hg hh
    simpa [sub_sub_eq_add_sub, add_sub_assoc] using
      coboundaryDist_le_weightedNorm X hi f hgh

/-- **The $i$-th coboundary expansion constant.** For $0 \le i < d$, `coboundaryExpansion X hi`
is the minimum ratio

$$h^i(X) =
  \min_{f \in C^i \setminus B^i} \frac{\|\delta_i f\|_{i+1}}{\operatorname{dist}(f, B^i)}.$$

Sources:
- [S. Evra and T. Kaufman, §2.4, Definition 2.12][evra2016bounded].
- [A. Lubotzky, §3.2, Definition 3.3][lubotzky2018high]. -/
noncomputable def coboundaryExpansion {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i < d) : ℝ :=
  ⨅ f : {f : BinaryCochain K (i + 1) // f ∉ coboundaries K i},
    weightedNorm X hi (coboundary K (i + 1) f.1) / coboundaryDist X hi.le f.1

theorem coboundaryExpansion_nonneg {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i < d) :
    0 ≤ coboundaryExpansion X hi := by
  obtain ⟨f₀, hf₀⟩ := exists_not_mem_coboundaries X hi
  have : Nonempty {f : BinaryCochain K (i + 1) // f ∉ coboundaries K i} := ⟨⟨f₀, hf₀⟩⟩
  apply le_ciInf
  intro f
  exact div_nonneg (weightedNorm_nonneg X hi _) (coboundaryDist_nonneg X hi.le f.1)

theorem le_coboundaryExpansion_iff {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i < d) (ε : ℝ) :
    ε ≤ coboundaryExpansion X hi ↔
      ∀ f : BinaryCochain K (i + 1),
        ε * coboundaryDist X hi.le f ≤ weightedNorm X hi (coboundary K (i + 1) f) := by
  obtain ⟨f₀, hf₀⟩ := exists_not_mem_coboundaries X hi
  have : Nonempty {f : BinaryCochain K (i + 1) // f ∉ coboundaries K i} := ⟨⟨f₀, hf₀⟩⟩
  have hbdd : BddBelow (Set.range fun f : {f : BinaryCochain K (i + 1) // f ∉ coboundaries K i} =>
      weightedNorm X hi (coboundary K (i + 1) f.1) / coboundaryDist X hi.le f.1) :=
    ⟨0, Set.forall_mem_range.mpr fun f =>
      div_nonneg (weightedNorm_nonneg X hi _) (coboundaryDist_nonneg X hi.le f.1)⟩
  rw [coboundaryExpansion, le_ciInf_iff hbdd]
  constructor
  · intro h f
    by_cases hf : f ∈ coboundaries K i
    · rw [(coboundaryDist_eq_zero_iff X hi.le f).mpr hf, mul_zero]
      exact weightedNorm_nonneg X hi _
    · have hdist : 0 < coboundaryDist X hi.le f := coboundaryDist_pos_of_not_mem X hi.le hf
      exact (le_div_iff₀ hdist).mp (h ⟨f, hf⟩)
  · intro h ⟨f, hf⟩
    exact (le_div_iff₀ (coboundaryDist_pos_of_not_mem X hi.le hf)).mpr (h f)

/-- **Coboundary expansion detects vanishing reduced cohomology.** In each dimension $0 \le i < d$,
$h^i(X) > 0$ iff the $i$-th reduced binary cohomology group $\tilde{H}^i(K; \mathbb{F}_2)$
vanishes.

Sources:
- [D. Dotterrer, T. Kaufman, and U. Wagner, §1, Lemma 4][dotterrer2016expansion].
- [T. Kaufman, D. Kazhdan, and A. Lubotzky, §II, Definition II.1 and §I, remarks following
  Theorem I.6][kaufman2014ramanujanv1].
- [A. Lubotzky, §3.2][lubotzky2018high]. -/
theorem coboundaryExpansion_pos_iff_subsingleton_reducedCohomology
    {K : Finset (Finset ℕ)} {d i : ℕ} (X : PureWeightedComplex K d) (hi : i < d) :
    0 < coboundaryExpansion X hi ↔ Subsingleton (ReducedCohomology K i) := by
  obtain ⟨f₁, hf₁⟩ := exists_not_mem_coboundaries X hi
  have : Nonempty {f : BinaryCochain K (i + 1) // f ∉ coboundaries K i} := ⟨⟨f₁, hf₁⟩⟩
  have : Finite {f : BinaryCochain K (i + 1) // f ∉ coboundaries K i} := Subtype.finite
  obtain ⟨⟨f₀, hf₀⟩, hmin⟩ := exists_eq_ciInf_of_finite
    (f := fun f : {f : BinaryCochain K (i + 1) // f ∉ coboundaries K i} =>
      weightedNorm X hi (coboundary K (i + 1) f.1) / coboundaryDist X hi.le f.1)
  have hcob_eq : coboundaryExpansion X hi =
      weightedNorm X hi (coboundary K (i + 1) f₀) / coboundaryDist X hi.le f₀ := hmin.symm
  constructor
  · intro hpos
    have hle : cocycles K i ≤ coboundaries K i := by
      intro f hf
      have h0 : coboundary K (i + 1) f = 0 := hf
      have hbound : coboundaryExpansion X hi * coboundaryDist X hi.le f ≤
          weightedNorm X hi (coboundary K (i + 1) f) :=
        (le_coboundaryExpansion_iff X hi _).mp le_rfl f
      rw [h0, (weightedNorm_eq_zero_iff X hi 0).mpr rfl] at hbound
      have hd0 : coboundaryDist X hi.le f = 0 := by
        by_contra hne
        have hposd := lt_of_le_of_ne (coboundaryDist_nonneg X hi.le f) (Ne.symm hne)
        exact absurd (mul_pos hpos hposd) (not_lt.mpr hbound)
      exact (coboundaryDist_eq_zero_iff X hi.le f).mp hd0
    have hcomap : (coboundaries K i).comap (cocycles K i).subtype = ⊤ := by
      ext ⟨f, hf⟩
      simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_top, iff_true]
      exact hle hf
    change Subsingleton (↥(cocycles K i) ⧸ (coboundaries K i).comap (cocycles K i).subtype)
    rw [hcomap]
    exact Submodule.Quotient.subsingleton_iff.mpr rfl
  · intro hsub
    have hcomap : (coboundaries K i).comap (cocycles K i).subtype = ⊤ :=
      Submodule.Quotient.subsingleton_iff.mp hsub
    have hle : cocycles K i ≤ coboundaries K i := by
      intro f hf
      have : (⟨f, hf⟩ : cocycles K i) ∈ (coboundaries K i).comap (cocycles K i).subtype := by
        rw [hcomap]; trivial
      simpa using this
    rw [hcob_eq]
    apply div_pos _ (coboundaryDist_pos_of_not_mem X hi.le hf₀)
    apply lt_of_le_of_ne (weightedNorm_nonneg X hi _)
    intro heq
    have h0 : coboundary K (i + 1) f₀ = 0 := (weightedNorm_eq_zero_iff X hi _).mp heq.symm
    exact hf₀ (hle h0)

/-- **Coboundary expander.** A pure weighted $d$-dimensional simplicial complex $X$ is an
$\varepsilon$-coboundary expander if $h^i(X) \ge \varepsilon$ for every $0 \le i < d$.

Sources:
- [S. Evra and T. Kaufman, §2.4, Definition 2.13][evra2016bounded].
- [A. Lubotzky, §3.2, Definition 3.3][lubotzky2018high]. -/
def IsCoboundaryExpander {K : Finset (Finset ℕ)} {d : ℕ}
    (X : PureWeightedComplex K d) (ε : ℝ) : Prop :=
  ∀ (i : ℕ) (hi : i < d), ε ≤ coboundaryExpansion X hi

theorem isCoboundaryExpander_iff_forall_le {K : Finset (Finset ℕ)} {d : ℕ}
    (X : PureWeightedComplex K d) (ε : ℝ) :
    IsCoboundaryExpander X ε ↔
      ∀ (i : ℕ) (hi : i < d) (f : BinaryCochain K (i + 1)),
        ε * coboundaryDist X hi.le f ≤ weightedNorm X hi (coboundary K (i + 1) f) :=
  ⟨fun h i hi => (le_coboundaryExpansion_iff X hi ε).mp (h i hi),
   fun h i hi => (le_coboundaryExpansion_iff X hi ε).mpr (h i hi)⟩

end CoboundaryExpansionDefs

section CosystolicExpansionDefs

/-- **Distance to cocycles.** For $0 \le i \le d$, `cocycleDist X hi f` is the minimum
weighted norm $\|f - z\|_i$ over all cocycles $z \in Z^i(K; \mathbb{F}_2)$.

Sources:
- [S. Evra and T. Kaufman, §2.4, Definition 2.12][evra2016bounded]. -/
noncomputable def cocycleDist {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) (f : BinaryCochain K (i + 1)) : ℝ :=
  ⨅ z : cocycles K i, weightedNorm X hi (f - z.1)

theorem cocycleDist_nonneg {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) (f : BinaryCochain K (i + 1)) :
    0 ≤ cocycleDist X hi f :=
  le_ciInf fun _ => weightedNorm_nonneg X hi _

theorem cocycleDist_le_weightedNorm {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) (f : BinaryCochain K (i + 1))
    {z : BinaryCochain K (i + 1)} (hz : z ∈ cocycles K i) :
    cocycleDist X hi f ≤ weightedNorm X hi (f - z) :=
  @ciInf_le ℝ (cocycles K i) _ (fun z' : cocycles K i => weightedNorm X hi (f - z'.1))
    ⟨0, Set.forall_mem_range.mpr fun _ => weightedNorm_nonneg X hi _⟩ ⟨z, hz⟩

theorem exists_eq_cocycleDist {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) (f : BinaryCochain K (i + 1)) :
    ∃ z ∈ cocycles K i, cocycleDist X hi f = weightedNorm X hi (f - z) := by
  have : Nonempty (cocycles K i) := ⟨⟨0, Submodule.zero_mem _⟩⟩
  have : Finite (cocycles K i) := Subtype.finite
  obtain ⟨⟨z, hz⟩, h⟩ := @exists_eq_ciInf_of_finite (cocycles K i) ℝ _ _ _
    (fun z : cocycles K i => weightedNorm X hi (f - z.1))
  exact ⟨z, hz, h.symm⟩

theorem cocycleDist_eq_zero_iff {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) (f : BinaryCochain K (i + 1)) :
    cocycleDist X hi f = 0 ↔ f ∈ cocycles K i := by
  constructor
  · intro h0
    obtain ⟨z, hz, hdist⟩ := exists_eq_cocycleDist X hi f
    rw [h0] at hdist
    have hsub : f - z = 0 := (weightedNorm_eq_zero_iff X hi _).mp hdist.symm
    rwa [sub_eq_zero.mp hsub]
  · intro hf
    apply le_antisymm _ (cocycleDist_nonneg X hi f)
    calc
      cocycleDist X hi f ≤ weightedNorm X hi (f - f) := cocycleDist_le_weightedNorm X hi f hf
      _ = 0 := by rw [sub_self, (weightedNorm_eq_zero_iff X hi 0).mpr rfl]

theorem cocycleDist_pos_of_not_mem {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) {f : BinaryCochain K (i + 1)}
    (hf : f ∉ cocycles K i) : 0 < cocycleDist X hi f :=
  lt_of_le_of_ne (cocycleDist_nonneg X hi f)
    (Ne.symm ((cocycleDist_eq_zero_iff X hi f).not.mpr hf))

theorem cocycleDist_le_coboundaryDist {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) (f : BinaryCochain K (i + 1)) :
    cocycleDist X hi f ≤ coboundaryDist X hi f := by
  obtain ⟨g, hg, hdist⟩ := exists_eq_coboundaryDist X hi f
  rw [hdist]
  exact cocycleDist_le_weightedNorm X hi f (coboundaries_le_cocycles X.simplicial i hg)

/-- **Cocycle expansion constant.** For $0 \le i < d$, `cocycleExpansion X hi` is the minimum
ratio $\|\delta_i f\|_{i+1} / \operatorname{dist}(f, Z^i)$ over non-cocycles
$f \in C^i \setminus Z^i$; its reciprocal is the cofilling constant.

Sources:
- [S. Evra and T. Kaufman, §2.4, Definition 2.12][evra2016bounded].
- [D. Dotterrer, T. Kaufman, and U. Wagner, §1, eq. (3)][dotterrer2016expansion]. -/
noncomputable def cocycleExpansion {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i < d) : ℝ :=
  ⨅ f : {f : BinaryCochain K (i + 1) // f ∉ cocycles K i},
    weightedNorm X hi (coboundary K (i + 1) f.1) / cocycleDist X hi.le f.1

theorem cocycleExpansion_pos {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i < d) :
    0 < cocycleExpansion X hi := by
  obtain ⟨f₁, hf₁⟩ := exists_not_mem_cocycles X hi
  have : Nonempty {f : BinaryCochain K (i + 1) // f ∉ cocycles K i} := ⟨⟨f₁, hf₁⟩⟩
  have : Finite {f : BinaryCochain K (i + 1) // f ∉ cocycles K i} := Subtype.finite
  obtain ⟨⟨f₀, hf₀⟩, hmin⟩ := exists_eq_ciInf_of_finite
    (f := fun f : {f : BinaryCochain K (i + 1) // f ∉ cocycles K i} =>
      weightedNorm X hi (coboundary K (i + 1) f.1) / cocycleDist X hi.le f.1)
  rw [cocycleExpansion, ← hmin]
  apply div_pos _ (cocycleDist_pos_of_not_mem X hi.le hf₀)
  apply lt_of_le_of_ne (weightedNorm_nonneg X hi _)
  intro heq
  exact hf₀ ((weightedNorm_eq_zero_iff X hi _).mp heq.symm)

theorem le_cocycleExpansion_iff {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i < d) (ε : ℝ) :
    ε ≤ cocycleExpansion X hi ↔
      ∀ f : BinaryCochain K (i + 1),
        ε * cocycleDist X hi.le f ≤ weightedNorm X hi (coboundary K (i + 1) f) := by
  obtain ⟨f₀, hf₀⟩ := exists_not_mem_cocycles X hi
  have : Nonempty {f : BinaryCochain K (i + 1) // f ∉ cocycles K i} := ⟨⟨f₀, hf₀⟩⟩
  have hbdd : BddBelow (Set.range fun f : {f : BinaryCochain K (i + 1) // f ∉ cocycles K i} =>
      weightedNorm X hi (coboundary K (i + 1) f.1) / cocycleDist X hi.le f.1) :=
    ⟨0, Set.forall_mem_range.mpr fun f =>
      div_nonneg (weightedNorm_nonneg X hi _) (cocycleDist_nonneg X hi.le f.1)⟩
  rw [cocycleExpansion, le_ciInf_iff hbdd]
  constructor
  · intro h f
    by_cases hf : f ∈ cocycles K i
    · rw [(cocycleDist_eq_zero_iff X hi.le f).mpr hf, mul_zero]
      exact weightedNorm_nonneg X hi _
    · exact (le_div_iff₀ (cocycleDist_pos_of_not_mem X hi.le hf)).mp (h ⟨f, hf⟩)
  · intro h ⟨f, hf⟩
    exact (le_div_iff₀ (cocycleDist_pos_of_not_mem X hi.le hf)).mpr (h f)

theorem coboundaryExpansion_le_cocycleExpansion {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i < d) :
    coboundaryExpansion X hi ≤ cocycleExpansion X hi := by
  rw [le_cocycleExpansion_iff]
  intro f
  calc
    coboundaryExpansion X hi * cocycleDist X hi.le f
      ≤ coboundaryExpansion X hi * coboundaryDist X hi.le f :=
        mul_le_mul_of_nonneg_left (cocycleDist_le_coboundaryDist X hi.le f)
          (coboundaryExpansion_nonneg X hi)
    _ ≤ weightedNorm X hi (coboundary K (i + 1) f) :=
        (le_coboundaryExpansion_iff X hi _).mp le_rfl f

/-- **Cosystole.** For $0 \le i < d$ with $Z^i(K; \mathbb{F}_2) \setminus B^i(K; \mathbb{F}_2)$
nonempty, `cosystole X hi` is the minimum weighted norm of a nontrivial $i$-cocycle
$z \in Z^i(K; \mathbb{F}_2) \setminus B^i(K; \mathbb{F}_2)$.

As library conventions beyond Evra–Kaufman (which restricts to $0 \le i < d$ with
$Z^i \setminus B^i$ nonempty), `cosystole X hi` also allows the top degree $i = d$ (`hi : i ≤ d`)
and takes values in `EReal` so that empty $Z^i \setminus B^i$ (when $\tilde{H}^i = 0$)
evaluates to $\top$.

Sources:
- [S. Evra and T. Kaufman, §2.4, Definition 2.14][evra2016bounded].
- [A. Lubotzky, §3.2, Definition 3.6][lubotzky2018high]. -/
noncomputable def cosystole {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) : EReal :=
  ⨅ z : {z : BinaryCochain K (i + 1) // z ∈ cocycles K i ∧ z ∉ coboundaries K i},
    (weightedNorm X hi z.1 : EReal)

theorem le_cosystole_iff {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) (μ : ℝ) :
    (μ : EReal) ≤ cosystole X hi ↔
      ∀ z ∈ cocycles K i, z ∉ coboundaries K i → μ ≤ weightedNorm X hi z := by
  simp only [cosystole, le_iInf_iff, EReal.coe_le_coe_iff, Subtype.forall, and_imp]

/-- **Per-degree cosystolic expander.** For $0 \le i < d$, a pure weighted $d$-dimensional
simplicial complex $X$ is an $(\varepsilon, \mu)$-cosystolic expander in dimension $i$ if it has
$i$-th cocycle expansion at least $\varepsilon$ and $i$-th cosystole at least $\mu$.

As library conventions beyond Evra–Kaufman (which requires $\varepsilon, \mu > 0$ on nonempty
$Z^i \setminus B^i$), $\varepsilon, \mu : \mathbb{R}$ are unrestricted real thresholds, and when
$Z^i = B^i$ the cosystole condition holds vacuously via `⊤`.

Sources:
- [S. Evra and T. Kaufman, §2.4, Definition 2.15][evra2016bounded].
- [A. Lubotzky, §3.2, Definition 3.6][lubotzky2018high]. -/
def IsCosystolicExpanderAt {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i < d) (ε μ : ℝ) : Prop :=
  ε ≤ cocycleExpansion X hi ∧ (μ : EReal) ≤ cosystole X hi.le

theorem isCosystolicExpanderAt_iff {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i < d) (ε μ : ℝ) :
    IsCosystolicExpanderAt X hi ε μ ↔
      (∀ f : BinaryCochain K (i + 1),
        ε * cocycleDist X hi.le f ≤ weightedNorm X hi (coboundary K (i + 1) f)) ∧
      (∀ z : BinaryCochain K (i + 1),
        z ∈ cocycles K i → z ∉ coboundaries K i → μ ≤ weightedNorm X hi.le z) := by
  simp only [IsCosystolicExpanderAt, le_cocycleExpansion_iff, le_cosystole_iff]

/-- **Global cosystolic expander.** A pure weighted $d$-dimensional simplicial complex $X$ is an
$(\varepsilon, \mu)$-cosystolic expander if `IsCosystolicExpanderAt X hi ε μ` holds in every
dimension $0 \le i < d$.

As library conventions, this quantifies globally over all $0 \le i < d$ with uniform
unrestricted real thresholds $\varepsilon, \mu : \mathbb{R}$, whereas Evra–Kaufman fixes
$\varepsilon, \mu > 0$ per dimension or globally.

Sources:
- [S. Evra and T. Kaufman, §2.4, Definition 2.15][evra2016bounded].
- [A. Lubotzky, §3.2, Definition 3.6][lubotzky2018high]. -/
def IsCosystolicExpander {K : Finset (Finset ℕ)} {d : ℕ}
    (X : PureWeightedComplex K d) (ε μ : ℝ) : Prop :=
  ∀ (i : ℕ) (hi : i < d), IsCosystolicExpanderAt X hi ε μ

theorem isCosystolicExpander_iff {K : Finset (Finset ℕ)} {d : ℕ}
    (X : PureWeightedComplex K d) (ε μ : ℝ) :
    IsCosystolicExpander X ε μ ↔
      (∀ (i : ℕ) (hi : i < d) (f : BinaryCochain K (i + 1)),
        ε * cocycleDist X hi.le f ≤ weightedNorm X hi (coboundary K (i + 1) f)) ∧
      (∀ (i : ℕ) (hi : i < d) (z : BinaryCochain K (i + 1)),
        z ∈ cocycles K i → z ∉ coboundaries K i → μ ≤ weightedNorm X hi.le z) := by
  simp only [IsCosystolicExpander, isCosystolicExpanderAt_iff, forall_and]

/-- Every $\varepsilon$-coboundary expander with $\varepsilon > 0$ is an
$(\varepsilon, \mu)$-cosystolic expander for every $\mu$, because all reduced cohomologies
below the top dimension vanish. -/
theorem IsCoboundaryExpander.isCosystolicExpander {K : Finset (Finset ℕ)} {d : ℕ}
    {X : PureWeightedComplex K d} {ε : ℝ} (hε : 0 < ε) (h : IsCoboundaryExpander X ε)
    (μ : ℝ) :
    IsCosystolicExpander X ε μ := by
  intro i hi
  refine ⟨(h i hi).trans (coboundaryExpansion_le_cocycleExpansion X hi), ?_⟩
  rw [le_cosystole_iff]
  intro z hzc hzb
  exfalso
  have hpos : 0 < coboundaryExpansion X hi := lt_of_lt_of_le hε (h i hi)
  have hsub := (coboundaryExpansion_pos_iff_subsingleton_reducedCohomology X hi).mp hpos
  have hcomap : (coboundaries K i).comap (cocycles K i).subtype = ⊤ :=
    Submodule.Quotient.subsingleton_iff.mp hsub
  have hzmem :
      (⟨z, hzc⟩ : cocycles K i) ∈ (coboundaries K i).comap (cocycles K i).subtype := by
    rw [hcomap]
    trivial
  exact hzb (by simpa using hzmem)

/-- For $\varepsilon > 0$, a pure weighted complex is an $\varepsilon$-coboundary expander if
and only if it is an $(\varepsilon, 1)$-cosystolic expander (equivalently $(\varepsilon, \mu)$
for all $\mu$) and has vanishing reduced binary cohomology in dimensions $0 \le i < d$.

Sources:
- [D. Dotterrer, T. Kaufman, and U. Wagner, §1, Lemma 4][dotterrer2016expansion].
- [S. Evra and T. Kaufman, §2.4][evra2016bounded].
- [T. Kaufman, D. Kazhdan, and A. Lubotzky, §II, Definition II.1 and §I, remarks following
  Theorem I.6][kaufman2014ramanujanv1]. -/
theorem isCoboundaryExpander_iff_isCosystolicExpander {K : Finset (Finset ℕ)} {d : ℕ}
    (X : PureWeightedComplex K d) {ε : ℝ} (hε : 0 < ε) :
    IsCoboundaryExpander X ε ↔
      IsCosystolicExpander X ε 1 ∧
        ∀ i < d, Subsingleton (ReducedCohomology K i) := by
  constructor
  · intro h
    refine ⟨h.isCosystolicExpander hε 1, fun i hi => ?_⟩
    exact (coboundaryExpansion_pos_iff_subsingleton_reducedCohomology X hi).mp
      (lt_of_lt_of_le hε (h i hi))
  · rintro ⟨hcos, hsub⟩ i hi
    have hcomap : (coboundaries K i).comap (cocycles K i).subtype = ⊤ :=
      Submodule.Quotient.subsingleton_iff.mp (hsub i hi)
    have hzc_eq : cocycles K i = coboundaries K i := by
      apply le_antisymm _ (coboundaries_le_cocycles X.simplicial i)
      intro f hf
      have : (⟨f, hf⟩ : cocycles K i) ∈ (coboundaries K i).comap (cocycles K i).subtype := by
        rw [hcomap]
        trivial
      simpa using this
    rw [le_coboundaryExpansion_iff]
    intro f
    have hdist : coboundaryDist X hi.le f = cocycleDist X hi.le f := by
      apply le_antisymm _ (cocycleDist_le_coboundaryDist X hi.le f)
      obtain ⟨z, hz, hcz⟩ := exists_eq_cocycleDist X hi.le f
      rw [hcz]
      exact coboundaryDist_le_weightedNorm X hi.le f (hzc_eq ▸ hz)
    rw [hdist]
    exact (le_cocycleExpansion_iff X hi ε).mp (hcos i hi).1 f

end CosystolicExpansionDefs

section CompleteComplex

/-- **Faces of the complete skeleton of dimension at most $d$ on $n$ vertices.** Consists of
all subsets of `{0, ..., n - 1}` of cardinality at most `d + 1`; this equals the $d$-skeleton
$\Delta_n^{(d)}$ when $d + 1 \le n$ and the full powerset of `Finset.range n` otherwise, so
without `d + 1 ≤ n` it need not contain a $d$-face.

Sources:
- [N. Linial and R. Meshulam (2006)][linial2006homological] (not read; unverified).
- [R. Meshulam and N. Wallach, §1, printed p. 2][meshulam2006homologicalv1]. -/
def completeComplexFaces (n d : ℕ) : Finset (Finset ℕ) :=
  (Finset.range n).powerset.filter fun σ => σ.card ≤ d + 1

theorem mem_completeComplexFaces_iff {n d : ℕ} {σ : Finset ℕ} :
    σ ∈ completeComplexFaces n d ↔ σ ⊆ Finset.range n ∧ σ.card ≤ d + 1 := by
  simp [completeComplexFaces]

theorem facesOfCard_completeComplexFaces {n d k : ℕ} (hk : k ≤ d + 1) :
    facesOfCard (completeComplexFaces n d) k = (Finset.range n).powersetCard k := by
  ext σ
  simp only [facesOfCard, Finset.mem_filter, Finset.mem_powersetCard,
    mem_completeComplexFaces_iff]
  exact ⟨fun ⟨⟨hsub, _⟩, hcard⟩ => ⟨hsub, hcard⟩,
    fun ⟨hsub, hcard⟩ => ⟨⟨hsub, hcard ▸ hk⟩, hcard⟩⟩

theorem completeComplexFaces_isSimplicialComplex (n d : ℕ) :
    IsSimplicialComplex (completeComplexFaces n d) := by
  intro σ hσ τ hτ
  rw [mem_completeComplexFaces_iff] at hσ ⊢
  exact ⟨hτ.trans hσ.1, (Finset.card_le_card hτ).trans hσ.2⟩

theorem completeComplexFaces_covers (n d : ℕ) (hn : d + 1 ≤ n) :
    ∀ τ ∈ completeComplexFaces n d,
      ∃ σ : facesOfCard (completeComplexFaces n d) (d + 1), τ ⊆ σ.1 := by
  intro τ hτ
  rw [mem_completeComplexFaces_iff] at hτ
  have hrem : d + 1 - τ.card ≤ (Finset.range n \ τ).card := by
    rw [Finset.card_sdiff_of_subset hτ.1, Finset.card_range]
    omega
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hrem
  have hs_disj : Disjoint τ s := disjoint_sdiff_self_right.mono_right hs_sub
  have hcard : (τ ∪ s).card = d + 1 := by
    rw [Finset.card_union_of_disjoint hs_disj, hs_card]
    omega
  have hsub : τ ∪ s ⊆ Finset.range n :=
    Finset.union_subset hτ.1 (hs_sub.trans Finset.sdiff_subset)
  have hmem : τ ∪ s ∈ facesOfCard (completeComplexFaces n d) (d + 1) := by
    rw [facesOfCard_completeComplexFaces le_rfl, Finset.mem_powersetCard]
    exact ⟨hsub, hcard⟩
  exact ⟨⟨τ ∪ s, hmem⟩, Finset.subset_union_left⟩

theorem completeComplexFaces_nonempty (n d : ℕ) (hn : d + 1 ≤ n) :
    (facesOfCard (completeComplexFaces n d) (d + 1)).Nonempty := by
  rw [facesOfCard_completeComplexFaces le_rfl]
  refine ⟨Finset.range (d + 1), Finset.mem_powersetCard.mpr ⟨?_, Finset.card_range (d + 1)⟩⟩
  exact Finset.range_mono hn

/-- **Complete $d$-dimensional pure weighted complex on $n$ vertices.** For $n \ge d + 1$, this
is $\Delta_n^{(d)}$ on `Finset.range n` equipped with the uniform probability law on its
$(d+1)$-vertex top simplices.

Sources:
- [R. Meshulam and N. Wallach, §1, printed p. 2][meshulam2006homologicalv1].
- [A. Lubotzky, §3.2, Theorem 3.4][lubotzky2018high]. -/
noncomputable def completeComplex (n d : ℕ) (hn : d + 1 ≤ n) :
    PureWeightedComplex (completeComplexFaces n d) d :=
  PureWeightedComplex.uniform
    (completeComplexFaces_isSimplicialComplex n d)
    (completeComplexFaces_covers n d hn)
    (completeComplexFaces_nonempty n d hn)

end CompleteComplex

section TopologicalOverlap

/-- **Barycentric geometric realization $|K|$ of a finite simplicial complex `K`.** Points are
nonnegative real weight vectors on the vertices `K.biUnion id` summing to $1$ whose support is
contained in a face of `K`, equipped with the Euclidean subspace topology from
`K.biUnion id → ℝ`.

Sources:
- [D. Dotterrer, T. Kaufman, and U. Wagner, §1][dotterrer2016expansion].
- [A. Lubotzky, §3.1][lubotzky2018high]. -/
def simplicialRealization (K : Finset (Finset ℕ)) : Type :=
  {x : K.biUnion id → ℝ //
    (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ σ ∈ K, ∀ v, x v ≠ 0 → v.1 ∈ σ}

instance instTopologicalSpaceSimplicialRealization (K : Finset (Finset ℕ)) :
    TopologicalSpace (simplicialRealization K) :=
  inferInstanceAs (TopologicalSpace {x : K.biUnion id → ℝ //
    (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ σ ∈ K, ∀ v, x v ≠ 0 → v.1 ∈ σ})

/-- **Geometric closed simplex.** For a face `σ : Finset ℕ`, `closedSimplex K σ` is the closed
subset of `simplicialRealization K` consisting of barycentric points supported inside `σ`. -/
def closedSimplex (K : Finset (Finset ℕ)) (σ : Finset ℕ) : Set (simplicialRealization K) :=
  {x | ∀ v, x.1 v ≠ 0 → v.1 ∈ σ}

/-- **Vertex point in $|K|$.** Every vertex $v \in \bigcup K$ embeds as its standard basis
point $e_v$ in `simplicialRealization K`. -/
def vertexPoint (K : Finset (Finset ℕ)) (v : ℕ) (hv : v ∈ K.biUnion id) :
    simplicialRealization K :=
  ⟨fun w => if w.1 = v then 1 else 0, by
    refine ⟨fun w => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
    · have hsum : (∑ w : K.biUnion id, if w.1 = v then (1 : ℝ) else 0) =
          ∑ w : K.biUnion id, if w = ⟨v, hv⟩ then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        simp [Subtype.ext_iff]
      rw [hsum, Finset.sum_ite_eq']
      simp
    · obtain ⟨σ, hσK, hvσ⟩ := Finset.mem_biUnion.mp hv
      refine ⟨σ, hσK, fun w hw => ?_⟩
      dsimp only at hw
      split_ifs at hw with heq
      · exact heq ▸ hvσ
      · exact absurd rfl hw⟩

theorem vertexPoint_mem_closedSimplex {K : Finset (Finset ℕ)} {σ : Finset ℕ} {v : ℕ}
    (hv : v ∈ K.biUnion id) (hvσ : v ∈ σ) :
    vertexPoint K v hv ∈ closedSimplex K σ := by
  intro w hw
  dsimp only [vertexPoint] at hw
  split_ifs at hw with heq
  · exact heq ▸ hvσ
  · exact absurd rfl hw

theorem isClosed_closedSimplex (K : Finset (Finset ℕ)) (σ : Finset ℕ) :
    IsClosed (closedSimplex K σ) := by
  have heq : closedSimplex K σ = ⋂ v : K.biUnion id,
      if v.1 ∈ σ then Set.univ else (fun x : simplicialRealization K => x.1 v) ⁻¹' {0} := by
    ext x
    simp only [closedSimplex, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hx v
      split_ifs with hv
      · trivial
      · by_contra hne
        exact hv (hx v hne)
    · intro hx v hv
      by_contra hnot
      have hxv := hx v
      simp only [hnot, ↓reduceIte] at hxv
      exact hv hxv
  rw [heq]
  refine isClosed_iInter fun v => ?_
  split_ifs
  · exact isClosed_univ
  · exact isClosed_singleton.preimage ((continuous_apply v).comp continuous_subtype_val)

instance instT2SpaceSimplicialRealization (K : Finset (Finset ℕ)) :
    T2Space (simplicialRealization K) :=
  inferInstanceAs (T2Space {x : K.biUnion id → ℝ //
    (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ σ ∈ K, ∀ v, x v ≠ 0 → v.1 ∈ σ})

instance instCompactSpaceSimplicialRealization (K : Finset (Finset ℕ)) :
    CompactSpace (simplicialRealization K) := by
  let S : Set (K.biUnion id → ℝ) :=
    {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ σ ∈ K, ∀ v, x v ≠ 0 → v.1 ∈ σ}
  have hsub : S ⊆ Set.pi Set.univ fun _ => Set.Icc 0 1 := by
    rintro x ⟨hx0, hx1, _⟩ v _
    refine ⟨hx0 v, ?_⟩
    calc
      x v ≤ ∑ w : K.biUnion id, x w :=
        Finset.single_le_sum (fun w _ => hx0 w) (Finset.mem_univ v)
      _ = 1 := hx1
  have hclosed : IsClosed S := by
    have heq : S =
        (⋂ v : K.biUnion id, {x : K.biUnion id → ℝ | 0 ≤ x v}) ∩
        {x : K.biUnion id → ℝ | ∑ v : K.biUnion id, x v = 1} ∩
        ⋃ σ ∈ (K : Set (Finset ℕ)), ⋂ v : K.biUnion id,
          if v.1 ∈ σ then Set.univ else (fun x : K.biUnion id → ℝ => x v) ⁻¹' {0} := by
      ext x
      simp only [S, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_iUnion,
        Finset.mem_coe, exists_prop]
      constructor
      · rintro ⟨hx0, hx1, σ, hσK, hxσ⟩
        refine ⟨⟨hx0, hx1⟩, σ, hσK, fun v => ?_⟩
        split_ifs with hv
        · trivial
        · by_contra hne
          exact hv (hxσ v hne)
      · rintro ⟨⟨hx0, hx1⟩, σ, hσK, hxσ⟩
        refine ⟨hx0, hx1, σ, hσK, fun v hv => ?_⟩
        by_contra hnot
        have hxv := hxσ v
        simp only [hnot, ↓reduceIte] at hxv
        exact hv hxv
    rw [heq]
    have hsum_cont : Continuous (fun x : K.biUnion id → ℝ => ∑ v : K.biUnion id, x v) := by
      clear * -
      generalize (Finset.univ : Finset (K.biUnion id)) = s
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_apply a).add ih
    refine ((isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter
      (isClosed_eq hsum_cont continuous_const)).inter ?_
    refine K.finite_toSet.isClosed_biUnion fun σ _ => isClosed_iInter fun v => ?_
    split_ifs
    · exact isClosed_univ
    · exact isClosed_singleton.preimage (continuous_apply v)
  have hcomp : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  exact isCompact_iff_compactSpace.mp hcomp

/-- **Weighted topological overlap property.** A pure weighted $d$-dimensional simplicial complex
`X` has the weighted $c$-topological overlap property if for every continuous map
$f : |K| \to \mathbb{R}^d$, there exists a point $p \in \mathbb{R}^d$ covered by images of
top $d$-simplices of total `topLaw`-weight at least $c$. For uniform `PureWeightedComplex`, this
agrees with `HasUniformTopologicalOverlap K d c` (`hasTopologicalOverlap_uniform_iff`).

Sources:
- [M. Gromov, Geom. Funct. Anal. 20 (2010), 416–526][gromov2010singularities]
  (not read; unverified).
- [D. Dotterrer, T. Kaufman, and U. Wagner, §1, eq. (1) and Theorem 8][dotterrer2016expansion].
- [A. Lubotzky, §3.1, Definition 3.1][lubotzky2018high], for the uniform special case. -/
noncomputable def HasTopologicalOverlap {K : Finset (Finset ℕ)} {d : ℕ}
    (X : PureWeightedComplex K d) (c : ℝ) : Prop :=
  ∀ f : C(simplicialRealization K, EuclideanSpace ℝ (Fin d)),
    ∃ p : EuclideanSpace ℝ (Fin d),
      letI := Classical.propDecidable
      c ≤ ∑ σ : facesOfCard K (d + 1),
        if p ∈ f '' closedSimplex K σ.1 then (X.topLaw σ).toReal else 0

/-- **Uniform topological overlap property.** A finite simplicial complex `K` has the uniform
$c$-topological overlap property in dimension $d$ if for every continuous map
$f : |K| \to \mathbb{R}^d$, there exists a point $p \in \mathbb{R}^d$ covered by images of at
least a $c$-fraction of its $(d+1)$-vertex top simplices, expressed as
$c \cdot |X(d)| \le |\{\sigma \in X(d) : p \in f(|\sigma|)\}|$.

Sources:
- [M. Gromov, Geom. Funct. Anal. 20 (2010), 416–526][gromov2010singularities]
  (not read; unverified).
- [A. Lubotzky, §3.1, Definition 3.1][lubotzky2018high]. -/
def HasUniformTopologicalOverlap (K : Finset (Finset ℕ)) (d : ℕ) (c : ℝ) : Prop :=
  ∀ f : C(simplicialRealization K, EuclideanSpace ℝ (Fin d)),
    ∃ p : EuclideanSpace ℝ (Fin d),
      letI := Classical.propDecidable
      c * ((facesOfCard K (d + 1)).card : ℝ) ≤
        ((Finset.univ.filter fun σ : facesOfCard K (d + 1) =>
          p ∈ f '' closedSimplex K σ.1).card : ℝ)

theorem hasTopologicalOverlap_uniform_iff {K : Finset (Finset ℕ)} {d : ℕ}
    (hK : IsSimplicialComplex K)
    (hc : ∀ τ ∈ K, ∃ σ : facesOfCard K (d + 1), τ ⊆ σ.1)
    (hne : (facesOfCard K (d + 1)).Nonempty) (c : ℝ) :
    HasTopologicalOverlap (PureWeightedComplex.uniform hK hc hne) c ↔
      HasUniformTopologicalOverlap K d c := by
  classical
  have hcard_pos : (0 : ℝ) < (facesOfCard K (d + 1)).card := by
    exact_mod_cast Finset.card_pos.mpr hne
  refine forall_congr' fun f => exists_congr fun p => ?_
  have htop : ∀ σ : facesOfCard K (d + 1),
      ((PureWeightedComplex.uniform hK hc hne).topLaw σ).toReal =
        ((facesOfCard K (d + 1)).card : ℝ)⁻¹ := by
    intro σ
    simp [PureWeightedComplex.uniform, PureWeightedComplexOfRank.uniform,
      PMF.uniformFintype_apply, ENNReal.toReal_inv]
  have hsum : (∑ σ : facesOfCard K (d + 1),
      if p ∈ f '' closedSimplex K σ.1
      then ((PureWeightedComplex.uniform hK hc hne).topLaw σ).toReal else 0) =
      ((Finset.univ.filter fun σ : facesOfCard K (d + 1) =>
        p ∈ f '' closedSimplex K σ.1).card : ℝ) /
        ((facesOfCard K (d + 1)).card : ℝ) := by
    simp_rw [htop, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hsum, le_div_iff₀ hcard_pos]

end TopologicalOverlap

end MathlibExt.Combinatorics.CoboundaryExpansion
