/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import MathlibExt.GroupTheory.GroupETiling
public import MathlibExt.GroupTheory.RightFolnerSequence
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Basic

/-!
# Interior tiles have positive density along a right Følner sequence

Let `G` be a countable group with a right Følner sequence `(Fₙ)`, let `E ⊆ G` be finite and
nonempty, and let `T` be an `E`-tiling. The interior centers `Tₙ = {t ∈ T : tE ⊆ Fₙ}` have
uniformly positive density: there exist `α > 0` and `n₀` such that `|Tₙ| ≥ α * |Fₙ|` for every
`n ≥ n₀`.

The proof follows the source: every element of `Fₙ` lies in a translate `tE'` of the tiling's
covering set `E'`, for some center `t ∈ T`. The centers whose tiles `tE` are not contained in
`Fₙ` are bounded by the Følner boundary terms `|Fₙ \ Fₙ(e⁻¹e')|`, so for large `n` the interior
centers keep a fixed positive proportion of `Fₙ`.

## Main results

* `MathlibExt.GroupTheory.InteriorTilesPositiveDensityWanted.interiorTiles`: the set of interior
  tiling centers.
* `MathlibExt.GroupTheory.InteriorTilesPositiveDensityWanted.interiorTilesPositiveDensity`: the
  statement that interior centers have uniformly positive density.
* `MathlibExt.GroupTheory.InteriorTilesPositiveDensityWanted.interiorTilesPositiveDensity_holds`:
  the proof of the statement.

Source: T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*,
arXiv:1707.08898v2, Lemma 5.15 and equation (5.16), https://arxiv.org/abs/1707.08898v2.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InteriorTilesPositiveDensityWanted

open scoped Pointwise

/-- **Interior tiling centers.** For a set `T` of tiling centers, a finite shape `E`, and a finite
set `F`, the interior centers are those `t ∈ T` whose tile `tE` is fully contained in `F`. -/
def interiorTiles {G : Type*} [Group G] (T : Set G) (E F : Finset G) : Set G :=
  {t ∈ T | t • (E : Set G) ⊆ (F : Set G)}

/-- **Interior tiles have positive density along a right Følner sequence.** Let `G` be a countable
group with a right Følner sequence `(Fₙ)`, let `E ⊆ G` be finite, and let `T` be an `E`-tiling (so
`E` is nonempty). Then there exist `α > 0` and `n₀ ∈ ℕ` such that the interior centers
`Tₙ = {t ∈ T : tE ⊆ Fₙ}` satisfy `|Tₙ| ≥ α * |Fₙ|` for every `n ≥ n₀`. -/
def interiorTilesPositiveDensity : Prop :=
  ∀ (G : Type*) [Group G] [Countable G] [DecidableEq G] (F : ℕ → Finset G),
    RightFolner.IsRightFolnerSequence F →
    ∀ (E : Finset G) (T : Set G), MetaMathlibExt.IsETiling E T →
      ∃ α : ℝ, 0 < α ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
        α * ((F n).card : ℝ) ≤ ((interiorTiles T E (F n)).ncard : ℝ)

/-- Membership in the set of interior tiling centers, in terms of the tile elements. -/
private theorem mem_interiorTiles_iff {G : Type*} [Group G] (T : Set G) (E F : Finset G)
    (t : G) : t ∈ interiorTiles T E F ↔ t ∈ T ∧ ∀ e ∈ E, t * e ∈ F := by
  simp only [interiorTiles, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ht, hsub⟩
    refine ⟨ht, fun e he ↦ ?_⟩
    have hmem : t • e ∈ t • (E : Set G) :=
      Set.smul_mem_smul_set (Finset.mem_coe.mpr he)
    rw [(smul_eq_mul t e).symm]
    exact Finset.mem_coe.mp (hsub hmem)
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
    rw [smul_eq_mul]
    exact Finset.mem_coe.mpr (h y (Finset.mem_coe.mp hy))

/-- Membership in a right-translated finite set, in terms of the original set. -/
private theorem mem_translate_iff {G : Type*} [Group G] (Fn : Finset G) (g t : G) :
    t ∈ RightFolner.translate Fn g ↔ t * g⁻¹ ∈ Fn := by
  simp [RightFolner.translate, Finset.mem_map_equiv, Equiv.mulRight_symm]

/-- The covering shape of a tiling is nonempty. -/
private theorem nonempty_of_cover {G : Type*} [Group G] (T : Set G) (E' : Finset G)
    (hCover : T * (E' : Set G) = Set.univ) : E'.Nonempty := by
  have hmem : (1 : G) ∈ T * (E' : Set G) := by
    rw [hCover]
    exact Set.mem_univ 1
  obtain ⟨t, -, e, he, -⟩ := Set.mem_mul.mp hmem
  exact ⟨e, Finset.mem_coe.mp he⟩

open scoped Classical in
/-- The interior centers inside one finite set, as a finset. -/
private noncomputable def finInterior {G : Type*} [Group G] [DecidableEq G] (T : Set G)
    (E : Finset G) (e₀ : G) (Fn : Finset G) : Finset G :=
  (RightFolner.translate Fn e₀⁻¹).filter (fun t ↦ t ∈ T ∧ ∀ e ∈ E, t * e ∈ Fn)

open scoped Classical in
/-- The interior finset covers exactly the interior centers. -/
private theorem coe_finInterior {G : Type*} [Group G] [DecidableEq G] (T : Set G)
    (E : Finset G) (e₀ : G) (he₀ : e₀ ∈ E) (Fn : Finset G) :
    (finInterior T E e₀ Fn : Set G) = interiorTiles T E Fn := by
  ext t
  simp only [finInterior, Finset.mem_coe, Finset.mem_filter, mem_interiorTiles_iff]
  constructor
  · rintro ⟨-, ht, h⟩
    exact ⟨ht, h⟩
  · rintro ⟨ht, h⟩
    refine ⟨?_, ht, h⟩
    rw [mem_translate_iff, inv_inv]
    exact h e₀ he₀

open scoped Classical in
/-- The centers whose covering tile meets one finite set, as a finset. -/
private noncomputable def finCover {G : Type*} [Group G] [DecidableEq G] (T : Set G)
    (E' : Finset G) (Fn : Finset G) : Finset G :=
  (E'.biUnion (fun e' ↦ RightFolner.translate Fn e'⁻¹)).filter
    (fun t ↦ t ∈ T ∧ ∃ e' ∈ E', t * e' ∈ Fn)

open scoped Classical in
/-- Every element of the finite set lies in a translate `tE'` of the covering set over some
center `t ∈ T` whose translate meets the set. -/
private theorem card_le_cover {G : Type*} [Group G] [DecidableEq G] (T : Set G)
    (E' : Finset G) (Fn : Finset G) (hCover : T * (E' : Set G) = Set.univ) :
    Fn.card ≤ E'.card * (finCover T E' Fn).card := by
  have hsub : Fn ⊆ (finCover T E' Fn).biUnion
      (fun t ↦ E'.map ⟨fun e' ↦ t * e', mul_right_injective t⟩) := by
    intro f hf
    have hmem : (f : G) ∈ T * (E' : Set G) := by
      rw [hCover]
      exact Set.mem_univ f
    obtain ⟨t, ht, e', he', hte⟩ := Set.mem_mul.mp hmem
    have he'' : e' ∈ E' := Finset.mem_coe.mp he'
    refine Finset.mem_biUnion.mpr ⟨t, ?_, Finset.mem_map.mpr ⟨e', he'', hte⟩⟩
    simp only [finCover, Finset.mem_filter, Finset.mem_biUnion]
    refine ⟨⟨e', he'', ?_⟩, ht, e', he'', ?_⟩
    · rw [mem_translate_iff, inv_inv, hte]
      exact hf
    · rw [hte]
      exact hf
  calc Fn.card
      ≤ ((finCover T E' Fn).biUnion
          (fun t ↦ E'.map ⟨fun e' ↦ t * e', mul_right_injective t⟩)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ _t ∈ finCover T E' Fn, E'.card := by
        refine Finset.card_biUnion_le.trans ?_
        apply Finset.sum_le_sum
        intro t _
        rw [Finset.card_map]
    _ = (finCover T E' Fn).card * E'.card := by
        simp [Finset.sum_const]
    _ = E'.card * (finCover T E' Fn).card := mul_comm _ _

open scoped Classical in
/-- The covering centers over one fixed covering offset, as a finset. -/
private noncomputable def finFiber {G : Type*} [Group G] [DecidableEq G] (T : Set G)
    (Fn : Finset G) (e' : G) : Finset G :=
  (RightFolner.translate Fn e'⁻¹).filter (fun t ↦ t ∈ T ∧ t * e' ∈ Fn)

open scoped Classical in
/-- The covering centers over one offset that fail interiority at one shape element. -/
private noncomputable def finBad {G : Type*} [Group G] [DecidableEq G] (T : Set G)
    (Fn : Finset G) (e' e : G) : Finset G :=
  (RightFolner.translate Fn e'⁻¹).filter
    (fun t ↦ t ∈ T ∧ t * e' ∈ Fn ∧ t * e ∉ Fn)

open scoped Classical in
/-- The covering centers are covered by the fibers over the covering offsets. -/
private theorem finCover_subset {G : Type*} [Group G] [DecidableEq G] (T : Set G)
    (E' : Finset G) (Fn : Finset G) :
    finCover T E' Fn ⊆ E'.biUnion (finFiber T Fn) := by
  intro t ht
  simp only [finCover, Finset.mem_filter, Finset.mem_biUnion] at ht
  obtain ⟨-, htT, e', he', hte'⟩ := ht
  refine Finset.mem_biUnion.mpr ⟨e', he', ?_⟩
  simp only [finFiber, Finset.mem_filter]
  refine ⟨?_, htT, hte'⟩
  rw [mem_translate_iff, inv_inv]
  exact hte'

/-- The covering centers are bounded by the sum of the fibers. -/
private theorem card_cover_le_sum_fiber {G : Type*} [Group G] [DecidableEq G] (T : Set G)
    (E' : Finset G) (Fn : Finset G) :
    (finCover T E' Fn).card ≤ ∑ e' ∈ E', (finFiber T Fn e').card :=
  (Finset.card_le_card (finCover_subset T E' Fn)).trans Finset.card_biUnion_le

open scoped Classical in
/-- Each fiber splits into interior centers and centers failing at some shape element. -/
private theorem card_fiber_le {G : Type*} [Group G] [DecidableEq G] (T : Set G)
    (E : Finset G) (e₀ : G) (he₀ : e₀ ∈ E) (Fn : Finset G) (e' : G) :
    (finFiber T Fn e').card ≤
      (finInterior T E e₀ Fn).card + ∑ e ∈ E, (finBad T Fn e' e).card := by
  have hsub : finFiber T Fn e' ⊆
      finInterior T E e₀ Fn ∪ E.biUnion (finBad T Fn e') := by
    intro t ht
    simp only [finFiber, Finset.mem_filter] at ht
    obtain ⟨htr, htT, hte'⟩ := ht
    rw [Finset.mem_union]
    by_cases h : ∀ e ∈ E, t * e ∈ Fn
    · left
      simp only [finInterior, Finset.mem_filter]
      refine ⟨?_, htT, h⟩
      rw [mem_translate_iff, inv_inv]
      exact h e₀ he₀
    · right
      push Not at h
      obtain ⟨e, he, hte⟩ := h
      refine Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨htr, htT, hte', hte⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (finInterior T E e₀ Fn) (E.biUnion (finBad T Fn e'))
  have h3 := Finset.card_biUnion_le (s := E) (t := finBad T Fn e')
  omega

open scoped Classical in
/-- Centers failing interiority inject into the Følner boundary at a fixed offset. -/
private theorem card_bad_le {G : Type*} [Group G] [DecidableEq G] (T : Set G)
    (Fn : Finset G) (e' e : G) :
    (finBad T Fn e' e).card ≤ (Fn \ RightFolner.translate Fn (e⁻¹ * e')).card := by
  apply Finset.card_le_card_of_injOn (fun t ↦ t * e')
  · intro t ht
    simp only [finBad, Finset.mem_coe, Finset.mem_filter] at ht
    obtain ⟨-, -, hte', hte⟩ := ht
    simp only [Finset.mem_coe, Finset.mem_sdiff]
    refine ⟨hte', ?_⟩
    intro hcon
    rw [mem_translate_iff] at hcon
    have hcalc : (t * e') * (e⁻¹ * e')⁻¹ = t * e := by
      rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc e' e'⁻¹ e, mul_inv_cancel, one_mul]
    rw [hcalc] at hcon
    exact hte hcon
  · exact (mul_left_injective e').injOn

open scoped Classical in
/-- The combined counting estimate for one finite set. -/
private theorem card_main {G : Type*} [Group G] [DecidableEq G] (T : Set G)
    (E E' : Finset G) (e₀ : G) (he₀ : e₀ ∈ E) (Fn : Finset G)
    (hCover : T * (E' : Set G) = Set.univ) :
    Fn.card ≤ E'.card * (E'.card * (finInterior T E e₀ Fn).card +
      ∑ e' ∈ E', ∑ e ∈ E, (Fn \ RightFolner.translate Fn (e⁻¹ * e')).card) := by
  have h1 := card_le_cover T E' Fn hCover
  have h2 := card_cover_le_sum_fiber T E' Fn
  have h3 : ∀ e' ∈ E', (finFiber T Fn e').card ≤ (finInterior T E e₀ Fn).card +
      ∑ e ∈ E, (Fn \ RightFolner.translate Fn (e⁻¹ * e')).card := by
    intro e' _
    refine (card_fiber_le T E e₀ he₀ Fn e').trans ?_
    exact add_le_add_right (Finset.sum_le_sum (fun e _ ↦ card_bad_le T Fn e' e)) _
  have h4 : ∑ e' ∈ E', (finFiber T Fn e').card ≤
      ∑ e' ∈ E', ((finInterior T E e₀ Fn).card +
        ∑ e ∈ E, (Fn \ RightFolner.translate Fn (e⁻¹ * e')).card) :=
    Finset.sum_le_sum h3
  have h5 : ∑ _e' ∈ E', (finInterior T E e₀ Fn).card
      = E'.card * (finInterior T E e₀ Fn).card := by
    simp [Finset.sum_const]
  have h6 : ∑ e' ∈ E', ((finInterior T E e₀ Fn).card +
        ∑ e ∈ E, (Fn \ RightFolner.translate Fn (e⁻¹ * e')).card)
      = E'.card * (finInterior T E e₀ Fn).card +
        ∑ e' ∈ E', ∑ e ∈ E, (Fn \ RightFolner.translate Fn (e⁻¹ * e')).card := by
    rw [Finset.sum_add_distrib, h5]
  have h7 : (finCover T E' Fn).card ≤ E'.card * (finInterior T E e₀ Fn).card +
      ∑ e' ∈ E', ∑ e ∈ E, (Fn \ RightFolner.translate Fn (e⁻¹ * e')).card :=
    h2.trans (h4.trans_eq h6)
  exact h1.trans (mul_le_mul_right h7 _)

/--
**Interior tiles have positive density along a right Følner sequence.** Let `G` be a countable
group with a right Følner sequence `(Fₙ)`, let `E ⊆ G` be finite, and let `T` be an `E`-tiling (so
`E` is nonempty). Then there exist `α > 0` and `n₀ ∈ ℕ` such that the interior centers
`Tₙ = {t ∈ T : tE ⊆ Fₙ}` satisfy `|Tₙ| ≥ α * |Fₙ|` for every `n ≥ n₀`.

Source: T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*,
arXiv:1707.08898v2, Lemma 5.15 and equation (5.16), https://arxiv.org/abs/1707.08898v2.
-/
public theorem interiorTilesPositiveDensity_holds : interiorTilesPositiveDensity := by
  intro G _ _ _ F hF E T hT
  obtain ⟨hE, -, E', hCover⟩ := hT
  obtain ⟨e₀, he₀⟩ := hE
  have hE'ne : E'.Nonempty := nonempty_of_cover T E' hCover
  have hr : (0 : ℝ) < (E'.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hE'ne
  have hr2 : (0 : ℝ) < 2 * (E'.card : ℝ) ^ 2 := by
    have hsq : (0 : ℝ) < (E'.card : ℝ) ^ 2 := pow_pos hr 2
    linarith
  refine ⟨1 / (2 * (E'.card : ℝ) ^ 2), one_div_pos.mpr hr2, ?_⟩
  have hFol := (RightFolner.isRightFolnerSequence_iff_sdiff F).mp hF
  have hsum : Filter.Tendsto
      (fun n ↦ ∑ e' ∈ E', ∑ e ∈ E,
        (((F n \ RightFolner.translate (F n) (e⁻¹ * e')).card : ℝ) / ((F n).card : ℝ)))
      Filter.atTop (nhds 0) := by
    have hinner : ∀ e' ∈ E', Filter.Tendsto
        (fun n ↦ ∑ e ∈ E,
          (((F n \ RightFolner.translate (F n) (e⁻¹ * e')).card : ℝ) / ((F n).card : ℝ)))
        Filter.atTop (nhds 0) := by
      intro e' _
      have h := tendsto_finsetSum E (fun e _ ↦ (hFol.2 (e⁻¹ * e')))
      simpa using h
    have h := tendsto_finsetSum E' hinner
    simpa using h
  have heps : (0 : ℝ) < 1 / (2 * (E'.card : ℝ)) := by
    apply one_div_pos.mpr
    linarith
  have hev := hsum.eventually (gt_mem_nhds heps)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hsmall := hn₀ n hn
  have hFne : (F n).Nonempty := hFol.1 n
  have hFpos : (0 : ℝ) < ((F n).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hFne
  have hsum_eq : (∑ e' ∈ E', ∑ e ∈ E,
        (((F n \ RightFolner.translate (F n) (e⁻¹ * e')).card : ℝ) / ((F n).card : ℝ)))
      = (∑ e' ∈ E', ∑ e ∈ E,
        ((F n \ RightFolner.translate (F n) (e⁻¹ * e')).card : ℝ)) / ((F n).card : ℝ) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hsum_eq] at hsmall
  have hU : (∑ e' ∈ E', ∑ e ∈ E,
      ((F n \ RightFolner.translate (F n) (e⁻¹ * e')).card : ℝ))
      < 1 / (2 * (E'.card : ℝ)) * ((F n).card : ℝ) :=
    (div_lt_iff₀ hFpos).mp hsmall
  have hrne : (E'.card : ℝ) ≠ 0 := ne_of_gt hr
  have hAU : (E'.card : ℝ) * (∑ e' ∈ E', ∑ e ∈ E,
      ((F n \ RightFolner.translate (F n) (e⁻¹ * e')).card : ℝ))
      < ((F n).card : ℝ) / 2 := by
    have h1 : (E'.card : ℝ) * (∑ e' ∈ E', ∑ e ∈ E,
        ((F n \ RightFolner.translate (F n) (e⁻¹ * e')).card : ℝ))
        < (E'.card : ℝ) * (1 / (2 * (E'.card : ℝ)) * ((F n).card : ℝ)) :=
      mul_lt_mul_of_pos_left hU hr
    have h2 : (E'.card : ℝ) * (1 / (2 * (E'.card : ℝ)) * ((F n).card : ℝ))
        = ((F n).card : ℝ) / 2 := by
      have h2A : (2 : ℝ) * (E'.card : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hrne
      field_simp
    rw [h2] at h1
    exact h1
  have hmainR : ((F n).card : ℝ) ≤ (E'.card : ℝ) * ((E'.card : ℝ) *
      ((finInterior T E e₀ (F n)).card : ℝ) + ∑ e' ∈ E', ∑ e ∈ E,
      ((F n \ RightFolner.translate (F n) (e⁻¹ * e')).card : ℝ)) := by
    exact_mod_cast card_main T E E' e₀ he₀ (F n) hCover
  have hncard : ((interiorTiles T E (F n)).ncard : ℝ)
      = ((finInterior T E e₀ (F n)).card : ℝ) := by
    rw [← coe_finInterior T E e₀ he₀ (F n), Set.ncard_coe_finset]
  rw [hncard, div_mul_eq_mul_div, one_mul, div_le_iff₀ hr2]
  nlinarith [hmainR, hAU, hr, hFpos]

end MathlibExt.GroupTheory.InteriorTilesPositiveDensityWanted
