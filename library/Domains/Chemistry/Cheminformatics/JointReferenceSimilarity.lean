/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith.Frontend

/-!
# Joint similarity to reference molecules

For a finite reference set `M` with `hM : M.Nonempty` and supplied scores `s : α → ℝ`,
`jointSimilarity` is the arithmetic mean minus the spread (maximum minus minimum). No choice
of fingerprint or similarity function is built in. For arbitrary real scores, a singleton
returns its only score, a constant profile returns its common value, a uniform shift shifts
the result by the same amount, and the score is at most the mean, with equality precisely
when all scores on `M` coincide. The mean lies between the two extrema.

In the physical regime `∀ r ∈ M, s r ∈ Set.Icc 0 1`, the upper bound is `1`, attained
exactly by the all-ones profile. The lower bound is `1 / M.card - 1`, hence strictly above
`-1`; for at least two references a single one and otherwise zeros attain the sharp bound.
For `M.card = 1` the minimum is `0`, attained by the zero profile. A median molecule is a
member maximizing the joint score on a finite candidate set `C`. If `C.Nonempty` one exists,
even for arbitrary real pair scores `sim : α → β → ℝ`.
`jointSimilarity_spec` puts these facts together for scores in `[0, 1]`.

Source: Nigam et al., “Measuring joint molecular similarity”, Eq. (1),
[Chemical Science (2021)](https://doi.org/10.1039/D1SC00231G).
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.JointReferenceSimilarity

/-- For `hM : M.Nonempty`, the joint similarity of supplied real scores `s` is their mean
on `M` minus the spread `max - min`. The physical condition
`∀ r ∈ M, s r ∈ Set.Icc 0 1` is not needed to define the real-valued formula. -/
noncomputable def jointSimilarity {α : Type*} (M : Finset α) (hM : M.Nonempty) (s : α → ℝ) : ℝ :=
  (∑ r ∈ M, s r) / M.card - (M.sup' hM s - M.inf' hM s)

/-- For `hM : M.Nonempty`, real pair scores `sim`, and a finite candidate set `C`, `m` is
a median molecule precisely if it belongs to `C` and its joint score is at least that of
every member of `C`. Ties are allowed. Neither nonempty `C` nor physical scores in `[0, 1]`
are required to state the predicate. -/
def IsMedianMolecule {α β : Type*} (M : Finset α) (hM : M.Nonempty) (sim : α → β → ℝ)
    (C : Finset β) (m : β) : Prop :=
  m ∈ C ∧ ∀ m' ∈ C, jointSimilarity M hM (fun r => sim r m') ≤
    jointSimilarity M hM (fun r => sim r m)

/-- For the nonempty singleton `{r}` and any real scores `s`, not necessarily physical
scores in `[0, 1]`, the joint similarity equals `s r`. -/
@[simp] theorem jointSimilarity_singleton {α : Type*} (r : α) (s : α → ℝ) :
    jointSimilarity {r} (Finset.singleton_nonempty r) s = s r := by
  simp [jointSimilarity]

variable {α β : Type*} {M : Finset α} (hM : M.Nonempty) (s : α → ℝ)

/-- If `hM : M.Nonempty` and `s r = c` for every `r ∈ M`, then the joint similarity is `c`.
Both the scores and `c` are real; the physical restriction to `[0, 1]` is unnecessary. -/
theorem jointSimilarity_of_constant {c : ℝ} (hc : ∀ r ∈ M, s r = c) :
    jointSimilarity M hM s = c := by
  obtain ⟨i, hi, hmax⟩ := M.exists_mem_eq_sup' hM s
  obtain ⟨j, hj, hmin⟩ := M.exists_mem_eq_inf' hM s
  have hn : (M.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.card_pos.ne'
  simp [jointSimilarity, Finset.sum_eq_card_nsmul hc, nsmul_eq_mul, hn,
    hmax, hmin, hc i hi, hc j hj]

/-- For `hM : M.Nonempty` and arbitrary real `s`, the mean on `M` lies in the closed
interval from its minimum score to its maximum. No physical `[0, 1]` hypothesis is needed. -/
private theorem mean_mem_Icc_extrema :
    (∑ r ∈ M, s r) / M.card ∈ Set.Icc (M.inf' hM s) (M.sup' hM s) := by
  have hn : 0 < (M.card : ℝ) := Nat.cast_pos.mpr hM.card_pos
  constructor
  · apply (le_div_iff₀ hn).2
    simpa only [nsmul_eq_mul, mul_comm (M.card : ℝ)] using
      M.card_nsmul_le_sum s _ (fun _ hr => M.inf'_le s hr)
  · apply (div_le_iff₀ hn).2
    simpa only [nsmul_eq_mul, mul_comm (M.card : ℝ)] using
      M.sum_le_card_nsmul s _ (fun _ hr => M.le_sup' s hr)

/-- For `hM : M.Nonempty` and arbitrary real `s`, the joint similarity is at most the mean
of `s` on `M`. In particular the inequality does not require physical scores in `[0, 1]`. -/
theorem jointSimilarity_le_mean : jointSimilarity M hM s ≤ (∑ r ∈ M, s r) / M.card :=
  sub_le_self _ (sub_nonneg.mpr (le_trans (mean_mem_Icc_extrema hM s).1
    (mean_mem_Icc_extrema hM s).2))

/-- For `hM : M.Nonempty` and arbitrary real `s`, the joint similarity equals the mean on
`M` if and only if every two scores on `M` coincide; no physical `[0, 1]` bound is assumed. -/
theorem jointSimilarity_eq_mean_iff :
    jointSimilarity M hM s = (∑ r ∈ M, s r) / M.card ↔
      ∀ i ∈ M, ∀ j ∈ M, s i = s j := by
  rw [jointSimilarity, sub_eq_self, sub_eq_zero]
  constructor
  · intro heq i hi j hj
    have hle {x y : α} (hx : x ∈ M) (hy : y ∈ M) : s x ≤ s y :=
      (M.le_sup' s hx).trans (heq.le.trans (M.inf'_le s hy))
    exact le_antisymm (hle hi hj) (hle hj hi)
  · intro hall
    obtain ⟨i, hi, hmax⟩ := M.exists_mem_eq_sup' hM s
    obtain ⟨j, hj, hmin⟩ := M.exists_mem_eq_inf' hM s
    exact hmax.trans ((hall i hi j hj).trans hmin.symm)

/-- For `hM : M.Nonempty`, any real scores `s`, and any `a : ℝ`, adding `a` to every score
adds `a` to the joint similarity. Neither the original nor shifted scores need lie in `[0, 1]`. -/
theorem jointSimilarity_add_const (a : ℝ) :
    jointSimilarity M hM (fun r => s r + a) = jointSimilarity M hM s + a := by
  have hn : (M.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.card_pos.ne'
  have hmax : M.sup' hM (fun r => s r + a) = M.sup' hM s + a :=
    (map_finset_sup' (OrderIso.addRight a) hM s).symm
  have hmin : M.inf' hM (fun r => s r + a) = M.inf' hM s + a :=
    (map_finset_inf' (OrderIso.addRight a) hM s).symm
  simp only [jointSimilarity, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ _ hn, hmax, hmin]
  linarith only

section Physical

variable (hs : ∀ r ∈ M, s r ∈ Set.Icc 0 1)
include hs

/-- If `hM : M.Nonempty` and `∀ r ∈ M, s r ∈ Set.Icc 0 1`, then the real-valued joint
similarity is at most `1`. This is a bound in the physical regime, not for arbitrary scores. -/
theorem jointSimilarity_le_one : jointSimilarity M hM s ≤ 1 :=
  (jointSimilarity_le_mean hM s).trans ((mean_mem_Icc_extrema hM s).2.trans
    (M.sup'_le hM s fun r hr => (hs r hr).2))

/-- For `hM : M.Nonempty` with physical scores `∀ r ∈ M, s r ∈ Set.Icc 0 1`, the real-valued
joint similarity equals `1` if and only if every score on `M` equals `1`. -/
theorem jointSimilarity_eq_one_iff : jointSimilarity M hM s = 1 ↔ ∀ r ∈ M, s r = 1 := by
  constructor
  · intro h r hr
    have hmean := (mean_mem_Icc_extrema hM s).2.trans (M.sup'_le hM s fun i hi => (hs i hi).2)
    have heq := le_antisymm (jointSimilarity_le_mean hM s) (hmean.trans h.ge)
    have hc := (jointSimilarity_eq_mean_iff hM s).mp heq
    exact (jointSimilarity_of_constant hM s (fun i hi => hc i hi r hr)).symm.trans h
  · exact jointSimilarity_of_constant hM s

/-- If `hM : M.Nonempty` and `∀ r ∈ M, s r ∈ Set.Icc 0 1`, then `1 / M.card - 1` is a
lower bound for the real-valued joint score. It depends on the physical range, and applies
also to a singleton, where it is `0`. -/
theorem sharpLowerBound_le_jointSimilarity : 1 / (M.card : ℝ) - 1 ≤ jointSimilarity M hM s := by
  obtain ⟨i, hi, hmax⟩ := M.exists_mem_eq_sup' hM s
  have hn : 0 < (M.card : ℝ) := Nat.cast_pos.mpr hM.card_pos
  have hn1 : (1 : ℝ) ≤ M.card := Nat.one_le_cast.mpr hM.card_pos
  have hmin := M.le_inf' hM s fun r hr => (hs r hr).1
  have hsum := Finset.single_le_sum (fun r hr => (hs r hr).1) hi
  rw [jointSimilarity, hmax, le_sub_iff_add_le, le_div_iff₀ hn]
  nlinarith only [hsum, div_mul_cancel₀ (1 : ℝ) hn.ne', mul_nonneg hmin hn.le,
    mul_nonneg (sub_nonneg.mpr (hs i hi).2) (sub_nonneg.mpr hn1)]

/-- With `hM : M.Nonempty` and `∀ r ∈ M, s r ∈ Set.Icc 0 1`, the real-valued joint
similarity is strictly greater than `-1`, strengthening the physical lower bound `-1 ≤ F`. -/
theorem neg_one_lt_jointSimilarity : -1 < jointSimilarity M hM s := by
  have hpos : 0 < 1 / (M.card : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hM.card_pos)
  linarith only [hpos, sharpLowerBound_le_jointSimilarity hM s hs]

end Physical

/-- Given `hM : M.Nonempty`, `2 ≤ M.card`, and `i ∈ M`, if the real scores satisfy `s i = 1`
and `s j = 0` for all other `j ∈ M`, the joint similarity is exactly `1 / M.card - 1`.
These hypotheses themselves put every reference score in the physical interval `[0, 1]`. -/
theorem jointSimilarity_of_single_one (hn : 2 ≤ M.card) {i : α} (hi : i ∈ M) (hone : s i = 1)
    (hzero : ∀ j ∈ M, j ≠ i → s j = 0) : jointSimilarity M hM s = 1 / (M.card : ℝ) - 1 := by
  obtain ⟨j, hj, hji⟩ := M.exists_mem_ne hn i
  have hrange (k : α) (hk : k ∈ M) : s k ∈ Set.Icc 0 1 := by
    by_cases h : k = i
    · simp [h, hone]
    · simp [hzero k hk h]
  have hmax := le_antisymm (M.sup'_le hM s fun k hk => (hrange k hk).2)
    (hone ▸ M.le_sup' s hi)
  have hmin := le_antisymm ((M.inf'_le s hj).trans_eq (hzero j hj hji))
    (M.le_inf' hM s fun k hk => (hrange k hk).1)
  simp [jointSimilarity, Finset.sum_eq_single_of_mem i hi hzero, hone, hmax, hmin]

/-- For every `hM : M.Nonempty` there is a profile of physical scores
`∀ r ∈ M, s r ∈ Set.Icc 0 1` whose real joint similarity equals `1 / M.card - 1`.
Use a single one among zeros for `M.card ≥ 2`, and a zero for the singleton. -/
theorem exists_jointSimilarity_eq_lowerBound :
    ∃ s : α → ℝ, (∀ r ∈ M, s r ∈ Set.Icc 0 1) ∧ jointSimilarity M hM s = 1 / (M.card : ℝ) - 1 := by
  classical
  obtain ⟨i, hi⟩ := hM
  by_cases h : 2 ≤ M.card
  · let s (r : α) : ℝ := if r = i then 1 else 0
    refine ⟨s, fun r _ => ?_, jointSimilarity_of_single_one ⟨i, hi⟩ s h hi (by simp [s]) ?_⟩
    · by_cases e : r = i <;> simp [s, e]
    · intro j _ hji
      simp [s, hji]
  · have hpos : 0 < M.card := Finset.card_pos.mpr ⟨i, hi⟩
    have hcard : M.card = 1 := by omega
    refine ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [jointSimilarity_of_constant ⟨i, hi⟩ _ (fun _ _ => rfl), hcard]
    simp

/-- If `hM : M.Nonempty` and `hC : C.Nonempty` for the finite candidates `C`, then any
supplied real `sim : α → β → ℝ` admits a median molecule: some `m ∈ C` maximizes the joint
score on `C`. The physical `[0, 1]` restriction is not needed for existence. -/
theorem exists_isMedianMolecule (sim : α → β → ℝ) (C : Finset β) (hC : C.Nonempty) :
    ∃ m, IsMedianMolecule M hM sim C m := by
  let score m := jointSimilarity M hM (fun r => sim r m)
  obtain ⟨m, hm, heq⟩ := C.exists_mem_eq_sup' hC score
  exact ⟨m, hm, fun _ hi => (C.le_sup' score hi).trans_eq heq⟩

/-- Joint similarity to a nonempty finite reference set is the mean supplied similarity
minus its maximum–minimum spread. A singleton has zero spread and returns its similarity;
a constant profile returns its common value. For supplied similarities in `[0, 1]`, the
joint score is at most the mean, which is at most `1`, and is at least `-1`. Equality with
the mean holds exactly when all reference similarities coincide. Negative scores are
intended: the profile `(1, 0)` scores `-1/2`, below a uniformly mediocre profile.

A median molecule is a maximizing member of the finite candidate set, with ties allowed.
The candidate set is required to be nonempty, ensuring that a maximizer exists. The score
uses abstract supplied similarities; the cited computations choose Tanimoto similarity of
circular (Morgan) fingerprints. The geometric mean also penalizes a zero-containing profile,
but bottoms out at zero rather than distinguishing its degrees of one-sidedness.

Sources: A. K. Nigam, R. Pollice, M. Krenn, G. dos Passos Gomes and A. Aspuru-Guzik,
*Beyond generative models: superfast traversal, optimization, novelty, exploration and
discovery (STONED) algorithm for molecules using SELFIES*, Chemical Science 12 (2021),
7079–7090, “Measuring joint molecular similarity”, Eq. (1),
https://doi.org/10.1039/d1sc00231g; A. K. Nigam, R. Pollice and A. Aspuru-Guzik,
*Parallel tempered genetic algorithm guided by deep neural networks for inverse molecular
design*, Digital Discovery 1 (2022), 390–404, Methods, Eq. (2),
https://doi.org/10.1039/d2dd00003b. -/
theorem jointSimilarity_spec (α β : Type*) (M : Finset α) (hM : M.Nonempty)
    (sim : α → β → ℝ) (C : Finset β) (hC : C.Nonempty)
    (hsim : ∀ r ∈ M, ∀ m ∈ C, sim r m ∈ Set.Icc 0 1) :
    let F : β → ℝ := fun m => jointSimilarity M hM (fun r => sim r m)
    (∀ m ∈ C,
      F m = (∑ r ∈ M, sim r m) / (M.card : ℝ) -
        (M.sup' hM (fun r => sim r m) - M.inf' hM (fun r => sim r m)) ∧
      (∀ r : α, M = {r} →
        M.sup' hM (fun i => sim i m) - M.inf' hM (fun i => sim i m) = 0 ∧
          F m = sim r m) ∧
      F m ≤ (∑ r ∈ M, sim r m) / (M.card : ℝ) ∧
      (∑ r ∈ M, sim r m) / (M.card : ℝ) ≤ 1 ∧
      (F m = (∑ r ∈ M, sim r m) / (M.card : ℝ) ↔
        ∀ i ∈ M, ∀ j ∈ M, sim i m = sim j m) ∧
      -1 ≤ F m ∧
      (∀ c : ℝ, (∀ r ∈ M, sim r m = c) → F m = c)) ∧
    (∀ m : β, IsMedianMolecule M hM sim C m ↔
      m ∈ C ∧ ∀ m' ∈ C, F m' ≤ F m) ∧
    ∃ m : β, IsMedianMolecule M hM sim C m := by
  refine ⟨fun m hm => ⟨rfl, ?_, jointSimilarity_le_mean hM _,
    (mean_mem_Icc_extrema hM _).2.trans (M.sup'_le hM _ fun r hr => (hsim r hr m hm).2),
    jointSimilarity_eq_mean_iff hM _,
    (neg_one_lt_jointSimilarity hM _ fun r hr => hsim r hr m hm).le,
    fun c hc => jointSimilarity_of_constant hM _ hc⟩, fun m => Iff.rfl,
    exists_isMedianMolecule hM sim C hC⟩
  rintro r rfl
  simp

end Domains.Chemistry.Cheminformatics.JointReferenceSimilarity
