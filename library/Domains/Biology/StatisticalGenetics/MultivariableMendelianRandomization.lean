/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Identifiability of multivariable Mendelian randomization

For a fitting summary-data model with nonzero exposure-association vectors, the truth is
identifiable exactly under the multivariable plurality condition. Under that condition the number
of exposures is at most the valid-instrument count, and with one exposure the condition has both
ratio formulations.

Source: Zhaotong Lin, Haoran Xue, Wei Pan, "Robust multivariable Mendelian randomization
based on constrained maximum likelihood", The American Journal of Human Genetics (2023),
https://doi.org/10.1016/j.ajhg.2023.02.014.
-/

@[expose] public section

namespace WantedExt.Biology.MultivariableMendelianRandomizationWanted

open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization

/-- A pair `(θ, r)` fits the multivariable summary-data equations when, for every instrument `i`,
the outcome association equals the pleiotropic effect plus the exposure-association vector dotted
with the direct effects: `bY i = r i + dotProduct (bX i) θ`. -/
def Fits {m L : ℕ} (bX : Matrix (Fin m) (Fin L) ℝ) (bY : Fin m → ℝ)
    (θ : Fin L → ℝ) (r : Fin m → ℝ) : Prop :=
  ∀ i, bY i = r i + dotProduct (bX i) θ

/-- Instruments with zero pleiotropic effect. -/
noncomputable def validInstruments {m : ℕ} (r : Fin m → ℝ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => r i = 0

/-- A fitting pair has as many valid instruments as any other fitting pair. -/
def Admissible {m L : ℕ} (bX : Matrix (Fin m) (Fin L) ℝ) (bY : Fin m → ℝ)
    (θ : Fin L → ℝ) (r : Fin m → ℝ) : Prop :=
  Fits bX bY θ r ∧ ∀ (θ' : Fin L → ℝ) (r' : Fin m → ℝ),
    Fits bX bY θ' r' → (validInstruments r').card ≤ (validInstruments r).card

/-- The ground truth is admissible and every admissible pair equals it. -/
def Identifiable {m L : ℕ} (bX : Matrix (Fin m) (Fin L) ℝ) (bY : Fin m → ℝ)
    (θ : Fin L → ℝ) (r : Fin m → ℝ) : Prop :=
  Admissible bX bY θ r ∧ ∀ (θ' : Fin L → ℝ) (r' : Fin m → ℝ),
    Admissible bX bY θ' r' → θ' = θ ∧ r' = r

/-- The multivariable plurality condition: the rows of `bX` at the valid instruments (those with
`r i = 0`) have full column rank `L`, and for every nonzero `c : Fin L → ℝ` strictly fewer
instruments satisfy `r i = dotProduct (bX i) c` than there are valid instruments. -/
noncomputable def Plurality {m L : ℕ} (bX : Matrix (Fin m) (Fin L) ℝ)
    (r : Fin m → ℝ) : Prop := by
  classical
  exact (bX.submatrix (fun i : {i : Fin m // r i = 0} => i.val) id).rank = L ∧
    ∀ c : Fin L → ℝ, c ≠ 0 →
      (Finset.univ.filter fun i => r i = dotProduct (bX i) c).card <
        (validInstruments r).card

private theorem displaced_fits {m L : ℕ} (bX : Matrix (Fin m) (Fin L) ℝ)
    (bY : Fin m → ℝ) (θ : Fin L → ℝ) (r : Fin m → ℝ)
    (hmodel : Fits bX bY θ r) (c : Fin L → ℝ) :
    Fits bX bY (θ + c) (fun i => r i - dotProduct (bX i) c) := by
  intro i
  rw [dotProduct_add, hmodel i]
  ring

private theorem fitting_valid_set {m L : ℕ} (bX : Matrix (Fin m) (Fin L) ℝ)
    (bY : Fin m → ℝ) (θ θ' : Fin L → ℝ) (r r' : Fin m → ℝ)
    (hmodel : Fits bX bY θ r) (hfit : Fits bX bY θ' r') :
    validInstruments r' =
      Finset.univ.filter fun i => r i = dotProduct (bX i) (θ' - θ) := by
  classical
  apply Finset.ext
  intro i
  simp only [validInstruments, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [dotProduct_sub]
  have h := hmodel i
  have h' := hfit i
  constructor <;> intro hi <;> linarith

private theorem plurality_iff_strict {m L : ℕ} (bX : Matrix (Fin m) (Fin L) ℝ)
    (r : Fin m → ℝ) :
    Plurality bX r ↔ ∀ c : Fin L → ℝ, c ≠ 0 →
      (Finset.univ.filter fun i => r i = dotProduct (bX i) c).card <
        (validInstruments r).card := by
  classical
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  let A := bX.submatrix (fun i : {i : Fin m // r i = 0} => i.val) id
  have hinj : Function.Injective A.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    by_contra hne
    have hsub : validInstruments r ⊆
        Finset.univ.filter fun i => r i = dotProduct (bX i) c := by
      intro i hi
      have hri : r i = 0 := (Finset.mem_filter.mp hi).2
      have hzero := congrFun hc ⟨i, hri⟩
      change dotProduct (bX i) c = 0 at hzero
      simp [hri, hzero]
    exact (Nat.not_lt_of_ge (Finset.card_le_card hsub)) (h c hne)
  change A.rank = L
  simpa only [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] using LinearMap.finrank_range_of_inj hinj

private theorem identifiable_iff_strict {m L : ℕ}
    (bX : Matrix (Fin m) (Fin L) ℝ) (bY : Fin m → ℝ)
    (θ : Fin L → ℝ) (r : Fin m → ℝ) (hmodel : Fits bX bY θ r) :
    Identifiable bX bY θ r ↔ ∀ c : Fin L → ℝ, c ≠ 0 →
      (Finset.univ.filter fun i => r i = dotProduct (bX i) c).card <
        (validInstruments r).card := by
  classical
  constructor
  · rintro ⟨hadm, huniq⟩ c hc
    let r' := fun i => r i - dotProduct (bX i) c
    have hfit := displaced_fits bX bY θ r hmodel c
    have hset : validInstruments r' =
        Finset.univ.filter fun i => r i = dotProduct (bX i) c := by
      ext i
      simp [r', validInstruments, sub_eq_zero]
    have hle := hadm.2 (θ + c) r' hfit
    rw [hset] at hle
    apply lt_of_le_of_ne hle
    intro heq
    have halt : Admissible bX bY (θ + c) r' := by
      refine ⟨hfit, fun θ'' r'' h'' => ?_⟩
      rw [hset, heq]
      exact hadm.2 θ'' r'' h''
    have hθ := (huniq _ _ halt).1
    apply hc
    have : θ + c = θ + 0 := by simpa using hθ
    exact add_left_cancel this
  · intro h
    have hbound : ∀ θ' r', Fits bX bY θ' r' →
        (validInstruments r').card ≤ (validInstruments r).card := by
      intro θ' r' hfit
      rw [fitting_valid_set bX bY θ θ' r r' hmodel hfit]
      by_cases heq : θ' = θ
      · simp [heq, validInstruments]
      · exact (h (θ' - θ) (sub_ne_zero.mpr heq)).le
    refine ⟨⟨hmodel, hbound⟩, ?_⟩
    intro θ' r' hadm
    have hθ : θ' = θ := by
      by_contra hne
      have hlt := h (θ' - θ) (sub_ne_zero.mpr hne)
      rw [← fitting_valid_set bX bY θ θ' r r' hmodel hadm.1] at hlt
      exact (Nat.not_lt_of_ge (hadm.2 θ r hmodel)) hlt
    refine ⟨hθ, ?_⟩
    funext i
    have h := hmodel i
    have h' := hadm.1 i
    rw [hθ] at h'
    linarith

private theorem plurality_card {m L : ℕ} (bX : Matrix (Fin m) (Fin L) ℝ)
    (r : Fin m → ℝ) (h : Plurality bX r) : L ≤ (validInstruments r).card := by
  classical
  have hle := (bX.submatrix (fun i : {i : Fin m // r i = 0} => i.val) id).rank_le_card_height
  rw [h.1, Fintype.card_subtype] at hle
  exact hle

private theorem scalar_plurality {m : ℕ} (bX : Matrix (Fin m) (Fin 1) ℝ)
    (r : Fin m → ℝ) (hX : ∀ i, bX i ≠ 0) (l : Fin 1) :
    Plurality bX r ↔ ∀ c : ℝ, c ≠ 0 →
      (Finset.univ.filter fun i => ratioEstimate (fun j => bX j l) r i = c).card <
        (validInstruments r).card := by
  classical
  have hl : l = 0 := Subsingleton.elim _ _
  have hnonzero : ∀ i, bX i l ≠ 0 := by
    intro i hi
    apply hX i
    funext j
    have hj : j = l := Subsingleton.elim _ _
    simpa [hj] using hi
  have hmatch : ∀ (c : Fin 1 → ℝ) i,
      r i = dotProduct (bX i) c ↔ ratioEstimate (fun j => bX j l) r i = c l := by
    intro c i
    simp only [dotProduct, Fin.sum_univ_one, ← hl, ratioEstimate]
    rw [div_eq_iff (hnonzero i), mul_comm]
  rw [plurality_iff_strict]
  constructor
  · intro h c hc
    have hne : (fun _ : Fin 1 => c) ≠ 0 := by
      intro heq
      exact hc (congrFun heq l)
    simpa only [hmatch] using h (fun _ => c) hne
  · intro h c hc
    have hne : c l ≠ 0 := by
      intro heq
      apply hc
      funext j
      simpa [Subsingleton.elim j l] using heq
    simpa only [hmatch] using h (c l) hne

private theorem scalar_outcome {m : ℕ} (bX : Matrix (Fin m) (Fin 1) ℝ)
    (bY : Fin m → ℝ) (θ : Fin 1 → ℝ) (r : Fin m → ℝ)
    (hX : ∀ i, bX i ≠ 0) (hmodel : Fits bX bY θ r) (l : Fin 1) :
    (∀ c : ℝ, c ≠ 0 →
      (Finset.univ.filter fun i => ratioEstimate (fun j => bX j l) r i = c).card <
        (validInstruments r).card) ↔
    ∀ a : ℝ, a ≠ θ l →
      (Finset.univ.filter fun i => r i ≠ 0 ∧
        ratioEstimate (fun j => bX j l) bY i = a).card <
          (validInstruments r).card := by
  classical
  have hl : l = 0 := Subsingleton.elim _ _
  have hnonzero : ∀ i, bX i l ≠ 0 := by
    intro i hi
    apply hX i
    funext j
    simpa [Subsingleton.elim j l] using hi
  have hratio : ∀ i, ratioEstimate (fun j => bX j l) bY i =
      ratioEstimate (fun j => bX j l) r i + θ l := by
    intro i
    rw [ratioEstimate, hmodel i]
    simp only [dotProduct, Fin.sum_univ_one, ← hl, add_div, ratioEstimate]
    rw [mul_comm (bX i l), mul_div_cancel_right₀ _ (hnonzero i)]
  have hset : ∀ a : ℝ, a ≠ θ l →
      (Finset.univ.filter fun i => r i ≠ 0 ∧
        ratioEstimate (fun j => bX j l) bY i = a) =
      Finset.univ.filter fun i => ratioEstimate (fun j => bX j l) r i = a - θ l := by
    intro a ha
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hratio]
    constructor
    · rintro ⟨_, hi⟩
      linarith
    · intro hi
      refine ⟨?_, by linarith⟩
      intro hr
      have hz : ratioEstimate (fun j => bX j l) r i = 0 := by simp [ratioEstimate, hr]
      apply ha
      linarith
  constructor
  · intro h a ha
    rw [hset a ha]
    exact h (a - θ l) (sub_ne_zero.mpr ha)
  · intro h c hc
    have hne : c + θ l ≠ θ l := by intro heq; apply hc; linarith
    have hb := h (c + θ l) hne
    rw [hset _ hne] at hb
    simpa using hb

/-- For true marginal associations of finitely many independent genetic instruments with
nonzero exposure-association vectors, the direct effects and pleiotropic effects in the
multivariable summary-data model are identifiable exactly when the valid association matrix
has full column rank and the multivariable plurality rule holds. The strict comparison is
written for every nonzero displacement, equivalently exceeding the maximum competing count.
Full column rank entails that the number of valid instruments is at least the number of
exposures.

With one exposure, this is the univariable plurality rule for pleiotropic-effect ratios;
equivalently, every group of invalid instruments sharing an outcome-association ratio is
smaller than the valid group. The scalar ratios reuse `ratioEstimate`. The summary-data
model is the multivariable analogue of the decomposition in `LinearMomentModel`.

Source: Zhaotong Lin, Haoran Xue, Wei Pan, "Robust multivariable Mendelian randomization
based on constrained maximum likelihood", The American Journal of Human Genetics (2023),
https://doi.org/10.1016/j.ajhg.2023.02.014. -/
public theorem identifiable_iff_plurality (m L : ℕ)
    (bX : Matrix (Fin m) (Fin L) ℝ) (bY : Fin m → ℝ)
    (θ : Fin L → ℝ) (r : Fin m → ℝ)
    (hX : ∀ i, bX i ≠ 0) (hmodel : Fits bX bY θ r) :
    (Identifiable bX bY θ r ↔ Plurality bX r) ∧
      (Plurality bX r → L ≤ (validInstruments r).card) ∧
      (∀ (_hL : L = 1) (l : Fin L),
        (Plurality bX r ↔ ∀ c : ℝ, c ≠ 0 →
          (Finset.univ.filter fun i => ratioEstimate (fun j => bX j l) r i = c).card <
            (validInstruments r).card) ∧
        (Plurality bX r ↔ ∀ a : ℝ, a ≠ θ l →
          (Finset.univ.filter fun i => r i ≠ 0 ∧
            ratioEstimate (fun j => bX j l) bY i = a).card <
              (validInstruments r).card))
    := by
  refine ⟨(identifiable_iff_strict bX bY θ r hmodel).trans
    (plurality_iff_strict bX r).symm, plurality_card bX r, ?_⟩
  intro hL l
  subst L
  exact ⟨scalar_plurality bX r hX l,
    (scalar_plurality bX r hX l).trans (scalar_outcome bX bY θ r hX hmodel l)⟩

end WantedExt.Biology.MultivariableMendelianRandomizationWanted
