/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.PooledVariantComposition

/-! Tests for the variant composition of pooled viral samples.

* A witness for the whole statement: two variants and two sites, with every entry of the
  signature matrix in `(0, 1)` and positive counts. The effective domain is the simplex, so `ℓ` is
  concave on the whole simplex, and the rows of `P` have full column rank, so the
  maximum-likelihood composition exists and is unique; the likelihood at `(1/2, 1/2)` is `3/32`,
  and its logarithm is `ℓ` plus the log binomial coefficients.
* With `P` the identity and one read of each allele at each site, the likelihood vanishes at the
  vertices of the simplex, which lie outside the effective domain, and the unique
  maximum-likelihood composition is `(1/2, 1/2)`, by symmetry.
* For one signature matrix with entries `0` and `1` and one choice of counts, the Lean values of
  `ℓ` (`log 0 = 0`) are not concave on the simplex, though `ℓ` is concave on the effective
  domain.
* For one signature matrix with entries in `[0, 1]` and full column rank, and positive counts, no
  composition gives the counts a positive likelihood (the effective domain is empty): every
  composition is then a maximum-likelihood composition, so with these two variants the maximizer
  is not unique. -/

open Matrix Real Set
open MathlibExt.Analysis.Convex.ConstrainedOptimization
open Domains.Biology.Omics.PooledVariantComposition

namespace PooledVariantCompositionTest

/-! ### A witness for the whole statement -/

/-- The signature matrix of the witness. -/
noncomputable def witnessP : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 4, 3 / 4; 3 / 4, 1 / 4]

/-- The alternate-allele counts of the witness. -/
def witnessCa : Fin 2 → ℕ := ![1, 2]

/-- The reference-allele counts of the witness. -/
def witnessCr : Fin 2 → ℕ := ![3, 1]

lemma witnessP_mem_Icc : ∀ i j, witnessP i j ∈ Icc (0 : ℝ) 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [witnessP]

lemma witnessP_mem_Ioo : ∀ i j, 0 < witnessP i j ∧ witnessP i j < 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [witnessP]

/-- The centre `(1/2, 1/2)` of the simplex. -/
noncomputable def centre : Fin 2 → ℝ := ![1 / 2, 1 / 2]

lemma centre_mem_simplex : centre ∈ simplex 2 := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> norm_num [centre]
  · simp [centre, Fin.sum_univ_two]
    norm_num

/-- Every entry of the witness's `P` lies in `(0, 1)`, so its effective domain is the simplex. -/
lemma witness_effectiveDomain : effectiveDomain witnessP witnessCa witnessCr = simplex 2 :=
  ((concaveOn_logLikelihood_and_mle witnessP witnessP_mem_Icc witnessCa witnessCr).2.2.2.2.2.1)
    witnessP_mem_Ioo

/-- The rows of the witness's `P` at its sites, which all have reads, have full column rank. -/
lemma witness_rank : ∀ u : Fin 2 → ℝ,
    (∀ i, 0 < witnessCa i + witnessCr i → (witnessP *ᵥ u) i = 0) → u = 0 := by
  intro u hu
  have h0 := hu 0 (by decide)
  have h1 := hu 1 (by decide)
  simp only [witnessP, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one, Matrix.cons_val_one] at h0 h1
  funext j
  fin_cases j <;> simp <;> linarith

/-- As the effective domain of the witness is the simplex, `ℓ` is concave on the whole simplex. -/
example : ConcaveOn ℝ (simplex 2) (logLikelihood witnessP witnessCa witnessCr) :=
  witness_effectiveDomain ▸
    (concaveOn_logLikelihood_and_mle witnessP witnessP_mem_Icc witnessCa witnessCr).2.2.2.1

/-- The witness has exactly one maximum-likelihood composition. -/
example :
    ∃! w, w ∈ simplex 2 ∧ IsMaxOn (likelihood witnessP witnessCa witnessCr) (simplex 2) w := by
  have h := concaveOn_logLikelihood_and_mle witnessP witnessP_mem_Icc witnessCa witnessCr
  refine h.2.2.2.2.2.2.2.2.2.2.1 ?_ (h.2.2.2.2.2.2.2.2.2.2.2 witness_rank)
  rw [witness_effectiveDomain]
  exact ⟨centre, centre_mem_simplex⟩

/-- At `(1/2, 1/2)` both sites have alternate-allele probability `1/2`, and the likelihood is
`4 * (1/2)⁴ * (3 * (1/2)³) = 3/32`. -/
lemma witness_likelihood_centre : likelihood witnessP witnessCa witnessCr centre = 3 / 32 := by
  rw [likelihood_eq_prod _ _ _ centre_mem_simplex.2]
  simp [Fin.prod_univ_two, witnessP, witnessCa, witnessCr, centre, mulVec, dotProduct,
    Fin.sum_univ_two]
  norm_num

/-- At `(1/2, 1/2)`, `ℓ = 7 * log (1/2)`. -/
lemma witness_logLikelihood_centre :
    logLikelihood witnessP witnessCa witnessCr centre = 7 * log (1 / 2) := by
  simp [logLikelihood, Fin.sum_univ_two, witnessP, witnessCa, witnessCr, centre, mulVec,
    dotProduct]
  norm_num
  rw [one_div, Real.log_inv]
  ring

/-- Lemma 1 at `(1/2, 1/2)`: `log (3/32) = 7 * log (1/2) + (log 4 + log 3)`, the constant being
the logarithms of the binomial coefficients `choose 4 1 = 4` and `choose 3 2 = 3`. -/
example : log (3 / 32 : ℝ) = 7 * log (1 / 2) + (log 4 + log 3) := by
  have h := concaveOn_logLikelihood_and_mle witnessP witnessP_mem_Icc witnessCa witnessCr
  have hD : centre ∈ effectiveDomain witnessP witnessCa witnessCr := by
    rw [witness_effectiveDomain]
    exact centre_mem_simplex
  have h1 := (h.2.2.1 centre hD).2
  rw [witness_likelihood_centre, witness_logLikelihood_centre] at h1
  rw [h1]
  simp [Fin.sum_univ_two, witnessCa, witnessCr]

/-! ### The identity signature: a boundary and a symmetric maximizer -/

/-- One read of each allele at each of the two sites. -/
def oneEach : Fin 2 → ℕ := ![1, 1]

lemma one_mem_Icc : ∀ i j, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j ∈ Icc (0 : ℝ) 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- The vertex `(1, 0)` of the simplex. -/
noncomputable def vertex : Fin 2 → ℝ := ![1, 0]

lemma vertex_mem_simplex : vertex ∈ simplex 2 := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> norm_num [vertex]
  · simp [vertex, Fin.sum_univ_two]

/-- With `P` the identity, the alternate-allele probability at the second site is `w 1`, which
vanishes at `(1, 0)` while that site has an alternate read: `(1, 0)` lies outside the effective
domain and has likelihood `0`. -/
example : vertex ∉ effectiveDomain 1 oneEach oneEach ∧ likelihood 1 oneEach oneEach vertex = 0 := by
  have hv : vertex ∉ effectiveDomain 1 oneEach oneEach := fun h => by
    have := (h.2 1).1 (by decide)
    simp [vertex] at this
  exact ⟨hv,
    (concaveOn_logLikelihood_and_mle 1 one_mem_Icc oneEach oneEach).2.1 _ vertex_mem_simplex hv⟩

-- On the simplex, the likelihood of `oneEach` under the identity signature is symmetric in the
-- two variants.
lemma likelihood_one_swap {w : Fin 2 → ℝ} (hw : w ∈ simplex 2) :
    likelihood 1 oneEach oneEach (w ∘ Equiv.swap 0 1) = likelihood 1 oneEach oneEach w := by
  have hw' : w ∘ Equiv.swap 0 1 ∈ simplex 2 := by
    refine ⟨fun j => hw.1 _, ?_⟩
    simpa [Fin.sum_univ_two, add_comm] using hw.2
  rw [likelihood_eq_prod _ _ _ hw'.2, likelihood_eq_prod _ _ _ hw.2]
  simp [Fin.prod_univ_two, oneEach, mulVec, dotProduct, Matrix.one_apply]
  ring

/-- With `P` the identity and one read of each allele at each site, the unique
maximum-likelihood composition is `(1/2, 1/2)`. -/
example (w : Fin 2 → ℝ) (hw : w ∈ simplex 2)
    (hmax : IsMaxOn (likelihood 1 oneEach oneEach) (simplex 2) w) : w = centre := by
  have h := concaveOn_logLikelihood_and_mle 1 one_mem_Icc oneEach oneEach
  have hrank : ∀ u : Fin 2 → ℝ,
      (∀ i, 0 < oneEach i + oneEach i → ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u) i = 0) → u = 0 := by
    intro u hu
    funext j
    simpa using hu j (by fin_cases j <;> decide)
  have hcentre : centre ∈ effectiveDomain 1 oneEach oneEach := by
    refine ⟨centre_mem_simplex, fun i => ⟨fun _ => ?_, fun _ => ?_⟩⟩ <;>
      fin_cases i <;> norm_num [centre]
  obtain ⟨w₀, _, huniq⟩ := h.2.2.2.2.2.2.2.2.2.2.1 ⟨centre, hcentre⟩
    (h.2.2.2.2.2.2.2.2.2.2.2 hrank)
  -- Here the likelihood is symmetric, so the swap of the two variants maps maximizers to
  -- maximizers.
  have hswap : w ∘ Equiv.swap 0 1 ∈ simplex 2 ∧
      IsMaxOn (likelihood 1 oneEach oneEach) (simplex 2) (w ∘ Equiv.swap 0 1) := by
    have hw' : w ∘ Equiv.swap 0 1 ∈ simplex 2 := by
      refine ⟨fun j => hw.1 _, ?_⟩
      simpa [Fin.sum_univ_two, add_comm] using hw.2
    refine ⟨hw', isMaxOn_iff.2 fun x hx => ?_⟩
    have hx' : x ∘ Equiv.swap 0 1 ∈ simplex 2 := by
      refine ⟨fun j => hx.1 _, ?_⟩
      simpa [Fin.sum_univ_two, add_comm] using hx.2
    have hxx : (x ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = x := by
      funext j
      simp
    calc likelihood 1 oneEach oneEach x
        = likelihood 1 oneEach oneEach ((x ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1) := by rw [hxx]
      _ = likelihood 1 oneEach oneEach (x ∘ Equiv.swap 0 1) := likelihood_one_swap hx'
      _ ≤ likelihood 1 oneEach oneEach w := isMaxOn_iff.1 hmax _ hx'
      _ = likelihood 1 oneEach oneEach (w ∘ Equiv.swap 0 1) := (likelihood_one_swap hw).symm
  have hsym : w ∘ Equiv.swap 0 1 = w := (huniq _ hswap).trans (huniq _ ⟨hw, hmax⟩).symm
  have h01 : w 0 = w 1 := by simpa using congrFun hsym 1
  have hsum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw.2
  funext j
  fin_cases j <;> simp [centre] <;> linarith

/-! ### Concavity can fail outside the effective domain -/

/-- A signature matrix with entries `0` and `1`. -/
noncomputable def swapP : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- One alternate and one reference read at the first site, none at the second. -/
def firstSite : Fin 2 → ℕ := ![1, 0]

/-- With `P = !![0, 1; 1, 0]` and one read of each allele at the first site, the Lean values of
`ℓ` are `0` at both vertices of the simplex (where `log 0 = 0`) and `2 * log (1/2) < 0` at its
centre, so they are not concave on the simplex. -/
example : ¬ ConcaveOn ℝ (simplex 2) (logLikelihood swapP firstSite firstSite) := by
  intro hconc
  have hx : (![1, 0] : Fin 2 → ℝ) ∈ simplex 2 := by
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j <;> norm_num
    · simp [Fin.sum_univ_two]
  have hy : (![0, 1] : Fin 2 → ℝ) ∈ simplex 2 := by
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j <;> norm_num
    · simp [Fin.sum_univ_two]
  have h := hconc.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • (![1, 0] : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![0, 1] = ![1 / 2, 1 / 2] := by
    funext j
    fin_cases j <;> simp
  rw [hmid] at h
  simp [logLikelihood, Fin.sum_univ_two, swapP, firstSite, mulVec, dotProduct] at h
  norm_num at h
  have h1 : log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have h2 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  linarith

/-! ### Uniqueness can fail when the effective domain is empty -/

/-- A signature matrix of full column rank whose first row is `(1, 1)`. -/
noncomputable def degenerateP : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 0]

lemma degenerateP_mem_Icc : ∀ i j, degenerateP i j ∈ Icc (0 : ℝ) 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [degenerateP]

/-- `degenerateP` has full column rank. -/
example : ∀ u : Fin 2 → ℝ, degenerateP *ᵥ u = 0 → u = 0 := by
  intro u hu
  have h0 := congrFun hu 0
  have h1 := congrFun hu 1
  simp [degenerateP, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  funext j
  fin_cases j <;> simp <;> linarith

/-- Under `degenerateP` every variant carries the alternate allele at the first site, so a
reference read there has probability `0` whatever the composition; as `oneEach` has a reference
read there, the effective domain is empty. -/
lemma degenerate_effectiveDomain : effectiveDomain degenerateP oneEach oneEach = ∅ := by
  ext w
  simp only [mem_empty_iff_false, iff_false]
  intro hw
  have h := (hw.2 0).2 (by decide)
  have hsum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw.1.2
  simp [degenerateP, mulVec, dotProduct, Fin.sum_univ_two, hsum] at h

/-- Although `degenerateP` has full column rank and every count is positive, the likelihood
vanishes on the simplex, so both of its vertices maximize it: the maximum-likelihood composition
is not unique. -/
example :
    ¬ ∃! w, w ∈ simplex 2 ∧ IsMaxOn (likelihood degenerateP oneEach oneEach) (simplex 2) w := by
  have h := concaveOn_logLikelihood_and_mle degenerateP degenerateP_mem_Icc oneEach oneEach
  have hzero : ∀ w ∈ simplex 2, likelihood degenerateP oneEach oneEach w = 0 := fun w hw =>
    h.2.1 w hw (by rw [degenerate_effectiveDomain]; simp)
  have hmax : ∀ w ∈ simplex 2, IsMaxOn (likelihood degenerateP oneEach oneEach) (simplex 2) w :=
    fun w hw => isMaxOn_iff.2 fun x hx => by rw [hzero x hx, hzero w hw]
  have hy : (![0, 1] : Fin 2 → ℝ) ∈ simplex 2 := by
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j <;> norm_num
    · simp [Fin.sum_univ_two]
  rintro ⟨w, _, huniq⟩
  have h1 := huniq vertex ⟨vertex_mem_simplex, hmax _ vertex_mem_simplex⟩
  have h2 := huniq ![0, 1] ⟨hy, hmax _ hy⟩
  have := congrFun (h1.trans h2.symm) 0
  simp [vertex] at this

end PooledVariantCompositionTest
