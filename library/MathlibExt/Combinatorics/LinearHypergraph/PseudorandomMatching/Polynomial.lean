/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.KimVuConcentration
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic.Linarith

/-!
# Kim–Vu concentration for quadratic polynomials in coins indexed by a finite type

The nibble for the sparsified pseudorandom matching result (Corollary 4.3 of D. Y. Kang,
T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*,
Ann. of Math. 198 (2023), 537–618) bounds every quantity it tracks by linear and quadratic
polynomials in independent coins. This file restates the Kim–Vu inequality
(`MathlibExt.Probability.KimVuConcentration`, J. H. Kim and V. H. Vu, *Combinatorica* 20
(2000), Section 1.2 (not read; unverified)) for polynomials of degree at most `2` whose variables
are indexed by any finite type and whose terms carry their own indices, with the average effects
replaced by upper bounds.

## Main definitions

* `ipoly J s w ω`: the polynomial $\sum_{j \in J} w_j \prod_{i \in s_j} t_i(\omega)$.
* `ieffect p J s w A`: the expected partial derivative
  $\sum_{j \in J,\, A \subseteq s_j} w_j \prod_{i \in s_j \setminus A} p_i$.

## Main results

* `integral_ipoly`: the mean of `ipoly` is `ieffect p J s w ∅`.
* `kimVu_two`: the Kim–Vu tail bound for `ipoly` with terms of size at most `2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Finset
open MathlibExt.Probability.Combinatorics.RandomSubset
open MathlibExt.Probability.KimVuConcentrationWanted

namespace MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching

-- **Coin value.** `1` if the coin `i` of the outcome `ω` is `true`, and `0` otherwise.
def bitR {α : Type*} (ω : α → Bool) (i : α) : ℝ :=
  if ω i then 1 else 0

-- **Polynomial in coins.** Let $\alpha$ be a set of coins and $\omega$ an outcome, assigning true
-- or false to every coin; write $t_i(\omega) = 1$ if coin $i$ is true and $t_i(\omega) = 0$
-- otherwise. For a finite index set $J$ and, for each $j \in J$, a finite set $s_j$ of coins and a
-- real weight $w_j$, the polynomial takes the value $Y(\omega) = \sum_{j \in J} w_j \prod_{i \in
-- s_j} t_i(\omega)$.
noncomputable def ipoly {α ι : Type*} (J : Finset ι) (s : ι → Finset α) (w : ι → ℝ)
    (ω : α → Bool) : ℝ :=
  ∑ j ∈ J, w j * ∏ i ∈ s j, bitR ω i

-- **Expected partial derivative.** Let $p_i \in [0, 1]$ be probabilities of coins $i \in \alpha$,
-- let $J$ be a finite index set and, for $j \in J$, let $s_j$ be a finite set of coins and $w_j$ a
-- real weight, as for the polynomial in coins $Y = \sum_{j \in J} w_j \prod_{i \in s_j} t_i$. For a
-- finite set $A$ of coins,
-- $$E_A = \sum_{j \in J,\ A \subseteq s_j} w_j \prod_{i \in s_j \setminus A} p_i,$$
-- the expectation of the partial derivative of $Y$ with respect to the variables in $A$ when coin
-- $i$ shows $1$ with probability $p_i$, independently. For $A = \emptyset$ this is $\sum_{j \in J}
-- w_j \prod_{i \in s_j} p_i$, the mean of $Y$.
noncomputable def ieffect {α ι : Type*} [DecidableEq α] (p : α → I) (J : Finset ι)
    (s : ι → Finset α) (w : ι → ℝ) (A : Finset α) : ℝ :=
  ∑ j ∈ J with A ⊆ s j, w j * ∏ i ∈ s j \ A, (p i : ℝ)

variable {α : Type*}

theorem bitR_nonneg (ω : α → Bool) (i : α) : 0 ≤ bitR ω i := by
  unfold bitR
  split <;> norm_num

theorem prod_bitR_eq_indicator (S : Finset α) (ω : α → Bool) :
    (∏ i ∈ S, bitR ω i) = (containsEvent S).indicator 1 ω := by
  by_cases h : ω ∈ containsEvent S
  · rw [Set.indicator_of_mem h, Finset.prod_eq_one]
    · rfl
    · intro i hi
      simp [bitR, h i hi]
  · rw [Set.indicator_of_notMem h]
    simp only [containsEvent, Set.mem_ofPred_eq, not_forall] at h
    obtain ⟨i, hi, hω⟩ := h
    exact Finset.prod_eq_zero hi (by simp [bitR, hω])

theorem integral_prod_bitR [Fintype α] (p : α → I) (S : Finset α) :
    (∫ ω, ∏ i ∈ S, bitR ω i ∂(randomSubsetLaw p)) = ∏ i ∈ S, (p i : ℝ) := by
  simp_rw [prod_bitR_eq_indicator]
  rw [integral_indicator_one (measurableSet_containsEvent S),
    randomSubsetLaw_real_containsEvent]

theorem ieffect_nonneg [DecidableEq α] {ι : Type*} (p : α → I) (J : Finset ι)
    (s : ι → Finset α) (w : ι → ℝ) (hw : ∀ j ∈ J, 0 < w j) (A : Finset α) :
    0 ≤ ieffect p J s w A :=
  sum_nonneg fun j hj => mul_nonneg (hw j (mem_filter.1 hj).1).le
    (prod_nonneg fun i _ => (p i).2.1)

/-- **Mean of a polynomial in coins.** $E[\mathrm{ipoly}] = \mathrm{ieffect}(\emptyset)
= \sum_{j \in J} w_j \prod_{i \in s_j} p_i$. -/
private theorem integral_ipoly [Fintype α] [DecidableEq α] {ι : Type*} (p : α → I) (J : Finset ι)
    (s : ι → Finset α) (w : ι → ℝ) :
    ∫ ω, ipoly J s w ω ∂(randomSubsetLaw p) = ieffect p J s w ∅ := by
  unfold ipoly ieffect
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite,
    filter_true_of_mem fun j _ => empty_subset _]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_prod_bitR, sdiff_empty]

/-- **Kim–Vu inequality for quadratic polynomials in coins.** There is a constant $C > 0$ such that
the following holds. Let $\alpha$ be a finite set of coins, flipped independently, coin $i$ showing
$1$ with probability $p_i \in [0, 1]$ and $0$ otherwise; write $t_i$ for its value. Let $J$ be a
finite index set and, for $j \in J$, let $s_j \subseteq \alpha$ with $|s_j| \le 2$ and let
$w_j > 0$; put $Y = \sum_{j \in J} w_j \prod_{i \in s_j} t_i$ and $\mathbb E Y = \sum_{j \in J} w_j
\prod_{i \in s_j} p_i$. For a set $A$ of coins let $E_A = \sum_{j \in J,\ A \subseteq s_j} w_j
\prod_{i \in s_j \setminus A} p_i$ be the expected partial derivative of $Y$ with respect to $A$.
Let $B_0, B_1$ be real numbers with $B_1 \ge 0$, $\mathbb E Y \le B_0$ and $E_A \le B_1$ for every
nonempty $A \subseteq \alpha$. Then for every $\lambda > 1$
$$\mathbb P\bigl(|Y - \mathbb E Y| > 128 \sqrt{\max(B_0, B_1)\, B_1}\, \lambda^2\bigr) \le C
\exp(-\lambda + \log |\alpha|),$$
with the convention $\log 0 = 0$ when $\alpha$ is empty.

This form is derived here from the Kim–Vu inequality for polynomials of degree $k = 2$, using
$8^2 \sqrt{2!} \le 128$ and the upper bounds $B_0, B_1$ in place of the largest expected partial
derivatives.

Source: [J. H. Kim and V. H. Vu, *Concentration of multivariate polynomials and its applications*
(Section 1.2, Main Theorem)][kim2000concentration] (not read; unverified). -/
theorem kimVu_two :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (p : α → I) (ι : Type)
      (J : Finset ι) (s : ι → Finset α) (w : ι → ℝ), (∀ j ∈ J, 0 < w j) →
      (∀ j ∈ J, (s j).card ≤ 2) → ∀ B₀ B₁ : ℝ, 0 ≤ B₁ → ieffect p J s w ∅ ≤ B₀ →
      (∀ A : Finset α, A.Nonempty → ieffect p J s w A ≤ B₁) → ∀ lam : ℝ, 1 < lam →
        (randomSubsetLaw p).real {ω | 128 * Real.sqrt (max B₀ B₁ * B₁) * lam ^ 2 <
            |ipoly J s w ω - ieffect p J s w ∅|} ≤
          C * Real.exp (-lam + Real.log (Fintype.card α)) := by
  obtain ⟨C, hC, hKV⟩ := kim_vu_concentration 2
  refine ⟨C, hC, ?_⟩
  intro α _ _ p ι J s w hw hs B₀ B₁ hB₁ hB₀ hB₁' lam hlam
  classical
  set n := Fintype.card α
  set f : Fin n ≃ α := (Fintype.equivFin α).symm with hf
  set g : α ↪ Fin n := f.symm.toEmbedding with hg
  set p' : Fin n → I := fun i => p (f i) with hp'
  set sJ : ι → Finset (Fin n) := fun j => (s j).map g with hsJ
  set E' : Finset (Finset (Fin n)) := J.image sJ with hE'
  set w' : Finset (Fin n) → ℝ := fun B => ∑ j ∈ J with sJ j = B, w j with hw'
  have hfg : ∀ a, f (g a) = a := fun a => f.apply_symm_apply a
  -- the truncated polynomials of the grouped weights are the indexed sums
  have htp : ∀ (A' : Finset (Fin n)) (ω' : Fin n → Bool), truncatedPoly E' w' A' ω' =
      ∑ j ∈ J with A' ⊆ sJ j, w j * ∏ i ∈ sJ j \ A', (if ω' i then (1 : ℝ) else 0) := by
    intro A' ω'
    unfold truncatedPoly
    rw [sum_filter, sum_filter,
      ← sum_fiberwise_of_maps_to (g := sJ) (t := E') (fun j hj => mem_image_of_mem sJ hj)]
    refine sum_congr rfl fun B _ => ?_
    split_ifs with hB
    · rw [hw', sum_mul]
      refine sum_congr rfl fun j hj => ?_
      rw [(mem_filter.1 hj).2]
      simp only [hB, ↓reduceIte]
    · refine (sum_eq_zero fun j hj => ?_).symm
      rw [(mem_filter.1 hj).2]
      simp only [hB, ↓reduceIte]
  -- their means are the expected partial derivatives
  have hint : ∀ A : Finset α,
      ∫ ω', truncatedPoly E' w' (A.map g) ω' ∂(randomSubsetLaw p') = ieffect p J s w A := by
    intro A
    simp_rw [htp]
    rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
    unfold ieffect
    have hsub : ∀ j, (A.map g ⊆ sJ j ↔ A ⊆ s j) := fun j => map_subset_map
    simp_rw [hsub]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    congr 1
    have h1 := integral_prod_bitR p' (sJ j \ A.map g)
    simp only [bitR] at h1
    rw [h1, hsJ, ← map_sdiff, prod_map]
    simp [hp', hfg]
  have hint0 : ∫ ω', truncatedPoly E' w' ∅ ω' ∂(randomSubsetLaw p') = ieffect p J s w ∅ := by
    simpa using hint ∅
  have hA' : ∀ A' : Finset (Fin n), A' = (A'.map f.toEmbedding).map g := by
    intro A'
    rw [map_map]
    ext i
    simp [hg]
  have hint' : ∀ A' : Finset (Fin n), ∫ ω', truncatedPoly E' w' A' ω' ∂(randomSubsetLaw p') =
      ieffect p J s w (A'.map f.toEmbedding) := fun A' => by
    conv_lhs => rw [hA' A']
    exact hint _
  -- the hypotheses of the Kim–Vu theorem
  have hwpos : ∀ B ∈ E', 0 < w' B := by
    intro B hB
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hB
    exact sum_pos (fun i hi => hw i (mem_filter.1 hi).1) ⟨j, mem_filter.2 ⟨hj, rfl⟩⟩
  have hcard : ∀ B ∈ E', B.card ≤ 2 := by
    intro B hB
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hB
    rw [hsJ, card_map]
    exact hs j hj
  have hK := hKV n p' E' w' hwpos hcard lam hlam
  -- comparison of the thresholds
  have hB₀0 : 0 ≤ B₀ := (ieffect_nonneg p J s w hw ∅).trans hB₀
  have hE0 : maxAverageEffect p' E' w' 0 ≤ B₀ := by
    refine Real.iSup_le (fun A => ?_) hB₀0
    rw [hint']
    have : A.1.map f.toEmbedding = ∅ := by
      rw [map_eq_empty]
      exact card_eq_zero.1 A.2
    rw [this]
    exact hB₀
  have hEj : ∀ j : Fin n, maxAverageEffect p' E' w' (j + 1) ≤ B₁ := by
    intro j
    refine Real.iSup_le (fun A => ?_) hB₁
    rw [hint']
    refine hB₁' _ ?_
    rw [map_nonempty]
    exact card_pos.1 (by rw [A.2]; omega)
  have hEj0 : ∀ j : Fin n, 0 ≤ maxAverageEffect p' E' w' (j + 1) := by
    intro j
    refine Real.iSup_nonneg fun A => ?_
    rw [hint']
    exact ieffect_nonneg p J s w hw _
  have hS1 : (⨆ j : Fin n, maxAverageEffect p' E' w' (j + 1)) ≤ B₁ := Real.iSup_le hEj hB₁
  have hS10 : 0 ≤ ⨆ j : Fin n, maxAverageEffect p' E' w' (j + 1) := Real.iSup_nonneg hEj0
  have hprod : max (maxAverageEffect p' E' w' 0) (⨆ j : Fin n, maxAverageEffect p' E' w' (j + 1)) *
      (⨆ j : Fin n, maxAverageEffect p' E' w' (j + 1)) ≤ max B₀ B₁ * B₁ :=
    mul_le_mul (max_le_max hE0 hS1) hS1 hS10 (hB₁.trans (le_max_right _ _))
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hthr : (8 : ℝ) ^ 2 * Real.sqrt ((Nat.factorial 2 : ℕ) : ℝ) *
      Real.sqrt (max (maxAverageEffect p' E' w' 0)
        (⨆ j : Fin n, maxAverageEffect p' E' w' (j + 1)) *
        (⨆ j : Fin n, maxAverageEffect p' E' w' (j + 1))) * lam ^ 2 ≤
      128 * Real.sqrt (max B₀ B₁ * B₁) * lam ^ 2 := by
    have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfac]
    have h1 := Real.sqrt_le_sqrt hprod
    have h2 := Real.sqrt_nonneg (max (maxAverageEffect p' E' w' 0)
        (⨆ j : Fin n, maxAverageEffect p' E' w' (j + 1)) *
        (⨆ j : Fin n, maxAverageEffect p' E' w' (j + 1)))
    have h3 : 0 ≤ lam ^ 2 := sq_nonneg lam
    have h4 := Real.sqrt_nonneg 2
    have h5 : (8 : ℝ) ^ 2 * Real.sqrt 2 ≤ 128 := by nlinarith
    have h6 := Real.sqrt_nonneg (max B₀ B₁ * B₁)
    calc (8 : ℝ) ^ 2 * Real.sqrt 2 * Real.sqrt (max (maxAverageEffect p' E' w' 0)
          (⨆ j : Fin n, maxAverageEffect p' E' w' (j + 1)) *
          (⨆ j : Fin n, maxAverageEffect p' E' w' (j + 1))) * lam ^ 2
        ≤ 128 * Real.sqrt (max (maxAverageEffect p' E' w' 0)
          (⨆ j : Fin n, maxAverageEffect p' E' w' (j + 1)) *
          (⨆ j : Fin n, maxAverageEffect p' E' w' (j + 1))) * lam ^ 2 := by
          gcongr
      _ ≤ 128 * Real.sqrt (max B₀ B₁ * B₁) * lam ^ 2 := by gcongr
  -- transport of the coin law along the reindexing
  let T := MeasurableEquiv.piCongrLeft (fun _ : α => Bool) f
  have hmp : MeasurePreserving T (randomSubsetLaw p') (randomSubsetLaw p) :=
    measurePreserving_piCongrLeft (fun a => bernoulliMeasure true false (p a)) f
  have hT : ∀ (ω' : Fin n → Bool) (a : α), T ω' a = ω' (g a) := by
    intro ω' a
    conv_lhs => rw [← hfg a]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : α => Bool) f ω' (g a)
  have hpoly : ∀ ω' : Fin n → Bool, ipoly J s w (T ω') = truncatedPoly E' w' ∅ ω' := by
    intro ω'
    rw [htp, filter_true_of_mem fun j _ => empty_subset _]
    unfold ipoly
    refine sum_congr rfl fun j _ => ?_
    rw [sdiff_empty, hsJ, prod_map]
    simp only [bitR, hT]
  rw [← hmp.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]
  refine (measureReal_mono (fun ω' hω' => ?_) (measure_ne_top _ _)).trans
    (hK.trans (le_of_eq ?_))
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω' ⊢
    rw [hpoly, ← hint0] at hω'
    exact lt_of_le_of_lt hthr hω'
  · congr 2
    push_cast
    ring

end MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching
