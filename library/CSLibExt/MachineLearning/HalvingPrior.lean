/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Halving
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The halving algorithm with a prior

Online learning of a finite concept class `C : Finset (X → Bool)` in the realizable case, with
real weights `π c` on the concepts, a prior. On a new point the algorithm predicts the label whose
concepts in the version space carry more than half of the prior mass of the version space; a tie
is predicted `false`. A wrong prediction leaves at most half of the prior mass of the version
space, so on any sequence labeled by a concept `c` of `C` with nonnegative weights on `C`, the
number `M` of mistakes satisfies `2 ^ M * π c ≤ ∑ c' ∈ C, π c'`. For a prior of total mass `1`
and `π c > 0`, `M ≤ log₂ (1 / π c)`. With the unit weights this is the halving algorithm and its
bound `2 ^ M ≤ |C|`.

## Main statements

* `Cslib.MachineLearning.Halving.priorHalvingMistakes`: the number of mistakes.
* `Cslib.MachineLearning.Halving.two_pow_priorHalvingMistakes_mul_le`: the mistake bound.
-/

@[expose] public section

namespace Cslib.MachineLearning.Halving

open Finset

variable {X : Type*}

/-- **Mistakes of the halving algorithm with a prior.** Let $C$ be a finite class of concepts
$c : X \to \{\mathrm{false}, \mathrm{true}\}$ and let $\pi$ assign a real weight $\pi(c)$ to every
concept $c$. Starting from a labelled history, process the remaining labelled examples $(x, b)$ in
order. Let $V$ be the version space, the set of concepts of $C$ that agree with every label of the
history. The algorithm predicts true on $x$ exactly when
$2 \sum_{c \in V,\, c(x) = \mathrm{true}} \pi(c) > \sum_{c \in V} \pi(c)$, and false otherwise, in
particular on a tie. Count one whenever this prediction differs from $b$, then append $(x, b)$ to
the history. An empty remaining sequence contributes zero. -/
noncomputable def priorHalvingMistakes (π : (X → Bool) → ℝ) (C : Finset (X → Bool)) :
    List (X × Bool) → List (X × Bool) → ℕ
  | _, [] => 0
  | seen, (x, b) :: rest =>
      (if (!decide (2 * ∑ c ∈ (versionSpace C seen).filter (fun c => c x = true), π c ≤
          ∑ c ∈ versionSpace C seen, π c)) = b then 0 else 1) +
        priorHalvingMistakes π C (seen ++ [(x, b)]) rest

-- A wrong prediction leaves at most half of the prior mass of the version space.
private theorem two_mul_mass_snoc_le_of_mistake (π : (X → Bool) → ℝ) (C : Finset (X → Bool))
    (S : List (X × Bool)) (x : X) (b : Bool)
    (hmistake : (!decide (2 * ∑ c ∈ (versionSpace C S).filter (fun c => c x = true), π c ≤
      ∑ c ∈ versionSpace C S, π c)) ≠ b) :
    2 * ∑ c ∈ versionSpace C (S ++ [(x, b)]), π c ≤ ∑ c ∈ versionSpace C S, π c := by
  rw [versionSpace_append_singleton]
  set V := versionSpace C S
  have hpart : ∑ c ∈ V.filter (fun c => c x = true), π c +
      ∑ c ∈ V.filter (fun c => c x = false), π c = ∑ c ∈ V, π c := by
    rw [← Finset.sum_filter_add_sum_filter_not V (fun c => c x = true)]
    congr 1
  cases b
  · by_cases hle : 2 * ∑ c ∈ V.filter (fun c => c x = true), π c ≤ ∑ c ∈ V, π c
    · simp [hle] at hmistake
    · linarith [not_le.1 hle]
  · by_cases hle : 2 * ∑ c ∈ V.filter (fun c => c x = true), π c ≤ ∑ c ∈ V, π c
    · exact hle
    · simp [hle] at hmistake

-- With nonnegative weights on `C`, the prior mass of the version space does not increase.
private theorem mass_snoc_le (π : (X → Bool) → ℝ) (C : Finset (X → Bool))
    (hπ : ∀ c ∈ C, 0 ≤ π c) (S : List (X × Bool)) (x : X) (b : Bool) :
    ∑ c ∈ versionSpace C (S ++ [(x, b)]), π c ≤ ∑ c ∈ versionSpace C S, π c := by
  rw [versionSpace_append_singleton]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c hc _ => ?_
  exact hπ c (Finset.mem_filter.1 hc).1

-- Over the remaining examples, each mistake halves the prior mass of the version space.
private theorem priorHalving_aux (π : (X → Bool) → ℝ) (C : Finset (X → Bool))
    (hπ : ∀ c ∈ C, 0 ≤ π c) (seen rest : List (X × Bool)) :
    (2 : ℝ) ^ priorHalvingMistakes π C seen rest * ∑ c ∈ versionSpace C (seen ++ rest), π c ≤
      ∑ c ∈ versionSpace C seen, π c := by
  induction rest generalizing seen with
  | nil => simp [priorHalvingMistakes]
  | cons hd tl ih =>
      obtain ⟨x, b⟩ := hd
      have happ : seen ++ (x, b) :: tl = (seen ++ [(x, b)]) ++ tl := by simp
      have ih' := ih (seen ++ [(x, b)])
      rw [happ]
      simp only [priorHalvingMistakes]
      split_ifs with hcorr
      · rw [zero_add]
        exact ih'.trans (mass_snoc_le π C hπ seen x b)
      · rw [pow_add, pow_one]
        have hhalve := two_mul_mass_snoc_le_of_mistake π C seen x b hcorr
        calc (2 : ℝ) * 2 ^ priorHalvingMistakes π C (seen ++ [(x, b)]) tl *
              ∑ c ∈ versionSpace C ((seen ++ [(x, b)]) ++ tl), π c
            = 2 * ((2 : ℝ) ^ priorHalvingMistakes π C (seen ++ [(x, b)]) tl *
              ∑ c ∈ versionSpace C ((seen ++ [(x, b)]) ++ tl), π c) := by ring
          _ ≤ 2 * ∑ c ∈ versionSpace C (seen ++ [(x, b)]), π c := by linarith
          _ ≤ ∑ c ∈ versionSpace C seen, π c := hhalve

/-- **Mistake bound of the halving algorithm with a prior.** Let $C$ be a finite class of
concepts $c : X \to \{\mathrm{false}, \mathrm{true}\}$, and let $\pi$ assign a real weight
$\pi(c) \ge 0$ to every concept $c \in C$. Let $S$ be a finite sequence of labelled examples
$(x, b)$, and let $c^\ast \in C$ label every example of $S$ correctly: $c^\ast(x) = b$. Run the
halving algorithm with prior $\pi$ on $S$ from the empty history: on each example $(x, b)$, with
$V$ the set of concepts of $C$ that agree with the examples before it, predict true exactly when
$2 \sum_{c \in V,\, c(x) = \mathrm{true}} \pi(c) > \sum_{c \in V} \pi(c)$, and false otherwise.
Let $M$ be the number of examples on which the prediction differs from the label. Then:

1. $2^M \pi(c^\ast) \le \sum_{c \in C} \pi(c)$;
2. if $\sum_{c \in C} \pi(c) = 1$ and $\pi(c^\ast) > 0$, then $M \le \log_2 (1 / \pi(c^\ast))$.

Source: derived here. Background: N. Littlestone and M. K. Warmuth, *The Weighted Majority
Algorithm*, Information and Computation 108, 1994 (not read; unverified). -/
theorem two_pow_priorHalvingMistakes_mul_le (π : (X → Bool) → ℝ) (C : Finset (X → Bool))
    (hπ : ∀ c ∈ C, 0 ≤ π c) (S : List (X × Bool)) {c₀ : X → Bool} (hc₀ : c₀ ∈ C)
    (hcon : ∀ e ∈ S, c₀ e.1 = e.2) :
    (2 : ℝ) ^ priorHalvingMistakes π C [] S * π c₀ ≤ ∑ c ∈ C, π c ∧
      (∑ c ∈ C, π c = 1 → 0 < π c₀ →
        (priorHalvingMistakes π C [] S : ℝ) ≤ Real.logb 2 (1 / π c₀)) := by
  have hnil : versionSpace C [] = C := by
    ext c
    simp [versionSpace]
  have hmem : c₀ ∈ versionSpace C S := by
    simp only [versionSpace, Finset.mem_filter, List.all_eq_true]
    exact ⟨hc₀, fun e he => by simp [hcon e he]⟩
  have hmain := priorHalving_aux π C hπ [] S
  rw [List.nil_append, hnil] at hmain
  have hsingle : π c₀ ≤ ∑ c ∈ versionSpace C S, π c :=
    Finset.single_le_sum (fun c hc => hπ c (Finset.mem_filter.1 hc).1) hmem
  have h1 : (2 : ℝ) ^ priorHalvingMistakes π C [] S * π c₀ ≤ ∑ c ∈ C, π c :=
    (mul_le_mul_of_nonneg_left hsingle (by positivity)).trans hmain
  refine ⟨h1, fun hsum hpos => ?_⟩
  rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_natCast,
    le_div_iff₀ hpos]
  linarith

-- With the unit weights, the algorithm is the halving algorithm.
theorem priorHalvingMistakes_one (C : Finset (X → Bool)) (seen rest : List (X × Bool)) :
    priorHalvingMistakes (fun _ => 1) C seen rest = halvingMistakes C seen rest := by
  induction rest generalizing seen with
  | nil => simp [priorHalvingMistakes, halvingMistakes]
  | cons hd tl ih =>
      obtain ⟨x, b⟩ := hd
      simp only [priorHalvingMistakes, halvingMistakes, ih]
      congr 2
      simp only [halvingPredict, countTrue, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      exact decide_eq_decide.2 (by norm_cast)

end Cslib.MachineLearning.Halving
