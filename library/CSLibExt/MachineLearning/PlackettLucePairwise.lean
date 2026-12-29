/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BradleyTerryPlackettLuce

/-!
# Pairwise marginals of the Plackett–Luce model

Let `X` be a type of prompts, `Y` a type of responses and `r : X × Y → ℝ` a reward. For a prompt
`x` and responses `y : Fin K → Y`, the Plackett–Luce model (`plackettLuce`) gives each ranking
`τ : Equiv.Perm (Fin K)`, which ranks `y (τ 0)` first, a weight; these weights form a probability
distribution on the rankings (`sum_plackettLuce`). This file proves that the probability that the
response at index `i` is ranked above the response at index `j ≠ i`, the total weight of the
rankings `τ` with `τ.symm i < τ.symm j`, is the Bradley–Terry preference
`bradleyTerry r x (y i) (y j)` of `y i` over `y j`, whatever the other responses are.

## Main results

* `sum_plackettLuce_ranked_before_eq_bradleyTerry`: the pairwise marginals of the Plackett–Luce
  model are Bradley–Terry preferences.

## Implementation notes

The proof is by induction on `K`. A ranking of `K + 1` responses is split, as in
`sum_plackettLuce`, into the response ranked first, chosen with probability proportional to
`exp (r (x, y p))`, and a ranking of the remaining responses (`Equiv.Perm.decomposeFin`). If the
first response is `y i` the event holds, if it is `y j` it fails, and otherwise the induction
hypothesis applies to the remaining responses, among which `y i` and `y j` still appear.

## References

* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Appendix A.3 of the
  supplementary material (not read; unverified).
* R. L. Plackett, 1975 (not read; unverified).
* R. D. Luce, 1959 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning

open Real Finset
open scoped BigOperators

variable {X Y : Type*}

/-- **A Plackett–Luce ranking splits at its first response.** Let $X$ be a type of prompts, $Y$ a
type of responses and $r : X \times Y \to \mathbb{R}$ a reward. Let $x$ be a prompt,
$y_0, \dots, y_K$ responses, $p$ an index in $\{0, \dots, K\}$, $s$ the transposition of $0$ and
$p$, and $e$ a ranking of the $K$ other responses, listed as $y_{s(1)}, \dots, y_{s(K)}$. The
ranking of all the responses that puts $y_p$ first and then follows $e$ has the Plackett–Luce weight

$$\frac{e^{r(x, y_p)}}{\sum_{j=0}^{K} e^{r(x, y_j)}} \,
  p_r(e \mid y_{s(1)}, \dots, y_{s(K)}, x),$$

the probability of choosing index $p$ first times the weight of $e$. Rankings distinguish indices
even when their responses coincide.

Source: derived here. -/
theorem plackettLuce_decomposeFin_symm (r : X × Y → ℝ) (x : X) {K : ℕ}
    (y : Fin (K + 1) → Y) (p : Fin (K + 1)) (e : Equiv.Perm (Fin K)) :
    plackettLuce r x y (Equiv.Perm.decomposeFin.symm (p, e)) =
      exp (r (x, y p)) / (∑ j, exp (r (x, y j))) *
        plackettLuce r x (fun m => y (Equiv.swap 0 p m.succ)) e := by
  have h0 : Ici (0 : Fin (K + 1)) = univ := by
    ext j
    simp
  rw [plackettLuce, Fin.prod_univ_succ, plackettLuce, Equiv.Perm.decomposeFin_symm_apply_zero,
    h0, Equiv.sum_comp (Equiv.Perm.decomposeFin.symm (p, e)) fun j => exp (r (x, y j))]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  rw [← Fin.map_succEmb_Ici, sum_map]
  simp only [Fin.coe_succEmb, Equiv.Perm.decomposeFin_symm_apply_succ]

/-- **The pairwise marginals of the Plackett–Luce model are Bradley–Terry preferences.** Let $X$
be a type of prompts, $Y$ a type of responses and $r : X \times Y \to \mathbb{R}$ a reward. Let $x$
be a prompt, $y_0, \dots, y_{K-1}$ responses and $i \ne j$ two indices in $\{0, \dots, K-1\}$. The
Plackett–Luce model gives a ranking, a permutation $\tau$ of $\{0, \dots, K-1\}$ that ranks
$y_{\tau(0)}$ first, the probability

$$p_r(\tau \mid y_0, \dots, y_{K-1}, x) = \prod_{k=0}^{K-1}
  \frac{e^{r(x, y_{\tau(k)})}}{\sum_{m=k}^{K-1} e^{r(x, y_{\tau(m)})}}.$$

The response $y_i$ is ranked above $y_j$ by $\tau$ when $\tau^{-1}(i) < \tau^{-1}(j)$. Then the
probability that $y_i$ is ranked above $y_j$ is the Bradley–Terry preference of $y_i$ over $y_j$:

$$\sum_{\tau \,:\, \tau^{-1}(i) < \tau^{-1}(j)} p_r(\tau \mid y_0, \dots, y_{K-1}, x)
  = \frac{e^{r(x, y_i)}}{e^{r(x, y_i)} + e^{r(x, y_j)}}.$$

Source: derived here, except for two responses: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning,
S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward
Model*, NeurIPS 2023, Appendix A.3 of the supplementary material, the remark after equation (18)
(not read; unverified). Background for the Plackett–Luce model: R. L. Plackett, 1975 (not read;
unverified); R. D. Luce, 1959 (not read; unverified). -/
theorem sum_plackettLuce_ranked_before_eq_bradleyTerry (r : X × Y → ℝ) (x : X) {K : ℕ}
    (y : Fin K → Y) {i j : Fin K} (hij : i ≠ j) :
    ∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin K) => τ.symm i < τ.symm j),
      plackettLuce r x y τ = bradleyTerry r x (y i) (y j) := by
  induction K with
  | zero => exact i.elim0
  | succ K ih =>
    set S := ∑ k, exp (r (x, y k)) with hS
    have hSpos : 0 < S := sum_pos (fun _ _ => exp_pos _) univ_nonempty
    set b := bradleyTerry r x (y i) (y j) with hb
    set c : Fin (K + 1) → ℝ := fun p => if p = i then 1 else if p = j then 0 else b with hc
    -- The rankings with `y p` first contribute the probability of `p` first times `c p`.
    have hp : ∀ p : Fin (K + 1), (∑ e : Equiv.Perm (Fin K),
        if (Equiv.Perm.decomposeFin.symm (p, e)).symm i <
          (Equiv.Perm.decomposeFin.symm (p, e)).symm j
        then plackettLuce r x y (Equiv.Perm.decomposeFin.symm (p, e)) else 0) =
        exp (r (x, y p)) / S * c p := by
      intro p
      simp only [plackettLuce_decomposeFin_symm, ← hS]
      by_cases hpi : p = i
      · subst hpi
        have hcond : ∀ e : Equiv.Perm (Fin K), (Equiv.Perm.decomposeFin.symm (p, e)).symm p <
            (Equiv.Perm.decomposeFin.symm (p, e)).symm j := fun e => by
          have h0 : (Equiv.Perm.decomposeFin.symm (p, e)).symm p = 0 := by
            rw [Equiv.symm_apply_eq, Equiv.Perm.decomposeFin_symm_apply_zero]
          have h1 : (Equiv.Perm.decomposeFin.symm (p, e)).symm j ≠ 0 := fun h => by
            rw [Equiv.symm_apply_eq, Equiv.Perm.decomposeFin_symm_apply_zero] at h
            exact hij h.symm
          rw [h0]
          exact Fin.pos_iff_ne_zero.2 h1
        simp only [hcond, ↓reduceIte, ← mul_sum, sum_plackettLuce, hc, mul_one]
      · by_cases hpj : p = j
        · subst hpj
          have hcond : ∀ e : Equiv.Perm (Fin K), ¬ (Equiv.Perm.decomposeFin.symm (p, e)).symm i <
              (Equiv.Perm.decomposeFin.symm (p, e)).symm p := fun e => by
            have h0 : (Equiv.Perm.decomposeFin.symm (p, e)).symm p = 0 := by
              rw [Equiv.symm_apply_eq, Equiv.Perm.decomposeFin_symm_apply_zero]
            rw [h0]
            exact Fin.not_lt_zero _
          simp only [hcond, ↓reduceIte, sum_const_zero, hc, Ne.symm hij, mul_zero]
        · -- The responses `y i` and `y j` are among the remaining ones.
          have hne : ∀ {k : Fin (K + 1)}, p ≠ k → Equiv.swap 0 p k ≠ 0 := fun hk h =>
            hk ((Equiv.swap_apply_eq_iff.1 h).trans (Equiv.swap_apply_left 0 p)).symm
          set i' := (Equiv.swap 0 p i).pred (hne hpi) with hi'
          set j' := (Equiv.swap 0 p j).pred (hne hpj) with hj'
          have hsi : i'.succ = Equiv.swap 0 p i := Fin.succ_pred _ _
          have hsj : j'.succ = Equiv.swap 0 p j := Fin.succ_pred _ _
          have hij' : i' ≠ j' := fun h => hij <| (Equiv.swap 0 p).injective <| by
            rw [← hsi, ← hsj, h]
          have hτ : ∀ (e : Equiv.Perm (Fin K)) (k : Fin (K + 1)) (k' : Fin K),
              k'.succ = Equiv.swap 0 p k →
                (Equiv.Perm.decomposeFin.symm (p, e)).symm k = (e.symm k').succ :=
            fun e k k' hk => by
              rw [Equiv.symm_apply_eq, Equiv.Perm.decomposeFin_symm_apply_succ,
                Equiv.apply_symm_apply, hk, Equiv.swap_apply_self]
          simp only [hτ _ i i' hsi, hτ _ j j' hsj, Fin.succ_lt_succ_iff]
          rw [← sum_filter, ← mul_sum, ih (fun m => y (Equiv.swap 0 p m.succ)) hij', hsi, hsj,
            Equiv.swap_apply_self, Equiv.swap_apply_self, hc]
          simp only [hpi, hpj, ↓reduceIte, hb]
    rw [sum_filter, ← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
    simp only [hp]
    -- Only `i` and `j` have `c p ≠ b`, and their deviations cancel.
    have hdev : ∑ p, exp (r (x, y p)) * (c p - b) = 0 := by
      rw [Fintype.sum_eq_add i j hij fun p hp' => by simp [hc, hp'.1, hp'.2]]
      simp only [hc, ↓reduceIte, Ne.symm hij, hb, bradleyTerry]
      have hpos : 0 < exp (r (x, y i)) + exp (r (x, y j)) := by positivity
      field_simp
      ring
    have hsum : ∑ p, exp (r (x, y p)) * c p = b * S := by
      have h2 : ∑ p, exp (r (x, y p)) * c p =
          ∑ p, exp (r (x, y p)) * b + ∑ p, exp (r (x, y p)) * (c p - b) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun p _ => by ring
      rw [h2, hdev, add_zero, ← sum_mul, mul_comm]
    simp only [div_mul_eq_mul_div]
    rw [← sum_div, hsum, mul_div_cancel_right₀ _ hSpos.ne']

end Cslib.MachineLearning
