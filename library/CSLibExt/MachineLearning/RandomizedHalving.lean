/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineClassification
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Randomized halving: expected mistakes at most `log |C|`

Online learning of a finite concept class `C : Finset (X → Bool)` in the realizable case, as in
`CSLibExt.MachineLearning.Halving`. The randomized halving algorithm outputs, on a new point `x`,
the fraction `p = countTrue C S x / |versionSpace C S|` of the version space that predicts `true`
on `x`, and predicts `true` with probability `p` (`randomizedHalvingPredict`). On any sequence
labelled by a concept of `C`, its expected number of mistakes, in the sense of
`OnlineClassification.expectedMistakes`, is at most the natural logarithm `log |C|`
(`expectedMistakes_randomizedHalvingPredict_le_log`). The deterministic halving algorithm makes at
most `log₂ |C| = log |C| / log 2 ≈ 1.44 log |C|` mistakes (`halving_mistakes_bound`).

## Proof

In a round with version space `V` and next version space `V' ⊆ V` (the concepts agreeing with the
label, `versionSpace_append_singleton`), the error probability is `1 - |V'| / |V|`. The target
stays in `V'`, so the ratio is positive, and `1 - r ≤ log (1 / r)` (`Real.log_le_sub_one_of_pos`)
bounds the round by `log |V| - log |V'|`. The sum telescopes to `log |C| - log |V_end| ≤ log |C|`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Halving

open Finset unitInterval

variable {X : Type*}

/-- **Randomized halving prediction.** Given a finite concept class $C$ and labelled examples
$S$, let $V$ be the version space, the set of concepts of $C$ that agree with every label of $S$.
On a point $x$ the randomized halving algorithm outputs the fraction
$\lvert\{c \in V : c(x) = \mathrm{true}\}\rvert / \lvert V \rvert \in [0, 1]$ of the version space
that predicts true on $x$, and predicts true with this probability. When $V$ is empty the output
is $0$. -/
noncomputable def randomizedHalvingPredict (C : Finset (X → Bool)) (S : List (X × Bool))
    (x : X) : I :=
  ⟨(countTrue C S x : ℝ) / (versionSpace C S).card,
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)⟩

/-- **Expected mistakes when a first example is added.** Let a randomized learner $A$ output, from
the list of the earlier examples and a new input, a number in $[0, 1]$, the probability of
predicting true. On the examples $(x_1, y_1), \dots, (x_T, y_T)$ with $T \ge 1$ its expected number
of mistakes is $|A(\emptyset, x_1) - y_1|$, with the label $y_1$ read as $0$ or $1$, plus the
expected number of mistakes, on the other examples, of the learner that starts from the first
example: after the examples $s$ it outputs what $A$ outputs after $(x_1, y_1)$ followed by $s$.

Source: derived here, by splitting off the first term of the sum. -/
theorem expectedMistakes_cons (A : List (X × Bool) → X → I) (e : X × Bool)
    (S : List (X × Bool)) :
    OnlineClassification.expectedMistakes A (e :: S) =
      |(A [] e.1 : ℝ) - e.2.toNat| +
        OnlineClassification.expectedMistakes (fun s => A (e :: s)) S := by
  unfold OnlineClassification.expectedMistakes
  exact Fin.sum_univ_succ (fun t : Fin (S.length + 1) =>
    |(A ((e :: S).take t) (e :: S)[t].1 : ℝ) - ((e :: S)[t].2.toNat : ℝ)|)

-- One round costs at most `log |V| - log |V'|` when the next version space `V'` is nonempty.
private theorem abs_sub_le_log_sub_log (C : Finset (X → Bool)) (s : List (X × Bool)) (x : X)
    (y : Bool) (hne : (versionSpace C (s ++ [(x, y)])).Nonempty) :
    |(randomizedHalvingPredict C s x : ℝ) - y.toNat| ≤
      Real.log (versionSpace C s).card - Real.log (versionSpace C (s ++ [(x, y)])).card := by
  set V := versionSpace C s with hV
  set V' := versionSpace C (s ++ [(x, y)]) with hV'
  have hsub : V' ⊆ V := by
    rw [hV', versionSpace_append_singleton]
    exact Finset.filter_subset _ _
  have hm : (0 : ℝ) < V'.card := by exact_mod_cast hne.card_pos
  have hn : (0 : ℝ) < V.card := by exact_mod_cast (hne.mono hsub).card_pos
  have hmn : (V'.card : ℝ) ≤ V.card := by exact_mod_cast Finset.card_le_card hsub
  -- The error probability is `1 - |V'| / |V|`.
  have herr : |(randomizedHalvingPredict C s x : ℝ) - y.toNat| = 1 - (V'.card : ℝ) / V.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := V) (fun c => c x = true)
    have hfalse : V.filter (fun c => ¬c x = true) = V.filter (fun c => c x = false) := by
      congr 1
      funext c
      simp
    rw [hfalse] at hsplit
    have hct : (countTrue C s x : ℝ) = (V.filter fun c => c x = true).card := rfl
    change |(countTrue C s x : ℝ) / V.card - y.toNat| = _
    rw [hct, hV', versionSpace_append_singleton, ← hV]
    cases y
    · have hc : ((V.filter fun c => c x = true).card : ℝ) =
          V.card - (V.filter fun c => c x = false).card := by
        rw [← hsplit]; push_cast; ring
      rw [hc, Bool.toNat_false, Nat.cast_zero, sub_zero, sub_div, div_self hn.ne']
      refine abs_of_nonneg (sub_nonneg.2 ?_)
      rw [div_le_one hn]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    · rw [Bool.toNat_true, Nat.cast_one, abs_sub_comm]
      refine abs_of_nonneg (sub_nonneg.2 ?_)
      rw [div_le_one hn]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  rw [herr]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hm hn)
  rw [Real.log_div hm.ne' hn.ne'] at hlog
  linarith

-- Over the remaining examples, the expected mistakes telescope to `log |V| - log |V_end|`.
private theorem expectedMistakes_le_log_sub_log (C : Finset (X → Bool)) {c₀ : X → Bool}
    (seen rest : List (X × Bool)) (hc₀ : c₀ ∈ versionSpace C seen)
    (hcon : ∀ e ∈ rest, c₀ e.1 = e.2) :
    OnlineClassification.expectedMistakes (fun s => randomizedHalvingPredict C (seen ++ s)) rest ≤
      Real.log (versionSpace C seen).card - Real.log (versionSpace C (seen ++ rest)).card := by
  induction rest generalizing seen with
  | nil => simp
  | cons e rest ih =>
      obtain ⟨x, y⟩ := e
      have hc₀' : c₀ ∈ versionSpace C (seen ++ [(x, y)]) := by
        rw [versionSpace_append_singleton, Finset.mem_filter]
        exact ⟨hc₀, hcon (x, y) List.mem_cons_self⟩
      have ih' := ih (seen ++ [(x, y)]) hc₀' fun e he => hcon e (List.mem_cons_of_mem _ he)
      rw [expectedMistakes_cons]
      have hround := abs_sub_le_log_sub_log C seen x y ⟨c₀, hc₀'⟩
      have heq : (fun s => randomizedHalvingPredict C (seen ++ (x, y) :: s)) =
          fun s => randomizedHalvingPredict C (seen ++ [(x, y)] ++ s) := by
        funext s; simp
      rw [heq]
      have happ : seen ++ (x, y) :: rest = seen ++ [(x, y)] ++ rest := by simp
      rw [happ]
      simp only [List.append_nil]
      linarith

/-- **Expected mistakes of randomized halving.** Let $C$ be a finite class of concepts
$c : X \to \{\mathrm{false}, \mathrm{true}\}$, and let $S = ((x_1, y_1), \dots, (x_T, y_T))$ be a
finite sequence of labelled examples such that some $c^\ast \in C$ labels every example correctly:
$c^\ast(x_t) = y_t$. Run the randomized halving algorithm on $S$: in round $t$, with $V_t$ the set
of concepts of $C$ that agree with the examples before round $t$, it outputs
$p_t = \lvert\{c \in V_t : c(x_t) = \mathrm{true}\}\rvert / \lvert V_t \rvert$ and predicts true
with probability $p_t$. Reading the labels false and true as $0$ and $1$, its expected number of
mistakes satisfies
$$\sum_{t=1}^T \lvert p_t - y_t \rvert \le \ln \lvert C \rvert,$$
where $\ln$ is the natural logarithm.

Source: derived here. -/
theorem expectedMistakes_randomizedHalvingPredict_le_log (C : Finset (X → Bool))
    (S : List (X × Bool)) {c₀ : X → Bool} (hc₀ : c₀ ∈ C) (hcon : ∀ e ∈ S, c₀ e.1 = e.2) :
    OnlineClassification.expectedMistakes (randomizedHalvingPredict C) S ≤ Real.log C.card := by
  have hnil : versionSpace C [] = C := by
    ext c
    simp [versionSpace]
  have h := expectedMistakes_le_log_sub_log C [] S (c₀ := c₀) (by rwa [hnil]) hcon
  simp only [List.nil_append, hnil] at h
  have hend : c₀ ∈ versionSpace C S := by
    simp only [versionSpace, Finset.mem_filter, List.all_eq_true]
    exact ⟨hc₀, fun e he => by simp [hcon e he]⟩
  have hpos : (1 : ℝ) ≤ (versionSpace C S).card :=
    Nat.one_le_cast.2 (Finset.card_pos.2 ⟨c₀, hend⟩)
  have : 0 ≤ Real.log (versionSpace C S).card := Real.log_nonneg hpos
  linarith

end Cslib.MachineLearning.Halving
