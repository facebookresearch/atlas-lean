/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.SetNotation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Mechanisms with evidence: the environment and the cutoffs for Dye evidence

A principal chooses a lottery over a finite set `A` of actions after hearing finitely many agents.
Agent `i` has a type `t_i` in a finite set `T i`, drawn from a prior `ρ i` with full support,
independently across agents; agent `i`'s utility is `ū_i(a, t_i)` and the principal's is
`v(a, t) = u₀(a) + ∑_i ū_i(a, t_i) v̄_i(t_i)`. Each type can prove some events, the families of
provable events satisfying the usual consistency and normality conditions. With simple type
dependence, `ū_i(a, t_i) = u_i(a) β_i(t_i)` with `β_i(t_i) ≠ 0`, the sign of `β_i` splits the types
into the positive types `T_i^+` and the negative types `T_i^-`, and the principal's weight on agent
`i`'s utility becomes `v_i(t_i) = β_i(t_i) v̄_i(t_i)`. With Dye evidence, each type either proves
nothing or can prove its type; on the types `T_i^0` without evidence, the cutoffs
`v_i^* = E[v_i | T_i^0 ∪ {v_i ≤ v_i^*}]` and their analogues for the positive and negative types
are unique.

## Main definitions

* `Environment`: the primitives: actions, agents, types, priors, utilities and evidence.
* `Environment.jointPrior`, `Environment.principalUtility`: the prior of a type profile and the
  principal's utility.
* `Environment.HasSimpleTypeDependence`, `posTypes`, `negTypes`, `signedUtility`,
  `Environment.weight`, `IsTypeIndependent`: simple type dependence and the objects it defines.
* `Environment.maximalEvidence`, `Environment.provableEvents`: maximal evidence and the provable
  events.
* `Environment.IsDye`, `Environment.noEvidenceTypes`, `IsCutoff`: Dye evidence, the types without
  evidence and cutoffs.

## Main results

* `Environment.preferences_iff_signedUtility`, `Environment.principalUtility_eq`: under simple type
  dependence, `signedUtility` represents each type's preferences over lotteries and the principal's
  utility is `u₀(a) + ∑_i u_i(a) v_i(t_i)`.
* `Environment.exists_unique_cutoffs`: the cutoffs `v_i^*`, `v_i^+` and `v_i^-` exist and are
  unique.

## Implementation notes

* A lottery is a vector of weights on the actions; the representation of preferences is stated for
  all vectors of weights.
* A prior is a vector of positive weights summing to `1`; the conditional expectation of `v_i` on a
  nonempty set of types is the `ρ_i`-weighted average of `v_i` over the set.
* The cutoff theorem holds for every evidence structure, with `T_i^0` the types whose only provable
  event is the set of all types, and for every function `β_i`, with `T_i^+` the types where it is
  positive; Dye evidence and simple type dependence are not used.
* The cutoffs come from `exists_unique_isCutoff_cutoffSet`, for the sets
  `K ∪ {t ∈ U | v t ≤ c} ∪ {t ∈ L | c ≤ v t}`: the function
  `c ↦ ∑_{t ∈ C(c)} ρ(t) (v(t) - c)` is continuous and strictly decreasing when `K` is nonempty,
  and where `C(c)` is nonempty it vanishes exactly at the cutoffs.

## References

* E. Ben-Porath, E. Dekel and B. L. Lipman, "Mechanisms with evidence: commitment and robustness",
  *Econometrica* 87(2) (2019), 529–566, https://doi.org/10.3982/ECTA14991: Sections 2, 2.1, 2.2,
  2.3 and 3.1, Theorem 2, Lemma 1 and Appendix B; read in the typeset article on E. Dekel's
  Northwestern page, which carries the Econometric Society's notice allowing educational and
  research use.
-/

@[expose] public section

open Finset Set

namespace Domains.Economics.MechanismDesign.MechanismsWithEvidence

/-! ### Cutoffs -/

section Cutoff

variable {S : Type*}

/-- **Cutoff for a family of sets of types.** Let $\rho$ be a prior with full support on a finite
set $S$ of types and $v : S \to \mathbb{R}$. For sets $C(c) \subseteq S$ depending on
$c \in \mathbb{R}$, a real number $c$ is a *cutoff* for $C$ if $C(c)$ is nonempty and $c$ is the
conditional expectation of $v$ given $C(c)$ under $\rho$:

$$c = \frac{\sum_{t \in C(c)} \rho(t)\, v(t)}{\sum_{t \in C(c)} \rho(t)}.$$

Source: introduced here, for the equations of Theorem 2 (p. 540) and Lemma 1 (p. 542) of E.
Ben-Porath, E. Dekel and B. L. Lipman, "Mechanisms with evidence: commitment and robustness",
*Econometrica* 87(2) (2019), 529–566 (read in the typeset article as posted by E. Dekel), Section
3.1, which are stated there as equations for the values $v_i^*$, $v_i^+$ and $v_i^-$, without
requiring the conditioning event to be nonempty. -/
def IsCutoff [Fintype S] (ρ v : S → ℝ) (C : ℝ → Set S) (c : ℝ) : Prop :=
  (C c).Nonempty ∧
    c = (∑ t, (C c).indicator (fun t => ρ t * v t) t) / ∑ t, (C c).indicator ρ t

-- The sets `K ∪ {t ∈ U | v t ≤ c} ∪ {t ∈ L | c ≤ v t}`.
@[nolint docBlame]
def cutoffSet (v : S → ℝ) (K U L : Set S) (c : ℝ) : Set S :=
  K ∪ {t | t ∈ U ∧ v t ≤ c} ∪ {t | t ∈ L ∧ c ≤ v t}

-- The gap `h(c) = ∑_{t ∈ C(c)} ρ(t) (v(t) - c)`.
@[nolint docBlame]
noncomputable def gap [Fintype S] (ρ v : S → ℝ) (C : ℝ → Set S) (c : ℝ) : ℝ :=
  ∑ t, (C c).indicator (fun t => ρ t * (v t - c)) t

variable {ρ v : S → ℝ}

-- On a nonempty set, a cutoff is a zero of the gap.
theorem isCutoff_iff [Fintype S] (hρ : ∀ t, 0 < ρ t) {C : ℝ → Set S} {c : ℝ} :
    IsCutoff ρ v C c ↔ (C c).Nonempty ∧ gap ρ v C c = 0 := by
  refine and_congr_right fun hne => ?_
  have hD : 0 < ∑ t, (C c).indicator ρ t := by
    obtain ⟨t₀, ht₀⟩ := hne
    refine lt_of_lt_of_le (by simpa [Set.indicator_of_mem ht₀] using hρ t₀)
      (Finset.single_le_sum (fun t _ => ?_) (Finset.mem_univ t₀))
    by_cases ht : t ∈ C c
    · simp [Set.indicator_of_mem ht, (hρ t).le]
    · simp [Set.indicator_of_notMem ht]
  have hsplit : gap ρ v C c =
      (∑ t, (C c).indicator (fun t => ρ t * v t) t) - c * ∑ t, (C c).indicator ρ t := by
    rw [gap, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t ∈ C c
    · simp [Set.indicator_of_mem ht]
      ring
    · simp [Set.indicator_of_notMem ht]
  rw [hsplit, eq_div_iff hD.ne']
  constructor <;> intro h <;> linarith

-- The term of a type in the gap of the sets `cutoffSet v K U L`, as an explicit function of `c`.
private noncomputable def term (ρ v : S → ℝ) (K U L : Set S) (t : S) (c : ℝ) : ℝ := by
  classical
  exact ρ t * ((if t ∈ K ∨ (t ∈ U ∧ t ∈ L) then v t - c else 0) +
    (if t ∉ K ∧ t ∈ U ∧ t ∉ L then min (v t - c) 0 else 0) +
    (if t ∉ K ∧ t ∉ U ∧ t ∈ L then max (v t - c) 0 else 0))

private theorem indicator_eq_term (K U L : Set S) (t : S) (c : ℝ) :
    (cutoffSet v K U L c).indicator (fun t => ρ t * (v t - c)) t = term ρ v K U L t c := by
  classical
  have hmem : t ∈ cutoffSet v K U L c ↔ t ∈ K ∨ (t ∈ U ∧ v t ≤ c) ∨ (t ∈ L ∧ c ≤ v t) := by
    simp [cutoffSet, or_assoc]
  rw [Set.indicator_apply, term]
  by_cases hK : t ∈ K
  · have hin : t ∈ cutoffSet v K U L c := hmem.2 (Or.inl hK)
    simp [hin, hK]
  by_cases hU : t ∈ U <;> by_cases hL : t ∈ L
  · have hin : t ∈ cutoffSet v K U L c := by
      refine hmem.2 (Or.inr ?_)
      rcases le_total (v t) c with h | h
      · exact Or.inl ⟨hU, h⟩
      · exact Or.inr ⟨hL, h⟩
    simp [hin, hK, hU, hL]
  · have hiff : t ∈ cutoffSet v K U L c ↔ v t ≤ c := by simp [hmem, hK, hU, hL]
    simp only [hiff, hK, hU, hL, false_or, and_false, ite_false, not_false_eq_true, ite_true,
      zero_add, add_zero, not_true_eq_false, and_self]
    split_ifs with hc
    · rw [min_eq_left (by linarith)]
    · rw [min_eq_right (by linarith), mul_zero]
  · have hiff : t ∈ cutoffSet v K U L c ↔ c ≤ v t := by simp [hmem, hK, hU, hL]
    simp only [hiff, hK, hU, hL, false_or, and_false, ite_false, not_false_eq_true, and_true,
      ite_true, zero_add, add_zero, not_true_eq_false, and_self]
    split_ifs with hc
    · rw [max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith), mul_zero]
  · have hout : t ∉ cutoffSet v K U L c := by simp [hmem, hK, hU, hL]
    simp [hout, hK, hU, hL]

private theorem gap_eq_sum_term [Fintype S] (K U L : Set S) (c : ℝ) :
    gap ρ v (cutoffSet v K U L) c = ∑ t, term ρ v K U L t c := by
  unfold gap
  exact Finset.sum_congr rfl fun t _ => indicator_eq_term (ρ := ρ) (v := v) K U L t c

private theorem continuous_term (K U L : Set S) (t : S) :
    Continuous fun c => term ρ v K U L t c := by
  classical
  unfold term
  split_ifs <;> fun_prop

private theorem term_antitone (hρ : ∀ t, 0 < ρ t) (K U L : Set S) (t : S) {c₁ c₂ : ℝ}
    (h : c₁ ≤ c₂) : term ρ v K U L t c₂ ≤ term ρ v K U L t c₁ := by
  classical
  unfold term
  refine mul_le_mul_of_nonneg_left ?_ (hρ t).le
  have h1 : v t - c₂ ≤ v t - c₁ := by linarith
  split_ifs <;> (try simp only [add_zero, zero_add]) <;>
    first
    | linarith
    | exact min_le_min h1 le_rfl
    | exact max_le_max h1 le_rfl
    | (exact add_le_add (add_le_add h1 (min_le_min h1 le_rfl)) (max_le_max h1 le_rfl))
    | gcongr

private theorem term_strictAnti_of_mem (hρ : ∀ t, 0 < ρ t) {K U L : Set S} {t : S} (ht : t ∈ K)
    {c₁ c₂ : ℝ} (h : c₁ < c₂) : term ρ v K U L t c₂ < term ρ v K U L t c₁ := by
  classical
  unfold term
  simp only [ht, true_or, ite_true, not_true_eq_false, false_and, ite_false, add_zero]
  nlinarith [hρ t]

private theorem gap_strictAnti [Fintype S] (hρ : ∀ t, 0 < ρ t) {K U L : Set S} (hK : K.Nonempty) :
    StrictAnti (gap ρ v (cutoffSet v K U L)) := by
  intro c₁ c₂ h
  obtain ⟨t₀, ht₀⟩ := hK
  rw [gap_eq_sum_term, gap_eq_sum_term]
  exact Finset.sum_lt_sum (fun t _ => term_antitone hρ K U L t h.le)
    ⟨t₀, Finset.mem_univ _, term_strictAnti_of_mem hρ ht₀ h⟩

private theorem continuous_gap [Fintype S] (K U L : Set S) :
    Continuous (gap ρ v (cutoffSet v K U L)) := by
  have : gap ρ v (cutoffSet v K U L) = fun c => ∑ t, term ρ v K U L t c :=
    funext fun c => gap_eq_sum_term K U L c
  rw [this]
  exact continuous_finsetSum _ fun t _ => continuous_term K U L t

-- With a nonempty set `K`, there is exactly one cutoff.
private theorem exists_unique_isCutoff_of_nonempty [Fintype S] (hρ : ∀ t, 0 < ρ t) {K U L : Set S}
    (hK : K.Nonempty) : ∃! c, IsCutoff ρ v (cutoffSet v K U L) c := by
  have hne : ∀ c, (cutoffSet v K U L c).Nonempty := fun c => hK.mono fun t ht => Or.inl (Or.inl ht)
  have hS : (Finset.univ : Finset S).Nonempty := ⟨hK.some, Finset.mem_univ _⟩
  set a := Finset.univ.inf' hS v
  set b := Finset.univ.sup' hS v
  have hab : a ≤ b :=
    (Finset.inf'_le _ (Finset.mem_univ hK.some)).trans (Finset.le_sup' _ (Finset.mem_univ _))
  have hga : 0 ≤ gap ρ v (cutoffSet v K U L) a := by
    unfold gap
    refine Finset.sum_nonneg fun t _ => ?_
    by_cases ht : t ∈ cutoffSet v K U L a
    · simp only [Set.indicator_of_mem ht]
      exact mul_nonneg (hρ t).le (sub_nonneg.2 (Finset.inf'_le _ (Finset.mem_univ t)))
    · simp [Set.indicator_of_notMem ht]
  have hgb : gap ρ v (cutoffSet v K U L) b ≤ 0 := by
    unfold gap
    refine Finset.sum_nonpos fun t _ => ?_
    by_cases ht : t ∈ cutoffSet v K U L b
    · simp only [Set.indicator_of_mem ht]
      exact mul_nonpos_of_nonneg_of_nonpos (hρ t).le
        (sub_nonpos.2 (Finset.le_sup' _ (Finset.mem_univ t)))
    · simp [Set.indicator_of_notMem ht]
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc' hab (continuous_gap K U L).continuousOn
    ⟨hgb, hga⟩
  refine ⟨c, (isCutoff_iff hρ).2 ⟨hne c, hc⟩, fun c' hc' => ?_⟩
  exact (gap_strictAnti hρ hK).injective (((isCutoff_iff hρ).1 hc').2.trans hc.symm)

-- With `K` and `L` empty and `U` nonempty, the only cutoff is the least value of `v` on `U`.
private theorem exists_unique_isCutoff_of_upper [Fintype S] (hρ : ∀ t, 0 < ρ t) {U : Set S}
    (hU : U.Nonempty) : ∃! c, IsCutoff ρ v (cutoffSet v ∅ U ∅) c := by
  classical
  have hUf : U.toFinset.Nonempty := by simpa using hU
  obtain ⟨t₀, ht₀U, ht₀⟩ := U.toFinset.exists_min_image v hUf
  have ht₀U' : t₀ ∈ U := by simpa using ht₀U
  have hmin : ∀ t ∈ U, v t₀ ≤ v t := fun t ht => ht₀ t (by simpa using ht)
  have hset : ∀ c, cutoffSet v ∅ U ∅ c = {t | t ∈ U ∧ v t ≤ c} := fun c => by
    ext t; simp [cutoffSet]
  -- The terms of a cutoff are all `0`, so every type of `C(c)` has `v t = c`.
  have hzero : ∀ c, IsCutoff ρ v (cutoffSet v ∅ U ∅) c →
      ∀ t, t ∈ U → v t ≤ c → v t = c := by
    intro c hc t htU htc
    have hgap := ((isCutoff_iff hρ).1 hc).2
    unfold gap at hgap
    have hnonpos : ∀ s ∈ (Finset.univ : Finset S),
        (cutoffSet v ∅ U ∅ c).indicator (fun t => ρ t * (v t - c)) s ≤ 0 := by
      intro s _
      by_cases hs : s ∈ cutoffSet v ∅ U ∅ c
      · rw [Set.indicator_of_mem hs]
        rw [hset] at hs
        exact mul_nonpos_of_nonneg_of_nonpos (hρ s).le (sub_nonpos.2 hs.2)
      · simp [Set.indicator_of_notMem hs]
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).1 hgap t (Finset.mem_univ t)
    have ht : t ∈ cutoffSet v ∅ U ∅ c := by rw [hset]; exact ⟨htU, htc⟩
    rw [Set.indicator_of_mem ht] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (hρ t).ne'
    · linarith
  refine ⟨v t₀, (isCutoff_iff hρ).2 ⟨⟨t₀, by rw [hset]; exact ⟨ht₀U', le_rfl⟩⟩, ?_⟩, ?_⟩
  · unfold gap
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : t ∈ cutoffSet v ∅ U ∅ (v t₀)
    · rw [Set.indicator_of_mem ht]
      rw [hset] at ht
      rw [le_antisymm ht.2 (hmin t ht.1), sub_self, mul_zero]
    · simp [Set.indicator_of_notMem ht]
  · intro c hc
    obtain ⟨t, ht⟩ := hc.1
    rw [hset] at ht
    have hct : v t₀ ≤ c := (hmin t ht.1).trans ht.2
    exact (hzero c hc t₀ ht₀U' hct).symm

-- Negating `v` and `c` turns cutoffs into cutoffs.
private theorem isCutoff_neg [Fintype S] {C : ℝ → Set S} {c : ℝ} :
    IsCutoff ρ (fun t => -v t) (fun c => C (-c)) (-c) ↔ IsCutoff ρ v C c := by
  unfold IsCutoff
  simp only [neg_neg]
  refine and_congr_right fun _ => ?_
  have h : ∑ t, (C c).indicator (fun t => ρ t * -v t) t =
      -∑ t, (C c).indicator (fun t => ρ t * v t) t := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t ∈ C c
    · simp [Set.indicator_of_mem ht]
    · simp [Set.indicator_of_notMem ht]
  rw [h, neg_div, neg_inj]

-- With `K` and `U` empty and `L` nonempty, there is exactly one cutoff.
private theorem exists_unique_isCutoff_of_lower [Fintype S] (hρ : ∀ t, 0 < ρ t) {L : Set S}
    (hL : L.Nonempty) : ∃! c, IsCutoff ρ v (cutoffSet v ∅ ∅ L) c := by
  have hset : (fun c => cutoffSet v ∅ ∅ L (-c)) = cutoffSet (fun t => -v t) ∅ L ∅ := by
    funext c; ext t
    simp only [cutoffSet, Set.mem_union, Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_and,
      false_or, or_false]
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  obtain ⟨c, hc, huniq⟩ := exists_unique_isCutoff_of_upper (v := fun t => -v t) hρ hL
  refine ⟨-c, ?_, fun c' hc' => ?_⟩
  · change IsCutoff ρ v (cutoffSet v ∅ ∅ L) (-c)
    rw [← isCutoff_neg, neg_neg, hset]
    exact hc
  · have : IsCutoff ρ (fun t => -v t) (cutoffSet (fun t => -v t) ∅ L ∅) (-c') := by
      rw [← hset, isCutoff_neg]
      exact hc'
    rw [← huniq _ this, neg_neg]

-- The sets `K ∪ {t ∈ U | v t ≤ c} ∪ {t ∈ L | c ≤ v t}` have exactly one cutoff when `K` is
-- nonempty, when `L` is empty and `U` nonempty, or when `U` is empty and `L` nonempty.
theorem exists_unique_isCutoff_cutoffSet [Fintype S] (hρ : ∀ t, 0 < ρ t) {K U L : Set S}
    (h : K.Nonempty ∨ (L = ∅ ∧ U.Nonempty) ∨ (U = ∅ ∧ L.Nonempty)) :
    ∃! c, IsCutoff ρ v (cutoffSet v K U L) c := by
  by_cases hK : K.Nonempty
  · exact exists_unique_isCutoff_of_nonempty hρ hK
  rw [Set.not_nonempty_iff_eq_empty] at hK
  subst hK
  rcases h with h | ⟨hL, hU⟩ | ⟨hU, hL⟩
  · exact absurd h (by simp)
  · subst hL
    exact exists_unique_isCutoff_of_upper hρ hU
  · subst hU
    exact exists_unique_isCutoff_of_lower hρ hL

end Cutoff

/-! ### The environment -/

/-- **Environment of mechanisms with evidence.** A principal chooses a lottery over a finite set
$A$ of actions after hearing agents $i$ in a finite set $I$. Agent $i$'s type $t_i$ lies in a finite
set $T_i$ and is drawn from a prior $\rho_i$ with full support, $\rho_i(t_i) > 0$ and
$\sum_{t_i} \rho_i(t_i) = 1$, independently across agents. Agent $i$'s utility from action $a$ is
$\bar u_i(a, t_i)$; the principal's utility is
$v(a, t) = u_0(a) + \sum_i \bar u_i(a, t_i)\, \bar v_i(t_i)$. Each type $t_i$ can prove the events
in a nonempty family $E_i(t_i)$ of subsets of $T_i$, such that for every event $e_i$ that some type
can prove, $t_i \in e_i$ if and only if $e_i \in E_i(t_i)$, and evidence is *normal*: the
intersection $M_i(t_i) = \bigcap_{e_i \in E_i(t_i)} e_i$ belongs to $E_i(t_i)$.

Source: introduced here, for the model of E. Ben-Porath, E. Dekel and B. L. Lipman, "Mechanisms with
evidence: commitment and robustness", *Econometrica* 87(2) (2019), 529–566 (read in the typeset
article as posted by E. Dekel), Section 2 (p. 532), Section 2.1 (p. 533) and Section 2.2 (pp.
534–535), which is stated there with each type's utility already equal to $u_i(a)$ or $-u_i(a)$. -/
structure Environment (ι A : Type*) [Fintype ι] [Fintype A] (T : ι → Type*)
    [∀ i, Fintype (T i)] where
  /-- The prior probability of each type of each agent. -/
  ρ : ∀ i, T i → ℝ
  /-- Every type has positive prior probability. -/
  ρ_pos : ∀ i t, 0 < ρ i t
  /-- Each agent's prior probabilities sum to one. -/
  sum_ρ : ∀ i, ∑ t, ρ i t = 1
  /-- Each agent's utility from each action at each of its types. -/
  ubar : ∀ i, A → T i → ℝ
  /-- The part of the principal's utility that does not depend on the types. -/
  u₀ : A → ℝ
  /-- The principal's weight on each agent's utility at each of its types. -/
  vbar : ∀ i, T i → ℝ
  /-- The events that each type can prove. -/
  E : ∀ i, T i → Set (Set (T i))
  /-- Every type can prove some event. -/
  E_nonempty : ∀ i t, (E i t).Nonempty
  /-- An event that some type can prove contains exactly the types that can prove it. -/
  mem_iff : ∀ i (s t : T i) (e : Set (T i)), e ∈ E i s → (t ∈ e ↔ e ∈ E i t)
  /-- Every type can prove the intersection of the events it can prove. -/
  normal : ∀ i t, ⋂₀ E i t ∈ E i t

namespace Environment

variable {ι A : Type*} [Fintype ι] [Fintype A] {T : ι → Type*} [∀ i, Fintype (T i)]
  (M : Environment ι A T)

/-- **Joint prior of the types.** In an environment of mechanisms with evidence, types are drawn
independently across agents: a type profile $t = (t_i)_i$ has the prior probability
$\rho(t) = \prod_i \rho_i(t_i)$, where $\rho_i$ is agent $i$'s prior.

Source: introduced here, for the prior of E. Ben-Porath, E. Dekel and B. L. Lipman, "Mechanisms with
evidence: commitment and robustness", *Econometrica* 87(2) (2019), 529–566 (read in the typeset
article as posted by E. Dekel), Section 2 (p. 532), which is stated there as the independence of the
types across agents. -/
def jointPrior (t : ∀ i, T i) : ℝ := ∏ i, M.ρ i (t i)

/-- **Utility of the principal.** In an environment of mechanisms with evidence, the principal's
utility from action $a$ at the type profile $t$ is

$$v(a, t) = u_0(a) + \sum_i \bar u_i(a, t_i)\, \bar v_i(t_i),$$

where $u_0(a)$ is the part of the principal's utility that does not depend on the types,
$\bar u_i(a, t_i)$ is agent $i$'s utility from action $a$ at type $t_i$, and $\bar v_i(t_i)$ is the
principal's weight on that utility.

Source: introduced here, for the principal's utility in E. Ben-Porath, E. Dekel and B. L. Lipman,
"Mechanisms with evidence: commitment and robustness", *Econometrica* 87(2) (2019), 529–566 (read in
the typeset article as posted by E. Dekel), Section 2.1 (p. 533), which is stated there with each
type's utility equal to $u_i(a)$ or $-u_i(a)$. -/
def principalUtility (a : A) (t : ∀ i, T i) : ℝ := M.u₀ a + ∑ i, M.ubar i a (t i) * M.vbar i (t i)

/-- **Simple type dependence.** In an environment of mechanisms with evidence, the utilities have
*simple type dependence*, with the utilities $u_i : A \to \mathbb{R}$ and the intensities
$\beta_i : T_i \to \mathbb{R}$, if agent $i$'s utility from action $a$ at type $t_i$ is
$\bar u_i(a, t_i) = u_i(a)\, \beta_i(t_i)$ and $\beta_i(t_i) \ne 0$ for every agent $i$, action $a$
and type $t_i$.

Source: introduced here, for the simple type dependence of E. Ben-Porath, E. Dekel and B. L. Lipman,
"Mechanisms with evidence: commitment and robustness", *Econometrica* 87(2) (2019), 529–566 (read in
the typeset article as posted by E. Dekel), Section 2.1 (pp. 533–534), which is stated there by
giving each type's utility as $u_i(a)$ or $-u_i(a)$, according to whether the type is positive or
negative. -/
def HasSimpleTypeDependence (u : ι → A → ℝ) (β : ∀ i, T i → ℝ) : Prop :=
  (∀ i t, β i t ≠ 0) ∧ ∀ i a t, M.ubar i a t = u i a * β i t

/-- **Principal's weight on an agent.** In an environment of mechanisms with evidence with
intensities $\beta_i$, the principal's weight on agent $i$'s utility at type $t_i$ is
$v_i(t_i) = \beta_i(t_i)\, \bar v_i(t_i)$, where $\bar v_i(t_i)$ is the environment's weight on
agent $i$'s utility at type $t_i$.

Source: introduced here, for the weights $v_i$ of E. Ben-Porath, E. Dekel and B. L. Lipman,
"Mechanisms with evidence: commitment and robustness", *Econometrica* 87(2) (2019), 529–566 (read in
the typeset article as posted by E. Dekel), Section 2.1 (p. 533), which are stated there as
$\bar v_i(t_i)$ on the positive types and $-\bar v_i(t_i)$ on the negative types. -/
def weight (β : ∀ i, T i → ℝ) (i : ι) (t : T i) : ℝ := β i t * M.vbar i t

/-- **Maximal evidence.** In an environment of mechanisms with evidence, the maximal evidence of
type $t_i$ of agent $i$ is the intersection of the events it can prove,
$M_i(t_i) = \bigcap_{e_i \in E_i(t_i)} e_i$.

Source: E. Ben-Porath, E. Dekel and B. L. Lipman, "Mechanisms with evidence: commitment and
robustness", *Econometrica* 87(2) (2019), 529–566 (read in the typeset article as posted by E.
Dekel), Section 2.2 (p. 535). -/
def maximalEvidence (i : ι) (t : T i) : Set (T i) := ⋂₀ M.E i t

/-- **Provable events.** In an environment of mechanisms with evidence, the provable events of
agent $i$ are the events that some type of agent $i$ can prove,
$\mathcal E_i = \bigcup_{t_i} E_i(t_i)$.

Source: E. Ben-Porath, E. Dekel and B. L. Lipman, "Mechanisms with evidence: commitment and
robustness", *Econometrica* 87(2) (2019), 529–566 (read in the typeset article as posted by E.
Dekel), Section 2.3 (p. 535). -/
def provableEvents (i : ι) : Set (Set (T i)) := ⋃ t, M.E i t

/-- **Dye evidence.** An environment of mechanisms with evidence has *Dye evidence* if every type
$t_i$ of every agent $i$ either can prove only the event $T_i$, $E_i(t_i) = \{T_i\}$, or can prove
its type, $E_i(t_i) = \{\{t_i\}, T_i\}$.

Source: E. Ben-Porath, E. Dekel and B. L. Lipman, "Mechanisms with evidence: commitment and
robustness", *Econometrica* 87(2) (2019), 529–566 (read in the typeset article as posted by E.
Dekel), Section 3.1 (p. 539). -/
def IsDye : Prop := ∀ i (t : T i), M.E i t = {Set.univ} ∨ M.E i t = {{t}, Set.univ}

/-- **Types without evidence.** In an environment of mechanisms with evidence, the types of agent
$i$ without evidence are those that can prove only the event $T_i$:
$T_i^0 = \{t_i : E_i(t_i) = \{T_i\}\}$.

Source: E. Ben-Porath, E. Dekel and B. L. Lipman, "Mechanisms with evidence: commitment and
robustness", *Econometrica* 87(2) (2019), 529–566 (read in the typeset article as posted by E.
Dekel), Section 3.1 (p. 539). -/
def noEvidenceTypes (i : ι) : Set (T i) := {t | M.E i t = {Set.univ}}

end Environment

section Intensities

variable {ι A : Type*} {T : ι → Type*}

/-- **Positive types.** For intensities $\beta_i : T_i \to \mathbb{R}$, the positive types of agent
$i$ are those with a positive intensity, $T_i^+ = \{t_i : \beta_i(t_i) > 0\}$.

Source: introduced here, for the positive types of E. Ben-Porath, E. Dekel and B. L. Lipman,
"Mechanisms with evidence: commitment and robustness", *Econometrica* 87(2) (2019), 529–566 (read in
the typeset article as posted by E. Dekel), Section 2.1 (p. 533), which are given there as a set of
types. -/
def posTypes (β : ∀ i, T i → ℝ) (i : ι) : Set (T i) := {t | 0 < β i t}

/-- **Negative types.** For intensities $\beta_i : T_i \to \mathbb{R}$, the negative types of agent
$i$ are the other types, $T_i^- = T_i \setminus T_i^+$, where $T_i^+ = \{t_i : \beta_i(t_i) > 0\}$
is the set of positive types.

Source: E. Ben-Porath, E. Dekel and B. L. Lipman, "Mechanisms with evidence: commitment and
robustness", *Econometrica* 87(2) (2019), 529–566 (read in the typeset article as posted by E.
Dekel), Section 2.1 (p. 533). -/
def negTypes (β : ∀ i, T i → ℝ) (i : ι) : Set (T i) := (posTypes β i)ᶜ

/-- **Signed utility.** For utilities $u_i : A \to \mathbb{R}$ and intensities
$\beta_i : T_i \to \mathbb{R}$, agent $i$'s signed utility from action $a$ at type $t_i$ is
$u_i(a, t_i) = u_i(a)$ if $t_i$ is a positive type and $u_i(a, t_i) = -u_i(a)$ if it is a negative
type.

Source: E. Ben-Porath, E. Dekel and B. L. Lipman, "Mechanisms with evidence: commitment and
robustness", *Econometrica* 87(2) (2019), 529–566 (read in the typeset article as posted by E.
Dekel), Section 2.1 (p. 533). -/
noncomputable def signedUtility (u : ι → A → ℝ) (β : ∀ i, T i → ℝ) (i : ι) (a : A) (t : T i) :
    ℝ :=
  if 0 < β i t then u i a else -u i a

/-- **Type-independent utility.** Intensities $\beta_i : T_i \to \mathbb{R}$ give *type-independent*
utility if no agent has negative types: $T_i^- = \varnothing$ for every agent $i$.

Source: E. Ben-Porath, E. Dekel and B. L. Lipman, "Mechanisms with evidence: commitment and
robustness", *Econometrica* 87(2) (2019), 529–566 (read in the typeset article as posted by E.
Dekel), Section 2.1 (p. 534) and Section 3.1 (p. 540). -/
def IsTypeIndependent (β : ∀ i, T i → ℝ) : Prop := ∀ i, negTypes β i = ∅

end Intensities

namespace Environment

variable {ι A : Type*} [Fintype ι] [Fintype A] {T : ι → Type*} [∀ i, Fintype (T i)]
  (M : Environment ι A T)

/-- **Signed utilities represent the agents' preferences.** In an environment of mechanisms with
evidence with simple type dependence, with utilities $u_i$ and intensities $\beta_i$, each type
$t_i$ of agent $i$, with utility $\bar u_i(a, t_i)$ from action $a$, ranks lotteries over the
actions as its signed utility $u_i(a, t_i)$ does: for all weights $p, q$ on the actions,

$$\sum_a p(a)\, \bar u_i(a, t_i) \le \sum_a q(a)\, \bar u_i(a, t_i) \iff
  \sum_a p(a)\, u_i(a, t_i) \le \sum_a q(a)\, u_i(a, t_i).$$

Source: derived here, for the renormalization of utilities in E. Ben-Porath, E. Dekel and B. L.
Lipman, "Mechanisms with evidence: commitment and robustness", *Econometrica* 87(2) (2019), 529–566
(read in the typeset article as posted by E. Dekel), Section 2.1 (pp. 533–534), which is stated
there for its public goods example. -/
theorem preferences_iff_signedUtility {u : ι → A → ℝ} {β : ∀ i, T i → ℝ}
    (h : M.HasSimpleTypeDependence u β) (i : ι) (t : T i) (p q : A → ℝ) :
    ∑ a, p a * M.ubar i a t ≤ ∑ a, q a * M.ubar i a t ↔
      ∑ a, p a * signedUtility u β i a t ≤ ∑ a, q a * signedUtility u β i a t := by
  have habs : 0 < |β i t| := abs_pos.2 (h.1 i t)
  have hu : ∀ a, M.ubar i a t = |β i t| * signedUtility u β i a t := fun a => by
    rw [h.2 i a t, signedUtility]
    split_ifs with hβ
    · rw [abs_of_pos hβ]; ring
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hβ) (h.1 i t))]; ring
  have hsum : ∀ w : A → ℝ,
      ∑ a, w a * M.ubar i a t = |β i t| * ∑ a, w a * signedUtility u β i a t := fun w => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [hu a]; ring
  rw [hsum p, hsum q]
  exact mul_le_mul_iff_of_pos_left habs

/-- **The principal's utility under simple type dependence.** In an environment of mechanisms with
evidence with simple type dependence, with utilities $u_i$ and intensities $\beta_i$, the
principal's utility is

$$v(a, t) = u_0(a) + \sum_i u_i(a)\, v_i(t_i),$$

where $u_0(a)$ is the part of the principal's utility that does not depend on the types and
$v_i(t_i) = \beta_i(t_i)\, \bar v_i(t_i)$, with $\bar v_i(t_i)$ the environment's weight on agent
$i$'s utility.

Source: derived here, for the principal's utility in E. Ben-Porath, E. Dekel and B. L. Lipman,
"Mechanisms with evidence: commitment and robustness", *Econometrica* 87(2) (2019), 529–566 (read in
the typeset article as posted by E. Dekel), Section 2.1 (p. 533), which is stated there with each
type's utility equal to $u_i(a)$ or $-u_i(a)$. -/
theorem principalUtility_eq {u : ι → A → ℝ} {β : ∀ i, T i → ℝ}
    (h : M.HasSimpleTypeDependence u β) (a : A) (t : ∀ i, T i) :
    M.principalUtility a t = M.u₀ a + ∑ i, u i a * M.weight β i (t i) := by
  rw [principalUtility]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [h.2 i a (t i), weight]; ring

/-! ### The cutoffs for Dye evidence -/

/-- **Cutoffs for Dye evidence.** In an environment of mechanisms with evidence, let
$\beta_i : T_i \to \mathbb{R}$ be any intensities, $T_i^+$ and $T_i^-$ the positive and negative
types, $v_i(t_i) = \beta_i(t_i)\, \bar v_i(t_i)$ with $\bar v_i(t_i)$ the environment's weight on
agent $i$'s utility, $\rho_i$ agent $i$'s prior, and $T_i^0$ the types without evidence; every
cutoff below is for $\rho_i$ and $v_i$. Then, for every agent $i$:

1. there is a unique cutoff $v_i^*$ for $C(c) = T_i^0 \cup \{t_i : v_i(t_i) \le c\}$;
2. if $T_i^+$ is nonempty, there is a unique cutoff $v_i^+$ for
   $(T_i^+ \cap T_i^0) \cup \{t_i \in T_i^+ \setminus T_i^0 : v_i(t_i) \le c\}$;
3. if $T_i^-$ is nonempty, there is a unique cutoff $v_i^-$ for
   $(T_i^- \cap T_i^0) \cup \{t_i \in T_i^- \setminus T_i^0 : v_i(t_i) \ge c\}$;
4. if $T_i^0$ is nonempty, there is a unique cutoff for
   $T_i^0 \cup \{t_i \in T_i^- \setminus T_i^0 : v_i(t_i) \ge c\} \cup
   \{t_i \in T_i^+ \setminus T_i^0 : v_i(t_i) \le c\}$;
5. under type-independent utility, the cutoffs of this last family are those of the first.

Source: derived here, for Theorem 2 and Lemma 1 of E. Ben-Porath, E. Dekel and B. L. Lipman,
"Mechanisms with evidence: commitment and robustness", *Econometrica* 87(2) (2019), 529–566 (read in
the typeset article as posted by E. Dekel), Section 3.1, Theorem 2 (p. 540) and Lemma 1 (p. 542),
which are stated there for Dye evidence and simple type dependence, Lemma 1 without the nonemptiness
conditions. -/
theorem exists_unique_cutoffs (β : ∀ i, T i → ℝ) (i : ι) :
    (∃! c, IsCutoff (M.ρ i) (M.weight β i)
      (fun c => M.noEvidenceTypes i ∪ {t | M.weight β i t ≤ c}) c) ∧
    ((posTypes β i).Nonempty → ∃! c, IsCutoff (M.ρ i) (M.weight β i)
      (fun c => (posTypes β i ∩ M.noEvidenceTypes i) ∪
        {t | t ∈ posTypes β i \ M.noEvidenceTypes i ∧ M.weight β i t ≤ c}) c) ∧
    ((negTypes β i).Nonempty → ∃! c, IsCutoff (M.ρ i) (M.weight β i)
      (fun c => (negTypes β i ∩ M.noEvidenceTypes i) ∪
        {t | t ∈ negTypes β i \ M.noEvidenceTypes i ∧ c ≤ M.weight β i t}) c) ∧
    ((M.noEvidenceTypes i).Nonempty → ∃! c, IsCutoff (M.ρ i) (M.weight β i)
      (fun c => M.noEvidenceTypes i ∪
        {t | t ∈ negTypes β i \ M.noEvidenceTypes i ∧ c ≤ M.weight β i t} ∪
        {t | t ∈ posTypes β i \ M.noEvidenceTypes i ∧ M.weight β i t ≤ c}) c) ∧
    (IsTypeIndependent β → ∀ c,
      IsCutoff (M.ρ i) (M.weight β i)
        (fun c => M.noEvidenceTypes i ∪
          {t | t ∈ negTypes β i \ M.noEvidenceTypes i ∧ c ≤ M.weight β i t} ∪
          {t | t ∈ posTypes β i \ M.noEvidenceTypes i ∧ M.weight β i t ≤ c}) c ↔
      IsCutoff (M.ρ i) (M.weight β i)
        (fun c => M.noEvidenceTypes i ∪ {t | M.weight β i t ≤ c}) c) := by
  set v := M.weight β i
  set T0 := M.noEvidenceTypes i
  set Tp := posTypes β i
  set Tn := negTypes β i
  have hρ := M.ρ_pos i
  have hTn : Tn = Tpᶜ := rfl
  refine ⟨?_, fun hp => ?_, fun hn => ?_, fun h0 => ?_, fun hind c => ?_⟩
  · have hset : (fun c => T0 ∪ {t | v t ≤ c}) = cutoffSet v T0 univ ∅ := by
      funext c; ext t; simp [cutoffSet]
    rw [hset]
    refine exists_unique_isCutoff_cutoffSet hρ ?_
    by_cases h0 : T0.Nonempty
    · exact Or.inl h0
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      by_contra hT
      rw [Set.not_nonempty_iff_eq_empty, Set.univ_eq_empty_iff] at hT
      have := M.sum_ρ i
      rw [Finset.univ_eq_empty, Finset.sum_empty] at this
      exact zero_ne_one this
  · have hset : (fun c => (Tp ∩ T0) ∪ {t | t ∈ Tp \ T0 ∧ v t ≤ c}) =
        cutoffSet v (Tp ∩ T0) (Tp \ T0) ∅ := by
      funext c; ext t; simp [cutoffSet]
    rw [hset]
    refine exists_unique_isCutoff_cutoffSet hρ ?_
    by_cases hK : (Tp ∩ T0).Nonempty
    · exact Or.inl hK
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      obtain ⟨t, ht⟩ := hp
      exact ⟨t, ht, fun ht0 => hK ⟨t, ht, ht0⟩⟩
  · have hset : (fun c => (Tn ∩ T0) ∪ {t | t ∈ Tn \ T0 ∧ c ≤ v t}) =
        cutoffSet v (Tn ∩ T0) ∅ (Tn \ T0) := by
      funext c; ext t; simp [cutoffSet]
    rw [hset]
    refine exists_unique_isCutoff_cutoffSet hρ ?_
    by_cases hK : (Tn ∩ T0).Nonempty
    · exact Or.inl hK
    · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      obtain ⟨t, ht⟩ := hn
      exact ⟨t, ht, fun ht0 => hK ⟨t, ht, ht0⟩⟩
  · have hset : (fun c => T0 ∪ {t | t ∈ Tn \ T0 ∧ c ≤ v t} ∪ {t | t ∈ Tp \ T0 ∧ v t ≤ c}) =
        cutoffSet v T0 (Tp \ T0) (Tn \ T0) := by
      funext c; ext t; simp only [cutoffSet, Set.mem_union, Set.mem_ofPred_eq]; tauto
    rw [hset]
    exact exists_unique_isCutoff_cutoffSet hρ (Or.inl h0)
  · have hTp : Tp = univ := by
      have := hind i
      rw [show negTypes β i = Tpᶜ from rfl, Set.compl_empty_iff] at this
      exact this
    have hset : (fun c => T0 ∪ {t | t ∈ Tn \ T0 ∧ c ≤ v t} ∪ {t | t ∈ Tp \ T0 ∧ v t ≤ c}) =
        fun c => T0 ∪ {t | v t ≤ c} := by
      funext c; ext t
      simp only [hTn, hTp, Set.compl_univ, Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff,
        Set.mem_univ, true_and, Set.mem_empty_iff_false, false_and, or_false]
      tauto
    rw [hset]

end Environment

end Domains.Economics.MechanismDesign.MechanismsWithEvidence
