/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.StochasticChoice.LuceRule
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Luce's choice axiom characterizes the Luce rule on every set of options

A random choice rule (`IsRandomChoiceRule`) gives, for every finite nonempty menu $A$ of options
and every finite set $B$, the probability $\rho(B, A)$ of choosing an option of $B$ from $A$. It is
a Luce rule (`IsLuceRule`) when every option $s$ has a value $v(s) > 0$ with
$\rho(\{s\}, A) = v(s) / \sum_{t \in A} v(t)$. Luce's choice axiom asks that choosing $s$ from a
menu $B$ be choosing an option of a smaller menu $A \ni s$ from $B$ and then $s$ from $A$:
$\rho(\{s\}, B) = \rho(\{s\}, A) \rho(A, B)$ for all menus $A \subseteq B$.

For a random choice rule with positive probabilities on the finite nonempty menus of a set of
options, finite or not, the rule is a Luce rule exactly when it satisfies the choice axiom, and
exactly when the odds $\rho(\{s\}, A) / \rho(\{t\}, A)$ of two options do not depend on the menu $A$
that contains them. The value of an option can be taken to be its odds against one fixed option.
Every Luce rule has positive probabilities and satisfies the axiom. If the set of options is empty,
every rule is a Luce rule. Positivity cannot be dropped: on a linearly ordered set of options,
choosing the largest option of the menu satisfies the axiom and is no Luce rule as soon as there are
two options.

Under richness, `satisfiesIndependence_iff_isLuceRule` proves that the independence condition of
Gul, Natenzon and Pesendorfer holds exactly for the Luce rules, with values unique up to a positive
factor. The choice axiom here needs neither richness nor infinitely many options, but it needs
positive probabilities.

* `SatisfiesChoiceAxiom`: Luce's choice axiom.
* `satisfiesChoiceAxiom_of_isLuceRule`: a Luce rule satisfies the axiom and has positive
  probabilities.
* `isLuceRule_iff_satisfiesChoiceAxiom`: with positive probabilities, a Luce rule exactly when the
  axiom holds.
* `satisfiesChoiceAxiom_iff_ratio`: with positive probabilities, the axiom exactly when the odds of
  two options do not depend on the menu.
* `chooseMax`, `chooseMax_not_isLuceRule`: choosing the largest option satisfies the axiom and is
  no Luce rule.

**Reading.** For three options of values $3$, $2$ and $1$, the first is chosen from all three with
probability $1/2$, from the first two with probability $3/5$, and one of the first two is chosen
from all three with probability $5/6$; indeed $1/2 = (3/5)(5/6)$.
-/

@[expose] public section

namespace Domains.Economics.StochasticChoice

section Axiom

variable {S : Type*} [DecidableEq S] {ρ : Finset S → Finset S → ℝ}

/-- **Luce's choice axiom.** Let $S$ be a set of options, and let $\rho$ assign a real number
$\rho(A, B)$ to every pair of finite sets $A, B \subseteq S$. Menus are finite sets of options, and
$\rho(A, B)$ is the probability that the choice from the menu $B$ lies in $A$. Then $\rho$
satisfies the choice axiom if $\rho(\{s\}, B) = \rho(\{s\}, A) \rho(A, B)$ for all finite sets
$A \subseteq B \subseteq S$ and every $s \in A$: choosing $s$ from $B$ is choosing an option of $A$
from $B$ and then $s$ from $A$.

Source: R. D. Luce, Individual Choice Behavior: A Theoretical Analysis, Wiley (1959), the choice
axiom; here for the finite subsets of $S$. -/
def SatisfiesChoiceAxiom (ρ : Finset S → Finset S → ℝ) : Prop :=
  ∀ A B : Finset S, A ⊆ B → ∀ s ∈ A, ρ {s} B = ρ {s} A * ρ A B

-- The probability of choosing from a set is the sum of the probabilities of its options.
private theorem apply_eq_sum (hρ : IsRandomChoiceRule ρ) {A : Finset S} (hA : A.Nonempty)
    (B : Finset S) : ρ B A = ∑ s ∈ B, ρ {s} A := by
  induction B using Finset.induction_on with
  | empty =>
    have h := hρ.add ∅ ∅ A hA (Finset.disjoint_empty_left _)
    simp only [Finset.empty_union] at h
    simp only [Finset.sum_empty]
    linarith
  | insert a B ha ih =>
    rw [Finset.insert_eq, hρ.add _ _ A hA (Finset.disjoint_singleton_left.2 ha), ih,
      ← Finset.insert_eq, Finset.sum_insert ha]

-- The probabilities of the options of a menu add up to one.
private theorem sum_apply_self (hρ : IsRandomChoiceRule ρ) {A : Finset S} (hA : A.Nonempty) :
    ∑ s ∈ A, ρ {s} A = 1 := by
  rw [← apply_eq_sum hρ hA, hρ.self A hA]

/-- **For a random choice rule on the finite nonempty menus of a set of options, every Luce rule has
positive probabilities and satisfies Luce's choice axiom.** Here $\rho$ is a random choice rule on
the finite subsets of $S$, and a Luce rule has values $v(s) > 0$ with
$\rho(\{s\}, A) = v(s) / \sum_{t \in A} v(t)$ for every finite menu $A$ and every $s \in A$. Then
$\rho(\{s\}, A) > 0$ for every $s \in A$, and $\rho(\{s\}, B) = \rho(\{s\}, A) \rho(A, B)$ for all
finite menus $A \subseteq B$ and every $s \in A$.

Source: in substance, R. D. Luce, Individual Choice Behavior: A Theoretical Analysis, Wiley (1959).
-/
theorem satisfiesChoiceAxiom_of_isLuceRule (hρ : IsRandomChoiceRule ρ) (h : IsLuceRule ρ) :
    SatisfiesChoiceAxiom ρ ∧ ∀ (A : Finset S) (s : S), s ∈ A → 0 < ρ {s} A := by
  obtain ⟨v, hv, hrep⟩ := h
  have hV : ∀ (A : Finset S) (s : S), s ∈ A → 0 < ∑ t ∈ A, v t := fun A s hs =>
    Finset.sum_pos (fun t _ => hv t) ⟨s, hs⟩
  refine ⟨fun A B hAB s hs => ?_, fun A s hs => by
    rw [hrep A s hs]
    exact div_pos (hv s) (hV A s hs)⟩
  have hB : B.Nonempty := ⟨s, hAB hs⟩
  rw [apply_eq_sum hρ hB A, Finset.sum_congr rfl fun u hu => hrep B u (hAB hu), hrep B s (hAB hs),
    hrep A s hs, ← Finset.sum_div]
  have h1 := (hV A s hs).ne'
  have h2 := (hV B s (hAB hs)).ne'
  field_simp

/-- **For a random choice rule with positive probabilities on the finite nonempty menus of a set of
options, Luce's choice axiom holds exactly when the odds of two options of a menu do not depend on
the menu.** Here $\rho$ is a random choice rule on the finite subsets of $S$ with
$\rho(\{s\}, A) > 0$ for every finite menu $A$ and every $s \in A$. The condition on the odds is
$\rho(\{s\}, A) / \rho(\{t\}, A) = \rho(\{s\}, \{s, t\}) / \rho(\{t\}, \{s, t\})$ for every finite
menu $A$ and all $s, t \in A$.

Source: derived here. -/
theorem satisfiesChoiceAxiom_iff_ratio (hρ : IsRandomChoiceRule ρ)
    (hpos : ∀ (A : Finset S) (s : S), s ∈ A → 0 < ρ {s} A) :
    SatisfiesChoiceAxiom ρ ↔ ∀ (A : Finset S) (s t : S), s ∈ A → t ∈ A →
      ρ {s} A / ρ {t} A = ρ {s} {s, t} / ρ {t} {s, t} := by
  constructor
  · intro h A s t hs ht
    have hsub : ({s, t} : Finset S) ⊆ A :=
      Finset.insert_subset hs (Finset.singleton_subset_iff.2 ht)
    have h1 := h {s, t} A hsub s (Finset.mem_insert_self _ _)
    have h2 := h {s, t} A hsub t (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hX : ρ {s, t} A ≠ 0 := by
      intro h0
      have := hpos A s hs
      rw [h1, h0, mul_zero] at this
      exact lt_irrefl _ this
    rw [h1, h2, mul_div_mul_right _ _ hX]
  · intro h A B hAB s hs
    have hB : B.Nonempty := ⟨s, hAB hs⟩
    have hA : A.Nonempty := ⟨s, hs⟩
    -- every option of a menu is chosen a fixed multiple of `s`
    set R : S → ℝ := fun u => ρ {u} {u, s} / ρ {s} {u, s} with hR
    have hmul : ∀ (C : Finset S), s ∈ C → ∀ u ∈ C, ρ {u} C = R u * ρ {s} C := by
      intro C hsC u huC
      have := h C u s huC hsC
      have hne := (hpos C s hsC).ne'
      change ρ {u} C = ρ {u} {u, s} / ρ {s} {u, s} * ρ {s} C
      rw [← this]
      field_simp
    have hsumA : ρ {s} A * ∑ u ∈ A, R u = 1 := by
      rw [← sum_apply_self hρ hA, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u hu => by rw [hmul A hs u hu, mul_comm]
    rw [apply_eq_sum hρ hB A, Finset.sum_congr rfl fun u hu => hmul B (hAB hs) u (hAB hu),
      ← Finset.sum_mul]
    linear_combination (-ρ {s} B) * hsumA

/-- **For a random choice rule with positive probabilities on the finite nonempty menus of a set of
options, finite or not, the rule is a Luce rule exactly when it satisfies Luce's choice axiom.**
Here $\rho$ is a random choice rule on the finite subsets of $S$ with $\rho(\{s\}, A) > 0$ for every
finite menu $A$ and every $s \in A$. The rule is a Luce rule when there are values $v(s) > 0$ with
$\rho(\{s\}, A) = v(s) / \sum_{t \in A} v(t)$, and the choice axiom is
$\rho(\{s\}, B) = \rho(\{s\}, A) \rho(A, B)$ for all finite menus $A \subseteq B$ and every
$s \in A$. For a fixed option $s_0$ the values can be taken to be
$v(s) = \rho(\{s\}, \{s, s_0\}) / \rho(\{s_0\}, \{s, s_0\})$. If $S$ is empty, every rule is a Luce
rule.

Source: in substance, R. D. Luce, Individual Choice Behavior: A Theoretical Analysis, Wiley (1959),
for the representation; derived here for every set of options, finite or not. -/
theorem isLuceRule_iff_satisfiesChoiceAxiom (hρ : IsRandomChoiceRule ρ)
    (hpos : ∀ (A : Finset S) (s : S), s ∈ A → 0 < ρ {s} A) :
    IsLuceRule ρ ↔ SatisfiesChoiceAxiom ρ := by
  refine ⟨fun h => (satisfiesChoiceAxiom_of_isLuceRule hρ h).1, fun h => ?_⟩
  have hrat := (satisfiesChoiceAxiom_iff_ratio hρ hpos).1 h
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · exact ⟨fun _ => 1, fun _ => one_pos, fun _ s _ => isEmptyElim s⟩
  -- the value of an option is its odds against `s₀`
  set v : S → ℝ := fun u => ρ {u} {u, s₀} / ρ {s₀} {u, s₀} with hv
  have hvpos : ∀ u, 0 < v u := fun u =>
    div_pos (hpos _ u (Finset.mem_insert_self _ _))
      (hpos _ s₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  -- in every menu that contains `s₀`, the probability of an option is its value times that of `s₀`
  have hval : ∀ (C : Finset S), s₀ ∈ C → ∀ u ∈ C, ρ {u} C = v u * ρ {s₀} C := by
    intro C h0 u hu
    have := hrat C u s₀ hu h0
    have hne := (hpos C s₀ h0).ne'
    change ρ {u} C = ρ {u} {u, s₀} / ρ {s₀} {u, s₀} * ρ {s₀} C
    rw [← this]
    field_simp
  refine ⟨v, hvpos, fun A s hs => ?_⟩
  have hA : A.Nonempty := ⟨s, hs⟩
  -- the probabilities in `A` are proportional to the values
  have hprop : ∀ u ∈ A, ρ {u} A * v s = ρ {s} A * v u := by
    intro u hu
    set C := insert s₀ A with hC
    have huC : u ∈ C := Finset.mem_insert_of_mem hu
    have hsC : s ∈ C := Finset.mem_insert_of_mem hs
    have h0C : s₀ ∈ C := Finset.mem_insert_self _ _
    have hr1 := hrat A u s hu hs
    have hr2 := hrat C u s huC hsC
    have hneA := (hpos A s hs).ne'
    have hneC := (hpos C s hsC).ne'
    have hne0 := (hpos C s₀ h0C).ne'
    have hAC : ρ {u} A * ρ {s} C = ρ {s} A * ρ {u} C := by
      rw [← hr2] at hr1
      field_simp at hr1
      linarith
    rw [hval C h0C u huC, hval C h0C s hsC] at hAC
    have : (ρ {u} A * v s - ρ {s} A * v u) * ρ {s₀} C = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact absurd h1 hne0
  have hsum : ρ {s} A * ∑ u ∈ A, v u = v s := by
    rw [Finset.mul_sum, ← Finset.sum_congr rfl hprop, ← Finset.sum_mul, sum_apply_self hρ hA,
      one_mul]
  have hVpos : 0 < ∑ u ∈ A, v u := Finset.sum_pos (fun u _ => hvpos u) hA
  rw [eq_div_iff hVpos.ne', hsum]

end Axiom

section Example

variable {S : Type*}

/-- **The rule that chooses the largest option.** On a linearly ordered set $S$ of options,
$\rho(B, A)$ is $1$ when the largest option of the nonempty finite menu $A$ lies in $B$ and $0$
otherwise, and $\rho(B, \emptyset) = 0$.

Source: derived here. -/
noncomputable def chooseMax [LinearOrder S] (B A : Finset S) : ℝ :=
  if h : A.Nonempty then (if A.max' h ∈ B then 1 else 0) else 0

/-- **On a linearly ordered set of options with two options or more, the rule that chooses the
largest option of each finite nonempty menu is a random choice rule that satisfies Luce's choice
axiom and is no Luce rule.** So the hypothesis of positive probabilities cannot be dropped from the
characterization of Luce rules by the choice axiom: here the probability of every option other than
the largest is $0$.

Source: derived here. -/
theorem chooseMax_not_isLuceRule [LinearOrder S] {s t : S} (hst : s ≠ t) :
    IsRandomChoiceRule (chooseMax (S := S)) ∧ SatisfiesChoiceAxiom (chooseMax (S := S)) ∧
      ¬ IsLuceRule (chooseMax (S := S)) := by
  have hrcr : IsRandomChoiceRule (chooseMax (S := S)) := by
    refine ⟨fun B A hA => ?_, fun B A hA => ?_, fun B C A hA hBC => ?_, fun A hA => ?_⟩
    · unfold chooseMax
      split_ifs <;> norm_num
    · unfold chooseMax
      split_ifs <;> norm_num
    · unfold chooseMax
      rw [dite_eq_left hA, dite_eq_left hA, dite_eq_left hA]
      by_cases hb : A.max' hA ∈ B
      · have hc : A.max' hA ∉ C := Finset.disjoint_left.1 hBC hb
        simp [hb, hc]
      · by_cases hc : A.max' hA ∈ C <;> simp [hb, hc]
    · unfold chooseMax
      rw [dite_eq_left hA, ite_eq_left (A.max'_mem hA)]
  refine ⟨hrcr, fun A B hAB x hx => ?_, fun hL => ?_⟩
  · have hA : A.Nonempty := ⟨x, hx⟩
    have hB : B.Nonempty := ⟨x, hAB hx⟩
    unfold chooseMax
    rw [dite_eq_left hB, dite_eq_left hA, dite_eq_left hB]
    by_cases hm : B.max' hB ∈ A
    · have heq : A.max' hA = B.max' hB :=
        le_antisymm (Finset.max'_subset hA hAB) (Finset.le_max' A _ hm)
      rw [heq, ite_eq_left hm, mul_one]
    · rw [ite_eq_right hm, mul_zero, ite_eq_right]
      intro h
      rw [Finset.mem_singleton] at h
      exact hm (h ▸ hx)
  · have hpos := (satisfiesChoiceAxiom_of_isLuceRule hrcr hL).2
    have hne : ({s, t} : Finset S).Nonempty := ⟨s, Finset.mem_insert_self _ _⟩
    have hs : s ∈ ({s, t} : Finset S) := Finset.mem_insert_self _ _
    have ht : t ∈ ({s, t} : Finset S) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    by_cases hm : ({s, t} : Finset S).max' hne = s
    · have h0 := hpos {s, t} t ht
      unfold chooseMax at h0
      rw [dite_eq_left hne, ite_eq_right (by rw [Finset.mem_singleton, hm]; exact hst)] at h0
      exact lt_irrefl _ h0
    · have h0 := hpos {s, t} s hs
      unfold chooseMax at h0
      rw [dite_eq_left hne, ite_eq_right (by rw [Finset.mem_singleton]; exact hm)] at h0
      exact lt_irrefl _ h0

end Example

end Domains.Economics.StochasticChoice
