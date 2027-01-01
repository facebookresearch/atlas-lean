/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# Costly search: reservation prices and the optimal opening rule

There are finitely many boxes (models, prompts, candidates). Opening box `i` costs `c_i` and shows
a value `V_i` with a known finite law; the boxes are independent and opened one at a time, and one
may stop at any time and keep the best value in hand. In which order should the boxes be opened,
and when should one stop?

* `existsUnique_index`: for `c_i > 0` there is exactly one index `σ_i` with
  `E (V_i - σ_i)⁺ = c_i`; equivalently `E max(σ_i, V_i) - c_i = σ_i`, so `σ_i` is the value in
  hand at which one is indifferent between keeping it and opening the box.
* `policyValue_le_capValue`: when every `σ_i` solves `E (V_i - σ_i)⁺ = c_i`, every policy
  (`policyValue`) is worth at most the capped value `U(S, x)` (`capValue`), computed box by box from
  `max(x, min(V_i, σ_i))`. For nonempty `S` it stands for the expectation of `max(x, max_{i ∈ S}
  min(V_i, σ_i))` for independent boxes.
* `policyValue_index`: under the same condition, opening a closed box with the largest index while
  it exceeds the value in hand, and stopping otherwise (`IsIndexPolicy`), is worth exactly `U(S,
  x)`, so it is optimal among the policies that choose from the closed boxes and the value in hand.
  This rule is that of Weitzman (1979).

The proof is an induction on the set of closed boxes, without paths. For a closed box `i`, write `T`
for the other closed boxes. Since `c_i = E (V_i - σ_i)⁺` and `U(T, ·)` is nondecreasing and
`1`-Lipschitz, `U(T, max(x, v)) - (v - σ_i)⁺ ≤ U(T, max(x, min(v, σ_i)))` for every value `v`, so
opening `i` is worth at most `U(S, x)`. With continuation value `U`, equality holds when `σ_i` is at
least the value in hand and every other closed box’s index, because `U(T, y) = y` when `y` is at
least every index of `T`.

## References

* M. L. Weitzman, *Optimal Search for the Best Alternative*, Econometrica 47(3), 1979, 641–654 (not
  read; unverified): sections "The Optimal Strategy" and "Proof of Optimality".
* R. Kleinberg, B. Waggoner and E. G. Weyl, *Descending Price Optimally Coordinates Search*, ACM
  Conference on Economics and Computation (EC), 2016 (not read; unverified).
-/

@[expose] public section

open Finset MathlibExt.Probability.FiniteProbability

namespace Cslib.MachineLearning.Bandit.CostlySearch

variable {ι Ω : Type*} [DecidableEq ι] [Fintype Ω]

/-! ### The index of a box -/

-- Expectations are monotone for nonnegative weights.
private theorem expectation_mono {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) {X Y : Ω → ℝ}
    (h : ∀ ω, X ω ≤ Y ω) : expectation q X ≤ expectation q Y :=
  sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h ω) (hq ω)

-- `E (w - σ)⁺` does not increase with `σ`.
private theorem posPart_antitone {q w : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) {a b : ℝ} (hab : a ≤ b) :
    expectation q (fun ω ↦ max (w ω - b) 0) ≤ expectation q (fun ω ↦ max (w ω - a) 0) :=
  expectation_mono hq fun ω ↦ max_le_max_right 0 (by linarith)

/-- **Every box with a positive cost and a finite law has a unique index, the value in hand at which
one is indifferent between keeping it and opening the box.** Let $\Omega$ be a finite set,
$q(\omega) \ge 0$ weights with $\sum_\omega q(\omega) = 1$, $w(\omega)$ the value of the box, $c >
0$ the cost of opening it, and $E$ the expectation under $q$; write $t^+ = \max(t, 0)$.

1. There is exactly one real number $\sigma$ with $E (w - \sigma)^+ = c$.
2. For every real number $\sigma$: $E (w - \sigma)^+ = c$ if and only if
   $E \max(\sigma, w) - c = \sigma$, that is, opening the box with $\sigma$ in hand and keeping the
   larger value is worth exactly $\sigma$.

Source: item 1 for $c > 0$, the existence and uniqueness of the reservation price, and the
indifference reading of item 2 are in M. L. Weitzman, *Optimal Search for the Best Alternative*,
Econometrica 47(3), 1979, 641–654, sections "The Optimal Strategy" and "Proof of Optimality" (not
read; unverified). Here the law is finite. -/
theorem existsUnique_index {q w : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1) {c : ℝ}
    (hc : 0 < c) :
    (∃! σ : ℝ, expectation q (fun ω ↦ max (w ω - σ) 0) = c) ∧
    ∀ σ : ℝ, expectation q (fun ω ↦ max (w ω - σ) 0) = c ↔
      expectation q (fun ω ↦ max σ (w ω)) - c = σ := by
  set g : ℝ → ℝ := fun σ ↦ expectation q (fun ω ↦ max (w ω - σ) 0) with hg
  -- `E max(σ, w) = σ + E (w - σ)⁺`.
  have hmax : ∀ σ, expectation q (fun ω ↦ max σ (w ω)) = σ + g σ := by
    intro σ
    have e : ∀ ω, max σ (w ω) = σ + max (w ω - σ) 0 := fun ω ↦ by
      rcases le_total σ (w ω) with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    simp only [e, hg]
    rw [expectation_add, expectation_const hq1]
  refine ⟨?_, fun σ ↦ by rw [hmax σ]; constructor <;> intro h <;> linarith⟩
  have hcont : Continuous g := by
    simp only [hg, expectation]
    exact continuous_finsetSum _ fun ω _ ↦
      continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)
  -- A point where `g ≥ c` and a point where `g = 0`.
  set a := expectation q w - c
  have hga : c ≤ g a := by
    have : expectation q (fun ω ↦ w ω - a) ≤ g a :=
      expectation_mono hq fun ω ↦ le_max_left _ _
    rw [expectation_sub, expectation_const hq1] at this
    simp only [a] at this
    linarith
  set b := ∑ ω, |w ω|
  have hgb : g b = 0 := by
    simp only [hg, expectation]
    refine sum_eq_zero fun ω _ ↦ ?_
    have : w ω ≤ b := (le_abs_self _).trans (single_le_sum (f := fun ω ↦ |w ω|)
      (fun _ _ ↦ abs_nonneg _) (mem_univ ω))
    rw [max_eq_right (by linarith), mul_zero]
  have hab : a ≤ b := by
    by_contra h
    have : g a ≤ g b := posPart_antitone (w := w) hq (le_of_lt (not_le.1 h))
    linarith
  -- Strict decrease where `g` is positive.
  have hstrict : ∀ s t, s < t → 0 < g t → g t < g s := by
    intro s t hst hpos
    obtain ⟨ω₀, hω₀⟩ : ∃ ω, 0 < q ω ∧ t < w ω := by
      by_contra hno
      push Not at hno
      have : g t = 0 := by
        simp only [hg, expectation]
        refine sum_eq_zero fun ω _ ↦ ?_
        rcases lt_or_eq_of_le (hq ω) with h | h
        · rw [max_eq_right (by linarith [hno ω h]), mul_zero]
        · rw [← h, zero_mul]
      linarith
    simp only [hg, expectation]
    refine sum_lt_sum (fun ω _ ↦ mul_le_mul_of_nonneg_left
      (max_le_max_right 0 (by linarith)) (hq ω)) ⟨ω₀, mem_univ _, ?_⟩
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    nlinarith [hω₀.1]
  obtain ⟨σ, hσ, hgσ⟩ := intermediate_value_Icc' hab hcont.continuousOn ⟨by linarith, hga⟩
  refine ⟨σ, hgσ, fun τ hτ ↦ ?_⟩
  rcases lt_trichotomy τ σ with h | h | h
  · have := hstrict τ σ h (by rw [hgσ]; exact hc)
    simp only [g] at this hgσ
    linarith
  · exact h
  · have := hstrict σ τ h (by simp only [g]; rw [hτ]; exact hc)
    simp only [g] at this hgσ
    linarith


/-! ### Policies and the capped value -/

/-- **Value of a policy for opening costly boxes.** Let $\iota$ be a set of boxes and $\Omega$ a
finite set; box $i$ has real weights $p_i(\omega)$ and values $v_i(\omega)$, and $E_i f =
\sum_\omega p_i(\omega) f(\omega)$. A policy $\pi$ maps a finite set $S$ of closed boxes and a value
$x$ in hand either to stop or to a box. The value of $\pi$, with costs $c_i$, is defined by
recursion on the size of $S$: $V_\pi(S, x) = x$ if $\pi$ stops at $(S, x)$ or names a box outside
$S$, and $V_\pi(S, x) = -c_i + E_i V_\pi(S \setminus \{i\}, \max(x, v_i))$ if it names $i \in S$.

Source: introduced here. -/
noncomputable def policyValue (p v : ι → Ω → ℝ) (c : ι → ℝ) (π : Finset ι → ℝ → Option ι)
    (S : Finset ι) (x : ℝ) : ℝ :=
  match π S x with
  | none => x
  | some i =>
    if _hi : i ∈ S then
      -c i + expectation (p i) fun ω ↦ policyValue p v c π (S.erase i) (max x (v i ω))
    else x
termination_by S.card
decreasing_by exact card_erase_lt_of_mem ‹i ∈ S›

/-- **Capped value of a set of costly boxes.** Let $\iota$ be a set of boxes and $\Omega$ a finite
set; box $i$ has real weights $p_i(\omega)$ and values $v_i(\omega)$, and $E_i f = \sum_\omega
p_i(\omega) f(\omega)$. For real numbers $\sigma_i$, the capped value is defined by recursion on the
size of $S$: $U(\emptyset, x) = x$, and for a nonempty $S$, $U(S, x) = E_i U(S \setminus \{i\},
\max(x, \min(v_i, \sigma_i)))$, where $i \in S$ is one box chosen once for each nonempty $S$.

Source: introduced here. -/
noncomputable def capValue (p v : ι → Ω → ℝ) (σ : ι → ℝ) (S : Finset ι) (x : ℝ) : ℝ :=
  if h : S.Nonempty then
    expectation (p h.choose) fun ω ↦
      capValue p v σ (S.erase h.choose) (max x (min (v h.choose ω) (σ h.choose)))
  else x
termination_by S.card
decreasing_by exact card_erase_lt_of_mem h.choose_spec

/-- **Index policy for opening costly boxes.** Let $\iota$ be a set of boxes with real indices
$\sigma_i$. A policy $\pi$ maps a finite set $S$ of closed boxes and a value $x$ in hand either to
stop or to a box. It is an index policy when, for every finite $S$ and every $x$, it stops if
$\sigma_j \le x$ for every $j \in S$, and otherwise names a box $i \in S$ with $\sigma_j \le
\sigma_i$ for every $j \in S$. In particular it stops when $S$ is empty.

Source: the reservation-price rule (Pandora's rule) of M. L. Weitzman, *Optimal Search for the Best
Alternative*, Econometrica 47(3), 1979, 641–654, section "The Optimal Strategy" (not read;
unverified), expressed here as a predicate on policies with arbitrary real indices. -/
def IsIndexPolicy (σ : ι → ℝ) (π : Finset ι → ℝ → Option ι) : Prop :=
  ∀ S x, ((∀ j ∈ S, σ j ≤ x) → π S x = none) ∧
    ((∃ j ∈ S, x < σ j) → ∃ i ∈ S, π S x = some i ∧ ∀ j ∈ S, σ j ≤ σ i)

/-- **The capped value of no box is the value in hand.** Let $\iota$ be a set of boxes and $\Omega$
a finite set; box $i$ has real weights $p_i(\omega)$ and values $v_i(\omega)$, and $E_i f =
\sum_\omega p_i(\omega) f(\omega)$. For real numbers $\sigma_i$, the capped value is defined by
recursion on the size of $S$: $U(\emptyset, x) = x$, and for a nonempty $S$, $U(S, x) = E_i U(S
\setminus \{i\}, \max(x, \min(v_i, \sigma_i)))$, where $i \in S$ is one box chosen once for each
nonempty $S$. Then $U(\emptyset, x) = x$ for every real $x$.

Source: derived here. -/
theorem capValue_empty (p v : ι → Ω → ℝ) (σ : ι → ℝ) (x : ℝ) :
    capValue p v σ ∅ x = x := by
  rw [capValue]; simp

/-- **A policy that stops keeps the value in hand.** Let $\iota$ be a set of boxes and $\Omega$ a
finite set; box $i$ has real weights $p_i(\omega)$ and values $v_i(\omega)$, and $E_i f =
\sum_\omega p_i(\omega) f(\omega)$. A policy $\pi$ maps a finite set $S$ of closed boxes and a value
$x$ in hand either to stop or to a box. The value of $\pi$, with costs $c_i$, is defined by
recursion on the size of $S$: $V_\pi(S, x) = x$ if $\pi$ stops at $(S, x)$ or names a box outside
$S$, and $V_\pi(S, x) = -c_i + E_i V_\pi(S \setminus \{i\}, \max(x, v_i))$ if it names $i \in S$. If
$\pi$ stops at $(S, x)$, then $V_\pi(S, x) = x$.

Source: derived here. -/
theorem policyValue_of_none (p v : ι → Ω → ℝ) (c : ι → ℝ) {π : Finset ι → ℝ → Option ι}
    {S : Finset ι} {x : ℝ} (h : π S x = none) : policyValue p v c π S x = x := by
  rw [policyValue, h]

/-- **A policy that opens a closed box pays its cost and keeps the larger value.** Let $\iota$ be a
set of boxes and $\Omega$ a finite set; box $i$ has real weights $p_i(\omega)$ and values
$v_i(\omega)$, and $E_i f = \sum_\omega p_i(\omega) f(\omega)$. A policy $\pi$ maps a finite set $S$
of closed boxes and a value $x$ in hand either to stop or to a box. The value of $\pi$, with costs
$c_i$, is defined by recursion on the size of $S$: $V_\pi(S, x) = x$ if $\pi$ stops at $(S, x)$ or
names a box outside $S$, and $V_\pi(S, x) = -c_i + E_i V_\pi(S \setminus \{i\}, \max(x, v_i))$ if it
names $i \in S$. If $\pi$ names the box $i$ at $(S, x)$ and $i \in S$, then $V_\pi(S, x) = -c_i +
E_i V_\pi(S \setminus \{i\}, \max(x, v_i))$.

Source: derived here. -/
theorem policyValue_of_some (p v : ι → Ω → ℝ) (c : ι → ℝ) {π : Finset ι → ℝ → Option ι}
    {S : Finset ι} {x : ℝ} {i : ι} (h : π S x = some i) (hi : i ∈ S) :
    policyValue p v c π S x =
      -c i + expectation (p i) fun ω ↦ policyValue p v c π (S.erase i) (max x (v i ω)) := by
  rw [policyValue, h]
  simp only [hi, dite_true]

-- One step of the box-by-box value, at the chosen box.
private theorem capValue_nonempty (p v : ι → Ω → ℝ) (σ : ι → ℝ) {S : Finset ι} (h : S.Nonempty)
    (x : ℝ) : capValue p v σ S x = expectation (p h.choose) fun ω ↦
      capValue p v σ (S.erase h.choose) (max x (min (v h.choose ω) (σ h.choose))) := by
  rw [capValue]
  simp only [h, ↓reduceDIte]

-- The box-by-box value does not depend on the order: any closed box may be conditioned on first.
private theorem capValue_eq_of_mem (p v : ι → Ω → ℝ) (σ : ι → ℝ) :
    ∀ n (S : Finset ι), S.card = n → ∀ i ∈ S, ∀ x, capValue p v σ S x =
      expectation (p i) fun ω ↦ capValue p v σ (S.erase i) (max x (min (v i ω) (σ i))) := by
  intro n
  induction n with
  | zero => intro S hS i hi; simp [card_eq_zero.1 hS] at hi
  | succ n ih =>
    intro S hS i hi x
    have hne : S.Nonempty := ⟨i, hi⟩
    rw [capValue_nonempty p v σ hne]
    set m := hne.choose with hm
    have hmS : m ∈ S := hne.choose_spec
    by_cases him : i = m
    · rw [him]
    have hiS : i ∈ S.erase m := mem_erase.2 ⟨him, hi⟩
    have hmS' : m ∈ S.erase i := mem_erase.2 ⟨Ne.symm him, hmS⟩
    have hc1 : (S.erase m).card = n := by rw [card_erase_of_mem hmS, hS]; rfl
    have hc2 : (S.erase i).card = n := by rw [card_erase_of_mem hi, hS]; rfl
    simp only [ih (S.erase m) hc1 i hiS, ih (S.erase i) hc2 m hmS',
      erase_right_comm (s := S) (a := m) (b := i), expectation, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ ↦ sum_congr rfl fun ω' _ ↦ ?_
    rw [max_right_comm]
    ring

-- The capped value is at least the value in hand, nondecreasing and `1`-Lipschitz in it.
private theorem capValue_lipschitz {p v : ι → Ω → ℝ} (σ : ι → ℝ) (hp : ∀ i ω, 0 ≤ p i ω)
    (hp1 : ∀ i, ∑ ω, p i ω = 1) :
    ∀ n (S : Finset ι), S.card = n → ∀ a b : ℝ, a ≤ b →
      a ≤ capValue p v σ S a ∧ capValue p v σ S a ≤ capValue p v σ S b ∧
        capValue p v σ S b ≤ capValue p v σ S a + (b - a) := by
  intro n
  induction n with
  | zero =>
    intro S hS a b hab
    simp only [card_eq_zero.1 hS, capValue_empty]
    exact ⟨le_rfl, hab, by linarith⟩
  | succ n ih =>
    intro S hS a b hab
    have hne : S.Nonempty := card_pos.1 (by omega)
    rw [capValue_nonempty p v σ hne, capValue_nonempty p v σ hne]
    set m := hne.choose
    have hmS : m ∈ S := hne.choose_spec
    have hc : (S.erase m).card = n := by rw [card_erase_of_mem hmS, hS]; rfl
    refine ⟨?_, ?_, ?_⟩
    · calc a = expectation (p m) fun _ ↦ a := (expectation_const (hp1 m) a).symm
        _ ≤ _ := expectation_mono (hp m) fun ω ↦
          le_trans (le_max_left a _) (ih _ hc _ _ le_rfl).1
    · exact expectation_mono (hp m) fun ω ↦
        (ih _ hc _ _ (max_le_max_right _ hab)).2.1
    · calc _ ≤ expectation (p m) (fun ω ↦
            capValue p v σ (S.erase m) (max a (min (v m ω) (σ m))) + (b - a)) :=
          expectation_mono (hp m) fun ω ↦ by
            have h := (ih _ hc _ _ (max_le_max_right (min (v m ω) (σ m)) hab)).2.2
            have : max b (min (v m ω) (σ m)) ≤ max a (min (v m ω) (σ m)) + (b - a) :=
              max_le (by linarith [le_max_left a (min (v m ω) (σ m))])
                (by linarith [le_max_right a (min (v m ω) (σ m))])
            linarith
        _ = _ := by
          rw [expectation_add, expectation_const (hp1 m)]

-- The capped value is the value in hand when it is at least every index.
private theorem capValue_of_le {p v : ι → Ω → ℝ} (σ : ι → ℝ) (hp1 : ∀ i, ∑ ω, p i ω = 1) :
    ∀ n (S : Finset ι), S.card = n → ∀ y, (∀ j ∈ S, σ j ≤ y) → capValue p v σ S y = y := by
  intro n
  induction n with
  | zero => intro S hS y _; rw [card_eq_zero.1 hS, capValue_empty]
  | succ n ih =>
    intro S hS y hy
    have hne : S.Nonempty := card_pos.1 (by omega)
    rw [capValue_nonempty p v σ hne]
    set m := hne.choose
    have hmS : m ∈ S := hne.choose_spec
    have hc : (S.erase m).card = n := by rw [card_erase_of_mem hmS, hS]; rfl
    have e : ∀ ω, max y (min (v m ω) (σ m)) = y := fun ω ↦
      max_eq_left ((min_le_right _ _).trans (hy m hmS))
    simp only [e, ih _ hc y (fun j hj ↦ hy j (mem_of_mem_erase hj))]
    exact expectation_const (hp1 m) y

-- `v ≤ min(v, σ) + (v - σ)⁺`.
private theorem le_min_add_pos (v σ : ℝ) : v ≤ min v σ + max (v - σ) 0 := by
  rcases le_total v σ with h | h
  · rw [min_eq_left h]; linarith [le_max_right (v - σ) 0]
  · rw [min_eq_right h]; linarith [le_max_left (v - σ) 0]

-- Opening the closed box `i` and then getting the capped value is worth at most the capped value,
-- with equality when the index of `i` is at least the value in hand and every other index.
private theorem open_le_capValue {p v : ι → Ω → ℝ} {c σ : ι → ℝ} (hp : ∀ i ω, 0 ≤ p i ω)
    (hp1 : ∀ i, ∑ ω, p i ω = 1)
    (hσ : ∀ i, expectation (p i) (fun ω ↦ max (v i ω - σ i) 0) = c i) {S : Finset ι} {i : ι}
    (hi : i ∈ S) (x : ℝ) :
    -c i + expectation (p i) (fun ω ↦ capValue p v σ (S.erase i) (max x (v i ω))) ≤
        capValue p v σ S x ∧
      (x ≤ σ i → (∀ j ∈ S, σ j ≤ σ i) →
        -c i + expectation (p i) (fun ω ↦ capValue p v σ (S.erase i) (max x (v i ω))) =
          capValue p v σ S x) := by
  set T := S.erase i
  have hT : T.card = T.card := rfl
  rw [capValue_eq_of_mem p v σ _ S rfl i hi x, ← hσ i, neg_add_eq_sub, ← expectation_sub]
  refine ⟨expectation_mono (hp i) fun ω ↦ ?_, fun hx hmax ↦ ?_⟩
  · -- Pointwise, by the `1`-Lipschitz property.
    have hab : max x (min (v i ω) (σ i)) ≤ max x (v i ω) := max_le_max_left _ (min_le_left _ _)
    have h := (capValue_lipschitz (v := v) σ hp hp1 _ T hT _ _ hab).2.2
    have hd : max x (v i ω) ≤ max x (min (v i ω) (σ i)) + max (v i ω - σ i) 0 :=
      max_le (by linarith [le_max_left x (min (v i ω) (σ i)), le_max_right (v i ω - σ i) 0])
        (by linarith [le_min_add_pos (v i ω) (σ i), le_max_right x (min (v i ω) (σ i))])
    linarith
  · -- Pointwise equality.
    congr 1
    funext ω
    rcases le_total (v i ω) (σ i) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith : v i ω - σ i ≤ 0)]
      ring
    · have hT' : ∀ j ∈ T, σ j ≤ σ i := fun j hj ↦ hmax j (mem_of_mem_erase hj)
      rw [min_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ v i ω - σ i), max_eq_right hx,
        max_eq_right (hx.trans h),
        capValue_of_le (v := v) σ hp1 _ T hT (v i ω) fun j hj ↦ (hT' j hj).trans h,
        capValue_of_le (v := v) σ hp1 _ T hT (σ i) hT']
      ring

/-! ### The theorems -/

/-- **For independent boxes with finite laws and indices solving the cost equations, no policy is
worth more than the capped value.** Let $\iota$ be a set of boxes and $\Omega$ a finite set. Box $i$
has a finite law: weights $p_i(\omega) \ge 0$ with $\sum_\omega p_i(\omega) = 1$ and values
$v_i(\omega)$; write $E_i$ for the expectation under $p_i$. Opening box $i$ costs $c_i$, and
$\sigma_i$ satisfies $E_i (v_i - \sigma_i)^+ = c_i$, where $t^+ = \max(t, 0)$. A policy chooses,
from the finite set $S$ of closed boxes and the value $x$ in hand, either to stop and keep $x$ or to
open a box $i \in S$, pay $c_i$ and keep the larger of $x$ and the value found; naming a box outside
$S$ counts as stopping. For an empty hand, $x$ is the value of stopping without a box, for instance
$0$. The value of a policy $\pi$ is $V_\pi(S, x) = x$ if it stops and $V_\pi(S, x) = -c_i + E_i
V_\pi(S \setminus \{i\}, \max(x, v_i))$ if it opens $i \in S$. The capped value is $U(\emptyset,
x) = x$ and $U(S, x) = E_i U(S \setminus \{i\}, \max(x, \min(v_i, \sigma_i)))$ for a chosen box $i
\in S$.

1. For every finite $S$, every $i \in S$ and every $x$:
   $U(S, x) = E_i U(S \setminus \{i\}, \max(x, \min(v_i, \sigma_i)))$, so the capped value does not
   depend on the order in which the boxes are taken.
2. For every policy $\pi$, every finite $S$ and every $x$: $V_\pi(S, x) \le U(S, x)$.

Source: the optimality of the rule that opens boxes in decreasing order of reservation price and
stops once the value in hand is at least every reservation price left, which gives the bound of item
2, is proved in M. L. Weitzman, *Optimal Search for the Best Alternative*, Econometrica 47(3), 1979,
641–654, section "Proof of Optimality" (not read; unverified), here in the special case without time
lag or discounting and with finite laws; the bound of every policy by the expected best value capped
at the reservation prices, $\max(x,\max_{i\in S}\min(v_i,\sigma_i))$ for nonempty $S$ and $x$ for
empty $S$, is the argument of R. Kleinberg, B. Waggoner and E. G. Weyl, *Descending Price Optimally
Coordinates Search*, ACM Conference on Economics and Computation (EC), 2016 (not read; unverified).
Derived here: the recursive form of the capped value and item 1, and the proof of item 2 by
induction on the closed boxes through the capped value. -/
theorem policyValue_le_capValue {p v : ι → Ω → ℝ} {c σ : ι → ℝ} (hp : ∀ i ω, 0 ≤ p i ω)
    (hp1 : ∀ i, ∑ ω, p i ω = 1)
    (hσ : ∀ i, expectation (p i) (fun ω ↦ max (v i ω - σ i) 0) = c i) :
    (∀ (S : Finset ι), ∀ i ∈ S, ∀ x, capValue p v σ S x =
      expectation (p i) fun ω ↦ capValue p v σ (S.erase i) (max x (min (v i ω) (σ i)))) ∧
    ∀ (π : Finset ι → ℝ → Option ι) (S : Finset ι) (x : ℝ),
      policyValue p v c π S x ≤ capValue p v σ S x := by
  refine ⟨fun S i hi x ↦ capValue_eq_of_mem p v σ _ S rfl i hi x, fun π S ↦ ?_⟩
  induction hS : S.card generalizing S with
  | zero =>
    intro x
    rw [policyValue]
    split
    · exact (capValue_lipschitz (v := v) σ hp hp1 _ S hS x x le_rfl).1
    · split_ifs with hi
      · simp [card_eq_zero.1 hS] at hi
      · exact (capValue_lipschitz (v := v) σ hp hp1 _ S hS x x le_rfl).1
  | succ n ih =>
    intro x
    rw [policyValue]
    split
    · exact (capValue_lipschitz (v := v) σ hp hp1 _ S hS x x le_rfl).1
    · rename_i i _
      split_ifs with hi
      · have hc : (S.erase i).card = n := by rw [card_erase_of_mem hi, hS]; rfl
        refine le_trans ?_ (open_le_capValue hp hp1 hσ hi x).1
        have := expectation_mono (hp i) fun ω ↦ ih (S.erase i) hc (max x (v i ω))
        linarith
      · exact (capValue_lipschitz (v := v) σ hp hp1 _ S hS x x le_rfl).1

omit [DecidableEq ι] [Fintype Ω] in
open Classical in
-- An index policy: open a closed box with the largest index if some index exceeds the value in
-- hand, and stop otherwise.
private theorem exists_indexPolicy (σ : ι → ℝ) : ∃ π, IsIndexPolicy σ π := by
  refine ⟨fun S x ↦ if h : ∃ j ∈ S, x < σ j then
    some (S.exists_max_image σ (let ⟨j, hj, _⟩ := h; ⟨j, hj⟩)).choose else none,
    fun S x ↦ ⟨fun hle ↦ ?_, fun hex ↦ ?_⟩⟩
  · have : ¬ ∃ j ∈ S, x < σ j := fun ⟨j, hj, hlt⟩ ↦ absurd (hle j hj) (not_le.2 hlt)
    simp only [this, dite_false]
  · simp only [hex, dite_true]
    have h := (S.exists_max_image σ (let ⟨j, hj, _⟩ := hex; ⟨j, hj⟩)).choose_spec
    exact ⟨_, h.1, rfl, h.2⟩

/-- **For independent boxes with finite laws and indices solving the cost equations, opening a
highest-index box while its index exceeds the value in hand and stopping otherwise is optimal.** Let
$\iota$ be a set of boxes and $\Omega$ a finite set. Box $i$ has a finite law: weights $p_i(\omega)
\ge 0$ with $\sum_\omega p_i(\omega) = 1$ and values $v_i(\omega)$; write $E_i$ for the expectation
under $p_i$. Opening box $i$ costs $c_i$, and $\sigma_i$ satisfies $E_i (v_i - \sigma_i)^+ = c_i$,
where $t^+ = \max(t, 0)$. A policy chooses, from the finite set $S$ of closed boxes and the value
$x$ in hand, either to stop and keep $x$ or to open a box $i \in S$, pay $c_i$ and keep the larger
of $x$ and the value found; naming a box outside $S$ counts as stopping. For an empty hand, $x$ is
the value of stopping without a box, for instance $0$. The value of a policy $\pi$ is $V_\pi(S, x) =
x$ if it stops and $V_\pi(S, x) = -c_i + E_i V_\pi(S \setminus \{i\}, \max(x, v_i))$ if it opens $i
\in S$. The capped value is $U(\emptyset, x) = x$ and $U(S, x) = E_i U(S \setminus \{i\}, \max(x,
\min(v_i, \sigma_i)))$ for a chosen box $i \in S$. An index policy stops when $\sigma_j \le x$ for
every $j \in S$, and otherwise opens a box of $S$ with the largest $\sigma$.

1. An index policy exists.
2. For every index policy $\pi$, every finite $S$ and every $x$: $V_\pi(S, x) = U(S, x)$.
3. For every index policy $\pi$, every policy $\pi'$, every finite $S$ and every $x$:
   $V_{\pi'}(S, x) \le V_\pi(S, x)$.

So the index rule is optimal among the policies that choose from the set of closed boxes and the
value in hand, whatever the ties.

Source: items 2 and 3, the optimality of opening a closed box of highest reservation price and of
stopping once the value in hand is at least every reservation price left (Pandora's rule), are
proved in M. L. Weitzman, *Optimal Search for the Best Alternative*, Econometrica 47(3), 1979,
641–654, section "Proof of Optimality", by induction on the number of closed boxes, ties not
affecting the value (not read; unverified); this is the special case without time lag or discounting
and with finite laws. That the rule is worth exactly the expected best capped value is in R.
Kleinberg, B. Waggoner and E. G. Weyl, *Descending Price Optimally Coordinates Search*, ACM
Conference on Economics and Computation (EC), 2016 (not read; unverified). Derived here: item 1. The
proof of items 2 and 3 uses the capped value. -/
theorem policyValue_index {p v : ι → Ω → ℝ} {c σ : ι → ℝ} (hp : ∀ i ω, 0 ≤ p i ω)
    (hp1 : ∀ i, ∑ ω, p i ω = 1)
    (hσ : ∀ i, expectation (p i) (fun ω ↦ max (v i ω - σ i) 0) = c i) :
    (∃ π, IsIndexPolicy σ π) ∧
    ∀ π, IsIndexPolicy σ π → ∀ (S : Finset ι) (x : ℝ),
      policyValue p v c π S x = capValue p v σ S x ∧
        ∀ π' : Finset ι → ℝ → Option ι, policyValue p v c π' S x ≤ policyValue p v c π S x := by
  refine ⟨exists_indexPolicy σ, fun π hπ S x ↦ ?_⟩
  have key : ∀ (S : Finset ι) (x : ℝ), policyValue p v c π S x = capValue p v σ S x := by
    intro S
    induction hS : S.card generalizing S with
    | zero =>
      intro x
      have hnone := (hπ S x).1 (by simp [card_eq_zero.1 hS])
      rw [policyValue, hnone, card_eq_zero.1 hS, capValue_empty]
    | succ n ih =>
      intro x
      by_cases hex : ∃ j ∈ S, x < σ j
      · obtain ⟨i, hi, hsome, hmax⟩ := (hπ S x).2 hex
        obtain ⟨j, hj, hxj⟩ := hex
        have hc : (S.erase i).card = n := by rw [card_erase_of_mem hi, hS]; rfl
        rw [policyValue, hsome]
        simp only [hi, dite_true]
        rw [← (open_le_capValue hp hp1 hσ hi x).2 (le_of_lt (hxj.trans_le (hmax j hj))) hmax]
        congr 1
        unfold expectation
        exact sum_congr rfl fun ω _ ↦ by simp only [ih (S.erase i) hc]
      · push Not at hex
        rw [policyValue, (hπ S x).1 hex, capValue_of_le (v := v) σ hp1 _ S rfl x hex]
  refine ⟨key S x, fun π' ↦ ?_⟩
  rw [key S x]
  exact (policyValue_le_capValue hp hp1 hσ).2 π' S x

end Cslib.MachineLearning.Bandit.CostlySearch
