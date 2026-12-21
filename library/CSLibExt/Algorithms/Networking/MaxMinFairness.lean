/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Networking.RateAllocation

/-!
# Bottleneck links and max-min fair rate allocations

In a finite rate network, a link is a bottleneck for a source under a rate vector when the link
is saturated, the source uses it, and no source using it has a larger rate. A feasible allocation
is max-min fair when every increase of a rate within the feasible allocations comes with a
decrease of some rate that is already no larger. A feasible allocation is max-min fair exactly
when every source has a bottleneck link.

## Main definitions

* `RateNetwork.IsBottleneck`: link `l` is a bottleneck for source `s` under the rate vector `x`.
* `RateNetwork.IsMaxMinFair`: `x` is a max-min fair allocation.

## Main results

* `RateNetwork.isMaxMinFair_iff_forall_exists_isBottleneck`: a feasible allocation is max-min
  fair if and only if every source has a bottleneck link.

## Implementation notes

If every source has a bottleneck link and a feasible `y` gives a source `s` more than `x`, then
on a bottleneck link `l` of `s`, which is saturated, some other source using `l` gets less under
`y`, and its rate under `x` is at most `x s`.

Conversely, if a source `s` has no bottleneck link, the proof raises `x s` by a small `δ > 0`
and halves the rate of every source whose rate is larger than `x s`. On a saturated link that
`s` uses, some source with a larger rate gives up half of a positive rate, which pays for the
increase when `δ` is small; a link that `s` uses and that is not saturated has room for it; and
the other links carry no more than before. Only rates larger than `x s` decrease, so `x` is not
max-min fair. The source's proof makes the same increase and instead lowers, for each saturated
link, one source with a larger rate by just enough.

## References

* [J.-Y. Le Boudec, *Rate Adaptation, Congestion Control and Fairness: A Tutorial*
  (§1.2.1)][leboudec2021rate]
-/

@[expose] public section

namespace Cslib.Algorithms.Networking

namespace RateNetwork

variable {L S : ℕ} (N : RateNetwork L S)

/-- **Bottleneck link.** Let $N$ be a network with links $l = 1, \dots, L$ of capacities
$c_l > 0$ and sources $s = 1, \dots, S$, where $A_{l,s} \ge 0$ is the traffic of source $s$ on
link $l$ per unit of its rate, and let $x = (x_1, \dots, x_S)$ be a real rate vector. Link $l$
is a bottleneck for source $s$ under $x$ if

1. link $l$ is saturated: $\sum_{i=1}^{S} A_{l,i} x_i = c_l$; and
2. source $s$ uses link $l$, $A_{l,s} > 0$, and has the largest rate among the sources using
   it: $x_s \ge x_{s'}$ for every source $s'$ with $A_{l,s'} > 0$.

The rate vector need not be feasible.

Source: [J.-Y. Le Boudec, *Rate Adaptation, Congestion Control and Fairness: A Tutorial*
(§1.2.1, Definition 1.2.2, p. 10)][leboudec2021rate], for feasible allocations. The source
writes the second condition for source $s$ on link $l$; that $s$ itself uses $l$ is the reading
of its examples. -/
def IsBottleneck (x : Fin S → ℝ) (l : Fin L) (s : Fin S) : Prop :=
  N.Saturated x l ∧ l ∈ N.route s ∧ ∀ s', l ∈ N.route s' → x s' ≤ x s

/-- **Max-min fair rate allocation.** Let $N$ be a network with links $l = 1, \dots, L$ of
capacities $c_l > 0$ and sources $s = 1, \dots, S$, where $A_{l,s} \ge 0$ is the traffic of
source $s$ on link $l$ per unit of its rate. A rate vector $x = (x_1, \dots, x_S)$ is feasible if
$x_s \ge 0$ for every source $s$ and $\sum_{s=1}^{S} A_{l,s} x_s \le c_l$ for every link $l$. A
rate vector $x$ is max-min fair if it is feasible and every increase of a rate within the
feasible rate vectors is at the cost of a decrease of some rate that is already no larger: for
every feasible $y$ and every source $s$ with $y_s > x_s$ there is a source $s'$ with
$x_{s'} \le x_s$ and $y_{s'} < x_{s'}$.

Source: [J.-Y. Le Boudec, *Rate Adaptation, Congestion Control and Fairness: A Tutorial*
(§1.2.1, Definition 1.2.1, p. 9)][leboudec2021rate]. -/
def IsMaxMinFair (x : Fin S → ℝ) : Prop :=
  x ∈ N.feasible ∧ ∀ y ∈ N.feasible, ∀ s, x s < y s → ∃ s', x s' ≤ x s ∧ y s' < x s'

-- A rate vector under which every source has a bottleneck link is max-min fair, if feasible.
private theorem isMaxMinFair_of_forall_exists_isBottleneck {x : Fin S → ℝ}
    (hx : x ∈ N.feasible) (h : ∀ s, ∃ l, N.IsBottleneck x l s) : N.IsMaxMinFair x := by
  refine ⟨hx, fun y hy s hs => ?_⟩
  obtain ⟨l, hsat, hls, hmax⟩ := h s
  by_contra hcon
  have hcon' (i : Fin S) (hi : x i ≤ x s) : x i ≤ y i := not_lt.mp fun h' => hcon ⟨i, hi, h'⟩
  have hge (i : Fin S) : N.routing l i * x i ≤ N.routing l i * y i := by
    by_cases hi : l ∈ N.route i
    · exact mul_le_mul_of_nonneg_left (hcon' i (hmax i hi)) (N.routing_nonneg l i)
    · have h0 : N.routing l i = 0 :=
        le_antisymm (not_lt.mp ((N.mem_route_iff).not.mp hi)) (N.routing_nonneg l i)
      simp [h0]
  have hlt : ∑ i, N.routing l i * x i < ∑ i, N.routing l i * y i :=
    Finset.sum_lt_sum (fun i _ => hge i)
      ⟨s, Finset.mem_univ s, mul_lt_mul_of_pos_left hs ((N.mem_route_iff).mp hls)⟩
  have hload := ((N.mem_feasible_iff).mp hy).2 l
  rw [(N.saturated_iff).mp hsat] at hlt
  linarith

-- For finitely many nonnegative `a i` and `r i`, with `r i > 0` whenever `a i > 0`, some
-- `δ > 0` has `δ * a i ≤ r i` for every `i`.
private theorem exists_pos_mul_le {ι : Type*} [Finite ι] (a r : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hr : ∀ i, 0 ≤ r i) (hpos : ∀ i, 0 < a i → 0 < r i) : ∃ δ > 0, ∀ i, δ * a i ≤ r i := by
  let b : ι → ℝ := fun i => if 0 < a i then r i / a i else 1
  have hb (i : ι) : 0 < b i := by
    by_cases hi : 0 < a i
    · simpa [b, hi] using div_pos (hpos i hi) hi
    · simp [b, hi]
  have key (δ : ℝ) (hδ : 0 < δ) (hle : ∀ i, δ ≤ b i) : ∀ i, δ * a i ≤ r i := by
    intro i
    by_cases hi : 0 < a i
    · have := hle i
      simp only [b, hi, ↓reduceIte] at this
      exact (le_div_iff₀ hi).mp this
    · have h0 : a i = 0 := le_antisymm (not_lt.mp hi) (ha i)
      simpa [h0] using hr i
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min b
    exact ⟨b i₀, hb i₀, key (b i₀) (hb i₀) hi₀⟩

-- Under a max-min fair allocation every source has a bottleneck link.
private theorem exists_isBottleneck_of_isMaxMinFair {x : Fin S → ℝ} (h : N.IsMaxMinFair x)
    (s : Fin S) : ∃ l, N.IsBottleneck x l s := by
  by_contra hno
  -- Every saturated link that `s` uses carries a source with a larger rate.
  have hno' (l : Fin L) (hsat : N.Saturated x l) (hl : l ∈ N.route s) :
      ∃ s', l ∈ N.route s' ∧ x s < x s' := by
    by_contra hall
    exact hno ⟨l, hsat, hl, fun s' hs' => not_lt.mp fun h' => hall ⟨s', hs', h'⟩⟩
  obtain ⟨hx, hfair⟩ := h
  obtain ⟨hx0, hxc⟩ := (N.mem_feasible_iff).mp hx
  -- What each link can absorb: its free capacity plus half the load of the sources whose rate
  -- is larger than `x s`.
  let r : Fin L → ℝ := fun l => (N.capacity l - ∑ i, N.routing l i * x i) +
    ∑ i, if x s < x i then N.routing l i * x i / 2 else 0
  have hhalf (l : Fin L) : 0 ≤ ∑ i, if x s < x i then N.routing l i * x i / 2 else 0 :=
    Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact div_nonneg (mul_nonneg (N.routing_nonneg l i) (hx0 i)) zero_le_two
      · exact le_rfl
  have hr (l : Fin L) : 0 ≤ r l := add_nonneg (sub_nonneg.mpr (hxc l)) (hhalf l)
  have hrpos (l : Fin L) (hl : 0 < N.routing l s) : 0 < r l := by
    by_cases hsat : N.Saturated x l
    · -- A saturated link of `s` carries a source with a larger rate.
      obtain ⟨s', hs'l, hs'⟩ := hno' l hsat ((N.mem_route_iff).mpr hl)
      have hpos : 0 < N.routing l s' * x s' / 2 :=
        div_pos (mul_pos ((N.mem_route_iff).mp hs'l) ((hx0 s).trans_lt hs')) two_pos
      have hle : N.routing l s' * x s' / 2 ≤
          ∑ i, if x s < x i then N.routing l i * x i / 2 else 0 := by
        have hsingle := Finset.single_le_sum (s := Finset.univ)
          (f := fun i => if x s < x i then N.routing l i * x i / 2 else 0)
          (fun i _ => by
            split_ifs
            · exact div_nonneg (mul_nonneg (N.routing_nonneg l i) (hx0 i)) zero_le_two
            · exact le_rfl) (Finset.mem_univ s')
        simpa [hs'] using hsingle
      have heq := (N.saturated_iff).mp hsat
      simp only [r, heq, sub_self, zero_add]
      linarith
    · -- A link of `s` that is not saturated has free capacity.
      have hfree : 0 < N.capacity l - ∑ i, N.routing l i * x i :=
        sub_pos.mpr (lt_of_le_of_ne (hxc l) fun h => hsat ((N.saturated_iff).mpr h))
      exact add_pos_of_pos_of_nonneg hfree (hhalf l)
  obtain ⟨δ, hδ, hδr⟩ := exists_pos_mul_le (fun l => N.routing l s) r
    (fun l => N.routing_nonneg l s) hr hrpos
  -- Raise `x s` by `δ` and halve every rate larger than `x s`.
  let y : Fin S → ℝ := fun i => if i = s then x s + δ else if x s < x i then x i / 2 else x i
  have hload (l : Fin L) : ∑ i, N.routing l i * y i = ∑ i, N.routing l i * x i +
      δ * N.routing l s - ∑ i, if x s < x i then N.routing l i * x i / 2 else 0 := by
    have hterm (i : Fin S) : N.routing l i * y i = N.routing l i * x i +
        (if i = s then δ * N.routing l i else 0) -
          (if x s < x i then N.routing l i * x i / 2 else 0) := by
      by_cases his : i = s
      · subst his
        simp only [y, ↓reduceIte, lt_irrefl]
        ring
      · by_cases hi : x s < x i
        · simp only [y, his, hi, ↓reduceIte]
          ring
        · simp only [y, his, hi, ↓reduceIte]
          ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp
  have hy : y ∈ N.feasible := by
    refine (N.mem_feasible_iff).mpr ⟨fun i => ?_, fun l => ?_⟩
    · by_cases his : i = s
      · simp only [y, his, ↓reduceIte]
        exact add_nonneg (hx0 s) hδ.le
      · by_cases hi : x s < x i
        · simp only [y, his, hi, ↓reduceIte]
          exact div_nonneg (hx0 i) zero_le_two
        · simp only [y, his, hi, ↓reduceIte]
          exact hx0 i
    · rw [hload l]
      have := hδr l
      simp only [r] at this
      linarith
  have hys : x s < y s := by
    simp only [y, ↓reduceIte]
    linarith
  obtain ⟨s', hs'le, hs'lt⟩ := hfair y hy s hys
  by_cases hs's : s' = s
  · subst hs's
    exact lt_irrefl _ (hys.trans hs'lt)
  · by_cases hi : x s < x s'
    · exact absurd hs'le (not_le.mpr hi)
    · simp only [y, hs's, hi, ↓reduceIte] at hs'lt
      exact lt_irrefl _ hs'lt

/-- **Max-min fairness is equivalent to every source having a bottleneck.** Let $N$ be a network
with links $l = 1, \dots, L$ of capacities $c_l > 0$ and sources $s = 1, \dots, S$, where
$A_{l,s} \ge 0$ is the traffic of source $s$ on link $l$ per unit of its rate, and let
$x = (x_1, \dots, x_S)$ be a feasible allocation: $x_s \ge 0$ for every source $s$ and
$\sum_{s=1}^{S} A_{l,s} x_s \le c_l$ for every link $l$. Call $x$ max-min fair if for every
feasible $y$ and every source $s$ with $y_s > x_s$ there is a source $s'$ with $x_{s'} \le x_s$
and $y_{s'} < x_{s'}$, and call link $l$ a bottleneck for source $s$ under $x$ if
$\sum_{i=1}^{S} A_{l,i} x_i = c_l$, $A_{l,s} > 0$, and $x_s \ge x_{s'}$ for every source $s'$
with $A_{l,s'} > 0$. Then $x$ is max-min fair if and only if every source has a bottleneck link.

Source: [J.-Y. Le Boudec, *Rate Adaptation, Congestion Control and Fairness: A Tutorial*
(§1.2.1, Theorem 1.2.3, pp. 10–12)][leboudec2021rate]. -/
theorem isMaxMinFair_iff_forall_exists_isBottleneck {x : Fin S → ℝ} (hx : x ∈ N.feasible) :
    N.IsMaxMinFair x ↔ ∀ s, ∃ l, N.IsBottleneck x l s :=
  ⟨fun h s => N.exists_isBottleneck_of_isMaxMinFair h s,
    N.isMaxMinFair_of_forall_exists_isBottleneck hx⟩

end RateNetwork

end Cslib.Algorithms.Networking
