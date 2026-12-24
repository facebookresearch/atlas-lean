/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Uniform approximation of a dense-set indicator by differences of monotone functions

At a common continuity point, both indicator values constrain the approximant. The resulting
lower bound is attained by the constant midpoint. The rational indicator on the unit interval
therefore cannot be a difference of two nondecreasing functions.
-/

public section

open Set Filter Topology

namespace Real

private lemma indicator_error_strip {A : Set ℝ} (hd : Dense A) (hc : Dense Aᶜ)
    {u : ℝ → ℝ} {x ε : ℝ} (hu : ContinuousAt u x)
    (he : ∀ᶠ y in 𝓝 x, |A.indicator (fun _ ↦ (1 : ℝ)) y - u y| ≤ ε) :
    u x ∈ Icc (1 - ε) ε := by
  constructor
  · apply ge_of_tendsto_of_frequently hu.tendsto
    apply ((mem_closure_iff_frequently.mp (hd x)).and_eventually he).mono
    rintro y ⟨hy, h⟩
    rw [indicator_of_mem hy] at h
    linarith [(abs_le.mp h).2]
  · apply le_of_tendsto_of_frequently hu.tendsto
    apply ((mem_closure_iff_frequently.mp (hc x)).and_eventually he).mono
    rintro y ⟨hy, h⟩
    rw [indicator_of_notMem hy] at h
    linarith [(abs_le.mp h).1]

/-- **Values forced by a uniform approximation to a dense-set indicator.**
Let $A$ and its complement both be dense in the real line. Suppose $g$ and $h$ are
nondecreasing on $[a,b]$, and $|1_A(x)-(g(x)-h(x))|\le\varepsilon$ throughout $[a,b]$.
Except at countably many points of $(a,b)$, the difference $g(x)-h(x)$ lies in
$[1-\varepsilon,\varepsilon]$. Here $1_A$ is one on $A$ and zero elsewhere.

Source: Nonrepresentability of the rational indicator on $[0,1]$ is posed as an exercise in
Jiří Lebl, *Basic Analysis I*, v6.3, §3.6, Exercise 3.6.14, p. 154, https://www.jirka.org/ra/.
The quantitative restriction and the general dense set are derived here. -/
theorem countable_indicator_sub_monotone_outside_strip {A : Set ℝ} (hd : Dense A) (hc : Dense Aᶜ)
    {a b ε : ℝ} {g h : ℝ → ℝ} (hg : MonotoneOn g (Icc a b)) (hh : MonotoneOn h (Icc a b))
    (he : ∀ x ∈ Icc a b, |A.indicator (fun _ ↦ (1 : ℝ)) x - (g x - h x)| ≤ ε) :
    {x | x ∈ Ioo a b ∧ g x - h x ∉ Icc (1 - ε) ε}.Countable := by
  apply (hg.countable_not_continuousWithinAt.union hh.countable_not_continuousWithinAt).mono
  rintro x ⟨hx, hbad⟩
  by_contra hn
  have hn' : ¬ ((x ∈ Icc a b ∧ ¬ ContinuousWithinAt g (Icc a b) x) ∨
      (x ∈ Icc a b ∧ ¬ ContinuousWithinAt h (Icc a b) x)) := hn
  have hmem : x ∈ Icc a b := Ioo_subset_Icc_self hx
  have hnh : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hg' : ContinuousWithinAt g (Icc a b) x := by_contra fun hn ↦ hn' (Or.inl ⟨hmem, hn⟩)
  have hh' : ContinuousWithinAt h (Icc a b) x := by_contra fun hn ↦ hn' (Or.inr ⟨hmem, hn⟩)
  exact hbad (indicator_error_strip (u := g - h) (x := x) hd hc
    ((hg'.continuousAt hnh).sub (hh'.continuousAt hnh))
    (mem_of_superset hnh (fun y hy ↦ he y hy)))

/-- **Sharp error for approximation by differences of nondecreasing functions.**
Suppose $a<b$ and $A$ and its complement are dense in $\mathbb R$. Among real error bounds
$\varepsilon$ for which some nondecreasing $g,h$ on $[a,b]$ satisfy
$|1_A(x)-(g(x)-h(x))|\le\varepsilon$ for all $x\in[a,b]$, the least is $1/2$.
In particular this bound is attained, not just an infimum.

Source: The exclusion of exact equality for the rational indicator is posed as an exercise in
Jiří Lebl, *Basic Analysis I*, v6.3, §3.6, Exercise 3.6.14, p. 154, https://www.jirka.org/ra/.
The sharp approximation result is derived here. -/
theorem isLeast_indicator_sub_monotone_error {A : Set ℝ} (hd : Dense A) (hc : Dense Aᶜ)
    {a b : ℝ} (hab : a < b) : IsLeast {ε : ℝ | ∃ g h : ℝ → ℝ,
      MonotoneOn g (Icc a b) ∧ MonotoneOn h (Icc a b) ∧
      ∀ x ∈ Icc a b, |A.indicator (fun _ ↦ (1 : ℝ)) x - (g x - h x)| ≤ ε} (1 / 2) := by
  constructor
  · refine ⟨fun _ ↦ 1 / 2, fun _ ↦ 0, monotoneOn_const, monotoneOn_const, ?_⟩
    intro x _
    by_cases hx : x ∈ A <;> norm_num [indicator, hx]
  · rintro ε ⟨g, h, hg, hh, he⟩
    have hs := countable_indicator_sub_monotone_outside_strip hd hc hg hh he
    obtain ⟨x, hx, hxc⟩ := (hs.dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo
      (nonempty_Ioo.mpr hab)
    have hstrip : g x - h x ∈ Icc (1 - ε) ε := by_contra fun hn ↦ hxc ⟨hx, hn⟩
    linarith [hstrip.1, hstrip.2]

/-- **The rational indicator is not a difference of two nondecreasing functions.**
On $[0,1]$, let $D$ take value $1$ at rational inputs and $0$ at irrational inputs. There
are no nondecreasing real functions $g,h$ on that interval satisfying $D(x)=g(x)-h(x)$
throughout the interval.

Source: Posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §3.6,
Exercise 3.6.14, p. 154, https://www.jirka.org/ra/. -/
theorem not_exists_rat_indicator_eq_sub_monotoneOn :
    ¬ ∃ g h : ℝ → ℝ, MonotoneOn g (Icc 0 1) ∧ MonotoneOn h (Icc 0 1) ∧
      EqOn ((range (Rat.cast : ℚ → ℝ)).indicator (fun _ ↦ (1 : ℝ))) (g - h) (Icc 0 1) := by
  rintro ⟨g, h, hg, hh, he⟩
  have hleast := isLeast_indicator_sub_monotone_error
    (A := range (Rat.cast : ℚ → ℝ)) Rat.denseRange_cast dense_irrational zero_lt_one
  have hbad : (1 / 2 : ℝ) ≤ 0 := hleast.2 ⟨g, h, hg, hh, fun x hx ↦ by
    simp only [he hx, Pi.sub_apply, sub_self, abs_zero, le_refl]⟩
  norm_num at hbad

end Real
