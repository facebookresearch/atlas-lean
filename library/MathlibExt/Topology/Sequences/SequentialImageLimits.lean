/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.ModEq

/-!
# Recovering a common limit from convergence of image sequences

The hypothesis allows each sequence to have its own image limit. Alternating between
two sequences approaching the same filter forces their image limits to agree; the usual
sequential criterion can then be applied with this one fixed limit.
-/

public section

open Set Filter Topology

namespace Function

/-- **Existence of a common limit from convergence along every sequence.**
Let $\mathcal F$ be a proper filter with a countable base on a set $X$, let $Y$ be a
Hausdorff space, and let $f:X\to Y$. The function $f$ has a limit along $\mathcal F$
if and only if for every sequence $(x_n)$ tending to $\mathcal F$, the image sequence
$(f(x_n))$ converges in $Y$. No common value is prescribed for the image limits.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.1, Exercise 3.1.11, p. 120, https://www.jirka.org/ra/. The exercise concerns a real punctured
limit; the filter criterion and converse are derived here. -/
theorem exists_limit_iff_every_image_sequence_converges {X Y : Type*} [TopologicalSpace Y]
    [T2Space Y] (f : X → Y) (l : Filter X) [l.IsCountablyGenerated] [l.NeBot] :
    (∃ b : Y, Tendsto f l (𝓝 b)) ↔
      ∀ u : ℕ → X, Tendsto u atTop l → ∃ b : Y, Tendsto (f ∘ u) atTop (𝓝 b) := by
  constructor
  · rintro ⟨b, hb⟩ u hu
    exact ⟨b, hb.comp hu⟩
  · intro h
    obtain ⟨u, hu⟩ := l.exists_seq_tendsto
    obtain ⟨b, hub⟩ := h u hu
    refine ⟨b, tendsto_of_seq_tendsto fun v hv ↦ ?_⟩
    obtain ⟨c, hvc⟩ := h v hv
    let w (n : ℕ) := if Even n then u n else v n
    have hw : Tendsto w atTop l := Tendsto.if (hu.mono_left inf_le_left) (hv.mono_left inf_le_left)
    obtain ⟨d, hwd⟩ := h w hw
    have hbd : b = d := tendsto_nhds_unique_of_frequently_eq hub hwd
      (Nat.frequently_even.mono fun n hn ↦ by simp [w, hn])
    have hcd : c = d := tendsto_nhds_unique_of_frequently_eq hvc hwd
      (Nat.frequently_odd.mono fun n hn ↦ by simp [w, Nat.not_even_iff_odd.mpr hn])
    exact hcd.trans hbd.symm ▸ hvc

/-- **Existence of a real punctured limit from convergent image sequences.**
Let $a$ be a cluster point of $S\subseteq\mathbb R$, and let $f$ be a real function on
$S$, represented by its values there. Suppose that for every sequence in
$S\setminus\{a\}$ tending to $a$, its image under $f$ has a finite real limit.
Then $f(x)$ has a finite limit as $x$ tends to $a$ through $S\setminus\{a\}$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.1, Exercise 3.1.11, p. 120, https://www.jirka.org/ra/. -/
theorem exists_punctured_real_limit_of_convergent_image_sequences {S : Set ℝ} {a : ℝ}
    (ha : AccPt a (𝓟 S)) (f : ℝ → ℝ) (h : ∀ u : ℕ → ℝ, (∀ n, u n ∈ S \ {a}) →
      Tendsto u atTop (𝓝 a) → ∃ b : ℝ, Tendsto (f ∘ u) atTop (𝓝 b)) :
    ∃ b : ℝ, Tendsto f (𝓝[S \ {a}] a) (𝓝 b) := by
  have : (𝓝[S \ {a}] a).NeBot := accPt_principal_iff_nhdsWithin.mp ha
  apply (exists_limit_iff_every_image_sequence_converges f _).mpr
  intro u hu
  obtain ⟨hu', hmem⟩ := tendsto_nhdsWithin_iff.mp hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmem
  obtain ⟨b, hb⟩ := h (fun n ↦ u (n + N)) (fun n ↦ hN _ (by omega))
    ((tendsto_add_atTop_iff_nat N).mpr hu')
  exact ⟨b, (tendsto_add_atTop_iff_nat N).mp hb⟩

/-- **Functions with convergent images of all sequences are constant.**
Let $f:X\to Y$ be a function from a set to a Hausdorff space. If $(f(x_n))$ converges
for every sequence $(x_n)$ in $X$, then $f(x)=f(y)$ for every $x,y\in X$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.1, Exercise 3.1.10, p. 120, https://www.jirka.org/ra/. The exercise takes both sets to be the
real line; arbitrary domains and Hausdorff targets are derived here. -/
theorem constant_of_every_image_sequence_converges {X Y : Type*} [TopologicalSpace Y]
    [T2Space Y] (f : X → Y) (h : ∀ u : ℕ → X, ∃ b : Y, Tendsto (f ∘ u) atTop (𝓝 b)) :
    ∀ x y : X, f x = f y := by
  intro x y
  let w (n : ℕ) := if Even n then x else y
  obtain ⟨c, hc⟩ := h w
  have hx : f x = c := tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds hc
    (Nat.frequently_even.mono fun n hn ↦ by simp [w, hn])
  have hy : f y = c := tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds hc
    (Nat.frequently_odd.mono fun n hn ↦ by simp [w, Nat.not_even_iff_odd.mpr hn])
  exact hx.trans hy.symm

end Function
