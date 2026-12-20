/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# From limits of rational Cauchy sequences to order completeness

For an ordered field with a dense copy of the rationals, it is enough to test sequences
of rational numbers, not arbitrary sequences of elements of the field.
-/

public section

open Set Filter Topology

namespace Real

variable {K : Type*} [Field K] [LinearOrder K] [TopologicalSpace K] [OrderTopology K]

/-- **Surjectivity onto the reals from limits of rational sequences.** Let $K$ be a field
with a linear order and its order topology, and let $e:K\to\mathbb R$ be an order-preserving
unital ring homomorphism. Suppose that for every Cauchy sequence of rationals (with the
usual absolute-value distance), the sequence of its images in $K$ has a limit in $K$.
Then $e$ maps onto $\mathbb R$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.4, Exercise 2.4.3, p. 86, https://www.jirka.org/ra/. The exercise asks for the
least-upper-bound property of an ordered field; this surjectivity criterion for a given
homomorphism is derived here. -/
theorem surjective_of_rat_cauchy_convergence (e : K →+*o ℝ)
    (h : ∀ u : ℕ → ℚ, CauchySeq u → ∃ a : K, Tendsto (fun n ↦ (u n : K)) atTop (𝓝 a)) :
    Function.Surjective e := by
  have hd : DenseRange e := Rat.denseRange_cast.mono (by
    rintro _ ⟨q, rfl⟩
    exact ⟨(q : K), map_ratCast e q⟩)
  have hc := (OrderHomClass.mono e).continuous_of_denseRange hd
  intro x
  obtain ⟨u, _, _, hu⟩ := Real.exists_seq_rat_strictMono_tendsto x
  have hq : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    simpa only [← Rat.dist_cast] using Metric.cauchySeq_iff.mp hu.cauchySeq
  obtain ⟨a, ha⟩ := h u hq
  refine ⟨a, tendsto_nhds_unique ?_ hu⟩
  simpa [Function.comp_def] using (hc.tendsto a).comp ha

variable [IsStrictOrderedRing K]

/-- **A rational sequence criterion for being the real ordered field.** Let $K$ be a linearly
ordered field with its order topology. Assume that whenever $x<y$ in $K$, the image of some
rational is strictly between $x$ and $y$. Then the following are equivalent: every rational
Cauchy sequence, for the ordinary distance on $\mathbb Q$, converges in $K$ after applying
the rational embedding; there is an order-preserving field isomorphism from $K$ onto $\mathbb R$.

Source: The rational-sequence implication is posed as an exercise in Jiří Lebl, *Basic Analysis
I*, v6.3, §2.4, Exercise 2.4.3, p. 86, https://www.jirka.org/ra/. The order-isomorphism
equivalence is derived here using §2.4, Theorem 2.4.5, p. 85, and §1.2, Theorem 1.2.1, p. 29. -/
theorem rat_cauchy_convergence_iff_orderRingIso_real
    (hd : ∀ x y : K, x < y → ∃ q : ℚ, x < q ∧ (q : K) < y) :
    (∀ u : ℕ → ℚ, CauchySeq u → ∃ a : K, Tendsto (fun n ↦ (u n : K)) atTop (𝓝 a)) ↔
      Nonempty (K ≃+*o ℝ) := by
  constructor
  · intro h
    let _ : Archimedean K := archimedean_iff_rat_lt.mpr fun x ↦ by
      obtain ⟨q, hq, _⟩ := hd x (x + 1) (lt_add_one x)
      exact ⟨q, hq⟩
    obtain ⟨e⟩ := Real.nonemptyOrderRingHom K
    have hs : StrictMono e := (OrderHomClass.mono e).strictMono_of_injective e.toRingHom.injective
    exact ⟨⟨RingEquiv.ofBijective e ⟨hs.injective, surjective_of_rat_cauchy_convergence e h⟩,
      hs.le_iff_le⟩⟩
  · rintro ⟨e⟩ u hu
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete
      (Rat.uniformContinuous_coe_real.comp_cauchySeq hu)
    refine ⟨e.symm b, ?_⟩
    simpa [Function.comp_def] using (e.symm.toOrderIso.continuous.tendsto b).comp hb

/-- **The least-upper-bound property from rational Cauchy limits.** Let $K$ be a linearly
ordered field with its order topology. Suppose that for all $x<y$ in $K$ some rational maps
strictly between them. Assume also that a sequence $(u_n)_{n\ge0}$ in $\mathbb Q$ has a limit
in $K$ under the rational embedding whenever it satisfies the following condition: for each
rational $\varepsilon>0$ there is an $N$ with $|u_m-u_n|<\varepsilon$ for all $m,n\ge N$.
Every nonempty subset of $K$ bounded above in $K$ then has a least upper bound in $K$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.4, Exercise 2.4.3, p. 86, https://www.jirka.org/ra/. -/
theorem exists_isLUB_of_rat_cauchy_convergence
    (hd : ∀ x y : K, x < y → ∃ q : ℚ, x < q ∧ (q : K) < y)
    (h : ∀ u : ℕ → ℚ, (∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |u m - u n| < ε) →
      ∃ a : K, Tendsto (fun n ↦ (u n : K)) atTop (𝓝 a))
    {s : Set K} (hne : s.Nonempty) (hbdd : BddAbove s) : ∃ a, IsLUB s a := by
  have hconv (u : ℕ → ℚ) (hu : CauchySeq u) := h u (by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε : ℝ) (by exact_mod_cast hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hh := hN m hm n hn
    rw [Rat.dist_eq] at hh
    exact_mod_cast hh)
  obtain ⟨e⟩ := (rat_cauchy_convergence_iff_orderRingIso_real hd).mp hconv
  let f := e.toOrderIso
  obtain ⟨b, hb⟩ := Real.exists_isLUB (hne.image f) (f.monotone.map_bddAbove hbdd)
  exact ⟨f.symm b, f.isLUB_image.mp hb⟩

end Real
