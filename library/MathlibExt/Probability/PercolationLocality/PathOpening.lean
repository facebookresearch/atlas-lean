/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.InsertBond
public import MathlibExt.Probability.PercolationLocality.ClusterTail

/-! # Opening a path between two large clusters -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech SimpleGraph ProductBondPercolation
open scoped NNReal

variable {V : Type*} (G : SimpleGraph V)

/-- **Two separate large components.** The vertices $u,v$ belong to distinct open components,
each containing at least $n$ vertices. Infinite components are not excluded.

Source: Local definition for the two-cluster bound used in the unimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1.1, Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def separateLarge (u v : V) (n : ℕ) : Set (Sym2 V → Bool) :=
  {ω | ω ∈ largeCluster G u n ∧ ω ∈ largeCluster G v n ∧ ¬(openSubgraph G ω).Reachable u v}

/-- **Measurability of separated large components.** For countable bond percolation this event is
measurable even when the two vertices $x,y$ lie in infinite components.

Source: Local proof for the two-cluster bound used in the unimodular case; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1.1,
Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem measurableSet_separateLarge [Countable V] (u v : V) (n : ℕ) :
    MeasurableSet (separateLarge G u v n) := by
  classical
  change MeasurableSet (largeCluster G u n ∩ (largeCluster G v n ∩ {ω | v ∈ gcluster G ω u}ᶜ))
  apply (measurableSet_largeCluster G u n).inter
  apply (measurableSet_largeCluster G v n).inter
  apply MeasurableSet.compl
  rw [← iUnion_windowConnection]
  exact MeasurableSet.iUnion fun F => Percolation.measurableSet_of_dependsOn
    (ih_indicator_dependsOn_of_event (windowConnection_dependsOn G F u v))

/-- **Reachability after adding one pair.** If each edge of $J$ already belongs to $H$ or is
one specified unordered pair, a vertex reachable from $x$ in $J$ was reachable in $H$ from
$x$ or from one of the two endpoints of the added pair.

Source: Local proof for the two-cluster bound used in the unimodular case; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1.1,
Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem reach_after_open {J H : SimpleGraph V} {u v x y : V}
    (h : ∀ a b, J.Adj a b → H.Adj a b ∨ s(a, b) = s(u, v)) (hr : J.Reachable x y) :
    H.Reachable x y ∨ H.Reachable u y ∨ H.Reachable v y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact Or.inl (.refl _)
  | @tail a b _ hab ih =>
    obtain hadj | heq := h a b hab
    · exact ih.imp (fun hx => hx.trans hadj.reachable) (fun hh => hh.imp
        (fun hu => hu.trans hadj.reachable) (fun hv => hv.trans hadj.reachable))
    · obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := Sym2.eq_iff.mp heq
      · exact Or.inr (Or.inr (.refl _))
      · exact Or.inr (Or.inl (.refl _))

/-- **One opening step.** If $u,v$ are in separate large clusters and $u$ is adjacent to $x$,
then either $u,x$ are already in separate large clusters, or forcing their bond open leaves
$x,v$ in separate large clusters.

Source: Local proof for the two-cluster bound used in the unimodular case; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1.1,
Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem separateLarge_step [DecidableEq V] {u x : V} (hux : G.Adj u x) (v : V) (n : ℕ) :
    separateLarge G u v n ⊆ separateLarge G u x n ∪
      (setOpen s(u, x)) ⁻¹' separateLarge G x v n := by
  intro ω h
  let H := openSubgraph G ω
  let J := openSubgraph G (setOpen s(u, x) ω)
  have hH : H ≤ J := by
    intro a b hab
    change ((ω s(a, b) = true ∧ a ≠ b) ∧ G.Adj a b) at hab
    refine ⟨⟨?_, hab.1.2⟩, hab.2⟩
    change setOpen s(u, x) ω s(a, b) = true
    by_cases he : s(a, b) = s(u, x)
    · rw [he]; exact setOpen_self _ _
    · exact (setOpen_of_ne he ω).trans hab.1.1
  have hnew (a b : V) (hab : J.Adj a b) : H.Adj a b ∨ s(a, b) = s(u, x) := by
    by_cases he : s(a, b) = s(u, x)
    · exact Or.inr he
    · exact Or.inl ⟨⟨(setOpen_of_ne he ω).symm.trans hab.1.1, hab.1.2⟩, hab.2⟩
  obtain ⟨hu, hv, hdis⟩ := h
  by_cases hxv : H.Reachable x v
  · exact Or.inl ⟨hu, LargeComponent.transfer H hv le_rfl hxv.symm,
      fun h' => hdis (h'.trans hxv)⟩
  · have ha : J.Adj u x := ⟨⟨setOpen_self _ _, hux.ne⟩, hux⟩
    exact Or.inr ⟨LargeComponent.transfer H hu hH ha.reachable,
      LargeComponent.transfer H hv hH (.refl _), fun h' =>
        (reach_after_open hnew h').elim hxv (fun h'' => h''.elim hdis hxv)⟩

private theorem insert_step_bound {p a b T Q : ℝ} (hp : p < 1) (hT : 0 ≤ T)
    (h : p * a ≤ p * Q + b) (hi : T * b ≤ p * Q * (1 - T) / (1 - p)) :
    T * p * a ≤ p * Q * (1 - T * p) / (1 - p) := by
  rw [le_div_iff₀ (sub_pos.mpr hp)] at hi ⊢
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hT) (sub_nonneg.mpr hp.le)
  linarith only [hs, hi]

/-- **Localized path surgery.** A bound $Q$ for two large separated clusters only has to
hold on bonds incident to the vertices of the specified walk. For $p<1$, this yields the
bound $pQ/(1-p)$ on the endpoint separation probability multiplied by $p$ to the walk length.

Source: Local proof for the two-cluster bound used in the unimodular case; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1.1,
Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem path_opening_bound_on_walk [Countable V] (p : ℝ≥0) (hp : (p : ℝ) < 1) {n : ℕ} {Q : ℝ}
    (hQ : 0 ≤ Q) {u v : V} (w : G.Walk u v) (hb : ∀ a ∈ w.support, ∀ z, G.Adj a z →
      (bernoulliProductMeasure (E := Sym2 V) p hp.le).real (separateLarge G a z n) ≤ Q) :
    (p : ℝ) ^ w.length * (bernoulliProductMeasure (E := Sym2 V) p hp.le).real
      (separateLarge G u v n) ≤ p * Q / (1 - p) := by
  classical
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp.le
  have hμ : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (bernoulliProductMeasure (E := Sym2 V) p (show p ≤ 1 from hp.le)))
  let P x y := μ.real (separateLarge G x y n)
  suffices sharp : (p : ℝ) ^ w.length * P u v ≤ p * Q * (1 - (p : ℝ) ^ w.length) / (1 - p) by
    exact sharp.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right (mul_nonneg p.2 hQ)
      (sub_le_self _ (pow_nonneg p.2 _))) (sub_nonneg.mpr hp.le))
  induction w with
  | nil =>
    have hE (x : V) : separateLarge G x x n = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun ω h => h.2.2 (.refl _)
    simp [P, hE]
  | @cons u x v hux tail ih =>
    have hstep := (measureReal_mono (μ := μ) (separateLarge_step G hux v n)
      (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    have hins := bernoulli_insert_identity p hp.le s(u, x) (measurableSet_separateLarge G x v n)
    have hi : (p : ℝ) * μ.real ((setOpen s(u, x)) ⁻¹' separateLarge G x v n) ≤ P x v :=
      hins.trans_le (measureReal_mono Set.inter_subset_right (measure_ne_top μ _))
    have oneStep : (p : ℝ) * P u v ≤ p * Q + P x v := by
      have hle := mul_le_mul_of_nonneg_left hstep p.2
      rw [mul_add] at hle
      exact hle.trans (add_le_add (mul_le_mul_of_nonneg_left
        (hb u (List.mem_cons_self ..) x hux) p.2) hi)
    rw [Walk.length_cons, pow_succ]
    exact insert_step_bound hp (pow_nonneg p.2 tail.length) oneStep
      (ih (fun a ha => hb a (List.mem_cons_of_mem _ ha)))

/-- **Path surgery for large clusters.** Suppose the probability that the endpoints of any
edge have distinct clusters with at least $n$ vertices is at most $Q$. For $0\le p<1$ and a
walk of length $k$ between $u,v$, $p^k$ times the corresponding probability at $u,v$ is at
most $pQ/(1 - p)$. Countably many vertices suffice; transitivity is not required.

Source: Local proof for the two-cluster bound used in the unimodular case; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1.1,
Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem path_opening_bound [Countable V] (p : ℝ≥0) (hp : (p : ℝ) < 1) {n : ℕ} {Q : ℝ}
    (hQ : 0 ≤ Q) (hb : ∀ u x, G.Adj u x →
      (bernoulliProductMeasure (E := Sym2 V) p hp.le).real (separateLarge G u x n) ≤ Q)
    {u v : V} (w : G.Walk u v) :
    (p : ℝ) ^ w.length * (bernoulliProductMeasure (E := Sym2 V) p hp.le).real
      (separateLarge G u v n) ≤ p * Q / (1 - p) :=
  path_opening_bound_on_walk G p hp hQ w (fun a _ => hb a)

end MathlibExt.Probability.PercolationLocality
