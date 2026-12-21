/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
public import MathlibExt.Probability.Combinatorics.ExtensionScan
import MathlibExt.Probability.RootedExtensionTail
import MathlibExt.Probability.RootedExtensionTailStrictMonoOnAndBijOnAndTendstoScore
import Mathlib.Tactic.Linarith

/-!
# Local and global upper tails for directed network motifs

The local event includes occurrence of the core up to isomorphism. The global scan counts
occurring positions, not the isomorphisms witnessing each occurrence.
-/

open MeasureTheory Real Filter Topology
open MathlibExt.Probability.Combinatorics.SecondMomentMethod
  (expectedCount measureReal_exists_le_expectedCount_mul)
open ProbabilityTheory.PoissonBinomial (rate)

namespace ProbabilityTheory.RootedExtension

private theorem conditionalExcess {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (A : Set Ω) (E : Fin m → Set Ω)
    (N : Ω → ℕ) (hN : ∀ ω, N ω = ∑ j, (E j).indicator (1 : Ω → ℕ) ω)
    (hi : μ A ≠ 0 → iIndepSet E μ[|A]) :
    let l := ∑ j, μ[|A].real (E j)
    (∫ ω, (N ω : ℝ) ∂μ[|A]) = l ∧
      ∀ t : ℝ, 0 < t → 0 < l → μ.real (A ∩ {ω | t ≤ excess l (N ω)}) ≤
        μ.real A * (prefactor l t * exp (-rate l t)) := by
  intro l
  have hE (j) : MeasurableSet (E j) := .of_discrete
  constructor
  · have hcast (ω) : (N ω : ℝ) = ∑ j, (E j).indicator (fun _ => (1 : ℝ)) ω := by
      rw [hN, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : ω ∈ E j <;> simp [hj]
    simp_rw [hcast]
    rw [integral_finsetSum _ (fun j _ => (integrable_const (1 : ℝ)).indicator (hE j))]
    exact Finset.sum_congr rfl fun j _ => integral_indicator_one (hE j)
  intro t ht hl
  rw [measureReal_def, ← cond_mul_eq_inter (.of_discrete : MeasurableSet A),
    ENNReal.toReal_mul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  have hc : μ A ≠ 0 := by
    intro hz
    simp [l, cond_eq_zero_of_meas_eq_zero hz] at hl
  have := cond_isProbabilityMeasure hc
  let p := fun j => μ[|A].real (E j)
  have hp (j) : p j ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hb (j) : IsBernoulliRV ((E j).indicator (1 : Ω → ℕ)) μ[|A] (p j) :=
    ⟨hp j, hasLaw_indicator_one_bernoulliMeasure (hE j).nullMeasurableSet⟩
  let n := ⌈(1 + t) * l⌉₊
  have hcut (ω) : t ≤ excess l (N ω) ↔ n ≤ ∑ j, (E j).indicator (1 : Ω → ℕ) ω := by
    rw [← hN, excess, le_div_iff₀ hl, Nat.ceil_le]
    constructor <;> intro h <;> linarith
  simp_rw [hcut]
  rw [measure_le_sum_eq_poissonBinomialTail hb (hi hc).iIndepFun_indicator
    (fun j => measurable_const.indicator (hE j)) n]
  by_cases ht' : t ≤ switchPoint l
  · rw [prefactor, ite_eq_left ht', one_mul]
    exact poissonBinomialTail_le_exp_neg_rate p hp ht.le n (Nat.le_ceil _)
  exact poissonBinomialTail_le_prefactor_mul_exp_neg_rate p hp hl t (lt_of_not_ge ht') n
    (Nat.le_ceil _)

/-- **Poisson tail bounds for local over-representation of network motifs.** In a finite
loopless directed graph with independent arcs, fix the pattern with core `H` of size `k` and
distinguished vertex of incident profile `q`. Its orbit is the deletion class. At each ordered
position `u i` let `A i` mean that the core is isomorphic to `H`. Count each of the `m` outside
vertices once if it extends the core to the pointed pattern. Assume these hits are independent
conditional on `A i` whenever that event has positive probability. This is a separate assumption:
independence of arcs (`_hEdges`) alone need not persist for hits after mixing core labellings.

The conditional mean `l i` is the sum of conditional hit probabilities (zero on a null core).
For positive mean and `t > 0`, the joint probability of occurrence and relative excess at least
`t` is at most the occurrence probability times `prefactor (l i) t * exp (-rate (l i) t)`.
For each positive mean `a`, the score increases bijectively on the positive half-line and is
asymptotic to `a * t * log t`. For `s > 0` the probability that some occurring position with
positive mean and positive excess scores at least `s` is at most the expected number of occurring
positions times `exp (-s)`. Positions are counted as indexed; the empty scan never exceeds.

Source: [E. Birmelé, *Detecting local network motifs* (pp. 908–933)][birmele2012motifs]
(not read; unverified); [E. Birmelé, *Detecting local network motifs* (§2, Theorems 2.1–2.2;
§3, Propositions 3.1–3.2)][birmele2010motifs] (not read; unverified). -/
public theorem local_and_global_motif_tail_bounds {V ι : Type*} [Finite V] [Fintype ι]
    {k m : ℕ} (μ : Measure (V → V → Bool)) [IsProbabilityMeasure μ]
    (_hEdges : iIndepSet (fun e : {e : V × V // e.1 ≠ e.2} =>
      {G : V → V → Bool | G e.val.1 e.val.2 = true}) μ)
    (u : ι → (Fin k ⊕ Fin m) ≃ V) (H : Core k) (q : Profile k) :
    let Z := fun i G => readSite (u i) G
    let A := fun i => {G | ∃ f : Equiv.Perm (Fin k),
      ∀ a b, arc (Z i G).1 a b = arc H (f a) (f b)}
    let B := fun i G => rootedProfiles (Z i G).1 H q
    let E := fun i (j : Fin m) => {G | (Z i G).2 j ∈ B i G}
    let N := fun i G => extensionCount (B i G) (Z i G).2
    let l := fun i => ∑ j, μ[|A i].real (E i j)
    (∀ i, μ (A i) ≠ 0 → iIndepSet (E i) μ[|A i]) →
      (∀ i, (∫ G, (N i G : ℝ) ∂μ[|A i]) = l i) ∧
      (∀ i (t : ℝ), 0 < t → 0 < l i → μ.real (A i ∩ {G | t ≤ excess (l i) (N i G)}) ≤
        μ.real (A i) * (prefactor (l i) t * exp (-rate (l i) t))) ∧
      (∀ a : ℝ, 0 < a → StrictMonoOn (score a) (Set.Ioi 0) ∧
        Set.BijOn (score a) (Set.Ioi 0) (Set.Ioi 0) ∧
        Tendsto (fun t => score a t / (a * t * log t)) atTop (𝓝 1)) ∧
      ∀ s : ℝ, 0 < s → μ.real {G | ∃ i, G ∈ A i ∧ ScoreAtLeast (l i) s (N i G)} ≤
        expectedCount μ A * exp (-s) := by
  intro Z A B E N l hi
  have hN (i G) : N i G = ∑ j, (E i j).indicator (1 : (V → V → Bool) → ℕ) G := by
    simp [N, extensionCount, E, Set.indicator_apply]
  have hsite (i) := conditionalExcess (μ := μ) (A i) (E i) (N i) (hN i) (hi i)
  refine ⟨fun i => (hsite i).1, fun i => (hsite i).2,
    strictMonoOn_and_bijOn_and_tendsto_score, ?_⟩
  intro s _hs
  refine measureReal_exists_le_expectedCount_mul A N (fun i => ScoreAtLeast (l i) s)
    (exp_pos _).le ?_
  rintro i n ⟨hl, hd, hs⟩
  let d := excess (l i) n
  have hsub : A i ∩ {G | n ≤ N i G} ⊆ A i ∩ {G | d ≤ excess (l i) (N i G)} := by
    rintro G ⟨hG, hn⟩
    exact ⟨hG, div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr hn) _) hl.le⟩
  refine (measureReal_mono hsub).trans (((hsite i).2 d hd hl).trans ?_)
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  calc prefactor (l i) d * exp (-rate (l i) d) ≤
        exp (log (prefactor (l i) d)) * exp (-rate (l i) d) :=
      mul_le_mul_of_nonneg_right (le_exp_log _) (exp_pos _).le
    _ = exp (-score (l i) d) := by rw [← exp_add, score, neg_sub, sub_eq_add_neg]
    _ ≤ exp (-s) := exp_le_exp.mpr (neg_le_neg hs)

end ProbabilityTheory.RootedExtension
