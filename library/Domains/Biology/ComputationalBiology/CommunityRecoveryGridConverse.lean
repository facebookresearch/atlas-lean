/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
public import MathlibExt.Probability.Distributions.PoissonCountSplitting
public import MathlibExt.Probability.Distributions.PoissonKernel
public import MathlibExt.Probability.Distributions.PoissonRace
public import MathlibExt.Probability.Independence.ProductBlocks
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Converse of the information limit on grids

This file proves `gridGraph_worstCaseError_tendsto_one`, in the namespace
`WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted`, for the model of
`Domains.Biology.ComputationalBiology.CommunityRecoveryLocality`: on the grid
`gridGraph k ((k²) ^ β)` with `0 < β < 1/2`, if eventually the expected sample size is less than
`(1 - ε)` times `gridThreshold (k²) β θ`, then the worst-case error probability of every sequence
of estimators tends to `1`.

## Proof sketch

The proof was written for this file; the source is cited for the statement only.

1. *Counts.* For a fixed labeling, the numbers of samples on the edges that agree and that
   disagree with the parity of the labels are independent over the edges, each pair with law
   `Po((1 - θ) λ) ⊗ Po(θ λ)`, and the likelihood ratio of two labelings depends only on these
   counts.
2. *Likely flips.* Flipping the label of one vertex multiplies the likelihood by
   `(θ / (1 - θ)) ^ (A - D)`, where `A` and `D` count the agreeing and disagreeing samples at that
   vertex, so the flipped labeling is at least as likely as the true one once `D ≥ A`. If, for
   every labeling, the probability that fewer than `K₀` single flips are at least as likely as the
   truth is at most `δ`, then every estimator errs on some labeling with probability at least
   `1 - 2 / (K₀ + 1) - 2 δ`.
3. *Genie events.* For a set `S` of vertices, let `F p` be the event that the samples on the
   edges from `p` to vertices outside `S` disagree at least as often as they agree, while the edges
   from `p` to the rest of `S` carry no samples. Each `F p` makes the flip at `p` likely, and two
   of these events share at most one edge without samples, so
   `P (F p ∩ F q) ≤ e^λ P (F p) P (F q)`. A second-moment bound
   (`ProbabilityTheory.measureReal_card_filter_lt_le`) then shows that fewer than `K₀` of them
   occur with small probability once `∑ P (F p)` is large.
4. *A Poisson tie.* `P (F p)` is at least the probability of a tie between the two counts on the
   outside edges times the probability that the inside edges are empty; `le_poissonTie` bounds the
   tie below by `exp (-λ d (1 - 2 √(θ (1 - θ))) - 4) / (λ d √(θ (1 - θ)) + 1)` on `d` edges.
5. *Grid geometry and asymptotics.* With `r = (k²) ^ β` and `N` the number of lattice points in
   the closed disc of radius `r`, every vertex has at most `N - 1` neighbours and the grid has at
   least `(k - 2 r)² (N - 1) / 2` edges, so the hypothesis bounds `λ (N - 1)`. If `4 β ≤ 1/2`, take
   for `S` a sublattice of spacing about `k ^ (β ε / 4)` away from the boundary; otherwise take a
   sublattice of the corner square of side `ε r / 40`, whose vertices have about a quarter of the
   neighbours of an interior vertex. In both cases `∑ P (F p)` grows like a positive power of `k`
   while `λ → 0`, which gives the limit.

## References

* Yuxin Chen, Govinda Kamath, Changho Suh and David Tse, "Community Recovery in Graphs with
  Locality", ICML 2016, PMLR 48; preprint arXiv:1602.03828, Theorem 2 (2), equation (11)
  (statement).
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.ComputationalBiology.CommunityRecoveryLocality

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal unitInterval

/-! ### Counts of agreeing and disagreeing samples on one edge -/

private theorem noisyBit_apply_self (θ : unitInterval) (b : Bool) :
    noisyBit θ b b = ENNReal.ofReal (1 - θ) := by
  simp [noisyBit, PMF.ofFintype_apply, flipMass]

private theorem noisyBit_apply_not (θ : unitInterval) (b : Bool) :
    noisyBit θ b (!b) = ENNReal.ofReal θ := by
  simp [noisyBit, PMF.ofFintype_apply, flipMass]

private theorem tsum_iidList_count (θ : unitInterval) (b : Bool) (n a : ℕ) :
    ∑' l : List Bool, (if l.count b = a then iidList (noisyBit θ b) n l else 0) =
      binomial n (σ θ) {a} := by
  induction n generalizing a with
  | zero =>
    rw [tsum_eq_single []]
    · simp only [iidList, PMF.pure_apply, List.count_nil, binomial_zero]
      by_cases ha : a = 0
      · subst ha; simp
      · simp [Ne.symm ha]
    · intro l hl
      simp [iidList, PMF.pure_apply, hl]
  | succ n ih =>
    have hstep : ∀ l : List Bool, iidList (noisyBit θ b) (n + 1) l =
        ∑' c : Bool, noisyBit θ b c *
          ∑' t : List Bool, (if l = c :: t then iidList (noisyBit θ b) n t else 0) := by
      intro l
      rw [iidList, PMF.bind_apply]
      refine tsum_congr fun c => ?_
      rw [PMF.map_apply]
      congr 1
      refine tsum_congr fun t => ?_
      congr
    have hswap : (∑' l : List Bool, if l.count b = a then
        ∑' c : Bool, noisyBit θ b c *
          ∑' t : List Bool, (if l = c :: t then iidList (noisyBit θ b) n t else 0) else 0) =
        ∑' c : Bool, noisyBit θ b c *
          ∑' t : List Bool, (if (c :: t).count b = a then iidList (noisyBit θ b) n t else 0) := by
      have h1 : ∀ l : List Bool, (if l.count b = a then
          ∑' c : Bool, noisyBit θ b c *
            ∑' t : List Bool, (if l = c :: t then iidList (noisyBit θ b) n t else 0) else 0) =
          ∑' c : Bool, ∑' t : List Bool,
            (if l = c :: t then (if (c :: t).count b = a then
              noisyBit θ b c * iidList (noisyBit θ b) n t else 0) else 0) := by
        intro l
        split_ifs with hl
        · refine tsum_congr fun c => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun t => ?_
          by_cases hlt : l = c :: t
          · subst hlt; simp [hl]
          · simp [hlt]
        · symm
          refine tsum_eq_zero_iff.mpr fun c => tsum_eq_zero_iff.mpr fun t => ?_
          by_cases hlt : l = c :: t
          · subst hlt; simp [hl]
          · simp [hlt]
      simp_rw [h1]
      rw [tsum_comm]
      refine tsum_congr fun c => ?_
      rw [tsum_comm, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun t => ?_
      rw [tsum_ite_eq]
      split_ifs <;> simp
    simp_rw [hstep]
    rw [hswap, tsum_fintype]
    have hb : ∀ t : List Bool, (b :: t).count b = t.count b + 1 := fun t => by simp
    have hnb : ∀ t : List Bool, ((!b) :: t).count b = t.count b := fun t => by
      cases b <;> simp
    have hsum : ∑ c : Bool, noisyBit θ b c *
        ∑' t : List Bool, (if (c :: t).count b = a then iidList (noisyBit θ b) n t else 0) =
        noisyBit θ b b *
          ∑' t : List Bool, (if t.count b + 1 = a then iidList (noisyBit θ b) n t else 0) +
        noisyBit θ b (!b) *
          ∑' t : List Bool, (if t.count b = a then iidList (noisyBit θ b) n t else 0) := by
      cases b <;> simp [hb, add_comm]
    rw [hsum, noisyBit_apply_self, noisyBit_apply_not, ih a]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have h0 : ∑' t : List Bool, (if t.count b + 1 = 0 then
          iidList (noisyBit θ b) n t else 0) = 0 := by simp
      rw [h0, mul_zero, zero_add, binomial_singleton, binomial_singleton,
        ← ENNReal.ofReal_mul (unitInterval.nonneg θ)]
      congr 1
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
        unitInterval.coe_symm_eq, sub_sub_cancel]
      ring
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have h1 : ∑' t : List Bool, (if t.count b + 1 = a' + 1 then
          iidList (noisyBit θ b) n t else 0) = Bin(n, σ θ) {a'} := by
        rw [← ih a']
        refine tsum_congr fun t => ?_
        simp only [Nat.add_right_cancel_iff]
      have hq : (0 : ℝ) ≤ 1 - θ := sub_nonneg.mpr (unitInterval.le_one θ)
      rw [h1, binomial_singleton, binomial_singleton, binomial_singleton,
        ← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_mul (unitInterval.nonneg θ),
        ← ENNReal.ofReal_add (mul_nonneg hq binomial_nonneg)
          (mul_nonneg (unitInterval.nonneg θ) binomial_nonneg)]
      congr 1
      simp only [unitInterval.coe_symm_eq, sub_sub_cancel]
      have hθ0 : (0 : ℝ) ≤ θ := unitInterval.nonneg θ
      rcases Nat.lt_or_ge n (a' + 1) with hn | hn
      · rw [Nat.choose_eq_zero_of_lt hn]
        rcases Nat.lt_or_ge n a' with hn' | hn'
        · rw [Nat.choose_eq_zero_of_lt hn', Nat.choose_eq_zero_of_lt (by omega)]
          simp
        · obtain rfl : a' = n := by omega
          simp [Nat.choose_self]
          ring
      · rw [Nat.choose_succ_succ', Nat.cast_add]
        obtain ⟨j, rfl⟩ : ∃ j, n = a' + 1 + j := ⟨n - (a' + 1), by omega⟩
        have e1 : a' + 1 + j + 1 - (a' + 1) = j + 1 := by omega
        have e2 : a' + 1 + j - a' = j + 1 := by omega
        have e3 : a' + 1 + j - (a' + 1) = j := by omega
        rw [e1, e2, e3]
        ring

private theorem count_add_count_not (b : Bool) (l : List Bool) :
    l.count b + l.count (!b) = l.length := by
  induction l with
  | nil => simp
  | cons c t ih =>
    rw [List.count_cons, List.count_cons, List.length_cons]
    cases b <;> cases c <;> simp at ih ⊢ <;> omega

/-- **Counts on one edge.** For the parity `b` of an edge, the numbers of samples equal to `b`
(agreeing) and to `!b` (disagreeing). -/
private def edgeCounts (b : Bool) (s : SampleList Bool) : ℕ × ℕ :=
  (s.toList.count b, s.toList.count (!b))

/-- **Law of the samples on one edge**, as in `pairwiseLaw`. -/
private noncomputable def edgeLaw (lam : ℝ≥0) (θ : unitInterval) (b : Bool) :
    Measure (SampleList Bool) :=
  ((poissonSamples lam (noisyBit θ b)).map SampleList.mk).toMeasure

private instance (lam : ℝ≥0) (θ : unitInterval) (b : Bool) :
    IsProbabilityMeasure (edgeLaw lam θ b) := by
  unfold edgeLaw; infer_instance

private theorem edgeLaw_map_edgeCounts (lam : ℝ≥0) (θ : unitInterval) (b : Bool) :
    (edgeLaw lam θ b).map (edgeCounts b) = poissonBinomialSplit lam (σ θ) := by
  have hm : Measurable (edgeCounts b) := measurable_from_top
  rw [edgeLaw, PMF.toMeasure_map _ _ hm, PMF.map_comp]
  apply Measure.ext_of_singleton
  rintro ⟨a, d⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    poissonBinomialSplit_singleton, PMF.map_apply]
  simp_rw [poissonSamples, PMF.bind_apply]
  calc _ = ∑' l : List Bool, ∑' n : ℕ, poissonPMF lam n *
        (if (a, d) = (l.count b, l.count (!b)) then iidList (noisyBit θ b) n l else 0) := by
        refine tsum_congr fun l => ?_
        by_cases h : (a, d) = (l.count b, l.count (!b))
        · have h' : (a, d) = (edgeCounts b ∘ SampleList.mk) l := h
          rw [ite_eq_left_of_eq_true _ _ (eq_true h')]
          exact tsum_congr fun n => by rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
        · have h' : ¬ (a, d) = (edgeCounts b ∘ SampleList.mk) l := h
          rw [ite_eq_right_of_eq_false _ _ (eq_false h')]
          symm
          exact tsum_eq_zero_iff.mpr fun n => by
            rw [ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero]
    _ = _ := ?_
  rw [tsum_comm, tsum_eq_single (a + d)]
  · rw [ENNReal.tsum_mul_left, poissonPMF, Measure.toPMF_apply, ← tsum_iidList_count θ b]
    congr 1
    refine tsum_congr fun l => ?_
    rw [iidList_apply]
    by_cases hl : l.length = a + d
    · have := count_add_count_not b l
      by_cases hc : l.count b = a
      · simp [hl, hc]; omega
      · have hc' : ¬ (a, d) = (l.count b, l.count (!b)) := fun h =>
          hc (congrArg Prod.fst h).symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc'), ite_eq_right_of_eq_false _ _ (eq_false hc)]
    · simp [hl]
  · intro n hn
    refine tsum_eq_zero_iff.mpr fun l => ?_
    rw [iidList_apply]
    by_cases hl : l.length = n
    · have := count_add_count_not b l
      by_cases hc : (a, d) = (l.count b, l.count (!b))
      · simp only [Prod.mk.injEq] at hc
        exact absurd (by omega) hn
      · simp [hc]
    · simp [hl]

/-! ### Independent coordinates -/

section CountSpace

variable {ι : Type*} [Fintype ι]

private theorem iIndepFun_pi_eval {β : Type*} [MeasurableSpace β] (μ : ι → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] :
    iIndepFun (fun i (w : ι → β) => w i) (Measure.pi μ) :=
  iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

/-- **Sums of independent Poisson coordinates.** Under the product of Poisson laws of rate `r`,
the sum of the coordinates in a finite set `s` has the Poisson law of rate `|s| r`. -/
private theorem hasLaw_sum_pi_poissonMeasure (r : ℝ≥0) (s : Finset ι) :
    HasLaw (fun u : ι → ℕ => ∑ e ∈ s, u e) (poissonMeasure (s.card * r))
      (Measure.pi fun _ : ι => poissonMeasure r) := by
  have h := (iIndepFun_pi_eval (fun _ : ι => poissonMeasure r)).hasLaw_sum_poissonMeasure
    (r := fun _ => r) (fun i => (measurePreserving_eval (fun _ : ι => poissonMeasure r) i).hasLaw) s
  convert h using 2
  · simp [Finset.sum_apply]
  · simp [Finset.sum_const, nsmul_eq_mul]

/-- **Joint law of the two count sums.** Under the product over `ι` of the laws
`Po(α) ⊗ Po(γ)`, the sums over `s` of the first and of the second counts are independent
Poisson counts with rates `|s| α` and `|s| γ`. -/
private theorem pi_prod_sum_sum (α γ : ℝ≥0) (s : Finset ι) (j k : ℕ) :
    Measure.pi (fun _ : ι => (poissonMeasure α).prod (poissonMeasure γ))
        {w | ∑ e ∈ s, (w e).1 = j ∧ ∑ e ∈ s, (w e).2 = k} =
      poissonMeasure (s.card * α) {j} * poissonMeasure (s.card * γ) {k} := by
  have hmp := measurePreserving_arrowProdEquivProdArrow ℕ ℕ ι
    (fun _ => poissonMeasure α) (fun _ => poissonMeasure γ)
  have hset : {w : ι → ℕ × ℕ | ∑ e ∈ s, (w e).1 = j ∧ ∑ e ∈ s, (w e).2 = k} =
      (MeasurableEquiv.arrowProdEquivProdArrow ℕ ℕ ι) ⁻¹'
        ({u : ι → ℕ | ∑ e ∈ s, u e = j} ×ˢ {v : ι → ℕ | ∑ e ∈ s, v e = k}) := by
    ext w; rfl
  rw [hset, hmp.measure_preimage
      (Set.Countable.measurableSet (Set.to_countable _)).nullMeasurableSet,
    Measure.prod_prod]
  congr 1
  · exact (hasLaw_sum_pi_poissonMeasure α s).measure_eq (p := fun x => x = j)
      (Set.Countable.measurableSet (Set.to_countable _))
  · exact (hasLaw_sum_pi_poissonMeasure γ s).measure_eq (p := fun x => x = k)
      (Set.Countable.measurableSet (Set.to_countable _))

end CountSpace

/-! ### Counts under the pairwise law -/

section Pairwise

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Agreement counts.** On every edge `e`, the numbers of samples agreeing and disagreeing
with the parity of `e` under `X`. -/
private def countVec (G : SimpleGraph V) (X : V → Bool) (ω : G.edgeSet → SampleList Bool) :
    G.edgeSet → ℕ × ℕ :=
  fun e => edgeCounts (edgeParity X e) (ω e)

/-- **Law of the two counts on one edge**: `Po((1 - θ) λ) ⊗ Po(θ λ)`. -/
private noncomputable def countPairLaw (lam : ℝ≥0) (θ : unitInterval) : Measure (ℕ × ℕ) :=
  (poissonMeasure (unitInterval.toNNReal (σ θ) * lam)).prod
    (poissonMeasure (unitInterval.toNNReal θ * lam))

private instance (lam : ℝ≥0) (θ : unitInterval) : IsProbabilityMeasure (countPairLaw lam θ) := by
  unfold countPairLaw; infer_instance

omit [DecidableEq V] in
private theorem pairwiseLaw_map_countVec (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ≥0)
    (θ : unitInterval) (X : V → Bool) :
    (pairwiseLaw G lam θ X).map (countVec G X) =
      Measure.pi (fun _ : G.edgeSet => countPairLaw lam θ) := by
  have h := Measure.pi_map_pi (μ := fun e : G.edgeSet => edgeLaw lam θ (edgeParity X e))
    (f := fun e => edgeCounts (edgeParity X e)) (fun e => measurable_from_top.aemeasurable)
  refine h.trans ?_
  congr 1
  funext e
  rw [edgeLaw_map_edgeCounts, poissonBinomialSplit_eq_prod, unitInterval.symm_symm]
  rfl

private theorem noisyBit_apply_eq (θ : unitInterval) (b c : Bool) :
    noisyBit θ b c = if c = b then ENNReal.ofReal (1 - θ) else ENNReal.ofReal θ := by
  cases b <;> cases c <;> simp [noisyBit, PMF.ofFintype_apply, flipMass]

/-- **Mass of a list of noisy bits.** -/
private theorem list_map_noisyBit_prod (θ : unitInterval) (b : Bool) (l : List Bool) :
    (l.map (noisyBit θ b)).prod =
      ENNReal.ofReal (1 - θ) ^ l.count b * ENNReal.ofReal θ ^ l.count (!b) := by
  induction l with
  | nil => simp
  | cons c t ih =>
    rw [List.map_cons, List.prod_cons, ih, noisyBit_apply_eq, List.count_cons, List.count_cons]
    cases b <;> cases c <;> simp [pow_succ] <;> ring

/-- **Flip of one label.** -/
private def flipAt (i : V) (X : V → Bool) : V → Bool := Function.update X i (!X i)

omit [Fintype V] in
private theorem edgeParity_flipAt {G : SimpleGraph V} (i : V) (X : V → Bool) {e : Sym2 V}
    (he : e ∈ G.edgeSet) :
    edgeParity (flipAt i X) e = if i ∈ e then !edgeParity X e else edgeParity X e := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := G.ne_of_adj he
    simp only [edgeParity, Sym2.lift_mk, Sym2.mem_iff, flipAt]
    by_cases hiu : i = u
    · subst hiu
      simp [Function.update_of_ne huv.symm]
    · by_cases hiv : i = v
      · subst hiv
        simp [Ne.symm hiu]
      · simp [Function.update_of_ne (Ne.symm hiu), Function.update_of_ne (Ne.symm hiv), hiu, hiv]

/-- **Edges at a vertex.** -/
private def incEdges (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : Finset G.edgeSet :=
  Finset.univ.filter (fun e => i ∈ (e : Sym2 V))

private theorem ofReal_pow_mul_pow_le {θ : unitInterval} (hθ : (θ : ℝ) ≤ 1 / 2) {A D : ℕ}
    (h : A ≤ D) :
    ENNReal.ofReal (1 - θ) ^ A * ENNReal.ofReal θ ^ D ≤
      ENNReal.ofReal (1 - θ) ^ D * ENNReal.ofReal θ ^ A := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  have hle : ENNReal.ofReal θ ≤ ENNReal.ofReal (1 - θ) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  calc ENNReal.ofReal (1 - θ) ^ A * ENNReal.ofReal θ ^ (A + t)
      = (ENNReal.ofReal (1 - θ) ^ A * ENNReal.ofReal θ ^ A) * ENNReal.ofReal θ ^ t := by
        rw [pow_add]; ring
    _ ≤ (ENNReal.ofReal (1 - θ) ^ A * ENNReal.ofReal θ ^ A) * ENNReal.ofReal (1 - θ) ^ t := by
        gcongr
    _ = ENNReal.ofReal (1 - θ) ^ (A + t) * ENNReal.ofReal θ ^ A := by
        rw [pow_add]; ring

/-- **For `θ ≤ 1/2`, a single flip is at least as likely when the samples at the vertex disagree
at least as often as they agree.** -/
private theorem pairwiseLaw_singleton_le_flipAt (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ≥0)
    {θ : unitInterval} (hθ : (θ : ℝ) ≤ 1 / 2) (X : V → Bool) (ω : G.edgeSet → SampleList Bool)
    (i : V)
    (h : ∑ e ∈ incEdges G i, (countVec G X ω e).1 ≤ ∑ e ∈ incEdges G i, (countVec G X ω e).2) :
    pairwiseLaw G lam θ X {ω} ≤ pairwiseLaw G lam θ (flipAt i X) {ω} := by
  classical
  rw [pairwiseLaw_singleton, pairwiseLaw_singleton,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : G.edgeSet => i ∈ (e : Sym2 V)),
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : G.edgeSet => i ∈ (e : Sym2 V))]
  have hnon : ∏ e ∈ Finset.univ.filter (fun e : G.edgeSet => ¬ i ∈ (e : Sym2 V)),
      poissonSamples lam (noisyBit θ (edgeParity (flipAt i X) e)) (ω e).toList =
      ∏ e ∈ Finset.univ.filter (fun e : G.edgeSet => ¬ i ∈ (e : Sym2 V)),
        poissonSamples lam (noisyBit θ (edgeParity X e)) (ω e).toList := by
    refine Finset.prod_congr rfl fun e he => ?_
    rw [Finset.mem_filter] at he
    rw [edgeParity_flipAt i X e.2, ite_eq_right_of_eq_false _ _ (eq_false he.2)]
  have hinc : ∏ e ∈ Finset.univ.filter (fun e : G.edgeSet => i ∈ (e : Sym2 V)),
      poissonSamples lam (noisyBit θ (edgeParity (flipAt i X) e)) (ω e).toList =
      ∏ e ∈ Finset.univ.filter (fun e : G.edgeSet => i ∈ (e : Sym2 V)),
        (ENNReal.ofReal (Real.exp (-lam) * lam ^ (ω e).toList.length /
            (Nat.factorial (ω e).toList.length : ℝ)) *
          (ENNReal.ofReal (1 - θ) ^ (countVec G X ω e).2 *
            ENNReal.ofReal θ ^ (countVec G X ω e).1)) := by
    refine Finset.prod_congr rfl fun e he => ?_
    rw [Finset.mem_filter] at he
    rw [edgeParity_flipAt i X e.2, ite_eq_left_of_eq_true _ _ (eq_true he.2), poissonSamples_apply,
      list_map_noisyBit_prod,
      Bool.not_not]
    rfl
  have hincX : ∏ e ∈ Finset.univ.filter (fun e : G.edgeSet => i ∈ (e : Sym2 V)),
      poissonSamples lam (noisyBit θ (edgeParity X e)) (ω e).toList =
      ∏ e ∈ Finset.univ.filter (fun e : G.edgeSet => i ∈ (e : Sym2 V)),
        (ENNReal.ofReal (Real.exp (-lam) * lam ^ (ω e).toList.length /
            (Nat.factorial (ω e).toList.length : ℝ)) *
          (ENNReal.ofReal (1 - θ) ^ (countVec G X ω e).1 *
            ENNReal.ofReal θ ^ (countVec G X ω e).2)) := by
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [poissonSamples_apply, list_map_noisyBit_prod]
    rfl
  rw [hnon, hinc, hincX]
  gcongr ?_ * _
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  gcongr _ * ?_
  unfold incEdges at h
  exact ofReal_pow_mul_pow_le hθ h

end Pairwise

/-! ### From many likely single flips to a large worst-case error -/

section Bayes

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] [Countable Ω]
  [MeasurableSingletonClass Ω]

omit [Fintype V] in
private theorem flipAt_injective (x : V → Bool) : Function.Injective (fun i => flipAt i x) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp only [flipAt, Function.update_self, Function.update_of_ne hij] at this
  exact Bool.not_ne_self (x i) this

omit [Fintype V] in
private theorem flipAt_ne (i : V) (x : V → Bool) : flipAt i x ≠ x := fun h => by
  have := congrFun h i
  simp only [flipAt, Function.update_self] at this
  exact Bool.not_ne_self (x i) this

/-- **Number of single flips at least as likely as `x`.** -/
private noncomputable def likelyFlips (law : (V → Bool) → Measure Ω) (S : Finset V) (x : V → Bool)
    (ω : Ω) : ℕ :=
  (S.filter (fun i => law x {ω} ≤ law (flipAt i x) {ω})).card

omit [Countable Ω] [MeasurableSingletonClass Ω] in
private theorem card_add_one_mul_le_sum (law : (V → Bool) → Measure Ω) (S : Finset V) (x : V → Bool)
    (ω : Ω) :
    ((likelyFlips law S x ω : ℝ≥0∞) + 1) * law x {ω} ≤ ∑ X, law X {ω} := by
  set F := S.filter (fun i => law x {ω} ≤ law (flipAt i x) {ω}) with hF
  set T := insert x (F.image (fun i => flipAt i x)) with hT
  have hx : x ∉ F.image (fun i => flipAt i x) := by
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun i _ h => flipAt_ne i x h
  have hcard : T.card = F.card + 1 := by
    rw [hT, Finset.card_insert_of_notMem hx,
      Finset.card_image_of_injective _ (flipAt_injective x)]
  have hle : ∀ X ∈ T, law x {ω} ≤ law X {ω} := by
    intro X hX
    rw [hT, Finset.mem_insert, Finset.mem_image] at hX
    rcases hX with rfl | ⟨i, hi, rfl⟩
    · exact le_rfl
    · exact (Finset.mem_filter.mp hi).2
  calc ((likelyFlips law S x ω : ℝ≥0∞) + 1) * law x {ω}
      = ∑ _X ∈ T, law x {ω} := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, likelyFlips]
        push_cast; rfl
    _ ≤ ∑ X ∈ T, law X {ω} := Finset.sum_le_sum hle
    _ ≤ ∑ X, law X {ω} := Finset.sum_le_sum_of_subset (Finset.subset_univ T)

private theorem sum_measure_recovers_le (law : (V → Bool) → Measure Ω)
    [∀ X, IsProbabilityMeasure (law X)] (hflip : ∀ X, law (flipLabels X) = law X)
    [Nonempty V] (S : Finset V) (K₀ : ℕ) (ψ : Ω → V → Bool) :
    ∑ X, law X {ω | RecoversUpToFlip X (ψ ω)} ≤
      2 * (∑ X, law X {ω | likelyFlips law S X ω < K₀} +
        (Fintype.card (V → Bool) : ℝ≥0∞) / ((K₀ : ℝ≥0∞) + 1)) := by
  have hmeas : ∀ A : Set Ω, MeasurableSet A :=
    fun A => Set.Countable.measurableSet (Set.to_countable A)
  -- step 1: the sum of success probabilities
  have hstep1 : ∑ X, law X {ω | RecoversUpToFlip X (ψ ω)} = 2 * ∑' ω, law (ψ ω) {ω} := by
    have h1 : ∀ X, law X {ω | RecoversUpToFlip X (ψ ω)} =
        ∑' ω, {ω | RecoversUpToFlip X (ψ ω)}.indicator (fun ω => law X {ω}) ω :=
      fun X => (Measure.tsum_indicator_apply_singleton _ _ (hmeas _)).symm
    simp_rw [h1]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← ENNReal.tsum_mul_left]
    refine tsum_congr fun ω => ?_
    have hne : ψ ω ≠ flipLabels (ψ ω) := by
      intro h
      obtain ⟨i⟩ := ‹Nonempty V›
      have := congrFun h i
      simp only [flipLabels] at this
      exact Bool.not_ne_self _ this.symm
    have hsplit : ∀ X : V → Bool,
        {ω | RecoversUpToFlip X (ψ ω)}.indicator (fun ω => law X {ω}) ω =
          (if X = ψ ω then law (ψ ω) {ω} else 0) +
            (if X = flipLabels (ψ ω) then law (ψ ω) {ω} else 0) := by
      intro X
      by_cases h1 : X = ψ ω
      · have hmem : ω ∈ {ω | RecoversUpToFlip X (ψ ω)} := Or.inl h1.symm
        have h2 : ¬ X = flipLabels (ψ ω) := fun h => hne (h1.symm.trans h)
        rw [Set.indicator_of_mem hmem, ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_right_of_eq_false _ _ (eq_false h2), add_zero, h1]
      · by_cases h2 : X = flipLabels (ψ ω)
        · have hmem : ω ∈ {ω | RecoversUpToFlip X (ψ ω)} := by
            refine Or.inr ?_
            rw [h2, flipLabels_flipLabels]
          rw [Set.indicator_of_mem hmem, ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_left_of_eq_true _ _ (eq_true h2), zero_add, h2, hflip]
        · have hmem : ω ∉ {ω | RecoversUpToFlip X (ψ ω)} := by
            rintro (h | h)
            · exact h1 h.symm
            · apply h2; rw [h, flipLabels_flipLabels]
          rw [Set.indicator_of_notMem hmem, ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h2), add_zero]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [two_mul]
  -- step 2: bound each term
  have hstep2 : ∀ ω, law (ψ ω) {ω} ≤
      ∑ X, (if likelyFlips law S X ω < K₀ then law X {ω} else 0) +
        (∑ X, law X {ω}) / ((K₀ : ℝ≥0∞) + 1) := by
    intro ω
    by_cases hK : likelyFlips law S (ψ ω) ω < K₀
    · refine le_add_right ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun X =>
        if likelyFlips law S X ω < K₀ then law X {ω} else 0) (fun _ _ => zero_le)
        (Finset.mem_univ (ψ ω)))
      simp [hK]
    · refine le_add_left ?_
      rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
      refine le_trans ?_ (card_add_one_mul_le_sum law S (ψ ω) ω)
      gcongr
      exact_mod_cast not_lt.mp hK
  rw [hstep1]
  gcongr 2 * ?_
  calc ∑' ω, law (ψ ω) {ω}
      ≤ ∑' ω, (∑ X, (if likelyFlips law S X ω < K₀ then law X {ω} else 0) +
          (∑ X, law X {ω}) / ((K₀ : ℝ≥0∞) + 1)) := tsum_le_tsum hstep2
    _ = ∑ X, law X {ω | likelyFlips law S X ω < K₀} +
          (Fintype.card (V → Bool) : ℝ≥0∞) / ((K₀ : ℝ≥0∞) + 1) := by
        rw [tsum_add]
        congr 1
        · rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [← Measure.tsum_indicator_apply_singleton _ _ (hmeas _)]
          refine tsum_congr fun b => ?_
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        · simp_rw [div_eq_mul_inv]
          rw [ENNReal.tsum_mul_right, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
          congr 1
          have : ∀ X, ∑' ω, law X {ω} = 1 := fun X => by
            rw [← measure_univ (μ := law X), ← Measure.tsum_indicator_apply_singleton _ _
              MeasurableSet.univ]
            simp
          simp [this]

omit [Fintype V] in
/-- **Many likely single flips force a large worst-case error.** If, under every labelling `X`,
fewer than `K₀` vertices of `S` have a single flip at least as likely as `X` with probability at
most `δ`, then every estimator has worst-case error at least `1 - 2 / (K₀ + 1) - 2 δ`. -/
private theorem worstCaseError_ge_of_likelyFlips (law : (V → Bool) → Measure Ω)
    [∀ X, IsProbabilityMeasure (law X)] (hflip : ∀ X, law (flipLabels X) = law X)
    [Finite V] [Nonempty V] (S : Finset V) (K₀ : ℕ) (δ : ℝ)
    (hδ : ∀ X, (law X).real {ω | likelyFlips law S X ω < K₀} ≤ δ) (ψ : Ω → V → Bool) :
    1 - 2 / ((K₀ : ℝ) + 1) - 2 * δ ≤ worstCaseError law ψ := by
  have := Fintype.ofFinite V
  have hmeas : ∀ A : Set Ω, MeasurableSet A :=
    fun A => Set.Countable.measurableSet (Set.to_countable A)
  set N : ℕ := Fintype.card (V → Bool) with hN
  have hNpos : (0 : ℝ) < N := by
    rw [hN]; exact_mod_cast Fintype.card_pos
  have hsum := sum_measure_recovers_le law hflip S K₀ ψ
  have hfin : 2 * (∑ X, law X {ω | likelyFlips law S X ω < K₀} +
      (N : ℝ≥0∞) / ((K₀ : ℝ≥0∞) + 1)) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
    · exact ENNReal.sum_ne_top.mpr fun X _ => measure_ne_top _ _
    · exact ENNReal.div_ne_top (by simp) (by simp)
  have hreal := ENNReal.toReal_mono hfin hsum
  rw [ENNReal.toReal_sum (fun X _ => measure_ne_top _ _), ENNReal.toReal_mul,
    ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun X _ => measure_ne_top _ _)
      (ENNReal.div_ne_top (by simp) (by simp)),
    ENNReal.toReal_sum (fun X _ => measure_ne_top _ _), ENNReal.toReal_div] at hreal
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at hreal
  have hadd : ((K₀ : ℝ≥0∞) + 1).toReal = (K₀ : ℝ) + 1 := by
    rw [ENNReal.toReal_add (by simp) (by simp)]; simp
  rw [hadd] at hreal
  -- error probabilities
  have herr : ∀ X, errorProb law ψ X = 1 - (law X).real {ω | RecoversUpToFlip X (ψ ω)} := by
    intro X
    rw [errorProb, show {ω | ¬ RecoversUpToFlip X (ψ ω)} = {ω | RecoversUpToFlip X (ψ ω)}ᶜ
      from rfl, probReal_compl_eq_one_sub (hmeas _)]
  have hsum_err : ∑ X, errorProb law ψ X ≤ N * worstCaseError law ψ := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun X => errorProb law ψ X)
      (worstCaseError law ψ) (fun X _ => errorProb_le_worstCaseError ψ X)
    simpa [hN, nsmul_eq_mul] using this
  have hδsum : ∑ X, (law X).real {ω | likelyFlips law S X ω < K₀} ≤ N * δ := by
    have := Finset.sum_le_card_nsmul Finset.univ
      (fun X => (law X).real {ω | likelyFlips law S X ω < K₀}) δ (fun X _ => hδ X)
    simpa [hN, nsmul_eq_mul] using this
  simp_rw [herr] at hsum_err
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum_err
  simp only [measureReal_def] at hreal hδsum
  have key : (N : ℝ) * (1 - 2 / ((K₀ : ℝ) + 1) - 2 * δ) ≤ N * worstCaseError law ψ := by
    have h1 : (N : ℝ) * (1 - 2 / ((K₀ : ℝ) + 1) - 2 * δ) =
        N - 2 * (N * δ + N / ((K₀ : ℝ) + 1)) := by ring
    rw [h1]
    simp only [measureReal_def] at hsum_err
    linarith
  exact le_of_mul_le_mul_left key hNpos

end Bayes



/-! ### The genie events on the count space -/

section Genie

variable {E ι : Type*} [Fintype E] [DecidableEq E]

private theorem countPairLaw_zero (lam : ℝ≥0) (θ : unitInterval) :
    countPairLaw lam θ {(0, 0)} = ENNReal.ofReal (Real.exp (-lam)) := by
  rw [countPairLaw, ← Set.singleton_prod_singleton, Measure.prod_prod, poissonMeasure_singleton,
    poissonMeasure_singleton, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, NNReal.coe_mul,
    unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  rw [← Real.exp_add]
  congr 1
  ring

/-- the event that no sample lies on the edges of `s` -/
private def noSamples (s : Finset E) : Set (E → ℕ × ℕ) := {w | ∀ e ∈ s, w e = (0, 0)}

/-- the event that the samples on `s` disagree at least as often as they agree -/
private def disagreeMore (s : Finset E) : Set (E → ℕ × ℕ) :=
  {w | ∑ e ∈ s, (w e).1 ≤ ∑ e ∈ s, (w e).2}

omit [DecidableEq E] in
private theorem pi_noSamples (lam : ℝ≥0) (θ : unitInterval) (s : Finset E) :
    (Measure.pi fun _ : E => countPairLaw lam θ).real (noSamples s) =
      Real.exp (-(lam : ℝ) * s.card) := by
  have h : (Measure.pi fun _ : E => countPairLaw lam θ) (noSamples s) =
      ∏ e ∈ s, countPairLaw lam θ {(0, 0)} :=
    Measure.pi_pi_finset (fun _ : E => countPairLaw lam θ) (fun _ => {(0, 0)}) s
  rw [measureReal_def, h, Finset.prod_const, countPairLaw_zero,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, ENNReal.toReal_ofReal (by positivity),
    ← Real.exp_nat_mul]
  ring_nf

omit [Fintype E] in
private theorem noSamples_union (s t : Finset E) :
    noSamples (s ∪ t) = noSamples s ∩ noSamples t := by
  ext w
  simp only [noSamples, Finset.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h; exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  · rintro ⟨h1, h2⟩ e (he | he)
    · exact h1 e he
    · exact h2 e he

omit [Fintype E] [DecidableEq E] in
private theorem dependsOn_noSamples (s : Finset E) (w w' : E → ℕ × ℕ) (h : ∀ i ∈ s, w i = w' i)
    (hw : w ∈ noSamples s) : w' ∈ noSamples s := fun e he => (h e he) ▸ hw e he

omit [Fintype E] [DecidableEq E] in
private theorem dependsOn_disagreeMore (s : Finset E) (w w' : E → ℕ × ℕ) (h : ∀ i ∈ s, w i = w' i)
    (hw : w ∈ disagreeMore s) : w' ∈ disagreeMore s := by
  simp only [disagreeMore, Set.mem_ofPred_eq] at hw ⊢
  rwa [← Finset.sum_congr rfl (fun e he => congrArg Prod.fst (h e he)),
    ← Finset.sum_congr rfl (fun e he => congrArg Prod.snd (h e he))]

omit [Fintype E] [DecidableEq E] in
private theorem dependsOn_inter {s : Finset E} {A B : Set (E → ℕ × ℕ)}
    (hA : ∀ w w' : E → ℕ × ℕ, (∀ i ∈ s, w i = w' i) → w ∈ A → w' ∈ A)
    (hB : ∀ w w' : E → ℕ × ℕ, (∀ i ∈ s, w i = w' i) → w ∈ B → w' ∈ B) :
    ∀ w w' : E → ℕ × ℕ, (∀ i ∈ s, w i = w' i) → w ∈ A ∩ B → w' ∈ A ∩ B :=
  fun w w' h hw => ⟨hA w w' h hw.1, hB w w' h hw.2⟩

omit [Fintype E] [DecidableEq E] in
private theorem dependsOn_mono {s t : Finset E} (hst : s ⊆ t) {A : Set (E → ℕ × ℕ)}
    (hA : ∀ w w' : E → ℕ × ℕ, (∀ i ∈ s, w i = w' i) → w ∈ A → w' ∈ A) :
    ∀ w w' : E → ℕ × ℕ, (∀ i ∈ t, w i = w' i) → w ∈ A → w' ∈ A :=
  fun w w' h hw => hA w w' (fun i hi => h i (hst hi)) hw

open Classical in
/-- **The genie bound on the count space.** For finite sets of external edges `Ext p`
(pairwise disjoint) and internal edges `Int p` (disjoint from every external set, and two of
them sharing at most one edge), let `F p` be the event that the external samples of `p` disagree
at least as often as they agree and that no internal edge of `p` carries a sample. Then fewer
than `K₀` of the events `F p`, `p ∈ S`, occur with probability at most
`(μ + (exp λ - 1) μ²) / (μ - K₀)²`, where `μ = ∑ P (F p) > K₀`. -/
private theorem pi_card_genie_lt_le (lam : ℝ≥0) (θ : unitInterval) (S : Finset ι)
    (Ext Int : ι → Finset E)
    (hExt : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (Ext p) (Ext q))
    (hEI : ∀ p ∈ S, ∀ q ∈ S, Disjoint (Ext p) (Int q))
    (hII : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (Int p ∩ Int q).card ≤ 1)
    (K₀ : ℕ)
    (hμ : (K₀ : ℝ) < ∑ p ∈ S, (Measure.pi fun _ : E => countPairLaw lam θ).real
      (disagreeMore (Ext p) ∩ noSamples (Int p))) :
    (Measure.pi fun _ : E => countPairLaw lam θ).real
        {w | (S.filter (fun p => w ∈ disagreeMore (Ext p) ∩ noSamples (Int p))).card < K₀} ≤
      ((∑ p ∈ S, (Measure.pi fun _ : E => countPairLaw lam θ).real
          (disagreeMore (Ext p) ∩ noSamples (Int p))) +
        (Real.exp lam - 1) * (∑ p ∈ S, (Measure.pi fun _ : E => countPairLaw lam θ).real
          (disagreeMore (Ext p) ∩ noSamples (Int p))) ^ 2) /
        ((∑ p ∈ S, (Measure.pi fun _ : E => countPairLaw lam θ).real
          (disagreeMore (Ext p) ∩ noSamples (Int p))) - K₀) ^ 2 := by
  classical
  set Q := Measure.pi fun _ : E => countPairLaw lam θ with hQ
  have hmeas : ∀ A : Set (E → ℕ × ℕ), MeasurableSet A :=
    fun A => Set.Countable.measurableSet (Set.to_countable A)
  -- product formulas
  have hindep : ∀ {s t : Finset E}, Disjoint s t → ∀ (A B : Set (E → ℕ × ℕ)),
      (∀ w w' : E → ℕ × ℕ, (∀ i ∈ s, w i = w' i) → w ∈ A → w' ∈ A) →
      (∀ w w' : E → ℕ × ℕ, (∀ i ∈ t, w i = w' i) → w ∈ B → w' ∈ B) →
      Q.real (A ∩ B) = Q.real A * Q.real B := by
    intro s t hst A B hA hB
    rw [measureReal_def, measureReal_def, measureReal_def, hQ,
      Measure.pi_inter_eq_mul_of_dependsOn _ hst hA hB, ENNReal.toReal_mul]
  have hF : ∀ p ∈ S, Q.real (disagreeMore (Ext p) ∩ noSamples (Int p)) =
      Q.real (disagreeMore (Ext p)) * Q.real (noSamples (Int p)) := fun p hp =>
    hindep (hEI p hp p hp) _ _ (dependsOn_disagreeMore _) (dependsOn_noSamples _)
  have hFF : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      Q.real ((disagreeMore (Ext p) ∩ noSamples (Int p)) ∩
        (disagreeMore (Ext q) ∩ noSamples (Int q))) ≤
      Real.exp lam * (Q.real (disagreeMore (Ext p) ∩ noSamples (Int p)) *
        Q.real (disagreeMore (Ext q) ∩ noSamples (Int q))) := by
    intro p hp q hq hpq
    have hset : (disagreeMore (Ext p) ∩ noSamples (Int p)) ∩
        (disagreeMore (Ext q) ∩ noSamples (Int q)) =
        disagreeMore (Ext p) ∩ (disagreeMore (Ext q) ∩ noSamples (Int p ∪ Int q)) := by
      rw [noSamples_union]
      ext w
      simp only [Set.mem_inter_iff]
      tauto
    have hd1 : Disjoint (Ext p) (Ext q ∪ (Int p ∪ Int q)) :=
      Finset.disjoint_union_right.mpr ⟨hExt p hp q hq hpq,
        Finset.disjoint_union_right.mpr ⟨hEI p hp p hp, hEI p hp q hq⟩⟩
    have hd2 : Disjoint (Ext q) (Int p ∪ Int q) :=
      Finset.disjoint_union_right.mpr ⟨hEI q hq p hp, hEI q hq q hq⟩
    rw [hset, hindep hd1 _ _ (dependsOn_disagreeMore _)
        (dependsOn_inter (dependsOn_mono Finset.subset_union_left (dependsOn_disagreeMore _))
          (dependsOn_mono Finset.subset_union_right (dependsOn_noSamples _))),
      hindep hd2 _ _ (dependsOn_disagreeMore _) (dependsOn_noSamples _),
      hF p hp, hF q hq, hQ, pi_noSamples, pi_noSamples, pi_noSamples]
    have hcard : ((Int p).card : ℝ) + (Int q).card - 1 ≤ ((Int p ∪ Int q).card : ℝ) := by
      have h1 := Finset.card_union_add_card_inter (Int p) (Int q)
      have h2 := hII p hp q hq hpq
      have : (Int p).card + (Int q).card ≤ (Int p ∪ Int q).card + 1 := by omega
      have : ((Int p).card : ℝ) + (Int q).card ≤ (Int p ∪ Int q).card + 1 := by exact_mod_cast this
      linarith
    have hexp : Real.exp (-(lam : ℝ) * (Int p ∪ Int q).card) ≤
        Real.exp lam * (Real.exp (-(lam : ℝ) * (Int p).card) *
          Real.exp (-(lam : ℝ) * (Int q).card)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hl : (0 : ℝ) ≤ lam := lam.coe_nonneg
      nlinarith
    set a := (Measure.pi fun _ : E => countPairLaw lam θ).real (disagreeMore (Ext p))
    set b := (Measure.pi fun _ : E => countPairLaw lam θ).real (disagreeMore (Ext q))
    have ha : 0 ≤ a := measureReal_nonneg
    have hb : 0 ≤ b := measureReal_nonneg
    calc a * (b * Real.exp (-(lam : ℝ) * (Int p ∪ Int q).card))
        ≤ a * (b * (Real.exp lam * (Real.exp (-(lam : ℝ) * (Int p).card) *
            Real.exp (-(lam : ℝ) * (Int q).card)))) := by gcongr
      _ = Real.exp lam * (a * Real.exp (-(lam : ℝ) * (Int p).card) *
            (b * Real.exp (-(lam : ℝ) * (Int q).card))) := by ring
  convert measureReal_card_filter_lt_le Q S (fun p => disagreeMore (Ext p) ∩ noSamples (Int p))
    (fun p _ => hmeas _) (Real.exp_pos _).le hFF K₀ hμ

omit [DecidableEq E] in
/-- **Lower bound for the external event.** Under the product of the laws
`Po((1 - θ) λ) ⊗ Po(θ λ)`, the samples on a set `s` of `m` edges disagree at least as often as
they agree with probability at least
`exp (-λ m (1 - 2 √(θ (1 - θ))) - 4) / (λ m √(θ (1 - θ)) + 1)²`. -/
private theorem pi_disagreeMore_ge (lam : ℝ≥0) (θ : unitInterval) (s : Finset E) :
    Real.exp (-(lam * s.card * (1 - 2 * Real.sqrt (θ * (1 - θ)))) - 4) /
        (lam * s.card * Real.sqrt (θ * (1 - θ)) + 1) ^ 2 ≤
      (Measure.pi fun _ : E => countPairLaw lam θ).real (disagreeMore s) := by
  set a : ℝ≥0 := s.card * (unitInterval.toNNReal (σ θ) * lam) with ha
  set b : ℝ≥0 := s.card * (unitInterval.toNNReal θ * lam) with hb
  set f : (E → ℕ × ℕ) → ℕ × ℕ := fun w => (∑ e ∈ s, (w e).1, ∑ e ∈ s, (w e).2) with hf
  have hmap : (Measure.pi fun _ : E => countPairLaw lam θ).map f =
      (poissonMeasure a).prod (poissonMeasure b) := by
    refine Measure.ext_of_singleton fun z => ?_
    have hpre : f ⁻¹' {z} =
        {w : E → ℕ × ℕ | ∑ e ∈ s, (w e).1 = z.1 ∧ ∑ e ∈ s, (w e).2 = z.2} := by
      ext w
      simp [hf, Prod.ext_iff]
    have hz : ({z} : Set (ℕ × ℕ)) = {z.1} ×ˢ {z.2} := by rw [Set.singleton_prod_singleton]
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hpre]
    conv_rhs => rw [hz, Measure.prod_prod]
    exact pi_prod_sum_sum _ _ s z.1 z.2
  have hsub : f ⁻¹' {z : ℕ × ℕ | z.1 = z.2} ⊆ disagreeMore s := by
    intro w hw
    simp only [hf, Set.mem_preimage, Set.mem_ofPred_eq] at hw
    simp only [disagreeMore, Set.mem_ofPred_eq]
    exact hw.le
  have h1 := le_poissonTie a b
  rw [← hmap, Measure.map_apply (measurable_of_countable _)
    (Set.Countable.measurableSet (Set.to_countable _))] at h1
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) (h1.trans (measure_mono hsub))
  rw [ENNReal.toReal_ofReal (by positivity)] at h2
  refine le_trans ?_ h2
  have hθ0 : (0 : ℝ) ≤ θ := unitInterval.nonneg θ
  have hθ1 : (θ : ℝ) ≤ 1 := unitInterval.le_one θ
  have hsum : (a : ℝ) + b = lam * s.card := by
    simp only [ha, hb, NNReal.coe_mul, NNReal.coe_natCast, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
    ring
  have hprod : Real.sqrt ((a : ℝ) * b) = lam * s.card * Real.sqrt (θ * (1 - θ)) := by
    have : (a : ℝ) * b = (lam * s.card) ^ 2 * (θ * (1 - θ)) := by
      simp only [ha, hb, NNReal.coe_mul, NNReal.coe_natCast, unitInterval.coe_toNNReal,
        unitInterval.coe_symm_eq]
      ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsq : (Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)) ^ 2 =
      lam * s.card * (1 - 2 * Real.sqrt (θ * (1 - θ))) := by
    rw [sub_sq, Real.sq_sqrt a.coe_nonneg, Real.sq_sqrt b.coe_nonneg, mul_assoc 2,
      ← Real.sqrt_mul a.coe_nonneg, hprod]
    linear_combination hsum
  rw [hsq, hprod]
  set x := (lam : ℝ) * s.card * Real.sqrt (θ * (1 - θ)) with hx
  have hx0 : 0 ≤ x := by positivity
  rw [Real.exp_sub, div_div]
  apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
  have : x + 1 ≤ (x + 1) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le

omit [DecidableEq E] in
/-- **Product formula for one genie event.** -/
private theorem pi_genie_eq (lam : ℝ≥0) (θ : unitInterval) {s t : Finset E} (hst : Disjoint s t) :
    (Measure.pi fun _ : E => countPairLaw lam θ).real (disagreeMore s ∩ noSamples t) =
      (Measure.pi fun _ : E => countPairLaw lam θ).real (disagreeMore s) *
        Real.exp (-(lam : ℝ) * t.card) := by
  rw [← pi_noSamples lam θ t, measureReal_def, measureReal_def, measureReal_def,
    Measure.pi_inter_eq_mul_of_dependsOn _ hst (dependsOn_disagreeMore _)
      (dependsOn_noSamples _),
    ENNReal.toReal_mul]

end Genie

/-! ### The bound for a general measurement graph -/

private instance {α : Type*} [Countable α] : Countable (SampleList α) :=
  Function.Injective.countable (f := SampleList.toList) (fun a b h => by
    cases a; cases b; simp_all)

section GraphBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **External edges of a vertex**: the edges at `p` whose other endpoint is outside `S`. -/
private def extEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (p : V) :
    Finset G.edgeSet :=
  (incEdges G p).filter (fun e => ∀ q ∈ S, q ≠ p → q ∉ (e : Sym2 V))

/-- **Internal edges of a vertex**: the edges at `p` whose other endpoint lies in `S`. -/
private def intEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (p : V) :
    Finset G.edgeSet :=
  (incEdges G p).filter (fun e => ¬ ∀ q ∈ S, q ≠ p → q ∉ (e : Sym2 V))

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem disjoint_extEdges {S : Finset V} {p q : V} (hq : q ∈ S) (hpq : p ≠ q) :
    Disjoint (extEdges G S p) (extEdges G S q) := by
  rw [Finset.disjoint_left]
  intro e hp hq'
  simp only [extEdges, incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq'
  exact hp.2 q hq (Ne.symm hpq) hq'.1

private theorem disjoint_extEdges_intEdges {S : Finset V} {p q : V} (hp : p ∈ S) (hq : q ∈ S) :
    Disjoint (extEdges G S p) (intEdges G S q) := by
  rw [Finset.disjoint_left]
  intro e he hi
  simp only [extEdges, intEdges, incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he hi
  push Not at hi
  obtain ⟨hqe, r, hrS, hrq, hre⟩ := hi
  have hqp : q = p := by
    by_contra h
    exact he.2 q hq h hqe
  subst hqp
  exact he.2 r hrS hrq hre

private theorem card_intEdges_inter_le {S : Finset V} {p q : V} (hpq : p ≠ q) :
    (intEdges G S p ∩ intEdges G S q).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [intEdges, incEdges, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
    true_and] at ha hb
  have ha' : (a : Sym2 V) = s(p, q) := (Sym2.mem_and_mem_iff hpq).mp ⟨ha.1.1, ha.2.1⟩
  have hb' : (b : Sym2 V) = s(p, q) := (Sym2.mem_and_mem_iff hpq).mp ⟨hb.1.1, hb.2.1⟩
  exact Subtype.ext (ha'.trans hb'.symm)

private theorem sum_incEdges_le_of_mem {S : Finset V} {p : V} {X : V → Bool}
    {ω : G.edgeSet → SampleList Bool}
    (h : countVec G X ω ∈ disagreeMore (extEdges G S p) ∩ noSamples (intEdges G S p)) :
    ∑ e ∈ incEdges G p, (countVec G X ω e).1 ≤ ∑ e ∈ incEdges G p, (countVec G X ω e).2 := by
  have hsplit : incEdges G p = extEdges G S p ∪ intEdges G S p := by
    rw [extEdges, intEdges, Finset.filter_union_filter_not_eq]
  have hdisj : Disjoint (extEdges G S p) (intEdges G S p) := by
    rw [extEdges, intEdges]; exact Finset.disjoint_filter_filter_not _ _ _
  have hint : ∀ e ∈ intEdges G S p, countVec G X ω e = (0, 0) := h.2
  have h1 : ∑ e ∈ intEdges G S p, (countVec G X ω e).1 = 0 :=
    Finset.sum_eq_zero (fun e he => by rw [hint e he])
  have h2 : ∑ e ∈ intEdges G S p, (countVec G X ω e).2 = 0 :=
    Finset.sum_eq_zero (fun e he => by rw [hint e he])
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj, h1, h2, add_zero, add_zero]
  exact h.1

open Classical in
private theorem card_genie_le_likelyFlips (lam : ℝ≥0) {θ : unitInterval} (hθ : (θ : ℝ) ≤ 1 / 2)
    (S : Finset V) (X : V → Bool) (ω : G.edgeSet → SampleList Bool) :
    (S.filter (fun p => countVec G X ω ∈
        disagreeMore (extEdges G S p) ∩ noSamples (intEdges G S p))).card ≤
      likelyFlips (pairwiseLaw G lam θ) S X ω := by
  unfold likelyFlips
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, pairwiseLaw_singleton_le_flipAt G lam hθ X ω p
    (sum_incEdges_le_of_mem G hp.2)⟩

open Classical in
/-- **Genie bound for a general measurement graph.** -/
private theorem worstCaseError_pairwiseLaw_ge [Nonempty V] (lam : ℝ≥0) {θ : unitInterval}
    (hθ : (θ : ℝ) ≤ 1 / 2) (S : Finset V) (K₀ : ℕ) {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hK : 2 * (K₀ : ℝ) ≤ μ₀)
    (hsum : μ₀ ≤ ∑ p ∈ S, (Measure.pi fun _ : G.edgeSet => countPairLaw lam θ).real
      (disagreeMore (extEdges G S p) ∩ noSamples (intEdges G S p)))
    (ψ : (G.edgeSet → SampleList Bool) → V → Bool) :
    1 - 2 / ((K₀ : ℝ) + 1) - 2 * (4 / μ₀ + 4 * (Real.exp lam - 1)) ≤
      worstCaseError (pairwiseLaw G lam θ) ψ := by
  refine worstCaseError_ge_of_likelyFlips (pairwiseLaw G lam θ) (pairwiseLaw_flipLabels G lam θ)
    S K₀ _ ?_ ψ
  intro X
  set Q := Measure.pi fun _ : G.edgeSet => countPairLaw lam θ with hQ
  set F : V → Set (G.edgeSet → ℕ × ℕ) :=
    fun p => disagreeMore (extEdges G S p) ∩ noSamples (intEdges G S p) with hF
  set μ := ∑ p ∈ S, Q.real (F p) with hμ
  have hμK : (K₀ : ℝ) < μ := by
    rcases Nat.eq_zero_or_pos K₀ with h0 | h0
    · rw [h0]; push_cast; linarith
    · have : (0 : ℝ) < K₀ := by exact_mod_cast h0
      linarith
  have hgen := pi_card_genie_lt_le lam θ S (extEdges G S) (intEdges G S)
    (fun p _ q hq hpq => disjoint_extEdges G hq hpq)
    (fun p hp q hq => disjoint_extEdges_intEdges G hp hq)
    (fun p _ q _ hpq => card_intEdges_inter_le G hpq) K₀ hμK
  have hmeas : Measurable (countVec G X) := measurable_of_countable _
  have hsub : {ω | likelyFlips (pairwiseLaw G lam θ) S X ω < K₀} ⊆
      countVec G X ⁻¹' {w | (S.filter (fun p => w ∈ F p)).card < K₀} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
    exact lt_of_le_of_lt (card_genie_le_likelyFlips G lam hθ S X ω) hω
  have hlaw : (pairwiseLaw G lam θ X).real
      (countVec G X ⁻¹' {w | (S.filter (fun p => w ∈ F p)).card < K₀}) =
      Q.real {w | (S.filter (fun p => w ∈ F p)).card < K₀} := by
    rw [hQ, ← pairwiseLaw_map_countVec G lam θ X, measureReal_def, measureReal_def,
      Measure.map_apply hmeas (Set.Countable.measurableSet (Set.to_countable _))]
  have hc : 1 ≤ Real.exp lam := Real.one_le_exp lam.coe_nonneg
  calc (pairwiseLaw G lam θ X).real {ω | likelyFlips (pairwiseLaw G lam θ) S X ω < K₀}
      ≤ (pairwiseLaw G lam θ X).real
          (countVec G X ⁻¹' {w | (S.filter (fun p => w ∈ F p)).card < K₀}) :=
        measureReal_mono hsub
    _ = Q.real {w | (S.filter (fun p => w ∈ F p)).card < K₀} := hlaw
    _ ≤ (μ + (Real.exp lam - 1) * μ ^ 2) / (μ - K₀) ^ 2 := by
        convert hgen using 3
    _ ≤ (μ + (Real.exp lam - 1) * μ ^ 2) / (μ / 2) ^ 2 := by
        have hμpos : 0 < μ := by linarith
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        linarith
    _ = 4 / μ + 4 * (Real.exp lam - 1) := by
        have hμpos : 0 < μ := by linarith
        field_simp
        ring
    _ ≤ 4 / μ₀ + 4 * (Real.exp lam - 1) := by
        gcongr

private theorem card_incEdges (p : V) : (incEdges G p).card = G.degree p := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  have h : (incEdges G p).map (Function.Embedding.subtype _) = G.incidenceFinset p := by
    ext e
    simp only [incEdges, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply, SimpleGraph.mem_incidenceFinset,
      SimpleGraph.incidenceSet, Set.mem_sep_iff]
    constructor
    · rintro ⟨e', he', rfl⟩
      exact ⟨e'.2, he'⟩
    · rintro ⟨he, hp⟩
      exact ⟨⟨e, he⟩, hp, rfl⟩
  rw [← h, Finset.card_map]

private theorem card_extEdges_le (S : Finset V) (p : V) : (extEdges G S p).card ≤ G.degree p := by
  rw [← card_incEdges]
  exact Finset.card_filter_le _ _

open Classical in
private theorem card_intEdges_le (S : Finset V) (p : V) :
    (intEdges G S p).card ≤ (S.filter (fun q => q ≠ p ∧ G.Adj p q)).card := by
  let f : G.edgeSet → V := fun e => if h : p ∈ (e : Sym2 V) then Sym2.Mem.other h else p
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro e he
    rw [Finset.mem_coe] at he
    simp only [intEdges, incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨hpe, hq⟩ := he
    push Not at hq
    obtain ⟨q, hqS, hqp, hqe⟩ := hq
    have hnd : ¬ (e : Sym2 V).IsDiag := G.not_isDiag_of_mem_edgeSet e.2
    have hspec := Sym2.other_spec hpe
    have hother : Sym2.Mem.other hpe = q := by
      have : q ∈ s(p, Sym2.Mem.other hpe) := by rw [hspec]; exact hqe
      rw [Sym2.mem_iff] at this
      rcases this with h | h
      · exact absurd h hqp
      · exact h.symm
    rw [Finset.mem_coe, Finset.mem_filter]
    simp only [f, hpe, ↓reduceDIte]
    refine ⟨hother ▸ hqS, Sym2.other_ne hnd hpe, ?_⟩
    have : s(p, Sym2.Mem.other hpe) ∈ G.edgeSet := by rw [hspec]; exact e.2
    exact this
  · intro e he e' he' hee
    rw [Finset.mem_coe] at he he'
    simp only [intEdges, incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
    have h1 := Sym2.other_spec he.1
    have h2 := Sym2.other_spec he'.1
    simp only [f, he.1, he'.1, ↓reduceDIte] at hee
    apply Subtype.ext
    rw [← h1, ← h2, hee]

private theorem sqrt_mul_one_sub_le_half (θ : unitInterval) : Real.sqrt (θ * (1 - θ)) ≤ 1 / 2 := by
  rw [Real.sqrt_le_left (by norm_num)]
  nlinarith [sq_nonneg ((θ : ℝ) - 1 / 2)]

/-- **Uniform lower bound for the genie sum.** If every `p ∈ S` has degree at most `D` and at
most `J` internal edges, then
`∑ p ∈ S, P (F p) ≥ |S| exp (-λ D c - 4) / (λ D + 1)² · exp (-λ J)`,
with `c = 1 - 2 √(θ (1 - θ))`. -/
private theorem card_mul_le_sum_genie (lam : ℝ≥0) (θ : unitInterval) (S : Finset V) (D J : ℕ)
    (hD : ∀ p ∈ S, G.degree p ≤ D) (hJ : ∀ p ∈ S, (intEdges G S p).card ≤ J) :
    S.card * (Real.exp (-(lam * D * (1 - 2 * Real.sqrt (θ * (1 - θ)))) - 4) /
        (lam * D + 1) ^ 2 * Real.exp (-(lam : ℝ) * J)) ≤
      ∑ p ∈ S, (Measure.pi fun _ : G.edgeSet => countPairLaw lam θ).real
        (disagreeMore (extEdges G S p) ∩ noSamples (intEdges G S p)) := by
  rw [← nsmul_eq_mul]
  apply Finset.card_nsmul_le_sum
  intro p hp
  have hdisj : Disjoint (extEdges G S p) (intEdges G S p) := by
    rw [extEdges, intEdges]; exact Finset.disjoint_filter_filter_not _ _ _
  rw [pi_genie_eq lam θ hdisj]
  have hc : 0 ≤ 1 - 2 * Real.sqrt (θ * (1 - θ)) := by
    linarith [sqrt_mul_one_sub_le_half θ]
  have hs0 : 0 ≤ Real.sqrt (θ * (1 - θ)) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (θ * (1 - θ)) ≤ 1 := by linarith [sqrt_mul_one_sub_le_half θ]
  have hm : ((extEdges G S p).card : ℝ) ≤ D := by
    exact_mod_cast (card_extEdges_le G S p).trans (hD p hp)
  have hi : ((intEdges G S p).card : ℝ) ≤ J := by exact_mod_cast hJ p hp
  have hl : (0 : ℝ) ≤ lam := lam.coe_nonneg
  have h1 := pi_disagreeMore_ge lam θ (extEdges G S p)
  refine mul_le_mul ?_ ?_ (by positivity) measureReal_nonneg
  · refine le_trans ?_ h1
    apply div_le_div₀ (by positivity)
    · apply Real.exp_le_exp.mpr
      have : (lam : ℝ) * (extEdges G S p).card * (1 - 2 * Real.sqrt (θ * (1 - θ))) ≤
          lam * D * (1 - 2 * Real.sqrt (θ * (1 - θ))) := by gcongr
      linarith
    · positivity
    · apply pow_le_pow_left₀ (by positivity)
      have : (lam : ℝ) * (extEdges G S p).card * Real.sqrt (θ * (1 - θ)) ≤ lam * D := by
        calc (lam : ℝ) * (extEdges G S p).card * Real.sqrt (θ * (1 - θ))
            ≤ lam * D * 1 := by gcongr
          _ = lam * D := mul_one _
      linarith
  · apply Real.exp_le_exp.mpr
    have : (lam : ℝ) * (intEdges G S p).card ≤ lam * J := by gcongr
    linarith

end GraphBound

/-! ### Geometry of the grid graph -/

section GridGeometry

/-- **Integer offsets in a closed disc.** The integer points `(u, v)` with `u² + v² ≤ ρ²`. -/
private noncomputable def discOffsets (ρ : ℝ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊ ×ˢ Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊).filter
    (fun uv => (uv.1 : ℝ) ^ 2 + (uv.2 : ℝ) ^ 2 ≤ ρ ^ 2)

/-- **Offset between two grid points.** -/
private def gridOffset {k : ℕ} (p q : Fin k × Fin k) : ℤ × ℤ :=
  (((q.1 : ℕ) : ℤ) - (p.1 : ℕ), ((q.2 : ℕ) : ℤ) - (p.2 : ℕ))

private theorem natAbs_le_floor {u : ℤ} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : (u : ℝ) ^ 2 ≤ ρ ^ 2) :
    u.natAbs ≤ ⌊ρ⌋₊ := by
  apply Nat.le_floor
  have h1 : |(u : ℝ)| ≤ ρ := by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hρ] at this
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact h1

private theorem abs_le_floor {u : ℤ} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : (u : ℝ) ^ 2 ≤ ρ ^ 2) :
    |u| ≤ (⌊ρ⌋₊ : ℤ) := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast natAbs_le_floor hρ h

private theorem mem_discOffsets {ρ : ℝ} (hρ : 0 ≤ ρ) (u v : ℤ) :
    (u, v) ∈ discOffsets ρ ↔ (u : ℝ) ^ 2 + (v : ℝ) ^ 2 ≤ ρ ^ 2 := by
  simp only [discOffsets, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    have hu := abs_le_floor hρ (u := u) (by nlinarith [sq_nonneg (v : ℝ)])
    have hv := abs_le_floor hρ (u := v) (by nlinarith [sq_nonneg (u : ℝ)])
    rw [abs_le] at hu hv
    exact ⟨⟨hu, hv⟩, h⟩

private theorem gridGraph_adj_iff {k : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (p q : Fin k × Fin k) :
    (gridGraph k ρ).Adj p q ↔ p ≠ q ∧ gridOffset p q ∈ discOffsets ρ := by
  simp only [gridGraph, gridOffset, mem_discOffsets hρ, Real.sqrt_le_left hρ]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    push_cast
    nlinarith [h2]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    push_cast at h2
    nlinarith [h2]

private theorem gridOffset_injective {k : ℕ} (p : Fin k × Fin k) :
    Function.Injective (gridOffset p) := by
  intro q q' h
  simp only [gridOffset, Prod.mk.injEq, sub_left_inj, Nat.cast_inj] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

private theorem gridOffset_eq_zero_iff {k : ℕ} (p q : Fin k × Fin k) :
    gridOffset p q = (0, 0) ↔ q = p := by
  constructor
  · intro h
    apply gridOffset_injective p
    rw [h]; simp [gridOffset]
  · rintro rfl; simp [gridOffset]

private theorem zero_mem_discOffsets {ρ : ℝ} (hρ : 0 ≤ ρ) : ((0 : ℤ), (0 : ℤ)) ∈ discOffsets ρ := by
  rw [mem_discOffsets hρ]; simp [sq_nonneg]

/-- **Degrees are at most the disc count minus one.** -/
private theorem gridGraph_degree_le {k : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (p : Fin k × Fin k) :
    (gridGraph k ρ).degree p ≤ (discOffsets ρ).card - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_erase_of_mem (zero_mem_discOffsets hρ)]
  refine Finset.card_le_card_of_injOn (gridOffset p) ?_ (gridOffset_injective p).injOn
  intro q hq
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, gridGraph_adj_iff hρ] at hq
  rw [Finset.mem_coe, Finset.mem_erase]
  refine ⟨fun h => hq.1 ((gridOffset_eq_zero_iff p q).mp h).symm, hq.2⟩

/-- **Interior degrees equal the disc count minus one.** -/
private theorem le_gridGraph_degree {k : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (p : Fin k × Fin k)
    (h1 : ⌊ρ⌋₊ ≤ (p.1 : ℕ)) (h2 : (p.1 : ℕ) + ⌊ρ⌋₊ < k) (h3 : ⌊ρ⌋₊ ≤ (p.2 : ℕ))
    (h4 : (p.2 : ℕ) + ⌊ρ⌋₊ < k) :
    (discOffsets ρ).card - 1 ≤ (gridGraph k ρ).degree p := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_erase_of_mem (zero_mem_discOffsets hρ)]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := gridOffset p)
    (s := (gridGraph k ρ).neighborFinset p))
  rintro ⟨u, v⟩ huv
  rw [Finset.mem_erase] at huv
  obtain ⟨hne, hdisc⟩ := huv
  have hb := hdisc
  simp only [discOffsets, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hb
  obtain ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, _⟩ := hb
  have hx0 : 0 ≤ ((p.1 : ℕ) : ℤ) + u := by omega
  have hxk : (((p.1 : ℕ) : ℤ) + u).toNat < k := by omega
  have hy0 : 0 ≤ ((p.2 : ℕ) : ℤ) + v := by omega
  have hyk : (((p.2 : ℕ) : ℤ) + v).toNat < k := by omega
  set q : Fin k × Fin k := (⟨_, hxk⟩, ⟨_, hyk⟩) with hq
  have hoff : gridOffset p q = (u, v) := by
    simp only [gridOffset, hq, Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0]
    ext <;> simp
  rw [Finset.mem_image]
  refine ⟨q, ?_, hoff⟩
  rw [SimpleGraph.mem_neighborFinset, gridGraph_adj_iff hρ, hoff]
  refine ⟨fun h => hne ?_, hdisc⟩
  rw [← hoff, (gridOffset_eq_zero_iff p q).mpr h.symm]

private theorem mem_discOffsets_of_mem (ρ : ℝ) {u v : ℤ} (h : (u, v) ∈ discOffsets ρ) :
    |u| ≤ (⌊ρ⌋₊ : ℤ) ∧ |v| ≤ (⌊ρ⌋₊ : ℤ) := by
  simp only [discOffsets, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
  exact ⟨abs_le.mpr h.1.1, abs_le.mpr h.1.2⟩

/-- **Four quadrants fit in the disc.** -/
private theorem four_mul_card_quadrant_le (ρ : ℝ) :
    4 * ((discOffsets ρ).filter (fun uv => 0 < uv.1 ∧ 0 < uv.2)).card ≤ (discOffsets ρ).card := by
  set Qo := (discOffsets ρ).filter (fun uv => 0 < uv.1 ∧ 0 < uv.2) with hQo
  let f : (ℤ × ℤ) × (Bool × Bool) → ℤ × ℤ := fun x =>
    (if x.2.1 then x.1.1 else -x.1.1, if x.2.2 then x.1.2 else -x.1.2)
  have hcard : (Qo ×ˢ (Finset.univ : Finset (Bool × Bool))).card = Qo.card * 4 := by
    rw [Finset.card_product]; rfl
  rw [mul_comm, ← hcard]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · rintro ⟨⟨u, v⟩, ⟨a, b⟩⟩ hx
    rw [Finset.mem_coe, Finset.mem_product, hQo, Finset.mem_filter] at hx
    have hd := hx.1.1
    simp only [discOffsets, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hd ⊢
    rw [Finset.mem_coe]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, f]
    cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, Int.cast_neg,
      neg_sq] <;> refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hd.2⟩ <;> omega
  · rintro ⟨⟨u, v⟩, ⟨a, b⟩⟩ hx ⟨⟨u', v'⟩, ⟨a', b'⟩⟩ hx' hf
    simp only [Finset.mem_coe, Finset.mem_product, hQo, Finset.mem_filter, Finset.mem_univ,
      and_true] at hx hx'
    obtain ⟨-, hu, hv⟩ := hx
    obtain ⟨-, hu', hv'⟩ := hx'
    simp only [f, Prod.mk.injEq] at hf
    obtain ⟨h1, h2⟩ := hf
    cases a <;> cases a' <;> cases b <;> cases b' <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq, Bool.true_eq_false,
        and_false, and_true] at h1 h2 ⊢ <;> omega

/-- **Corner degree bound.** -/
private theorem gridGraph_four_mul_degree_le {k : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (p : Fin k × Fin k) :
    4 * (gridGraph k ρ).degree p ≤ (discOffsets ρ).card + 8 * ⌊ρ⌋₊ +
      4 * (((p.1 : ℕ) + (p.2 : ℕ)) * (2 * ⌊ρ⌋₊ + 1)) := by
  set R := ⌊ρ⌋₊ with hR
  set Qo := (discOffsets ρ).filter (fun uv => 0 < uv.1 ∧ 0 < uv.2) with hQo
  set Ax : Finset (ℤ × ℤ) := Finset.Icc (1 : ℤ) R ×ˢ {0} ∪ {0} ×ˢ Finset.Icc (1 : ℤ) R with hAx
  set S1 : Finset (ℤ × ℤ) :=
    Finset.Icc (-((p.1 : ℕ) : ℤ)) (-1) ×ˢ Finset.Icc (-(R : ℤ)) R with hS1
  set S2 : Finset (ℤ × ℤ) :=
    Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-((p.2 : ℕ) : ℤ)) (-1) with hS2
  have hsub : ((gridGraph k ρ).neighborFinset p).image (gridOffset p) ⊆ Qo ∪ Ax ∪ S1 ∪ S2 := by
    intro uv huv
    rw [Finset.mem_image] at huv
    obtain ⟨q, hq, rfl⟩ := huv
    rw [SimpleGraph.mem_neighborFinset, gridGraph_adj_iff hρ] at hq
    obtain ⟨hne, hdisc⟩ := hq
    have hb := mem_discOffsets_of_mem ρ hdisc
    have hnz : gridOffset p q ≠ (0, 0) := fun h => hne ((gridOffset_eq_zero_iff p q).mp h).symm
    simp only [gridOffset] at hb hnz hdisc ⊢
    simp only [abs_le] at hb
    rw [ne_eq, Prod.mk.injEq] at hnz
    set u : ℤ := ((q.1 : ℕ) : ℤ) - (p.1 : ℕ) with hu
    set v : ℤ := ((q.2 : ℕ) : ℤ) - (p.2 : ℕ) with hv
    have hu0 : -((p.1 : ℕ) : ℤ) ≤ u := by omega
    have hv0 : -((p.2 : ℕ) : ℤ) ≤ v := by omega
    simp only [Finset.mem_union]
    rcases lt_or_ge u 0 with hneg | hnn
    · left; right
      rw [hS1, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      omega
    · rcases lt_or_ge v 0 with hneg' | hnn'
      · right
        rw [hS2, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        omega
      · by_cases hpos : 0 < u ∧ 0 < v
        · left; left; left
          rw [hQo, Finset.mem_filter]
          exact ⟨hdisc, hpos⟩
        · left; left; right
          rw [hAx, Finset.mem_union, Finset.mem_product, Finset.mem_product, Finset.mem_Icc,
            Finset.mem_Icc, Finset.mem_singleton, Finset.mem_singleton]
          omega
  have h1 : (gridGraph k ρ).degree p ≤ Qo.card + Ax.card + S1.card + S2.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective _ (gridOffset_injective p)]
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans ?_) _
    exact Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hAxc : Ax.card ≤ 2 * R := by
    rw [hAx]
    refine (Finset.card_union_le _ _).trans ?_
    simp only [Finset.card_product, Finset.card_singleton, mul_one, one_mul, Int.card_Icc]
    omega
  have hS1c : S1.card = (p.1 : ℕ) * (2 * R + 1) := by
    rw [hS1, Finset.card_product, Int.card_Icc, Int.card_Icc]
    have e1 : (-1 + 1 - -((p.1 : ℕ) : ℤ)).toNat = (p.1 : ℕ) := by omega
    have e2 : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
    rw [e1, e2]
  have hS2c : S2.card = (2 * R + 1) * (p.2 : ℕ) := by
    rw [hS2, Finset.card_product, Int.card_Icc, Int.card_Icc]
    have e1 : (-1 + 1 - -((p.2 : ℕ) : ℤ)).toNat = (p.2 : ℕ) := by omega
    have e2 : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
    rw [e1, e2]
  have h4 := four_mul_card_quadrant_le ρ
  rw [← hQo] at h4
  nlinarith [h1, hAxc, hS1c, hS2c, h4]

/-- **The disc contains many points.** -/
private theorem sq_sub_one_le_card_discOffsets {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (ρ - 1) ^ 2 ≤ ((discOffsets ρ).card : ℝ) := by
  set t := ⌊ρ / 2⌋₊ with ht
  have htρ : (t : ℝ) ≤ ρ / 2 := Nat.floor_le (by linarith)
  have hρt : ρ / 2 < t + 1 := Nat.lt_floor_add_one _
  have hsub : Finset.Icc (-(t : ℤ)) t ×ˢ Finset.Icc (-(t : ℤ)) t ⊆ discOffsets ρ := by
    rintro ⟨u, v⟩ huv
    simp only [Finset.mem_product, Finset.mem_Icc] at huv
    rw [mem_discOffsets (by linarith)]
    have hu : |(u : ℝ)| ≤ t := by
      rw [abs_le]; constructor <;> [exact_mod_cast huv.1.1; exact_mod_cast huv.1.2]
    have hv : |(v : ℝ)| ≤ t := by
      rw [abs_le]; constructor <;> [exact_mod_cast huv.2.1; exact_mod_cast huv.2.2]
    have hu2 : (u : ℝ) ^ 2 ≤ (ρ / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu.trans htρ) 2
    have hv2 : (v : ℝ) ^ 2 ≤ (ρ / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv.trans htρ) 2
    nlinarith
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Icc] at hcard
  have e : ((t : ℤ) + 1 - -(t : ℤ)).toNat = 2 * t + 1 := by omega
  rw [e] at hcard
  have hc : ((2 * t + 1) * (2 * t + 1) : ℝ) ≤ (discOffsets ρ).card := by exact_mod_cast hcard
  have h2 : ρ - 1 ≤ 2 * t + 1 := by linarith
  nlinarith [sq_nonneg (ρ - 1)]

/-- **Grid coordinates at distance at least `R` from both ends.** -/
private def innerCoords (k R : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun x => R ≤ (x : ℕ) ∧ (x : ℕ) + R < k)

private theorem le_card_innerCoords (k R : ℕ) : k - 2 * R ≤ (innerCoords k R).card := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  refine le_trans (by rw [Finset.card_range]) (Finset.card_le_card_of_injOn
    (fun i : ℕ => (⟨(R + i) % k, Nat.mod_lt _ hk⟩ : Fin k)) ?_ ?_)
  · intro i hi
    rw [Finset.coe_range, Set.mem_Iio] at hi
    rw [Finset.mem_coe, innerCoords, Finset.mem_filter]
    have : (R + i) % k = R + i := Nat.mod_eq_of_lt (by omega)
    simp only [Finset.mem_univ, true_and, this]
    omega
  · intro i hi j hj hij
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    simp only [Fin.mk.injEq] at hij
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij
    omega

/-- **Many edges.** -/
private theorem gridGraph_card_edges_ge {k : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (k - 2 * ⌊ρ⌋₊) ^ 2 * ((discOffsets ρ).card - 1) ≤ 2 * (gridGraph k ρ).edgeFinset.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  set Inn := innerCoords k ⌊ρ⌋₊ ×ˢ innerCoords k ⌊ρ⌋₊ with hInn
  have hIc : (k - 2 * ⌊ρ⌋₊) ^ 2 ≤ Inn.card := by
    rw [hInn, Finset.card_product, sq]
    exact Nat.mul_le_mul (le_card_innerCoords _ _) (le_card_innerCoords _ _)
  calc (k - 2 * ⌊ρ⌋₊) ^ 2 * ((discOffsets ρ).card - 1)
      ≤ Inn.card * ((discOffsets ρ).card - 1) := Nat.mul_le_mul_right _ hIc
    _ = ∑ _p ∈ Inn, ((discOffsets ρ).card - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ p ∈ Inn, (gridGraph k ρ).degree p := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [hInn, Finset.mem_product] at hp
        simp only [innerCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact le_gridGraph_degree hρ p hp.1.1 hp.1.2 hp.2.1 hp.2.2
    _ ≤ ∑ p, (gridGraph k ρ).degree p :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- **Coordinates of a sublattice.** The multiples of `s` in `[a, b]` among `Fin k`. -/
private def latticeCoords (k s a b : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun x => a ≤ (x : ℕ) ∧ (x : ℕ) ≤ b ∧ s ∣ (x : ℕ))

private theorem le_card_latticeCoords {k s a b : ℕ} (hs : 0 < s) (hb : b < k) :
    b / s - a / s ≤ (latticeCoords k s a b).card := by
  have hk : 0 < k := by omega
  refine le_trans (by rw [Nat.card_Ioc]) (Finset.card_le_card_of_injOn
    (fun j : ℕ => (⟨(s * j) % k, Nat.mod_lt _ hk⟩ : Fin k)) (s := Finset.Ioc (a / s) (b / s)) ?_ ?_)
  · intro j hj
    rw [Finset.coe_Ioc, Set.mem_Ioc] at hj
    have h1 : s * j ≤ b := le_trans (Nat.mul_le_mul_left s hj.2) (Nat.mul_div_le b s)
    have h2 : a < s * j := lt_of_lt_of_le (Nat.lt_mul_div_succ a hs)
      (Nat.mul_le_mul_left s hj.1)
    rw [Finset.mem_coe, latticeCoords, Finset.mem_filter]
    have : (s * j) % k = s * j := Nat.mod_eq_of_lt (by omega)
    simp only [Finset.mem_univ, true_and, this]
    exact ⟨h2.le, h1, Dvd.intro j rfl⟩
  · intro i hi j hj hij
    rw [Finset.coe_Ioc, Set.mem_Ioc] at hi hj
    have hi1 : s * i ≤ b := le_trans (Nat.mul_le_mul_left s hi.2) (Nat.mul_div_le b s)
    have hj1 : s * j ≤ b := le_trans (Nat.mul_le_mul_left s hj.2) (Nat.mul_div_le b s)
    simp only [Fin.mk.injEq] at hij
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij
    exact Nat.eq_of_mul_eq_mul_left hs hij

private theorem card_latticeCoords_near_le {k s a b : ℕ} (hs : 0 < s) (R : ℕ) {x : Fin k}
    (hx : x ∈ latticeCoords k s a b) :
    ((latticeCoords k s a b).filter
        (fun y : Fin k => |((y : ℕ) : ℤ) - ((x : ℕ) : ℤ)| ≤ (R : ℤ))).card ≤
      2 * (R / s) + 1 := by
  simp only [latticeCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨i, hi⟩ := hx.2.2
  set t := R / s with ht
  refine le_trans (Finset.card_le_card_of_injOn (fun y : Fin k => (y : ℕ) / s)
    (t := Finset.Icc (i - t) (i + t)) ?_ ?_) ?_
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_filter] at hy
    simp only [latticeCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨⟨_, _, j, hj⟩, hyx⟩ := hy
    rw [Finset.mem_coe, Finset.mem_Icc]
    have hdiv : (y : ℕ) / s = j := by rw [hj, Nat.mul_div_cancel_left _ hs]
    change i - t ≤ (y : ℕ) / s ∧ (y : ℕ) / s ≤ i + t
    rw [hdiv]
    rw [hj, hi, abs_le] at hyx
    push_cast at hyx
    have h1 : s * (j - i : ℤ) ≤ R := by linarith [hyx.2]
    have h2 : s * (i - j : ℤ) ≤ R := by linarith [hyx.1]
    have hjt : (j : ℤ) - i ≤ t := by
      rw [ht]
      have := (Int.le_ediv_iff_mul_le (by exact_mod_cast hs)).mpr
        (by linarith : (j - i : ℤ) * s ≤ R)
      have e : ((R / s : ℕ) : ℤ) = (R : ℤ) / (s : ℤ) := by push_cast; rfl
      rw [e]; exact this
    have hit : (i : ℤ) - j ≤ t := by
      rw [ht]
      have := (Int.le_ediv_iff_mul_le (by exact_mod_cast hs)).mpr
        (by linarith : (i - j : ℤ) * s ≤ R)
      have e : ((R / s : ℕ) : ℤ) = (R : ℤ) / (s : ℤ) := by push_cast; rfl
      rw [e]; exact this
    omega
  · intro y hy y' hy' hyy
    rw [Finset.mem_coe, Finset.mem_filter] at hy hy'
    simp only [latticeCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'
    obtain ⟨⟨_, _, j, hj⟩, _⟩ := hy
    obtain ⟨⟨_, _, j', hj'⟩, _⟩ := hy'
    change (y : ℕ) / s = (y' : ℕ) / s at hyy
    rw [hj, hj', Nat.mul_div_cancel_left _ hs, Nat.mul_div_cancel_left _ hs] at hyy
    apply Fin.ext
    rw [hj, hj', hyy]
  · rw [Nat.card_Icc]; omega

/-- **Few neighbours in a sublattice.** -/
private theorem card_lattice_neighbors_le {k s a b : ℕ} (hs : 0 < s) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {p : Fin k × Fin k} (hp : p ∈ latticeCoords k s a b ×ˢ latticeCoords k s a b) :
    ((latticeCoords k s a b ×ˢ latticeCoords k s a b).filter
        (fun q => q ≠ p ∧ (gridGraph k ρ).Adj p q)).card ≤ (2 * (⌊ρ⌋₊ / s) + 1) ^ 2 := by
  rw [Finset.mem_product] at hp
  set A := latticeCoords k s a b
  have hsub : (A ×ˢ A).filter (fun q => q ≠ p ∧ (gridGraph k ρ).Adj p q) ⊆
      (A.filter (fun y : Fin k => |((y : ℕ) : ℤ) - ((p.1 : ℕ) : ℤ)| ≤ (⌊ρ⌋₊ : ℤ))) ×ˢ
        (A.filter (fun y : Fin k => |((y : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ)| ≤ (⌊ρ⌋₊ : ℤ))) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨hq1, hq2⟩, _, hadj⟩ := hq
    rw [gridGraph_adj_iff hρ] at hadj
    have hb := mem_discOffsets_of_mem ρ hadj.2
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨hq1, hb.1⟩, hq2, hb.2⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, sq]
  exact Nat.mul_le_mul (card_latticeCoords_near_le hs _ hp.1)
    (card_latticeCoords_near_le hs _ hp.2)

end GridGeometry

/-! ### The bound on the grid at a fixed size -/

section GridBound

open Filter Topology

private theorem sampleSize_gridGraph_bound {k : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (lam : ℝ≥0) {X : ℝ}
    (h : sampleSize (gridGraph k ρ) lam < X) (h2R : 2 * ⌊ρ⌋₊ ≤ k) :
    (lam : ℝ) * ((k : ℝ) - 2 * ⌊ρ⌋₊) ^ 2 * (((discOffsets ρ).card : ℝ) - 1) < 2 * X := by
  have hN : 1 ≤ (discOffsets ρ).card :=
    Finset.card_pos.mpr ⟨_, zero_mem_discOffsets hρ⟩
  have hE := gridGraph_card_edges_ge (k := k) hρ
  have hE' : ((k : ℝ) - 2 * ⌊ρ⌋₊) ^ 2 * (((discOffsets ρ).card : ℝ) - 1) ≤
      2 * ((gridGraph k ρ).edgeFinset.card : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hE
    push_cast [Nat.cast_sub h2R, Nat.cast_sub hN] at this
    linarith
  have hS : sampleSize (gridGraph k ρ) lam = lam * (gridGraph k ρ).edgeFinset.card := rfl
  have hX : 0 < X := lt_of_le_of_lt (by rw [hS]; positivity) h
  have hl : (0 : ℝ) ≤ lam := lam.coe_nonneg
  calc (lam : ℝ) * ((k : ℝ) - 2 * ⌊ρ⌋₊) ^ 2 * (((discOffsets ρ).card : ℝ) - 1)
      = lam * (((k : ℝ) - 2 * ⌊ρ⌋₊) ^ 2 * (((discOffsets ρ).card : ℝ) - 1)) := by ring
    _ ≤ lam * (2 * ((gridGraph k ρ).edgeFinset.card : ℝ)) := by gcongr
    _ = 2 * sampleSize (gridGraph k ρ) lam := by rw [hS]; ring
    _ < 2 * X := by linarith

open Classical in
/-- **Genie bound with a sublattice of the grid.** -/
private theorem wce_ge_of_lattice {k : ℕ} (hk : 0 < k) {ρ : ℝ} (hρ : 0 ≤ ρ) (lam : ℝ≥0)
    {θ : unitInterval} (hθ : (θ : ℝ) ≤ 1 / 2) (s a b D : ℕ) (hs : 0 < s)
    (hD : ∀ p ∈ latticeCoords k s a b ×ˢ latticeCoords k s a b, (gridGraph k ρ).degree p ≤ D)
    (K₀ : ℕ) {μ₀ : ℝ} (hμ₀pos : 0 < μ₀) (hK : 2 * (K₀ : ℝ) ≤ μ₀)
    (hμ₀ : μ₀ ≤ (latticeCoords k s a b ×ˢ latticeCoords k s a b).card *
      (Real.exp (-(lam * D * (1 - 2 * Real.sqrt (θ * (1 - θ)))) - 4) / (lam * D + 1) ^ 2 *
        Real.exp (-(lam : ℝ) * ((2 * (⌊ρ⌋₊ / s) + 1) ^ 2 : ℕ))))
    (ψ : ((gridGraph k ρ).edgeSet → SampleList Bool) → Fin k × Fin k → Bool) :
    1 - 2 / ((K₀ : ℝ) + 1) - 2 * (4 / μ₀ + 4 * (Real.exp lam - 1)) ≤
      worstCaseError (pairwiseLaw (gridGraph k ρ) lam θ) ψ := by
  have : Nonempty (Fin k × Fin k) := ⟨(⟨0, hk⟩, ⟨0, hk⟩)⟩
  set S := latticeCoords k s a b ×ˢ latticeCoords k s a b
  have hJ : ∀ p ∈ S, (intEdges (gridGraph k ρ) S p).card ≤ (2 * (⌊ρ⌋₊ / s) + 1) ^ 2 :=
    fun p hp => (card_intEdges_le _ S p).trans (card_lattice_neighbors_le hs hρ hp)
  have hsum := card_mul_le_sum_genie (gridGraph k ρ) lam θ S D _ hD hJ
  exact worstCaseError_pairwiseLaw_ge (gridGraph k ρ) lam hθ S K₀ hμ₀pos hK
    (hμ₀.trans hsum) ψ

private theorem eventually_log_le_rpow {a : ℝ} (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, Real.log k ≤ (k : ℝ) ^ a := by
  have h := (isLittleO_log_rpow_atTop ha).bound one_pos
  have h' := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h', eventually_ge_atTop 1] with k hk hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  rw [Real.norm_of_nonneg (Real.log_nonneg hk1'),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hk
  exact hk

private theorem tendsto_natCast_rpow_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ b) atTop atTop :=
  (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop

end GridBound

/-! ### Asymptotic estimates -/

section Asymptotics

open Filter Topology

private theorem natCast_pow_two_rpow (k : ℕ) (β : ℝ) :
    (((k ^ 2 : ℕ) : ℝ)) ^ β = (k : ℝ) ^ (2 * β) := by
  rw [Real.rpow_mul (Nat.cast_nonneg k), Real.rpow_two, Nat.cast_pow]

private theorem natCast_div_ge (x s : ℕ) (hs : 0 < s) : (x : ℝ) / s - 1 ≤ ((x / s : ℕ) : ℝ) := by
  have h := Nat.div_add_mod x s
  have hlt := Nat.mod_lt x hs
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [sub_le_iff_le_add, div_le_iff₀ hs']
  have : (x : ℝ) = s * ((x / s : ℕ) : ℝ) + ((x % s : ℕ) : ℝ) := by exact_mod_cast h.symm
  have hlt' : ((x % s : ℕ) : ℝ) < s := by exact_mod_cast hlt
  nlinarith

private theorem natCast_sub_ge (x y : ℕ) : (x : ℝ) - y ≤ ((x - y : ℕ) : ℝ) := by
  rcases le_total y x with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    have : (x : ℝ) ≤ y := by exact_mod_cast h
    linarith

private theorem one_sub_two_sqrt_pos {θ : ℝ} (hθ₁ : θ < 1 / 2) :
    0 < 1 - 2 * Real.sqrt (θ * (1 - θ)) := by
  have h : Real.sqrt (θ * (1 - θ)) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [sq_pos_of_pos (by linarith : (0 : ℝ) < 1 / 2 - θ)]
  linarith

private theorem gridThreshold_eq {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (k : ℕ) (β : ℝ) :
    gridThreshold (k ^ 2) β θ =
      max (1 / 2) (4 * β) * (k : ℝ) ^ 2 * (2 * Real.log k) /
        (1 - 2 * Real.sqrt (θ * (1 - θ))) := by
  rw [gridThreshold, MathlibExt.InformationTheory.exp_neg_bernoulliKL_half hθ₀ hθ₁]
  push_cast
  rw [Real.log_pow]
  push_cast
  ring

private theorem exp_sub_one_le_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have h := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at h
  exact (le_abs_self _).trans h

private theorem one_sub_le_factor {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    1 - ε ≤ (1 - ε / 2) * (1 - ε / 32) ^ 2 := by
  nlinarith [sq_nonneg ε, mul_pos hε hε]

private theorem half_sq_le_card_sub_one {ρ N : ℝ} (hρ : 4 ≤ ρ) (hN : (ρ - 1) ^ 2 ≤ N) :
    ρ ^ 2 / 2 ≤ N - 1 := by
  have h1 : (ρ - 1) ^ 2 = ρ ^ 2 - 2 * ρ + 1 := by ring
  have h2 : 2 * ρ ≤ ρ ^ 2 / 2 := by nlinarith
  linarith

set_option maxHeartbeats 1000000 in
-- The asymptotic estimates combine many real inequalities in one proof.
open Classical in
/-- **The interior case** `4 β ≤ 1/2`. -/
private theorem grid_eventually_ge_interior {θ : unitInterval} (hθ₀ : 0 < (θ : ℝ))
    (hθ₁ : (θ : ℝ) < 1 / 2) {β : ℝ} (hβ₀ : 0 < β) (hβ8 : 4 * β ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (lam : ℕ → ℝ≥0)
    (hm : ∀ᶠ k in atTop, sampleSize (gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)) (lam k) <
      (1 - ε) * gridThreshold (k ^ 2) β θ)
    (ψ : ∀ k : ℕ, ((gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)).edgeSet → SampleList Bool) →
      Fin k × Fin k → Bool)
    (K₀ : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ k in atTop, 1 - 2 / ((K₀ : ℝ) + 1) - t ≤
      worstCaseError (pairwiseLaw (gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)) (lam k) θ) (ψ k) := by
  set c := 1 - 2 * Real.sqrt (θ * (1 - θ)) with hcdef
  have hc : 0 < c := one_sub_two_sqrt_pos hθ₁
  have hc1 : c ≤ 1 := by
    have := Real.sqrt_nonneg ((θ : ℝ) * (1 - θ)); linarith
  have hmax : max (1 / 2 : ℝ) (4 * β) = 1 / 2 := max_eq_left hβ8
  set γ := β * ε / 4 with hγ
  set a := β * ε / 8 with ha
  have hγ0 : 0 < γ := by positivity
  have ha0 : 0 < a := by positivity
  set C := c ^ 2 * Real.exp (-5) / 576 with hC
  have hC0 : 0 < C := by positivity
  have e1 : ∀ᶠ k : ℕ in atTop, 3 ≤ k := eventually_ge_atTop 3
  have e2 : ∀ᶠ k : ℕ in atTop, (10 : ℝ) ≤ (k : ℝ) ^ (2 * β) :=
    (tendsto_natCast_rpow_atTop (by positivity)).eventually_ge_atTop 10
  have e3 : ∀ᶠ k : ℕ in atTop, 64 / ε ≤ (k : ℝ) ^ (1 - 2 * β) :=
    (tendsto_natCast_rpow_atTop (by linarith)).eventually_ge_atTop _
  have e4 : ∀ᶠ k : ℕ in atTop, Real.log k ≤ (k : ℝ) ^ a := eventually_log_le_rpow ha0
  have e5 : ∀ᶠ k : ℕ in atTop, (2 : ℝ) ≤ (k : ℝ) ^ (2 * β - γ) :=
    (tendsto_natCast_rpow_atTop (by nlinarith)).eventually_ge_atTop 2
  have e6 : ∀ᶠ k : ℕ in atTop, 36 / c ≤ (k : ℝ) ^ (2 * γ - a) :=
    (tendsto_natCast_rpow_atTop (by nlinarith)).eventually_ge_atTop _
  have e7 : ∀ᶠ k : ℕ in atTop, (8 : ℝ) ≤ (k : ℝ) ^ (1 - γ) :=
    (tendsto_natCast_rpow_atTop (by nlinarith)).eventually_ge_atTop 8
  have e8 : ∀ᶠ k : ℕ in atTop, max (2 * (K₀ : ℝ)) (16 / t) ≤ C * (k : ℝ) ^ (ε / 2) :=
    ((tendsto_natCast_rpow_atTop (by positivity)).const_mul_atTop hC0).eventually_ge_atTop _
  have e9 : ∀ᶠ k : ℕ in atTop, 4 / c * (1 + 32 / t) ≤ (k : ℝ) ^ (4 * β - a) :=
    (tendsto_natCast_rpow_atTop (by nlinarith)).eventually_ge_atTop _
  filter_upwards [hm, e1, e2, e3, e4, e5, e6, e7, e8, e9] with k hk h3 hρ10 hk12 hlog hkγ
    hlamJk hk1γ hμk hlamk
  set ρ := (((k ^ 2 : ℕ) : ℝ)) ^ β with hρdef
  have hρ : ρ = (k : ℝ) ^ (2 * β) := natCast_pow_two_rpow k β
  set R := ⌊ρ⌋₊ with hR
  set N := (discOffsets ρ).card with hN
  set s := ⌈(k : ℝ) ^ γ⌉₊ with hs
  have hk0 : 0 < k := by omega
  have hkr : (3 : ℝ) ≤ k := by exact_mod_cast h3
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hkpos : (0 : ℝ) < k := by linarith
  have hlog1 : 1 ≤ Real.log k := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
  rw [← hρ] at hρ10
  have hρ0 : 0 ≤ ρ := by linarith
  have hRle : (R : ℝ) ≤ ρ := Nat.floor_le hρ0
  have hkγ1 : (1 : ℝ) ≤ (k : ℝ) ^ γ := Real.one_le_rpow hk1 hγ0.le
  have hsplit : (k : ℝ) ^ (2 * β) * (k : ℝ) ^ (1 - 2 * β) = k := by
    rw [← Real.rpow_add hkpos]; norm_num
  have hρle : ρ ≤ ε / 64 * k := by
    have h1 : ρ * (k : ℝ) ^ (1 - 2 * β) = k := by rw [hρ]; exact hsplit
    have h2 : ρ * (64 / ε) ≤ k :=
      calc ρ * (64 / ε) ≤ ρ * (k : ℝ) ^ (1 - 2 * β) := mul_le_mul_of_nonneg_left hk12 hρ0
        _ = k := h1
    have h3 : ρ * (64 / ε) * (ε / 64) = ρ := by field_simp
    have h4 : ρ * (64 / ε) * (ε / 64) ≤ k * (ε / 64) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  have hεk : ε * k ≤ 1 / 2 * k := mul_le_mul_of_nonneg_right hε2 hkpos.le
  have h2R : 2 * R ≤ k := by
    have : (2 * R : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hN1 : ρ ^ 2 / 2 ≤ (N : ℝ) - 1 :=
    half_sq_le_card_sub_one (by linarith) (sq_sub_one_le_card_discOffsets (by linarith))
  have hNge1 : 1 ≤ N := Finset.card_pos.mpr ⟨_, zero_mem_discOffsets hρ0⟩
  -- the hypothesis
  have hbound := sampleSize_gridGraph_bound hρ0 (lam k) hk h2R
  rw [gridThreshold_eq hθ₀ (by linarith) k β, hmax] at hbound
  have hl0 : (0 : ℝ) ≤ lam k := (lam k).coe_nonneg
  have hkR : (1 - ε / 32) * k ≤ (k : ℝ) - 2 * R := by linarith
  have hX : ((lam k : ℝ) * ((N : ℝ) - 1)) * c < (2 - ε) * Real.log k := by
    have hpos1 : 0 < (1 - ε / 32) * (k : ℝ) := mul_pos (by linarith) hkpos
    have hsq : ((1 - ε / 32) * (k : ℝ)) ^ 2 ≤ ((k : ℝ) - 2 * R) ^ 2 :=
      pow_le_pow_left₀ hpos1.le hkR 2
    have hNpos : 0 ≤ (N : ℝ) - 1 := le_trans (by positivity) hN1
    have h1 : (lam k : ℝ) * ((1 - ε / 32) * k) ^ 2 * ((N : ℝ) - 1) ≤
        lam k * ((k : ℝ) - 2 * R) ^ 2 * ((N : ℝ) - 1) := by gcongr
    have h2 := lt_of_le_of_lt h1 hbound
    have h3 : (lam k : ℝ) * ((1 - ε / 32) * k) ^ 2 * ((N : ℝ) - 1) * c <
        (1 - ε) * (2 * Real.log k) * (k : ℝ) ^ 2 := by
      have hr : 2 * ((1 - ε) * (1 / 2 * (k : ℝ) ^ 2 * (2 * Real.log k) / c)) * c =
          (1 - ε) * (2 * Real.log k) * (k : ℝ) ^ 2 := by field_simp
      rw [← hr]
      exact mul_lt_mul_of_pos_right h2 hc
    have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    have h4 : ((lam k : ℝ) * ((N : ℝ) - 1) * c) * (1 - ε / 32) ^ 2 <
        (1 - ε) * (2 * Real.log k) := by
      have : ((lam k : ℝ) * ((N : ℝ) - 1) * c) * (1 - ε / 32) ^ 2 * (k : ℝ) ^ 2 <
          (1 - ε) * (2 * Real.log k) * (k : ℝ) ^ 2 := by
        calc ((lam k : ℝ) * ((N : ℝ) - 1) * c) * (1 - ε / 32) ^ 2 * (k : ℝ) ^ 2
            = (lam k : ℝ) * ((1 - ε / 32) * k) ^ 2 * ((N : ℝ) - 1) * c := by ring
          _ < _ := h3
      exact lt_of_mul_lt_mul_right this hk2.le
    have hfac : (1 - ε) ≤ (1 - ε / 2) * (1 - ε / 32) ^ 2 := one_sub_le_factor hε hε2
    have hpos2 : 0 < (1 - ε / 32) ^ 2 := pow_pos (by linarith) 2
    have h5 : ((lam k : ℝ) * ((N : ℝ) - 1) * c) * (1 - ε / 32) ^ 2 <
        ((2 - ε) * Real.log k) * (1 - ε / 32) ^ 2 := by
      calc _ < (1 - ε) * (2 * Real.log k) := h4
        _ ≤ (1 - ε / 2) * (1 - ε / 32) ^ 2 * (2 * Real.log k) := by gcongr
        _ = _ := by ring
    exact lt_of_mul_lt_mul_right h5 hpos2.le
  -- degree parameter
  set D := N - 1 with hDdef
  have hDcast : (D : ℝ) = (N : ℝ) - 1 := by rw [hDdef, Nat.cast_sub hNge1, Nat.cast_one]
  have hlamD : (lam k : ℝ) * D * c ≤ (2 - ε) * Real.log k := by rw [hDcast]; exact hX.le
  have hlogpos : 0 ≤ Real.log k := by linarith
  have hlamD' : (lam k : ℝ) * D ≤ 2 * Real.log k / c := by
    rw [le_div_iff₀ hc]
    have : ε * Real.log k ≥ 0 := mul_nonneg hε.le hlogpos
    linarith
  -- rate bound
  have hρsq : ρ ^ 2 = (k : ℝ) ^ (4 * β) := by
    rw [hρ, sq, ← Real.rpow_add hkpos]; ring_nf
  have hρpos : 0 < ρ := by linarith
  have hlam1 : (lam k : ℝ) * (c * ρ ^ 2) ≤ 4 * Real.log k := by
    have h1 : (lam k : ℝ) * (ρ ^ 2 / 2) * c ≤ (lam k : ℝ) * ((N : ℝ) - 1) * c := by gcongr
    have : ε * Real.log k ≥ 0 := mul_nonneg hε.le hlogpos
    linarith [h1, hX]
  have hlam : (lam k : ℝ) ≤ 4 * Real.log k / (c * ρ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hk4 : (k : ℝ) ^ (4 * β) = (k : ℝ) ^ (4 * β - a) * (k : ℝ) ^ a := by
    rw [← Real.rpow_add hkpos]; ring_nf
  have hkpow : 0 < (k : ℝ) ^ (4 * β - a) := Real.rpow_pos_of_pos hkpos _
  have hkapos : 0 < (k : ℝ) ^ a := Real.rpow_pos_of_pos hkpos _
  have hlamsmall : (lam k : ℝ) ≤ 1 / (1 + 32 / t) := by
    calc (lam k : ℝ) ≤ 4 * Real.log k / (c * ρ ^ 2) := hlam
      _ ≤ 4 * (k : ℝ) ^ a / (c * ρ ^ 2) := by gcongr
      _ = 4 / c / (k : ℝ) ^ (4 * β - a) := by
          rw [hρsq, hk4]; field_simp
      _ ≤ 4 / c / (4 / c * (1 + 32 / t)) := by gcongr
      _ = 1 / (1 + 32 / t) := by field_simp
  have hlam_one : (lam k : ℝ) ≤ 1 := hlamsmall.trans (by
    rw [div_le_one (by positivity)]; linarith [div_pos (by norm_num : (0:ℝ) < 32) ht])
  have hlam_t : (lam k : ℝ) ≤ t / 32 := hlamsmall.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    field_simp; linarith)
  -- lattice spacing
  have hkγpos : 0 < (k : ℝ) ^ γ := Real.rpow_pos_of_pos hkpos _
  have hs_ge : (k : ℝ) ^ γ ≤ s := Nat.le_ceil _
  have hs_pos : 0 < s := Nat.ceil_pos.mpr hkγpos
  have hs_le : (s : ℝ) ≤ 2 * (k : ℝ) ^ γ :=
    (Nat.ceil_lt_add_one hkγpos.le).le.trans (by linarith)
  have hkγρ : 2 * (k : ℝ) ^ γ ≤ ρ := by
    have h1 : (k : ℝ) ^ (2 * β - γ) * (k : ℝ) ^ γ = ρ := by
      rw [hρ, ← Real.rpow_add hkpos]; ring_nf
    rw [← h1]; exact mul_le_mul_of_nonneg_right hkγ hkγpos.le
  -- internal edges
  have hRs : ((R / s : ℕ) : ℝ) ≤ ρ / (k : ℝ) ^ γ :=
    Nat.cast_div_le.trans (div_le_div₀ hρ0 hRle hkγpos hs_ge)
  have hργ : 2 ≤ ρ / (k : ℝ) ^ γ := by rw [le_div_iff₀ hkγpos]; linarith
  have hJ : (((2 * (R / s) + 1) ^ 2 : ℕ) : ℝ) ≤ 9 * ρ ^ 2 / (k : ℝ) ^ (2 * γ) := by
    have hk2γ : (k : ℝ) ^ (2 * γ) = ((k : ℝ) ^ γ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; ring_nf
    rw [hk2γ]
    push_cast
    have h1 : 2 * ((R / s : ℕ) : ℝ) + 1 ≤ 3 * (ρ / (k : ℝ) ^ γ) := by linarith
    calc (2 * ((R / s : ℕ) : ℝ) + 1) ^ 2 ≤ (3 * (ρ / (k : ℝ) ^ γ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = 9 * ρ ^ 2 / ((k : ℝ) ^ γ) ^ 2 := by field_simp; ring
  have hlamJ : (lam k : ℝ) * (((2 * (R / s) + 1) ^ 2 : ℕ) : ℝ) ≤ 1 := by
    have hk2γ' : (k : ℝ) ^ (2 * γ) = (k : ℝ) ^ (2 * γ - a) * (k : ℝ) ^ a := by
      rw [← Real.rpow_add hkpos]; ring_nf
    have hkp : 0 < (k : ℝ) ^ (2 * γ - a) := Real.rpow_pos_of_pos hkpos _
    calc (lam k : ℝ) * (((2 * (R / s) + 1) ^ 2 : ℕ) : ℝ)
        ≤ (4 * Real.log k / (c * ρ ^ 2)) * (9 * ρ ^ 2 / (k : ℝ) ^ (2 * γ)) := by
          gcongr
      _ = 36 * Real.log k / (c * (k : ℝ) ^ (2 * γ)) := by field_simp; ring
      _ ≤ 36 * (k : ℝ) ^ a / (c * (k : ℝ) ^ (2 * γ)) := by gcongr
      _ = 36 / c / (k : ℝ) ^ (2 * γ - a) := by rw [hk2γ']; field_simp
      _ ≤ 1 := by rw [div_le_one hkp]; exact hlamJk
  -- size of the sublattice
  set A := latticeCoords k s R (k - 1 - R) with hA
  have hR1 : R + 1 ≤ k := by
    have : (R : ℝ) + 1 ≤ k := by linarith
    exact_mod_cast this
  have hAcard := le_card_latticeCoords (a := R) hs_pos (show k - 1 - R < k by omega)
  have hAcard' : (k : ℝ) ^ (1 - γ) / 8 ≤ A.card := by
    have h1 : ((k - 1 - R) / s - R / s : ℕ) ≤ A.card := hAcard
    have h2 : (((k - 1 - R) / s : ℕ) : ℝ) - ((R / s : ℕ) : ℝ) ≤ A.card :=
      (natCast_sub_ge _ _).trans (by exact_mod_cast h1)
    have h3 : (((k - 1 - R : ℕ) : ℝ)) / s - 1 ≤ (((k - 1 - R) / s : ℕ) : ℝ) :=
      natCast_div_ge _ _ hs_pos
    have h4 : (((k - 1 - R : ℕ) : ℝ)) = (k : ℝ) - 1 - R := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have h5 : ((R / s : ℕ) : ℝ) ≤ R / s := Nat.cast_div_le
    have hspos : (0 : ℝ) < s := by exact_mod_cast hs_pos
    have h6 : (k : ℝ) / 2 ≤ (k : ℝ) - 1 - 2 * R := by linarith
    have h7 : (k : ℝ) ^ (1 - γ) / 4 ≤ ((k : ℝ) - 1 - 2 * R) / s := by
      have hkk : (k : ℝ) ^ (1 - γ) * (k : ℝ) ^ γ = k := by
        rw [← Real.rpow_add hkpos]; norm_num
      rw [le_div_iff₀ hspos]
      calc (k : ℝ) ^ (1 - γ) / 4 * s ≤ (k : ℝ) ^ (1 - γ) / 4 * (2 * (k : ℝ) ^ γ) := by gcongr
        _ = (k : ℝ) ^ (1 - γ) * (k : ℝ) ^ γ / 2 := by ring
        _ = (k : ℝ) / 2 := by rw [hkk]
        _ ≤ _ := h6
    have h8 : ((k : ℝ) - 1 - 2 * R) / s = ((k : ℝ) - 1 - R) / s - R / s := by ring
    rw [h4] at h3
    linarith
  have hScard : ((k : ℝ) ^ (1 - γ) / 8) ^ 2 ≤ ((A ×ˢ A).card : ℝ) := by
    rw [Finset.card_product]; push_cast
    rw [← sq]
    exact pow_le_pow_left₀ (by positivity) hAcard' 2
  -- the genie sum
  set μ₀ := C * (k : ℝ) ^ (ε / 2) with hμ₀
  have hμ₀pos : 0 < μ₀ := by positivity
  have hD : ∀ p ∈ A ×ˢ A, (gridGraph k ρ).degree p ≤ D :=
    fun p _ => gridGraph_degree_le hρ0 p
  have hμle : μ₀ ≤ ((A ×ˢ A).card : ℝ) *
      (Real.exp (-((lam k : ℝ) * D * c) - 4) / ((lam k : ℝ) * D + 1) ^ 2 *
        Real.exp (-(lam k : ℝ) * (((2 * (R / s) + 1) ^ 2 : ℕ) : ℝ))) := by
    have hE1 : Real.exp (-((2 - ε) * Real.log k) - 4) ≤ Real.exp (-((lam k : ℝ) * D * c) - 4) :=
      Real.exp_le_exp.mpr (by linarith)
    have hE2 : ((lam k : ℝ) * D + 1) ^ 2 ≤ (3 * (k : ℝ) ^ a / c) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      have h1 : 1 ≤ Real.log k / c := by rw [le_div_iff₀ hc]; linarith
      have h2 : Real.log k / c ≤ (k : ℝ) ^ a / c := by gcongr
      calc (lam k : ℝ) * D + 1 ≤ 2 * Real.log k / c + 1 := by linarith
        _ ≤ 3 * (Real.log k / c) := by rw [mul_div_assoc]; linarith
        _ ≤ 3 * ((k : ℝ) ^ a / c) := by linarith
        _ = 3 * (k : ℝ) ^ a / c := by ring
    have hE3 : Real.exp (-1) ≤ Real.exp (-(lam k : ℝ) * (((2 * (R / s) + 1) ^ 2 : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp : Real.exp (-((2 - ε) * Real.log k) - 4) =
        (k : ℝ) ^ (-(2 - ε)) * Real.exp (-4) := by
      rw [Real.rpow_def_of_pos hkpos, ← Real.exp_add]; ring_nf
    have hpow : ((k : ℝ) ^ (1 - γ)) ^ 2 * (k : ℝ) ^ (-(2 - ε)) / ((k : ℝ) ^ a) ^ 2 =
        (k : ℝ) ^ (ε - 2 * γ - 2 * a) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hkpos.le,
        ← Real.rpow_mul hkpos.le, ← Real.rpow_add hkpos, ← Real.rpow_sub hkpos]
      ring_nf
    have hexpo : ε / 2 ≤ ε - 2 * γ - 2 * a := by
      have : β * ε ≤ 1 / 8 * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      rw [hγ, ha]; linarith
    have hmono : (k : ℝ) ^ (ε / 2) ≤ (k : ℝ) ^ (ε - 2 * γ - 2 * a) :=
      Real.rpow_le_rpow_of_exponent_le hk1 hexpo
    calc μ₀ = C * (k : ℝ) ^ (ε / 2) := rfl
      _ ≤ C * (k : ℝ) ^ (ε - 2 * γ - 2 * a) := by gcongr
      _ = ((k : ℝ) ^ (1 - γ) / 8) ^ 2 *
          ((k : ℝ) ^ (-(2 - ε)) * Real.exp (-4) / (3 * (k : ℝ) ^ a / c) ^ 2 * Real.exp (-1)) := by
          rw [← hpow, hC]
          have : Real.exp (-5) = Real.exp (-4) * Real.exp (-1) := by
            rw [← Real.exp_add]; norm_num
          rw [this]
          field_simp
          ring
      _ ≤ ((A ×ˢ A).card : ℝ) *
          (Real.exp (-((lam k : ℝ) * D * c) - 4) / ((lam k : ℝ) * D + 1) ^ 2 *
            Real.exp (-(lam k : ℝ) * (((2 * (R / s) + 1) ^ 2 : ℕ) : ℝ))) := by
          rw [← hexp]
          gcongr
  have hK : 2 * (K₀ : ℝ) ≤ μ₀ := (le_max_left _ _).trans hμk
  have hwce := wce_ge_of_lattice hk0 hρ0 (lam k) (by linarith) s R (k - 1 - R) D hs_pos hD K₀
    hμ₀pos hK hμle (ψ k)
  have hfin : 2 * (4 / μ₀ + 4 * (Real.exp (lam k) - 1)) ≤ t := by
    have h1 : 16 / t ≤ μ₀ := (le_max_right _ _).trans hμk
    have h2 : 4 / μ₀ ≤ t / 4 := by
      rw [div_le_iff₀ hμ₀pos]
      rw [div_le_iff₀ ht] at h1
      linarith
    have h3 : Real.exp (lam k) - 1 ≤ 2 * (lam k : ℝ) := exp_sub_one_le_two_mul hl0 hlam_one
    linarith
  linarith

private theorem one_sub_mul_le_factor {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    (1 - ε) * (1 + ε / 2) ≤ (1 - ε / 4) * (1 - ε / 32) ^ 2 := by
  nlinarith [sq_nonneg ε, mul_pos hε hε, mul_pos (mul_pos hε hε) hε]

private theorem corner_ratio_le {ρ δ R T N : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 80)
    (hρ : 10 / (4 * δ) ≤ ρ)
    (hρ1 : 1 ≤ ρ) (hR0 : 0 ≤ R) (hR : R ≤ ρ) (hT0 : 0 ≤ T) (hT : T ≤ δ * ρ)
    (hN : ρ ^ 2 - 2 * ρ ≤ N - 1) :
    (N + 8 * R + 8 * T * (2 * R + 1)) / 4 ≤ (N - 1) * (1 / 4 + 5 * δ) := by
  have h1 : 10 * ρ ≤ 4 * δ * ρ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hρ (by linarith : (0 : ℝ) ≤ 4 * δ * ρ)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    nlinarith
  have h2 : 8 * T * (2 * R + 1) ≤ 8 * (δ * ρ) * (2 * ρ + 1) := by
    apply mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  nlinarith

set_option maxHeartbeats 4000000 in
-- The asymptotic estimates combine many real inequalities in one proof.
open Classical in
/-- **The corner case at a fixed size.** -/
private theorem corner_bound_at {θ : unitInterval} (hθ₀ : 0 < (θ : ℝ))
    (hθ₁ : (θ : ℝ) < 1 / 2) {β : ℝ} (hβ₀ : 0 < β) (hβ1 : β < 1 / 2) (hβ8 : 1 / 2 < 4 * β)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (k : ℕ) (ρ : ℝ) (hρ : ρ = (k : ℝ) ^ (2 * β))
    (lamk : ℝ≥0) (K₀ : ℕ) {t : ℝ} (ht : 0 < t)
    (hk : sampleSize (gridGraph k ρ) lamk <
      (1 - ε) * gridThreshold (k ^ 2) β θ)
    (h3 : 3 ≤ k) (hρ10 : 10 / (4 * (ε / 40)) + 10 ≤ (k : ℝ) ^ (2 * β))
    (hk12 : 64 / ε ≤ (k : ℝ) ^ (1 - 2 * β)) (hlog : Real.log k ≤ (k : ℝ) ^ (β * ε / 16))
    (hkγ : 8 / (ε / 40) ≤ (k : ℝ) ^ (2 * β - β * ε / 4))
    (hlamJk : 144 / (1 - 2 * Real.sqrt (θ * (1 - θ))) ≤
      (k : ℝ) ^ (2 * (β * ε / 4) - β * ε / 16))
    (hμk : max (2 * (K₀ : ℝ)) (16 / t) ≤ (ε / 40) ^ 2 * (1 - 2 * Real.sqrt (θ * (1 - θ))) ^ 2 *
      Real.exp (-5) / 576 * (k : ℝ) ^ (β * ε / 4))
    (hlamk : 16 / (1 - 2 * Real.sqrt (θ * (1 - θ))) * (1 + 32 / t) ≤
      (k : ℝ) ^ (4 * β - β * ε / 16))
    (ψk : ((gridGraph k ρ).edgeSet → SampleList Bool) → Fin k × Fin k → Bool) :
    1 - 2 / ((K₀ : ℝ) + 1) - t ≤ worstCaseError (pairwiseLaw (gridGraph k ρ) lamk θ) ψk := by
  set c := 1 - 2 * Real.sqrt (θ * (1 - θ)) with hcdef
  have hc : 0 < c := one_sub_two_sqrt_pos hθ₁
  have hc1 : c ≤ 1 := by
    have := Real.sqrt_nonneg ((θ : ℝ) * (1 - θ)); linarith
  have hmax : max (1 / 2 : ℝ) (4 * β) = 4 * β := max_eq_right hβ8.le
  set δ := ε / 40 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ80 : δ ≤ 1 / 80 := by rw [hδ]; linarith
  set γ := β * ε / 4 with hγ
  set a := β * ε / 16 with ha
  have hγ0 : 0 < γ := by positivity
  have ha0 : 0 < a := by positivity
  set C := δ ^ 2 * c ^ 2 * Real.exp (-5) / 576 with hC
  have hC0 : 0 < C := by positivity
  set R := ⌊ρ⌋₊ with hR
  set N := (discOffsets ρ).card with hN
  set s := ⌈(k : ℝ) ^ γ⌉₊ with hs
  set T := ⌊δ * ρ⌋₊ with hT
  have hk0 : 0 < k := by omega
  have hkr : (3 : ℝ) ≤ k := by exact_mod_cast h3
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hkpos : (0 : ℝ) < k := by linarith
  have hlog1 : 1 ≤ Real.log k := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
  rw [← hρ] at hρ10
  have h4δ : 0 ≤ 10 / (4 * δ) := by positivity
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : 10 ≤ ρ := by linarith
  have hRle : (R : ℝ) ≤ ρ := Nat.floor_le hρ0
  have hTle : (T : ℝ) ≤ δ * ρ := Nat.floor_le (by positivity)
  have hTge : δ * ρ - 1 ≤ (T : ℝ) := by
    have := Nat.lt_floor_add_one (δ * ρ); linarith
  have hkγ1 : (1 : ℝ) ≤ (k : ℝ) ^ γ := Real.one_le_rpow hk1 hγ0.le
  have hsplit : (k : ℝ) ^ (2 * β) * (k : ℝ) ^ (1 - 2 * β) = k := by
    rw [← Real.rpow_add hkpos]; norm_num
  have hρle : ρ ≤ ε / 64 * k := by
    have h1 : ρ * (k : ℝ) ^ (1 - 2 * β) = k := by rw [hρ]; exact hsplit
    have h2 : ρ * (64 / ε) ≤ k :=
      calc ρ * (64 / ε) ≤ ρ * (k : ℝ) ^ (1 - 2 * β) := mul_le_mul_of_nonneg_left hk12 hρ0
        _ = k := h1
    have h3 : ρ * (64 / ε) * (ε / 64) = ρ := by field_simp
    have h4 : ρ * (64 / ε) * (ε / 64) ≤ k * (ε / 64) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  have hεk : ε * k ≤ 1 / 2 * k := mul_le_mul_of_nonneg_right hε2 hkpos.le
  have h2R : 2 * R ≤ k := by
    have : (2 * R : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hNsq := sq_sub_one_le_card_discOffsets (ρ := ρ) (by linarith)
  have hN2 : ρ ^ 2 - 2 * ρ ≤ (N : ℝ) - 1 := by nlinarith [hNsq]
  have hN1 : ρ ^ 2 / 2 ≤ (N : ℝ) - 1 := half_sq_le_card_sub_one (by linarith) hNsq
  have hNge1 : 1 ≤ N := Finset.card_pos.mpr ⟨_, zero_mem_discOffsets hρ0⟩
  -- the hypothesis
  have hbound := sampleSize_gridGraph_bound hρ0 lamk hk h2R
  rw [gridThreshold_eq hθ₀ (by linarith) k β, hmax] at hbound
  have hl0 : (0 : ℝ) ≤ lamk := lamk.coe_nonneg
  have hkR : (1 - ε / 32) * k ≤ (k : ℝ) - 2 * R := by linarith
  have hX : ((lamk : ℝ) * ((N : ℝ) - 1)) * c * (1 - ε / 32) ^ 2 <
      (1 - ε) * (16 * β * Real.log k) := by
    have hpos1 : 0 < (1 - ε / 32) * (k : ℝ) := mul_pos (by linarith) hkpos
    have hsq : ((1 - ε / 32) * (k : ℝ)) ^ 2 ≤ ((k : ℝ) - 2 * R) ^ 2 :=
      pow_le_pow_left₀ hpos1.le hkR 2
    have hNpos : 0 ≤ (N : ℝ) - 1 := le_trans (by positivity) hN1
    have h1 : (lamk : ℝ) * ((1 - ε / 32) * k) ^ 2 * ((N : ℝ) - 1) ≤
        lamk * ((k : ℝ) - 2 * R) ^ 2 * ((N : ℝ) - 1) := by gcongr
    have h2 := lt_of_le_of_lt h1 hbound
    have h3 : (lamk : ℝ) * ((1 - ε / 32) * k) ^ 2 * ((N : ℝ) - 1) * c <
        (1 - ε) * (16 * β * Real.log k) * (k : ℝ) ^ 2 := by
      have hr : 2 * ((1 - ε) * (4 * β * (k : ℝ) ^ 2 * (2 * Real.log k) / c)) * c =
          (1 - ε) * (16 * β * Real.log k) * (k : ℝ) ^ 2 := by field_simp; ring
      rw [← hr]
      exact mul_lt_mul_of_pos_right h2 hc
    have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    have : ((lamk : ℝ) * ((N : ℝ) - 1) * c) * (1 - ε / 32) ^ 2 * (k : ℝ) ^ 2 <
        (1 - ε) * (16 * β * Real.log k) * (k : ℝ) ^ 2 := by
      calc ((lamk : ℝ) * ((N : ℝ) - 1) * c) * (1 - ε / 32) ^ 2 * (k : ℝ) ^ 2
          = (lamk : ℝ) * ((1 - ε / 32) * k) ^ 2 * ((N : ℝ) - 1) * c := by ring
        _ < _ := h3
    exact lt_of_mul_lt_mul_right this hk2.le
  have hpos2 : 0 < (1 - ε / 32) ^ 2 := pow_pos (by linarith) 2
  have hlogpos : 0 ≤ Real.log k := by linarith
  -- degree parameter
  set D := (N + 8 * R + 8 * T * (2 * R + 1)) / 4 with hDdef
  have hD : ∀ p ∈ latticeCoords k s 0 T ×ˢ latticeCoords k s 0 T,
      (gridGraph k ρ).degree p ≤ D := by
    intro p hp
    rw [Finset.mem_product] at hp
    simp only [latticeCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h4 := gridGraph_four_mul_degree_le hρ0 p
    rw [hDdef, Nat.le_div_iff_mul_le (by norm_num)]
    have : ((p.1 : ℕ) + (p.2 : ℕ)) * (2 * R + 1) ≤ 2 * T * (2 * R + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hDreal : (D : ℝ) ≤ ((N : ℝ) - 1) * (1 / 4 + 5 * δ) := by
    have h1 : (D : ℝ) ≤ ((N : ℝ) + 8 * R + 8 * T * (2 * R + 1)) / 4 := by
      rw [hDdef]
      have := Nat.cast_div_le (α := ℝ) (m := N + 8 * R + 8 * T * (2 * R + 1)) (n := 4)
      push_cast at this
      exact this
    exact h1.trans (corner_ratio_le hδ0 hδ80 (by linarith) (by linarith) (by positivity) hRle
      (by positivity) hTle hN2)
  have hlamD : (lamk : ℝ) * D * c ≤ (1 - ε / 4) * (4 * β * Real.log k) := by
    have hNn : 0 ≤ (lamk : ℝ) * ((N : ℝ) - 1) * c := by
      have : 0 ≤ (N : ℝ) - 1 := le_trans (by positivity) hN1
      positivity
    have h1 : (lamk : ℝ) * D * c ≤ ((lamk : ℝ) * ((N : ℝ) - 1) * c) * (1 / 4 + 5 * δ) := by
      calc (lamk : ℝ) * D * c ≤ (lamk : ℝ) * (((N : ℝ) - 1) * (1 / 4 + 5 * δ)) * c := by
            gcongr
        _ = _ := by ring
    have hfac := one_sub_mul_le_factor hε hε2
    have h2 : ((lamk : ℝ) * ((N : ℝ) - 1) * c) * (1 / 4 + 5 * δ) * (1 - ε / 32) ^ 2 ≤
        (1 - ε / 4) * (4 * β * Real.log k) * (1 - ε / 32) ^ 2 := by
      have hb : 0 ≤ 4 * β * Real.log k := by positivity
      calc ((lamk : ℝ) * ((N : ℝ) - 1) * c) * (1 / 4 + 5 * δ) * (1 - ε / 32) ^ 2
          = (((lamk : ℝ) * ((N : ℝ) - 1) * c) * (1 - ε / 32) ^ 2) * (1 / 4 + 5 * δ) := by ring
        _ ≤ ((1 - ε) * (16 * β * Real.log k)) * (1 / 4 + 5 * δ) := by gcongr
        _ = ((1 - ε) * (1 + ε / 2)) * (4 * β * Real.log k) := by rw [hδ]; ring
        _ ≤ ((1 - ε / 4) * (1 - ε / 32) ^ 2) * (4 * β * Real.log k) := by gcongr
        _ = _ := by ring
    exact h1.trans (le_of_mul_le_mul_right h2 hpos2)
  have hlamD' : (lamk : ℝ) * D ≤ 2 * Real.log k / c := by
    rw [le_div_iff₀ hc]
    have hX0 : 0 ≤ 4 * β * Real.log k := by positivity
    have h1 : (1 - ε / 4) * (4 * β * Real.log k) ≤ 2 * Real.log k :=
      calc (1 - ε / 4) * (4 * β * Real.log k) ≤ 1 * (4 * β * Real.log k) :=
            mul_le_mul_of_nonneg_right (by linarith) hX0
        _ = 4 * β * Real.log k := one_mul _
        _ ≤ 2 * Real.log k := mul_le_mul_of_nonneg_right (by linarith) hlogpos
    exact hlamD.trans h1
  -- rate bound
  have hρsq : ρ ^ 2 = (k : ℝ) ^ (4 * β) := by
    rw [hρ, sq, ← Real.rpow_add hkpos]; ring_nf
  have hρpos : 0 < ρ := by linarith
  have hlam1 : (lamk : ℝ) * (c * ρ ^ 2) ≤ 16 * Real.log k := by
    have h1 : (lamk : ℝ) * (ρ ^ 2 / 2) * c ≤ (lamk : ℝ) * ((N : ℝ) - 1) * c := by gcongr
    have hfac := one_sub_le_factor hε hε2
    have h2 : ((lamk : ℝ) * ((N : ℝ) - 1) * c) * (1 - ε / 32) ^ 2 ≤
        (8 * Real.log k) * (1 - ε / 32) ^ 2 := by
      have hb : 0 ≤ 16 * β * Real.log k := by positivity
      calc _ ≤ (1 - ε) * (16 * β * Real.log k) := hX.le
        _ ≤ (1 - ε / 2) * (1 - ε / 32) ^ 2 * (16 * β * Real.log k) := by gcongr
        _ ≤ 1 * (1 - ε / 32) ^ 2 * (8 * Real.log k) := by
            have h16 : 16 * β * Real.log k ≤ 8 * Real.log k :=
              mul_le_mul_of_nonneg_right (by linarith) hlogpos
            have h1' : 1 - ε / 2 ≤ 1 := by linarith
            exact mul_le_mul (mul_le_mul_of_nonneg_right h1' hpos2.le) h16 hb (by positivity)
        _ = _ := by ring
    have h3 := le_of_mul_le_mul_right h2 hpos2
    linarith
  have hlam : (lamk : ℝ) ≤ 16 * Real.log k / (c * ρ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hk4 : (k : ℝ) ^ (4 * β) = (k : ℝ) ^ (4 * β - a) * (k : ℝ) ^ a := by
    rw [← Real.rpow_add hkpos]; ring_nf
  have hkpow : 0 < (k : ℝ) ^ (4 * β - a) := Real.rpow_pos_of_pos hkpos _
  have hkapos : 0 < (k : ℝ) ^ a := Real.rpow_pos_of_pos hkpos _
  have hlamsmall : (lamk : ℝ) ≤ 1 / (1 + 32 / t) := by
    calc (lamk : ℝ) ≤ 16 * Real.log k / (c * ρ ^ 2) := hlam
      _ ≤ 16 * (k : ℝ) ^ a / (c * ρ ^ 2) := by gcongr
      _ = 16 / c / (k : ℝ) ^ (4 * β - a) := by
          rw [hρsq, hk4]; field_simp
      _ ≤ 16 / c / (16 / c * (1 + 32 / t)) := by gcongr
      _ = 1 / (1 + 32 / t) := by field_simp
  have hlam_one : (lamk : ℝ) ≤ 1 := hlamsmall.trans (by
    rw [div_le_one (by positivity)]; linarith [div_pos (by norm_num : (0:ℝ) < 32) ht])
  have hlam_t : (lamk : ℝ) ≤ t / 32 := hlamsmall.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    field_simp; linarith)
  -- lattice spacing
  have hkγpos : 0 < (k : ℝ) ^ γ := Real.rpow_pos_of_pos hkpos _
  have hs_ge : (k : ℝ) ^ γ ≤ s := Nat.le_ceil _
  have hs_pos : 0 < s := Nat.ceil_pos.mpr hkγpos
  have hs_le : (s : ℝ) ≤ 2 * (k : ℝ) ^ γ :=
    (Nat.ceil_lt_add_one hkγpos.le).le.trans (by linarith)
  have hργk : ρ = (k : ℝ) ^ (2 * β - γ) * (k : ℝ) ^ γ := by
    rw [hρ, ← Real.rpow_add hkpos]; ring_nf
  have hkγρ : 2 * (k : ℝ) ^ γ ≤ ρ := by
    have h8 : 2 ≤ (k : ℝ) ^ (2 * β - γ) := by
      have : 8 ≤ 8 / δ := by rw [le_div_iff₀ hδ0]; nlinarith
      linarith
    rw [hργk]; exact mul_le_mul_of_nonneg_right h8 hkγpos.le
  -- internal edges
  have hRs : ((R / s : ℕ) : ℝ) ≤ ρ / (k : ℝ) ^ γ :=
    Nat.cast_div_le.trans (div_le_div₀ hρ0 hRle hkγpos hs_ge)
  have hργ : 2 ≤ ρ / (k : ℝ) ^ γ := by rw [le_div_iff₀ hkγpos]; linarith
  have hJ : (((2 * (R / s) + 1) ^ 2 : ℕ) : ℝ) ≤ 9 * ρ ^ 2 / (k : ℝ) ^ (2 * γ) := by
    have hk2γ : (k : ℝ) ^ (2 * γ) = ((k : ℝ) ^ γ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; ring_nf
    rw [hk2γ]
    push_cast
    have h1 : 2 * ((R / s : ℕ) : ℝ) + 1 ≤ 3 * (ρ / (k : ℝ) ^ γ) := by linarith
    calc (2 * ((R / s : ℕ) : ℝ) + 1) ^ 2 ≤ (3 * (ρ / (k : ℝ) ^ γ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = 9 * ρ ^ 2 / ((k : ℝ) ^ γ) ^ 2 := by field_simp; ring
  have hlamJ : (lamk : ℝ) * (((2 * (R / s) + 1) ^ 2 : ℕ) : ℝ) ≤ 1 := by
    have hk2γ' : (k : ℝ) ^ (2 * γ) = (k : ℝ) ^ (2 * γ - a) * (k : ℝ) ^ a := by
      rw [← Real.rpow_add hkpos]; ring_nf
    have hkp : 0 < (k : ℝ) ^ (2 * γ - a) := Real.rpow_pos_of_pos hkpos _
    calc (lamk : ℝ) * (((2 * (R / s) + 1) ^ 2 : ℕ) : ℝ)
        ≤ (16 * Real.log k / (c * ρ ^ 2)) * (9 * ρ ^ 2 / (k : ℝ) ^ (2 * γ)) := by
          gcongr
      _ = 144 * Real.log k / (c * (k : ℝ) ^ (2 * γ)) := by field_simp; ring
      _ ≤ 144 * (k : ℝ) ^ a / (c * (k : ℝ) ^ (2 * γ)) := by gcongr
      _ = 144 / c / (k : ℝ) ^ (2 * γ - a) := by rw [hk2γ']; field_simp
      _ ≤ 1 := by rw [div_le_one hkp]; exact hlamJk
  -- size of the sublattice
  set A := latticeCoords k s 0 T with hA
  have hTk : T < k := by
    have : (T : ℝ) < k := by
      have : δ * ρ ≤ ρ := by nlinarith
      linarith
    exact_mod_cast this
  have hAcard := le_card_latticeCoords (a := 0) hs_pos hTk
  have hAcard' : δ * (k : ℝ) ^ (2 * β - γ) / 8 ≤ A.card := by
    have h1 : (T / s - 0 / s : ℕ) ≤ A.card := hAcard
    rw [Nat.zero_div, Nat.sub_zero] at h1
    have h3 : (T : ℝ) / s - 1 ≤ ((T / s : ℕ) : ℝ) := natCast_div_ge _ _ hs_pos
    have hspos : (0 : ℝ) < s := by exact_mod_cast hs_pos
    have hT2 : δ * ρ / 2 ≤ (T : ℝ) := by
      have : 2 ≤ δ * ρ := by
        have h10 : 10 / (4 * δ) * δ ≤ ρ * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0.le
        have : 10 / (4 * δ) * δ = 5 / 2 := by field_simp; ring
        nlinarith
      linarith
    have h7 : δ * (k : ℝ) ^ (2 * β - γ) / 4 ≤ (T : ℝ) / s := by
      rw [le_div_iff₀ hspos]
      calc δ * (k : ℝ) ^ (2 * β - γ) / 4 * s
          ≤ δ * (k : ℝ) ^ (2 * β - γ) / 4 * (2 * (k : ℝ) ^ γ) := by
            gcongr
        _ = δ * ((k : ℝ) ^ (2 * β - γ) * (k : ℝ) ^ γ) / 2 := by ring
        _ = δ * ρ / 2 := by rw [← hργk]
        _ ≤ _ := hT2
    have h9 : 8 ≤ δ * (k : ℝ) ^ (2 * β - γ) := by
      have := mul_le_mul_of_nonneg_left hkγ hδ0.le
      rw [mul_div_cancel₀ _ hδ0.ne'] at this
      exact this
    have h10 : ((T / s : ℕ) : ℝ) ≤ A.card := by exact_mod_cast h1
    linarith
  have hScard : (δ * (k : ℝ) ^ (2 * β - γ) / 8) ^ 2 ≤ ((A ×ˢ A).card : ℝ) := by
    rw [Finset.card_product]; push_cast
    rw [← sq]
    exact pow_le_pow_left₀ (by positivity) hAcard' 2
  -- the genie sum
  set μ₀ := C * (k : ℝ) ^ (β * ε / 4) with hμ₀
  have hμ₀pos : 0 < μ₀ := by positivity
  have hμle : μ₀ ≤ ((A ×ˢ A).card : ℝ) *
      (Real.exp (-((lamk : ℝ) * D * c) - 4) / ((lamk : ℝ) * D + 1) ^ 2 *
        Real.exp (-(lamk : ℝ) * (((2 * (R / s) + 1) ^ 2 : ℕ) : ℝ))) := by
    have hE1 : Real.exp (-((1 - ε / 4) * (4 * β * Real.log k)) - 4) ≤
        Real.exp (-((lamk : ℝ) * D * c) - 4) :=
      Real.exp_le_exp.mpr (by linarith)
    have hE2 : ((lamk : ℝ) * D + 1) ^ 2 ≤ (3 * (k : ℝ) ^ a / c) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      have h1 : 1 ≤ Real.log k / c := by rw [le_div_iff₀ hc]; linarith
      have h2 : Real.log k / c ≤ (k : ℝ) ^ a / c := by gcongr
      calc (lamk : ℝ) * D + 1 ≤ 2 * Real.log k / c + 1 := by linarith
        _ ≤ 3 * (Real.log k / c) := by rw [mul_div_assoc]; linarith
        _ ≤ 3 * ((k : ℝ) ^ a / c) := by linarith
        _ = 3 * (k : ℝ) ^ a / c := by ring
    have hE3 : Real.exp (-1) ≤ Real.exp (-(lamk : ℝ) * (((2 * (R / s) + 1) ^ 2 : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp : Real.exp (-((1 - ε / 4) * (4 * β * Real.log k)) - 4) =
        (k : ℝ) ^ (-((1 - ε / 4) * (4 * β))) * Real.exp (-4) := by
      rw [Real.rpow_def_of_pos hkpos, ← Real.exp_add]; ring_nf
    have hpow : ((k : ℝ) ^ (2 * β - γ)) ^ 2 * (k : ℝ) ^ (-((1 - ε / 4) * (4 * β))) /
        ((k : ℝ) ^ a) ^ 2 = (k : ℝ) ^ (β * ε - 2 * γ - 2 * a) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hkpos.le,
        ← Real.rpow_mul hkpos.le, ← Real.rpow_add hkpos, ← Real.rpow_sub hkpos]
      ring_nf
    have hexpo : β * ε / 4 ≤ β * ε - 2 * γ - 2 * a := by
      have : 0 ≤ β * ε := by positivity
      rw [hγ, ha]; linarith
    have hmono : (k : ℝ) ^ (β * ε / 4) ≤ (k : ℝ) ^ (β * ε - 2 * γ - 2 * a) :=
      Real.rpow_le_rpow_of_exponent_le hk1 hexpo
    calc μ₀ = C * (k : ℝ) ^ (β * ε / 4) := rfl
      _ ≤ C * (k : ℝ) ^ (β * ε - 2 * γ - 2 * a) := by gcongr
      _ = (δ * (k : ℝ) ^ (2 * β - γ) / 8) ^ 2 *
          ((k : ℝ) ^ (-((1 - ε / 4) * (4 * β))) * Real.exp (-4) / (3 * (k : ℝ) ^ a / c) ^ 2 *
            Real.exp (-1)) := by
          rw [← hpow, hC]
          have : Real.exp (-5) = Real.exp (-4) * Real.exp (-1) := by
            rw [← Real.exp_add]; norm_num
          rw [this]
          field_simp
          ring
      _ ≤ ((A ×ˢ A).card : ℝ) *
          (Real.exp (-((lamk : ℝ) * D * c) - 4) / ((lamk : ℝ) * D + 1) ^ 2 *
            Real.exp (-(lamk : ℝ) * (((2 * (R / s) + 1) ^ 2 : ℕ) : ℝ))) := by
          rw [← hexp]
          gcongr
  have hK : 2 * (K₀ : ℝ) ≤ μ₀ := (le_max_left _ _).trans hμk
  have hwce := wce_ge_of_lattice hk0 hρ0 lamk (by linarith) s 0 T D hs_pos hD K₀
    hμ₀pos hK hμle ψk
  have hfin : 2 * (4 / μ₀ + 4 * (Real.exp lamk - 1)) ≤ t := by
    have h1 : 16 / t ≤ μ₀ := (le_max_right _ _).trans hμk
    have h2 : 4 / μ₀ ≤ t / 4 := by
      rw [div_le_iff₀ hμ₀pos]
      rw [div_le_iff₀ ht] at h1
      linarith
    have h3 : Real.exp lamk - 1 ≤ 2 * (lamk : ℝ) := exp_sub_one_le_two_mul hl0 hlam_one
    linarith
  linarith

open Classical in
/-- **The corner case** `4 β > 1/2`. -/
private theorem grid_eventually_ge_corner {θ : unitInterval} (hθ₀ : 0 < (θ : ℝ))
    (hθ₁ : (θ : ℝ) < 1 / 2) {β : ℝ} (hβ₀ : 0 < β) (hβ1 : β < 1 / 2) (hβ8 : 1 / 2 < 4 * β)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (lam : ℕ → ℝ≥0)
    (hm : ∀ᶠ k in atTop, sampleSize (gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)) (lam k) <
      (1 - ε) * gridThreshold (k ^ 2) β θ)
    (ψ : ∀ k : ℕ, ((gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)).edgeSet → SampleList Bool) →
      Fin k × Fin k → Bool)
    (K₀ : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ k in atTop, 1 - 2 / ((K₀ : ℝ) + 1) - t ≤
      worstCaseError (pairwiseLaw (gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)) (lam k) θ) (ψ k) := by
  set c := 1 - 2 * Real.sqrt (θ * (1 - θ)) with hcdef
  have hc : 0 < c := one_sub_two_sqrt_pos hθ₁
  have hc1 : c ≤ 1 := by
    have := Real.sqrt_nonneg ((θ : ℝ) * (1 - θ)); linarith
  have hmax : max (1 / 2 : ℝ) (4 * β) = 4 * β := max_eq_right hβ8.le
  set δ := ε / 40 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ80 : δ ≤ 1 / 80 := by rw [hδ]; linarith
  set γ := β * ε / 4 with hγ
  set a := β * ε / 16 with ha
  have hγ0 : 0 < γ := by positivity
  have ha0 : 0 < a := by positivity
  set C := δ ^ 2 * c ^ 2 * Real.exp (-5) / 576 with hC
  have hC0 : 0 < C := by positivity
  have e1 : ∀ᶠ k : ℕ in atTop, 3 ≤ k := eventually_ge_atTop 3
  have e2 : ∀ᶠ k : ℕ in atTop, 10 / (4 * δ) + 10 ≤ (k : ℝ) ^ (2 * β) :=
    (tendsto_natCast_rpow_atTop (by positivity)).eventually_ge_atTop _
  have e3 : ∀ᶠ k : ℕ in atTop, 64 / ε ≤ (k : ℝ) ^ (1 - 2 * β) :=
    (tendsto_natCast_rpow_atTop (by linarith)).eventually_ge_atTop _
  have e4 : ∀ᶠ k : ℕ in atTop, Real.log k ≤ (k : ℝ) ^ a := eventually_log_le_rpow ha0
  have e5 : ∀ᶠ k : ℕ in atTop, 8 / δ ≤ (k : ℝ) ^ (2 * β - γ) :=
    (tendsto_natCast_rpow_atTop (by nlinarith)).eventually_ge_atTop _
  have e6 : ∀ᶠ k : ℕ in atTop, 144 / c ≤ (k : ℝ) ^ (2 * γ - a) :=
    (tendsto_natCast_rpow_atTop (by nlinarith)).eventually_ge_atTop _
  have e8 : ∀ᶠ k : ℕ in atTop, max (2 * (K₀ : ℝ)) (16 / t) ≤ C * (k : ℝ) ^ (β * ε / 4) :=
    ((tendsto_natCast_rpow_atTop (by positivity)).const_mul_atTop hC0).eventually_ge_atTop _
  have e9 : ∀ᶠ k : ℕ in atTop, 16 / c * (1 + 32 / t) ≤ (k : ℝ) ^ (4 * β - a) :=
    (tendsto_natCast_rpow_atTop (by nlinarith)).eventually_ge_atTop _
  filter_upwards [hm, e1, e2, e3, e4, e5, e6, e8, e9] with k hk h3 hρ10 hk12 hlog hkγ
    hlamJk hμk hlamk
  exact corner_bound_at hθ₀ hθ₁ hβ₀ hβ1 hβ8 hε hε2 k _ (natCast_pow_two_rpow k β) (lam k) K₀ ht
    hk h3 hρ10 hk12 hlog hkγ hlamJk hμk hlamk (ψ k)

open Classical in
/-- **The converse on grids** (assembled). -/
private theorem gridGraph_worstCaseError_tendsto_one_aux {θ : unitInterval} (hθ₀ : 0 < (θ : ℝ))
    (hθ₁ : (θ : ℝ) < 1 / 2) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2) {ε : ℝ} (hε : 0 < ε)
    (lam : ℕ → ℝ≥0)
    (hm : ∀ᶠ k in atTop, sampleSize (gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)) (lam k) <
      (1 - ε) * gridThreshold (k ^ 2) β θ)
    (ψ : ∀ k : ℕ, ((gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)).edgeSet → SampleList Bool) →
      Fin k × Fin k → Bool) :
    Tendsto
      (fun k => worstCaseError (pairwiseLaw (gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)) (lam k) θ)
        (ψ k)) atTop (𝓝 1) := by
  set ε' := min ε (1 / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'2 : ε' ≤ 1 / 2 := min_le_right _ _
  have hm' : ∀ᶠ k in atTop, sampleSize (gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)) (lam k) <
      (1 - ε') * gridThreshold (k ^ 2) β θ := by
    filter_upwards [hm] with k hk
    have hthr : 0 ≤ gridThreshold (k ^ 2) β θ := by
      rw [gridThreshold_eq hθ₀ (by linarith) k β]
      have hc := one_sub_two_sqrt_pos hθ₁
      have hlog : 0 ≤ Real.log k := Real.log_natCast_nonneg k
      have : 0 ≤ max (1 / 2 : ℝ) (4 * β) := le_max_of_le_left (by norm_num)
      positivity
    calc _ < (1 - ε) * gridThreshold (k ^ 2) β θ := hk
      _ ≤ (1 - ε') * gridThreshold (k ^ 2) β θ :=
          mul_le_mul_of_nonneg_right (by linarith [min_le_left ε (1 / 2)]) hthr
  have hlow : ∀ K₀ : ℕ, ∀ t : ℝ, 0 < t → ∀ᶠ k in atTop, 1 - 2 / ((K₀ : ℝ) + 1) - t ≤
      worstCaseError (pairwiseLaw (gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)) (lam k) θ) (ψ k) := by
    intro K₀ t ht
    by_cases h8 : 4 * β ≤ 1 / 2
    · exact grid_eventually_ge_interior hθ₀ hθ₁ hβ₀ h8 hε'0 hε'2 lam hm' ψ K₀ ht
    · exact grid_eventually_ge_corner hθ₀ hθ₁ hβ₀ hβ₁ (by linarith) hε'0 hε'2 lam hm' ψ K₀ ht
  rw [tendsto_order]
  refine ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
  · have hpos : 0 < 1 - a' := by linarith
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (4 / (1 - a'))
    filter_upwards [hlow K₀ ((1 - a') / 4) (by positivity)] with k hk
    have h2 : 2 / ((K₀ : ℝ) + 1) < (1 - a') / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hK₀
      nlinarith
    linarith
  · exact Eventually.of_forall fun k => lt_of_le_of_lt (worstCaseError_mem_Icc _).2 ha'

end Asymptotics

end Domains.Biology.ComputationalBiology.CommunityRecoveryLocality

namespace WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted

open Filter Topology
open Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
open scoped NNReal

/-- **Converse of the information limit on grids.** Fix an error rate `θ` with `0 < θ < 1/2`, an
exponent `β` with `0 < β < 1/2`, `ε > 0` and sampling rates `λ k ≥ 0`, and take the grid
`gridGraph k ((k²) ^ β)` on `n = k²` vertices. If eventually its expected sample size
`m = λ |E|` is less than `(1 - ε) m*`, with
`m* = gridThreshold (k²) β θ = max (1/2) (4 β) · n log n / (1 - e^{-KL(1/2 ‖ θ)})`, then for every
sequence of estimators `ψ k` the worst-case error probability `P_e(ψ k)` tends to `1`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 2 (2), equation (11), converse part. -/
theorem gridGraph_worstCaseError_tendsto_one {θ : unitInterval} (hθ₀ : 0 < (θ : ℝ))
    (hθ₁ : (θ : ℝ) < 1 / 2) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2) {ε : ℝ} (hε : 0 < ε)
    (lam : ℕ → ℝ≥0)
    (hm : ∀ᶠ k in atTop, sampleSize (gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)) (lam k) <
      (1 - ε) * gridThreshold (k ^ 2) β θ)
    (ψ : ∀ k : ℕ, ((gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)).edgeSet → SampleList Bool) →
      Fin k × Fin k → Bool) :
    Tendsto
      (fun k => worstCaseError (pairwiseLaw (gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)) (lam k) θ)
        (ψ k)) atTop (𝓝 1) :=
  gridGraph_worstCaseError_tendsto_one_aux hθ₀ hθ₁ hβ₀ hβ₁ hε lam hm ψ

end WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted
