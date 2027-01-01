/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.DyadicDigits
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.FiberKernel

/-!
# Conditional measures on random dyadic pieces of orbits

Let `φ` be a measurable flow on a standard Borel space `α` and `μ` a probability measure. A random
sequence `d` of binary digits places a point `x` at the position `pos k d` of a piece of its orbit
of length `2 ^ k`, for every `k ∈ ℤ`, the pieces being nested. The measure `gridKernel μ φ k`
describes the conditional law of `(x, d)` given the end point of the piece of length `2 ^ k` and the
digits of index at least `k`. For a measurable set `B` of small measure, most points `(x, d)` see
`B` with small conditional probability at every scale `k` (`mul_measure_exists_lt_gridKernel_le`),
and measure-preserving maps with a measurable left inverse that multiply the time of the flow by
`2 ^ p` transport the conditional measures from scale `k` to `k + p` almost everywhere for each `k`
(`ae_gridKernel_act`).
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.GridKernels

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open DyadicDigits FiberKernel

variable {α : Type*} [MeasurableSpace α]

/-- The end point of the piece of orbit of length `2 ^ k` containing a point, with the digits of
index at least `k`. -/
noncomputable def gridMap (φ : ℝ → α → α) (k : ℤ) (ω : α × (ℤ → Bool)) : α × (ℤ → Bool) :=
  (φ (-pos k ω.2) ω.1, trunc k ω.2)

variable {φ : ℝ → α → α}

/-- The end point is a measurable function of the point and its digits. -/
theorem measurable_gridMap (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) (k : ℤ) :
    Measurable (gridMap φ k) :=
  (hφ.comp (measurable_fst.prodMk ((measurable_pos k).comp measurable_snd).neg)).prodMk
    ((measurable_trunc k).comp measurable_snd)

omit [MeasurableSpace α] in
/-- The end point at the scale `k + 1` is a function of that at the scale `k`. -/
theorem gridMap_succ (hadd : ∀ r r' x, φ r (φ r' x) = φ (r + r') x) (k : ℤ)
    (ω : α × (ℤ → Bool)) : gridMap φ (k + 1) ω =
      (φ (-(dig ((gridMap φ k ω).2 k) * (2 : ℝ) ^ k)) (gridMap φ k ω).1,
        trunc (k + 1) (gridMap φ k ω).2) := by
  have h1 : trunc k ω.2 k = ω.2 k := by simp [trunc]
  simp only [gridMap, h1, trunc_trunc_of_le (by linarith : k ≤ k + 1)]
  rw [hadd, pos_succ]
  congr 2
  ring

omit [MeasurableSpace α] in
/-- Two points with the same end point lie on the same orbit, at the difference of their
positions. -/
theorem eq_of_gridMap_eq (h0 : ∀ x, φ 0 x = x) (hadd : ∀ r r' x, φ r (φ r' x) = φ (r + r') x)
    {k : ℤ} {ω ω' : α × (ℤ → Bool)} (h : gridMap φ k ω' = gridMap φ k ω) :
    ω'.1 = φ (pos k ω'.2 - pos k ω.2) ω.1 := by
  have h1 : φ (-pos k ω'.2) ω'.1 = φ (-pos k ω.2) ω.1 := congrArg Prod.fst h
  have h2 := congrArg (φ (pos k ω'.2)) h1
  rw [hadd, hadd, add_neg_cancel, h0] at h2
  rw [h2]
  rfl

variable [StandardBorelSpace α] [Nonempty α]

/-- For a measurable flow, a version of the conditional law of `(x, d)` given the end point
`φ (-pos k d) x` and the digits of index at least `k`. -/
noncomputable def gridKernel (μ : Measure α) [IsProbabilityMeasure μ] (φ : ℝ → α → α) (k : ℤ) :
    Kernel (α × (ℤ → Bool)) (α × (ℤ → Bool)) :=
  fiberKernel (μ.prod digitMeasure) (gridMap φ k)

/-- The conditional laws are probability measures. -/
instance instIsMarkovKernelGridKernel (μ : Measure α) [IsProbabilityMeasure μ] (φ : ℝ → α → α)
    (k : ℤ) :
    IsMarkovKernel (gridKernel μ φ k) := by
  unfold gridKernel
  infer_instance

variable {μ : Measure α} [IsProbabilityMeasure μ]

/-- **Maximal inequality over all scales.** For a measurable flow on a standard Borel probability
space, measurable `B` and `c : ℝ≥0∞`, `c` times the product measure of the points where some
conditional probability of `B` exceeds `c` is at most `(μ.prod digitMeasure) B`. -/
theorem mul_measure_exists_lt_gridKernel_le (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1)
    (hadd : ∀ r r' x, φ r (φ r' x) = φ (r + r') x) {B : Set (α × (ℤ → Bool))}
    (hB : MeasurableSet B) (c : ℝ≥0∞) :
    c * (μ.prod digitMeasure) {ω | ∃ k : ℤ, c < gridKernel μ φ k (gridMap φ k ω) B} ≤
      (μ.prod digitMeasure) B := by
  set S : ℕ → Set (α × (ℤ → Bool)) := fun K ↦
    {ω | ∃ n : ℕ, c < gridKernel μ φ ((K : ℤ) - n) (gridMap φ ((K : ℤ) - n) ω) B} with hS
  have hunion : {ω | ∃ k : ℤ, c < gridKernel μ φ k (gridMap φ k ω) B} = ⋃ K, S K := by
    ext ω
    simp only [hS, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨n, hn⟩ : ∃ n : ℕ, ((k.toNat : ℕ) : ℤ) - n = k :=
        ⟨(k.toNat - k).toNat, by omega⟩
      exact ⟨k.toNat, n, by rw [hn]; exact hk⟩
    · rintro ⟨K, n, h⟩
      exact ⟨_, h⟩
  have hmono : Monotone S := by
    rintro K K' hKK' ω ⟨n, hn⟩
    refine ⟨n + (K' - K), ?_⟩
    have : (K' : ℤ) - ((n + (K' - K) : ℕ) : ℤ) = K - n := by push_cast [hKK']; ring
    rw [this]
    exact hn
  rw [hunion, hmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun K ↦ ?_
  refine mul_measure_exists_lt_fiberKernel_le (π := fun n ω ↦ gridMap φ ((K : ℤ) - n) ω)
    (fun n ↦ measurable_gridMap hφ _) (fun n ↦ ?_) hB c
  -- each end point is a function of the next one
  refine ⟨fun ω' ↦ (φ (-(dig (ω'.2 ((K : ℤ) - ((n + 1 : ℕ) : ℤ))) *
    (2 : ℝ) ^ ((K : ℤ) - ((n + 1 : ℕ) : ℤ)))) ω'.1,
    trunc ((K : ℤ) - ((n + 1 : ℕ) : ℤ) + 1) ω'.2), ?_, fun ω ↦ ?_⟩
  · refine (hφ.comp (measurable_fst.prodMk (((measurable_dig.comp
      ((measurable_pi_apply _).comp measurable_snd)).mul_const _).neg))).prodMk
      ((measurable_trunc _).comp measurable_snd)
  · have : (K : ℤ) - n = (K : ℤ) - ((n + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [this]
    exact gridMap_succ hadd _ ω

omit [StandardBorelSpace α] [Nonempty α] in
/-- The map `(x, d) ↦ (a x, shiftBy p d)`: the action on points and digits of a map `a` that
multiplies the time of the flow by `2 ^ p`. -/
def gridAct (a : α → α) (p : ℤ) (ω : α × (ℤ → Bool)) : α × (ℤ → Bool) := (a ω.1, shiftBy p ω.2)

omit [StandardBorelSpace α] [Nonempty α] in
/-- If `a` preserves `μ`, then `gridAct a p` preserves the product of `μ` and the law of the digits.
-/
theorem measurePreserving_gridAct {a : α → α} (ha : MeasurePreserving a μ μ) (p : ℤ) :
    MeasurePreserving (gridAct a p) (μ.prod digitMeasure) (μ.prod digitMeasure) :=
  ha.prod (measurePreserving_shiftBy p)

omit [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] in
/-- A map that multiplies the time of the flow by `2 ^ p` shifts the scales by `p`. -/
private theorem gridMap_gridAct {a : α → α} {p : ℤ}
    (haφ : ∀ r x, a (φ r x) = φ ((2 : ℝ) ^ p * r) (a x)) (k : ℤ) (ω : α × (ℤ → Bool)) :
    gridMap φ (k + p) (gridAct a p ω) = gridAct a p (gridMap φ k ω) := by
  simp only [gridMap, gridAct, pos_shiftBy, trunc_shiftBy, haφ]
  rw [mul_neg]

/-- **Equivariance.** A measure-preserving map with a measurable left inverse that multiplies the
time of the flow by `2 ^ p` carries, at almost every point, the conditional measure at the scale `k`
to that at the scale `k + p` at the image point. -/
theorem ae_gridKernel_act (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) {a c : α → α} {p : ℤ}
    (ha : MeasurePreserving a μ μ) (hc : Measurable c) (hca : ∀ x, c (a x) = x)
    (haφ : ∀ r x, a (φ r x) = φ ((2 : ℝ) ^ p * r) (a x)) (k : ℤ) :
    ∀ᵐ ω ∂μ.prod digitMeasure, gridKernel μ φ (k + p) (gridMap φ (k + p) (gridAct a p ω)) =
      (gridKernel μ φ k (gridMap φ k ω)).map (gridAct a p) :=
  ae_fiberKernel_map (measurable_gridMap hφ k) (measurable_gridMap hφ (k + p))
    (measurePreserving_gridAct ha p) (b := gridAct a p) (b' := gridAct c (-p))
    ((ha.measurable.comp measurable_fst).prodMk ((measurable_shiftBy p).comp measurable_snd))
    ((hc.comp measurable_fst).prodMk ((measurable_shiftBy (-p)).comp measurable_snd))
    (fun ω ↦ by simp [gridAct, hca, shiftBy_shiftBy, shiftBy_zero]) (gridMap_gridAct haφ k)

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.GridKernels
