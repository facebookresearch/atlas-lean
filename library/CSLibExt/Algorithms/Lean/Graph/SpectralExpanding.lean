/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# Spectral-Expanding from sparse parity observations

Chen, Kamath, Suh and Tse, *Community Recovery in Graphs with Locality*, ICML 2016,
[arXiv:1602.03828v3](https://arxiv.org/abs/1602.03828v3), §3.1.1, Algorithms 1–2. A sample bit
`true` reports that its endpoints have different labels, and `false` that they have equal ones.
Under noise a report can be wrong: equal labels can give a `true` sample. An observed edge stores
the first sample and the remaining samples in order. A graph's sparse input has one record per edge
with samples, no record for an edge without samples, and endpoints oriented by increasing index.

The initial core is the first `k` vertices. `sampleMatrix` uses only the first observation on
an edge, with sign `+1` for a zero parity and `-1` for a one; the off-support entries are zero,
including on an edge with no measurements (Appendix F.6, Eq. (65)). On a nonempty core
`exactCoreVector` chooses a unit eigenvector of the largest algebraic eigenvalue; on the empty core
it returns zero. This choice is noncomputable and may choose any sign and any basis vector in a
tied top eigenspace. The rounding uses `uᵢ ≥ 0`. No execution cost is assigned to the exact choice.

The voting code tallies all samples on each edge once as ones minus zeros. This is lossless for
majority: after XOR of every sample with a neighbor label, the vote uses `-w` for label one and `w`
for label zero, where `w` is the stored tally. The forward pass uses only earlier neighbors and
updates in order; each refinement pass uses the old labels at *both* ends. Strictly positive tally
means true, so a tie or no votes means false. All rounds reuse the same observations.

The separate integer power worker is executable with a supplied seed and a specified number of
passes. It performs unnormalized powers of the same sparse matrix on the core, with no random
seed or precision policy implicit in its definition. Its operation counts are not a claim that
these iterates find a leading eigenvector, nor a bit-complexity bound on unbounded integers.
-/

public section

open scoped Matrix
open Cslib.Algorithms.Lean (TimeM)

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SpectralExpanding

/-- The nonempty ordered sequence of parity observations on one undirected edge, stored with
its smaller endpoint first. An observation of `true` reports unequal labels; a noisy observation
can be `true` for equal labels too. -/
structure ObservedEdge (n : ℕ) where
  /-- The smaller endpoint. -/
  lower : Fin n
  /-- The larger endpoint. -/
  upper : Fin n
  /-- The endpoints are distinct and in increasing order. -/
  ordered : lower < upper
  /-- The first sample on this edge, used in the spectral stage. -/
  first : Bool
  /-- The remaining samples on this edge in sample order. -/
  rest : List Bool

/-- The realized sample count, with each sample counted separately. -/
def sampleCount {n : ℕ} (data : List (ObservedEdge n)) : ℕ :=
  (data.map fun e => 1 + e.rest.length).sum

/-- The signed weight of the first parity sample: zero parity has weight `+1` and one has
weight `-1`. -/
def ObservedEdge.firstWeight {n : ℕ} (e : ObservedEdge n) : ℤ :=
  if e.first then -1 else 1

private def ObservedEdge.entry {n : ℕ} (e : ObservedEdge n) (i j : Fin n) : ℤ :=
  if (i = e.lower ∧ j = e.upper) ∨ (j = e.lower ∧ i = e.upper) then e.firstWeight else 0

/-- The real symmetric sample matrix, adding each first-sample weight to both orientations
of its edge. With one record per observed edge this is Algorithm 2's matrix; absent edges
and the diagonal are zero. If records are repeated, their first-sample weights are added. -/
def sampleMatrix {n : ℕ} (data : List (ObservedEdge n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ((data.map fun e => e.entry i j).sum : ℤ)

/-- The real sample matrix is Hermitian. -/
theorem sampleMatrix_isHermitian {n : ℕ} (data : List (ObservedEdge n)) :
    (sampleMatrix data).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  rw [star_trivial]
  unfold sampleMatrix
  congr 2
  apply List.map_congr_left
  intro e _
  simp only [ObservedEdge.entry, or_comm]

/-- The sample matrix on the first `k` vertices of the ordered graph (`k ≤ n`). -/
def coreMatrix {n k : ℕ} (h : k ≤ n) (data : List (ObservedEdge n)) : Matrix (Fin k) (Fin k) ℝ :=
  (sampleMatrix data).submatrix (Fin.castLE h) (Fin.castLE h)

/-- The sample matrix restricted to the core is Hermitian. -/
theorem coreMatrix_isHermitian {n k : ℕ} (h : k ≤ n) (data : List (ObservedEdge n)) :
    (coreMatrix h data).IsHermitian := (sampleMatrix_isHermitian data).submatrix _

private noncomputable def firstSpectralIndex (k : ℕ) (hk : 0 < k) : Fin k :=
  Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k))) ⟨0, by simpa using hk⟩

/-- Algorithm 2's exact spectral initialization vector for the first `k` vertices. For a
nonempty core take the first vector in a sorted orthonormal eigenbasis of the real symmetric
sample matrix. For an empty core take its unique vector. This is a mathematical choice, not
an executable eigensolver. -/
noncomputable def exactCoreVector {n k : ℕ} (h : k ≤ n) (data : List (ObservedEdge n)) :
    EuclideanSpace ℝ (Fin k) :=
  if hk : 0 < k then (coreMatrix_isHermitian h data).eigenvectorBasis (firstSpectralIndex k hk)
  else 0

/-- On a nonempty core the exact initialization is a unit eigenvector of an eigenvalue at least
as large as every real spectral value of its sample matrix. -/
theorem exactCoreVector_spec {n k : ℕ} (h : k ≤ n) (hk : 0 < k)
    (data : List (ObservedEdge n)) :
    let u := exactCoreVector h data
    ‖u‖ = 1 ∧ ∃ a ∈ spectrum ℝ (coreMatrix h data),
      coreMatrix h data *ᵥ (⇑u) = a • ⇑u ∧
      ∀ b ∈ spectrum ℝ (coreMatrix h data), b ≤ a := by
  let H := coreMatrix_isHermitian h data
  let j := firstSpectralIndex k hk
  change ‖exactCoreVector h data‖ = 1 ∧ ∃ a ∈ spectrum ℝ (coreMatrix h data), _
  simp only [exactCoreVector, dite_eq_left hk]
  refine ⟨H.eigenvectorBasis.norm_eq_one j, H.eigenvalues j,
    H.eigenvalues_mem_spectrum_real j, H.mulVec_eigenvectorBasis j, ?_⟩
  intro b hb
  rw [H.spectrum_real_eq_range_eigenvalues] at hb
  obtain ⟨i, rfl⟩ := hb
  unfold Matrix.IsHermitian.eigenvalues
  apply H.eigenvalues₀_antitone
  simp [j, firstSpectralIndex, Fin.le_def]

/-- Algorithm 2's sign rounding on the first `k` vertices (`uᵢ ≥ 0` gives one); all other
entries start at false and will be overwritten by progressive estimation. -/
noncomputable def exactCoreLabels {n k : ℕ} (h : k ≤ n) (data : List (ObservedEdge n)) :
    Vector Bool n :=
  Vector.ofFn fun i =>
    if hi : i.val < k then decide (0 ≤ exactCoreVector h data ⟨i.val, hi⟩) else false

-- One tick for each list item, in addition to the ticks of its worker.
private def scan {σ α : Type} (f : σ → α → TimeM ℕ σ) : List α → σ → TimeM ℕ σ
  | [], s => pure s
  | a :: as, s => do
    TimeM.tick 1
    let s ← f s a
    scan f as s

private theorem scan_time_le {σ α : Type} (f : σ → α → TimeM ℕ σ)
    (budget : α → ℕ) (hf : ∀ s a, (f s a).time ≤ budget a) (xs : List α) (s : σ) :
    (scan f xs s).time ≤ (xs.map fun a => 1 + budget a).sum := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [scan, TimeM.time_bind, TimeM.time_tick, List.map_cons, List.sum_cons]
    have h := hf s a
    have h' := ih (f s a).ret
    omega

private theorem sum_const_budget {α : Type} (xs : List α) (k : ℕ) :
    (xs.map fun _ => 1 + k).sum = (1 + k) * xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

private def voteBit (b : Bool) : ℤ := if b then 1 else -1

private def translated (s : Bool) (w : ℤ) : ℤ := if s then -w else w

private def voteTotal {n : ℕ} (e : ObservedEdge n) : TimeM ℕ ℤ := do
  TimeM.tick 1
  scan (fun a b => pure (a + voteBit b)) e.rest (voteBit e.first)

private theorem voteTotal_time_le {n : ℕ} (e : ObservedEdge n) :
    (voteTotal e).time ≤ 1 + e.rest.length := by
  simpa [voteTotal, Function.comp_def] using Nat.add_le_add_left
    (scan_time_le (fun (a : ℤ) (b : Bool) => pure (a + voteBit b)) (fun _ => 0)
      (by simp) e.rest (voteBit e.first)) 1

private structure TalliedEdge (n : ℕ) where
  lower : Fin n
  upper : Fin n
  votes : ℤ

private def tally {n : ℕ} : List (ObservedEdge n) → TimeM ℕ (List (TalliedEdge n))
  | [] => pure []
  | e :: es => do
    TimeM.tick 1
    let w ← voteTotal e
    let tail ← tally es
    pure (⟨e.lower, e.upper, w⟩ :: tail)

private theorem tally_time_le {n : ℕ} (es : List (ObservedEdge n)) :
    (tally es).time ≤ es.length + sampleCount es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [tally, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      List.length_cons, sampleCount, List.map_cons, List.sum_cons] at ih ⊢
    have he := voteTotal_time_le e
    omega

private theorem tally_length {n : ℕ} (es : List (ObservedEdge n)) :
    (tally es).ret.length = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [tally, ih]

private abbrev Rows (n : ℕ) := Vector (List (Fin n × ℤ)) n

private def addBackward {n : ℕ} (rows : Rows n) (e : TalliedEdge n) : Rows n :=
  rows.set e.upper.val ((e.lower, e.votes) :: rows.get e.upper)

private def rowSizes {n : ℕ} (rows : Rows n) : ℕ := ∑ i : Fin n, (rows.get i).length

private theorem rowSizes_addBackward {n : ℕ} (rows : Rows n) (e : TalliedEdge n) :
    rowSizes (addBackward rows e) = rowSizes rows + 1 := by
  classical
  unfold rowSizes
  have h (i : Fin n) : ((addBackward rows e).get i).length =
      (rows.get i).length + (if i = e.upper then 1 else 0) := by
    by_cases hi : i = e.upper
    · subst i
      change ((rows.set e.upper.val ((e.lower, e.votes) :: rows.get e.upper))[e.upper.val]).length =
        _
      simp
    · have hval : e.upper.val ≠ i.val := fun hh => hi (Fin.ext hh.symm)
      change ((rows.set e.upper.val ((e.lower, e.votes) :: rows.get e.upper))[i.val]).length = _
      simp [hval, hi, Vector.get]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp

private def backwardRows {n : ℕ} (es : List (TalliedEdge n)) : TimeM ℕ (Rows n) := do
  TimeM.tick n
  scan (fun v e => pure (addBackward v e)) es (Vector.replicate n [])

private theorem backwardRows_time_le {n : ℕ} (es : List (TalliedEdge n)) :
    (backwardRows es).time ≤ n + es.length := by
  simpa [backwardRows, Function.comp_def] using Nat.add_le_add_left
    (scan_time_le (fun (v : Rows n) e => pure (addBackward v e)) (fun _ => 0)
      (by simp) es (Vector.replicate n [])) n

private theorem rowSizes_scan {n : ℕ} (es : List (TalliedEdge n)) (v : Rows n) :
    rowSizes (scan (fun (v : Rows n) e => pure (addBackward v e)) es v).ret =
      rowSizes v + es.length := by
  induction es generalizing v with
  | nil => simp [scan]
  | cons e es ih =>
    simp only [scan, TimeM.ret_bind, TimeM.ret_pure, ih, List.length_cons, rowSizes_addBackward]
    omega

private theorem rowSizes_backwardRows {n : ℕ} (es : List (TalliedEdge n)) :
    rowSizes (backwardRows es).ret = es.length := by
  change rowSizes (scan (fun (v : Rows n) e => pure (addBackward v e)) es
    (Vector.replicate n [])).ret = es.length
  rw [rowSizes_scan]
  simp [rowSizes, Vector.get]

private def progressiveScan {n : ℕ} (k : ℕ) (rows : Rows n) (initial : Vector Bool n) :
    TimeM ℕ (Vector Bool n) :=
  scan (fun labels i => do
    if i.val < k then pure labels else
      let votes ← scan (fun a (j, w) => pure (a + translated (labels.get j) w)) (rows.get i) 0
      pure (labels.set i.val (decide (0 < votes)))) (List.finRange n) initial

private theorem progressiveScan_time_le {n : ℕ} (k : ℕ) (rows : Rows n) (initial : Vector Bool n) :
    (progressiveScan k rows initial).time ≤ n + rowSizes rows := by
  have h := scan_time_le (budget := fun i : Fin n => (rows.get i).length) (xs := List.finRange n)
    (s := initial) (f := fun labels i => do
      if i.val < k then pure labels else
        let votes ← scan (fun a (j, w) => pure (a + translated (labels.get j) w)) (rows.get i) 0
        pure (labels.set i.val (decide (0 < votes)))) (by
          intro labels i
          split
          · simp
          · simpa [Function.comp_def] using scan_time_le
              (fun (a : ℤ) ((j, w) : Fin n × ℤ) => pure (a + translated (labels.get j) w))
              (fun _ => 0) (by simp) (rows.get i) 0)
  simpa [progressiveScan, rowSizes, List.finRange, List.map_ofFn, List.sum_ofFn,
    Finset.sum_add_distrib] using h

private def refineScan {n : ℕ} (es : List (TalliedEdge n)) (old : Vector Bool n) :
    TimeM ℕ (Vector Bool n) := do
  TimeM.tick n
  let votes ← scan (fun v e => do
    TimeM.tick 2
    let a := v.get e.lower + translated (old.get e.upper) e.votes
    let b := v.get e.upper + translated (old.get e.lower) e.votes
    pure ((v.set e.lower.val a).set e.upper.val b)) es (Vector.replicate n 0)
  TimeM.tick n
  pure (votes.map fun a => decide (0 < a))

private theorem refineScan_time_le {n : ℕ} (es : List (TalliedEdge n)) (old : Vector Bool n) :
    (refineScan es old).time ≤ 2 * n + 3 * es.length := by
  have h := scan_time_le (budget := fun _ => 2) (xs := es) (s := Vector.replicate n (0 : ℤ))
    (f := fun v e => do
      TimeM.tick 2
      let a := v.get e.lower + translated (old.get e.upper) e.votes
      let b := v.get e.upper + translated (old.get e.lower) e.votes
      pure ((v.set e.lower.val a).set e.upper.val b)) (by simp)
  rw [sum_const_budget] at h
  dsimp only at h
  simp only [refineScan, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  omega

private def rounds {σ : Type} (step : σ → TimeM ℕ σ) : ℕ → σ → TimeM ℕ σ
  | 0, s => pure s
  | t + 1, s => do
    let s ← step s
    rounds step t s

private theorem rounds_time_le {σ : Type} (step : σ → TimeM ℕ σ) (B : ℕ)
    (hstep : ∀ s, (step s).time ≤ B) (t : ℕ) (s : σ) : (rounds step t s).time ≤ t * B := by
  induction t generalizing s with
  | zero => simp [rounds]
  | succ t ih =>
    simp only [rounds, TimeM.time_bind, Nat.succ_mul]
    have h := hstep s
    have h' := ih (step s).ret
    omega

/-- Stages 2–3 of Algorithm 1 on sparse parity observations. Tally the samples, index edges
by their larger endpoint for the progressive pass, and then perform `t` synchronous majority
passes. Core labels are the first `k` entries of `initial`; other entries are discarded by
the forward pass. A tie or empty neighborhood votes false. Ticks count sample reads, bucket
and edge visits, vertex steps, tally updates and vector initialization/rounding in units of
vector length. This is an operation count, not an integer bit-cost or allocation model. -/
def voteStages {n : ℕ} (k t : ℕ) (data : List (ObservedEdge n)) (initial : Vector Bool n) :
    TimeM ℕ (Vector Bool n) := do
  let es ← tally data
  let rows ← backwardRows es
  let expanded ← progressiveScan k rows initial
  rounds (refineScan es) t expanded

private theorem length_le_sampleCount {n : ℕ} (data : List (ObservedEdge n)) :
    data.length ≤ sampleCount data := by
  induction data with
  | nil => rfl
  | cons e es ih =>
    simp only [sampleCount, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- For `M` realized samples, the sparse progressive pass and `t` refinement passes together,
including tallies and bucket construction, use at most `2n + 4M + t(2n + 3M)` charged work units.
All samples are counted, including duplicate votes on an edge. No spectral computation is
included in this bound. -/
theorem voteStages_time_le {n : ℕ} (k t : ℕ) (data : List (ObservedEdge n))
    (initial : Vector Bool n) :
    (voteStages k t data initial).time ≤ 2 * n + 4 * sampleCount data +
      t * (2 * n + 3 * sampleCount data) := by
  let es := (tally data).ret
  let rows := (backwardRows es).ret
  have he := tally_length data
  have hM := length_le_sampleCount data
  have ht := tally_time_le data
  have hb := backwardRows_time_le es
  have hs := progressiveScan_time_le k rows initial
  have hr := rowSizes_backwardRows es
  have hE : es.length ≤ sampleCount data := he.trans_le hM
  have hf := rounds_time_le (refineScan es) (2 * n + 3 * sampleCount data)
    (fun s => (refineScan_time_le es s).trans (by omega)) t (progressiveScan k rows initial).ret
  change (tally data).time + ((backwardRows es).time +
    ((progressiveScan k rows initial).time + (rounds (refineScan es) t
      (progressiveScan k rows initial).ret).time)) ≤ _
  change rowSizes rows = es.length at hr
  change es.length = data.length at he
  omega

/-- Algorithm 1 with the exact spectral initialization. Its return value runs the progressive
and synchronous voting rules after exact sign rounding. This estimator is noncomputable;
`voteStages_time_le` applies only to its voting part with the starting labels supplied. -/
noncomputable def exactEstimate {n k : ℕ} (h : k ≤ n) (t : ℕ) (data : List (ObservedEdge n)) :
    Fin n → Bool := (voteStages k t data (exactCoreLabels h data)).ret.get

/-- One sparse multiplication by the first-sample matrix restricted to the first `k`
coordinates, stored in a full length-`n` buffer with zeros off the core. Each edge record is
visited once. Only records with both endpoints in the core contribute, and each contributes
two signed additions. The cost includes the length-`n` zero initialization. -/
def powerPass {n : ℕ} (k : ℕ) (data : List (ObservedEdge n)) (x : Vector ℤ n) :
    TimeM ℕ (Vector ℤ n) := do
  TimeM.tick n
  scan (fun v e => do
    if e.upper.val < k then
      TimeM.tick 2
      let a := v.get e.lower + e.firstWeight * x.get e.upper
      let b := v.get e.upper + e.firstWeight * x.get e.lower
      pure ((v.set e.lower.val a).set e.upper.val b)
    else pure v) data (Vector.replicate n 0)

private theorem powerPass_time_le {n : ℕ} (k : ℕ) (data : List (ObservedEdge n)) (x : Vector ℤ n) :
    (powerPass k data x).time ≤ n + 3 * data.length := by
  have hp := scan_time_le (budget := fun _ => 2) (xs := data) (s := Vector.replicate n (0 : ℤ))
    (f := fun v e => do
      if e.upper.val < k then
        TimeM.tick 2
        let a := v.get e.lower + e.firstWeight * x.get e.upper
        let b := v.get e.upper + e.firstWeight * x.get e.lower
        pure ((v.set e.lower.val a).set e.upper.val b)
      else pure v) (by intro v e; split <;> simp)
  rw [sum_const_budget] at hp
  simpa [powerPass] using Nat.add_le_add_left hp n

/-- Executable sparse power passes followed by sign rounding and the two voting stages. The
number `p` of power passes and integer seed are explicit inputs, independent of any ground
truth in the algorithm. Zero stays zero through a power pass; sign rounding maps zero to
true. No successful recovery or eigensolver convergence is asserted for this worker. -/
def powerEstimate {n : ℕ} (k p t : ℕ) (data : List (ObservedEdge n)) (seed : Vector ℤ n) :
    TimeM ℕ (Vector Bool n) := do
  let x ← rounds (powerPass k data) p seed
  TimeM.tick n
  voteStages k t data (x.map fun a => decide (0 ≤ a))

/-- The executable finite-pass worker uses at most `p(n + 3E) + n + 2n + 4M + t(2n + 3M)`
charged units on `E` nonempty edge records with `M` realized samples. In particular the
measured work is linear in `n + M` times the number of prescribed passes plus one. This bound
does not choose a power seed or number of passes for statistical recovery. -/
theorem powerEstimate_time_le {n : ℕ} (k p t : ℕ) (data : List (ObservedEdge n))
    (seed : Vector ℤ n) :
    (powerEstimate k p t data seed).time ≤ p * (n + 3 * data.length) + n +
      (2 * n + 4 * sampleCount data + t * (2 * n + 3 * sampleCount data)) := by
  have hp := rounds_time_le (powerPass k data) (n + 3 * data.length)
    (powerPass_time_le k data) p seed
  have hv := voteStages_time_le k t data
    ((rounds (powerPass k data) p seed).ret.map fun a => decide (0 ≤ a))
  simp only [powerEstimate, TimeM.time_bind, TimeM.time_tick]
  omega

end Cslib.Algorithms.Lean.SpectralExpanding
