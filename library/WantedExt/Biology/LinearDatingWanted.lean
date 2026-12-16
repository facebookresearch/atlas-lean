/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.LeastSquaresDating
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.LinearDatingWanted

open Finset Domains.Biology.Phylogenetics.LeastSquaresDating

/-- Index `i - 1` is valid for `Fin (n - 1)` when `1 ≤ i < n`. -/
theorem dateIdx_lt {n i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) : i - 1 < n - 1 := by
  omega

/-- The **weighted least-squares dating criterion with explicit weights**. Let `n` be a natural
number, and let a rooted tree have its nodes numbered `1, …, 2*n-1`, with internal nodes
`1, …, n-1`, tips `n, …, 2*n-1` and parent `a i` of node `i ≥ 2`. For real branch lengths `b`,
real tip dates `tip`, a real weight function `w`, a real rate `ω` and real internal dates `t`
(with the date of node `i` at index `i - 1`), the criterion is
`∑ i ∈ Icc 2 (2*n-1), w i * (b i - ω * (date i - date (a i))) ^ 2`,
where `date i` is the internal date for `1 ≤ i < n` and `tip i` otherwise.
For `n ≤ 1` the sum is empty and the criterion is `0`.

The prerequisite's `wlsDatingCriterion` is the instance with
`w i = ((b i + c / s) / s)⁻¹` (see `weightedDatingCriterion_eq_wlsDatingCriterion`).

Source: T.-H. To, M. Jung, S. Lycett and O. Gascuel, Systematic Biology 65 (2016) 82–97,
Eq. (2). -/
noncomputable def weightedDatingCriterion (n : ℕ) (w : ℕ → ℝ) (a : ℕ → ℕ) (b tip : ℕ → ℝ)
    (ω : ℝ) (t : Fin (n - 1) → ℝ) : ℝ :=
  let date : ℕ → ℝ := fun i => if h : 1 ≤ i ∧ i < n then t ⟨i - 1, dateIdx_lt h.1 h.2⟩ else tip i
  ∑ i ∈ Icc 2 (2 * n - 1), w i * (b i - ω * (date i - date (a i))) ^ 2

/-- `wlsDatingCriterion` is `weightedDatingCriterion` with the smoothed inverse-variance
weights `w i = ((b i + c / s) / s)⁻¹`, by definition. -/
theorem weightedDatingCriterion_eq_wlsDatingCriterion (n s : ℕ) (c : ℝ) (a : ℕ → ℕ)
    (b tip : ℕ → ℝ) (ω : ℝ) (t : Fin (n - 1) → ℝ) :
    weightedDatingCriterion n (fun i => ((b i + c / s) / s)⁻¹) a b tip ω t =
      wlsDatingCriterion n s c a b tip ω t :=
  rfl

def internalOrder (n : ℕ) : List ℕ :=
  (List.range (n - 1)).map (fun i => i + 1)

def branchOrder (n : ℕ) : List ℕ :=
  (List.range (2 * n - 2)).map (fun i => i + 2)

def internalDates (n : ℕ) (t : ℕ → ℝ) : Fin (n - 1) → ℝ :=
  fun i => t (i.val + 1)

structure AffineDate where
  x : ℝ
  y : ℝ
  z : ℝ

noncomputable def upwardStep (w b : ℕ → ℝ) (left right : ℕ → ℕ)
    (state : (ℕ → AffineDate) × ℕ) (i : ℕ) : (ℕ → AffineDate) × ℕ :=
  let l := left i
  let r := right i
  let p := if i = 1 then 0 else w i
  let k := w l * (1 - (state.1 l).x) + w r * (1 - (state.1 r).x) + p
  let value : AffineDate :=
    { x := p / k
      y := (w l * (state.1 l).y + w r * (state.1 r).y) / k
      z := (w l * ((state.1 l).z - b l) +
        w r * ((state.1 r).z - b r) + p * b i) / k }
  (Function.update state.1 i value, state.2 + 19)

noncomputable def downwardStep (a : ℕ → ℕ) (affine : ℕ → AffineDate)
    (state : (ℕ → ℝ × ℝ) × ℕ) (i : ℕ) : (ℕ → ℝ × ℝ) × ℕ :=
  let value := if i = 1 then ((affine i).y, (affine i).z) else
    ((affine i).x * (state.1 (a i)).1 + (affine i).y,
      (affine i).x * (state.1 (a i)).2 + (affine i).z)
  (Function.update state.1 i value, state.2 + if i = 1 then 0 else 4)

structure DatingCoefficients where
  weight : ℕ → ℝ
  affine : ℕ → AffineDate
  u : ℕ → ℝ
  v : ℕ → ℝ
  cost : ℕ

noncomputable def datingCoefficients (n : ℕ) (w : ℕ → ℝ) (a left right : ℕ → ℕ)
    (b tip : ℕ → ℝ) : DatingCoefficients :=
  let upward := (internalOrder n).reverse.foldl (upwardStep w b left right)
    (fun i => ({ x := 0, y := tip i, z := 0 } : AffineDate), 0)
  let downward := (internalOrder n).foldl (downwardStep a upward.1)
    (fun i => (tip i, 0), 0)
  { weight := w
    affine := upward.1
    u := fun i => (downward.1 i).1
    v := fun i => (downward.1 i).2
    cost := upward.2 + downward.2 }

noncomputable def datesAt (n : ℕ) (coeff : DatingCoefficients) (ω : ℝ) :
    Fin (n - 1) → ℝ :=
  fun i => coeff.u (i.val + 1) + coeff.v (i.val + 1) / ω

structure DatingProfile where
  D : ℝ
  N : ℝ
  E : ℝ
  cost : ℕ

noncomputable def profileStep (a : ℕ → ℕ) (b : ℕ → ℝ) (coeff : DatingCoefficients)
    (state : DatingProfile) (i : ℕ) : DatingProfile :=
  let du := coeff.u i - coeff.u (a i)
  let dv := coeff.v i - coeff.v (a i)
  let residual := b i - dv
  let weighted := coeff.weight i * du
  { D := state.D + weighted * du
    N := state.N + weighted * residual
    E := state.E + coeff.weight i * residual * residual
    cost := state.cost + 11 }

noncomputable def datingProfile (n : ℕ) (a : ℕ → ℕ) (b : ℕ → ℝ)
    (coeff : DatingCoefficients) : DatingProfile :=
  (branchOrder n).foldl (profileStep a b coeff) { D := 0, N := 0, E := 0, cost := 0 }

structure DatingResult where
  coeff : DatingCoefficients
  profile : DatingProfile
  unconstrainedRate : ℝ
  rate : ℝ
  dates : ℕ → ℝ
  cost : ℕ

noncomputable def linearDating (n : ℕ) (w : ℕ → ℝ) (a left right : ℕ → ℕ)
    (b tip : ℕ → ℝ) (ωmin : ℝ) : DatingResult :=
  let coeff := datingCoefficients n w a left right b tip
  let profile := datingProfile n a b coeff
  let ω₀ := profile.N / profile.D
  let rate := max ω₀ ωmin
  let dates := (internalOrder n).foldl
    (fun (state : (ℕ → ℝ) × ℕ) i =>
      (Function.update state.1 i (coeff.u i + coeff.v i / rate), state.2 + 2))
    (tip, 0)
  { coeff := coeff
    profile := profile
    unconstrainedRate := ω₀
    rate := rate
    dates := dates.1
    cost := coeff.cost + profile.cost + 2 + dates.2 }

/-- **Linear-time solution of the unconstrained dating problem.**
For a rooted binary tree with at least two tips, arbitrary positive branch weights and a strictly
positive rate floor `ωmin`, `linearDating` computes the weighted least-squares dates by upward
elimination and downward substitution. Nodes are numbered with root `1`, internal nodes
`1,…,n-1`, tips `n,…,2*n-1`, and parents preceding their children. The criterion is
`weightedDatingCriterion` with the given weights; the prerequisite's `wlsDatingCriterion` is the
instance with weights `((b i + c / s) / s)⁻¹`, whose positivity is guaranteed by `s ≥ 1`, `c > 0`
and nonnegative branch lengths, while the general statement needs only positive weights.

At every positive fixed rate the unique minimizing dates satisfy the weighted-neighbour
stationarity equations, and equal `u + v / ω`. The two traversals produce the parent-affine
coefficients, with a separate root equation and `u = tip`, `v = 0` at tips. The profile is
`D * ω^2 - 2 * N * ω + E`. If two tip dates differ, `D > 0`, its unconstrained minimizer is
`N / D`, the unique floor-constrained optimum has rate `max (N / D) ωmin`, and a positive-rate
minimizer without a floor exists exactly when `N / D > 0`. For contemporaneous tips, all `u`
equal the tip date, `D = 0`, and criterion values can be matched at any positive rate.

The counter charges each real addition, subtraction, multiplication, division, inversion and
maximum once; assignments, indexing, natural-number control and list operations are free.
It charges nineteen operations per upward step, four per nonroot downward step, eleven per
profile branch, two for the rate and two per returned internal date. Thus the concrete solver
uses at most `60 * n` charged operations. This is an arithmetic-operation bound with
random-access state, not a bit-complexity bound.

Source: T.-H. To, M. Jung, S. Lycett and O. Gascuel, "Fast dating using least-squares criteria
and algorithms", Systematic Biology 65(1) (2016), 82–97, "Linear Dating (LD) Algorithm,
Without Constraints", equations (5)–(7), https://doi.org/10.1093/sysbio/syv068. -/
public theorem_wanted linearDating_correct (n : ℕ) (w : ℕ → ℝ) (a left right : ℕ → ℕ)
    (b tip : ℕ → ℝ) (ωmin : ℝ) (hn : 2 ≤ n)
    (hw : ∀ i ∈ Icc 2 (2 * n - 1), 0 < w i)
    (hparent : ∀ i ∈ Icc 2 (2 * n - 1), a i ∈ Icc 1 (n - 1) ∧ a i < i)
    (hchildren : ∀ i ∈ Icc 1 (n - 1),
      left i ∈ Icc 2 (2 * n - 1) ∧ right i ∈ Icc 2 (2 * n - 1) ∧ left i ≠ right i ∧
        ∀ j ∈ Icc 2 (2 * n - 1), a j = i ↔ j = left i ∨ j = right i)
    (hfloor : 0 < ωmin) :
    let result := linearDating n w a left right b tip ωmin
    let coeff := result.coeff
    let profile := result.profile
    let φ := weightedDatingCriterion n w a b tip
    (∀ i ∈ Icc 2 (2 * n - 1),
      coeff.weight i = w i ∧ 0 < coeff.weight i) ∧
    (∀ i ∈ Icc n (2 * n - 1), coeff.u i = tip i ∧ coeff.v i = 0) ∧
    (∀ ω : ℝ, 0 < ω → ∀ t : ℕ → ℝ,
      (∀ j ∈ Icc n (2 * n - 1), t j = tip j) → ∀ i ∈ Icc 1 (n - 1),
      (deriv (fun x => φ ω (internalDates n (Function.update t i x))) (t i) = 0 ↔
        t i =
          (coeff.weight (left i) * (t (left i) - b (left i) / ω) +
            coeff.weight (right i) * (t (right i) - b (right i) / ω) +
            (if i = 1 then 0 else coeff.weight i * (t (a i) + b i / ω))) /
          (coeff.weight (left i) + coeff.weight (right i) +
            (if i = 1 then 0 else coeff.weight i)))) ∧
    (∀ ω : ℝ, 0 < ω →
      (∀ t : Fin (n - 1) → ℝ,
        IsMinOn (φ ω) Set.univ t ↔ t = datesAt n coeff ω) ∧
      (coeff.u 1 + coeff.v 1 / ω = (coeff.affine 1).y + (coeff.affine 1).z / ω) ∧
      (∀ i ∈ Icc 2 (n - 1),
        coeff.u i + coeff.v i / ω =
          (coeff.affine i).x * (coeff.u (a i) + coeff.v (a i) / ω) +
            (coeff.affine i).y + (coeff.affine i).z / ω)) ∧
    (profile.D = ∑ i ∈ Icc 2 (2 * n - 1),
      coeff.weight i * (coeff.u i - coeff.u (a i)) ^ 2) ∧
    (profile.N = ∑ i ∈ Icc 2 (2 * n - 1),
      coeff.weight i * (coeff.u i - coeff.u (a i)) *
        (b i - coeff.v i + coeff.v (a i))) ∧
    (profile.E = ∑ i ∈ Icc 2 (2 * n - 1),
      coeff.weight i * (b i - coeff.v i + coeff.v (a i)) ^ 2) ∧
    (∀ ω : ℝ, 0 < ω →
      φ ω (datesAt n coeff ω) = ∑ i ∈ Icc 2 (2 * n - 1),
        coeff.weight i * (b i - (coeff.v i - coeff.v (a i)) -
          ω * (coeff.u i - coeff.u (a i))) ^ 2) ∧
    (∀ ω : ℝ, 0 < ω → φ ω (datesAt n coeff ω) =
      profile.D * ω ^ 2 - 2 * profile.N * ω + profile.E) ∧
    (result.cost = 19 * (n - 1) + 4 * (n - 2) +
      11 * (2 * n - 2) + 2 + 2 * (n - 1) ∧ result.cost ≤ 60 * n) ∧
    ((∃ i ∈ Icc n (2 * n - 1), ∃ j ∈ Icc n (2 * n - 1), tip i ≠ tip j) →
      0 < profile.D ∧
      IsMinOn (fun ω : ℝ => profile.D * ω ^ 2 - 2 * profile.N * ω + profile.E)
        Set.univ result.unconstrainedRate ∧
      (∀ p : ℝ × (Fin (n - 1) → ℝ),
        (ωmin ≤ p.1 ∧ IsMinOn (fun q => φ q.1 q.2) {q | ωmin ≤ q.1} p) ↔
          p = (result.rate, internalDates n result.dates)) ∧
      ((∃ p : ℝ × (Fin (n - 1) → ℝ),
        0 < p.1 ∧ IsMinOn (fun q => φ q.1 q.2) {q | 0 < q.1} p) ↔
          0 < result.unconstrainedRate) ∧
      (0 < result.unconstrainedRate → ∀ p : ℝ × (Fin (n - 1) → ℝ),
        (0 < p.1 ∧ IsMinOn (fun q => φ q.1 q.2) {q | 0 < q.1} p) ↔
          p = (result.unconstrainedRate, datesAt n coeff result.unconstrainedRate))) ∧
    (∀ τ : ℝ, (∀ i ∈ Icc n (2 * n - 1), tip i = τ) →
      (∀ i ∈ Icc 1 (2 * n - 1), coeff.u i = τ) ∧ profile.D = 0 ∧
      (∀ ω ω' : ℝ, 0 < ω → 0 < ω' → ∀ t : Fin (n - 1) → ℝ,
        ∃ t' : Fin (n - 1) → ℝ, φ ω t = φ ω' t'))

end WantedExt.Biology.LinearDatingWanted
