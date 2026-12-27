/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import MathlibExt.Probability.FiniteProductMarginal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Fluxomers and their balance equations

A reaction carries labels on two ordered fragments. A zero-atom boundary fragment has its
only labeling with probability one, so it represents the absent second substrate of a unary
reaction. Boundary inputs can also carry a prescribed tracer mixture. Tracked pools are the
substrate pools whose fractions are to be recovered; products outside this set need no row.

The matrices sum rates by reaction or transported labeling. Pool accounting is linear in the
labeled rates. The closed equation for a reaction drawing from two pools is **not** linear:
its two incoming labeling sums are multiplied. The equivalence below eliminates the full pool
fractions at strictly positive outflow, without dividing by any individual reaction rate.

Sources: O. Srour, J. D. Young and Y. C. Eldar, “Fluxomers: a new approach for ¹³C metabolic
flux analysis”, BMC Systems Biology 5 (2011), 129, doi:10.1186/1752-0509-5-129, Methods,
Definition 1 and equations (1)–(10).
-/

@[expose] public section

namespace Fluxomer

noncomputable section

/-- A labeling of `n` ordered atoms is a function from their positions to the two isotope states;
`true` denotes a labeled atom. At width zero there is exactly one labeling.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Definition 1. -/
abbrev Label (n : ℕ) := Fin n → Bool

/-- A substrate role on `k` atoms either reads distinct positions of a tracked pool, whose atom
counts are `n`, or has a prescribed nonnegative, normalized boundary labeling distribution.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Definition 1, Eqs. (1)–(2). -/
inductive Source {P : Type*} (n : P → ℕ) (k : ℕ) where
  /-- The atoms read from pool `p` are selected in order by the injection `site`.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Definition 1. -/
  | pool (p : P) (site : Fin k ↪ Fin (n p))
  /-- Supplied tracer with prescribed probabilities on the `k`-atom labelings. For `k = 0`
  the unique labeling has weight one and this role can be omitted from a product.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Methods, Fig. 3. -/
  | boundary (mixture : Convexity.StdSimplex ℝ (Label k))

/-- The tracked substrate pool of a role, or `none` for a supplied boundary fragment.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eq. (9). -/
def Source.origin {P : Type*} {n : P → ℕ} {k : ℕ} : Source n k → Option P
  | .pool p _ => some p
  | .boundary _ => none

/-- For real pool weights `a`, sum over the full labelings agreeing on the selected atoms;
for a boundary role, use its prescribed mixture. Unobserved positions are wildcards.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Definition 1 and Eq. (2). -/
def Source.fraction {P : Type*} {n : P → ℕ} {k : ℕ}
    (a : ∀ p, Label (n p) → ℝ) : Source n k → Label k → ℝ
  | .pool p site => FunOnFinite.map (fun v : Label (n p) => v ∘ site) (a p)
  | .boundary w => w.weights

/-- If every tracked pool has total weight one, the fractions of any role, including a
zero-atom role or a boundary mixture, sum to one over its labelings.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eqs. (1)–(2); derived here. -/
theorem Source.sum_fraction {P : Type*} {n : P → ℕ} {k : ℕ}
    (a : ∀ p, Label (n p) → ℝ) (ha : ∀ p, ∑ v, a p v = 1)
    (s : Source n k) : ∑ t, s.fraction a t = 1 := by
  classical
  cases s with
  | pool p site =>
    simpa only [fraction, FunOnFinite.map_apply_apply, Finset.sum_fiberwise] using ha p
  | boundary w => exact w.total_of_fintype

/-- A network specifies two substrate fragments per reaction and a partial atom transition for
its product in each tracked pool. Two tracked substrate roles must be distinct pools. Product
atom maps within one reaction are injective and have disjoint images for distinct tracked pools.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Definition 1, Fig. 3,
Eqs. (6)–(10). -/
structure Network (I P : Type*) (n : P → ℕ) where
  /-- Number of atoms read from the first substrate role of each reaction.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Definition 1. -/
  leftSize : I → ℕ
  /-- Number of atoms read from the second role (zero for an omitted role).
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Definition 1. -/
  rightSize : I → ℕ
  /-- First role: its pool and selected positions, or its boundary mixture.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eqs. (5)–(7). -/
  left : (i : I) → Source n (leftSize i)
  /-- Second role: its pool and selected positions, or its boundary mixture.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eqs. (5)–(7). -/
  right : (i : I) → Source n (rightSize i)
  /-- No tracked pool is counted twice among the source pools of a reaction.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eq. (9), exit indicators. -/
  distinct : ∀ i p, (left i).origin = some p → (right i).origin ≠ some p
  /-- If reaction `i` produces pool `p`, each atom position in `p` comes from a distinct
  position in the ordered substrate fragments; `none` means it does not produce `p`.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Definition 1 and Eq. (7). -/
  transition : (i : I) → (p : P) → Option (Fin (n p) ↪ (Fin (leftSize i) ⊕ Fin (rightSize i)))
  /-- For one reaction and two distinct tracked products with atom maps `f` and `g`, their
  images in the substrate positions are disjoint. Untracked products may use other atoms;
  the tracked products need not exhaust either substrate fragment.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Definition 1 and Fig. 3. -/
  transition_disjoint : ∀ i {p q} (_ : p ≠ q) {f g},
    transition i p = some f → transition i q = some g → Disjoint (Set.range f) (Set.range g)

namespace Network

/-- One fluxomer coordinate: a reaction together with a binary pattern on each of its two
ordered fragments. The pair is the labeling of their concatenation.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Definition 1. -/
abbrev Entry {I P : Type*} {n : P → ℕ} (N : Network I P n)
    := (i : I) × (Label (N.leftSize i) × Label (N.rightSize i))

open MathlibExt.Probability.FiniteProductMarginal in
/-- The rate at a partially specified pattern of reaction `i`: retain the ordered atom
positions in `l` and `r`, sum the exact rates `x` over both binary values at every other
position, and evaluate at the retained bits of `s` and `t`. No steady state is needed.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Definition 1, Eq. (1). -/
def wildcardRate {I P : Type*} {n : P → ℕ} (N : Network I P n) (x : N.Entry → ℝ) (i : I)
    (l : Finset (Fin (N.leftSize i))) (r : Finset (Fin (N.rightSize i)))
    (s : Label (N.leftSize i)) (t : Label (N.rightSize i)) : ℝ :=
  marginalAt l (fun a => marginalAt r (fun b => x ⟨i, a, b⟩) t) s

/-- Retaining every atom of both roles gives the exact fluxomer rather than a proper sum.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Definition 1. -/
theorem wildcardRate_full {I P : Type*} {n : P → ℕ} (N : Network I P n) (x : N.Entry → ℝ) (i : I)
    (s : Label (N.leftSize i)) (t : Label (N.rightSize i)) :
    N.wildcardRate x i Finset.univ Finset.univ s t = x ⟨i, s, t⟩ := by
  simp only [wildcardRate, MathlibExt.Probability.FiniteProductMarginal.marginalAt_univ]

/-- The reaction's rate times its labeling fraction. Fractional sampling within each role
expresses no isotope discrimination; multiplying the two fractions expresses independent draws.
`u` and the pool weights `a` are real; their rate and probability interpretation respectively
uses nonnegative fluxes and nonnegative normalized pool weights.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Definition 1, Eqs. (2),(5). -/
def fluxomer {I P : Type*} {n : P → ℕ} (N : Network I P n)
    (u : I → ℝ) (a : ∀ p, Label (n p) → ℝ) (e : N.Entry) : ℝ :=
  u e.1 * (N.left e.1).fraction a e.2.1 * (N.right e.1).fraction a e.2.2

/-- The 0–1 matrix `U` selects exactly the fluxomer columns belonging to each reaction.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eq. (1), `u = Ux`. -/
def fluxMatrix {I P : Type*} {n : P → ℕ} (N : Network I P n) : Matrix I N.Entry ℝ := by
  classical
  exact fun i e => if e.1 = i then 1 else 0

/-- Transport the labels in `e` along the product atom transition to pool `p`; return `none`
if the reaction has no such product.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Definition 1 and Eq. (7). -/
def productLabel {I P : Type*} {n : P → ℕ} (N : Network I P n)
    (p : P) (e : N.Entry) : Option (Label (n p)) :=
  (N.transition e.1 p).map fun site => (Sum.elim e.2.1 e.2.2) ∘ site

/-- The 0–1 incoming matrix for an observation `read` on the full binary pattern of pool `p`.
A column contributes to row `t` exactly when it produces `p` and its transported label reads as
`t`. Thus all other atom positions are summed out when the matrix acts on a rate vector.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eqs. (3)–(7). -/
def incomingMatrix {I P : Type*} {n : P → ℕ} (N : Network I P n)
    {T : Type*} (p : P) (read : Label (n p) → T) : Matrix T N.Entry ℝ := by
  classical
  exact fun t e => if (N.productLabel p e).map read = some t then 1 else 0

/-- The outflux of a tracked pool is the sum of the rates of its outgoing reactions, each
counted once. The reaction set is finite; a boundary role draws on no tracked pool.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eqs. (8)–(10). -/
def outflow {I P : Type*} {n : P → ℕ} [Fintype I] (N : Network I P n) (u : I → ℝ) (p : P) : ℝ := by
  classical
  exact ∑ i with (N.left i).origin = some p ∨ (N.right i).origin = some p, u i

/-- Summing out the right pattern recovers the rate times the left
fragment fraction, if every pool has total weight one. The right role may be a boundary input.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eqs. (1)–(2),(5). -/
theorem sum_fluxomer_right {I P : Type*} {n : P → ℕ} (N : Network I P n)
    (u : I → ℝ) (a : ∀ p, Label (n p) → ℝ) (ha : ∀ p, ∑ v, a p v = 1)
    (i : I) (s : Label (N.leftSize i)) :
    (∑ t, N.fluxomer u a ⟨i, s, t⟩) = u i * (N.left i).fraction a s := by
  simp only [fluxomer, ← Finset.mul_sum, Source.sum_fraction a ha, mul_one]

/-- Summing out the left pattern recovers the rate times the right fragment fraction if all
pools have total weight one, also for zero reaction rate.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eqs. (1)–(2),(5). -/
theorem sum_fluxomer_left {I P : Type*} {n : P → ℕ} (N : Network I P n)
    (u : I → ℝ) (a : ∀ p, Label (n p) → ℝ) (ha : ∀ p, ∑ v, a p v = 1)
    (i : I) (t : Label (N.rightSize i)) :
    (∑ s, N.fluxomer u a ⟨i, s, t⟩) = u i * (N.right i).fraction a t := by
  simp only [fluxomer, ← Finset.sum_mul, ← Finset.mul_sum, Source.sum_fraction a ha, mul_one]

/-- For a finite reaction set, `Ux` sums every exact labeling of that reaction once, irrespective
of isotope independence or steady state.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eq. (1). -/
theorem fluxMatrix_mulVec {I P : Type*} {n : P → ℕ} [Fintype I] (N : Network I P n)
    (x : N.Entry → ℝ) (i : I) :
    N.fluxMatrix.mulVec x i = ∑ s, ∑ t, x ⟨i, s, t⟩ := by
  classical
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp [fluxMatrix, Fintype.sum_prod_type]
  · intro j _ hji
    simp [fluxMatrix, hji]
  · simp

/-- In a finite reaction set, leaving every substrate atom unspecified recovers the reaction's
component of `U x`, for arbitrary rates and either choice of reference labels.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eq. (1). -/
theorem wildcardRate_empty {I P : Type*} {n : P → ℕ} [Fintype I] (N : Network I P n)
    (x : N.Entry → ℝ) (i : I)
    (s : Label (N.leftSize i)) (t : Label (N.rightSize i)) :
    N.wildcardRate x i ∅ ∅ s t = N.fluxMatrix.mulVec x i := by
  simp only [wildcardRate, MathlibExt.Probability.FiniteProductMarginal.marginalAt_empty,
    fluxMatrix_mulVec]

/-- For a finite reaction set and normalized pool weights, the total fluxomer rate is the
original reaction flux, `U x = u`, including on reactions whose rate is zero.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eq. (1). -/
theorem fluxMatrix_fluxomer {I P : Type*} {n : P → ℕ} [Fintype I] (N : Network I P n)
    (u : I → ℝ) (a : ∀ p, Label (n p) → ℝ) (ha : ∀ p, ∑ v, a p v = 1) :
    N.fluxMatrix.mulVec (N.fluxomer u a) = u := by
  funext i
  simp only [fluxMatrix_mulVec, N.sum_fluxomer_right u a ha, ← Finset.mul_sum,
    Source.sum_fraction a ha, mul_one]

/-- The incoming rate for any finite-width pool observation is the sum of the exact-pattern
incoming rates over its fiber. Only a finite reaction set is required; no steady state or sign
condition is needed for this linear identity.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eqs. (3),(7); derived here. -/
theorem sum_incoming_fiber {I P : Type*} {n : P → ℕ} [Fintype I] (N : Network I P n)
    {T : Type*} [DecidableEq T] (p : P) (read : Label (n p) → T)
    (x : N.Entry → ℝ) (t : T) :
    (∑ v with read v = t, (N.incomingMatrix p id).mulVec x v) =
      (N.incomingMatrix p read).mulVec x t := by
  classical
  simp only [Matrix.mulVec, dotProduct, incomingMatrix]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  cases he : N.productLabel p e with
  | none => simp
  | some v => simp [ite_mul, eq_comm]

/-- The full isotopomer weights recovered from `x` are exact incoming labeled rates divided by
pool outflow at `u`, over finitely many reactions. Division is total in Lean; the steady-state
interpretation below requires strictly positive outflow at each tracked pool.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eqs. (2)–(4). -/
def abundance {I P : Type*} {n : P → ℕ} [Fintype I] (N : Network I P n)
    (u : I → ℝ) (x : N.Entry → ℝ) (p : P) (v : Label (n p)) : ℝ :=
  (N.incomingMatrix p id).mulVec x v / N.outflow u p

/-- After fixing the fragment and pattern, its input factor is its matching incoming row
`hᵀx` divided by its pool's total outflow. A boundary fragment instead has its fixed labeling
fraction. The reaction set is finite; division by zero outside the physical domain returns zero.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eqs. (4)–(10). -/
def inputFactor {I P : Type*} {n : P → ℕ} {k : ℕ} [Fintype I] (N : Network I P n)
    (u : I → ℝ) (x : N.Entry → ℝ) : (s : Source n k) → Label k → ℝ
  | .pool p site, t => (N.incomingMatrix p (fun v => v ∘ site)).mulVec x t / N.outflow u p
  | .boundary w, t => w.weights t

private theorem fraction_abundance {I P : Type*} {n : P → ℕ} {k : ℕ} [Fintype I] (N : Network I P n)
    (u : I → ℝ) (x : N.Entry → ℝ) (s : Source n k) (t : Label k) :
    s.fraction (N.abundance u x) t = N.inputFactor u x s t := by
  cases s with
  | boundary w => rfl
  | pool p site =>
    simp only [Source.fraction, FunOnFinite.map_apply_apply, abundance, inputFactor,
      div_eq_mul_inv, ← Finset.sum_mul, sum_incoming_fiber]

/-- The fluxomer equations for a finite network: `u = Ux` and every entry of `x` equals its
reaction rate times its two input factors. A zero-atom boundary factor is one. For tracked roles
the factors are matching incoming linear forms divided by the corresponding outflows. At positive
outflow these are the one-pool linear row and the independent two-pool product row; the latter
is generally nonlinear even at fixed `u`.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eqs. (1),(4),(6)–(10). -/
def Balance {I P : Type*} {n : P → ℕ} [Fintype I] (N : Network I P n)
    (u : I → ℝ) (x : N.Entry → ℝ) : Prop :=
  N.fluxMatrix.mulVec x = u ∧ ∀ e : N.Entry, x e = u e.1 *
    N.inputFactor u x (N.left e.1) e.2.1 * N.inputFactor u x (N.right e.1) e.2.2

/-- With finitely many reactions and positive outflow in every tracked pool, pool isotopomer
balance is `in(v) = out · a(v)` for each full pattern `v`. In the traditional variables the
incoming rates are evaluated at the fluxomers induced by `u` and `a`, so two-pool production
uses the independent product of the substrate fractions. The equations themselves require no
division, and are defined even at zero outflow.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eqs. (2)–(5). -/
def IsotopomerBalance {I P : Type*} {n : P → ℕ} [Fintype I] (N : Network I P n)
    (u : I → ℝ) (a : ∀ p, Label (n p) → ℝ) : Prop :=
  ∀ p v, (N.incomingMatrix p id).mulVec (N.fluxomer u a) v = a p v * N.outflow u p

/-- For a finite network with nonnegative fluxomer rates, strictly positive outflux in each
tracked pool, and metabolic steady state (total incoming rate equals outflux in each pool), the
fluxomer equations hold exactly when a nonnegative normalized collection of isotopomer fractions
satisfies its nonlinear balances and induces those same fluxomers. Pool fractions are recovered
from all exits together; no individual reaction is required to have nonzero rate.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eqs. (1)–(10);
coordinate equivalence derived here. -/
theorem balance_iff_isotopomer {I P : Type*} {n : P → ℕ} [Fintype I] (N : Network I P n)
    (u : I → ℝ) (x : N.Entry → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hout : ∀ p, 0 < N.outflow u p)
    (hmet : ∀ p, (∑ v, (N.incomingMatrix p id).mulVec x v) = N.outflow u p) :
    N.Balance u x ↔ ∃ a : (p : P) → Label (n p) → ℝ,
      (∀ p v, 0 ≤ a p v) ∧ (∀ p, ∑ v, a p v = 1) ∧ N.IsotopomerBalance u a ∧
        x = N.fluxomer u a := by
  classical
  constructor
  · rintro ⟨_, hrow⟩
    have heq : x = N.fluxomer u (N.abundance u x) := by
      funext e
      simpa only [fluxomer, fraction_abundance] using hrow e
    refine ⟨N.abundance u x, ?_, ?_, ?_, heq⟩
    · intro p v
      apply div_nonneg _ (hout p).le
      refine Finset.sum_nonneg fun e _ => mul_nonneg ?_ (hx e)
      by_cases h : (N.productLabel p e).map id = some v
      · simpa only [incomingMatrix, ite_eq_left h] using (zero_le_one : (0 : ℝ) ≤ 1)
      · simp only [incomingMatrix, ite_eq_right h, le_refl]
    · intro p
      simp only [abundance, div_eq_mul_inv, ← Finset.sum_mul, hmet, mul_inv_cancel₀ (hout p).ne']
    · intro p v
      rw [← heq]
      exact ((eq_div_iff (hout p).ne').mp rfl).symm
  · rintro ⟨a, _, ha, hbal, rfl⟩
    have hrec : a = N.abundance u (N.fluxomer u a) := by
      funext p v
      exact (eq_div_iff (hout p).ne').mpr (hbal p v).symm
    refine ⟨N.fluxMatrix_fluxomer u a ha, fun e => ?_⟩
    change u e.1 * (N.left e.1).fraction a e.2.1 * (N.right e.1).fraction a e.2.2 = _
    rw [← N.fraction_abundance, ← N.fraction_abundance, ← hrec]

/-- When each pool's real weights sum to one and `u i ≠ 0`, summing the fluxomers of reaction
`i` with left labeling `s` over all right labelings and dividing by `u i` gives the left
substrate weight at `s`. This algebraic identity allows signed weights and rates. Interpreting
the ratio as a physical fraction requires nonnegative normalized pool weights and `0 < u i`.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eq. (2). -/
theorem fraction_eq_outgoing_ratio {I P : Type*} {n : P → ℕ} (N : Network I P n)
    (u : I → ℝ) (a : ∀ p, Label (n p) → ℝ)
    (ha : ∀ p, ∑ v, a p v = 1) (i : I) (hi : u i ≠ 0) (s : Label (N.leftSize i)) :
    (N.left i).fraction a s = (∑ t, N.fluxomer u a ⟨i, s, t⟩) / u i := by
  rw [N.sum_fluxomer_right u a ha]
  exact (eq_div_iff hi).mpr (mul_comm _ _)

/-- In a finite network at isotopomer steady state, suppose the pool weights are normalized
and the reaction's left role reads `site` in pool `p`. Its right-marginalized outgoing rate
times total pool outflux equals its reaction rate times the incoming rate matching those atoms.
For fixed `u` this is a linear balance in the labeled rates. It requires no division.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eqs. (2)–(4); derived here. -/
theorem marginal_flow_balance {I P : Type*} {n : P → ℕ} [Fintype I] (N : Network I P n)
    (u : I → ℝ) (a : ∀ p, Label (n p) → ℝ)
    (ha : ∀ p, ∑ v, a p v = 1) (hb : N.IsotopomerBalance u a) (i : I) (p : P)
    (site : Fin (N.leftSize i) ↪ Fin (n p)) (hl : N.left i = .pool p site)
    (s : Label (N.leftSize i)) :
    (∑ t, N.fluxomer u a ⟨i, s, t⟩) * N.outflow u p =
      u i * (N.incomingMatrix p (fun v => v ∘ site)).mulVec (N.fluxomer u a) s := by
  classical
  rw [N.sum_fluxomer_right u a ha, hl, ← N.sum_incoming_fiber]
  simp only [Source.fraction, FunOnFinite.map_apply_apply, hb p, ← Finset.sum_mul, mul_assoc]

private theorem observed_fraction {P : Type*} {n : P → ℕ} {k : ℕ}
    {T : Type*} [DecidableEq T] (a : ∀ p, Label (n p) → ℝ)
    (p : P) (s : Source n k) (hs : s.origin = some p) (read : Label (n p) → T)
    (obs : Label k → T) (t : T)
    (hc : ∀ site : Fin k ↪ Fin (n p), s = .pool p site →
      ∀ v : Label (n p), obs (v ∘ site) = read v) :
    (∑ z with obs z = t, s.fraction a z) = ∑ v with read v = t, a p v := by
  classical
  cases s with
  | boundary w => cases hs
  | pool q site =>
    obtain rfl : q = p := Option.some.inj hs
    simp only [Source.fraction, FunOnFinite.map_apply_apply, Finset.sum_fiberwise_eq_sum_filter,
      Finset.mem_filter, Finset.mem_univ, true_and, hc site rfl]

/-- Linear steady-state accounting for an observed pool labeling in a finite network. Fix an
observation `read` of pool `p` with decidable equality on its values. On every left or right
exit from `p`, the given observation on that role must read exactly the same value from the
selected atoms. If all pool weights sum to one, `a` satisfies isotopomer balance and `x` is its
induced fluxomer vector at rates `u`, then for each value `t` the incoming matching fluxomers
sum to the outgoing matching fluxomers over all exits. Neither positivity nor division is
required. The observed atoms need not be the whole molecule.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eq. (3);
finite observation form derived here. -/
theorem linear_pool_balance {I P : Type*} {n : P → ℕ} [Fintype I] (N : Network I P n)
    {T : Type*} [DecidableEq T] [DecidableEq P]
    (u : I → ℝ) (a : ∀ p, Label (n p) → ℝ) (ha : ∀ p, ∑ v, a p v = 1)
    (hb : N.IsotopomerBalance u a) (x : N.Entry → ℝ) (hx : x = N.fluxomer u a)
    (p : P) (read : Label (n p) → T) (t : T)
    (leftObs : (i : I) → Label (N.leftSize i) → T)
    (rightObs : (i : I) → Label (N.rightSize i) → T)
    (hl : ∀ i (l : Fin (N.leftSize i) ↪ Fin (n p)), N.left i = .pool p l →
      ∀ v : Label (n p), leftObs i (v ∘ l) = read v)
    (hr : ∀ i (r : Fin (N.rightSize i) ↪ Fin (n p)), N.right i = .pool p r →
      ∀ v : Label (n p), rightObs i (v ∘ r) = read v) :
    (N.incomingMatrix p read).mulVec x t =
      (∑ i with (N.left i).origin = some p,
        ∑ s with leftObs i s = t, ∑ b, x ⟨i, s, b⟩) +
      (∑ i with (N.right i).origin = some p,
        ∑ b with rightObs i b = t, ∑ s, x ⟨i, s, b⟩) := by
  classical
  rw [hx]
  let z := ∑ v with read v = t, a p v
  have hin : (N.incomingMatrix p read).mulVec (N.fluxomer u a) t = N.outflow u p * z := by
    rw [← N.sum_incoming_fiber]
    simp only [hb p, ← Finset.sum_mul, z, mul_comm (N.outflow u p)]
  have hleft (i : I) (hi : (N.left i).origin = some p) :
      (∑ s with leftObs i s = t, ∑ b, N.fluxomer u a ⟨i, s, b⟩) = u i * z := by
    simp only [N.sum_fluxomer_right u a ha, ← Finset.mul_sum]
    rw [observed_fraction a p _ hi read (leftObs i) t (hl i)]
  have hright (i : I) (hi : (N.right i).origin = some p) :
      (∑ b with rightObs i b = t, ∑ s, N.fluxomer u a ⟨i, s, b⟩) = u i * z := by
    simp only [N.sum_fluxomer_left u a ha, ← Finset.mul_sum]
    rw [observed_fraction a p _ hi read (rightObs i) t (hr i)]
  rw [hin, outflow, Finset.sum_mul]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (N.left i).origin = some p
  · simpa [h, N.distinct i p h, Finset.sum_filter] using (hleft i h).symm
  · by_cases h' : (N.right i).origin = some p
    · simpa [h, h', Finset.sum_filter] using (hright i h').symm
    · simp [h, h']

/-- In a finite network satisfying the fluxomer equations, a reaction drawing only from `p`
(left role `site`, right role a zero-atom boundary mixture) has rate `(uᵢ / outₚ) · hᵀx` on its
specified labeling. Positive pool outflow is needed to interpret the ratio physically; the
algebraic identity uses Lean's totalized division even at zero.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eq. (4). -/
theorem one_pool_row {I P : Type*} {n : P → ℕ} [Fintype I] (N : Network I P n)
    (u : I → ℝ) (x : N.Entry → ℝ) (hb : N.Balance u x) (i : I) (p : P)
    (site : Fin (N.leftSize i) ↪ Fin (n p)) (hl : N.left i = .pool p site)
    (w : Convexity.StdSimplex ℝ (Label (N.rightSize i))) (hr : N.right i = .boundary w)
    (hzero : N.rightSize i = 0) (s : Label (N.leftSize i)) (t : Label (N.rightSize i)) :
    x ⟨i, s, t⟩ = u i / N.outflow u p *
      (N.incomingMatrix p (fun v => v ∘ site)).mulVec x s := by
  have : Subsingleton (Label (N.rightSize i)) := by rw [hzero]; infer_instance
  rw [hb.2 ⟨i, s, t⟩]
  simp only [hl, hr, inputFactor, Convexity.StdSimplex.weights_apply_eq_one, mul_one]
  ring

/-- For a finite network satisfying the fluxomer equations, if a reaction takes `l` from
`p` and `r` from `q` then its joint rate is `uᵢ / (outₚ out_q)` times the two matching incoming
matrix rows applied to `x`. The independent sampling assumption is part of `Balance`; this is
not a linear row in `x`. At strictly positive pool outflows both ratios have their usual meaning;
the displayed algebraic identity also holds with totalized division at zero.
Sources: Srour, Young and Eldar (2011), doi:10.1186/1752-0509-5-129, Eqs. (5)–(10). -/
theorem two_pool_row {I P : Type*} {n : P → ℕ} [Fintype I] (N : Network I P n)
    (u : I → ℝ) (x : N.Entry → ℝ) (hb : N.Balance u x) (i : I) (p q : P)
    (l : Fin (N.leftSize i) ↪ Fin (n p)) (r : Fin (N.rightSize i) ↪ Fin (n q))
    (hl : N.left i = .pool p l) (hr : N.right i = .pool q r)
    (s : Label (N.leftSize i)) (t : Label (N.rightSize i)) :
    x ⟨i, s, t⟩ = u i / (N.outflow u p * N.outflow u q) *
      (N.incomingMatrix p (fun v => v ∘ l)).mulVec x s *
      (N.incomingMatrix q (fun v => v ∘ r)).mulVec x t := by
  rw [hb.2 ⟨i, s, t⟩]
  simp only [hl, hr, inputFactor, div_eq_mul_inv, mul_inv_rev]
  ring

end Network

end

end Fluxomer
