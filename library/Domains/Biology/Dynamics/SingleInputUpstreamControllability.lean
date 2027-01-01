/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Bounds.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.Analysis.Control.DiscreteReachabilityMatrix
public import MathlibExt.Analysis.Control.SingleInputStructuralControllability

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Single-input structural controllability through a minimal upstream set

This module proves `singleInput_upstreamStructuralControllability` (Cowan et al., Proposition 2):
for a finite nonempty network of single-input single-output nodes with proper rational transfer
functions of positive dynamic order, one input attached to a minimum upstream set `D` admits a
controllable realization, one is the least number of inputs, and every input matrix with a
controllable realization drives an upstream set.

## Proof outline

* *Sufficiency.* Following shortest paths from `D` gives a forest in which every node off `D`
  listens to one predecessor; the coupling weights are `1` on the forest edges and `0` elsewhere,
  so the feedthrough loop is nilpotent and resolved by a finite Neumann series. Node `i` gets the
  denominator `(s + i + 1) ^ ddeg i`, with nonzero coefficients and pairwise coprime across nodes,
  and the numerator coefficients `1, ε, …, ε`. All minors involved are polynomials in `ε`. At
  `ε = 0` the network is a forest of shift recurrences without zeros: the free response of the
  first state of each node is annihilated exactly by the product of the denominators along its
  path to the root, and coprimality then forces every left annihilator of the Kalman matrix to
  vanish. The nodal observability minors are `1` there. A nonzero `ε` avoiding the finitely many
  roots gives the required realization with all coefficients nonzero.
* *Minimality.* Zero inputs give a Kalman matrix without columns.
* *Necessity.* If some node is not downstream of the driven nodes, the states of all such nodes
  stay zero along the free responses from the input columns, since the resolvent of the
  feedthrough loop preserves vectors vanishing on a predecessor-closed set; so the Kalman matrix
  is not of full rank.
-/

@[expose] public section

namespace WantedExt.Biology.SingleInputUpstreamControllabilityWanted

open MathlibExt.Analysis.Control
open BigOperators

/-- Total number of network states: node `i` carries `ddeg i` states of a minimal
realization of its transfer function. -/
def totalStates {N : ℕ} (ddeg : Fin N → ℕ) : ℕ :=
  ∑ i, ddeg i

/-- Canonical enumeration of the network states as `Fin (totalStates ddeg)`: the states
of node `i` are indexed by `Fin (ddeg i)`. -/
noncomputable def stateEquiv {N : ℕ} (ddeg : Fin N → ℕ) :
    (Σ i : Fin N, Fin (ddeg i)) ≃ Fin (totalStates ddeg) :=
  (Fintype.equivFin (Σ i : Fin N, Fin (ddeg i))).trans
    (finCongr (by simp [totalStates, Fintype.card_sigma, Fintype.card_fin]))

/-- Feedthrough gain of node `i`: the leading numerator coefficient when the transfer
function is proper but not strictly proper (`ndeg i = ddeg i`), and `0` otherwise. -/
def nodalFeedthrough {N : ℕ} (ddeg ndeg : Fin N → ℕ)
    (num : (i : Fin N) → Fin (ndeg i + 1) → ℝ) (i : Fin N) : ℝ :=
  if _ : ndeg i = ddeg i then num i (Fin.last (ndeg i)) else 0

/-- Output row of node `i` in controller canonical form: the numerator coefficients
padded with zeros above `ndeg i`, minus the feedthrough times the denominator
coefficients. -/
def nodalOutputRow {N : ℕ} {ddeg ndeg : Fin N → ℕ}
    (den : (i : Fin N) → Fin (ddeg i) → ℝ)
    (num : (i : Fin N) → Fin (ndeg i + 1) → ℝ)
    (i : Fin N) : Matrix (Fin 1) (Fin (ddeg i)) ℝ :=
  Matrix.of fun _ a =>
    (if h : (a : ℕ) ≤ ndeg i then num i ⟨a, Nat.lt_succ_of_le h⟩ else 0) -
      nodalFeedthrough ddeg ndeg num i * den i a

/-- State matrix of node `i` in controller canonical form: ones on the superdiagonal
and negated denominator coefficients in the last row. -/
def nodalStateMatrix {N : ℕ} {ddeg : Fin N → ℕ}
    (den : (i : Fin N) → Fin (ddeg i) → ℝ)
    (i : Fin N) : Matrix (Fin (ddeg i)) (Fin (ddeg i)) ℝ :=
  Matrix.of fun a b =>
    if (b : ℕ) = (a : ℕ) + 1 then 1
    else if (a : ℕ) = ddeg i - 1 then -(den i b) else 0

/-- Input matrix of node `i` in controller canonical form: the last basis vector. -/
def nodalInputMatrix {N : ℕ} {ddeg : Fin N → ℕ} (i : Fin N) :
    Matrix (Fin (ddeg i)) (Fin 1) ℝ :=
  Matrix.of fun a _ => if (a : ℕ) = ddeg i - 1 then 1 else 0

/-- Network state matrix on the sigma state index: block-diagonal nodal dynamics plus
the interconnection, which feeds node outputs through the coupling weights `Atilde`
(resolved by `W`) into the node input vectors. -/
def networkStateMatrix {N : ℕ} (ddeg ndeg : Fin N → ℕ)
    (den : (i : Fin N) → Fin (ddeg i) → ℝ)
    (num : (i : Fin N) → Fin (ndeg i + 1) → ℝ)
    (Atilde W : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Σ i : Fin N, Fin (ddeg i)) (Σ i : Fin N, Fin (ddeg i)) ℝ :=
  Matrix.of fun s t =>
    (if h : s.1 = t.1 then
      nodalStateMatrix den s.1 s.2 (cast (congrArg (fun j => Fin (ddeg j)) h.symm) t.2)
      else 0) +
      nodalInputMatrix s.1 s.2 0 *
        ∑ l, W s.1 l * Atilde l t.1 * nodalOutputRow den num t.1 0 t.2

/-- Network input matrix on the sigma state index: the external inputs enter through
`B` (resolved by `W`) into each node's input vector. -/
def networkInputMatrix {N P : ℕ} (ddeg : Fin N → ℕ)
    (B : Matrix (Fin N) (Fin P) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Σ i : Fin N, Fin (ddeg i)) (Fin P) ℝ :=
  Matrix.of fun s j =>
    nodalInputMatrix s.1 s.2 0 * ∑ l, W s.1 l * B l j

/-- The network of arbitrary-order rational nodal systems admits a controllable
parameter realization with node-level input matrix `B`. The free parameters are the
denominator coefficients `den` (monic normalization, so `ddeg i` free coefficients),
the numerator coefficients `num` (`ndeg i + 1` free coefficients), and the coupling
weights `Atilde` preserving the structural zeros of `A`; all polynomial coefficients
are nonzero. `W` right-inverts `1 - Atilde * diag γ` to resolve the feedthrough loop.
Each nodal realization is minimal (controllable and observable Kalman tests), and the
network Kalman matrix has full rank `totalStates ddeg`. -/
noncomputable def HasNodalControllableRealization {N P : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (ddeg ndeg : Fin N → ℕ)
    (B : Matrix (Fin N) (Fin P) ℝ) : Prop :=
  ∃ (den : (i : Fin N) → Fin (ddeg i) → ℝ)
    (num : (i : Fin N) → Fin (ndeg i + 1) → ℝ)
    (Atilde W : Matrix (Fin N) (Fin N) ℝ),
    (∀ i a, den i a ≠ 0) ∧
    (∀ i c, num i c ≠ 0) ∧
    (∀ i k, A i k = 0 → Atilde i k = 0) ∧
    (1 - Atilde * Matrix.diagonal (nodalFeedthrough ddeg ndeg num)) * W = 1 ∧
    (∀ i, (reachabilityMatrix (nodalStateMatrix den i)
      (nodalInputMatrix i) (ddeg i)).rank = ddeg i) ∧
    (∀ i, (reachabilityMatrix (nodalStateMatrix den i).transpose
      (nodalOutputRow den num i).transpose (ddeg i)).rank = ddeg i) ∧
    (reachabilityMatrix
      ((networkStateMatrix ddeg ndeg den num Atilde W).submatrix
        (stateEquiv ddeg).symm (stateEquiv ddeg).symm)
      ((networkInputMatrix ddeg B W).submatrix (stateEquiv ddeg).symm id)
      (totalStates ddeg)).rank = totalStates ddeg

/-- A node set `D` is upstream if every node is reachable by a directed path from `D`,
following nonzero entries of `A` (edge `k → i` when `A i k ≠ 0`). Reachability includes
the empty path, so nodes of `D` are downstream of `D`. This is the power dominating set
condition of Cowan et al., Definition 1. -/
def IsUpstreamSet {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (D : Set (Fin N)) : Prop :=
  ∀ j, ∃ d ∈ D, Relation.ReflTransGen (fun k i => A i k ≠ 0) d j

/-- A finite node set `D` is a minimum upstream set if it is upstream and has least
cardinality among upstream sets. This is the power dominating set (PDS) of Cowan et al. -/
def IsMinimumUpstreamSet {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (D : Finset (Fin N)) : Prop :=
  IsUpstreamSet A ↑D ∧ ∀ E : Finset (Fin N), IsUpstreamSet A ↑E → D.card ≤ E.card

open Polynomial
open scoped Matrix

/-! ### Polynomials in the left shift acting on real sequences -/

/-- The left shift on real sequences. -/
private def shiftOp : Module.End ℝ (ℕ → ℝ) where
  toFun f t := f (t + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shiftOp_pow_apply (i : ℕ) (f : ℕ → ℝ) (t : ℕ) :
    (shiftOp ^ i) f t = f (t + i) := by
  induction i generalizing f t with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ]
    exact ih (shiftOp f) t

/-- A polynomial in the left shift applied to a sequence. -/
private noncomputable def act (p : ℝ[X]) (f : ℕ → ℝ) : ℕ → ℝ := aeval shiftOp p f

private theorem act_apply (p : ℝ[X]) (f : ℕ → ℝ) (t : ℕ) :
    act p f t = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * f (t + i) := by
  rw [act, aeval_eq_sum_range, LinearMap.coe_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, shiftOp_pow_apply, smul_eq_mul]

private theorem act_mul (p q : ℝ[X]) (f : ℕ → ℝ) : act (p * q) f = act p (act q f) := by
  simp only [act, map_mul]
  rfl

private theorem act_comm (p q : ℝ[X]) (f : ℕ → ℝ) : act p (act q f) = act q (act p f) := by
  rw [← act_mul, mul_comm, act_mul]

private theorem act_zero_fn (p : ℝ[X]) : act p 0 = 0 := map_zero _

private theorem act_zero_poly (f : ℕ → ℝ) : act 0 f = 0 := by
  simp [act]

private theorem act_add_poly (p q : ℝ[X]) (f : ℕ → ℝ) : act (p + q) f = act p f + act q f := by
  simp [act]

private theorem act_sum {ι : Type*} (p : ℝ[X]) (s : Finset ι) (f : ι → ℕ → ℝ) :
    act p (∑ j ∈ s, f j) = ∑ j ∈ s, act p (f j) :=
  map_sum (aeval shiftOp p) f s

private theorem act_sum_poly {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (f : ℕ → ℝ) :
    act (∑ j ∈ s, p j) f = ∑ j ∈ s, act (p j) f := by
  simp only [act, map_sum, LinearMap.coe_sum, Finset.sum_apply]

private theorem act_C_mul_X_pow (c : ℝ) (i : ℕ) (f : ℕ → ℝ) (t : ℕ) :
    act (C c * X ^ i) f t = c * f (t + i) := by
  simp only [act, map_mul, aeval_C, aeval_X_pow]
  change (algebraMap ℝ (Module.End ℝ (ℕ → ℝ)) c) ((shiftOp ^ i) f) t = _
  rw [Module.algebraMap_end_apply, Pi.smul_apply, shiftOp_pow_apply, smul_eq_mul]

private theorem act_eq_zero_of_dvd {p q : ℝ[X]} (h : p ∣ q) {f : ℕ → ℝ} (hf : act p f = 0) :
    act q f = 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [mul_comm, act_mul, hf, act_zero_fn]

/-- A nonzero polynomial in the shift annihilating a sequence whose first nonzero term has
index `m` has degree greater than `m`. -/
private theorem lt_natDegree_of_window {g : ℝ[X]} (hg : g ≠ 0) {z : ℕ → ℝ} (hz : act g z = 0)
    {m : ℕ} (h0 : ∀ t < m, z t = 0) (hm : z m ≠ 0) : m < g.natDegree := by
  by_contra hle
  have hle' : g.natDegree ≤ m := not_lt.1 hle
  have h := congrFun hz (m - g.natDegree)
  rw [act_apply, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
    Nat.sub_add_cancel hle', Pi.zero_apply] at h
  · exact hm ((mul_eq_zero.1 h).resolve_left (leadingCoeff_ne_zero.2 hg))
  · intro i hi
    rw [h0 _ (by have := Finset.mem_range.1 hi; omega), mul_zero]

/-- A monic annihilator `q` of a sequence whose first nonzero term has index `deg q - 1`
divides every annihilator. -/
private theorem dvd_of_window {q : ℝ[X]} (hq : q.Monic) {z : ℕ → ℝ} (hqz : act q z = 0)
    (h0 : ∀ t < q.natDegree - 1, z t = 0) (hm : z (q.natDegree - 1) ≠ 0) {R : ℝ[X]}
    (hR : act R z = 0) : q ∣ R := by
  have hgz : act (EuclideanDomain.gcd q R) z = 0 := by
    rw [EuclideanDomain.gcd_eq_gcd_ab, act_add_poly, mul_comm q, mul_comm R, act_mul, act_mul,
      hqz, hR, act_zero_fn, act_zero_fn, add_zero]
  have hg0 : EuclideanDomain.gcd q R ≠ 0 := fun h =>
    hq.ne_zero (EuclideanDomain.gcd_eq_zero_iff.1 h).1
  have hlt := lt_natDegree_of_window hg0 hgz h0 hm
  obtain ⟨h, hh⟩ := EuclideanDomain.gcd_dvd_left q R
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hq.ne_zero (by rw [hh, mul_zero])
  have hdeg : h.natDegree = 0 := by
    have := congrArg natDegree hh
    rw [natDegree_mul hg0 hh0] at this
    omega
  have hc : h.coeff 0 ≠ 0 := by
    intro hc
    apply hh0
    rw [eq_C_of_natDegree_eq_zero hdeg, hc, C_0]
  have hqg : q ∣ EuclideanDomain.gcd q R := by
    rw [eq_C_of_natDegree_eq_zero hdeg] at hh
    refine ⟨C (h.coeff 0)⁻¹, ?_⟩
    nth_rewrite 2 [hh]
    rw [mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, mul_one]
  exact hqg.trans (EuclideanDomain.gcd_dvd_right q R)

/-! ### Annihilators along a forest of shift recurrences -/

section Abstract

variable {N : ℕ} (depth : Fin N → ℕ) (par : Fin N → Fin N) (dp : Fin N → ℝ[X])

/-- Product of the nodal denominators along the path from a node to its root. -/
private noncomputable def ancProd (k : Fin N) : ℝ[X] :=
  ∏ m ∈ Finset.range (depth k + 1), dp (par^[m] k)

variable {depth par}

private theorem depth_iterate (hpar : ∀ k, 0 < depth k → depth (par k) + 1 = depth k) :
    ∀ (m : ℕ) (k : Fin N), m ≤ depth k → depth (par^[m] k) + m = depth k := by
  intro m
  induction m with
  | zero => intro k _; simp
  | succ m ih =>
    intro k hm
    rw [Function.iterate_succ_apply]
    have h1 := hpar k (by omega)
    have := ih (par k) (by omega)
    omega

private theorem ancProd_root {k : Fin N} (hk : depth k = 0) : ancProd depth par dp k = dp k := by
  simp [ancProd, hk]

private theorem ancProd_child (hpar : ∀ k, 0 < depth k → depth (par k) + 1 = depth k)
    {k : Fin N} (hk : 0 < depth k) :
    ancProd depth par dp k = ancProd depth par dp (par k) * dp k := by
  rw [ancProd, ← hpar k hk, Finset.prod_range_succ', ancProd]
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]

private theorem dvd_ancProd (hpar : ∀ k, 0 < depth k → depth (par k) + 1 = depth k)
    (k : Fin N) : dp k ∣ ancProd depth par dp k := by
  rcases Nat.eq_zero_or_pos (depth k) with hk | hk
  · rw [ancProd_root dp hk]
  · rw [ancProd_child dp hpar hk]
    exact dvd_mul_left _ _

private theorem coprime_ancProd (hpar : ∀ k, 0 < depth k → depth (par k) + 1 = depth k)
    (hcop : Pairwise fun i j => IsCoprime (dp i) (dp j)) {j k : Fin N} (hjk : j ≠ k)
    (hd : depth j ≤ depth k) : IsCoprime (dp k) (ancProd depth par dp j) := by
  refine IsCoprime.prod_right fun m hm => hcop ?_
  intro h
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact hjk h.symm
  · have := depth_iterate hpar m j (by have := Finset.mem_range.1 hm; omega)
    rw [← h] at this
    omega

variable (ξ : Fin N → ℕ → ℝ)

/-- For the monic forest recurrence of positive orders `d k`, depth decreases by one
from a positive-depth node to its parent. The first `d k` terms at node `k` are zero
except for the last term at each root, which is one. With this initialization, the
path product annihilates the node sequence, the sequence
vanishes before index `deg - 1`, equals `1` there, and every annihilator is a multiple. -/
private theorem anc_props (hpar : ∀ k, 0 < depth k → depth (par k) + 1 = depth k)
    (hmon : ∀ k, (dp k).Monic) (hdeg : ∀ k, 1 ≤ (dp k).natDegree)
    (hrec : ∀ k, act (dp k) (ξ k) = if 0 < depth k then ξ (par k) else 0)
    (hwin : ∀ k, ∀ t < (dp k).natDegree,
      ξ k t = if t + 1 = (dp k).natDegree ∧ depth k = 0 then 1 else 0) (n : ℕ) :
    ∀ k, depth k = n →
      1 ≤ (ancProd depth par dp k).natDegree ∧
      act (ancProd depth par dp k) (ξ k) = 0 ∧
      (∀ t, t + 1 < (ancProd depth par dp k).natDegree → ξ k t = 0) ∧
      ξ k ((ancProd depth par dp k).natDegree - 1) = 1 ∧
      (∀ R, act R (ξ k) = 0 → ancProd depth par dp k ∣ R) := by
  induction n with
  | zero =>
    intro k hk
    rw [ancProd_root dp hk]
    have hr : act (dp k) (ξ k) = 0 := by rw [hrec k, ite_eq_right (by omega)]
    have hw0 : ∀ t, t + 1 < (dp k).natDegree → ξ k t = 0 := fun t ht => by
      rw [hwin k t (by omega), ite_eq_right (by omega)]
    have hw1 : ξ k ((dp k).natDegree - 1) = 1 := by
      rw [hwin k _ (by have := hdeg k; omega), ite_eq_left ⟨by have := hdeg k; omega, hk⟩]
    refine ⟨hdeg k, hr, hw0, hw1, fun R hR => dvd_of_window (hmon k) hr
      (fun t ht => hw0 t (by omega)) (by rw [hw1]; exact one_ne_zero) hR⟩
  | succ n ih =>
    intro k hk
    have hk0 : 0 < depth k := by omega
    have hp := hpar k hk0
    obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := ih (par k) (by omega)
    set Pp := ancProd depth par dp (par k) with hPp
    have hmonP : Pp.Monic := monic_prod_of_monic _ _ fun m _ => hmon _
    rw [ancProd_child dp hpar hk0, ← hPp, hmonP.natDegree_mul (hmon k)]
    set d := (dp k).natDegree with hd
    set Dp := Pp.natDegree with hDp
    have hd1 := hdeg k
    have hrk : act (dp k) (ξ k) = ξ (par k) := by rw [hrec k, ite_eq_left hk0]
    -- unrolled recurrence
    have hunroll : ∀ t', ξ k (t' + d) =
        ξ (par k) t' - ∑ i ∈ Finset.range d, (dp k).coeff i * ξ k (t' + i) := by
      intro t'
      have h := congrFun hrk t'
      rw [act_apply, Finset.sum_range_succ, ← hd, hmon k |>.coeff_natDegree, one_mul] at h
      linarith
    have hA : ∀ t, t < Dp - 1 + d → ξ k t = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t iht =>
        intro ht
        by_cases htd : t < d
        · rw [hwin k t htd, ite_eq_right (by omega)]
        · obtain ⟨t', rfl⟩ : ∃ t', t = t' + d := ⟨t - d, by omega⟩
          rw [hunroll, hp3 t' (by omega), Finset.sum_eq_zero, sub_zero]
          intro i hi
          rw [iht _ (by have := Finset.mem_range.1 hi; omega)
            (by have := Finset.mem_range.1 hi; omega), mul_zero]
    have hB : ξ k (Dp - 1 + d) = 1 := by
      rw [hunroll, hp4, Finset.sum_eq_zero, sub_zero]
      intro i hi
      rw [hA _ (by have := Finset.mem_range.1 hi; omega), mul_zero]
    have hPk : act (Pp * dp k) (ξ k) = 0 := by rw [act_mul, hrk, hp2]
    refine ⟨by omega, hPk, fun t ht => hA t (by omega), by rw [← hB]; congr 1; omega, ?_⟩
    intro R hR
    have hRp : act R (ξ (par k)) = 0 := by rw [← hrk, act_comm, hR, act_zero_fn]
    obtain ⟨R', rfl⟩ := hp5 R hRp
    set z := act Pp (ξ k) with hz
    have hz1 : act (dp k) z = 0 := by rw [hz, act_comm, hrk, hp2]
    have hz2 : act R' z = 0 := by rw [hz, ← act_mul, mul_comm, hR]
    have hz0 : ∀ t, t < d - 1 → z t = 0 := by
      intro t ht
      rw [hz, act_apply, Finset.sum_eq_zero]
      intro i hi
      rw [hA _ (by have := Finset.mem_range.1 hi; omega), mul_zero]
    have hzd : z (d - 1) = 1 := by
      rw [hz, act_apply, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, ← hDp,
        hmonP.coeff_natDegree, one_mul, ← hB]
      · congr 1
        omega
      · intro i hi
        rw [hA _ (by have := Finset.mem_range.1 hi; omega), mul_zero]
    exact mul_dvd_mul_left _ (dvd_of_window (hmon k) hz1 hz0 (by rw [hzd]; exact one_ne_zero) hz2)

/-- **Independence along a forest.** For these same initialized monic recurrences of
positive order with depth decreasing by one to the parent, if the nodal denominators
are pairwise coprime, then
shifted combinations of the node sequences with degrees below the nodal orders vanish
identically only when all coefficients vanish. -/
private theorem forest_independent (hpar : ∀ k, 0 < depth k → depth (par k) + 1 = depth k)
    (hmon : ∀ k, (dp k).Monic) (hdeg : ∀ k, 1 ≤ (dp k).natDegree)
    (hcop : Pairwise fun i j => IsCoprime (dp i) (dp j))
    (hrec : ∀ k, act (dp k) (ξ k) = if 0 < depth k then ξ (par k) else 0)
    (hwin : ∀ k, ∀ t < (dp k).natDegree,
      ξ k t = if t + 1 = (dp k).natDegree ∧ depth k = 0 then 1 else 0)
    (π : Fin N → ℝ[X]) (hπ : ∀ k, (π k).degree < (dp k).degree)
    (hsum : ∑ k, act (π k) (ξ k) = 0) : ∀ k, π k = 0 := by
  classical
  have props := fun k => anc_props dp ξ hpar hmon hdeg hrec hwin (depth k) k rfl
  suffices h : ∀ n, ∀ k, Finset.univ.sup depth + 1 ≤ depth k + n → π k = 0 by
    intro k
    exact h (Finset.univ.sup depth + 1) k (by omega)
  intro n
  induction n with
  | zero =>
    intro k hk
    have := Finset.le_sup (f := depth) (Finset.mem_univ k)
    omega
  | succ n ih =>
    intro k hk
    set Q := ∏ j ∈ Finset.univ.filter (fun j => j ≠ k ∧ depth j ≤ depth k),
      ancProd depth par dp j with hQ
    have hQk : act (Q * π k) (ξ k) = 0 := by
      have h1 := congrArg (act Q) hsum
      rw [act_zero_fn, act_sum, Finset.sum_eq_single k] at h1
      · rwa [act_mul]
      · intro j _ hjk
        by_cases hd : depth j ≤ depth k
        · rw [act_comm, act_eq_zero_of_dvd (Finset.dvd_prod_of_mem _ (by simp [hjk, hd]))
            (props j).2.1, act_zero_fn]
        · rw [ih j (by omega), act_zero_poly, act_zero_fn]
      · simp
    have hdvd : dp k ∣ Q * π k := (dvd_ancProd dp hpar k).trans ((props k).2.2.2.2 _ hQk)
    have hcopQ : IsCoprime (dp k) Q := IsCoprime.prod_right fun j hj =>
      coprime_ancProd dp hpar hcop (Finset.mem_filter.1 hj).2.1 (Finset.mem_filter.1 hj).2.2
    exact eq_zero_of_dvd_of_degree_lt (hcopQ.dvd_of_dvd_mul_left hdvd) (hπ k)

end Abstract

/-! ### A breadth-first forest from an upstream set -/

section Forest

variable {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (D : Finset (Fin N))

/-- `Reach A D n j`: there is a directed path with `n` edges from `D` to `j`. -/
private def Reach : ℕ → Fin N → Prop
  | 0, j => j ∈ D
  | n + 1, j => ∃ k, Reach n k ∧ A j k ≠ 0

/-- Shortest distance from `D`, or zero if the node is unreachable. -/
private noncomputable def depth (j : Fin N) : ℕ := sInf {n | Reach A D n j}

/-- A predecessor one step closer to `D` when one exists, and the node itself otherwise. -/
private noncomputable def par (j : Fin N) : Fin N :=
  if h : ∃ k, depth A D k + 1 = depth A D j ∧ A j k ≠ 0 then h.choose else j

/-- Each positive-depth node listens to its predecessor. The other rows vanish. -/
private noncomputable def forestA : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i l => if 0 < depth A D i ∧ l = par A D i then 1 else 0

variable {A D}

private theorem reach_of_upstream (h : IsUpstreamSet A ↑D) (j : Fin N) :
    ∃ n, Reach A D n j := by
  obtain ⟨d, hd, hpath⟩ := h j
  induction hpath with
  | refl => exact ⟨0, hd⟩
  | tail _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, hn, hbc⟩

private theorem reach_depth (h : IsUpstreamSet A ↑D) (j : Fin N) :
    Reach A D (depth A D j) j :=
  Nat.sInf_mem (show Set.Nonempty {n | Reach A D n j} from reach_of_upstream h j)

private theorem depth_le {n : ℕ} {j : Fin N} (hr : Reach A D n j) : depth A D j ≤ n :=
  Nat.sInf_le hr

private theorem depth_eq_zero_iff (h : IsUpstreamSet A ↑D) (j : Fin N) :
    depth A D j = 0 ↔ j ∈ D := by
  constructor
  · intro h0
    have := reach_depth h j
    rw [h0] at this
    exact this
  · intro hj
    exact Nat.le_zero.1 (depth_le (n := 0) hj)

private theorem par_spec (h : IsUpstreamSet A ↑D) {j : Fin N} (hj : 0 < depth A D j) :
    depth A D (par A D j) + 1 = depth A D j ∧ A j (par A D j) ≠ 0 := by
  have hex : ∃ k, depth A D k + 1 = depth A D j ∧ A j k ≠ 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hr := reach_depth h j
    rw [hm] at hr
    obtain ⟨k, hk, hA⟩ : ∃ k, Reach A D m k ∧ A j k ≠ 0 := hr
    refine ⟨k, ?_, hA⟩
    have h1 := depth_le hk
    have h2 : depth A D j ≤ depth A D k + 1 :=
      depth_le (n := depth A D k + 1) ⟨k, reach_depth h k, hA⟩
    omega
  rw [par, dite_eq_left hex]
  exact hex.choose_spec

private theorem forestA_support (h : IsUpstreamSet A ↑D) (i k : Fin N) (hA : A i k = 0) :
    forestA A D i k = 0 := by
  rw [forestA, Matrix.of_apply, ite_eq_right]
  rintro ⟨hi, rfl⟩
  exact (par_spec h hi).2 hA

private theorem forestA_sum (i : Fin N) (x : Fin N → ℝ) :
    ∑ k, forestA A D i k * x k = if 0 < depth A D i then x (par A D i) else 0 := by
  simp only [forestA, Matrix.of_apply]
  split_ifs with hi <;> simp [hi]

private theorem forest_pow_ne_zero (h : IsUpstreamSet A ↑D) (γ : Fin N → ℝ) :
    ∀ (j : ℕ) (i l : Fin N), ((forestA A D * Matrix.diagonal γ) ^ j) i l ≠ 0 →
      depth A D l + j = depth A D i := by
  intro j
  induction j with
  | zero =>
    intro i l hil
    rw [pow_zero, Matrix.one_apply] at hil
    split_ifs at hil with hh
    · rw [hh, add_zero]
    · exact absurd rfl hil
  | succ j ih =>
    intro i l hil
    rw [pow_succ', Matrix.mul_apply] at hil
    obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hil
    have h1 : (forestA A D * Matrix.diagonal γ) i m ≠ 0 := left_ne_zero_of_mul hm
    have h2 := ih m l (right_ne_zero_of_mul hm)
    rw [Matrix.mul_diagonal, forestA, Matrix.of_apply] at h1
    split_ifs at h1 with hc
    · obtain ⟨hi, rfl⟩ := hc
      have := (par_spec h hi).1
      omega
    · simp at h1

private theorem forest_rightInverse (h : IsUpstreamSet A ↑D) (γ : Fin N → ℝ) :
    (1 - forestA A D * Matrix.diagonal γ) * ∑ j ∈ Finset.range (Finset.univ.sup (depth A D) + 1),
      (forestA A D * Matrix.diagonal γ) ^ j = 1 := by
  rw [mul_neg_geom_sum]
  have hz : (forestA A D * Matrix.diagonal γ) ^ (Finset.univ.sup (depth A D) + 1) = 0 := by
    ext i l
    rw [Matrix.zero_apply]
    by_contra hne
    have := forest_pow_ne_zero h γ _ i l hne
    have := Finset.le_sup (f := depth A D) (Finset.mem_univ i)
    omega
  rw [hz, sub_zero]

end Forest

/-! ### Nodal denominators with pairwise distinct poles -/

section NodePoly

variable {N : ℕ} (ddeg : Fin N → ℕ)

/-- Nodal denominator `(s + i + 1) ^ ddeg i` of node `i`. -/
private noncomputable def nodePoly (i : Fin N) : ℝ[X] :=
  (X + C ((i : ℕ) + 1 : ℝ)) ^ ddeg i

/-- Lower coefficients of `nodePoly`. -/
private noncomputable def denR : (i : Fin N) → Fin (ddeg i) → ℝ :=
  fun i b => (nodePoly ddeg i).coeff b

private theorem nodePoly_monic (i : Fin N) : (nodePoly ddeg i).Monic :=
  (monic_X_add_C _).pow _

private theorem nodePoly_natDegree (i : Fin N) : (nodePoly ddeg i).natDegree = ddeg i :=
  natDegree_pow_X_add_C _ _

private theorem nodePoly_coprime :
    Pairwise fun i j : Fin N => IsCoprime (nodePoly ddeg i) (nodePoly ddeg j) := by
  intro i j hij
  have hinj : Function.Injective fun i : Fin N => -((i : ℕ) + 1 : ℝ) := by
    intro a b hab
    simp only [neg_inj, add_left_inj, Nat.cast_inj] at hab
    exact Fin.val_injective hab
  have := pairwise_coprime_X_sub_C hinj hij
  simp only [Function.onFun, map_neg, sub_neg_eq_add] at this
  exact this.pow

private theorem denR_ne_zero (i : Fin N) (b : Fin (ddeg i)) : denR ddeg i b ≠ 0 := by
  rw [denR, nodePoly, coeff_X_add_C_pow]
  exact mul_ne_zero (pow_ne_zero _ (by positivity))
    (Nat.cast_ne_zero.2 (Nat.choose_pos b.isLt.le).ne')

private theorem act_nodePoly (k : Fin N) (f : ℕ → ℝ) (t : ℕ) :
    act (nodePoly ddeg k) f t = f (t + ddeg k) + ∑ b : Fin (ddeg k), denR ddeg k b * f (t + b) := by
  have hc : (nodePoly ddeg k).coeff (ddeg k) = 1 := by
    rw [← nodePoly_natDegree ddeg k]
    exact (nodePoly_monic ddeg k).coeff_natDegree
  rw [act_apply, nodePoly_natDegree, Finset.sum_range_succ, hc, one_mul, add_comm]
  simp only [denR]
  rw [Fin.sum_univ_eq_sum_range (fun i => (nodePoly ddeg k).coeff i * f (t + i))]

end NodePoly

/-! ### Row action of the network state matrix -/

private theorem networkStateMatrix_mulVec {N : ℕ} (ddeg ndeg : Fin N → ℕ)
    (den : (i : Fin N) → Fin (ddeg i) → ℝ) (num : (i : Fin N) → Fin (ndeg i + 1) → ℝ)
    (At W : Matrix (Fin N) (Fin N) ℝ) (x : (Σ i : Fin N, Fin (ddeg i)) → ℝ) (k : Fin N)
    (a : Fin (ddeg k)) :
    (networkStateMatrix ddeg ndeg den num At W *ᵥ x) ⟨k, a⟩ =
      ∑ b, nodalStateMatrix den k a b * x ⟨k, b⟩ + nodalInputMatrix k a 0 *
        ∑ k', (W * At) k k' * ∑ b, nodalOutputRow den num k' 0 b * x ⟨k', b⟩ := by
  simp only [Matrix.mulVec, dotProduct, networkStateMatrix, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib, Fintype.sum_sigma]
  congr 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      simp [Ne.symm hk']
    · simp
  · simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]

private theorem networkInputMatrix_apply {N P : ℕ} (ddeg : Fin N → ℕ)
    (B : Matrix (Fin N) (Fin P) ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (k : Fin N)
    (a : Fin (ddeg k)) (j : Fin P) :
    networkInputMatrix ddeg B W ⟨k, a⟩ j = nodalInputMatrix k a 0 * (W * B) k j := by
  simp only [networkInputMatrix, Matrix.of_apply, Matrix.mul_apply]

private theorem nodalStateMatrix_of_lt {N : ℕ} {ddeg : Fin N → ℕ}
    (den : (i : Fin N) → Fin (ddeg i) → ℝ) {k : Fin N} (a : Fin (ddeg k))
    (h : (a : ℕ) + 1 < ddeg k) (b : Fin (ddeg k)) :
    nodalStateMatrix den k a b = if (b : ℕ) = a + 1 then 1 else 0 := by
  rw [nodalStateMatrix, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem nodalStateMatrix_of_last {N : ℕ} {ddeg : Fin N → ℕ}
    (den : (i : Fin N) → Fin (ddeg i) → ℝ) {k : Fin N} (a : Fin (ddeg k))
    (h : (a : ℕ) + 1 = ddeg k) (b : Fin (ddeg k)) : nodalStateMatrix den k a b = -den k b := by
  rw [nodalStateMatrix, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem sum_shift_row {N : ℕ} {ddeg : Fin N → ℕ} {k : Fin N} (a : Fin (ddeg k))
    (h : (a : ℕ) + 1 < ddeg k) (y : Fin (ddeg k) → ℝ) :
    ∑ b : Fin (ddeg k), (if (b : ℕ) = a + 1 then (1 : ℝ) else 0) * y b = y ⟨a + 1, h⟩ := by
  rw [Finset.sum_eq_single ⟨a + 1, h⟩]
  · simp
  · intro b _ hb
    rw [ite_eq_right (fun hb' => hb (Fin.ext hb')), zero_mul]
  · simp

/-! ### Full rank from a nonzero square minor -/

private theorem rank_eq_of_det_sq {m : ℕ} (R : Matrix (Fin m) (Fin m × Fin 1) ℝ)
    (h : (R.submatrix id fun j => (j, 0)).det ≠ 0) : R.rank = m := by
  apply le_antisymm
  · simpa using R.rank_le_card_height
  · have := Matrix.rank_submatrix_le R id fun j => (j, (0 : Fin 1))
    rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at this
    exact this

/-! ### The companion form -/

section Companion

variable {N : ℕ} {ddeg : Fin N → ℕ} (den : (i : Fin N) → Fin (ddeg i) → ℝ)

private theorem companion_mulVec_of_lt {k : Fin N} (x : Fin (ddeg k) → ℝ) (a : Fin (ddeg k))
    (h : (a : ℕ) + 1 < ddeg k) : (nodalStateMatrix den k *ᵥ x) a = x ⟨a + 1, h⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [nodalStateMatrix_of_lt den a h]
  exact sum_shift_row a h x

private theorem companion_shift (k : Fin N) (v : Fin (ddeg k) → ℝ) (hk : 0 < ddeg k) :
    ∀ (a : ℕ) (ha : a < ddeg k) (t : ℕ),
      (nodalStateMatrix den k ^ t *ᵥ v) ⟨a, ha⟩ = (nodalStateMatrix den k ^ (t + a) *ᵥ v) ⟨0, hk⟩
  | 0, _, _ => rfl
  | a + 1, ha, t => by
    have h1 := companion_mulVec_of_lt den (nodalStateMatrix den k ^ t *ᵥ v) ⟨a, by omega⟩ ha
    rw [Matrix.mulVec_mulVec, ← pow_succ'] at h1
    refine h1.symm.trans ?_
    rw [companion_shift k v hk a (by omega) (t + 1), show t + 1 + a = t + (a + 1) by omega]

/-- The controller canonical form is controllable for every choice of coefficients. -/
private theorem companion_rank (k : Fin N) (hk : 0 < ddeg k) :
    (reachabilityMatrix (nodalStateMatrix den k) (nodalInputMatrix k) (ddeg k)).rank =
      ddeg k := by
  apply rank_eq_of_det_sq
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  apply hv0
  set ev : Fin (ddeg k) → ℝ := fun a => nodalInputMatrix k a 0 with hev
  have hy : ∀ t (ht : t < ddeg k),
      (nodalStateMatrix den k ^ t *ᵥ ev) ⟨0, hk⟩ = if t = ddeg k - 1 then 1 else 0 := by
    intro t ht
    have := companion_shift den k ev hk t ht 0
    rw [pow_zero, Matrix.one_mulVec, zero_add] at this
    rw [← this]
    simp [hev, nodalInputMatrix]
  have hv' : ∀ j < ddeg k, ∑ a, v a * (nodalStateMatrix den k ^ j *ᵥ ev) a = 0 := by
    intro j hj
    have := congrFun hv ⟨j, hj⟩
    simpa [Matrix.vecMul, dotProduct, reachabilityMatrix, hev, Matrix.mulVec, Matrix.mul_apply]
      using this
  suffices h : ∀ n, ∀ a : Fin (ddeg k), ddeg k - 1 - a = n → v a = 0 by
    funext a
    exact h _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha
    have h := hv' (ddeg k - 1 - a) (by omega)
    rw [Finset.sum_eq_single a] at h
    · rw [companion_shift den k ev hk a a.isLt, hy _ (by omega), ite_eq_left (by omega),
        mul_one] at h
      exact h
    · intro b _ hb
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hb) with hlt | hlt
      · rw [companion_shift den k ev hk b b.isLt, hy _ (by omega), ite_eq_right (by omega),
          mul_zero]
      · rw [ih (ddeg k - 1 - b) (by omega) b rfl, zero_mul]
    · simp

/-- Row `0` of the powers of the companion matrix. -/
private theorem companion_pow_row (k : Fin N) (hk : 0 < ddeg k) :
    ∀ j < ddeg k, ∀ a : Fin (ddeg k),
      (nodalStateMatrix den k ^ j) ⟨0, hk⟩ a = if (a : ℕ) = j then 1 else 0 := by
  intro j
  induction j with
  | zero =>
    intro _ a
    rw [pow_zero, Matrix.one_apply]
    simp only [Fin.ext_iff, eq_comm]
  | succ j ih =>
    intro hj a
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single ⟨j, by omega⟩]
    · rw [ih (by omega), ite_eq_left rfl, one_mul,
        nodalStateMatrix_of_lt den ⟨j, by omega⟩ hj]
    · intro b _ hb
      rw [ih (by omega), ite_eq_right (fun h => hb (Fin.ext h)), zero_mul]
    · simp

end Companion

/-! ### The witness network -/

section Witness

/-- The single input column attached to `D`. -/
private def inputD {N : ℕ} (D : Finset (Fin N)) : Matrix (Fin N) (Fin 1) ℝ :=
  Matrix.of fun i _ => if i ∈ D then 1 else 0

variable {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (D : Finset (Fin N)) (ddeg ndeg : Fin N → ℕ)

/-- Numerator coefficients of the one-parameter family: `1, ε, ε, …`. -/
private def numE (ε : ℝ) : (i : Fin N) → Fin (ndeg i + 1) → ℝ :=
  fun _ c => if (c : ℕ) = 0 then 1 else ε

variable {A D ddeg ndeg}

private theorem feedthrough_numE_zero (hord : ∀ i, 0 < ddeg i) (i : Fin N) :
    nodalFeedthrough ddeg ndeg (numE ndeg 0) i = 0 := by
  unfold nodalFeedthrough numE
  split_ifs with h1 h2
  · exfalso
    have := hord i
    rw [Fin.val_last] at h2
    omega
  · rfl
  · rfl

private theorem outputRow_zero (hord : ∀ i, 0 < ddeg i) (k : Fin N) (b : Fin (ddeg k)) :
    nodalOutputRow (denR ddeg) (numE ndeg 0) k 0 b = if (b : ℕ) = 0 then 1 else 0 := by
  rw [nodalOutputRow, Matrix.of_apply, feedthrough_numE_zero hord, zero_mul, sub_zero]
  unfold numE
  split_ifs <;> simp_all

/-- Observability of the nodal realizations at the witness parameter. -/
private theorem observability_det_zero (hord : ∀ i, 0 < ddeg i) (k : Fin N) :
    ((reachabilityMatrix (nodalStateMatrix (denR ddeg) k).transpose
      (nodalOutputRow (denR ddeg) (numE ndeg 0) k).transpose (ddeg k)).submatrix id
        fun j => (j, 0)).det ≠ 0 := by
  have h1 : (reachabilityMatrix (nodalStateMatrix (denR ddeg) k).transpose
      (nodalOutputRow (denR ddeg) (numE ndeg 0) k).transpose (ddeg k)).submatrix id
        (fun j => (j, 0)) = 1 := by
    ext a j
    simp only [Matrix.submatrix_apply, id, reachabilityMatrix, Matrix.of_apply,
      ← Matrix.transpose_pow, Matrix.mul_apply, Matrix.transpose_apply, outputRow_zero hord]
    rw [Finset.sum_eq_single ⟨0, hord k⟩]
    · rw [companion_pow_row _ k (hord k) j j.isLt, Matrix.one_apply]
      simp [Fin.ext_iff]
    · intro b _ hb
      rw [ite_eq_right (fun h => hb (Fin.ext h)), mul_zero]
    · simp
  rw [h1, Matrix.det_one]
  exact one_ne_zero

variable (A D ddeg ndeg)

/-- State matrix of the witness network (numerators `1`, no feedthrough for positive orders). -/
private noncomputable def witM :
    Matrix (Σ i : Fin N, Fin (ddeg i)) (Σ i : Fin N, Fin (ddeg i)) ℝ :=
  networkStateMatrix ddeg ndeg (denR ddeg) (numE ndeg 0) (forestA A D) 1

/-- Input vector of the witness network. -/
private noncomputable def witB : (Σ i : Fin N, Fin (ddeg i)) → ℝ :=
  fun s => networkInputMatrix ddeg (inputD D) 1 s 0

/-- First-state sequence of node `k` along the free response from the input vector. -/
private noncomputable def witSeq (hord : ∀ i, 0 < ddeg i) (k : Fin N) (t : ℕ) : ℝ :=
  (witM A D ddeg ndeg ^ t *ᵥ witB D ddeg) ⟨k, ⟨0, hord k⟩⟩

variable {A D ddeg ndeg}

private theorem witM_mulVec (hord : ∀ i, 0 < ddeg i) (x : (Σ i : Fin N, Fin (ddeg i)) → ℝ)
    (k : Fin N) (a : Fin (ddeg k)) :
    (witM A D ddeg ndeg *ᵥ x) ⟨k, a⟩ = ∑ b, nodalStateMatrix (denR ddeg) k a b * x ⟨k, b⟩ +
      nodalInputMatrix k a 0 * (if 0 < depth A D k then x ⟨par A D k, ⟨0, hord _⟩⟩ else 0) := by
  rw [witM, networkStateMatrix_mulVec, Matrix.one_mul]
  congr 2
  have hrow : ∀ k', ∑ b : Fin (ddeg k'),
      nodalOutputRow (denR ddeg) (numE ndeg 0) k' 0 b * x ⟨k', b⟩ = x ⟨k', ⟨0, hord k'⟩⟩ := by
    intro k'
    simp_rw [outputRow_zero hord]
    rw [Finset.sum_eq_single ⟨0, hord k'⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right (fun h => hb (Fin.ext h)), zero_mul]
    · simp
  simp_rw [hrow]
  exact forestA_sum k (fun k' => x ⟨k', ⟨0, hord k'⟩⟩)

private theorem witM_mulVec_of_lt (hord : ∀ i, 0 < ddeg i) (x : (Σ i : Fin N, Fin (ddeg i)) → ℝ)
    (k : Fin N) (a : Fin (ddeg k)) (h : (a : ℕ) + 1 < ddeg k) :
    (witM A D ddeg ndeg *ᵥ x) ⟨k, a⟩ = x ⟨k, ⟨a + 1, h⟩⟩ := by
  rw [witM_mulVec hord]
  simp_rw [nodalStateMatrix_of_lt _ a h]
  rw [sum_shift_row a h (fun b => x ⟨k, b⟩), nodalInputMatrix, Matrix.of_apply,
    ite_eq_right (by omega), zero_mul, add_zero]

private theorem witM_mulVec_of_last (hord : ∀ i, 0 < ddeg i)
    (x : (Σ i : Fin N, Fin (ddeg i)) → ℝ) (k : Fin N) (a : Fin (ddeg k))
    (h : (a : ℕ) + 1 = ddeg k) :
    (witM A D ddeg ndeg *ᵥ x) ⟨k, a⟩ = -∑ b, denR ddeg k b * x ⟨k, b⟩ +
      (if 0 < depth A D k then x ⟨par A D k, ⟨0, hord _⟩⟩ else 0) := by
  rw [witM_mulVec hord]
  simp_rw [nodalStateMatrix_of_last _ a h]
  rw [nodalInputMatrix, Matrix.of_apply, ite_eq_left (by omega), one_mul]
  simp [neg_mul, Finset.sum_neg_distrib]

private theorem witM_pow_succ (t : ℕ) (v : (Σ i : Fin N, Fin (ddeg i)) → ℝ) :
    witM A D ddeg ndeg ^ (t + 1) *ᵥ v = witM A D ddeg ndeg *ᵥ (witM A D ddeg ndeg ^ t *ᵥ v) := by
  rw [pow_succ', Matrix.mulVec_mulVec]

private theorem witM_shift (hord : ∀ i, 0 < ddeg i) (k : Fin N) :
    ∀ (a : ℕ) (ha : a < ddeg k) (t : ℕ),
      (witM A D ddeg ndeg ^ t *ᵥ witB D ddeg) ⟨k, ⟨a, ha⟩⟩ = witSeq A D ddeg ndeg hord k (t + a)
  | 0, _, _ => rfl
  | a + 1, ha, t => by
    have h1 := witM_mulVec_of_lt (A := A) (D := D) (ndeg := ndeg) hord
      (witM A D ddeg ndeg ^ t *ᵥ witB D ddeg) k ⟨a, by omega⟩ ha
    rw [← witM_pow_succ] at h1
    refine h1.symm.trans ?_
    rw [witM_shift hord k a (by omega) (t + 1), show t + 1 + a = t + (a + 1) by omega]

private theorem witM_shift' (hord : ∀ i, 0 < ddeg i) (k : Fin N) (b : Fin (ddeg k)) (t : ℕ) :
    (witM A D ddeg ndeg ^ t *ᵥ witB D ddeg) ⟨k, b⟩ = witSeq A D ddeg ndeg hord k (t + b) :=
  witM_shift hord k b b.isLt t

private theorem witSeq_rec (hord : ∀ i, 0 < ddeg i) (k : Fin N) :
    act (nodePoly ddeg k) (witSeq A D ddeg ndeg hord k) =
      if 0 < depth A D k then witSeq A D ddeg ndeg hord (par A D k) else 0 := by
  funext t
  rw [act_nodePoly]
  have hlast : (ddeg k - 1) + 1 = ddeg k := Nat.sub_add_cancel (hord k)
  have h1 : witSeq A D ddeg ndeg hord k (t + ddeg k) =
      (witM A D ddeg ndeg ^ (t + 1) *ᵥ witB D ddeg) ⟨k, ⟨ddeg k - 1, by omega⟩⟩ := by
    rw [witM_shift hord k _ _ (t + 1), show t + 1 + (ddeg k - 1) = t + ddeg k by omega]
  rw [h1, witM_pow_succ, witM_mulVec_of_last hord _ k _ hlast]
  simp only [witM_shift' hord]
  split_ifs <;> simp only [Pi.zero_apply, add_zero] <;> ring

private theorem witSeq_window (hord : ∀ i, 0 < ddeg i) (hup : IsUpstreamSet A ↑D) (k : Fin N)
    (t : ℕ) (ht : t < ddeg k) :
    witSeq A D ddeg ndeg hord k t = if t + 1 = ddeg k ∧ depth A D k = 0 then 1 else 0 := by
  have h := witM_shift (A := A) (D := D) (ndeg := ndeg) hord k t ht 0
  rw [zero_add, pow_zero, Matrix.one_mulVec] at h
  rw [← h, witB, networkInputMatrix_apply, Matrix.one_mul, nodalInputMatrix, Matrix.of_apply]
  by_cases h1 : t + 1 = ddeg k <;> by_cases h2 : k ∈ D <;>
    simp [h1, h2, inputD, depth_eq_zero_iff hup] <;> omega

/-- **Controllability of the witness network.** -/
private theorem witness_independent (hord : ∀ i, 0 < ddeg i) (hup : IsUpstreamSet A ↑D)
    (w : (Σ i : Fin N, Fin (ddeg i)) → ℝ)
    (hw : ∀ t, ∑ s, w s * (witM A D ddeg ndeg ^ t *ᵥ witB D ddeg) s = 0) : w = 0 := by
  have hpar : ∀ k, 0 < depth A D k → depth A D (par A D k) + 1 = depth A D k :=
    fun k hk => (par_spec hup hk).1
  have hzero := forest_independent (nodePoly ddeg) (witSeq A D ddeg ndeg hord) hpar
    (nodePoly_monic ddeg) (fun k => by rw [nodePoly_natDegree]; exact hord k)
    (nodePoly_coprime ddeg) (witSeq_rec hord)
    (fun k t ht => by
      rw [nodePoly_natDegree] at ht ⊢
      exact witSeq_window hord hup k t ht)
    (fun k => ∑ a : Fin (ddeg k), C (w ⟨k, a⟩) * X ^ (a : ℕ))
    (fun k => by
      rw [degree_eq_natDegree (nodePoly_monic ddeg k).ne_zero, nodePoly_natDegree]
      exact degree_sum_fin_lt _)
    (by
      funext t
      rw [Finset.sum_apply, Pi.zero_apply, ← hw t, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [act_sum_poly, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [act_C_mul_X_pow, witM_shift' hord])
  funext s
  obtain ⟨k, a⟩ := s
  have := congrArg (fun p => p.coeff a) (hzero k)
  simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using this

end Witness

/-! ### Square Kalman minors and evaluation -/

/-- Square part of the single-input Kalman matrix after reindexing the states by `e`. -/
private noncomputable def kalmanSq {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n) (M : Matrix ι ι R) (B : Matrix ι (Fin 1) R) :
    Matrix (Fin n) (Fin n) R :=
  (reachabilityMatrix (M.submatrix e.symm e.symm) (B.submatrix e.symm id) n).submatrix id
    fun j => (j, 0)

private theorem reachabilityMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n m N : ℕ} (M : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) :
    (reachabilityMatrix M B N).map f = reachabilityMatrix (M.map f) (B.map f) N := by
  ext i c
  obtain ⟨j, a⟩ := c
  change f ((M ^ (j : ℕ) * B) i a) = ((M.map f) ^ (j : ℕ) * B.map f) i a
  rw [← Matrix.map_pow, ← Matrix.map_mul, Matrix.map_apply]

private theorem kalmanSq_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n) (M : Matrix ι ι R)
    (B : Matrix ι (Fin 1) R) : (kalmanSq e M B).map f = kalmanSq e (M.map f) (B.map f) := by
  rw [kalmanSq, kalmanSq, ← Matrix.submatrix_map, reachabilityMatrix_map, Matrix.submatrix_map,
    Matrix.submatrix_map]

private theorem eval_det {n : ℕ} (ε : ℝ) (K : Matrix (Fin n) (Fin n) ℝ[X]) :
    K.det.eval ε = (K.map (eval ε)).det := by
  have := RingHom.map_det (evalRingHom ε) K
  simpa using this

private theorem submatrix_pow_equiv' {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [CommSemiring R] (M : Matrix ι ι R) (e : κ ≃ ι) (t : ℕ) :
    M.submatrix e e ^ t = (M ^ t).submatrix e e := by
  induction t with
  | zero => simp [Matrix.submatrix_one_equiv]
  | succ t ih => rw [pow_succ, ih, Matrix.submatrix_mul_equiv, pow_succ]

/-- A nonzero square Kalman minor follows from independence of the free-response rows. -/
private theorem kalmanSq_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : ι ≃ Fin n) (M : Matrix ι ι ℝ) (B : Matrix ι (Fin 1) ℝ)
    (hind : ∀ w : ι → ℝ, (∀ t, ∑ s, w s * (M ^ t *ᵥ fun s => B s 0) s = 0) → w = 0) :
    (kalmanSq e M B).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hcols : ∀ c, v ⬝ᵥ (reachabilityMatrix (M.submatrix e.symm e.symm)
      (B.submatrix e.symm id) n).col c = 0 := by
    rintro ⟨j, a⟩
    have := congrFun hv j
    rw [Fin.fin_one_eq_zero a]
    simpa [kalmanSq, Matrix.vecMul, dotProduct, Matrix.col] using this
  have hspan : ∀ u ∈ Submodule.span ℝ (Set.range (reachabilityMatrix
      (M.submatrix e.symm e.symm) (B.submatrix e.symm id) n).col), v ⬝ᵥ u = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      exact hcols c
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
  have hall : ∀ t, v ⬝ᵥ ((M.submatrix e.symm e.symm) ^ t * B.submatrix e.symm id).col 0 = 0 := by
    intro t
    apply hspan
    rw [← (discrete_reachability_and_null_controllability_of_field (M.submatrix e.symm e.symm)
      (B.submatrix e.symm id)).2.2.2.2.2.2.1 (max n (t + 1)) (le_max_left _ _)]
    exact Submodule.subset_span ⟨(⟨t, by omega⟩, 0), rfl⟩
  apply hv0
  have hw := hind (fun s => v (e s)) (fun t => by
    have := hall t
    rw [submatrix_pow_equiv', Matrix.submatrix_mul_equiv] at this
    simp only [dotProduct, Matrix.col] at this
    rw [← this, ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct])
  funext i
  have := congrFun hw (e.symm i)
  simpa using this

/-! ### The one-parameter family of realizations -/

section Family

variable {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (D : Finset (Fin N)) (ddeg ndeg : Fin N → ℕ)

/-- Polynomial numerator coefficients `1, X, X, …`. -/
private noncomputable def numP : (i : Fin N) → Fin (ndeg i + 1) → ℝ[X] :=
  fun _ c => if (c : ℕ) = 0 then 1 else X

/-- Polynomial feedthrough gain. -/
private noncomputable def gamP (i : Fin N) : ℝ[X] :=
  if _ : ndeg i = ddeg i then numP ndeg i (Fin.last (ndeg i)) else 0

/-- Polynomial output row. -/
private noncomputable def outP (i : Fin N) : Matrix (Fin 1) (Fin (ddeg i)) ℝ[X] :=
  Matrix.of fun _ a =>
    (if h : (a : ℕ) ≤ ndeg i then numP ndeg i ⟨a, Nat.lt_succ_of_le h⟩ else 0) -
      gamP ddeg ndeg i * C (denR ddeg i a)

/-- Number of terms of the Neumann series resolving the feedthrough loop. -/
private noncomputable def nT : ℕ := Finset.univ.sup (depth A D) + 1

/-- Resolvent of the feedthrough loop at the parameter `ε`. -/
private noncomputable def WE (ε : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ j ∈ Finset.range (nT A D),
    (forestA A D * Matrix.diagonal (nodalFeedthrough ddeg ndeg (numE ndeg ε))) ^ j

/-- Polynomial resolvent of the feedthrough loop. -/
private noncomputable def WP : Matrix (Fin N) (Fin N) ℝ[X] :=
  ∑ j ∈ Finset.range (nT A D), ((forestA A D).map C * Matrix.diagonal (gamP ddeg ndeg)) ^ j

/-- Polynomial network state matrix. -/
private noncomputable def MP :
    Matrix (Σ i : Fin N, Fin (ddeg i)) (Σ i : Fin N, Fin (ddeg i)) ℝ[X] :=
  Matrix.of fun s t =>
    C (if h : s.1 = t.1 then
      nodalStateMatrix (denR ddeg) s.1 s.2 (cast (congrArg (fun j => Fin (ddeg j)) h.symm) t.2)
      else 0) +
      C (nodalInputMatrix s.1 s.2 0) *
        ∑ l, WP A D ddeg ndeg s.1 l * C (forestA A D l t.1) * outP ddeg ndeg t.1 0 t.2

/-- Polynomial network input matrix. -/
private noncomputable def BP : Matrix (Σ i : Fin N, Fin (ddeg i)) (Fin 1) ℝ[X] :=
  Matrix.of fun s j =>
    C (nodalInputMatrix s.1 s.2 0) * ∑ l, WP A D ddeg ndeg s.1 l * C (inputD D l j)

/-- Polynomial observability minor of node `k`. -/
private noncomputable def OP (k : Fin N) : Matrix (Fin (ddeg k)) (Fin (ddeg k)) ℝ[X] :=
  (reachabilityMatrix ((nodalStateMatrix (denR ddeg) k).transpose.map C)
    (outP ddeg ndeg k).transpose (ddeg k)).submatrix id fun j => (j, 0)

variable {A D ddeg ndeg}

private theorem eval_numP (ε : ℝ) (i : Fin N) (c : Fin (ndeg i + 1)) :
    (numP ndeg i c).eval ε = numE ndeg ε i c := by
  unfold numP numE
  split_ifs <;> simp

private theorem eval_gamP (ε : ℝ) (i : Fin N) :
    (gamP ddeg ndeg i).eval ε = nodalFeedthrough ddeg ndeg (numE ndeg ε) i := by
  unfold gamP nodalFeedthrough
  split_ifs <;> simp [eval_numP]

private theorem eval_outP (ε : ℝ) (i : Fin N) (r : Fin 1) (a : Fin (ddeg i)) :
    (outP ddeg ndeg i r a).eval ε = nodalOutputRow (denR ddeg) (numE ndeg ε) i r a := by
  simp only [outP, nodalOutputRow, Matrix.of_apply]
  split_ifs <;> simp [eval_numP, eval_gamP]

private theorem map_WP (ε : ℝ) : (WP A D ddeg ndeg).map (eval ε) = WE A D ddeg ndeg ε := by
  have key : ∀ M : Matrix (Fin N) (Fin N) ℝ[X], M.map (eval ε) = (evalRingHom ε).mapMatrix M :=
    fun _ => rfl
  have h : (evalRingHom ε).mapMatrix ((forestA A D).map C * Matrix.diagonal (gamP ddeg ndeg)) =
      forestA A D * Matrix.diagonal (nodalFeedthrough ddeg ndeg (numE ndeg ε)) := by
    ext i l
    rw [← key, Matrix.map_apply, Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.map_apply,
      eval_mul, eval_C, eval_gamP]
  rw [key, WP, map_sum]
  simp_rw [map_pow, h]
  rfl

private theorem eval_WP (ε : ℝ) (i l : Fin N) :
    (WP A D ddeg ndeg i l).eval ε = WE A D ddeg ndeg ε i l := by
  rw [← map_WP ε]
  rfl

private theorem map_MP (ε : ℝ) : (MP A D ddeg ndeg).map (eval ε) =
    networkStateMatrix ddeg ndeg (denR ddeg) (numE ndeg ε) (forestA A D) (WE A D ddeg ndeg ε) := by
  ext s t
  simp only [Matrix.map_apply, MP, networkStateMatrix, Matrix.of_apply, eval_add, eval_mul,
    eval_C, eval_finsetSum, eval_WP, eval_outP]

private theorem map_BP (ε : ℝ) : (BP A D ddeg ndeg).map (eval ε) =
    networkInputMatrix ddeg (inputD D) (WE A D ddeg ndeg ε) := by
  ext s j
  simp only [Matrix.map_apply, BP, networkInputMatrix, Matrix.of_apply, eval_mul, eval_C,
    eval_finsetSum, eval_WP]

private theorem map_OP (ε : ℝ) (k : Fin N) : (OP ddeg ndeg k).map (eval ε) =
    (reachabilityMatrix (nodalStateMatrix (denR ddeg) k).transpose
      (nodalOutputRow (denR ddeg) (numE ndeg ε) k).transpose (ddeg k)).submatrix id
        fun j => (j, 0) := by
  have h1 : ((nodalStateMatrix (denR ddeg) k).transpose.map C).map (evalRingHom ε) =
      (nodalStateMatrix (denR ddeg) k).transpose := by
    ext a b
    simp
  have h2 : (outP ddeg ndeg k).transpose.map (evalRingHom ε) =
      (nodalOutputRow (denR ddeg) (numE ndeg ε) k).transpose := by
    ext a r
    simp [eval_outP]
  change ((reachabilityMatrix _ _ _).submatrix _ _).map (evalRingHom ε) = _
  rw [← Matrix.submatrix_map, reachabilityMatrix_map, h1, h2]

private theorem WE_zero (hord : ∀ i, 0 < ddeg i) : WE A D ddeg ndeg 0 = 1 := by
  have h : nodalFeedthrough ddeg ndeg (numE ndeg 0) = 0 := funext (feedthrough_numE_zero hord)
  rw [WE, h, nT, Finset.sum_range_succ']
  simp

/-- A parameter at which the network minor and all nodal observability minors are nonzero. -/
private theorem exists_good_eps (hord : ∀ i, 0 < ddeg i) (hup : IsUpstreamSet A ↑D) :
    ∃ ε : ℝ, ε ≠ 0 ∧
      (kalmanSq (stateEquiv ddeg)
        (networkStateMatrix ddeg ndeg (denR ddeg) (numE ndeg ε) (forestA A D)
          (WE A D ddeg ndeg ε))
        (networkInputMatrix ddeg (inputD D) (WE A D ddeg ndeg ε))).det ≠ 0 ∧
      ∀ k, ((reachabilityMatrix (nodalStateMatrix (denR ddeg) k).transpose
        (nodalOutputRow (denR ddeg) (numE ndeg ε) k).transpose (ddeg k)).submatrix id
          fun j => (j, 0)).det ≠ 0 := by
  have hK : ∀ ε, (kalmanSq (stateEquiv ddeg) (MP A D ddeg ndeg) (BP A D ddeg ndeg)).det.eval ε =
      (kalmanSq (stateEquiv ddeg)
        (networkStateMatrix ddeg ndeg (denR ddeg) (numE ndeg ε) (forestA A D)
          (WE A D ddeg ndeg ε))
        (networkInputMatrix ddeg (inputD D) (WE A D ddeg ndeg ε))).det := by
    intro ε
    rw [eval_det, ← map_MP ε, ← map_BP ε]
    exact congrArg Matrix.det (kalmanSq_map (evalRingHom ε) _ _ _)
  have hO : ∀ ε k, (OP ddeg ndeg k).det.eval ε =
      ((reachabilityMatrix (nodalStateMatrix (denR ddeg) k).transpose
        (nodalOutputRow (denR ddeg) (numE ndeg ε) k).transpose (ddeg k)).submatrix id
          fun j => (j, 0)).det := by
    intro ε k
    rw [eval_det, map_OP]
  have hK0 : (kalmanSq (stateEquiv ddeg) (MP A D ddeg ndeg) (BP A D ddeg ndeg)).det.eval 0 ≠ 0 := by
    rw [hK, WE_zero hord]
    exact kalmanSq_det_ne_zero _ _ _ (witness_independent hord hup)
  have hO0 : ∀ k, (OP ddeg ndeg k).det.eval 0 ≠ 0 := fun k => by
    rw [hO]
    exact observability_det_zero hord k
  set Q := X * (kalmanSq (stateEquiv ddeg) (MP A D ddeg ndeg) (BP A D ddeg ndeg)).det *
    ∏ k, (OP ddeg ndeg k).det with hQ
  have hQ0 : Q ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero X_ne_zero fun h => hK0 (by rw [h, eval_zero])) ?_
    exact Finset.prod_ne_zero_iff.2 fun k _ h => hO0 k (by rw [h, eval_zero])
  obtain ⟨ε, hε⟩ : ∃ ε, Q.eval ε ≠ 0 := by
    by_contra hcon
    exact hQ0 (Polynomial.funext fun r => by
      rw [eval_zero]
      by_contra hr
      exact hcon ⟨r, hr⟩)
  rw [hQ, eval_mul, eval_mul, eval_X, eval_prod] at hε
  refine ⟨ε, left_ne_zero_of_mul (left_ne_zero_of_mul hε), ?_, fun k => ?_⟩
  · rw [← hK]
    exact right_ne_zero_of_mul (left_ne_zero_of_mul hε)
  · rw [← hO]
    exact (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hε)) k (Finset.mem_univ k)

end Family

/-! ### Necessity of upstream attachment -/

/-- If `W` right-inverts `1 - Atilde * diag γ` and `V` is closed under predecessors in `Atilde`,
then `W` maps vectors vanishing on `V` to vectors vanishing on `V`. -/
private theorem resolvent_preserves {N : ℕ} (At W : Matrix (Fin N) (Fin N) ℝ) (γ : Fin N → ℝ)
    (hW : (1 - At * Matrix.diagonal γ) * W = 1) (V : Fin N → Prop)
    (hV : ∀ i k, V i → At i k ≠ 0 → V k) (y : Fin N → ℝ) (hy : ∀ i, V i → y i = 0) :
    ∀ i, V i → (W *ᵥ y) i = 0 := by
  classical
  set T := 1 - At * Matrix.diagonal γ with hT
  have hTo : ∀ i l, V i → ¬ V l → T i l = 0 := by
    intro i l hi hl
    have hil : i ≠ l := fun h => hl (h ▸ hi)
    have hA : At i l = 0 := by
      by_contra h
      exact hl (hV i l hi h)
    rw [hT, Matrix.sub_apply, Matrix.one_apply_ne hil, Matrix.mul_diagonal, hA, zero_mul, sub_zero]
  have hsplit : ∀ (i : {i // V i}) (f : Fin N → ℝ),
      ∑ l, T i l * f l = ∑ l : {l // V l}, T i l * f l := by
    intro i f
    have h0 : ∑ l : {l // ¬ V l}, T i l * f l = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [hTo i l i.2 l.2, zero_mul]
    rw [← Fintype.sum_subtype_add_sum_subtype V (fun l => T i l * f l), h0, add_zero]
  let TV : Matrix {i // V i} {i // V i} ℝ := fun i j => T i j
  let WV : Matrix {i // V i} {i // V i} ℝ := fun i j => W i j
  have hTW : TV * WV = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    change ∑ l : {l // V l}, T i l * W l j = _
    rw [← hsplit i (fun l => W l j), ← Matrix.mul_apply, hW]
    by_cases h : i = j
    · subst h
      simp
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun h' => h (Subtype.ext h'))]
  have hWT : WV * TV = 1 := mul_eq_one_comm.1 hTW
  have hTz : T *ᵥ (W *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
  have hzV : TV *ᵥ (fun i => (W *ᵥ y) i) = 0 := by
    funext i
    have h := congrFun hTz i
    simp only [Matrix.mulVec, dotProduct] at h
    rw [hsplit i, hy i i.2] at h
    exact h
  have hz : (fun i : {i // V i} => (W *ᵥ y) i) = 0 := by
    rw [← Matrix.one_mulVec (fun i : {i // V i} => (W *ᵥ y) i), ← hWT, ← Matrix.mulVec_mulVec,
      hzV, Matrix.mulVec_zero]
  intro i hi
  exact congrFun hz ⟨i, hi⟩

/-- When all nodes have positive dynamic order, any input matrix with a controllable
realization drives an upstream set. -/
private theorem necessity {N P : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (ddeg ndeg : Fin N → ℕ)
    (hord : ∀ i, 0 < ddeg i) (B : Matrix (Fin N) (Fin P) ℝ)
    (hB : HasNodalControllableRealization A ddeg ndeg B) :
    IsUpstreamSet A {i | ∃ j, B i j ≠ 0} := by
  classical
  obtain ⟨den, num, At, W, -, -, hAt, hW, -, -, hrank⟩ := hB
  by_contra hnot
  obtain ⟨j0, hj0⟩ : ∃ j0, ¬ ∃ d ∈ {i | ∃ j, B i j ≠ 0},
      Relation.ReflTransGen (fun k i => A i k ≠ 0) d j0 := by
    by_contra h
    exact hnot fun j => not_not.1 (not_exists.1 h j)
  set V : Fin N → Prop := fun j => ¬ ∃ d ∈ {i | ∃ j, B i j ≠ 0},
    Relation.ReflTransGen (fun k i => A i k ≠ 0) d j with hVdef
  have hVB : ∀ j, ∀ i, V i → B i j = 0 := fun j i hi => by
    by_contra h
    exact hi ⟨i, ⟨j, h⟩, Relation.ReflTransGen.refl⟩
  have hVA : ∀ i k, V i → At i k ≠ 0 → V k := fun i k hi hk hUk => by
    obtain ⟨d, hd, hpath⟩ := hUk
    exact hi ⟨d, hd, hpath.tail fun h => hk (hAt i k h)⟩
  set M := networkStateMatrix ddeg ndeg den num At W with hM
  set Bn := networkInputMatrix ddeg B W with hBn
  have hinv : ∀ (t : ℕ) (s : Σ i : Fin N, Fin (ddeg i)) (j : Fin P), V s.1 →
      (M ^ t * Bn) s j = 0 := by
    intro t
    induction t with
    | zero =>
      rintro ⟨k, a⟩ j hk
      rw [pow_zero, Matrix.one_mul, hBn, networkInputMatrix_apply, Matrix.mul_apply]
      have := resolvent_preserves At W _ hW V hVA (fun l => B l j) (hVB j) k hk
      simp only [Matrix.mulVec, dotProduct] at this
      rw [this, mul_zero]
    | succ t ih =>
      rintro ⟨k, a⟩ j hk
      have hpow : M ^ (t + 1) * Bn = M * (M ^ t * Bn) := by rw [pow_succ', Matrix.mul_assoc]
      rw [hpow]
      change (M *ᵥ fun u => (M ^ t * Bn) u j) ⟨k, a⟩ = 0
      rw [hM, networkStateMatrix_mulVec, Finset.sum_eq_zero (fun b _ => by
        rw [ih ⟨k, b⟩ j hk, mul_zero]), zero_add]
      set y : Fin N → ℝ := fun k' =>
        ∑ b, nodalOutputRow den num k' 0 b * (M ^ t * Bn) ⟨k', b⟩ j with hy
      have hyV : ∀ k', V k' → y k' = 0 := fun k' hk' =>
        Finset.sum_eq_zero fun b _ => by rw [ih ⟨k', b⟩ j hk', mul_zero]
      have hAy : ∀ i, V i → (At *ᵥ y) i = 0 := fun i hi => by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun k' _ => ?_
        by_cases h : At i k' = 0
        · rw [h, zero_mul]
        · rw [hyV k' (hVA i k' hi h), mul_zero]
      have := resolvent_preserves At W _ hW V hVA _ hAy k hk
      rw [Matrix.mulVec_mulVec] at this
      change nodalInputMatrix k a 0 * ((W * At) *ᵥ y) k = 0
      rw [this, mul_zero]
  set e := stateEquiv ddeg
  set s0 : Σ i : Fin N, Fin (ddeg i) := ⟨j0, ⟨0, hord j0⟩⟩
  obtain ⟨u, hu⟩ := (Matrix.mulVec_surjective_iff_rank_eq_card (M := reachabilityMatrix
    (M.submatrix e.symm e.symm) (Bn.submatrix e.symm id) (totalStates ddeg))).2
    (by rw [hrank, Fintype.card_fin]) (Pi.single (e s0) 1)
  have h1 := congrFun hu (e s0)
  rw [Pi.single_eq_same, Matrix.mulVec, dotProduct, Finset.sum_eq_zero] at h1
  · exact zero_ne_one h1
  · rintro ⟨t, j⟩ _
    change ((M.submatrix e.symm e.symm) ^ (t : ℕ) * Bn.submatrix e.symm id) (e s0) j *
      u (t, j) = 0
    rw [submatrix_pow_equiv', Matrix.submatrix_mul_equiv, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    exact mul_eq_zero_of_left (hinv t s0 j hj0) _

/-- **One input at the upstream set** (Cowan et al., Proposition 2). For any finite nonempty
directed network where each node is a single-input single-output system with a proper
rational transfer function of positive dynamic order, a controllable realization exists
with one independent input connected to a minimum upstream set `D`, and one is the least
such number of inputs. Moreover, any controllable input matrix drives an upstream set, so
upstream attachment is necessary.

`ddeg` and `ndeg` record the denominator and numerator degrees (`deg d_i`, `deg n_i`);
`hproper` is properness (`deg n_i ≤ deg d_i`) and `hord` is positive dynamic order
(`deg d_i ≥ 1`), which rules out stateless constant-transfer-function nodes and restores
necessity. Each node carries the `ddeg i` states of a minimal realization of its transfer
function in controller canonical form with free nonzero polynomial coefficients, coupled
through the structural weights of `A` as in `HasNodalControllableRealization`. The
hypothesis `0 < N` makes explicit the nonempty-network condition.

Source: N. J. Cowan, E. J. Chastain, D. A. Vilhena, J. S. Freudenberg, C. T. Bergstrom,
"Nodal dynamics, not degree distributions, determine the structural controllability of complex
networks", PLoS ONE 7(6) (2012), e38398, Definition 1, Proposition 2, Equation (5) and Figure 1,
https://doi.org/10.1371/journal.pone.0038398. -/
public theorem singleInput_upstreamStructuralControllability {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ)
    (ddeg ndeg : Fin N → ℕ)
    (hproper : ∀ i, ndeg i ≤ ddeg i)
    (hord : ∀ i, 0 < ddeg i)
    (D : Finset (Fin N))
    (hD : IsMinimumUpstreamSet A D) :
    HasNodalControllableRealization A ddeg ndeg
      (fun i (_ : Fin 1) => if i ∈ D then 1 else 0) ∧
      IsLeast {P : ℕ | ∃ B : Matrix (Fin N) (Fin P) ℝ,
        HasNodalControllableRealization A ddeg ndeg B} 1 ∧
      (∀ (P : ℕ) (B : Matrix (Fin N) (Fin P) ℝ),
        HasNodalControllableRealization A ddeg ndeg B →
          IsUpstreamSet A {i | ∃ j, B i j ≠ 0})
    := by
  have _hp := hproper
  have hup := hD.1
  have hreal : HasNodalControllableRealization A ddeg ndeg
      (fun i (_ : Fin 1) => if i ∈ D then 1 else 0) := by
    obtain ⟨ε, hε, hK, hO⟩ := exists_good_eps (A := A) (D := D) (ndeg := ndeg) hord hup
    refine ⟨denR ddeg, numE ndeg ε, forestA A D, WE A D ddeg ndeg ε, denR_ne_zero ddeg, ?_,
      forestA_support hup, forest_rightInverse hup _, fun i => companion_rank _ i (hord i),
      fun i => rank_eq_of_det_sq _ (hO i), rank_eq_of_det_sq _ hK⟩
    intro i c
    unfold numE
    split_ifs
    · exact one_ne_zero
    · exact hε
  refine ⟨hreal, ⟨⟨_, hreal⟩, fun P hP => ?_⟩, fun P B hB => necessity A ddeg ndeg hord B hB⟩
  obtain ⟨B, den, num, At, W, -, -, -, -, -, -, hrank⟩ := hP
  rcases Nat.eq_zero_or_pos P with rfl | hpos
  · exfalso
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have htot : 0 < totalStates ddeg := Finset.sum_pos (fun i _ => hord i) Finset.univ_nonempty
    have h0 : ∀ K : Matrix (Fin (totalStates ddeg)) (Fin (totalStates ddeg) × Fin 0) ℝ,
        K.rank = 0 := fun K => Nat.le_zero.1 (by simpa using K.rank_le_card_width)
    rw [h0] at hrank
    omega
  · exact hpos

end WantedExt.Biology.SingleInputUpstreamControllabilityWanted
