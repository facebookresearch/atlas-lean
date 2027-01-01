/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Interval.Set.Nat
public import MathlibExt.Dynamics.UlamDiscretization
public import MathlibExt.Geometry.Polytope.MomentCurve
public import MathlibExt.Topology.Homotopy.PathOpenCoverGrid

/-!
# Interval families for moment-curve decoupling

The grid selects separated parameter intervals. Each may be subdivided into equal closed
intervals or covered by intervals with a uniform bound on the overlap.
-/

@[expose] public section

open Set MathlibExt.Geometry.Polytope

namespace MathlibExt.Analysis

/-- For $n ≥ 2$ and $K ≥ 2n!$, choose $n!$ nonadjacent slots among $K$ equal intervals
in $[0,1]$. The scale $0 < δ ≤ 1$ and real exponent $q$ satisfy $δ^q ≤ 1/K$. -/
structure MomentCurveGrid where
  n : ℕ
  two_le : 2 ≤ n
  K : ℕ
  two_mul_factorial_le : 2 * n.factorial ≤ K
  slot : Fin n.factorial → Fin K
  separated : ∀ i j, i ≠ j → 2 ≤ Nat.dist (slot i).val (slot j).val
  δ : ℝ
  q : ℝ
  scale : δ ∈ Ioc (0 : ℝ) 1
  fits : δ ^ q ≤ 1 / (K : ℝ)

namespace MomentCurveGrid

variable (g : MomentCurveGrid)

/-- The closed parameter interval in the selected slot. -/
noncomputable def interval (i : Fin g.n.factorial) : Set ℝ :=
  Icc ((g.slot i).val / (g.K : ℝ)) (((g.slot i).val + 1 : ℝ) / g.K)

/-- The arc traced by the moment curve on the selected interval. -/
noncomputable def arc (i : Fin g.n.factorial) : Set (EuclideanSpace ℝ (Fin g.n)) :=
  momentCurve g.n '' g.interval i

/-- The common length of the subintervals. -/
noncomputable def length : ℝ := g.δ ^ g.q

/-- The point reached after $j$ steps of length $δ^q$ from the left endpoint. -/
noncomputable def endpoint (i : Fin g.n.factorial) (j : ℕ) : ℝ :=
  (g.slot i).val / (g.K : ℝ) + j * g.length

/-- The closed interval between steps $j$ and $j+1$, with indices starting at zero. -/
noncomputable def piece (i : Fin g.n.factorial) (j : ℕ) : Set ℝ :=
  Icc (g.endpoint i j) (g.endpoint i (j + 1))

/-- Each family consists of the first $N$ consecutive pieces, where $N = 1/(Kδ^q)$
is a positive integer. -/
def IsSubdivision (N : ℕ) (J : Fin g.n.factorial → Set (Set ℝ)) : Prop :=
  0 < N ∧ (N : ℝ) = 1 / (g.K * g.length) ∧ ∀ i, J i = g.piece i '' Iio N

/-- Each family covers its parameter interval by subintervals of length $δ^q$.
A single natural number bounds the multiplicity at every point of every interval.
Cover members need not be closed. -/
def IsCover (J : Fin g.n.factorial → Set (Set ℝ)) : Prop :=
  ∃ B : ℕ, ∀ i,
    (∀ U ∈ J i, U ⊆ g.interval i ∧ U.OrdConnected ∧ Metric.diam U = g.length) ∧
    ∀ x ∈ g.interval i, {U ∈ J i | x ∈ U}.Nonempty ∧ {U ∈ J i | x ∈ U}.encard ≤ B

private theorem strictMono_endpoint (i : Fin g.n.factorial) : StrictMono (g.endpoint i) :=
  fun _ _ h => add_lt_add_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (Real.rpow_pos_of_pos g.scale.1 g.q)) _

/-- The selected interval is bounded by successive points of the uniform grid on $[0,1]$.
At both indices `unitInterval.uniformGrid_val_of_le` gives the untruncated quotient. -/
theorem interval_eq_Icc_uniformGrid (i : Fin g.n.factorial) :
    g.interval i = Icc (unitInterval.uniformGrid g.K (g.slot i).val : ℝ)
      (unitInterval.uniformGrid g.K ((g.slot i).val + 1) : ℝ) := by
  have hK := (g.slot i).pos
  rw [interval, unitInterval.uniformGrid_val_of_le hK (g.slot i).isLt.le,
    unitInterval.uniformGrid_val_of_le hK (g.slot i).isLt, Nat.cast_add_one]

/-- Each selected interval lies in the parameter domain of the moment curve,
by `Set.Icc_subset_Icc` and the bounds on the uniform grid. -/
theorem interval_subset (i : Fin g.n.factorial) : g.interval i ⊆ Icc 0 1 := by
  rw [g.interval_eq_Icc_uniformGrid i]
  exact Icc_subset_Icc (unitInterval.uniformGrid _ _).property.1
    (unitInterval.uniformGrid _ _).property.2

/-- For $K = m + 1$ the selected interval is the closure of the corresponding Ulam cell.
Taking the closure includes the right endpoint even for a nonfinal cell. -/
theorem interval_eq_closure_cell {m : ℕ} (hK : g.K = m + 1) (i : Fin g.n.factorial) :
    g.interval i = closure (Dynamics.UlamDiscretization.cell m ((g.slot i).cast hK)) := by
  have h : (g.K : ℝ) = m + 1 := by exact_mod_cast hK
  rw [interval, h, Dynamics.UlamDiscretization.cell]
  split
  · rw [closure_Icc]
    rfl
  · rw [closure_Ico (div_lt_div_of_pos_right (lt_add_one _) (by positivity)).ne]
    rfl

/-- Each grid piece has length $δ^q$, by `Real.diam_Icc` for its two endpoints. -/
theorem diam_piece (i : Fin g.n.factorial) (j : ℕ) :
    Metric.diam (g.piece i j) = g.length := by
  rw [piece, Real.diam_Icc ((g.strictMono_endpoint i) (Nat.lt_succ_self j)).le]
  simp [endpoint, add_mul]

/-- Consecutive pieces meet exactly at the shared endpoint. This is
`Set.Icc_inter_Icc_eq_singleton` for the increasing sequence of subdivision points. -/
theorem piece_inter_succ (i : Fin g.n.factorial) (j : ℕ) :
    g.piece i j ∩ g.piece i (j + 1) = {g.endpoint i (j + 1)} :=
  Icc_inter_Icc_eq_singleton ((g.strictMono_endpoint i) (Nat.lt_succ_self j)).le
    ((g.strictMono_endpoint i) (Nat.lt_succ_self (j + 1))).le

private theorem sUnion_pieces (i : Fin g.n.factorial) (N : ℕ) (hN : 1 ≤ N) :
    ⋃₀ (g.piece i '' Iio N) = Icc (g.endpoint i 0) (g.endpoint i N) := by
  have hm := (g.strictMono_endpoint i).monotone
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Order.Iio_one, image_singleton, sUnion_singleton]
    rfl
  | succ n _ ih =>
    rw [show Iio (n + 1) = insert n (Iio n) from Order.Iio_succ_eq_insert n,
      image_insert_eq, sUnion_insert, ih, union_comm, piece,
      Icc_union_Icc_eq_Icc (hm (Nat.zero_le n)) (hm (Nat.le_succ n))]

variable {g} {N : ℕ} {J : Fin g.n.factorial → Set (Set ℝ)}

/-- The last subdivision point is the right endpoint of the selected interval. -/
theorem IsSubdivision.endpoint_eq (h : g.IsSubdivision N J) (i : Fin g.n.factorial) :
    g.endpoint i N = ((g.slot i).val + 1 : ℝ) / g.K := by
  have hK : 0 < (g.K : ℝ) := by exact_mod_cast (g.slot i).pos
  have hL : 0 < g.length := Real.rpow_pos_of_pos g.scale.1 _
  rw [endpoint, h.2.1]
  field_simp

/-- The union of the subdivision is exactly the selected closed interval. -/
theorem IsSubdivision.sUnion_eq (h : g.IsSubdivision N J) (i : Fin g.n.factorial) :
    ⋃₀ (J i) = g.interval i := by
  rw [h.2.2 i, g.sUnion_pieces i N h.1, h.endpoint_eq i]
  simp [interval, endpoint]

/-- There are exactly $N$ distinct intervals in each equal subdivision. -/
theorem IsSubdivision.ncard (h : g.IsSubdivision N J) (i : Fin g.n.factorial) :
    (J i).ncard = N := by
  have hm := g.strictMono_endpoint i
  have hinj : Function.Injective (g.piece i) := by
    intro j k hjk
    exact hm.injective ((Icc_eq_Icc_iff (hm (Nat.lt_succ_self j)).le).mp hjk).1
  rw [h.2.2 i, ncard_image_of_injective _ hinj, ncard_Iio_nat]

end MomentCurveGrid

/-- Interval families for multiscale moment-curve decoupling. Each of the $n!$ separated
grid intervals carries a family of subintervals of length $δ^q$. The families come from
an equal closed subdivision when $1/(Kδ^q)$ is a positive integer, or from a supplied
cover of bounded multiplicity at any admissible scale.

Source: [J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's
Mean Value Theorem for degrees higher than three* (§1, p. 635, (2) and the interval-sum
conventions after Theorem 1.2, §6, Lemma 6.3, p. 641 ($M_n$), §8, p. 656, choice of $I_i$
and indices defining $D_t$)][bourgain2016vinogradov] (not read; unverified) -/
structure MomentCurveIntervalFamily where
  grid : MomentCurveGrid
  intervals : Fin grid.n.factorial → Set (Set ℝ)
  admissible : (∃ N, grid.IsSubdivision N intervals) ∨ grid.IsCover intervals

end MathlibExt.Analysis
