/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorField
public import Domains.Biology.Dynamics.ReplicatorVolumeConservation.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Three groups with two strategies each

The second strategy frequencies give a vector field on the cube. Its solutions preserve
all faces. For the polynomial family on the ATLAS page on persistent strange attractors in
a three-group polymatrix replicator, we give a normalized payoff realization and determine
the unique interior equilibrium in the stated parameter range.

## References

* [T. Peixe and A. A. Rodrigues, *Persistent strange attractors in 3D polymatrix replicators*
  (§2, Lemmas 1–2, and §4, Lemma 4) (not read; unverified)][peixe2021persistent].
-/

@[expose] public noncomputable section

open Set
open Domains.Biology.Dynamics.ReplicatorVolumeConservation

namespace Domains.Biology.Dynamics.ThreeGroupReplicator

/-- **Two-strategy reduction.** For a two-strategy population with real frequencies
$(1-u,u)$ and payoffs $v_0,v_1$,
its two velocities are opposite, with second velocity $u(1-u)(v_1-v_0)$.

Source: [T. Peixe and A. A. Rodrigues, *Persistent strange attractors in 3D polymatrix
replicators* (§2, Lemma 1) (not read; unverified)][peixe2021persistent]. -/
theorem field_pair (u : ℝ) (v : Fin 2 → ℝ) :
    ReplicatorField.field (fun _ => v) ![1 - u, u] =
      ![u * (1 - u) * (v 0 - v 1), u * (1 - u) * (v 1 - v 0)] := by
  funext i
  fin_cases i <;> simp [ReplicatorField.field, MathlibExt.Biology.Dynamics.Replicator.meanFitness,
    Fin.sum_univ_two] <;> ring

variable (G : PolymatrixGame (Fin 3) fun _ => 1)

/-- **Reduced field of a three-group polymatrix game.** Each group has two strategies.
For any real triple $p$, let $v_{ia}$ be the payoff of action $a$ in group $i$ at the
profile $(1-p_j,p_j)_j$, summed over all groups. The velocity of the second frequency
$p_i$ is $p_i(1-p_i)(v_{i1}-v_{i0})$, with actions numbered from zero.

Source: [T. Peixe and A. A. Rodrigues, *Persistent strange attractors in 3D polymatrix
replicators* (§2, Lemma 1) (not read; unverified)][peixe2021persistent]. -/
def reducedField (p : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  let v := actionPayoff G (fun j => ![1 - p j, p j]) i
  p i * (1 - p i) * (v 1 - v 0)

private lemma preserve_nonneg {I : Set ℝ} (hI : IsPreconnected I) {s t : ℝ} (hs : s ∈ I)
    (ht : t ∈ I) {d g : ℝ → ℝ} (hg : ContinuousOn g I)
    (hd : ∀ r ∈ I, HasDerivAt d (g r * d r) r) (h : 0 ≤ d s) :
    0 ≤ d t ∧ (d s = 0 → d t = 0) := by
  have hz {r : ℝ} (hr : r ∈ I) (hr0 : d r = 0) :=
    MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul hI hg hd hr hr0 t ht
  refine ⟨?_, hz hs⟩
  by_contra! hneg
  have hc : ContinuousOn d I := fun r hr => (hd r hr).continuousAt.continuousWithinAt
  obtain ⟨r, hr, he⟩ := hI.intermediate_value ht hs hc ⟨hneg.le, h⟩
  exact hneg.ne (hz hr he)

/-- **Invariance of the cube and its faces.** On any time interval, a solution of the
reduced three-group game in the unit cube at
one time stays there throughout the interval. Each coordinate initially equal to zero or
one retains that value. Derivatives are two-sided, including at any endpoints.

Source: [T. Peixe and A. A. Rodrigues, *Persistent strange attractors in 3D polymatrix
replicators* (§2, Lemma 2) (not read; unverified)][peixe2021persistent]. -/
theorem cube_invariant {I : Set ℝ} (hI : IsPreconnected I) {p : ℝ → Fin 3 → ℝ}
    (hp : ∀ r ∈ I, HasDerivAt p (reducedField G (p r)) r) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (h : ∀ i, p s i ∈ Icc 0 1) (i : Fin 3) :
    p t i ∈ Icc 0 1 ∧ (p s i = 0 → p t i = 0) ∧ (p s i = 1 → p t i = 1) := by
  let v := fun r => actionPayoff G (fun j => ![1 - p r j, p r j]) i
  have hc (j : Fin 3) : ContinuousOn (fun r => p r j) I := fun r hr =>
    (hasDerivAt_pi.mp (hp r hr) j).continuousAt.continuousWithinAt
  have hv (a : Fin 2) : ContinuousOn (fun r => v r a) I := by
    unfold v actionPayoff
    fun_prop
  have hd (r) (hr : r ∈ I) : HasDerivAt (fun r => p r i)
      (p r i * (1 - p r i) * (v r 1 - v r 0)) r := hasDerivAt_pi.mp (hp r hr) i
  obtain ⟨hl, hzero⟩ := preserve_nonneg hI hs ht
    (((continuousOn_const (c := (1 : ℝ))).sub (hc i)).mul ((hv 1).sub (hv 0)))
    (d := fun r => p r i)
    (fun r hr => (hd r hr).congr_deriv (by dsimp; ring)) (h i).1
  obtain ⟨hu, hone⟩ := preserve_nonneg hI hs ht
    ((hc i).mul ((hv 0).sub (hv 1))) (d := fun r => 1 - p r i)
    (fun r hr => ((hd r hr).const_sub 1).congr_deriv (by dsimp; ring)) (sub_nonneg.mpr (h i).2)
  exact ⟨⟨hl, sub_nonneg.mp hu⟩, hzero, fun he => (sub_eq_zero.mp (hone (by simp [he]))).symm⟩

/-- **Normalized three-group payoffs.** A realization derived here for real parameter $μ$.
Group and action indices start at zero.
Each block has zero second row. The first row at column $b$ in block $(i,j)$ is
$-c_i$ if $j=0$, otherwise zero, plus $-A_{ij}$ if $b=1$, otherwise zero.
Here $c=(12-μ,-10,27)$ and the rows of $A$ are $(μ-14,-20,-4)$, $(20,4,-4)$ and $(-54,11,-4)$.

Source: [T. Peixe and A. A. Rodrigues, *Persistent strange
attractors in 3D polymatrix replicators* (§2) (not read; unverified)][peixe2021persistent]. -/
def game (μ : ℝ) : PolymatrixGame (Fin 3) fun _ => 1 where
  payoffs i j :=
    let c := ![12 - μ, -10, 27]
    let A := !![μ - 14, -20, -4; 20, 4, -4; -54, 11, -4]
    let b := if j = 0 then -c i else 0
    !![b, b - A i j; 0, 0]

/-- **The polynomial three-group replicator.** At real second frequencies $(x,y,z)$,
the three velocities for the normalized game are $x(1-x)$, $y(1-y)$ and
$z(1-z)$ multiplied respectively by $12-μ+(μ-14)x-20y-4z$, $-10+20x+4y-4z$ and
$27-54x+11y-4z$, for every real $μ$.

Source: [T. Peixe and A. A. Rodrigues, *Persistent strange attractors in 3D polymatrix
replicators* (§2) (not read; unverified)][peixe2021persistent]. -/
theorem reducedField_game (μ : ℝ) (p : Fin 3 → ℝ) :
    reducedField (game μ) p =
      ![p 0 * (1 - p 0) * (12 - μ + (μ - 14) * p 0 - 20 * p 1 - 4 * p 2),
        p 1 * (1 - p 1) * (-10 + 20 * p 0 + 4 * p 1 - 4 * p 2),
        p 2 * (1 - p 2) * (27 - 54 * p 0 + 11 * p 1 - 4 * p 2)] := by
  funext i
  fin_cases i <;>
    simp [reducedField, actionPayoff, game, Fin.sum_univ_two, Fin.sum_univ_three,
      -mul_eq_mul_left_iff] <;> ring

/-- **Interior equilibrium of the polynomial three-group replicator.** For $-2938/95 < μ < 10$,
a point is an equilibrium of the normalized game in the open unit cube exactly
when its second frequencies are $((7μ-1042)/D,37(μ-10)/D,109(μ-10)/(2D))$, where
$D=7μ-2014$.

Source: [T. Peixe and A. A. Rodrigues, *Persistent strange attractors in 3D polymatrix
replicators* (§4, Lemma 4) (not read; unverified)][peixe2021persistent]. -/
theorem interior_equilibrium_iff {μ : ℝ} (hμ : μ ∈ Ioo (-2938 / 95) 10) (p : Fin 3 → ℝ) :
    ((∀ i, p i ∈ Ioo 0 1) ∧ reducedField (game μ) p = 0) ↔
      p = ![(7 * μ - 1042) / (7 * μ - 2014), 37 * (μ - 10) / (7 * μ - 2014),
        109 * (μ - 10) / (2 * (7 * μ - 2014))] := by
  obtain ⟨hlo, hhi⟩ := hμ
  have hD : 7 * μ - 2014 < 0 := by linarith
  have hD' : 2 * (7 * μ - 2014) < 0 := by linarith
  rw [reducedField_game]
  constructor
  · rintro ⟨hp, he⟩
    have cancel (i : Fin 3) {a : ℝ} (ha : p i * (1 - p i) * a = 0) : a = 0 :=
      (mul_eq_zero.mp ha).resolve_left (mul_pos (hp i).1 (sub_pos.mpr (hp i).2)).ne'
    have hx := cancel 0 (congrFun he 0)
    have hy := cancel 1 (congrFun he 1)
    have hz := cancel 2 (congrFun he 2)
    have h₀ : p 0 * (7 * μ - 2014) = 7 * μ - 1042 := by
      linear_combination 7 * hx - 31 * hy + 24 * hz
    have h₁ : p 1 * (7 * μ - 2014) = 37 * (μ - 10) := by
      linear_combination (74 * h₀ - (7 * μ - 2014) * (hy - hz)) / 7
    have h₂ : p 2 * (2 * (7 * μ - 2014)) = 109 * (μ - 10) := by
      linear_combination 10 * h₀ + 2 * h₁ - (7 * μ - 2014) / 2 * hy
    funext i
    fin_cases i
    · exact (eq_div_iff hD.ne).mpr h₀
    · exact (eq_div_iff hD.ne).mpr h₁
    · exact (eq_div_iff hD'.ne).mpr h₂
  · rintro rfl
    constructor
    · intro i
      fin_cases i <;> simp [mem_Ioo, div_lt_iff_of_neg hD, div_lt_iff_of_neg hD',
        lt_div_iff_of_neg hD, lt_div_iff_of_neg hD'] <;> constructor <;> linarith
    · funext i
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] <;>
        apply mul_eq_zero_of_right <;> field_simp [hD.ne]
      · linear_combination (2 * μ - 24) * (mul_inv_cancel₀ hD.ne)
      · ring
      · ring

end Domains.Biology.Dynamics.ThreeGroupReplicator
