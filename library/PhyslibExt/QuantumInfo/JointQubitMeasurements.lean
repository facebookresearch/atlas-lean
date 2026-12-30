/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Joint measurability of two unbiased binary qubit measurements

Two unbiased qubit measurements have a joint POVM exactly when the sum of the lengths of the
sum and difference of their Bloch vectors is at most two.

## i. Overview

All effects are two-by-two complex Hermitian matrices. A joint measurement has four outcomes;
summing its effects along each row or column must recover the prescribed binary effects.

## ii. Key results

`POVM.unbiasedQubit_joint_iff` characterizes existence. `POVM.unbiasedQubitJoint` gives four
explicit effects with both marginal identities, including at equality.

## iii. Table of contents

* A. Pauli coordinates and positivity
* B. Necessary inequalities for the four joint effects
* C. A joint POVM and the exact criterion

## iv. References

P. Busch and T. Heinosaari, *Approximate joint measurements of qubit observables*, Quantum
Information and Computation 8 (2008), 797–818,
[DOI](https://doi.org/10.26421/QIC8.8-9-9), read in arXiv:0706.1415v2, §§3.1 and 4.1,
Propositions 3–4 and (39), p. 9. The authors credit the earlier unbiased result to Busch [16]
(1986), not consulted here.
-/

@[expose] public section

open Matrix HermitianMat Complex
open scoped ComplexOrder
noncomputable section
namespace POVM

/-! ## A. Pauli coordinates and positivity -/

private abbrev V := EuclideanSpace ℝ (Fin 3)
private abbrev H := HermitianMat (Fin 2) ℂ
private def mat (t : ℝ) (v : V) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨(t+v 2)/2, 0⟩, ⟨v 0/2, -(v 1/2)⟩; ⟨v 0/2, v 1/2⟩, ⟨(t-v 2)/2, 0⟩]
/-- **Pauli coordinates of a Hermitian qubit matrix.** For $t\in\mathbb R$ and
$v\in\mathbb R^3$ this is $(tI+v\cdot\sigma)/2$, with the Pauli matrices in the order $X, Y, Z$.
There is no assumption that the resulting matrix is an effect.

Source: P. Busch and T. Heinosaari, *Approximate joint measurements of qubit observables*,
Quantum Information and Computation 8 (2008), 797–818,
[DOI](https://doi.org/10.26421/QIC8.8-9-9), read in
[arXiv:0706.1415v2, (17), p. 6](https://arxiv.org/pdf/0706.1415v2#page=6). -/
noncomputable def blochHermitian (t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : HermitianMat (Fin 2) ℂ :=
  ⟨!![⟨(t+v 2)/2, 0⟩, ⟨v 0/2, -(v 1/2)⟩; ⟨v 0/2, v 1/2⟩, ⟨(t-v 2)/2, 0⟩], by
  change (mat t v)ᴴ = mat t v
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat, conjTranspose_apply, Complex.ext_iff]⟩
private lemma addB (t s : ℝ) (v w : V) :
    blochHermitian t v + blochHermitian s w = blochHermitian (t+s) (v+w) := by
  apply Subtype.ext; change mat t v + mat s w = mat (t+s) (v+w)
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat] <;> ring
private lemma subB (t s : ℝ) (v w : V) :
    blochHermitian t v - blochHermitian s w = blochHermitian (t-s) (v-w) := by
  apply Subtype.ext; change mat t v - mat s w = mat (t-s) (v-w)
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat] <;> ring
private lemma unitB : blochHermitian 2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [blochHermitian, mat, Matrix.one_apply, Complex.ext_iff]
private lemma repr (G : H) : ∃ (t : ℝ) (v : V), G = blochHermitian t v := by
  let t := (G.mat 0 0).re + (G.mat 1 1).re
  let v : V := WithLp.toLp 2
    ![2 * (G.mat 0 1).re, -2 * (G.mat 0 1).im, (G.mat 0 0).re - (G.mat 1 1).re]
  refine ⟨t, v, ?_⟩
  have h : G 1 0 = star (G 0 1) := (G.H.apply 1 0).symm
  apply Subtype.ext; change G.mat = mat t v
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat, t, v, h] <;> ring
private lemma v_sq (v : V) : ‖v‖ ^ 2 = (v 0)^2 + (v 1)^2 + (v 2)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three, Real.norm_eq_abs]
private lemma cone (t : ℝ) (v : V) : 0 ≤ blochHermitian t v ↔ ‖v‖ ≤ t := by
  let A := blochHermitian t v
  let e := A.H.eigenvalues
  have htr := A.H.trace_eq_sum_eigenvalues
  have hdet := A.H.det_eq_prod_eigenvalues
  have h₁ : e 0 + e 1 = t := by
    have h : (t + v 2)/2 + (t - v 2)/2 = e 0 + e 1 := by
      simpa [Matrix.trace, Fin.sum_univ_two, A, blochHermitian, e] using congrArg Complex.re htr
    linarith
  have h₂ : e 0 * e 1 = (t^2 - ‖v‖^2)/4 := by
    have h : (t + v 2)/2 * ((t - v 2)/2) - ((v 0/2)*(v 0/2) + (v 1/2)*(v 1/2)) =
        e 0 * e 1 := by
      simpa [Matrix.det_fin_two, Fin.prod_univ_two, Complex.mul_re, A, blochHermitian, e] using
        congrArg Complex.re hdet
    rw [v_sq]; nlinarith
  change 0 ≤ A ↔ _
  rw [HermitianMat.zero_le_iff, A.H.posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro hn
    have hp : 0 ≤ e 0 * e 1 := mul_nonneg (hn 0) (hn 1)
    have ht : 0 ≤ t := h₁ ▸ add_nonneg (hn 0) (hn 1)
    nlinarith [norm_nonneg v]
  · intro h i
    have ht := (norm_nonneg v).trans h
    have hp : 0 ≤ e 0 * e 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ht (norm_nonneg v))]
    have hp₀ := mul_nonneg_iff.mp hp
    change 0 ≤ e i
    have both : 0 ≤ e 0 ∧ 0 ≤ e 1 := by
      rcases hp₀ with hh|⟨hu, hv⟩
      · exact hh
      · constructor <;> linarith
    fin_cases i
    · exact both.1
    · exact both.2

/-! ## B. Necessary inequalities for the four joint effects -/

/-- **Unbiased binary qubit measurement.** Given a Bloch vector $a$ of length at most one,
the two effects are $(I+a\cdot\sigma)/2$ for the positive label and $(I-a\cdot\sigma)/2$ for
the negative label, where $\sigma=(X, Y, Z)$ is the Pauli triple. The positive label is `true`.

Source: P. Busch and T. Heinosaari, *Approximate joint measurements of qubit observables*,
Quantum Information and Computation 8 (2008), 797–818,
[DOI](https://doi.org/10.26421/QIC8.8-9-9), read in
[arXiv:0706.1415v2, §3.1, pp. 6–7](https://arxiv.org/pdf/0706.1415v2#page=6), specialized
to their covariant observable with scalar parameter one. -/
noncomputable def unbiasedQubit (a : EuclideanSpace ℝ (Fin 3)) (ha : ‖a‖ ≤ 1) :
    POVM Bool (Fin 2) where
  mats s := blochHermitian 1 (if s then a else -a)
  nonneg s := by apply (cone ..).mpr; cases s <;> simpa using ha
  normalized := by
    rw [Fintype.sum_bool]; change blochHermitian 1 a + blochHermitian 1 (-a) = 1
    simpa only [addB, add_neg_cancel, one_add_one_eq_two] using unitB

private lemma necessary (a b : V) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (G : POVM (Bool × Bool) (Fin 2))
    (h₁ : ∀ i, ∑ j, G.mats (i, j) = (unbiasedQubit a ha).mats i)
    (h₂ : ∀ j, ∑ i, G.mats (i, j) = (unbiasedQubit b hb).mats j) : ‖a + b‖ + ‖a - b‖ ≤ 2 := by
  obtain ⟨t, v, htt⟩ := repr (G.mats (true, true))
  have htf : G.mats (true, false) = blochHermitian 1 a - blochHermitian t v := by
    apply eq_sub_of_add_eq; rw [add_comm, ← htt]; exact (Fintype.sum_bool _).symm.trans (h₁ true)
  have hft : G.mats (false, true) = blochHermitian 1 b - blochHermitian t v := by
    apply eq_sub_of_add_eq; rw [add_comm, ← htt]; exact (Fintype.sum_bool _).symm.trans (h₂ true)
  have hff : G.mats (false, false) =
      blochHermitian 1 (-a) - (blochHermitian 1 b - blochHermitian t v) := by
    apply eq_sub_of_add_eq; rw [add_comm, ← hft]; exact (Fintype.sum_bool _).symm.trans (h₁ false)
  have hp := G.nonneg (true, true); rw [htt, cone] at hp
  have hm := G.nonneg (false, false); rw [hff, subB, subB, cone] at hm
  have hx := G.nonneg (true, false); rw [htf, subB, cone] at hx
  have hy := G.nonneg (false, true); rw [hft, subB, cone] at hy
  have p₁ : ‖a + b‖ ≤ 2*t := calc
    _ = ‖v - (-a - (b-v))‖ := by congr 1; abel
    _ ≤ _ := (norm_sub_le ..).trans (by linarith)
  have p₂ : ‖a - b‖ ≤ 2*(1-t) := calc
    _ = ‖(a-v)-(b-v)‖ := by congr 1; abel
    _ ≤ _ := (norm_sub_le ..).trans (by linarith)
  linarith

/-! ## C. A joint POVM and the exact criterion -/

private def quadrant (a b : V) (ij : Bool × Bool) : H :=
  let t := ‖a + b‖/2
  let v := (1/2 : ℝ) • (a+b)
  let w := (1/2 : ℝ) • (a-b)
  match ij with
  | (true, true) => blochHermitian t v
  | (true, false) => blochHermitian (1-t) w
  | (false, true) => blochHermitian (1-t) (-w)
  | (false, false) => blochHermitian t (-v)
private lemma half_norm (v : V) : ‖(1/2 : ℝ) • v‖ = ‖v‖ / 2 := by rw [norm_smul]; norm_num; ring
private lemma quadrant_pos {a b : V} (h : ‖a + b‖ + ‖a - b‖ ≤ 2) (p : Bool × Bool) :
    0 ≤ quadrant a b p := by
  obtain ⟨i, j⟩ := p
  cases i <;> cases j <;> simp only [quadrant, cone, norm_neg, half_norm] <;> linarith
private lemma row (a b : V) (i : Bool) :
    ∑ j, quadrant a b (i, j) = blochHermitian 1 (if i then a else -a) := by
  cases i <;> rw [Fintype.sum_bool] <;>
    simp only [quadrant, addB, Bool.false_eq_true, ite_false, ite_true] <;> congr 1
  all_goals first | (apply PiLp.ext; intro k; simp; ring) | ring
private lemma col (a b : V) (j : Bool) :
    ∑ i, quadrant a b (i, j) = blochHermitian 1 (if j then b else -b) := by
  cases j <;> rw [Fintype.sum_bool] <;>
    simp only [quadrant, addB, Bool.false_eq_true, ite_false, ite_true] <;> congr 1
  all_goals first | (apply PiLp.ext; intro k; simp; ring) | ring
/-- **An explicit four-outcome joint qubit measurement.** Let $a, b$ be Bloch vectors of length
at most one with $\|a+b\|+\|a-b\|\le2$. Put $v=(a+b)/2$, $w=(a-b)/2$ and $t=\|v\|$.
In Pauli coordinates the $(+, +)$ and $(-, -)$ effects are $(t, v)$ and $(t, -v)$; the $(+, -)$
and $(-, +)$ effects are $(1-t, w)$ and $(1-t, -w)$. The row and column sums give the two
prescribed unbiased measurements. The same formula applies at equality and for zero vectors.

Source: P. Busch and T. Heinosaari, *Approximate joint measurements of qubit observables*,
Quantum Information and Computation 8 (2008), 797–818,
[DOI](https://doi.org/10.26421/QIC8.8-9-9), read in
[arXiv:0706.1415v2, (30)–(34), p. 8](https://arxiv.org/pdf/0706.1415v2#page=8) for the
four positivity conditions and [Proposition 4, p. 9](https://arxiv.org/pdf/0706.1415v2#page=9)
for existence. In the four-effect family following
[(49), p. 12](https://arxiv.org/pdf/0706.1415v2#page=12), these effects take the perpendicular
parameter $p=0$ and the lower endpoint $γ=\|a+b\|/2$ of (50). -/
noncomputable def unbiasedQubitJoint (a b : EuclideanSpace ℝ (Fin 3)) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : ‖a + b‖ + ‖a - b‖ ≤ 2) :
    {G : POVM (Bool × Bool) (Fin 2) // (∀ i, ∑ j, G.mats (i, j) = (unbiasedQubit a ha).mats i) ∧
      ∀ j, ∑ i, G.mats (i, j) = (unbiasedQubit b hb).mats j} where
  val := {
    mats := fun ij ↦
      let t := ‖a + b‖/2
      let v := (1/2 : ℝ) • (a+b)
      let w := (1/2 : ℝ) • (a-b)
      match ij with
      | (true, true) => blochHermitian t v
      | (true, false) => blochHermitian (1-t) w
      | (false, true) => blochHermitian (1-t) (-w)
      | (false, false) => blochHermitian t (-v)
    nonneg := by exact quadrant_pos h
    normalized := by
      change ∑ ij, quadrant a b ij = 1
      rw [Fintype.sum_prod_type]; simp_rw [row]; rw [Fintype.sum_bool]
      change blochHermitian 1 a + blochHermitian 1 (-a) = 1
      rw [addB, add_neg_cancel, one_add_one_eq_two]; exact unitB }
  property := by exact ⟨row a b, col a b⟩

/-- **Joint measurability of two unbiased binary qubit POVMs.** For Bloch vectors $a, b$ in
the Euclidean unit ball, a four-outcome POVM with the given binary row and column marginals
exists if and only if $\|a+b\|_2+\|a-b\|_2\le2$. This equivalence is for unbiased marginals;
it does not assert sufficiency for arbitrary biased binary measurements.

Source: P. Busch and T. Heinosaari, *Approximate joint measurements of qubit observables*,
Quantum Information and Computation 8 (2008), 797–818,
[DOI](https://doi.org/10.26421/QIC8.8-9-9), read in
[arXiv:0706.1415v2, Propositions 3–4, (39), p. 9](https://arxiv.org/pdf/0706.1415v2#page=9).
The authors credit the earlier sufficiency result in the covariant case to P. Busch [16]
(1986), not consulted here. -/
theorem unbiasedQubit_joint_iff (a b : EuclideanSpace ℝ (Fin 3)) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    (∃ G : POVM (Bool × Bool) (Fin 2), (∀ i, ∑ j, G.mats (i, j) = (unbiasedQubit a ha).mats i) ∧
      ∀ j, ∑ i, G.mats (i, j) = (unbiasedQubit b hb).mats j) ↔ ‖a + b‖ + ‖a - b‖ ≤ 2 := by
  constructor
  · rintro ⟨G, h₁, h₂⟩; exact necessary a b ha hb G h₁ h₂
  · intro h; exact ⟨(unbiasedQubitJoint a b ha hb h).val, (unbiasedQubitJoint a b ha hb h).property⟩
end POVM
