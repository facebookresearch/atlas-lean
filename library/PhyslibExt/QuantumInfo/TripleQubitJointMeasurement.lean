/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Measurements.POVM
public import QuantumInfo.States.Pure.Qubit
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef

/-!
# Joint measurement of three unbiased qubit observables

## i. Overview

The four signed sums with an even number of minus signs form the vertices in the Yu–Oh
criterion. Pairing each outcome with its opposite isolates the three prescribed marginals.

## ii. Main result

`hasJointMeasurement_iff` characterizes the existence of a single POVM by a geometric
condition. Its proof constructs the eight effects from any feasible center, without dividing
by a vector norm.
-/

noncomputable section

open Matrix
open scoped Matrix ComplexOrder

namespace PhyslibExt.QuantumInfo.TripleQubit

/-- Real Euclidean Bloch space, with its Euclidean norm. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)
/-- Complex matrices on one qubit. -/
private abbrev M := Matrix Qubit Qubit ℂ
/-- Hermitian qubit matrices. -/
private abbrev H := HermitianMat Qubit ℂ
/-- A triple of binary measurement outcomes. -/
private abbrev T := Bool × Bool × Bool

/-- Pauli coordinates $(q,v)$ represent $qI+v_x X+v_y Y+v_z Z$. -/
private def pauli : (ℝ × V) →ₗ[ℝ] M where
  toFun p := p.1 • 1 + p.2 0 • Qubit.X.val + p.2 1 • Qubit.Y.val + p.2 2 • Qubit.Z.val
  map_add' p q := by simp [add_smul]; abel
  map_smul' c p := by simp [smul_add, smul_smul]

private lemma pauli_apply (q : ℝ) (v : V) : pauli (q, v) =
    q • 1 + v 0 • Qubit.X.val + v 1 • Qubit.Y.val + v 2 • Qubit.Z.val := rfl

private lemma entry (q : ℝ) (v : V) : pauli (q, v) =
    !![(q:ℂ) + v 2, (v 0:ℂ) - v 1 * Complex.I; (v 0:ℂ) + v 1 * Complex.I, (q:ℂ) - v 2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauli, Qubit.X, Qubit.Y, Qubit.Z, Complex.real_smul] <;> ring

private lemma herm (p : ℝ × V) : (pauli p).IsHermitian := by
  obtain ⟨q, v⟩ := p; rw [entry]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [conjTranspose_apply]; ring

/-- The vector part of a Hermitian matrix in the Pauli basis. -/
private def readVec (A : M) : V := WithLp.toLp 2 ![(A 0 1).re, -(A 0 1).im,
  ((A 0 0).re - (A 1 1).re) / 2]
/-- Half of the real trace is the identity coefficient. -/
private def readQ (A : M) := ((A 0 0).re + (A 1 1).re) / 2

private lemma decode (p : ℝ × V) : (readQ (pauli p), readVec (pauli p)) = p := by
  obtain ⟨q, v⟩ := p; rw [entry]; apply Prod.ext
  · simp [readQ]
  · ext i; fin_cases i <;> simp [readVec]

private lemma encode (A : H) : pauli (readQ A.mat, readVec A.mat) = A.mat := by
  have h (i j : Qubit) : star (A.mat j i) = A.mat i j := congrFun₂ A.property i j
  have r (i : Qubit) : (A.mat i i).im = 0 := by
    have e := congrArg Complex.im (h i i)
    change -(A.mat i i).im = (A.mat i i).im at e; linarith
  have hr := congrArg Complex.re (h 0 1); have hi := congrArg Complex.im (h 0 1)
  simp at hr hi; rw [entry]; ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [readQ, readVec] <;> linarith

private lemma pinj : Function.Injective pauli := fun p q e ↦
  (decode p).symm.trans ((congrArg (fun m ↦ (readQ m, readVec m)) e).trans (decode q))

private lemma cone (q : ℝ) (v : V) : (pauli (q, v)).PosSemidef ↔ ‖v‖ ≤ q := by
  let h := herm (q, v)
  let l := h.eigenvalues
  have tr : l 0 + l 1 = 2*q := by
    have e := congrArg Complex.re h.trace_eq_sum_eigenvalues
    change (pauli (q, v)).trace.re = (∑ i, (l i : ℂ)).re at e
    conv at e => lhs; rw [entry]
    simp [Matrix.trace, Fin.sum_univ_two] at e; linarith
  have det : l 0 * l 1 = q^2 - ‖v‖^2 := by
    have e := congrArg Complex.re h.det_eq_prod_eigenvalues
    change (pauli (q, v)).det.re = (∏ i, (l i : ℂ)).re at e
    conv at e => lhs; rw [entry, Matrix.det_fin_two]
    simp [Fin.prod_univ_two, Complex.mul_re, Complex.mul_im] at e
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; linarith only [e]
  rw [h.posSemidef_iff_eigenvalues_nonneg]; change (∀ i, l i ≥ 0) ↔ _
  constructor
  · intro p; have := mul_nonneg (p 0) (p 1); have := p 0; have := p 1; nlinarith [norm_nonneg v]
  · intro z; have sum : 0 ≤ l 0 + l 1 := by linarith [norm_nonneg v]
    have prod : 0 ≤ l 0 * l 1 := by
      rw [det]
      nlinarith [mul_nonneg (sub_nonneg.mpr z) (by linarith [norm_nonneg v] : 0 ≤ q + ‖v‖)]
    have good : 0 ≤ l 0 ∧ 0 ≤ l 1 := by
      rcases mul_nonneg_iff.mp prod with p | p
      · exact p
      · constructor <;> linarith [p.1, p.2]
    intro i; fin_cases i
    · exact good.1
    · exact good.2

/-- **Unbiased qubit effect.** For $s=\pm1$, set $E_s(v)=(I+s\,v\cdot\sigma)/2$. The formula is
defined for every real three-vector; the two matrices form a binary POVM exactly when
$\|v\|\le1$.

Source: S. Yu and C. H. Oh, *Quantum contextuality and joint measurement of three observables
of a qubit*, preprint, read in [arXiv:1312.6470v1, p. 3](https://arxiv.org/pdf/1312.6470v1#page=3).
-/
@[expose] public def unbiasedEffect (v : EuclideanSpace ℝ (Fin 3)) (s : Bool) :
    Matrix Qubit Qubit ℂ :=
  (1 / 2 : ℝ) • (1 + (if s then (1 : ℝ) else -1) •
    (v 0 • Qubit.X.val + v 1 • Qubit.Y.val + v 2 • Qubit.Z.val))

private lemma effect_eq (v : V) (s : Bool) : unbiasedEffect v s =
    pauli ((1 / 2 : ℝ) • ((1 : ℝ), if s then v else -v)) := by
  unfold unbiasedEffect; rw [map_smul]; congr 1
  cases s <;> simp [pauli_apply, smul_add] <;> abel

/-- Sum over the two unobserved binary outcomes. -/
private def marg {W : Type*} [AddCommMonoid W] (F : T → W) (i : Fin 3) (s : Bool) : W :=
  ![∑ t, ∑ u, F (s, t, u), ∑ t, ∑ u, F (t, s, u), ∑ t, ∑ u, F (t, u, s)] i

/-- **Joint POVM for three unbiased observables.** Each binary slice sum of the eight effects is
the prescribed effect for that observable and sign. The POVM is not assumed to have any symmetry.

Source: S. Yu and C. H. Oh, *Quantum contextuality and joint measurement of three observables
of a qubit*, preprint, read in
[arXiv:1312.6470v1, Theorem 4, p. 4](https://arxiv.org/pdf/1312.6470v1#page=4) and supplemental
p. 8, after (s.23), for the binary marginal conditions.
-/
@[expose] public def HasJointMeasurement (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ L : POVM (Bool × Bool × Bool) Qubit, ∀ s : Bool,
    (∑ t, ∑ u, (L.mats (s, t, u)).mat) = unbiasedEffect (v 0) s ∧
    (∑ t, ∑ u, (L.mats (t, s, u)).mat) = unbiasedEffect (v 1) s ∧
    (∑ t, ∑ u, (L.mats (t, u, s)).mat) = unbiasedEffect (v 2) s

/-- The four triples of positive sign product, with `true` denoting plus. -/
private def pos : Fin 4 → T :=
  ![(true, true, true), (true, false, false), (false, true, false), (false, false, true)]
/-- The opposite of the indexed positive-parity triple. -/
private def neg (i : Fin 4) : T := (!(pos i).1, !(pos i).2.1, !(pos i).2.2)
/-- The four tetrahedral sums of the three Bloch vectors. -/
private def pts (v : Fin 3 → V) : Fin 4 → V :=
  ![v 0 + v 1 + v 2, v 0 - v 1 - v 2, -v 0 + v 1 - v 2, -v 0 - v 1 + v 2]

private lemma marg_map {W Y : Type*} [AddCommMonoid W] [AddCommMonoid Y] [Module ℝ W] [Module ℝ Y]
    (f : W →ₗ[ℝ] Y) (F : T → W) (i : Fin 3) (s) : f (marg F i s) = marg (f ∘ F) i s := by
  fin_cases i <;> simp [marg]

private lemma need (v : Fin 3 → V) (h : HasJointMeasurement v) :
    ∃ x, ∑ i, ‖pts v i - x‖ ≤ 4 := by
  obtain ⟨L, hL⟩ := h
  let Z (t : T) := (readQ (L.mats t).mat, readVec (L.mats t).mat)
  let u (t : T) := (Z t).2
  let q (t : T) := (Z t).1
  have enc (t) : pauli (Z t) = (L.mats t).mat := encode _
  have p (t) : ‖u t‖ ≤ q t := (cone ..).mp ((enc t) ▸ HermitianMat.zero_le_iff.mp (L.nonneg t))
  have total : (∑ t, Z t) = (1, 0) := by
    apply pinj; rw [map_sum]; simp_rw [enc]; rw [← HermitianMat.mat_finset_sum, L.normalized]
    change (1 : M) = (1 : ℝ) • 1 + (0 : ℝ) • _ + (0 : ℝ) • _ + (0 : ℝ) • _; simp
  have tq : ∑ t, q t = 1 := by
    change ∑ t, LinearMap.fst ℝ ℝ V (Z t) = _; rw [← map_sum, total]; rfl
  have margZ (i s) : marg Z i s = (1 / 2 : ℝ) • ((1 : ℝ), if s then v i else -v i) := by
    apply pinj; rw [marg_map, ← effect_eq]; simp only [Function.comp_def, enc]
    fin_cases i
    · exact (hL s).1
    · exact (hL s).2.1
    · exact (hL s).2.2
  have dif (i : Fin 3) : marg u i true - marg u i false = v i := by
    have e (s : Bool) := congrArg Prod.snd (margZ i s)
    have proj (s) : (marg Z i s).2 = marg u i s := by fin_cases i <;> simp [marg, u]
    simp_rw [proj] at e
    simp only [Prod.smul_snd] at e
    rw [e true, e false]; simp only [Bool.false_eq_true, ite_false, ite_true, smul_neg]; module
  let w (i) := u (pos i) - u (neg i)
  let x := - ∑ i, w i
  have verts (k) : pts v k - x = (4 : ℝ) • w k := by
    fin_cases k <;>
      simp [pts, x, w, pos, neg, Fin.sum_univ_four, ← dif 0, ← dif 1, ← dif 2, marg] <;> module
  have weights : ∑ k, (q (pos k) + q (neg k)) = 1 := by
    rw [← tq]; simp [pos, neg, Fin.sum_univ_four, Fintype.sum_prod_type]; ring
  refine ⟨x, ?_⟩; simp_rw [verts, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  have each (i) : ‖w i‖ ≤ q (pos i) + q (neg i) :=
    (norm_sub_le ..).trans (add_le_add (p _) (p _))
  rw [← Finset.mul_sum]; linarith [Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ each i)]

/-- Label each of the eight sign triples by its parity-positive representative and orientation. -/
private def fill {W : Type*} (f : Fin 4 → Bool → W) : T → W
  | (true, true, true) => f 0 true
  | (true, false, false) => f 1 true
  | (false, true, false) => f 2 true
  | (false, false, true) => f 3 true
  | (false, false, false) => f 0 false
  | (false, true, true) => f 1 false
  | (true, false, true) => f 2 false
  | (true, true, false) => f 3 false

private lemma sufficient (v : Fin 3 → V) (x : V) (bound : ∑ i, ‖pts v i - x‖ ≤ 4) :
    HasJointMeasurement v := by
  let w (i) := (1 / 4 : ℝ) • (pts v i - x)
  have normw : ∑ i, ‖w i‖ ≤ 1 := by
    simp only [w, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 4), ← Finset.mul_sum]
    linarith
  let q (i) := ‖w i‖ + (1-∑ k, ‖w k‖) / 4
  have le (i) : ‖w i‖ ≤ q i := by dsimp only [q]; linarith
  have sumq : ∑ i, q i = 1 := by simp [q, Finset.sum_add_distrib]; ring
  let f (i : Fin 4) (s : Bool) : ℝ × V := (1 / 2 : ℝ) • (q i, if s then w i else -w i)
  let z := fill f
  have ps (t : T) : (pauli (z t)).PosSemidef := by
    have ef (i s) : (pauli (f i s)).PosSemidef := by
      rw [show f i s = (1 / 2 : ℝ) • (q i, if s then w i else -w i) from rfl, map_smul]
      apply Matrix.PosSemidef.smul _ (by norm_num : (0:ℝ) ≤ 1 / 2)
      apply (cone ..).mpr; cases s <;> simpa using le i
    rcases t with ⟨s, t, u⟩; cases s <;> cases t <;> cases u <;> apply ef
  have total : ∑ t, z t = ((1 : ℝ), (0 : V)) := by
    apply Prod.ext
    · simp [z, fill, f, Fintype.sum_prod_type, Fin.sum_univ_four] at sumq ⊢
      linarith
    · simp [z, fill, f, Fintype.sum_prod_type]; module
  let L : POVM T Qubit := {
    mats t := ⟨pauli (z t), (ps t).isHermitian⟩
    nonneg t := HermitianMat.zero_le_iff.mpr (ps t)
    normalized := by
      apply Subtype.ext
      calc
        _ = ∑ t, pauli (z t) := HermitianMat.mat_finset_sum _ _
        _ = _ := by
          rw [← map_sum, total, pauli_apply]; simp }
  have m (i : Fin 3) (s : Bool) :
      marg z i s = (1 / 2 : ℝ) • ((1 : ℝ), if s then v i else -v i) := by
    apply Prod.ext
    · fin_cases i <;> cases s <;>
        simp [marg, z, fill, f, Fin.sum_univ_four] at sumq ⊢ <;> linarith
    · fin_cases i <;> cases s <;> simp [marg, z, fill, f, w, pts] <;> module
  have slice (i s) : marg (fun t ↦ (L.mats t).mat) i s = unbiasedEffect (v i) s := by
    change marg (pauli ∘ z) i s = _; rw [← marg_map, m, effect_eq]
  exact ⟨L, fun s ↦ ⟨slice 0 s, slice 1 s, slice 2 s⟩⟩

/-- **Yu–Oh criterion for three unbiased binary qubit observables.** Let $a,b,c$ be the three
Bloch vectors. One eight-outcome POVM realizes all six marginal effects if and only if some
point in Euclidean three-space has total distance at most four from the signed sums $a+b+c$,
$a-b-c$, $-a+b-c$ and $-a-b+c$.

Source: S. Yu and C. H. Oh, *Quantum contextuality and joint measurement of three observables
of a qubit*, preprint, read in
[arXiv:1312.6470v1, Theorem 4, p. 4, (13)–(14)](https://arxiv.org/pdf/1312.6470v1#page=4)
and the supplemental proof, p. 8, (s.21)–(s.23).
Yu and Oh state the bound at a Fermat–Torricelli minimizer and credit Pal and Ghosh [33] with
prior necessity. Here the bound is stated equivalently as existence of a center. -/
public theorem hasJointMeasurement_iff (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    HasJointMeasurement v ↔ ∃ x, ‖v 0 + v 1 + v 2 - x‖ + ‖v 0 - v 1 - v 2 - x‖ +
      ‖-v 0 + v 1 - v 2 - x‖ + ‖-v 0 - v 1 + v 2 - x‖ ≤ 4 := by
  have h : HasJointMeasurement v ↔ ∃ x, ∑ i, ‖pts v i - x‖ ≤ 4 :=
    ⟨need v, fun ⟨x, h⟩ ↦ sufficient v x h⟩
  simpa [pts, Fin.sum_univ_four, add_assoc] using h

end PhyslibExt.QuantumInfo.TripleQubit
