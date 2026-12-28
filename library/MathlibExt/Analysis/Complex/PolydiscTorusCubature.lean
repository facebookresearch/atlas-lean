/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite torus cubature at a point in the open polydisc

The scalar moments through degree $N$ can be realized on $N+1$ unit-circle nodes. Products
of the scalar rules give a single positive rule for all polynomials of the prescribed degree.
-/

open Matrix Finset
open scoped ComplexConjugate

namespace PolydiscCubature

private abbrev Idx (n : ℕ) := Fin (n + 2)

private abbrev Mat (n : ℕ) := Matrix (Idx n) (Idx n) ℂ

private noncomputable def shift (n : ℕ) (t : ℂ) (s : ℝ) : Mat n := Matrix.of
  (Fin.cons (Pi.single 0 t + Pi.single (Fin.last (n + 1)) (s : ℂ))
    (Fin.cons (Pi.single 0 (s : ℂ) + Pi.single (Fin.last (n + 1)) (-conj t))
      (fun i : Fin n ↦ Pi.single i.succ.castSucc 1)))

private lemma first {n} (t : ℂ) (s : ℝ) (x : Idx n → ℂ) :
    (shift n t s *ᵥ x) 0 = t * x 0 + s * x (Fin.last (n + 1)) := by
  simp only [mulVec, shift, Matrix.of_apply, Fin.cons_zero, add_dotProduct, single_dotProduct]

private lemma second {n} (t : ℂ) (s : ℝ) (x : Idx n → ℂ) :
    (shift n t s *ᵥ x) (0 : Fin (n + 1)).succ = s * x 0 + (-conj t) * x (Fin.last (n + 1)) := by
  simp only [mulVec, shift, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, add_dotProduct,
    single_dotProduct]

private lemma tail {n} (t : ℂ) (s : ℝ) (x : Idx n → ℂ) (i : Fin n) :
    (shift n t s *ᵥ x) i.succ.succ = x i.succ.castSucc := by
  change Pi.single i.succ.castSucc 1 ⬝ᵥ x = _
  rw [single_dotProduct, one_mul]

private lemma unitary_shift (n : ℕ) (t : ℂ) (s : ℝ) (h : (s : ℂ) ^ 2 + t * conj t = 1) :
    shift n t s ∈ unitaryGroup (Idx n) ℂ := by
  apply mem_unitaryGroup_iff.mpr; ext i j
  change (shift n t s *ᵥ (fun k ↦ conj (shift n t s j k))) i = (1 : Mat n) i j
  have hn : (0 : Idx n) ≠ Fin.last (n + 1) := fun e ↦ by have := congrArg Fin.val e; simp at this
  have hm (i : Fin n) : Fin.last (n + 1) ≠ i.castSucc.succ := by
    intro eq; have := congrArg Fin.val eq; simp at this; omega
  have hz (i : Fin n) : i.succ.succ ≠ (1 : Idx n) := by
    intro eq; have := congrArg Fin.val eq; simp at this
  have e₁ : t * conj t + (s : ℂ) * s = 1 := by linear_combination h
  have e₂ : (s : ℂ) * s + conj t * t = 1 := by linear_combination h
  have e₃ : t * (s : ℂ) + -(s * t) = 0 := by ring
  have e₄ : (s : ℂ) * conj t + -(conj t * s) = 0 := by ring
  revert i j; intro i; refine Fin.cases ?_ (Fin.cases ?_ (fun k ↦ ?_)) i
  all_goals intro j; first | rw [first] | rw [second] | rw [tail]
  all_goals refine Fin.cases ?_ (Fin.cases ?_ (fun l ↦ ?_)) j
  all_goals simp [shift, Pi.single_apply, Matrix.one_apply, hn, hz, hm, Ne.symm hn, eq_comm,
    e₁, e₂, e₃, e₄]


private lemma moments (n : ℕ) (t : ℂ) (s : ℝ) (m : ℕ) (hm : m ≤ n + 1) :
    ((shift n t s) ^ m) 0 0 = t ^ m := by
  let U := shift n t s
  let v (d : ℕ) := (U ^ d) *ᵥ Pi.single (0 : Idx n) 1
  have recur (d : ℕ) : v (d + 1) = U *ᵥ v d := by dsimp only [v]; rw [mulVec_mulVec, pow_succ']
  -- Before the final shift the last coordinate is zero, so it cannot affect the moment.
  have claim (d : ℕ) (hd : d ≤ n + 1) : v d 0 = t ^ d ∧ ∀ j : Idx n, d < j.val → v d j = 0 := by
    induction d with
    | zero =>
      constructor
      · simp [v]
      · intro j hj; simpa only [v, pow_zero, Matrix.mulVec_single_one, col_apply] using
          (Matrix.one_apply_ne (α := ℂ) (show j ≠ 0 by intro e; simp [e] at hj))
    | succ d ih =>
      obtain ⟨he, ht⟩ := ih (by omega)
      have end0 := ht (Fin.last (n + 1)) (by simp; omega)
      rw [recur]; constructor
      · rw [first, he, end0]; simp [pow_succ']
      · intro j hj; cases j using Fin.cases with
        | zero => simp at hj
        | succ j => cases j using Fin.cases with
                    | zero => simp at hj
                    | succ k =>
                      rw [tail]; apply ht; simp only [Fin.val_castSucc, Fin.val_succ] at *; omega
  simpa [v, Matrix.mulVec_single_one, U] using (claim m hm).1

private lemma spectral {n : ℕ} (U : unitaryGroup (Idx n) ℂ) :
    ∃ (w : Idx n → ℂ) (b : Idx n → ℝ), (∀ j, ‖w j‖ = 1) ∧ (∀ j, 0 ≤ b j) ∧
      (∑ j, b j) = 1 ∧ ∀ m : ℕ, ((U : Mat n) ^ m) 0 0 = ∑ j, (b j : ℂ) * (w j) ^ m := by
  obtain ⟨P, hP, w, hw⟩ :=
    Matrix.exists_unitary_diagonal_of_isStarNormal (M := (U : Mat n)) (by infer_instance)
  let V : unitaryGroup (Idx n) ℂ := ⟨P, hP⟩
  let F := Unitary.conjStarAlgAut ℂ (Mat n) V
  have hd : F.symm (U : Mat n) = diagonal w := hw
  have e : (U : Mat n) = F (diagonal w) := F.symm_apply_eq.mp hd
  have hu : diagonal w ∈ unitaryGroup (Idx n) ℂ := hw ▸ (star V * U * V).property
  have unit (j) : ‖w j‖ = 1 := by
    have a := congrArg (fun B : Mat n ↦ B j j) (Matrix.mem_unitaryGroup_iff'.mp hu)
    have eq : conj (w j) * w j = 1 := by simpa [Matrix.mul_diagonal] using a
    rw [Complex.conj_mul'] at eq
    have h := congrArg Complex.re eq
    simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at h
    nlinarith [norm_nonneg (w j)]
  let b := fun j ↦ Complex.normSq (P 0 j)
  have hm (m : ℕ) : ((U : Mat n) ^ m) 0 0 = ∑ j, (b j : ℂ) * (w j) ^ m := by
    rw [e, ← map_pow, diagonal_pow]; change (P * diagonal (w ^ m) * Pᴴ) 0 0 = _
    rw [Matrix.mul_apply]; apply sum_congr rfl; intro j _
    simp only [Matrix.mul_diagonal, conjTranspose_apply, Pi.pow_apply, RCLike.star_def, b,
      ← Complex.mul_conj]; ring
  refine ⟨w, b, unit, fun j ↦ Complex.normSq_nonneg _, ?_, hm⟩
  have h := hm 0; simp only [pow_zero, mul_one, ← Complex.ofReal_sum, Matrix.one_apply_eq] at h
  exact_mod_cast h.symm

private lemma scalar (N : ℕ) (t : ℂ) (ht : ‖t‖ < 1) :
    ∃ (w : Fin (N + 1) → ℂ) (b : Fin (N + 1) → ℝ), (∀ j, ‖w j‖ = 1) ∧ (∀ j, 0 ≤ b j) ∧
      (∑ j, b j) = 1 ∧ ∀ m ≤ N, t ^ m = ∑ j, (b j : ℂ) * (w j) ^ m := by
  cases N with
  | zero =>
    refine ⟨fun _ ↦ 1, fun _ ↦ 1, by simp, by simp, by simp, ?_⟩
    intro m hm
    obtain rfl : m = 0 := by omega
    simp
  | succ n =>
    let s := Real.sqrt (1 - ‖t‖ ^ 2)
    have hs : s ^ 2 = 1 - ‖t‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg t])
    have norm : (s : ℂ) ^ 2 + t * conj t = 1 := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, hs]; push_cast; ring
    let U : unitaryGroup (Idx n) ℂ := ⟨shift n t s, unitary_shift n t s norm⟩
    obtain ⟨w, b, h₁, h₂, h₃, h₄⟩ := spectral U
    exact ⟨w, b, h₁, h₂, h₃, fun m hm ↦ (moments n t s m hm).symm.trans (h₄ m)⟩

private lemma exact_poly {N : ℕ} {t : ℂ} {w : Fin (N + 1) → ℂ} {b : Fin (N + 1) → ℝ}
    (h : ∀ m ≤ N, t ^ m = ∑ j, (b j : ℂ) * (w j) ^ m) (p : Polynomial ℂ) (hp : p.natDegree ≤ N) :
    p.eval t = ∑ j, (b j : ℂ) * p.eval (w j) := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum, mul_sum]
  rw [sum_comm (s := univ) (t := p.support)]; apply sum_congr rfl; intro m hm
  have hd := (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hm)).trans hp
  rw [h m hd, mul_sum]
  apply sum_congr rfl; intro j _; ring

private lemma strict_nodes {N : ℕ} {t : ℂ} {w : Fin (N + 1) → ℂ} {b : Fin (N + 1) → ℝ}
    (ht : ‖t‖ < 1) (hw : ∀ j, ‖w j‖ = 1) (hb : ∀ j, 0 ≤ b j)
    (h : ∀ m ≤ N, t ^ m = ∑ j, (b j : ℂ) * (w j) ^ m) : Function.Injective w ∧ ∀ j, 0 < b j := by
  classical
  -- The polynomial vanishing at every slot but j certifies strict positivity and distinctness.
  have one (j : Fin (N + 1)) : b j ≠ 0 ∧ ∀ i, i ≠ j → w i ≠ w j := by
    let p := ∏ i ∈ univ.erase j, (Polynomial.X - Polynomial.C (w i))
    have deg : p.natDegree ≤ N := (Polynomial.natDegree_prod_le ..).trans (by simp)
    have ev (z : ℂ) : p.eval z = ∏ i ∈ univ.erase j, (z - w i) := by simp [p, Polynomial.eval_prod]
    have vanish (i) (hi : i ≠ j) : p.eval (w i) = 0 := by
      rw [ev]; exact prod_eq_zero (mem_erase.mpr ⟨hi, mem_univ i⟩) (sub_self _)
    have nz : p.eval t ≠ 0 := by
      rw [ev]; apply prod_ne_zero_iff.mpr; intro i _
      apply sub_ne_zero.mpr; intro eq; rw [eq, hw i] at ht; exact lt_irrefl _ ht
    have eq := exact_poly h p deg
    rw [sum_eq_single j (fun i _ hi ↦ by simp [vanish i hi]) (by simp)] at eq
    refine ⟨fun he ↦ nz (by simp [eq, he]), ?_⟩
    intro i hi he; exact nz (by rw [eq, ← he, vanish i hi, mul_zero])
  refine ⟨fun i j hij ↦ ?_, fun j ↦ lt_of_le_of_ne (hb j) (one j).1.symm⟩
  by_contra hne; exact (one j).2 i hne hij

/-- **A finite torus rule evaluates all bounded-degree polynomials at a polydisc point.**

Fix $t$ in the open unit polydisc in $\mathbb C^k$ and a nonnegative integer $N$. There
are $(N+1)^k$ distinct nodes $w_J$ on the unit torus and strictly positive real weights
$a_J$ of sum one such that

$$p(t)=\sum_J a_J p(w_J)$$

for every complex polynomial $p$ of total degree at most $N$. The index $J$ chooses one
of $N+1$ scalar slots for each coordinate. Nodes and weights may depend on $t$ and $N$,
but not on $p$.

Source: E. Levy and O. M. Shalit, *Dilation theory in finite dimensions: the possible, the
impossible and the unknown*, Rocky Mountain Journal of Mathematics 44 (2014), no. 1, 203–221,
[DOI](https://doi.org/10.1216/rmj-2014-44-1-203), read in
[arXiv:1012.4514v2](https://arxiv.org/pdf/1012.4514v2#page=9), Theorem 4.3, p. 5,
Theorem 4.7 (9), p. 8, and Corollary 4.8 (10), p. 9. The corollary states the rule with
nonnegative weights. Strict positivity and distinctness for this product construction,
and the cases $N=0$ and $k=0$, are proved here. -/
public theorem exists_positive_torus_rule {k N : ℕ} (t : Fin k → ℂ) (ht : ∀ i, ‖t i‖ < 1) :
    ∃ (w : (Fin k → Fin (N + 1)) → Fin k → ℂ) (a : (Fin k → Fin (N + 1)) → ℝ),
      Function.Injective w ∧ (∀ J i, ‖w J i‖ = 1) ∧ (∀ J, 0 < a J) ∧ (∑ J, a J) = 1 ∧
      ∀ p : MvPolynomial (Fin k) ℂ, p.totalDegree ≤ N → MvPolynomial.eval t p =
        ∑ J, (a J : ℂ) * MvPolynomial.eval (w J) p := by
  classical
  choose z b hz hb sums hm using fun i ↦ scalar N (t i) (ht i)
  have strict i := strict_nodes (ht i) (hz i) (hb i) (hm i)
  let w := fun (J : Fin k → Fin (N + 1)) i ↦ z i (J i)
  let a := fun (J : Fin k → Fin (N + 1)) ↦ ∏ i, b i (J i)
  refine ⟨w, a, fun J K h ↦ funext fun i ↦ (strict i).1 (congrFun h i), fun J i ↦ hz _ _,
    fun J ↦ prod_pos (fun i _ ↦ (strict i).2 _), ?_, ?_⟩
  · change (∑ J : Fin k → Fin (N + 1), ∏ i, b i (J i)) = 1
    rw [← Fintype.prod_sum]; simp [sums]
  · intro p hp
    have mon (d : Fin k →₀ ℕ) (hd : d ∈ p.support) : (∏ i, t i ^ d i) =
        ∑ J, (a J : ℂ) * ∏ i, w J i ^ d i := by
      have vel i := hm i (d i) ((MvPolynomial.monomial_le_degreeOf i hd).trans
        ((p.degreeOf_le_totalDegree i).trans hp))
      simp_rw [vel]; rw [Fintype.prod_sum]; apply sum_congr rfl; intro J _
      simp [a, w, prod_mul_distrib]
    simp only [MvPolynomial.eval_eq', mul_sum]; rw [sum_comm (s := univ) (t := p.support)]
    apply sum_congr rfl; intro d hd; rw [mon d hd, mul_sum]; apply sum_congr rfl; intro J _; ring

end PolydiscCubature
