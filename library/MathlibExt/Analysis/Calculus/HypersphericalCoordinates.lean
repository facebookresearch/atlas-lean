/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Local volume factor of hyperspherical coordinates

This module defines the $n$-dimensional hyperspherical coordinate map ($n = m + 2 \ge 2$)
and computes the absolute determinant of its coordinate Jacobian matrix on the open
parameter chart. For $p = (r, \theta_1, \ldots, \theta_{n-1})$ satisfying $r > 0$,
$0 < \theta_j < \pi$ for $1 \le j \le n - 2$, and $0 < \theta_{n-1} < 2\pi$, it proves
the chart formula (with an empty product equal to one)
$$|\det D\Phi(r, \theta_1, \ldots, \theta_{n-1})|
  = r^{n-1} \prod_{j=1}^{n-2} (\sin \theta_j)^{n-1-j}.$$
Unlike the signed determinant identity below, this absolute-value formula requires the
chart domain restrictions (for instance, when $n = 2$ and $r = -1$, $|\det D\Phi| = 1$
whereas the right-hand side is $-1$).

The proof proceeds by induction on $m$. For $m = 0$ this is the standard $2 \times 2$ polar
coordinate Jacobian determinant $r(\cos^2 \theta_1 + \sin^2 \theta_1) = r$. In the inductive step
$m \to m + 1$, the map factors as $\Phi_{m+1} = G_m \circ H_m$, where $H_m$ applies polar
coordinates to the first two variables $(r, \theta_1)$ and fixes the remaining coordinates, while
$G_m$ fixes the first coordinate and applies $\Phi_m$ to the remaining $m + 2$ coordinates. The
chain rule for Jacobian matrices and block-matrix determinant formulas yield the signed identity
$$\det D\Phi_m(p) = r^{m+1} \prod_{j=1}^{m} (\sin \theta_j)^{m+1-j}$$
for all real inputs $p \in \mathbb{R}^{m+2}$; on the chart domain above, $r > 0$ and
$\sin \theta_j > 0$ ($1 \le j \le m$) make the right-hand side nonnegative, giving the
absolute-value chart formula.

The hypothesis `_h_last` on the final angle $\theta_{n-1} \in (0, 2\pi)$ in
`abs_det_jacobianMatrix_hypersphericalMap` is retained to match the open parameter domain of the
hyperspherical coordinate chart, and is unused in the determinant computation because
$\cos^2 \theta_{n-1} + \sin^2 \theta_{n-1} = 1$ holds for every real $\theta_{n-1}$.

## Main declarations

* `hypersphericalMap`: the hyperspherical coordinate map $\Phi_m : \mathbb{R}^{m+2} \to
  \mathbb{R}^{m+2}$ into Euclidean space.
* `abs_det_jacobianMatrix_hypersphericalMap`: the absolute Jacobian determinant formula on the
  open parameter domain.

## References

* [J. Kinnunen, *Partial Differential Equations*
  (Chapter 7, items 38–39, pp. 196–197)][kinnunen2025pde] (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Analysis.Calculus.HypersphericalCoordinates

open scoped BigOperators

/-- **Hyperspherical coordinate map.** For a natural number $m$, put $n=m+2$. Write
$p=(r,\theta_1,\ldots,\theta_{n-1})$. The map $\Phi\colon\mathbb{R}^n\to\mathbb{R}^n$
into Euclidean space has coordinates
$x_i=r(\prod_{j=1}^{i-1}\sin\theta_j)\cos\theta_i$ for $1\le i<n$, and
$x_n=r\prod_{j=1}^{n-1}\sin\theta_j$. An empty product is one.

Source: [J. Kinnunen, *Partial Differential Equations*
(Chapter 7, items 38–39, pp. 196–197)][kinnunen2025pde] (not read; unverified). -/
public noncomputable def hypersphericalMap (m : ℕ) (p : Fin (m + 2) → ℝ) :
    MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted.Rn (m + 2) :=
  (EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm (fun i =>
    p 0 * (∏ j ∈ Finset.univ.filter
      (fun j : Fin (m + 2) => 0 < j.val ∧ j.val ≤ i.val), Real.sin (p j)) *
      (if i.val < m + 1 then Real.cos (p (i + 1)) else 1))

-- Underlying coordinate map `ℝ^{m+2} → ℝ^{m+2}` of `hypersphericalMap m`.
private noncomputable def coordMap (m : ℕ) (p : Fin (m + 2) → ℝ) : Fin (m + 2) → ℝ :=
  fun i =>
    p 0 * (∏ j ∈ Finset.univ.filter
      (fun j : Fin (m + 2) => 0 < j.val ∧ j.val ≤ i.val), Real.sin (p j)) *
      (if i.val < m + 1 then Real.cos (p (i + 1)) else 1)

-- First factor `H_m`: polar map on coordinates `(0, 1)`, identity on coordinates `≥ 2`.
private noncomputable def polarStep (m : ℕ) (p : Fin (m + 3) → ℝ) : Fin (m + 3) → ℝ :=
  Fin.cons (p 0 * Real.cos (p 1))
    (Fin.cons (p 0 * Real.sin (p 1)) (fun k : Fin (m + 1) => p k.succ.succ))

-- Second factor `G_m`: identity on coordinate `0`, `coordMap m` on the tail.
private noncomputable def liftCoordMap (m : ℕ) (q : Fin (m + 3) → ℝ) : Fin (m + 3) → ℝ :=
  Fin.cons (q 0) (coordMap m (Fin.tail q))

-- `coordMap` is differentiable everywhere.
private lemma differentiableAt_coordMap (m : ℕ) (p : Fin (m + 2) → ℝ) :
    DifferentiableAt ℝ (coordMap m) p := by
  refine differentiableAt_pi.mpr fun i => ?_
  unfold coordMap
  refine ((differentiableAt_apply 0 p).mul ?_).mul ?_
  · have hprod : ∀ s : Finset (Fin (m + 2)),
        DifferentiableAt ℝ (fun q : Fin (m + 2) → ℝ => ∏ j ∈ s, Real.sin (q j)) p := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        have hstep : (fun q : Fin (m + 2) → ℝ => ∏ j ∈ Finset.cons a s ha, Real.sin (q j)) =
            fun q => Real.sin (q a) * ∏ j ∈ s, Real.sin (q j) := by
          funext q; exact Finset.prod_cons ha
        rw [hstep]
        exact (Real.differentiableAt_sin.comp p (differentiableAt_apply a p)).mul ih
    exact hprod _
  · split_ifs
    · exact Real.differentiableAt_cos.comp p (differentiableAt_apply (i + 1) p)
    · exact differentiableAt_const 1

-- `polarStep` is differentiable everywhere.
private lemma differentiableAt_polarStep (m : ℕ) (p : Fin (m + 3) → ℝ) :
    DifferentiableAt ℝ (polarStep m) p := by
  refine differentiableAt_pi.mpr fun i => ?_
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp only [polarStep, Fin.cons_zero]
    exact (differentiableAt_apply 0 p).mul
      (Real.differentiableAt_cos.comp p (differentiableAt_apply 1 p))
  · refine Fin.cases ?_ (fun k => ?_) i'
    · simp only [polarStep, Fin.cons_succ, Fin.cons_zero]
      exact (differentiableAt_apply 0 p).mul
        (Real.differentiableAt_sin.comp p (differentiableAt_apply 1 p))
    · simp only [polarStep, Fin.cons_succ]
      exact differentiableAt_apply k.succ.succ p

-- `liftCoordMap` is differentiable everywhere.
private lemma differentiableAt_liftCoordMap (m : ℕ) (q : Fin (m + 3) → ℝ) :
    DifferentiableAt ℝ (liftCoordMap m) q := by
  have htail : DifferentiableAt ℝ
      (Fin.tail : (Fin (m + 3) → ℝ) → (Fin (m + 2) → ℝ)) q :=
    differentiableAt_pi.mpr fun k => differentiableAt_apply k.succ q
  refine differentiableAt_pi.mpr fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [liftCoordMap, Fin.cons_zero]
    exact differentiableAt_apply 0 q
  · simp only [liftCoordMap, Fin.cons_succ]
    exact (differentiableAt_pi.mp (differentiableAt_coordMap m (Fin.tail q)) k).comp q htail

-- Adding `1` to `i : Fin (n + 1)` with `i.val < n` gives value `i.val + 1`.
private lemma fin_add_one_val {n : ℕ} (i : Fin (n + 1)) (hi : i.val < n) :
    (i + 1).val = i.val + 1 := by
  have h1 : (1 : Fin (n + 1)).val = 1 := by
    change 1 % (n + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  exact Nat.mod_eq_of_lt (by omega)

-- Value of `1` in `Fin (n + 2)`.
private lemma fin_one_val (n : ℕ) : (1 : Fin (n + 2)).val = 1 := by
  simp

-- Factorization `coordMap (m + 1) = liftCoordMap m ∘ polarStep m`.
private lemma coordMap_succ_eq_comp (m : ℕ) :
    coordMap (m + 1) = liftCoordMap m ∘ polarStep m := by
  funext p i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [Function.comp_apply, liftCoordMap, polarStep, Fin.cons_zero, coordMap]
    have hfilt : Finset.univ.filter
        (fun j : Fin (m + 1 + 2) => 0 < j.val ∧ j.val ≤ (0 : Fin (m + 1 + 2)).val) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ h => not_lt_of_ge h.2 h.1
    have h01 : (0 : Fin (m + 1 + 2)) + 1 = 1 := by simp
    rw [hfilt, Finset.prod_empty, mul_one, h01]
    simp
  · simp only [Function.comp_apply, liftCoordMap, Fin.cons_succ, coordMap]
    have htail0 : Fin.tail (polarStep m p) 0 = p 0 * Real.sin (p 1) := by
      simp [Fin.tail, polarStep]
    have htail_succ : ∀ j : Fin (m + 2),
        0 < j.val → Fin.tail (polarStep m p) j = p j.succ := by
      intro j hj
      have hj0 : j ≠ 0 := by intro h; subst h; simp at hj
      obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj0
      simp [Fin.tail, polarStep]
    have h1val : (1 : Fin (m + 1 + 2)).val = 1 := fin_one_val (m + 1)
    have hprod :
        ∏ j ∈ Finset.univ.filter
            (fun j : Fin (m + 1 + 2) => 0 < j.val ∧ j.val ≤ k.succ.val),
          Real.sin (p j) =
        Real.sin (p 1) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => 0 < j.val ∧ j.val ≤ k.val),
            Real.sin (Fin.tail (polarStep m p) j) := by
      have hmem1 : (1 : Fin (m + 1 + 2)) ∈
          Finset.univ.filter (fun j : Fin (m + 1 + 2) => 0 < j.val ∧ j.val ≤ k.succ.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1val, Fin.val_succ]
        omega
      rw [← Finset.mul_prod_erase _ _ hmem1]
      congr 1
      refine Finset.prod_bij (fun (a : Fin (m + 1 + 2)) ha =>
          (⟨a.val - 1, by omega⟩ : Fin (m + 2))) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.val_succ] at ha ⊢
        have ha1 : a.val ≠ 1 := by
          intro h; apply ha.1; ext; rw [h1val]; exact h
        omega
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
        have hv := congrArg Fin.val heq
        dsimp at hv
        ext; omega
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨b.succ, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_, ?_⟩
          · intro h
            have hv := congrArg Fin.val h
            rw [Fin.val_succ, h1val] at hv
            omega
          · simp [Fin.val_succ]
          · simp only [Fin.val_succ]; omega
        · ext; simp
      · intro a ha
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have ha1 : a.val ≠ 1 := by
          intro h; apply ha.1; ext; rw [h1val]; exact h
        have hpos : 0 < (⟨a.val - 1, by omega⟩ : Fin (m + 2)).val := by dsimp; omega
        rw [htail_succ _ hpos]
        congr 2
        ext; simp; omega
    have hcos :
        (if k.succ.val < m + 2 then Real.cos (p (k.succ + 1)) else 1) =
        (if k.val < m + 1 then Real.cos (Fin.tail (polarStep m p) (k + 1)) else 1) := by
      have hiff : k.succ.val < m + 2 ↔ k.val < m + 1 := by simp [Fin.val_succ]
      by_cases hk : k.val < m + 1
      · have hks : k.succ.val < m + 2 := hiff.mpr hk
        simp only [hk, hks, ↓reduceIte]
        have hpos : 0 < (k + 1).val := by rw [fin_add_one_val k hk]; omega
        rw [htail_succ (k + 1) hpos]
        congr 2
        ext
        rw [fin_add_one_val k.succ hks, Fin.val_succ, Fin.val_succ, fin_add_one_val k hk]
      · simp [hk]
    rw [htail0, hprod, hcos]
    ring

-- Helpers for evaluating a coordinate of `x + t • Pi.single j 1`.
private lemma pi_add_smul_single_same {n : ℕ} (x : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    (x + t • (Pi.single j (1 : ℝ) : Fin n → ℝ)) j = x j + t := by
  simp

private lemma pi_add_smul_single_ne {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (h : i ≠ j)
    (t : ℝ) : (x + t • (Pi.single j (1 : ℝ) : Fin n → ℝ)) i = x i := by
  simp [Pi.single_eq_of_ne h]

-- Base case `m = 0`: determinant of the 2×2 polar Jacobian is `p 0`.
private lemma det_jacobianMatrix_coordMap_zero (p : Fin 2 → ℝ) :
    (MetaMathlibExt.jacobianMatrix (coordMap 0) p).det = p 0 := by
  have hfilt0 : Finset.univ.filter (fun j : Fin 2 => 0 < j.val ∧ j.val ≤ 0) = ∅ := by
    ext j; fin_cases j <;> simp
  have hfilt1 : Finset.univ.filter (fun j : Fin 2 => 0 < j.val ∧ j.val ≤ 1) = {1} := by
    ext j; fin_cases j <;> simp
  have hc00 : MetaMathlibExt.jacobianMatrix (coordMap 0) p 0 0 = Real.cos (p 1) := by
    rw [MetaMathlibExt.jacobianMatrix_apply]
    have hfun : (fun t : ℝ => coordMap 0 (p + t • Pi.single 0 (1 : ℝ)) 0) =
        fun t : ℝ => (p 0 + t) * Real.cos (p 1) := by
      funext t
      have h01 : (0 : Fin 2) + 1 = 1 := rfl
      simp only [coordMap, Fin.val_zero, hfilt0, Finset.prod_empty, mul_one,
        show (0 : ℕ) < 0 + 1 by omega, ↓reduceIte, h01]
      rw [pi_add_smul_single_same p 0 t, pi_add_smul_single_ne p (by decide : (1 : Fin 2) ≠ 0) t]
    rw [hfun]
    have hd := ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).mul_const (Real.cos (p 1))
    simp at hd
    exact hd.deriv
  have hc01 : MetaMathlibExt.jacobianMatrix (coordMap 0) p 0 1 = -p 0 * Real.sin (p 1) := by
    rw [MetaMathlibExt.jacobianMatrix_apply]
    have hfun : (fun t : ℝ => coordMap 0 (p + t • Pi.single 1 (1 : ℝ)) 0) =
        fun t : ℝ => p 0 * Real.cos (p 1 + t) := by
      funext t
      have h01 : (0 : Fin 2) + 1 = 1 := rfl
      simp only [coordMap, Fin.val_zero, hfilt0, Finset.prod_empty, mul_one,
        show (0 : ℕ) < 0 + 1 by omega, ↓reduceIte, h01]
      rw [pi_add_smul_single_ne p (by decide : (0 : Fin 2) ≠ 1) t, pi_add_smul_single_same p 1 t]
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ => p 0 * Real.cos (p 1 + t))
        (p 0 * (-Real.sin (p 1))) 0 := by
      have harg : HasDerivAt (fun t : ℝ => p 1 + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (p 1)
      have hcos := (Real.hasDerivAt_cos (p 1 + 0)).comp (0 : ℝ) harg
      simpa using hcos.const_mul (p 0)
    rw [hd.deriv]; ring
  have hc10 : MetaMathlibExt.jacobianMatrix (coordMap 0) p 1 0 = Real.sin (p 1) := by
    rw [MetaMathlibExt.jacobianMatrix_apply]
    have hfun : (fun t : ℝ => coordMap 0 (p + t • Pi.single 0 (1 : ℝ)) 1) =
        fun t : ℝ => (p 0 + t) * Real.sin (p 1) := by
      funext t
      have hv1 : (1 : Fin 2).val = 1 := rfl
      simp only [coordMap, hv1, hfilt1, Finset.prod_singleton,
        show ¬((1 : ℕ) < 0 + 1) by omega, ↓reduceIte, mul_one]
      rw [pi_add_smul_single_same p 0 t, pi_add_smul_single_ne p (by decide : (1 : Fin 2) ≠ 0) t]
    rw [hfun]
    have hd := ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).mul_const (Real.sin (p 1))
    simp at hd
    exact hd.deriv
  have hc11 : MetaMathlibExt.jacobianMatrix (coordMap 0) p 1 1 = p 0 * Real.cos (p 1) := by
    rw [MetaMathlibExt.jacobianMatrix_apply]
    have hfun : (fun t : ℝ => coordMap 0 (p + t • Pi.single 1 (1 : ℝ)) 1) =
        fun t : ℝ => p 0 * Real.sin (p 1 + t) := by
      funext t
      have hv1 : (1 : Fin 2).val = 1 := rfl
      simp only [coordMap, hv1, hfilt1, Finset.prod_singleton,
        show ¬((1 : ℕ) < 0 + 1) by omega, ↓reduceIte, mul_one]
      rw [pi_add_smul_single_ne p (by decide : (0 : Fin 2) ≠ 1) t, pi_add_smul_single_same p 1 t]
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ => p 0 * Real.sin (p 1 + t))
        (p 0 * Real.cos (p 1)) 0 := by
      have harg : HasDerivAt (fun t : ℝ => p 1 + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (p 1)
      have hsin := (Real.hasDerivAt_sin (p 1 + 0)).comp (0 : ℝ) harg
      simpa using hsin.const_mul (p 0)
    exact hd.deriv
  rw [Matrix.det_fin_two, hc00, hc01, hc10, hc11]
  calc Real.cos (p 1) * (p 0 * Real.cos (p 1)) - -p 0 * Real.sin (p 1) * Real.sin (p 1)
      = p 0 * (Real.sin (p 1) ^ 2 + Real.cos (p 1) ^ 2) := by ring
    _ = p 0 := by rw [Real.sin_sq_add_cos_sq, mul_one]

-- Determinant of the Jacobian of `polarStep m` is `p 0`.
private lemma det_jacobianMatrix_polarStep (m : ℕ) (p : Fin (m + 3) → ℝ) :
    (MetaMathlibExt.jacobianMatrix (polarStep m) p).det = p 0 := by
  let e : Fin 2 ⊕ Fin (m + 1) ≃ Fin (m + 3) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    !![Real.cos (p 1), -p 0 * Real.sin (p 1);
       Real.sin (p 1), p 0 * Real.cos (p 1)]
  have h1eq : (1 : Fin (m + 3)) = (0 : Fin (m + 2)).succ := by ext; simp
  have h01ne : (0 : Fin (m + 3)) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
  have h10ne : (1 : Fin (m + 3)) ≠ 0 := h01ne.symm
  have he0 : e (Sum.inl 0) = 0 := by ext; simp [e]
  have he1 : e (Sum.inl 1) = 1 := by ext; simp [e]
  have hre : Matrix.reindex e.symm e.symm (MetaMathlibExt.jacobianMatrix (polarStep m) p) =
      Matrix.fromBlocks A 0 0 1 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₁, MetaMathlibExt.jacobianMatrix_apply]
        fin_cases i <;> fin_cases j <;> dsimp only
        · change deriv (fun t => polarStep m (p + t • Pi.single (e (Sum.inl 0)) 1)
              (e (Sum.inl 0))) 0 = A 0 0
          rw [he0]
          have hfun : (fun t : ℝ => polarStep m (p + t • Pi.single 0 (1 : ℝ)) 0) =
              fun t : ℝ => (p 0 + t) * Real.cos (p 1) := by
            funext t
            simp only [polarStep, Fin.cons_zero]
            rw [pi_add_smul_single_same p 0 t, pi_add_smul_single_ne p h10ne t]
          rw [hfun]
          have hd := ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).mul_const (Real.cos (p 1))
          simp [A] at hd ⊢
        · change deriv (fun t => polarStep m (p + t • Pi.single (e (Sum.inl 1)) 1)
              (e (Sum.inl 0))) 0 = A 0 1
          rw [he0, he1]
          have hfun : (fun t : ℝ => polarStep m (p + t • Pi.single 1 (1 : ℝ)) 0) =
              fun t : ℝ => p 0 * Real.cos (p 1 + t) := by
            funext t
            simp only [polarStep, Fin.cons_zero]
            rw [pi_add_smul_single_ne p h01ne t, pi_add_smul_single_same p 1 t]
          rw [hfun]
          have hd : HasDerivAt (fun t : ℝ => p 0 * Real.cos (p 1 + t))
              (p 0 * (-Real.sin (p 1))) 0 := by
            have harg := (hasDerivAt_id (0 : ℝ)).const_add (p 1)
            simpa using ((Real.hasDerivAt_cos (p 1 + 0)).comp (0 : ℝ) harg).const_mul (p 0)
          simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hd.deriv]; ring
        · change deriv (fun t => polarStep m (p + t • Pi.single (e (Sum.inl 0)) 1)
              (e (Sum.inl 1))) 0 = A 1 0
          rw [he1, he0]
          have hfun : (fun t : ℝ => polarStep m (p + t • Pi.single 0 (1 : ℝ)) 1) =
              fun t : ℝ => (p 0 + t) * Real.sin (p 1) := by
            funext t
            have hp1 : polarStep m (p + t • (Pi.single 0 (1 : ℝ) : Fin (m + 3) → ℝ)) 1 =
                (p + t • (Pi.single 0 (1 : ℝ) : Fin (m + 3) → ℝ)) 0 *
                  Real.sin ((p + t • (Pi.single 0 (1 : ℝ) : Fin (m + 3) → ℝ)) 1) := by
              rw [h1eq]; simp only [polarStep, Fin.cons_succ, Fin.cons_zero]; rw [← h1eq]
            rw [hp1, pi_add_smul_single_same p 0 t, pi_add_smul_single_ne p h10ne t]
          rw [hfun]
          have hd := ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).mul_const (Real.sin (p 1))
          simp [A] at hd ⊢
        · change deriv (fun t => polarStep m (p + t • Pi.single (e (Sum.inl 1)) 1)
              (e (Sum.inl 1))) 0 = A 1 1
          rw [he1]
          have hfun : (fun t : ℝ => polarStep m (p + t • Pi.single 1 (1 : ℝ)) 1) =
              fun t : ℝ => p 0 * Real.sin (p 1 + t) := by
            funext t
            have hp1 : polarStep m (p + t • (Pi.single 1 (1 : ℝ) : Fin (m + 3) → ℝ)) 1 =
                (p + t • (Pi.single 1 (1 : ℝ) : Fin (m + 3) → ℝ)) 0 *
                  Real.sin ((p + t • (Pi.single 1 (1 : ℝ) : Fin (m + 3) → ℝ)) 1) := by
              rw [h1eq]; simp only [polarStep, Fin.cons_succ, Fin.cons_zero]; rw [← h1eq]
            rw [hp1, pi_add_smul_single_ne p h01ne t, pi_add_smul_single_same p 1 t]
          rw [hfun]
          have hd : HasDerivAt (fun t : ℝ => p 0 * Real.sin (p 1 + t))
              (p 0 * Real.cos (p 1)) 0 := by
            have harg := (hasDerivAt_id (0 : ℝ)).const_add (p 1)
            simpa using ((Real.hasDerivAt_sin (p 1 + 0)).comp (0 : ℝ) harg).const_mul (p 0)
          simpa [A] using hd.deriv
      | inr j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, MetaMathlibExt.jacobianMatrix_apply]
        have hne0 : (0 : Fin (m + 3)) ≠ e (Sum.inr j) := by
          intro h; have := congrArg Fin.val h; simp [e] at this
        have hne1 : (1 : Fin (m + 3)) ≠ e (Sum.inr j) := by
          intro h; have := congrArg Fin.val h; simp [e] at this
        fin_cases i <;> dsimp only
        · change deriv (fun t => polarStep m (p + t • Pi.single (e (Sum.inr j)) 1)
              (e (Sum.inl 0))) 0 = 0
          rw [he0]
          have hfun : (fun t : ℝ =>
              polarStep m (p + t • Pi.single (e (Sum.inr j)) (1 : ℝ)) 0) =
              fun _ : ℝ => p 0 * Real.cos (p 1) := by
            funext t
            simp only [polarStep, Fin.cons_zero]
            rw [pi_add_smul_single_ne p hne0 t, pi_add_smul_single_ne p hne1 t]
          rw [hfun, deriv_const]
        · change deriv (fun t => polarStep m (p + t • Pi.single (e (Sum.inr j)) 1)
              (e (Sum.inl 1))) 0 = 0
          rw [he1, h1eq]
          have hfun : (fun t : ℝ =>
              polarStep m (p + t • Pi.single (e (Sum.inr j)) (1 : ℝ)) (0 : Fin (m + 2)).succ) =
              fun _ : ℝ => p 0 * Real.sin (p 1) := by
            funext t
            simp only [polarStep, Fin.cons_succ, Fin.cons_zero]
            rw [pi_add_smul_single_ne p hne0 t, pi_add_smul_single_ne p hne1 t]
          rw [hfun, deriv_const]
    | inr i =>
      cases j with
      | inl j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, MetaMathlibExt.jacobianMatrix_apply]
        have hei : e (Sum.inr i) = i.succ.succ := by ext; simp [e]
        have hne : i.succ.succ ≠ e (Sum.inl j) := by
          intro h; have := congrArg Fin.val h; simp [e] at this; omega
        rw [hei]
        have hfun : (fun t : ℝ =>
            polarStep m (p + t • Pi.single (e (Sum.inl j)) (1 : ℝ)) i.succ.succ) =
            fun _ : ℝ => p i.succ.succ := by
          funext t
          simp only [polarStep, Fin.cons_succ]
          exact pi_add_smul_single_ne p hne t
        rw [hfun, deriv_const]
      | inr j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply, MetaMathlibExt.jacobianMatrix_apply]
        have hei : e (Sum.inr i) = i.succ.succ := by ext; simp [e]
        have hej : e (Sum.inr j) = j.succ.succ := by ext; simp [e]
        rw [hei, hej]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          have hfun : (fun t : ℝ =>
              polarStep m (p + t • Pi.single i.succ.succ (1 : ℝ)) i.succ.succ) =
              fun t : ℝ => p i.succ.succ + t := by
            funext t
            simp only [polarStep, Fin.cons_succ]
            exact pi_add_smul_single_same p i.succ.succ t
          rw [hfun]
          have hd := (hasDerivAt_id (0 : ℝ)).const_add (p i.succ.succ)
          simp at hd
          exact hd.deriv
        · have hne : i.succ.succ ≠ j.succ.succ := by
            intro h; apply hij; exact Fin.succ_injective _ (Fin.succ_injective _ h)
          simp only [hij, ↓reduceIte]
          have hfun : (fun t : ℝ =>
              polarStep m (p + t • Pi.single j.succ.succ (1 : ℝ)) i.succ.succ) =
              fun _ : ℝ => p i.succ.succ := by
            funext t
            simp only [polarStep, Fin.cons_succ]
            exact pi_add_smul_single_ne p hne t
          rw [hfun, deriv_const]
  rw [← Matrix.det_reindex_self e.symm (MetaMathlibExt.jacobianMatrix (polarStep m) p), hre,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, Matrix.det_fin_two]
  simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc Real.cos (p 1) * (p 0 * Real.cos (p 1)) - -p 0 * Real.sin (p 1) * Real.sin (p 1)
      = p 0 * (Real.sin (p 1) ^ 2 + Real.cos (p 1) ^ 2) := by ring
    _ = p 0 := by rw [Real.sin_sq_add_cos_sq, mul_one]

-- Determinant of the Jacobian of `liftCoordMap m` equals that of `coordMap m` at `Fin.tail q`.
private lemma det_jacobianMatrix_liftCoordMap (m : ℕ) (q : Fin (m + 3) → ℝ) :
    (MetaMathlibExt.jacobianMatrix (liftCoordMap m) q).det =
      (MetaMathlibExt.jacobianMatrix (coordMap m) (Fin.tail q)).det := by
  rw [Matrix.det_succ_row_zero]
  have hrow0 : ∀ j : Fin (m + 3),
      MetaMathlibExt.jacobianMatrix (liftCoordMap m) q 0 j = if j = 0 then 1 else 0 := by
    intro j
    rw [MetaMathlibExt.jacobianMatrix_apply]
    by_cases hj : j = 0
    · subst hj
      have hfun : (fun t : ℝ => liftCoordMap m (q + t • Pi.single 0 (1 : ℝ)) 0) =
          fun t : ℝ => q 0 + t := by
        funext t
        simp only [liftCoordMap, Fin.cons_zero]
        exact pi_add_smul_single_same q 0 t
      rw [hfun, ite_eq_left rfl]
      have hd := (hasDerivAt_id (0 : ℝ)).const_add (q 0)
      simp at hd
      exact hd.deriv
    · have hfun : (fun t : ℝ => liftCoordMap m (q + t • Pi.single j (1 : ℝ)) 0) =
          fun _ : ℝ => q 0 := by
        funext t
        simp only [liftCoordMap, Fin.cons_zero]
        exact pi_add_smul_single_ne q (Ne.symm hj) t
      rw [hfun, ite_eq_right hj, deriv_const]
  rw [Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, one_mul, hrow0 0, ↓reduceIte]
    have hsub : (MetaMathlibExt.jacobianMatrix (liftCoordMap m) q).submatrix
        Fin.succ (Fin.succAbove 0) =
        MetaMathlibExt.jacobianMatrix (coordMap m) (Fin.tail q) := by
      ext i j
      rw [Matrix.submatrix_apply, Fin.succAbove_zero,
        MetaMathlibExt.jacobianMatrix_apply, MetaMathlibExt.jacobianMatrix_apply]
      congr 1
      funext t
      have htail : Fin.tail (q + t • Pi.single j.succ (1 : ℝ)) =
          Fin.tail q + t • Pi.single j (1 : ℝ) := by
        funext k
        simp only [Fin.tail, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hk : k = j
        · subst hk; simp
        · have hne : k.succ ≠ j.succ := fun h => hk (Fin.succ_injective _ h)
          simp [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hne]
      simp [liftCoordMap, htail]
    rw [hsub]
  · intro j _ hj
    simp [hrow0 j, hj]
  · intro h; exact (h (Finset.mem_univ 0)).elim

-- Exact signed determinant identity for `coordMap m` at every point `p : Fin (m + 2) → ℝ`.
private theorem det_jacobianMatrix_coordMap (m : ℕ) (p : Fin (m + 2) → ℝ) :
    (MetaMathlibExt.jacobianMatrix (coordMap m) p).det =
      (p 0) ^ (m + 1) * ∏ j ∈ Finset.univ.filter
        (fun j : Fin (m + 2) => 0 < j.val ∧ j.val < m + 1),
          (Real.sin (p j)) ^ (m + 1 - j.val) := by
  induction m with
  | zero =>
    rw [det_jacobianMatrix_coordMap_zero]
    have hfilt : Finset.univ.filter (fun j : Fin 2 => 0 < j.val ∧ j.val < 1) = ∅ := by
      ext j; fin_cases j <;> simp
    rw [hfilt, Finset.prod_empty, mul_one, pow_one]
  | succ m ih =>
    rw [coordMap_succ_eq_comp,
      MetaMathlibExt.jacobianMatrix_comp (polarStep m) (liftCoordMap m) p
        (differentiableAt_polarStep m p) (differentiableAt_liftCoordMap m (polarStep m p)),
      Matrix.det_mul,
      det_jacobianMatrix_liftCoordMap,
      det_jacobianMatrix_polarStep,
      ih (Fin.tail (polarStep m p))]
    have htail0 : Fin.tail (polarStep m p) 0 = p 0 * Real.sin (p 1) := by
      simp [Fin.tail, polarStep]
    have htail_succ : ∀ j : Fin (m + 2),
        0 < j.val → Fin.tail (polarStep m p) j = p j.succ := by
      intro j hj
      have hj0 : j ≠ 0 := by intro h; subst h; simp at hj
      obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj0
      simp [Fin.tail, polarStep]
    have h1val : (1 : Fin (m + 1 + 2)).val = 1 := fin_one_val (m + 1)
    have hprod :
        ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1 + 2) => 0 < j.val ∧ j.val < m + 2),
          (Real.sin (p j)) ^ (m + 2 - j.val) =
        (Real.sin (p 1)) ^ (m + 1) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => 0 < j.val ∧ j.val < m + 1),
            (Real.sin (Fin.tail (polarStep m p) j)) ^ (m + 1 - j.val) := by
      have hmem1 : (1 : Fin (m + 1 + 2)) ∈
          Finset.univ.filter (fun j : Fin (m + 1 + 2) => 0 < j.val ∧ j.val < m + 2) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1val]
        omega
      rw [← Finset.mul_prod_erase _ _ hmem1]
      congr 1
      refine Finset.prod_bij (fun (a : Fin (m + 1 + 2)) ha =>
          (⟨a.val - 1, by omega⟩ : Fin (m + 2))) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        have ha1 : a.val ≠ 1 := by
          intro h; apply ha.1; ext; rw [h1val]; exact h
        omega
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
        have hv := congrArg Fin.val heq
        dsimp at hv
        ext; omega
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨b.succ, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_, ?_⟩
          · intro h
            have hv := congrArg Fin.val h
            rw [Fin.val_succ, h1val] at hv
            omega
          · simp [Fin.val_succ]
          · simp only [Fin.val_succ]; omega
        · ext; simp
      · intro a ha
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have ha1 : a.val ≠ 1 := by
          intro h; apply ha.1; ext; rw [h1val]; exact h
        have hpos : 0 < (⟨a.val - 1, by omega⟩ : Fin (m + 2)).val := by dsimp; omega
        rw [htail_succ _ hpos]
        have harg : a = (⟨a.val - 1, by omega⟩ : Fin (m + 2)).succ := by ext; simp; omega
        rw [← harg]
        congr 1; dsimp; omega
    rw [htail0, hprod]
    ring

/-- **Local volume factor of hyperspherical coordinates.** For a natural number $m$, let
$n=m+2\ge2$ and $p=(r,\theta_1,\ldots,\theta_{n-1})$. Suppose $r>0$,
$0<\theta_j<\pi$ for $1\le j\le n-2$, and $0<\theta_{n-1}<2\pi$.
For the hyperspherical coordinate map $\Phi$, the absolute determinant of its coordinate
Jacobian, with variables ordered as $(r,\theta_1,\ldots,\theta_{n-1})$, is
$|\det D\Phi(p)|=r^{n-1}\prod_{j=1}^{n-2}(\sin\theta_j)^{n-1-j}$.
An empty product is one.

The hypothesis `_h_last` on the last angle $\theta_{n-1} \in (0, 2\pi)$ is retained to match the
open parameter domain of the hyperspherical coordinate chart, and is unused in the proof because
the determinant depends on $\theta_{n-1}$ only through
$\cos^2 \theta_{n-1} + \sin^2 \theta_{n-1} = 1$.

The determinant computation and its sign/absolute-value identity are **derived here**.

Source: [J. Kinnunen, *Partial Differential Equations*
(Chapter 7, items 38–39, pp. 196–197)][kinnunen2025pde] (which gives the factor as the
change-of-variables integrand without computing the determinant; not read; unverified). -/
public theorem abs_det_jacobianMatrix_hypersphericalMap
    (m : ℕ) (p : Fin (m + 2) → ℝ) (hr : 0 < p 0)
    (h_angles : ∀ j : Fin (m + 2), 0 < j.val → j.val < m + 1 →
      0 < p j ∧ p j < Real.pi)
    (_h_last : 0 < p (Fin.last (m + 1)) ∧ p (Fin.last (m + 1)) < 2 * Real.pi) :
    |LinearMap.det (Matrix.toLin' (MetaMathlibExt.jacobianMatrix
      (fun q => EuclideanSpace.equiv (Fin (m + 2)) ℝ (hypersphericalMap m q)) p))| =
      (p 0) ^ (m + 1) * ∏ j ∈ Finset.univ.filter
        (fun j : Fin (m + 2) => 0 < j.val ∧ j.val < m + 1),
          (Real.sin (p j)) ^ (m + 1 - j.val) := by
  have heq : (fun q => EuclideanSpace.equiv (Fin (m + 2)) ℝ (hypersphericalMap m q)) =
      coordMap m := rfl
  rw [heq, LinearMap.det_toLin', det_jacobianMatrix_coordMap]
  apply abs_of_nonneg
  apply mul_nonneg (pow_nonneg hr.le _)
  apply Finset.prod_nonneg
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact pow_nonneg (Real.sin_pos_of_pos_of_lt_pi (h_angles j hj.1 hj.2).1
    (h_angles j hj.1 hj.2).2).le _

end MathlibExt.Analysis.Calculus.HypersphericalCoordinates
