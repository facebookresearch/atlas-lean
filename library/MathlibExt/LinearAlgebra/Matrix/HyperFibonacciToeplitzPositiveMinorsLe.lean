/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.LinearAlgebra.Matrix.HyperFibonacciToeplitz
import MathlibExt.LinearAlgebra.Matrix.TotallyPositiveInitialMinors
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Positivity

/-!
# Bounded-order minors of hyper-Fibonacci Toeplitz matrices

A consecutive square block is a Toeplitz determinant at a shifted index. To pass from these
blocks to arbitrary minors without assuming a sign for the full determinant, we use rectangular
strips. A strip with positive consecutive minors can be completed to a square by appending
columns of sufficiently high powers. The square initial-minor criterion then handles arbitrary
rows of each strip; applying the same argument to transposed strips handles arbitrary columns.
-/

noncomputable section

open Filter Matrix
open scoped Topology

namespace MetaMathlibExt

private abbrev block (A : ℕ → ℕ → ℝ) (k i j : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  of fun x y => A (i + x) (j + y)

private def SolidPos (A : ℕ → ℕ → ℝ) (h w : ℕ) : Prop :=
  ∀ k i j, i + k ≤ h → j + k ≤ w → 0 < (block A k i j).det

private def appendPower (A : ℕ → ℕ → ℝ) (w s i j : ℕ) : ℝ :=
  if j = w then ((i + 1 : ℕ) : ℝ) ^ s else A i j

-- Normalize a new block's last column by its bottom entry. The column tends to the last
-- coordinate vector, so the limiting determinant is the old upper-left minor.
private lemma boundary_pos (A : ℕ → ℕ → ℝ) (i j k : ℕ) (ha : 0 < (block A k i j).det) :
    ∀ᶠ s : ℕ in atTop, 0 < (block (appendPower A (j + k) s) (k + 1) i j).det := by
  let d : ℝ := (i + k + 1 : ℕ)
  have hd : 0 < d := by dsimp [d]; positivity
  let M (s : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := of fun x y =>
    if y = Fin.last k then (((i + x.val + 1 : ℕ) : ℝ) / d) ^ s else A (i + x) (j + y)
  let L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := of fun x y =>
    if y = Fin.last k then (if x = Fin.last k then 1 else 0) else A (i + x) (j + y)
  have hlim : Tendsto M atTop (𝓝 L) := by
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_pi_nhds.mpr
    intro y
    by_cases hy : y = Fin.last k
    · subst y
      by_cases hx : x = Fin.last k
      · subst x
        simp only [M, L, of_apply, ite_true, Fin.val_last]
        change Tendsto (fun s : ℕ => (d / d) ^ s) atTop (𝓝 1)
        simp [hd.ne']
      · have hx' : x.val < k := by
          have hn : x.val ≠ k := fun e => hx (Fin.ext e)
          omega
        have hr : |((i + x.val + 1 : ℕ) : ℝ) / d| < 1 := by
          rw [abs_of_nonneg (div_nonneg (by positivity) hd.le), div_lt_one hd]
          dsimp only [d]
          exact_mod_cast (show i + x.val + 1 < i + k + 1 by omega)
        simpa only [M, L, of_apply, ite_true, ite_eq_right hx] using
          tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr
    · simpa only [M, L, of_apply, ite_eq_right hy] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => A (i + x) (j + y)) atTop _)
  have hL : 0 < L.det := by
    rw [det_succ_column _ (Fin.last k), Finset.sum_eq_single (Fin.last k)]
    · have e : L.submatrix Fin.castSucc Fin.castSucc = block A k i j := by
        ext x y
        simp [L, block, Fin.castSucc_ne_last]
      rw [Fin.succAbove_last, e]
      simpa [L, pow_add, ← mul_pow] using ha
    · intro x _ hx
      simp [L, hx]
    · simp
  filter_upwards [(continuous_id.matrix_det.continuousAt.tendsto.comp hlim).eventually_const_lt hL]
    with s hs
  let c (y : Fin (k + 1)) : ℝ := if y = Fin.last k then d ^ s else 1
  have he : block (appendPower A (j + k) s) (k + 1) i j = of fun x y => c y * M s x y := by
    ext x y
    by_cases hy : y = Fin.last k
    · subst y
      simp only [block, appendPower, of_apply, Fin.val_last, ite_true, c, M]
      rw [div_pow, mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')]
    · have hne : y.val ≠ k := fun e => hy (Fin.ext e)
      simp [block, appendPower, c, M, hy, hne]
  rw [he, det_mul_row]
  exact mul_pos (Finset.prod_pos fun y _ => by dsimp [c]; split <;> positivity) hs

private lemma extend_solid {A : ℕ → ℕ → ℝ} {h w : ℕ} (ha : SolidPos A h w) :
    ∃ B, (∀ i j, j < w → B i j = A i j) ∧ SolidPos B h (w + 1) := by
  have eventual (k i j : ℕ) (hi : i + k ≤ h) (hj : j + k ≤ w + 1) :
      ∀ᶠ s : ℕ in atTop, 0 < (block (appendPower A w s) k i j).det := by
    cases k with
    | zero => simp [det_fin_zero]
    | succ k =>
      by_cases he : j + k = w
      · subst w
        exact boundary_pos A i j k (ha k i j (by omega) le_rfl)
      · apply Eventually.of_forall
        intro s
        have e : block (appendPower A w s) (k + 1) i j = block A (k + 1) i j := by
          ext x y
          have hy := y.isLt
          simp [block, appendPower, show j + y.val ≠ w by omega]
        rw [e]
        exact ha _ _ _ hi (by omega)
  have all : ∀ᶠ s : ℕ in atTop, ∀ (k i : Fin (h + 1)) (j : Fin (w + 2)),
      i.val + k.val ≤ h → j.val + k.val ≤ w + 1 →
      0 < (block (appendPower A w s) k i j).det := by
    refine Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr fun i =>
      Filter.eventually_all.mpr fun j => ?_
    by_cases hi : i.val + k.val ≤ h
    · by_cases hj : j.val + k.val ≤ w + 1
      · exact (eventual k i j hi hj).mono fun _ hp _ _ => hp
      · exact Eventually.of_forall fun _ _ hj' => (hj hj').elim
    · exact Eventually.of_forall fun _ hi' => (hi hi').elim
  obtain ⟨s, hs⟩ := all.exists
  exact ⟨appendPower A w s, fun i j hj => ite_eq_right hj.ne, fun k i j hi hj =>
    hs ⟨k, by omega⟩ ⟨i, by omega⟩ ⟨j, by omega⟩ hi hj⟩

-- Complete the strip on the right before applying the square criterion. Only the original
-- columns are used by the minor in the conclusion.
private lemma strip_det_pos {A : ℕ → ℕ → ℝ} {h k : ℕ} (hk : k ≤ h) (ha : SolidPos A h k)
    (I : Fin k → Fin h) (hI : StrictMono I) : 0 < (of fun x y : Fin k => A (I x) y).det := by
  have pad (d : ℕ) : ∃ B, (∀ i j, j < k → B i j = A i j) ∧ SolidPos B h (k + d) := by
    induction d with
    | zero => exact ⟨A, fun _ _ _ => rfl, ha⟩
    | succ d ih =>
      obtain ⟨B, he, hb⟩ := ih
      obtain ⟨C, hf, hc⟩ := extend_solid hb
      exact ⟨C, fun i j hj => (hf i j (by omega)).trans (he i j hj), hc⟩
  obtain ⟨B, he, hb⟩ := pad (h - k)
  rw [Nat.add_sub_of_le hk] at hb
  let C : Matrix (Fin h) (Fin h) ℝ := of fun x y => B x y
  have ht : Matrix.HasPositiveMinors C := (hasPositiveMinors_iff_initial_minors_pos C).2
    fun m i j hi hj _ => hb m i j hi hj
  let J (y : Fin k) : Fin h := y.castLE hk
  have hp := ht k I J hI (fun _ _ h => h)
  have e : C.submatrix I J = of fun x y : Fin k => A (I x) y := by
    ext x y
    exact he _ _ y.isLt
  rwa [e] at hp

private lemma bounded_det_pos {A : ℕ → ℕ → ℝ} {h k : ℕ} (hk : k ≤ h)
    (hc : ∀ m i j, m ≤ k → i + m ≤ h → j + m ≤ h → 0 < (block A m i j).det)
    (I J : Fin k → Fin h) (hI : StrictMono I) (hJ : StrictMono J) :
    0 < (of fun x y : Fin k => A (I x) (J y)).det := by
  let row (q : ℕ) : ℕ := if hq : q < k then (I ⟨q, hq⟩).val else 0
  let B (u v : ℕ) := A (row v) u
  have hb : SolidPos B h k := by
    intro m i j hi hj
    let S (u v : ℕ) := A u (i + v)
    have hs : SolidPos S h m := by
      intro l u v hu hv
      simpa only [block, S, Nat.add_assoc] using hc l u (i + v) (by omega) hu (by omega)
    let R (x : Fin m) : Fin h := I ⟨j + x, by have := x.isLt; omega⟩
    have hr : StrictMono R := fun _ _ hxy => hI (Fin.mk_lt_mk.2 (Nat.add_lt_add_left hxy j))
    have e : (block B m i j)ᵀ = of fun x y : Fin m => S (R x) y := by
      ext x y
      have hx : j + x.val < k := by have := x.isLt; omega
      simp [B, row, block, R, S, hx]
    rw [← det_transpose, e]
    exact strip_det_pos (by omega) hs R hr
  have e : (of fun x y : Fin k => A (I x) (J y))ᵀ = of fun x y : Fin k => B (J x) y := by
    ext x y
    simp [B, row]
  rw [← det_transpose, e]
  exact strip_det_pos hk hb J hJ

/-- **Eventually positive bounded-order minors of hyper-Fibonacci Toeplitz matrices.** Let
$p, a, b$ be integers with $p \ge 1$, $a \ge 0$ and $b > 0$, let $W^{(r)}_{p,n}$ denote the
generalized hyper-Fibonacci numbers, and let $r \ge 1$ be a natural number. For a natural number
$n$ let $T_n$ be the real $(r+2) \times (r+2)$ Toeplitz matrix with entry $W^{(r)}_{p,n+i-j}$ in
row $i$ and column $j$ ($0 \le i, j \le r+1$). Then there is a natural number $N$ such that for
every $n \ge N$, every natural number $k \le r + 1$ and all strictly increasing maps
$\rho, \gamma : \{0, \dots, k-1\} \to \{0, \dots, r+1\}$, the $k \times k$ submatrix
$((T_n)_{\rho(u), \gamma(v)})_{0 \le u, v < k}$ has positive determinant; that is, every minor
of $T_n$ of order at most $r + 1$ is positive.

Source: Abdelhak Taane, Ihab-Eddine Djellas and Mohammed Mekkaoui, *Total Positivity of
Toeplitz Matrices Involving Generalized Hyper-Fibonacci Numbers*, Journal of Integer
Sequences 29 (2026), Article 26.2.5, Corollary 13 (`jis-2026-26.2.5-cor-13`).
(not read; unverified) -/
public theorem generalizedHyperFibonacci_toeplitz_positiveMinors_le_viaStrip (p a b : ℤ)
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 < b) (r : ℕ) (hr : 1 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ r + 1, ∀ (rows cols : Fin k → Fin (r + 2)),
      StrictMono rows → StrictMono cols →
        0 < ((Matrix.of fun i j : Fin (r + 2) =>
          (generalizedHyperFibonacci p a b r (n + i - j) : ℝ)).submatrix rows cols).det := by
  classical
  choose T hT using fun d : Fin (r + 1) =>
    generalizedHyperFibonacci_toeplitz_det_eventually_pos_of_le p a b hp ha hb r (d.val + 1)
      hr (by omega) (by have := d.isLt; omega)
  refine ⟨Finset.univ.sup T + (r + 2), fun n hn k hk rows cols hrows hcols => ?_⟩
  let A (i j : ℕ) : ℝ := generalizedHyperFibonacci p a b r (n + i - j)
  apply bounded_det_pos (A := A) (by omega) _ rows cols hrows hcols
  intro m i j hm hi hj
  cases m with
  | zero => simp [det_fin_zero]
  | succ d =>
    let t : Fin (r + 1) := ⟨d, by omega⟩
    have hle : T t ≤ Finset.univ.sup T := Finset.le_sup (Finset.mem_univ t)
    let D : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := of fun x y =>
      generalizedHyperFibonacci p a b r (n + i - j + x - y)
    have hd : 0 < D.det := hT t (n + i - j) (by omega)
    have e : block A (d + 1) i j = D.map (Int.castRingHom ℝ) := by
      ext x y
      change (generalizedHyperFibonacci p a b r (n + (i + x.val) - (j + y.val)) : ℝ) =
        (generalizedHyperFibonacci p a b r (n + i - j + x.val - y.val) : ℝ)
      rw [show n + (i + x.val) - (j + y.val) = n + i - j + x.val - y.val by omega]
    have hcast : (D.det : ℝ) = (D.map (Int.castRingHom ℝ)).det := (Int.castRingHom ℝ).map_det D
    rw [e, ← hcast]
    exact_mod_cast hd

end MetaMathlibExt
