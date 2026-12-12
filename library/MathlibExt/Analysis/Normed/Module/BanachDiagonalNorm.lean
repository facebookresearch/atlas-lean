/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Banach's diagonal norm theorem -/

public section
namespace ContinuousMultilinearMap
namespace DiagonalNorm
open Finset Function
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
private abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℝ
private abbrev unitTuple (m : Fin n → E) := ∀ i, ‖m i‖ = 1

private lemma bound (T : Form E n) {m : Fin n → E} (hm : unitTuple m) : |T m| ≤ ‖T‖ := by
  simpa [Real.norm_eq_abs, hm] using T.le_opNorm m

-- Among all unit tuples attaining the operator norm, maximize the norm of their sum.
private lemma maximizing [Nontrivial E] [FiniteDimensional ℝ E] (T : Form E n) :
    ∃ m : Fin n → E, unitTuple m ∧ |T m| = ‖T‖ ∧
      ∀ v, unitTuple v → |T v| = ‖T‖ → ‖∑ i, v i‖ ≤ ‖∑ i, m i‖ := by
  classical
  let S := {m : Fin n → E | unitTuple m}
  have compact : IsCompact S := by
    convert isCompact_univ_pi (fun _ : Fin n ↦ isCompact_sphere (0 : E) 1) using 1
    ext m; simp [S, unitTuple, Set.mem_pi]
  obtain ⟨e, en⟩ := exists_norm_eq E (show 0 ≤ (1 : ℝ) from zero_le_one)
  obtain ⟨z, hz, first⟩ := compact.exists_isMaxOn (show S.Nonempty from ⟨fun _ ↦ e, fun _ ↦ en⟩)
    T.cont.abs.continuousOn
  have maxeq : |T z| = ‖T‖ := by
    apply le_antisymm (bound T hz); apply T.opNorm_le_bound (abs_nonneg _); intro v
    by_cases van : ∃ i, v i = 0
    · obtain ⟨i, hi⟩ := van; rw [T.map_coord_zero i hi, norm_zero]; positivity
    · push Not at van
      let w (i : Fin n) := (‖v i‖⁻¹ : ℝ) • v i
      have hw : unitTuple w := fun i ↦ norm_smul_inv_norm (van i)
      have eq : (fun i ↦ ‖v i‖ • w i) = v :=
        funext fun i ↦ smul_inv_smul₀ (norm_ne_zero_iff.mpr (van i)) _
      have tv := T.map_smul_univ (fun i ↦ ‖v i‖) w; rw [eq] at tv
      have nonneg : 0 ≤ ∏ i, ‖v i‖ := prod_nonneg fun i _ ↦ norm_nonneg _
      rw [tv, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_nonneg nonneg, mul_comm]
      exact mul_le_mul_of_nonneg_right (isMaxOn_iff.mp first w hw) nonneg
  let A := S ∩ {m | |T m| = ‖T‖}
  have Ac : IsCompact A := compact.inter_right (isClosed_eq T.cont.abs continuous_const)
  have cont : Continuous (fun v : Fin n → E ↦ ‖∑ i, v i‖) :=
    (continuous_finsetSum univ fun i _ ↦ continuous_apply i).norm
  obtain ⟨m, hm, last⟩ := Ac.exists_isMaxOn ⟨z, hz, maxeq⟩ cont.continuousOn
  exact ⟨m, hm.1, hm.2, fun v hv e ↦ isMaxOn_iff.mp last v ⟨hv, e⟩⟩

-- An interior point of a chord cannot be at least as far from the origin as both ends.
private lemma endpoints (r u : E) (hu : ‖u‖ = 1) (t : ℝ) (ht : 0 ≤ t) (lt : t < 2)
    (hp : ‖r + (2 : ℝ) • u‖ ≤ ‖r + t • u‖) (hn : ‖r + (-2 : ℝ) • u‖ ≤ ‖r + t • u‖) : False := by
  have p := sq_le_sq' (by linarith [norm_nonneg (r + (2 : ℝ) • u), norm_nonneg (r + t • u)]) hp
  have n := sq_le_sq' (by linarith [norm_nonneg (r + (-2 : ℝ) • u), norm_nonneg (r + t • u)]) hn
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one, real_inner_smul_right,
    abs_of_nonneg ht] at p n
  norm_num at p n
  have prod := mul_pos (sub_pos.mpr lt) (show 0 < 2 + t by linarith)
  by_cases ip : 0 ≤ inner ℝ r u
  · nlinarith [mul_nonneg (sub_nonneg.mpr lt.le) ip]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 + t by linarith) (le_of_not_ge ip)]

private lemma merge (T : Form E n)
    (sym : ∀ (m : Fin n → E) (σ : Equiv.Perm (Fin n)), T (m ∘ σ) = T m)
    (m : Fin n → E) (hm : unitTuple m) (att : |T m| = ‖T‖)
    (best : ∀ v, unitTuple v → |T v| = ‖T‖ → ‖∑ i, v i‖ ≤ ‖∑ i, m i‖)
    (i j : Fin n) : m i = m j := by
  classical
  by_contra xy
  have ij : i ≠ j := fun e ↦ xy (congrArg m e)
  let x := m i
  let y := m j
  let pair (a b : E) := update (update m i a) j b
  let B (a b : E) := T (pair a b)
  have old : pair x y = m := by simp [pair, x, y]
  have bs (a b : E) : B a b = B b a := by
    have eq : pair b a ∘ Equiv.swap i j = pair a b := by
      ext k; by_cases hi : k = i <;> by_cases hj : k = j <;>
        simp_all [pair, Equiv.swap_apply_def]
    exact (congrArg T eq).symm.trans (sym _ _)
  have addR (a b c : E) : B a (b + c) = B a b + B a c := T.map_update_add _ _ _ _
  have subR (a b c : E) : B a (b - c) = B a b - B a c := T.map_update_sub _ _ _ _
  have scaleR (a b : E) (s : ℝ) : B a (s • b) = s * B a b := T.map_update_smul _ _ _ _
  have scale (s : ℝ) (a : E) : B (s • a) (s • a) = s ^ 2 * B a a := by
    rw [scaleR, bs (s • a), scaleR]; ring
  have pu {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : unitTuple (pair a b) := by
    intro k; by_cases hj : k = j <;> by_cases hi : k = i <;> simp_all [pair]
  have diagBound (v : E) : |B v v| ≤ ‖v‖ ^ 2 * ‖T‖ := by
    by_cases zero : v = 0
    · subst v; have z := T.map_coord_zero j (show pair (0 : E) 0 j = 0 by simp [pair]); simp [B, z]
    · let u := (‖v‖⁻¹ : ℝ) • v
      have un : ‖u‖ = 1 := norm_smul_inv_norm zero
      have e : ‖v‖ • u = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr zero) _
      have eq := scale ‖v‖ u; rw [e] at eq
      rw [eq, abs_mul, abs_of_nonneg (sq_nonneg _)]; gcongr; exact bound T (pu un un)
  -- Equality in the parallelogram bound forces the sum direction to maximize as well.
  have id : B (x + y) (x + y) - B (x - y) (x - y) = 4 * B x y := by
    rw [addR, subR, bs (x + y) x, bs (x + y) y, bs (x - y) x, bs (x - y) y, addR, addR,
      subR, subR, bs y x]; ring
  have parallelogram := parallelogram_law_with_norm ℝ x y
  have normx : ‖x‖ = 1 := hm i; have normy : ‖y‖ = 1 := hm j
  rw [normx, normy] at parallelogram
  have mx : |B x y| = ‖T‖ := by simpa [B, old] using att
  have up : |B (x + y) (x + y)| = ‖x + y‖ ^ 2 * ‖T‖ := by
    have triangle := abs_sub (B (x + y) (x + y)) (B (x - y) (x - y))
    rw [id, abs_mul, mx] at triangle; norm_num at triangle
    apply le_antisymm (diagBound _)
    nlinarith [diagBound (x - y), congrArg (· * ‖T‖) parallelogram]
  obtain ⟨u, un, dir, again⟩ : ∃ u : E, ‖u‖ = 1 ∧ ‖x + y‖ • u = x + y ∧ |B u u| = ‖T‖ := by
    by_cases opp : x + y = 0
    · have yneg : y = -x := eq_neg_of_add_eq_zero_left (add_comm y x ▸ opp)
      refine ⟨x, normx, by simp [opp], ?_⟩
      have e := scaleR x x (-1); simp only [neg_one_smul, neg_one_mul] at e
      simpa [yneg, e] using mx
    · let u := (‖x + y‖⁻¹ : ℝ) • (x + y)
      have d : ‖x + y‖ • u = x + y := smul_inv_smul₀ (norm_ne_zero_iff.mpr opp) _
      refine ⟨u, norm_smul_inv_norm opp, d, ?_⟩
      have e := scale ‖x + y‖ u; rw [d] at e
      rw [e, abs_mul, abs_of_nonneg (sq_nonneg _)] at up
      exact mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr opp)) up
  have negatt : |B (-u) (-u)| = ‖T‖ := by
    have eq := scale (-1) u; simpa using congrArg abs eq |>.trans (by simpa using again)
  -- The sum of the other coordinates stays fixed during the two-slot replacement.
  let r := ∑ k ∈ (univ \ {j}) \ {i}, m k
  have sumP (a b : E) : (∑ k, pair a b k) = r + (a + b) := by
    dsimp [pair]; rw [sum_update_of_mem (mem_univ j),
      sum_update_of_mem (show i ∈ univ \ {j} by simp [ij])]
    dsimp [r]; abel
  have init : (∑ k, m k) = r + ‖x + y‖ • u := (old ▸ sumP x y).trans (by rw [dir])
  have lt : ‖x + y‖ < 2 := by
    have tri := norm_add_le x y; rw [normx, normy] at tri
    apply lt_of_le_of_ne (by linarith)
    intro eq; apply xy; have h := (norm_add_eq_iff_real (x := x) (y := y)).mp (by linarith)
    simpa [normx, normy] using h
  apply endpoints r u un ‖x + y‖ (norm_nonneg _) lt
  · have h := best (pair u u) (pu un un) again
    simpa [sumP, init, two_smul] using h
  · have h := best (pair (-u) (-u)) (pu (by simpa using un) (by simpa using un)) negatt
    simpa [sumP, init, neg_smul, two_smul] using h

end DiagonalNorm

/-- **Banach's diagonal norm theorem for real symmetric multilinear forms.** Let $T$ be a
symmetric continuous real-valued multilinear form of positive order on a nonzero finite-dimensional
real inner-product space. There is a unit vector $x$ such that
$\lvert T(x,\ldots,x)\rvert=\lVert T\rVert$.

Source: S. Friedland, *Best rank one approximation of real symmetric tensors can be chosen
symmetric*, Front. Math. China 8 (2013), 19–40, [DOI](https://doi.org/10.1007/s11464-012-0262-x),
read in [arXiv:1110.5689v3](https://arxiv.org/pdf/1110.5689v3), §1, (1.1)–(1.2), p. 1;
Proposition 2, p. 3, for real symmetric matrices; Lemma 4, p. 5, for the spectral norm as the
absolute value of the best-approximation coefficient of a nonzero tensor; and Theorem 9, p. 7,
for dimension at least two and order at least three. On p. 2 Friedland also credits
Chen–He–Li–Zhang [1, Theorem 4.1] (not read) for the symmetric case. Dimension one and order one
are also proved here.

Source: S. Friedland and L.-H. Lim, *Nuclear norm of higher-order tensors*, Mathematics of
Computation 87 (2018), no. 311, 1255–1281, [DOI](https://doi.org/10.1090/mcom/3239), read in
[arXiv:1410.6072v2](https://arxiv.org/pdf/1410.6072v2), §5, (18), p. 8. They state the
spectral norm identity and attribute it to Banach [1] (1938, not read) and Friedland [7]. -/
theorem exists_unit_diagonal_eq_norm_of_symmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {n : ℕ} (hn : 0 < n)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℝ)
    (hs : ∀ (m : Fin n → E) (σ : Equiv.Perm (Fin n)), T (m ∘ σ) = T m) :
    ∃ x : E, ‖x‖ = 1 ∧ |T (fun _ ↦ x)| = ‖T‖ := by
  obtain ⟨m, hm, att, best⟩ := DiagonalNorm.maximizing T
  let i : Fin n := ⟨0, hn⟩
  refine ⟨m i, hm i, ?_⟩
  have eq : (fun _ : Fin n ↦ m i) = m := funext (DiagonalNorm.merge T hs m hm att best i)
  rwa [eq]

end ContinuousMultilinearMap
