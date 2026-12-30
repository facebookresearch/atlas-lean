/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Chebyshev Hermite–Fejér interpolation

An exact second moment controls, uniformly in the evaluation point, the total cardinal weight
of distant interpolation nodes. No regularity beyond continuity on the interval is required.
-/

public noncomputable section
namespace Polynomial.Chebyshev
open Real Finset Filter

/-- **Chebyshev Hermite–Fejér interpolant.** For $n\ge1$ put $r_k=\cos((2k+1)\pi/(2n))$,
$0\le k<n$. The interpolant is $\sum_k f(r_k)(1-r_kX)Q_k^2/n^2$, where
$Q_k=T_n/(X-r_k)$ is a polynomial. At $n=0$ take the empty sum to be zero.

Source: S. Xiang and G. He, *The fast implementation of higher order Hermite–Fejér interpolation*,
SIAM Journal on Scientific Computing 37 (2015), A1727–A1751,
[DOI](https://doi.org/10.1137/140971488), read in
[arXiv:1406.1083v1](https://arxiv.org/pdf/1406.1083v1), (1.3), p. 1, and §1.1, (1.4)–(1.5),
p. 2, for the nodes, interpolation conditions and fundamental polynomials. -/
@[expose] def hermiteFejer (n : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  ∑ k ∈ range n, let r := cos ((2 * k + 1) * π / (2 * n)); Polynomial.C (f r) *
    (Polynomial.C (1 / (n : ℝ) ^ 2) * (1 - Polynomial.C r * X) *
      ((T ℝ n) /ₘ (X - Polynomial.C r)) ^ 2)

namespace HermiteFejer
private abbrev IccOne := Set.Icc (-1 : ℝ) 1
private def angle (n k : ℕ) := (2 * k + 1) * π / (2 * n)
private def node (n k : ℕ) := cos (angle n k)
private def Q (n k : ℕ) := T ℝ n /ₘ (X - Polynomial.C (node n k))
private def h (n k : ℕ) :=
  Polynomial.C (1 / (n : ℝ) ^ 2) * (1 - Polynomial.C (node n k) * X) * Q n k ^ 2
private lemma node_mem (n k : ℕ) : node n k ∈ IccOne := cos_mem_Icc _
private lemma inj (n : ℕ) : Set.InjOn (node n) (range n) :=
  (range n).nodup_map_iff_injOn.mp (roots_T_real_nodup n)
private lemma root {n k : ℕ} (hk : k < n) : (T ℝ n).eval (node n k) = 0 := by
  apply isRoot_of_mem_roots; rw [roots_T_real]; exact mem_image.mpr ⟨k, mem_range.mpr hk, rfl⟩
private lemma fact {n k : ℕ} (hk : k < n) : (X - Polynomial.C (node n k)) * Q n k = T ℝ n :=
  mul_divByMonic_eq_iff_isRoot.mpr (root hk)
private lemma derivs {n k : ℕ} (hk : k < n) : let r := node n k
    (1 - r ^ 2) * ((T ℝ n).derivative.eval r) ^ 2 = (n : ℝ) ^ 2 ∧
    (1 - r ^ 2) * (T ℝ n).derivative.derivative.eval r = r * (T ℝ n).derivative.eval r := by
  let r := node n k; let θ := angle n k
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have ang : n * θ = k * π + π / 2 := by dsimp [θ, angle]; field_simp
  have cv : cos (n * θ) = 0 := by rw [ang, cos_add_pi_div_two, sin_nat_mul_pi, neg_zero]
  have sv : sin (n * θ) ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq (n * θ)]
  have uv := U_real_cos θ ((n : ℤ) - 1); push_cast at uv
  have d : (T ℝ n).derivative.eval r * sin θ = n * sin (n * θ) := by
    rw [T_derivative_eq_U]; simp only [eval_mul, Int.cast_natCast, eval_natCast]
    dsimp only [r, node]
    change ((n : ℝ) * _) * sin θ = _; rw [mul_assoc, uv]; congr 2; ring
  constructor
  · change (1 - cos θ ^ 2) * _ = _
    rw [show 1 - cos θ ^ 2 = sin θ ^ 2 by linarith [sin_sq_add_cos_sq θ]]
    have e := congrArg (fun u : ℝ ↦ u ^ 2) d
    change (_ * _) ^ 2 = (_ * _) ^ 2 at e; rw [mul_pow, mul_pow, sv, mul_one] at e
    exact (mul_comm ..).trans e
  · have e := congrArg (eval r)
      (one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) (n : ℤ))
    simpa only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, root hk, mul_zero, sub_zero,
      Function.iterate_succ_apply', Function.iterate_zero_apply, r] using e

private lemma h_nodes {n i j : ℕ} (hi : i < n) (hj : j < n) :
    (h n i).eval (node n j) = (if i = j then 1 else 0) ∧
      (h n i).derivative.eval (node n j) = 0 := by
  let r := node n i; let q := Q n i; let t := node n j
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have fac := fact hi
  have e : (T ℝ n).derivative = q + (X - Polynomial.C r) * q.derivative := by
    rw [← fac, derivative_mul]; simp [q, r]
  have v : (T ℝ n).derivative.eval r = q.eval r := by rw [e]; simp
  have v2 : (T ℝ n).derivative.derivative.eval r = 2 * q.derivative.eval r := by
    rw [e, derivative_add, derivative_mul]; simp; ring
  by_cases ij : i = j
  · subst j; have ⟨en, ode⟩ := derivs hi
    change (1 - r ^ 2) * _ = _ at en; change (1 - r ^ 2) * _ = _ at ode
    rw [v] at en; rw [v, v2] at ode
    simp only [h, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
      derivative_one, derivative_X, mul_one, zero_sub, derivative_pow,
      eval_mul, eval_C, eval_sub, eval_one, eval_X, eval_pow, eval_add, eval_neg, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, ite_true]
    change 1 / (n : ℝ) ^ 2 * (1 - r * r) * q.eval r ^ 2 = 1 ∧ _
    constructor
    · field_simp; linarith only [en]
    · change 1 / (n : ℝ) ^ 2 * -r * q.eval r ^ 2 +
        1 / (n : ℝ) ^ 2 * (1 - r * r) * (2 * q.eval r * q.derivative.eval r) = 0
      field_simp; linear_combination (q.eval r) * ode
  · have ne : t ≠ r := (inj n).ne (mem_range.mpr hj) (mem_range.mpr hi) (Ne.symm ij)
    have hq : q.eval t = 0 := by
      have e := congrArg (eval t) fac; rw [eval_mul, eval_sub, eval_X, eval_C, root hj] at e
      exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)
    simp only [h, ite_eq_right ij, derivative_mul, derivative_pow, eval_add, eval_mul, eval_pow]
    change (Q n i).eval (node n j) = 0 at hq
    simp [hq]

private lemma hdeg {n : ℕ} (hn : 0 < n) (k : ℕ) : (h n k).natDegree < 2 * n := by
  have qd : (Q n k).natDegree = n - 1 := by
    simp [Q, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_T]
  have d : (1 - Polynomial.C (node n k) * X : ℝ[X]).natDegree ≤ 1 := natDegree_sub_le .. |>.trans
    (max_le (by simp) (by simpa using (natDegree_C_mul_le (node n k) (X : ℝ[X]))))
  have h1 := natDegree_mul_le
    (p := Polynomial.C (1 / (n : ℝ) ^ 2)) (q := 1 - Polynomial.C (node n k) * X)
  have h2 := natDegree_mul_le
    (p := Polynomial.C (1 / (n : ℝ) ^ 2) * (1 - Polynomial.C (node n k) * X)) (q := Q n k ^ 2)
  rw [natDegree_C, zero_add] at h1; rw [natDegree_pow, qd] at h2
  dsimp only [h]; omega

private lemma unique {n : ℕ} {p q : ℝ[X]} (pd : p.natDegree < 2 * n) (qd : q.natDegree < 2 * n)
    (v : ∀ k < n, p.eval (node n k) = q.eval (node n k))
    (d : ∀ k < n, p.derivative.eval (node n k) = q.derivative.eval (node n k)) : p = q := by
  classical
  let z := p - q; by_contra nz; have zn : z ≠ 0 := sub_ne_zero.mpr nz
  let s := (range n).image (node n)
  have sc : s.card = n := by rw [card_image_of_injOn (inj n), card_range]
  have count (x) (hx : x ∈ s) : 2 ≤ z.roots.count x := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    rw [count_roots]; apply (one_lt_rootMultiplicity_iff_isRoot zn).mpr
    exact ⟨by simp [z, IsRoot.def, v k (mem_range.mp hk)],
      by simp [z, IsRoot.def, d k (mem_range.mp hk)]⟩
  have sub : s ⊆ z.roots.toFinset := fun x hx ↦
    Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by have := count x hx; omega))
  have c : (∑ _x ∈ s, (2 : ℕ)) ≤ ∑ x ∈ s, z.roots.count x := sum_le_sum count
  have cc : (∑ x ∈ s, z.roots.count x) ≤ z.roots.card := by
    rw [← Multiset.toFinset_sum_count_eq]; exact sum_le_sum_of_subset_of_nonneg sub (by simp)
  simp only [sum_const, sc, nsmul_eq_mul] at c
  have zd := (natDegree_sub_le p q).trans_lt (max_lt pd qd); change z.natDegree < 2 * n at zd
  change n * 2 ≤ _ at c
  have := z.card_roots'; omega

private lemma interpolate {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) :
    (hermiteFejer n f).natDegree < 2 * n ∧ ∀ j < n,
      (hermiteFejer n f).eval (node n j) = f (node n j) ∧
      (hermiteFejer n f).derivative.eval (node n j) = 0 := by
  classical
  change (∑ k ∈ range n, Polynomial.C (f (node n k)) * h n k).natDegree < 2 * n ∧ _
  constructor
  · apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := 2 * n - 1) ?_) (by omega)
    intro k _; exact (natDegree_C_mul_le _ (h n k)).trans (by have := hdeg hn k; omega)
  · intro j hj
    change (∑ k ∈ range n, Polynomial.C (f (node n k)) * h n k).eval _ = _ ∧ _
    have h' (k) (hk : k ∈ range n) := h_nodes (mem_range.mp hk) hj
    constructor
    · rw [eval_finsetSum]
      apply Eq.trans (sum_congr rfl (fun k hk ↦ by rw [eval_mul, eval_C, (h' k hk).1]))
      simp [mul_ite, mem_range.mpr hj]
    · change (derivative (∑ k ∈ range n, Polynomial.C (f (node n k)) * h n k)).eval _ = _
      rw [derivative_sum, eval_finsetSum]; apply sum_eq_zero; intro k hk
      rw [derivative_C_mul, eval_mul, eval_C, (h' k hk).2, mul_zero]

private lemma partition {n : ℕ} (hn : 0 < n) (x : ℝ) : ∑ k ∈ range n, (h n k).eval x = 1 := by
  have ⟨pd, v⟩ := interpolate hn (fun _ ↦ 1)
  have e : hermiteFejer n (fun _ ↦ 1) = 1 := unique pd (by simp; omega)
    (fun k hk ↦ by simpa using (v k hk).1) (fun k hk ↦ by simpa using (v k hk).2)
  have eq := congrArg (eval x) e; simpa [hermiteFejer, eval_finsetSum, h, Q, node, angle] using eq

private lemma hnonneg {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ IccOne) (k : ℕ) :
    0 ≤ (h n k).eval x := by
  have r := node_mem n k; have bd : node n k * x ≤ 1 := by
    apply le_trans (le_abs_self _); rw [abs_mul]
    simpa using mul_le_mul (abs_le.mpr r) (abs_le.mpr hx) (abs_nonneg x) zero_le_one
  simp only [h, eval_mul, eval_C, eval_sub, eval_one, eval_X, eval_pow]
  exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr bd)) (sq_nonneg _)

private lemma moment {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ∑ k ∈ range n, (x - node n k) ^ 2 * (h n k).eval x = (T ℝ n).eval x ^ 2 / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have symm : ∑ k ∈ range n, node n k = 0 := by
    have e (k : ℕ) (hk : k ∈ range n) : node n (n - 1 - k) = -node n k := by
      have lt := mem_range.mp hk
      have ang : angle n (n - 1 - k) = π - angle n k := by
        simp only [angle]; rw [Nat.cast_sub (by omega : k ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast; field_simp; ring
      simp only [node, ang, Real.cos_pi_sub]
    have v := sum_range_reflect (node n) n; rw [sum_congr rfl e, sum_neg_distrib] at v; linarith
  have term (k) (hk : k ∈ range n) : (x - node n k) ^ 2 * (h n k).eval x =
      (1 - node n k * x) * ((T ℝ n).eval x ^ 2 / (n : ℝ) ^ 2) := by
    have v := congrArg (eval x) (fact (mem_range.mp hk))
    rw [eval_mul, eval_sub, eval_X, eval_C] at v
    simp only [h, eval_mul, eval_C, eval_sub, eval_one, eval_X, eval_pow]; rw [← v]; ring
  rw [sum_congr rfl term, ← sum_mul, sum_sub_distrib, ← sum_mul, symm]; simp; field_simp

private lemma eval_H (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (hermiteFejer n f).eval x = ∑ k ∈ range n, f (node n k) * (h n k).eval x := by
  change (∑ k ∈ range n, Polynomial.C (f (node n k)) * h n k).eval x = _
  simp [eval_finsetSum]

private lemma uniform {f : ℝ → ℝ} (hf : ContinuousOn f IccOne) :
    TendstoUniformlyOn (fun n x ↦ (hermiteFejer n f).eval x) f atTop IccOne := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε he
  have half : 0 < ε / 2 := by positivity
  obtain ⟨δ, hδ, near⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / 2) half
  obtain ⟨y, hy, maxy⟩ := isCompact_Icc.exists_isMaxOn
    (show IccOne.Nonempty from ⟨0, by constructor <;> norm_num⟩) hf.abs
  let M := |f y|; let B := 2 * M / δ ^ 2; have bp : 0 ≤ B := by dsimp [B, M]; positivity
  have bd (x : ℝ) (hx : x ∈ IccOne) : |f x| ≤ M := maxy hx
  obtain ⟨N, hN⟩ := exists_nat_gt (B / (ε / 2))
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  have pos : 0 < n := by omega
  have nr : 0 < (n : ℝ) := by exact_mod_cast pos
  have small : B / n < ε / 2 := by
    apply (div_lt_iff₀ nr).mpr; have t := (div_lt_iff₀ half).mp hN
    have le : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
    nlinarith only [t, mul_le_mul_of_nonneg_left le half.le]
  intro x hx; let r := node n; let u := fun k ↦ (h n k).eval x
  have part : ∑ k ∈ range n, u k = 1 := partition pos x
  have mom : ∑ k ∈ range n, (x - r k) ^ 2 * u k = (T ℝ n).eval x ^ 2 / n := moment pos x
  have un (k) : 0 ≤ u k := hnonneg pos hx k
  have control (k : ℕ) : |f x - f (r k)| ≤ ε / 2 + B * (x - r k) ^ 2 := by
    have rk : r k ∈ IccOne := node_mem ..
    by_cases close : |x - r k| < δ
    · exact (show |f x - f (r k)| < ε / 2 from near x hx _ rk close).le.trans
        (le_add_of_nonneg_right (mul_nonneg bp (sq_nonneg _)))
    · have d2 : δ ^ 2 ≤ (x - r k) ^ 2 := by simpa only [sq_abs] using
          (sq_le_sq₀ hδ.le (abs_nonneg _)).mpr (le_of_not_gt close)
      have c : B * δ ^ 2 = 2 * M := by dsimp [B]; field_simp
      have t := (abs_sub (f x) (f (r k))).trans (add_le_add (bd _ hx) (bd _ rk))
      linarith only [t, mul_le_mul_of_nonneg_left d2 bp, c, half]
  have diff : f x - (hermiteFejer n f).eval x = ∑ k ∈ range n, (f x - f (r k)) * u k := by
    rw [eval_H]
    simp_rw [sub_mul]; rw [sum_sub_distrib, ← mul_sum, part, mul_one]
  rw [Real.dist_eq, diff]; apply lt_of_le_of_lt (abs_sum_le_sum_abs ..)
  calc
    _ ≤ ∑ k ∈ range n, (ε / 2 + B * (x - r k) ^ 2) * u k := by
      apply sum_le_sum; intro k _; rw [abs_mul, abs_of_nonneg (un k)]
      exact mul_le_mul_of_nonneg_right (control k) (un k)
    _ = ε / 2 + B * ((T ℝ n).eval x ^ 2 / n) := by
      simp_rw [add_mul, mul_assoc]; rw [sum_add_distrib, ← mul_sum, ← mul_sum, part, mom, mul_one]
    _ < ε := by
      have t := abs_eval_T_real_le_one n (abs_le.mpr hx)
      have s : (T ℝ n).eval x ^ 2 ≤ 1 := by
        simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr t
      have l := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right s nr.le) bp
      rw [mul_one_div] at l; linarith

end HermiteFejer
open HermiteFejer in
/-- **Chebyshev Hermite–Fejér interpolation conditions.** At the $n\ge1$ nodes
$r_k=\cos((2k+1)\pi/(2n))$, $0\le k<n$, the interpolant is the unique polynomial of degree at
most $2n-1$ taking the prescribed values $f(r_k)$ and having derivative zero at every node.

Source: S. Xiang and G. He, *The fast implementation of higher order Hermite–Fejér interpolation*,
SIAM Journal on Scientific Computing 37 (2015), A1727–A1751,
[DOI](https://doi.org/10.1137/140971488), read in
[arXiv:1406.1083v1](https://arxiv.org/pdf/1406.1083v1), (1.3), p. 1, and §1.1, (1.4)–(1.5),
p. 2, with the classical result attributed to Fejér [14]. -/
theorem eq_hermiteFejer_iff (n : ℕ) (hn : 0 < n) (f : ℝ → ℝ) (p : ℝ[X]) :
    p = hermiteFejer n f ↔ p.natDegree < 2 * n ∧ ∀ k < n,
      let r := cos ((2 * k + 1) * π / (2 * n)); p.eval r = f r ∧ p.derivative.eval r = 0 := by
  have ⟨pd, ip⟩ := interpolate hn f
  constructor
  · rintro rfl; exact ⟨pd, ip⟩
  · rintro ⟨qd, qp⟩; exact unique qd pd (fun k hk ↦ (qp k hk).1.trans (ip k hk).1.symm)
      (fun k hk ↦ (qp k hk).2.trans (ip k hk).2.symm)

open HermiteFejer in
/-- **Second moment of the Chebyshev Hermite–Fejér operator.** For $n\ge1$, applying the
interpolation operator at $x$ to the data $t\mapsto(x-t)^2$ gives $T_n(x)^2/n$.

Source: S. Xiang and G. He, *The fast implementation of higher order Hermite–Fejér interpolation*,
SIAM Journal on Scientific Computing 37 (2015), A1727–A1751,
[DOI](https://doi.org/10.1137/140971488), read in
[arXiv:1406.1083v1](https://arxiv.org/pdf/1406.1083v1), (1.3), p. 1, and (1.5), p. 2, for the
nodes and fundamental polynomials. The second-moment identity is proved here. -/
theorem hermiteFejer_secondMoment (n : ℕ) (hn : 0 < n) (x : ℝ) :
    (hermiteFejer n (fun t ↦ (x - t) ^ 2)).eval x = (T ℝ n).eval x ^ 2 / n := by
  rw [eval_H]; exact moment hn x

/-- **Uniform convergence of Chebyshev Hermite–Fejér interpolation.** For every real-valued
function $f$ continuous on $[-1,1]$, the polynomials of degree at most $2n-1$ interpolating
$f$ with zero derivatives at the first-kind Chebyshev nodes converge uniformly to $f$ on
$[-1,1]$ as $n\to\infty$.

Source: S. Xiang and G. He, *The fast implementation of higher order Hermite–Fejér interpolation*,
SIAM Journal on Scientific Computing 37 (2015), A1727–A1751,
[DOI](https://doi.org/10.1137/140971488), read in
[arXiv:1406.1083v1](https://arxiv.org/pdf/1406.1083v1), §1.1, (1.4), p. 2, attributed there to
Fejér [14] (1916). -/
theorem tendstoUniformlyOn_hermiteFejer {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) :
    TendstoUniformlyOn (fun n x ↦ (hermiteFejer n f).eval x) f atTop (Set.Icc (-1) 1) :=
  HermiteFejer.uniform hf

end Polynomial.Chebyshev
