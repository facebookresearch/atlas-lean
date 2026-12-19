/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.Convex.EllPosition.Pisier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# John's theorem: a Euclidean structure at distance `√n` from a norm

For a norm `N` on an `n`-dimensional real inner product space `E` (`n ≥ 2`) with a dual
function `H` that norms it, there is a linear isomorphism `S` with `N x ≤ ‖S x‖ ≤ √n N x`.
In dimension one, `DualGauges.exists_euclidean_of_finrank_eq_one` gives an `S` with
`‖S x‖ = N x`. That `N` vanishes only at `0` and is bounded below by a multiple of the norm
follows from the fields of `DualGauges` (`DualGauges.exists_pos_mul_norm_le_N`).

The proof is the maximal-determinant argument of John's theorem, as presented in K. Ball,
*An elementary introduction to modern convex geometry*, Flavors of Geometry, MSRI Publ. 31,
Cambridge University Press, 1997, Lecture 3 (not read; unverified): take a linear map `T₀` of
maximal determinant among those mapping the Euclidean unit ball into the unit ball of `N`. If
some `x` had `‖T₀⁻¹ x‖ > √n N x`, the map `T₀ (β + (α - β) v vᵀ)` with
`v = T₀⁻¹ x / ‖T₀⁻¹ x‖`, `α² = 1 + s`, `β² = 1 - s p`
(`p = q / (1 - q)`, `q = N x² / ‖T₀⁻¹ x‖² < 1 / n`) would still map the Euclidean ball into
the unit ball of `N` (checked against the dual functionals), but would have determinant
`α β^{n-1} > 1` times that of `T₀`.

## References

* F. John, *Extremum problems with inequalities as subsidiary conditions*, Studies and Essays
  presented to R. Courant, 1948 (not read; unverified).
* K. Ball, *An elementary introduction to modern convex geometry*, Flavors of Geometry, MSRI Publ.
  31, Cambridge University Press, 1997, Lecture 3 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

open Module Matrix
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A rank-one perturbation of a multiple of the identity.** Let $E$ be a real inner product
space. For $v \in E$ and real numbers $\alpha, \beta$, this is the linear map
$R_{v,\alpha,\beta} : E \to E$, $u \mapsto \beta u + (\alpha - \beta) \langle v, u\rangle \, v$. For
a unit vector $v$ it multiplies $v$ by $\alpha$ and the orthogonal complement of $v$ by $\beta$.

Source: defined here. -/
noncomputable def rankOnePerturb (v : E) (α β : ℝ) : E →L[ℝ] E :=
  β • ContinuousLinearMap.id ℝ E + (α - β) • (innerSL ℝ v).smulRight v

omit [FiniteDimensional ℝ E] in
/-- **Value of the rank-one perturbation.** Let $E$ be a real inner product space, $v, u \in E$ and
$\alpha, \beta$ real numbers. The linear map $R_{v,\alpha,\beta}$ (defined above) sends $u$ to
$\beta u + (\alpha - \beta) \langle v, u\rangle \, v$. -/
theorem rankOnePerturb_apply (v : E) (α β : ℝ) (u : E) :
    rankOnePerturb v α β u = β • u + ((α - β) * ⟪v, u⟫) • v := by
  simp [rankOnePerturb, smul_smul]

/-- **Determinant of the rank-one perturbation.** Let $E$ be a finite-dimensional real inner product
space of dimension $n$ and let $R_{v,\alpha,\beta}(u) = \beta u + (\alpha - \beta) \langle v,
u\rangle \, v$ for $u \in E$. If $\lVert v\rVert = 1$ and $\beta > 0$, then $\det R_{v,\alpha,\beta}
= \alpha \beta^{n-1}$ for every real $\alpha$ (here $n \ge 1$, since $E$ contains the unit vector
$v$). -/
theorem det_rankOnePerturb {v : E} (hv : ‖v‖ = 1) (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    LinearMap.det (rankOnePerturb v α β : E →ₗ[ℝ] E) = α * β ^ (finrank ℝ E - 1) := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  have := nontrivial_of_ne v 0 hv0
  have hn : 0 < finrank ℝ E := Module.finrank_pos
  set b := stdOrthonormalBasis ℝ E
  set c : Fin (finrank ℝ E) → ℝ := fun i ↦ ⟪b i, v⟫ with hc
  set c' : Fin (finrank ℝ E) → ℝ := fun i ↦ β⁻¹ * (α - β) * ⟪b i, v⟫ with hc'
  have hentry : ∀ i j, (β • (1 + replicateCol Unit c' * replicateRow Unit c) :
      Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ) i j =
        β * ((if i = j then 1 else 0) + c' i * c j) := by
    intro i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hM : LinearMap.toMatrix b.toBasis b.toBasis (rankOnePerturb v α β : E →ₗ[ℝ] E) =
      β • (1 + replicateCol Unit c' * replicateRow Unit c) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, b.repr_apply_apply, ContinuousLinearMap.coe_coe,
      rankOnePerturb_apply, hentry i j]
    simp only [inner_add_right, real_inner_smul_right, hc, hc']
    rw [orthonormal_iff_ite.1 b.orthonormal i j, real_inner_comm (b j) v]
    field_simp
  rw [← LinearMap.det_toMatrix b.toBasis, hM, det_smul, Fintype.card_fin,
    det_one_add_replicateCol_mul_replicateRow]
  have hsum : c ⬝ᵥ c' = β⁻¹ * (α - β) := by
    simp only [dotProduct, hc, hc']
    have : ∑ i, ⟪b i, v⟫ * ⟪b i, v⟫ = 1 := by
      have h := b.sum_inner_mul_inner v v
      rw [real_inner_self_eq_norm_sq, hv, one_pow] at h
      rw [← h]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i) v]
    calc ∑ i, ⟪b i, v⟫ * (β⁻¹ * (α - β) * ⟪b i, v⟫)
        = β⁻¹ * (α - β) * ∑ i, ⟪b i, v⟫ * ⟪b i, v⟫ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = β⁻¹ * (α - β) := by rw [this, mul_one]
  rw [hsum]
  obtain ⟨k, hk⟩ : ∃ k, finrank ℝ E = k + 1 := ⟨finrank ℝ E - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel, pow_succ]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
/-- **Norm bound for the rank-one perturbation near a hyperplane.** Let $E$ be a real inner product
space and $R_{v,\alpha,\beta}(u) = \beta u + (\alpha - \beta) \langle v, u\rangle \, v$ for
$u \in E$. Suppose $\lVert v\rVert = 1$, and that the real numbers $\alpha, \beta, q$ satisfy
$\beta^2 \le \alpha^2$ and $\beta^2 + (\alpha^2 - \beta^2) q = 1$. Then
$\lVert R_{v,\alpha,\beta}(w)\rVert \le 1$ for every $w \in E$ with $\lVert w\rVert \le 1$ and
$\langle v, w\rangle^2 \le q$. -/
theorem norm_rankOnePerturb_le {v w : E} (hv : ‖v‖ = 1) {α β q : ℝ} (hαβ : β ^ 2 ≤ α ^ 2)
    (hkey : β ^ 2 + (α ^ 2 - β ^ 2) * q = 1) (hw : ‖w‖ ≤ 1) (hvw : ⟪v, w⟫ ^ 2 ≤ q) :
    ‖rankOnePerturb v α β w‖ ≤ 1 := by
  have h1 : ‖rankOnePerturb v α β w‖ ^ 2 = β ^ 2 * ‖w‖ ^ 2 + (α ^ 2 - β ^ 2) * ⟪v, w⟫ ^ 2 := by
    rw [rankOnePerturb_apply, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, hv, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
      sq_abs, real_inner_comm w v]
    ring
  have hw2 : ‖w‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg w]
  have h2 : β ^ 2 * ‖w‖ ^ 2 ≤ β ^ 2 * 1 := mul_le_mul_of_nonneg_left hw2 (sq_nonneg _)
  have h3 : (α ^ 2 - β ^ 2) * ⟪v, w⟫ ^ 2 ≤ (α ^ 2 - β ^ 2) * q :=
    mul_le_mul_of_nonneg_left hvw (sub_nonneg.2 hαβ)
  have h4 : ‖rankOnePerturb v α β w‖ ^ 2 ≤ 1 := by rw [h1]; linarith
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Parameters of the perturbation step in John's theorem.** Let $n \ge 2$ be a natural number and
$q$ a real number with $q > 0$ and $q n < 1$. Then there are real numbers $\alpha, \beta$ with
$\beta > 0$, $\beta^2 \le \alpha^2$, $\beta^2 + (\alpha^2 - \beta^2) q = 1$ and
$\alpha \beta^{n-1} > 1$. -/
theorem exists_john_params (n : ℕ) (hn : 2 ≤ n) {q : ℝ} (hq0 : 0 < q) (hqn : q * n < 1) :
    ∃ α β : ℝ, 0 < β ∧ β ^ 2 ≤ α ^ 2 ∧ β ^ 2 + (α ^ 2 - β ^ 2) * q = 1 ∧
      1 < α * β ^ (n - 1) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq1 : q < 1 / 2 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]; nlinarith
  have h1q : (1 : ℝ) - q ≠ 0 := by linarith
  set p := q / (1 - q) with hp
  have hp0 : 0 < p := div_pos hq0 (by linarith)
  set m : ℝ := (n : ℝ) - 1 with hm
  have hm1 : 1 ≤ m := by rw [hm]; linarith
  have hpn : m * p < 1 := by
    rw [hp, hm, mul_div_assoc', div_lt_one (by linarith)]; nlinarith
  set s := (1 - m * p) / (2 * m) with hs
  have hs0 : 0 < s := div_pos (by linarith) (by linarith)
  have hsm : s * m = (1 - m * p) / 2 := by rw [hs]; field_simp
  have hsp : s * p < 1 := by
    have : s * p ≤ s * (m * p) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp0.le hm1) hs0.le
    nlinarith
  refine ⟨√(1 + s), √(1 - s * p), Real.sqrt_pos.2 (by linarith), ?_, ?_, ?_⟩
  · rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; nlinarith
  · rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), hp]
    field_simp
    ring
  · have hα := Real.sqrt_nonneg (1 + s)
    have hβ := Real.sqrt_nonneg (1 - s * p)
    have hpos : 0 ≤ √(1 + s) * √(1 - s * p) ^ (n - 1) := by positivity
    have hsq : 1 < (√(1 + s) * √(1 - s * p) ^ (n - 1)) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm (n - 1) 2, pow_mul, Real.sq_sqrt (by linarith),
        Real.sq_sqrt (by linarith)]
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(s * p) by linarith) (n - 1)
      have hcast : ((n - 1 : ℕ) : ℝ) = m := by
        rw [hm, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at hb
      have h4 : 1 < (1 + s) * (1 + m * -(s * p)) := by
        have e : (1 + s) * (1 + m * -(s * p)) = 1 + s * ((1 - m * p) - (s * m) * p) := by ring
        rw [e, hsm]
        have : 0 < (1 - m * p) - (1 - m * p) / 2 * p := by nlinarith
        nlinarith
      calc (1 : ℝ) < (1 + s) * (1 + m * -(s * p)) := h4
        _ ≤ (1 + s) * (1 + -(s * p)) ^ (n - 1) :=
            mul_le_mul_of_nonneg_left hb (by linarith)
        _ = (1 + s) * (1 - s * p) ^ (n - 1) := by ring_nf
    nlinarith

namespace DualGauges

variable (D : DualGauges E)

omit [FiniteDimensional ℝ E] in
/-- **First gauge at the origin.** Let $E$ be a real inner product space and $(N, H)$ a pair of dual
gauges on $E$, that is, functions $N, H : E \to \mathbb{R}$ that are nonnegative, continuous, even
and subadditive, with $N$ positively homogeneous, each bounded by a constant multiple of the norm of
$E$, and with $\langle x, y\rangle \le N(x) H(y)$ for all $x, y$. Then $N(0) = 0$. -/
theorem N_zero : D.N 0 = 0 := by
  have := D.N_smul 0 0 le_rfl
  rwa [zero_smul, zero_mul] at this

omit [FiniteDimensional ℝ E] in
/-- **Absolute homogeneity of the first gauge.** Let $E$ be a real inner product space and $(N, H)$
a pair of dual gauges on $E$, that is, functions $N, H : E \to \mathbb{R}$ that are nonnegative,
continuous, even and subadditive, with $N$ positively homogeneous, each bounded by a constant
multiple of the norm of $E$, and with $\langle x, y\rangle \le N(x) H(y)$ for all $x, y$. Then
$N(cx) = |c| \, N(x)$ for every real $c$ and every $x \in E$. -/
theorem N_smul_abs (c : ℝ) (x : E) : D.N (c • x) = |c| * D.N x := by
  rcases le_or_gt 0 c with hc | hc
  · rw [D.N_smul c x hc, abs_of_nonneg hc]
  · rw [show c • x = (-c) • (-x) by rw [neg_smul_neg], D.N_smul _ _ (by linarith), D.N_neg,
      abs_of_neg hc]

/-- **Euclidean norm matching the first gauge in dimension one.** Let $E$ be a real inner product
space of dimension $1$ and $(N, H)$ a pair of dual gauges on $E$, that is, functions
$N, H : E \to \mathbb{R}$ that are nonnegative, continuous, even and subadditive, with $N$
positively homogeneous, each bounded by a constant multiple of the norm of $E$, and with
$\langle x, y\rangle \le N(x) H(y)$ for all $x, y$. Then there is an invertible continuous linear
map $S : E \to E$ with $N(x) \le \lVert S x\rVert \le N(x)$, that is, $\lVert S x\rVert = N(x)$, for
every $x \in E$. -/
theorem exists_euclidean_of_finrank_eq_one (h1 : finrank ℝ E = 1) :
    ∃ S : E ≃L[ℝ] E, (∀ x, D.N x ≤ ‖S x‖) ∧ ∀ x, ‖S x‖ ≤ D.N x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [h1]; exact one_pos)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨u, hu1⟩ : ∃ u : E, ‖u‖ = 1 := ⟨‖v‖⁻¹ • v, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩
  have hu0 : u ≠ 0 := by
    rw [← norm_ne_zero_iff, hu1]
    exact one_ne_zero
  have hspan : Submodule.span ℝ {u} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu0, h1])
  have hNu : 0 < D.N u :=
    lt_of_le_of_ne (D.N_nonneg u) fun h ↦ hu0 (D.eq_zero_of_N_eq_zero h.symm)
  have key : ∀ x, ‖D.N u • x‖ = D.N x := by
    intro x
    have hx : x ∈ Submodule.span ℝ {u} := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [norm_smul, norm_smul, hu1, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hNu,
      D.N_smul_abs]
    ring
  let S : E ≃L[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E (D.N u) hNu.ne').toContinuousLinearEquiv
  have hS : ∀ x, S x = D.N u • x := fun x ↦ rfl
  exact ⟨S, fun x ↦ by rw [hS, key], fun x ↦ by rw [hS, key]⟩

/-- **Map of maximal determinant into the unit ball of the first gauge.** Let $E$ be a
finite-dimensional real inner product space and $(N, H)$ a pair of dual gauges on $E$, that is,
functions $N, H : E \to \mathbb{R}$ that are nonnegative, continuous, even and subadditive, with $N$
positively homogeneous, each bounded by a constant multiple of the norm of $E$, and with
$\langle x, y\rangle \le N(x) H(y)$ for all $x, y$. Then there is a continuous linear map
$T_0 : E \to E$ with $N(T_0 u) \le \lVert u\rVert$ for every $u$ (it maps the Euclidean unit ball
into the set where $N \le 1$), with $\det T_0 > 0$, and with $\det T \le \det T_0$ for every
continuous linear map $T$ such that $N(T u) \le \lVert u\rVert$ for every $u$. -/
theorem exists_max_det :
    ∃ T₀ : E →L[ℝ] E, (∀ u, D.N (T₀ u) ≤ ‖u‖) ∧ 0 < T₀.det ∧
      ∀ T : E →L[ℝ] E, (∀ u, D.N (T u) ≤ ‖u‖) → T.det ≤ T₀.det := by
  obtain ⟨c, hc, hlowc⟩ := D.exists_pos_mul_norm_le_N
  obtain ⟨C, hC, hleC⟩ := D.N_le
  let 𝒯 : Set (E →L[ℝ] E) := {T | ∀ u, D.N (T u) ≤ ‖u‖}
  have h𝒯closed : IsClosed 𝒯 := by
    have : 𝒯 = ⋂ u : E, {T : E →L[ℝ] E | D.N (T u) ≤ ‖u‖} := by ext T; simp [𝒯]
    rw [this]
    exact isClosed_iInter fun u ↦ isClosed_le
      (D.N_cont.comp (ContinuousLinearMap.apply ℝ E u).continuous) continuous_const
  have h𝒯bdd : Bornology.IsBounded 𝒯 := by
    refine (Metric.isBounded_closedBall (x := (0 : E →L[ℝ] E)) (r := c⁻¹)).subset ?_
    intro T hT
    rw [Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have h1 : ‖T u‖ ≤ ‖u‖ / c := (le_div_iff₀' hc).2 ((hlowc (T u)).trans (hT u))
    calc ‖T u‖ ≤ ‖u‖ / c := h1
      _ = c⁻¹ * ‖u‖ := by ring
  have h𝒯compact : IsCompact 𝒯 := Metric.isCompact_of_isClosed_isBounded h𝒯closed h𝒯bdd
  set ε : ℝ := (C + 1)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hεmem : ε • ContinuousLinearMap.id ℝ E ∈ 𝒯 := by
    intro u
    change D.N (ε • u) ≤ ‖u‖
    rw [D.N_smul _ _ hε0.le]
    calc ε * D.N u ≤ ε * ((C + 1) * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((hleC u).trans (by nlinarith [norm_nonneg u])) hε0.le
      _ = ‖u‖ := by rw [hε, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  obtain ⟨T₀, hT₀, hmax⟩ := h𝒯compact.exists_isMaxOn ⟨_, hεmem⟩
    ContinuousLinearMap.continuous_det.continuousOn
  have hdetε : (ε • ContinuousLinearMap.id ℝ E).det = ε ^ finrank ℝ E := by
    change LinearMap.det ((ε • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) = _
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    simp
  refine ⟨T₀, hT₀, ?_, fun T hT ↦ isMaxOn_iff.1 hmax T hT⟩
  have := isMaxOn_iff.1 hmax _ hεmem
  rw [hdetε] at this
  exact lt_of_lt_of_le (pow_pos hε0 _) this

/-- **Perturbation step in John's theorem.** Let $E$ be a finite-dimensional real inner product
space of dimension $n \ge 2$ and $(N, H)$ a pair of dual gauges on $E$, that is, functions
$N, H : E \to \mathbb{R}$ that are nonnegative, continuous, even and subadditive, with $N$
positively homogeneous, each bounded by a constant multiple of the norm of $E$, and with
$\langle x, y\rangle \le N(x) H(y)$ for all $x, y$. Suppose $H$ norms $N$: for every $x \in E$ and
every real $t < N(x)$ there is $z \in E$ with $H(z) \le 1$ and $t < \langle x, z\rangle$. Let
$T_0 : E \to E$ be a continuous linear map with $N(T_0 u) \le \lVert u\rVert$ for every $u$ and
$\det T_0 > 0$, whose determinant is maximal among all continuous linear maps $T$ with
$N(T u) \le \lVert u\rVert$ for every $u$. Then every $x \in E$ with $N(T_0 x) \le 1$ satisfies
$\lVert x\rVert \le \sqrt{n}$. -/
theorem norm_le_sqrt_of_max_det (hn : 2 ≤ finrank ℝ E)
    (hnorm : ∀ x, ∀ t < D.N x, ∃ z, D.H z ≤ 1 ∧ t < ⟪x, z⟫) {T₀ : E →L[ℝ] E}
    (hT₀ : ∀ u, D.N (T₀ u) ≤ ‖u‖) (hdet0 : 0 < T₀.det)
    (hmax : ∀ T : E →L[ℝ] E, (∀ u, D.N (T u) ≤ ‖u‖) → T.det ≤ T₀.det) {x : E}
    (hx : D.N (T₀ x) ≤ 1) : ‖x‖ ≤ √(finrank ℝ E : ℝ) := by
  by_contra hcon
  push Not at hcon
  set a := ‖x‖ with ha
  have ha0 : 0 < a := lt_of_le_of_lt (Real.sqrt_nonneg _) hcon
  have ha2 : (finrank ℝ E : ℝ) < a ^ 2 := by
    have := pow_lt_pow_left₀ hcon (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at this
  set v := a⁻¹ • x with hvdef
  have hv : ‖v‖ = 1 := by
    rw [hvdef, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha0), ← ha,
      inv_mul_cancel₀ ha0.ne']
  set q := (a ^ 2)⁻¹ with hq
  have hq0 : 0 < q := by positivity
  have hqn : q * finrank ℝ E < 1 := by
    rw [hq, inv_mul_lt_iff₀ (by positivity), mul_one]; exact ha2
  obtain ⟨α, β, hβ0, hαβ, hkey, hdetgt⟩ := exists_john_params (finrank ℝ E) hn hq0 hqn
  set Tp := rankOnePerturb v α β with hTp
  have hTpsymm : ∀ u w, ⟪Tp u, w⟫ = ⟪u, Tp w⟫ := fun u w ↦ by
    rw [hTp, rankOnePerturb_apply, rankOnePerturb_apply]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm u v]
    ring
  have hT₁ : ∀ u, D.N ((T₀ ∘L Tp) u) ≤ ‖u‖ := by
    intro u
    by_contra hu
    push Not at hu
    obtain ⟨z, hz, hzu⟩ := hnorm _ _ hu
    set w := ContinuousLinearMap.adjoint T₀ z with hw
    have hwz : ∀ y, ⟪T₀ y, z⟫ = ⟪y, w⟫ := fun y ↦ by
      rw [hw, ContinuousLinearMap.adjoint_inner_right]
    have hw1 : ‖w‖ ≤ 1 := by
      have h1 : ‖w‖ ^ 2 ≤ ‖w‖ := by
        rw [← real_inner_self_eq_norm_sq, ← hwz]
        calc ⟪T₀ w, z⟫ ≤ D.N (T₀ w) * D.H z := D.inner_le _ _
          _ ≤ ‖w‖ * 1 := mul_le_mul (hT₀ w) hz (D.H_nonneg _) (norm_nonneg _)
          _ = ‖w‖ := mul_one _
      nlinarith [norm_nonneg w]
    have hvw : ⟪v, w⟫ ^ 2 ≤ q := by
      have h1 : ⟪v, w⟫ = a⁻¹ * ⟪T₀ x, z⟫ := by
        rw [hwz, hvdef, real_inner_smul_left]
      have h2 : |⟪T₀ x, z⟫| ≤ 1 := by
        have := D.abs_inner_le (T₀ x) z
        calc |⟪T₀ x, z⟫| ≤ D.N (T₀ x) * D.H z := this
          _ ≤ 1 * 1 := mul_le_mul hx hz (D.H_nonneg _) zero_le_one
          _ = 1 := mul_one _
      have h3 : ⟪T₀ x, z⟫ ^ 2 ≤ 1 := by
        exact (sq_le_one_iff_abs_le_one _).2 h2
      rw [h1, mul_pow, hq, inv_pow]
      calc (a ^ 2)⁻¹ * ⟪T₀ x, z⟫ ^ 2 ≤ (a ^ 2)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (a ^ 2)⁻¹ := mul_one _
    have h3 : ⟪(T₀ ∘L Tp) u, z⟫ ≤ ‖u‖ := by
      rw [ContinuousLinearMap.comp_apply, hwz, hTpsymm]
      calc ⟪u, Tp w⟫ ≤ ‖u‖ * ‖Tp w‖ := real_inner_le_norm _ _
        _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left
            (norm_rankOnePerturb_le hv hαβ hkey hw1 hvw) (norm_nonneg _)
        _ = ‖u‖ := mul_one _
    linarith
  have hdetTp : Tp.det = α * β ^ (finrank ℝ E - 1) := by
    change LinearMap.det (Tp : E →ₗ[ℝ] E) = _
    rw [hTp, det_rankOnePerturb hv α hβ0]
  have hdetT₁ : (T₀ ∘L Tp).det = T₀.det * Tp.det := by
    change LinearMap.det ((T₀ : E →ₗ[ℝ] E) ∘ₗ (Tp : E →ₗ[ℝ] E)) = _
    rw [LinearMap.det_comp]
  have h := hmax _ hT₁
  rw [hdetT₁, hdetTp] at h
  have : T₀.det * 1 < T₀.det * (α * β ^ (finrank ℝ E - 1)) :=
    mul_lt_mul_of_pos_left hdetgt hdet0
  linarith

/-- **John's theorem for dual gauges.** Let $E$ be a finite-dimensional real inner product space of
dimension $n \ge 2$ and $(N, H)$ a pair of dual gauges on $E$, that is, functions
$N, H : E \to \mathbb{R}$ that are nonnegative, continuous, even and subadditive, with $N$
positively homogeneous, each bounded by a constant multiple of the norm of $E$, and with
$\langle x, y\rangle \le N(x) H(y)$ for all $x, y$. Suppose $H$ norms $N$: for every $x \in E$ and
every real $t < N(x)$ there is $z \in E$ with $H(z) \le 1$ and $t < \langle x, z\rangle$. Then there
is an invertible continuous linear map $S : E \to E$ with $N(x) \le \lVert S x\rVert \le \sqrt{n} \,
N(x)$ for every $x \in E$.

Source: K. Ball, *An elementary introduction to modern convex geometry*, Flavors of Geometry, MSRI
Publications 31, Cambridge University Press, 1997, Lecture 3 (not read; unverified). -/
theorem exists_euclidean_sqrt (hn : 2 ≤ finrank ℝ E)
    (hnorm : ∀ x, ∀ t < D.N x, ∃ z, D.H z ≤ 1 ∧ t < ⟪x, z⟫) :
    ∃ S : E ≃L[ℝ] E, (∀ x, D.N x ≤ ‖S x‖) ∧
      ∀ x, ‖S x‖ ≤ √(finrank ℝ E : ℝ) * D.N x := by
  obtain ⟨T₀, hT₀, hdet0, hmax⟩ := D.exists_max_det
  let T₀e : E ≃L[ℝ] E :=
    (LinearMap.equivOfDetNeZero (T₀ : E →ₗ[ℝ] E) hdet0.ne').toContinuousLinearEquiv
  have hT₀e : ∀ x, T₀e x = T₀ x := fun _ ↦ rfl
  refine ⟨T₀e.symm, fun x ↦ ?_, fun x ↦ ?_⟩
  · have := hT₀ (T₀e.symm x)
    rwa [← hT₀e, ContinuousLinearEquiv.apply_symm_apply] at this
  rcases (D.N_nonneg x).lt_or_eq with hx0 | hx0
  · have h1 : D.N (T₀ ((D.N x)⁻¹ • T₀e.symm x)) ≤ 1 := by
      rw [map_smul, ← hT₀e, ContinuousLinearEquiv.apply_symm_apply,
        D.N_smul _ _ (inv_nonneg.2 hx0.le), inv_mul_cancel₀ hx0.ne']
    have h2 := D.norm_le_sqrt_of_max_det hn hnorm hT₀ hdet0 hmax h1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hx0), inv_mul_le_iff₀ hx0] at h2
    linarith
  · have hx : x = 0 := D.eq_zero_of_N_eq_zero hx0.symm
    rw [hx, map_zero, norm_zero, D.N_zero, mul_zero]

end DualGauges

end MathlibExt.ConvexGeometry
