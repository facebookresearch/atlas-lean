/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearDifferenceStability
public import MathlibExt.LinearAlgebra.Matrix.MMatrix

/-!
# Convergence of Richardson's iteration

For a real square matrix `A` whose eigenvalues are all real, Richardson's iteration
`x ↦ x + α (b - A x)` with `α > 0` is the stationary iteration with iteration matrix `1 - α A`.
When the least eigenvalue is positive, the iteration converges for every right-hand side and
every starting vector exactly when `α < 2 / λmax`; the spectral radius of `1 - α A` is the larger
of `|1 - α λmin|` and `|1 - α λmax|`, smallest at `α = 2 / (λmin + λmax)`. When the eigenvalues
take both signs, the spectral radius exceeds one for every `α > 0`.

The eigenvalues of the real matrix `A` are the points of the spectrum of its complexification
`A.map Complex.ofReal`, and spectral radii are those of complexifications, as in
`MathlibExt.Analysis.ODE.LinearDifferenceStability`. The iteration is written out as the map
`x ↦ x + α (b - A x)` on real vectors. In the splittings of `Matrix.Splitting`, whose iteration is
`Matrix.Splitting.step`, it is the splitting with `left = α⁻¹ • 1` and `right = α⁻¹ • 1 - A`,
beside `Matrix.Splitting.jacobi`, `Matrix.Splitting.gaussSeidel` and `Matrix.Splitting.sor`; this
file defines no such splitting.

`Matrix.tendsto_iterate_mulVec_add_iff_spectralRadius_lt_one` is the convergence criterion for a
real stationary iteration on real vectors. The complex form, for complex matrices and vectors, is
`WantedExt.Analysis.StationaryIterationConvergenceWanted.stationary_iteration_convergence`; the
real form here is proved from the real stability criteria of
`MathlibExt.Analysis.ODE.LinearDifferenceStability` and from
`Matrix.isUnit_one_sub_of_spectralRadius_lt_one`. The spectral radius of `1 - α A` follows from
spectral mapping, `spectrum.singleton_sub_eq` and `spectrum.smul_eq_smul`, together with the
observation that `|1 - α t|` is largest at an end of `[λmin, λmax]`.
-/

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
open MathlibExt.Analysis.ODE.LinearDifferenceStability in
/-- **Convergence of a real stationary iteration.** For a real square matrix $G$, the iterates of
$x \mapsto Gx + f$ converge for all real vectors $f$ and $x_0$ exactly when $\rho(G) < 1$, where
$\rho(G)$ is the largest modulus of a complex eigenvalue of $G$ (and $0$ for an empty index type).

Source: [Y. Saad, *Iterative Methods for Sparse Linear Systems* (§4.2.1, Theorem 4.1,
p. 115)][saad2003iterative], for a real matrix and real vectors. -/
theorem tendsto_iterate_mulVec_add_iff_spectralRadius_lt_one (G : Matrix ι ι ℝ) :
    (∀ f x₀ : ι → ℝ, ∃ l, Tendsto (fun k : ℕ => (fun x => G *ᵥ x + f)^[k] x₀) atTop (𝓝 l)) ↔
      spectralRadius ℂ (G.map Complex.ofReal) < 1 := by
  classical
  have hcrit : spectralRadius ℂ (G.map Complex.ofReal) < 1 ↔
      ∀ v : ι → ℝ, Tendsto (fun k : ℕ => (G ^ k) *ᵥ v) atTop (𝓝 0) := by
    rw [spectralRadius_lt_one_iff_roots, real_roots_iff_hasGeometricPowerBound,
      hasGeometricPowerBound_iff_tendsto_pow_mulVec]
  constructor
  · -- From the starting vector `0`, consecutive iterates differ by `G ^ k v`.
    intro h
    rw [hcrit]
    intro v
    obtain ⟨l, hl⟩ := h v 0
    set T : (ι → ℝ) → (ι → ℝ) := fun x => G *ᵥ x + v with hT
    have hTsub : ∀ y z : ι → ℝ, T y - T z = G *ᵥ (y - z) := fun y z => by
      simp only [hT, Matrix.mulVec_sub]
      abel
    have hdiff : ∀ k : ℕ, T^[k + 1] 0 - T^[k] 0 = (G ^ k) *ᵥ v := by
      intro k
      induction k with
      | zero => simp [hT]
      | succ k ih =>
        have e : T^[k + 1 + 1] 0 - T^[k + 1] 0 = T (T^[k + 1] 0) - T (T^[k] 0) := by
          rw [Function.iterate_succ_apply' T (k + 1) 0]
          congr 1
          exact Function.iterate_succ_apply' T k 0
        rw [e, hTsub, ih, Matrix.mulVec_mulVec, pow_succ']
    have hlim := (hl.comp (tendsto_add_atTop_nat 1)).sub hl
    rw [sub_self] at hlim
    exact hlim.congr (fun k => hdiff k)
  · -- `1 - G` is invertible, and the error from the fixed point is `G ^ k` times the first one.
    intro hρ f x₀
    have hu : IsUnit (1 - G) := Matrix.isUnit_one_sub_of_spectralRadius_lt_one hρ
    set xs := (1 - G)⁻¹ *ᵥ f with hxs
    have hfix : G *ᵥ xs + f = xs := by
      have h1 : (1 - G) *ᵥ xs = f := by
        rw [hxs, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), Matrix.one_mulVec]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
      rw [← h1]
      abel
    have herr : ∀ k : ℕ, (fun x => G *ᵥ x + f)^[k] x₀ - xs = (G ^ k) *ᵥ (x₀ - xs) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec, ← ih]
        conv_lhs => rw [← hfix]
        rw [Matrix.mulVec_sub]
        abel
    refine ⟨xs, ?_⟩
    have h1 := ((hcrit.mp hρ) (x₀ - xs)).const_add xs
    rw [add_zero] at h1
    refine h1.congr (fun k => ?_)
    rw [← herr k]
    abel

/-- The spectral radius of `1 - α A` for a real matrix `A` whose spectrum is real, lies in
`[lmin, lmax]` and contains both ends. -/
private theorem spectralRadius_one_sub_smul_eq (A : Matrix ι ι ℝ) (lmin lmax : ℝ)
    (hmin : (lmin : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal))
    (hmax : (lmax : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal))
    (hreal : ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.im = 0 ∧ lmin ≤ μ.re ∧ μ.re ≤ lmax)
    (α : ℝ) :
    spectralRadius ℂ ((1 - α • A).map Complex.ofReal) =
      ENNReal.ofReal (max |1 - α * lmin| |1 - α * lmax|) := by
  set B := A.map Complex.ofReal with hB
  have hne : (spectrum ℂ B).Nonempty := ⟨_, hmin⟩
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [spectrum.of_subsingleton] at hmin
    exact hmin
  have hmap : (1 - α • A).map Complex.ofReal = 1 - (α : ℂ) • B := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hB]
    · simp [hB, Matrix.one_apply_ne hij]
  have hspec : spectrum ℂ ((1 - α • A).map Complex.ofReal) =
      (fun μ => 1 - (α : ℂ) * μ) '' spectrum ℂ B := by
    rw [hmap, ← map_one (algebraMap ℂ (Matrix ι ι ℂ)), ← spectrum.singleton_sub_eq,
      spectrum.smul_eq_smul _ _ hne]
    ext z
    simp only [Set.mem_sub, Set.mem_singleton_iff, Set.mem_smul_set, Set.mem_image, smul_eq_mul]
    constructor
    · rintro ⟨a, rfl, b, ⟨μ, hμ, rfl⟩, rfl⟩
      exact ⟨μ, hμ, rfl⟩
    · rintro ⟨μ, hμ, rfl⟩
      exact ⟨1, rfl, _, ⟨μ, hμ, rfl⟩, rfl⟩
  have hnorm : ∀ μ ∈ spectrum ℂ B, ‖1 - (α : ℂ) * μ‖ = |1 - α * μ.re| := by
    intro μ hμ
    have hμr : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [(hreal μ hμ).1])
    rw [hμr, show (1 : ℂ) - (α : ℂ) * (μ.re : ℂ) = ((1 - α * μ.re : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    simp
  have hcoe : ∀ z : ℂ, (‖z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖z‖ := fun z =>
    (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z)).symm
  rw [spectralRadius_eq_of_unital, hspec, iSup_image]
  apply le_antisymm
  · refine iSup₂_le fun μ hμ => ?_
    rw [hcoe, hnorm μ hμ]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨_, h1, h2⟩ := hreal μ hμ
    rcases le_total 0 α with hα | hα
    · rw [max_comm]
      exact abs_le_max_abs_abs (by nlinarith) (by nlinarith)
    · exact abs_le_max_abs_abs (by nlinarith) (by nlinarith)
  · rw [ENNReal.ofReal_max]
    refine max_le ?_ ?_
    · have := le_iSup₂ (f := fun μ (_ : μ ∈ spectrum ℂ B) => (‖1 - (α : ℂ) * μ‖₊ : ℝ≥0∞)) _ hmin
      rwa [hcoe, hnorm _ hmin, Complex.ofReal_re] at this
    · have := le_iSup₂ (f := fun μ (_ : μ ∈ spectrum ℂ B) => (‖1 - (α : ℂ) * μ‖₊ : ℝ≥0∞)) _ hmax
      rwa [hcoe, hnorm _ hmax, Complex.ofReal_re] at this

/-- **Convergence of Richardson's iteration.** Take a real $n \times n$ matrix $A$ whose
eigenvalues (the points of the spectrum of $A$ viewed as a complex matrix) are all real, with
least eigenvalue $\lambda_{\min}$ and greatest $\lambda_{\max}$. For real $\alpha$, Richardson's
iteration is $x_{k+1} = x_k + \alpha (b - A x_k)$ on real vectors, with iteration matrix
$G_\alpha = I - \alpha A$, and $\rho(G_\alpha)$ is the largest modulus of a complex eigenvalue of
$G_\alpha$. Then:

1. if $\lambda_{\min} > 0$ and $\alpha > 0$, the iteration converges for all real vectors $b$ and
   $x_0$ exactly when $\alpha < 2 / \lambda_{\max}$;
2. for every $\alpha$, $\rho(G_\alpha) = \max\{|1 - \alpha \lambda_{\min}|,
   |1 - \alpha \lambda_{\max}|\}$;
3. if $\lambda_{\min} > 0$, then $\alpha_{\mathrm{opt}} = 2 / (\lambda_{\min} + \lambda_{\max})$ is
   positive, $\rho(G_{\alpha_{\mathrm{opt}}}) \le \rho(G_\alpha)$ for every $\alpha > 0$, and
   $\rho(G_{\alpha_{\mathrm{opt}}}) = (\lambda_{\max} - \lambda_{\min}) /
   (\lambda_{\max} + \lambda_{\min})$;
4. if $\lambda_{\min} < 0 < \lambda_{\max}$, then $\rho(G_\alpha) > 1$ for every $\alpha > 0$.

Source: [Y. Saad, *Iterative Methods for Sparse Linear Systems* (§4.2.1, Example 4.1,
(4.31)–(4.32), and the computation of $\alpha_{\mathrm{opt}}$ that follows it,
pp. 116–117)][saad2003iterative]. The source states item 2 for $\alpha \ge 0$ when
$\lambda_{\min} > 0$; its form for every real $\alpha$ and any real spectrum is derived here. -/
theorem richardson_iteration_converges (A : Matrix ι ι ℝ) (lmin lmax : ℝ)
    (hmin : (lmin : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal))
    (hmax : (lmax : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal))
    (hreal : ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.im = 0 ∧ lmin ≤ μ.re ∧ μ.re ≤ lmax) :
    let ρ : ℝ → ℝ≥0∞ := fun α => spectralRadius ℂ ((1 - α • A).map Complex.ofReal)
    (0 < lmin → ∀ α : ℝ, 0 < α →
      ((∀ b x₀ : ι → ℝ, ∃ l, Tendsto (fun k : ℕ => (fun x => x + α • (b - A *ᵥ x))^[k] x₀)
        atTop (𝓝 l)) ↔ α < 2 / lmax)) ∧
    (∀ α : ℝ, ρ α = ENNReal.ofReal (max |1 - α * lmin| |1 - α * lmax|)) ∧
    (0 < lmin → 0 < 2 / (lmin + lmax) ∧ (∀ α : ℝ, 0 < α → ρ (2 / (lmin + lmax)) ≤ ρ α) ∧
      ρ (2 / (lmin + lmax)) = ENNReal.ofReal ((lmax - lmin) / (lmax + lmin))) ∧
    (lmin < 0 → 0 < lmax → ∀ α : ℝ, 0 < α → 1 < ρ α) := by
  intro ρ
  have hform : ∀ α : ℝ, ρ α = ENNReal.ofReal (max |1 - α * lmin| |1 - α * lmax|) :=
    spectralRadius_one_sub_smul_eq A lmin lmax hmin hmax hreal
  have hle : lmin ≤ lmax := by simpa using (hreal _ hmin).2.2
  refine ⟨?_, hform, ?_, ?_⟩
  · intro hpos α hα
    have hlmax : 0 < lmax := hpos.trans_le hle
    have hiter : ∀ b : ι → ℝ, (fun x => x + α • (b - A *ᵥ x)) =
        fun x => (1 - α • A) *ᵥ x + α • b := by
      intro b
      funext x
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, smul_sub]
      abel
    have hconv : (∀ b x₀ : ι → ℝ, ∃ l,
        Tendsto (fun k : ℕ => (fun x => x + α • (b - A *ᵥ x))^[k] x₀) atTop (𝓝 l)) ↔
        (∀ f x₀ : ι → ℝ, ∃ l,
          Tendsto (fun k : ℕ => (fun x => (1 - α • A) *ᵥ x + f)^[k] x₀) atTop (𝓝 l)) := by
      constructor
      · intro h f x₀
        have := h (α⁻¹ • f) x₀
        rwa [hiter, smul_smul, mul_inv_cancel₀ hα.ne', one_smul] at this
      · intro h b x₀
        rw [hiter]
        exact h (α • b) x₀
    rw [hconv, tendsto_iterate_mulVec_add_iff_spectralRadius_lt_one,
      show spectralRadius ℂ ((1 - α • A).map Complex.ofReal) = _ from hform α,
      ENNReal.ofReal_lt_one, max_lt_iff, abs_lt, abs_lt, lt_div_iff₀ hlmax]
    constructor
    · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩
      linarith
    · intro h
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  · intro hpos
    have hlmax : 0 < lmax := hpos.trans_le hle
    have hs : 0 < lmin + lmax := by linarith
    have hs1 : lmin + lmax ≠ 0 := hs.ne'
    have hs2 : lmax + lmin ≠ 0 := by linarith
    have hopt_min : 1 - 2 / (lmin + lmax) * lmin = (lmax - lmin) / (lmax + lmin) := by
      field_simp
      ring
    have hopt_max : 1 - 2 / (lmin + lmax) * lmax = -((lmax - lmin) / (lmax + lmin)) := by
      field_simp
      ring
    have hρopt : 0 ≤ (lmax - lmin) / (lmax + lmin) := div_nonneg (by linarith) (by linarith)
    have hval : ρ (2 / (lmin + lmax)) = ENNReal.ofReal ((lmax - lmin) / (lmax + lmin)) := by
      rw [hform, hopt_min, hopt_max, abs_neg, abs_of_nonneg hρopt, max_self]
    refine ⟨div_pos two_pos hs, fun α _ => ?_, hval⟩
    rw [hval, hform]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total α (2 / (lmin + lmax)) with h | h
    · have h1 : (lmax - lmin) / (lmax + lmin) ≤ 1 - α * lmin := by
        rw [← hopt_min]
        nlinarith
      exact le_max_of_le_left (h1.trans (le_abs_self _))
    · have h1 : 1 - α * lmax ≤ -((lmax - lmin) / (lmax + lmin)) := by
        rw [← hopt_max]
        nlinarith
      exact le_max_of_le_right ((le_neg.mpr h1).trans (neg_le_abs _))
  · intro hneg _ α hα
    rw [hform, ENNReal.one_lt_ofReal]
    refine lt_max_of_lt_left ?_
    rw [abs_of_pos (by nlinarith)]
    nlinarith

end Matrix
