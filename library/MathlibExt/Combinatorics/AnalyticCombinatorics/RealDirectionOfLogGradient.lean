/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Span.Defs
public import MathlibExt.AlgebraicGeometry.TangentSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Real direction of the logarithmic gradient

Let $H \in \mathbb{R}[x_1, \dots, x_n]$ be a real polynomial in $n \ge 1$ variables, and let
$w \in \mathbb{C}^n$ be a zero of $H$ with all coordinates nonzero and $\nabla H(w) \ne 0$.
If the real span of the complex tangent space
$K = \{v \in \mathbb{C}^n \mid \nabla H(w) \cdot v = 0\}$ and the torus tangent space
$L = \{(i t_j w_j)_j \mid t \in \mathbb{R}^n\}$ is a proper subspace of $\mathbb{C}^n$, then the
logarithmic gradient $(w_j \partial_j H(w))_j$ is a nonzero complex multiple of a real vector.

## Main results

* `MvPolynomial.exists_real_direction_of_log_gradient`: existence of
  $\gamma \in \mathbb{C} \setminus \{0\}$ and $v \in \mathbb{R}^n$ with
  $w_j \partial_j H(w) = \gamma v_j$ for all $j$.

## Implementation notes

Let $S = \operatorname{span}_{\mathbb{R}}(K \cup L) \ne \top$. Picking a nonzero
$\mathbb{R}$-linear functional $\varphi : \mathbb{C}^n \to \mathbb{R}$ vanishing on $S$ and an
index $j_0$ with $g_{j_0} \ne 0$, set $u = g_{j_0}^{-1} e_{j_0}$ so that $f(u) = 1$ for the total
derivative $f$ at $w$. Every $v \in \mathbb{C}^n$ decomposes as $(v - f(v) u) + f(v) u$ with
$v - f(v) u \in K \subseteq S$, so $\varphi(v) = \operatorname{Re}(c \, f(v))$ where
$c = \varphi(u) - i \varphi(i u) \ne 0$. Vanishing on $(i w_j) e_j \in L \subseteq S$ yields
$\operatorname{Im}(c w_j g_j) = 0$ for every $j$, so $\gamma = c^{-1}$ and
$v_j = \operatorname{Re}(c w_j g_j)$ satisfy the conclusion.

The hypotheses `1 ≤ n`, `∀ j, w j ≠ 0`, and `eval w F = 0` are retained from the statement
with leading underscores; they are unused because `g ≠ 0` already forces `n ≥ 1` and the proof
uses only the gradient at `w`.

## References

* [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
  (expanded second edition, §6.4, p. 175 and proof of Theorem 6.44(b),
  pp. 176–177)][pemantle2024acsv].
-/

public section

namespace MvPolynomial

/-- **Real direction of the logarithmic gradient.** Let $H$ have real coefficients in
$n \ge 1$ variables. At a zero $w \in \mathbb C^n$ with all coordinates nonzero, suppose
$\nabla H(w) \ne 0$. Let $K$ be the complex tangent space to $H = 0$ at $w$ and let $L$
consist of the vectors $(i t_j w_j)_j$ for $t \in \mathbb R^n$. If the real span of
$K \cup L$ is a proper subspace of $\mathbb C^n$, there are a nonzero complex number
$\gamma$ and a real vector $v \in \mathbb R^n$ with $w_j \partial_j H(w) = \gamma v_j$
for every $j$.

Source: The linear algebra step in [R. Pemantle, M. C. Wilson and S. Melczer,
*Analytic Combinatorics in Several Variables* (expanded second edition, §6.4, p. 175 and
proof of Theorem 6.44(b), pp. 176–177)][pemantle2024acsv]. The authors use minimality to
obtain the failure of the two tangent spaces to span; here it is a hypothesis.
The hypotheses `1 ≤ n`, `∀ j, w j ≠ 0`, and `eval w F = 0` are unused in the proof and retained
in the signature. -/
theorem exists_real_direction_of_log_gradient :
    ∀ n : ℕ, 1 ≤ n → ∀ (H : MvPolynomial (Fin n) ℝ) (w : Fin n → ℂ),
      let F := H.map (algebraMap ℝ ℂ)
      let g := fun j => eval w (pderiv j F)
      let K : Set (Fin n → ℂ) := tangentSpacePoly F w
      let L := Set.range fun (t : Fin n → ℝ) (j : Fin n) => Complex.I * (t j : ℂ) * w j
      (∀ j, w j ≠ 0) → eval w F = 0 → g ≠ 0 → Submodule.span ℝ (K ∪ L) ≠ ⊤ →
        ∃ γ : ℂ, γ ≠ 0 ∧ ∃ v : Fin n → ℝ, ∀ j, w j * g j = γ * (v j : ℂ) := by
  intro n _hn H w F g K L _hw _hF hg hspan
  classical
  let S : Submodule ℝ (Fin n → ℂ) := Submodule.span ℝ (K ∪ L)
  obtain ⟨φ, hφ_ne, hφS⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hspan) inferInstance
  have hφ_ker : ∀ v ∈ S, φ v = 0 := by
    intro v hv
    have : φ v ∈ Submodule.map φ S := ⟨v, hv, rfl⟩
    rw [hφS] at this
    exact this
  have hg' : ∃ j₀ : Fin n, g j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (funext h)
  obtain ⟨j₀, hj₀⟩ := hg'
  let f : (Fin n → ℂ) →ₗ[ℂ] ℂ := totalDerivativeAtLin F w
  have hf_single (j : Fin n) (a : ℂ) : f (Pi.single j a) = g j * a := by
    simp [f, totalDerivativeAt, g, Pi.single_apply]
  let u : Fin n → ℂ := (g j₀)⁻¹ • Pi.single j₀ (1 : ℂ)
  have hfu : f u = 1 := by
    simp [u, map_smul, hf_single, hj₀]
  let c : ℂ := ⟨φ u, -φ (Complex.I • u)⟩
  have hφ_eq (v : Fin n → ℂ) : φ v = (c * f v).re := by
    have hmem : v - f v • u ∈ S := Submodule.subset_span <| Or.inl <| by
      change v - f v • u ∈ tangentSpacePoly F w
      rw [mem_tangentSpacePoly]
      change f (v - f v • u) = 0
      simp [map_sub, map_smul, hfu]
    have hzero : φ (v - f v • u) = 0 := hφ_ker _ hmem
    rw [map_sub, sub_eq_zero] at hzero
    rw [hzero]
    have hdecomp : f v • u = (f v).re • u + (f v).im • (Complex.I • u) := by
      have hreim : f v = ((f v).re : ℂ) + ((f v).im : ℂ) * Complex.I :=
        (Complex.re_add_im (f v)).symm
      rw [hreim, add_smul, mul_smul]
      ext j
      simp [Complex.real_smul]
    rw [hdecomp, map_add, φ.map_smul, φ.map_smul, smul_eq_mul, smul_eq_mul]
    simp [c, Complex.mul_re]
    ring
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hφ_ne
    exact LinearMap.ext fun v => by simp [hφ_eq v, hc0]
  refine ⟨c⁻¹, inv_ne_zero hc_ne, fun j => (c * w j * g j).re, fun j => ?_⟩
  have hLmem : Pi.single j (Complex.I * w j) ∈ S := Submodule.subset_span <| Or.inr <|
    ⟨Pi.single j (1 : ℝ), funext fun k => by
      by_cases hk : k = j
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]⟩
  have h0 : φ (Pi.single j (Complex.I * w j)) = 0 := hφ_ker _ hLmem
  rw [hφ_eq, hf_single] at h0
  have him : (c * w j * g j).im = 0 := by
    have : c * (g j * (Complex.I * w j)) = Complex.I * (c * w j * g j) := by ring
    rw [this] at h0
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      neg_eq_zero] at h0
    exact h0
  have hreal : c * w j * g j = ((c * w j * g j).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [him]
  rw [← hreal]
  field_simp [hc_ne]

end MvPolynomial
