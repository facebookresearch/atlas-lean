/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReverseMinkowski.GaussianWeight
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.ComputerScience.ShiftedGaussianMass
import MathlibExt.NumberTheory.ReverseMinkowski.Sublattice

/-!
# Gaussian mass of lattices

For a discrete `ℤ`-submodule `L` of a finite-dimensional real inner product space `E` (a lattice,
not necessarily of full rank) and `s > 0`, this file studies the Gaussian mass
`latticeMass s L = ∑_{y ∈ L} exp (-π ‖y‖² / s²)`.

## Main results

* `summable_gaussWeight`: the Gaussian weights of a discrete `ℤ`-submodule are summable.
* `one_le_latticeMass`: `1 ≤ ρ_s(L)`.
* `tsum_gaussWeight_sub_le`: the shifted mass `ρ_s(L - c)` is at most `ρ_s(L)`.
* `latticeMass_le_mul_quotLattice`: for a primitive sublattice `L'` of `L`,
  `ρ_s(L) ≤ ρ_s(L') ρ_s(L / L')`.
* `latticeMass_orthogonal_sup`: the mass of an orthogonal sum is the product of the masses.
* `latticeMass_map_smul`, `latticeMass_le_map_smul`: scaling a lattice by `c` is the same as
  dividing the parameter by `c`; scaling by `0 < c ≤ 1` increases the mass.
* `latticeMass_map_linearIsometryEquiv`, `latticeMass_comap_subtype`: the mass is invariant under
  linear isometry equivalences and under moving a lattice into a subspace containing it.
* `latticeMass_eq_tsum`: `latticeMass` unfolds to the sum `∑' y : L, exp (-π ‖y‖² / s²)`;
  `latticeMass_euclideanSpace_eq` is this unfolding on `ℝⁿ`, whose right side has the shape of
  the Gaussian mass in the statement of the reverse Minkowski theorem.

`Cslib.Crypto.DiscreteGaussian.gaussianFunction` and `gaussianMass`, in
`MathlibExt/ComputerScience/DiscreteGaussian.lean`, define the same Gaussian with values in
`[0, ∞]`. This file keeps the real-valued `gaussWeight` and `latticeMass` for real sums and uses the
extended-valued versions only inside proofs.

## References

* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199(1),
  2024; arXiv:1611.05979v6, Section 2.1, Claim 2.2 and Lemma 2.3 (numbering of arXiv v6)
  (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GeometryOfNumbers

set_option autoImplicit false

open Module Real
open scoped RealInnerProductSpace

section Norm

variable {E : Type*} [NormedAddCommGroup E]

/-! ### Basic properties of the lattice mass -/

/-- Let $E$ be a normed abelian group (for example a real inner product space), $L \subseteq E$ a
subgroup and $s$ a real number. Then $\rho_s(L) \ge 0$, where
$\rho_s(L) = \sum_{y \in L} e^{-\pi \lVert y\rVert^2/s^2}$ is the Gaussian mass of $L$ (taken to be
$0$ when the series is not summable). -/
theorem latticeMass_nonneg (s : ℝ) (L : Submodule ℤ E) : 0 ≤ latticeMass s L :=
  tsum_nonneg fun _ => gaussWeight_nonneg _ _

/-- **Unfolding the Gaussian mass.** Let $E$ be a normed abelian group (for example a real inner
product space), $L \subseteq E$ a subgroup and $s$ a real number. Then the Gaussian mass of $L$ is
$\rho_s(L) = \sum_{y \in L} e^{-\pi \lVert y\rVert^2/s^2}$, where the sum is taken to be $0$ when
the series is not summable, and every term is $1$ when $s = 0$, by the convention $a/0 = 0$. -/
theorem latticeMass_eq_tsum (s : ℝ) (L : Submodule ℤ E) :
    latticeMass s L = ∑' y : L, rexp (-π * ‖y‖ ^ 2 / s ^ 2) :=
  rfl

/-- Let $E$ be a normed abelian group (for example a real inner product space) and $s$ a real
number. Then the zero subgroup has Gaussian mass $\rho_s(\{0\}) = 1$, where
$\rho_s(M) = \sum_{y \in M} e^{-\pi \lVert y\rVert^2/s^2}$ denotes the Gaussian mass of a
$\mathbb{Z}$-submodule $M$ (taken to be $0$ when the series is not summable). -/
theorem latticeMass_bot (s : ℝ) : latticeMass s (⊥ : Submodule ℤ E) = 1 := by
  unfold latticeMass
  rw [tsum_eq_single 0 fun b hb => absurd (Subsingleton.elim b 0) hb]
  simp

end Norm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Pythagorean factorization.** Let $E$ be a real inner product space, $s$ a real number, and
$x, y \in E$ with $\langle x, y\rangle = 0$. Then $\rho_s(x + y) = \rho_s(x) \rho_s(y)$, where
$\rho_s(x) = e^{-\pi \lVert x\rVert^2/s^2}$ is the Gaussian weight (equal to $1$ for $s = 0$, by the
convention $a/0 = 0$). -/
theorem gaussWeight_add_of_inner_eq_zero (s : ℝ) {x y : E} (h : ⟪x, y⟫ = 0) :
    gaussWeight s (x + y) = gaussWeight s x * gaussWeight s y := by
  simp only [gaussWeight, ← Real.exp_add]
  rw [norm_add_sq_real, h]
  congr 1
  ring

/-- Let $E$ be a real inner product space, $s$ and $c$ real numbers, and $x \in E$. Then
$\rho_s(cx) = \rho_{s/c}(x)$, where $\rho_s(x) = e^{-\pi \lVert x\rVert^2/s^2}$ is the Gaussian
weight (equal to $1$ for $s = 0$, by the convention $a/0 = 0$); with this convention the identity
also holds for $c = 0$. -/
theorem gaussWeight_smul (s c : ℝ) (x : E) : gaussWeight s (c • x) = gaussWeight (s / c) x := by
  simp only [gaussWeight, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
  rw [div_div_eq_mul_div]
  congr 1
  ring

/-- **Unfolding on $\mathbb{R}^n$.** Let $n$ be a natural number, $\mathcal{L}$ a
$\mathbb{Z}$-submodule of the Euclidean space $\mathbb{R}^n$, and $s$ a real number. Then the
Gaussian mass of $\mathcal{L}$ is
$\rho_s(\mathcal{L}) = \sum_{y \in \mathcal{L}} e^{-\pi \lVert y\rVert^2/s^2}$, where the sum is
taken to be $0$ when the series is not summable, and every term is $1$ when $s = 0$, by the
convention $a/0 = 0$. The right side has the shape of the Gaussian mass in the statement of the
reverse Minkowski theorem. -/
theorem latticeMass_euclideanSpace_eq {n : ℕ} (s : ℝ)
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    latticeMass s ℒ = ∑' y : ℒ, rexp (- π * ‖y‖ ^ 2 / s ^ 2) :=
  latticeMass_eq_tsum s ℒ

/-- **Invariance under linear isometries.** Let $E$ and $F$ be real inner product spaces,
$e : E \to F$ a linear isometry onto $F$, $L \subseteq E$ a $\mathbb{Z}$-submodule, and $s$ a real
number. Then $\rho_s(e(L)) = \rho_s(L)$, where
$\rho_s(M) = \sum_{y \in M} e^{-\pi \lVert y\rVert^2/s^2}$ denotes the Gaussian mass of a
$\mathbb{Z}$-submodule $M$ (taken to be $0$ when the series is not summable). -/
theorem latticeMass_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (s : ℝ) (L : Submodule ℤ E) :
    latticeMass s (L.map (e.toLinearMap.restrictScalars ℤ)) = latticeMass s L := by
  have hf : Function.Injective (e.toLinearMap.restrictScalars ℤ) := e.injective
  unfold latticeMass
  rw [← (Submodule.equivMapOfInjective _ hf L).toEquiv.tsum_eq]
  refine tsum_congr fun y => ?_
  change gaussWeight s (e (y : E)) = gaussWeight s (y : E)
  simp only [gaussWeight, LinearIsometryEquiv.norm_map]

/-- **Invariance under restriction to a subspace.** Let $E$ be a real inner product space,
$W \subseteq E$ a real subspace, $L \subseteq W$ a $\mathbb{Z}$-submodule, and $s$ a real number.
Then $L$, regarded as a $\mathbb{Z}$-submodule of $W$, has the same Gaussian mass $\rho_s(L)$ as in
$E$, where $\rho_s(L) = \sum_{y \in L} e^{-\pi \lVert y\rVert^2/s^2}$ is the Gaussian mass of $L$
(taken to be $0$ when the series is not summable). -/
theorem latticeMass_comap_subtype (s : ℝ) {L : Submodule ℤ E} {W : Submodule ℝ E}
    (hL : L ≤ W.restrictScalars ℤ) :
    latticeMass s (L.comap (W.subtype.restrictScalars ℤ)) = latticeMass s L := by
  unfold latticeMass
  rw [← (Submodule.comapSubtypeEquivOfLe (p := L) (q := W.restrictScalars ℤ) hL).toEquiv.tsum_eq]
  rfl

/-- **Scaling a lattice.** Let $E$ be a real inner product space, $L \subseteq E$ a
$\mathbb{Z}$-submodule, $s$ a real number, and $c \neq 0$. Then $\rho_s(cL) = \rho_{s/c}(L)$, where
$cL = \{cy : y \in L\}$ and $\rho_s(M) = \sum_{y \in M} e^{-\pi \lVert y\rVert^2/s^2}$ denotes the
Gaussian mass of a $\mathbb{Z}$-submodule $M$ (taken to be $0$ when the series is not summable). -/
theorem latticeMass_map_smul (s : ℝ) {c : ℝ} (hc : c ≠ 0) (L : Submodule ℤ E) :
    latticeMass s (L.map ((c • LinearMap.id : E →ₗ[ℝ] E).restrictScalars ℤ)) =
      latticeMass (s / c) L := by
  have hf : Function.Injective ((c • LinearMap.id : E →ₗ[ℝ] E).restrictScalars ℤ) :=
    fun x y h => by
      have h' : c • x = c • y := h
      exact smul_right_injective E hc h'
  unfold latticeMass
  rw [← (Submodule.equivMapOfInjective _ hf L).toEquiv.tsum_eq]
  refine tsum_congr fun y => ?_
  change gaussWeight s (c • (y : E)) = gaussWeight (s / c) (y : E)
  exact gaussWeight_smul s c _

/-! ### Summability and the shift bound -/

private lemma summable_of_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∑' i, ENNReal.ofReal (f i) ≠ ⊤) : Summable f :=
  (ENNReal.summable_toReal h).congr fun i => ENNReal.toReal_ofReal (hf i)

variable [FiniteDimensional ℝ E]

/-- **Summability of the Gaussian weights.** Let $E$ be a finite-dimensional real inner product
space, $L \subseteq E$ a discrete $\mathbb{Z}$-submodule of any rank, and $s > 0$. Then the series
$\sum_{y \in L} e^{-\pi \lVert y\rVert^2/s^2}$ is summable. -/
theorem summable_gaussWeight (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ} (hs : 0 < s) :
    Summable fun y : L ↦ gaussWeight s (y : E) := by
  let V := Submodule.span ℝ (L : Set E)
  let M : Submodule ℤ V := L.comap (V.subtype.restrictScalars ℤ)
  have : DiscreteTopology M := discreteTopology_comap_subtype V L
  have : IsZLattice ℝ M := isZLattice_comap_span L
  let e : M ≃ₗ[ℤ] L :=
    Submodule.comapSubtypeEquivOfLe (p := L) (q := V.restrictScalars ℤ) Submodule.subset_span
  have hM : ∑' z : M, ENNReal.ofReal (Cslib.Crypto.DiscreteGaussian.gaussianFunction s 0 (z : V))
      ≠ ⊤ :=
    (Cslib.Crypto.DiscreteGaussian.discreteGaussian_exists M s hs 0).2.1
  have hfun : ∀ x : V, Cslib.Crypto.DiscreteGaussian.gaussianFunction s 0 x =
      gaussWeight s (x : E) := fun x => by
    simp [Cslib.Crypto.DiscreteGaussian.gaussianFunction, gaussWeight]
  simp only [hfun] at hM
  have hsM : Summable fun z : M ↦ gaussWeight s ((z : V) : E) :=
    summable_of_tsum_ofReal_ne_top (fun _ => gaussWeight_nonneg _ _) hM
  exact (e.toEquiv.summable_iff (f := fun y : L ↦ gaussWeight s (y : E))).mp hsM

/-- Let $E$ be a finite-dimensional real inner product space, $L \subseteq E$ a discrete
$\mathbb{Z}$-submodule, and $s > 0$. Then $\rho_s(L) \ge 1$, where
$\rho_s(L) = \sum_{y \in L} e^{-\pi \lVert y\rVert^2/s^2}$ is the Gaussian mass of $L$ (taken to be
$0$ when the series is not summable). -/
theorem one_le_latticeMass (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ} (hs : 0 < s) :
    1 ≤ latticeMass s L := by
  have h := (summable_gaussWeight L hs).le_tsum (0 : L) fun j _ => gaussWeight_nonneg s _
  have h0 : gaussWeight s ((0 : L) : E) = 1 := by simp
  unfold latticeMass
  rw [← h0]
  exact h

/-- Let $E$ be a finite-dimensional real inner product space, $L \subseteq E$ a discrete
$\mathbb{Z}$-submodule, and $s > 0$. Then $\rho_s(L) > 0$, where
$\rho_s(L) = \sum_{y \in L} e^{-\pi \lVert y\rVert^2/s^2}$ is the Gaussian mass of $L$ (taken to be
$0$ when the series is not summable). -/
theorem latticeMass_pos (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ} (hs : 0 < s) :
    0 < latticeMass s L :=
  one_pos.trans_le (one_le_latticeMass L hs)

private lemma ofReal_latticeMass (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (latticeMass s L) = ∑' y : L, ENNReal.ofReal (gaussWeight s (y : E)) :=
  ENNReal.ofReal_tsum_of_nonneg (fun _ => gaussWeight_nonneg _ _) (summable_gaussWeight L hs)

private lemma tsum_ofReal_gaussWeight_sub_le (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ}
    (hs : 0 < s) (c : E) :
    ∑' y : L, ENNReal.ofReal (gaussWeight s ((y : E) - c)) ≤
      ∑' y : L, ENNReal.ofReal (gaussWeight s (y : E)) := by
  have h : ∑' y : L, ENNReal.ofReal (Cslib.Crypto.DiscreteGaussian.gaussianFunction s c (y : E)) ≤
      ∑' y : L, ENNReal.ofReal (Cslib.Crypto.DiscreteGaussian.gaussianFunction s 0 (y : E)) :=
    Cslib.Crypto.DiscreteGaussian.shiftedGaussianMass_le L s hs c
  have h0 : ∀ x : E, Cslib.Crypto.DiscreteGaussian.gaussianFunction s 0 x = gaussWeight s x :=
    fun x => by simp [Cslib.Crypto.DiscreteGaussian.gaussianFunction, gaussWeight]
  simp only [h0] at h
  exact h

/-- Let $E$ be a finite-dimensional real inner product space, $L \subseteq E$ a discrete
$\mathbb{Z}$-submodule, $s > 0$, and $c \in E$. Then the series
$\sum_{y \in L} e^{-\pi \lVert y - c\rVert^2/s^2}$ is summable. -/
theorem summable_gaussWeight_sub (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ} (hs : 0 < s)
    (c : E) : Summable fun y : L ↦ gaussWeight s ((y : E) - c) := by
  refine summable_of_tsum_ofReal_ne_top (fun _ => gaussWeight_nonneg _ _)
    (ne_top_of_le_ne_top ?_ (tsum_ofReal_gaussWeight_sub_le L hs c))
  rw [← ofReal_latticeMass L hs]
  exact ENNReal.ofReal_ne_top

/-- **Shifted mass bound.** Let $E$ be a finite-dimensional real inner product space,
$L \subseteq E$ a discrete $\mathbb{Z}$-submodule, $s > 0$, and $c \in E$. Then
$\sum_{y \in L} e^{-\pi \lVert y - c\rVert^2/s^2} \le \rho_s(L)$, where
$\rho_s(L) = \sum_{y \in L} e^{-\pi \lVert y\rVert^2/s^2}$ is the Gaussian mass of $L$ (taken to be
$0$ when the series is not summable).

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 2.1, Claim 2.2, the inequality (numbering of arXiv v6)
(not read; unverified). -/
theorem tsum_gaussWeight_sub_le (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ} (hs : 0 < s)
    (c : E) : ∑' y : L, gaussWeight s ((y : E) - c) ≤ latticeMass s L := by
  rw [← ENNReal.ofReal_le_ofReal_iff (latticeMass_nonneg s L), ofReal_latticeMass L hs,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => gaussWeight_nonneg _ _)
      (summable_gaussWeight_sub L hs c)]
  exact tsum_ofReal_gaussWeight_sub_le L hs c

/-- **Monotonicity of the Gaussian mass in the parameter.** Let $E$ be a finite-dimensional real
inner product space, $L \subseteq E$ a discrete $\mathbb{Z}$-submodule, and $0 < s \le s'$. Then
$\rho_s(L) \le \rho_{s'}(L)$, where $\rho_s(L) = \sum_{y \in L} e^{-\pi \lVert y\rVert^2/s^2}$ is
the Gaussian mass of $L$. -/
theorem latticeMass_mono (L : Submodule ℤ E) [DiscreteTopology L] {s s' : ℝ} (hs : 0 < s)
    (hss' : s ≤ s') : latticeMass s L ≤ latticeMass s' L :=
  Summable.tsum_le_tsum (fun _ => gaussWeight_le_gaussWeight_of_le hs hss' _)
    (summable_gaussWeight L hs) (summable_gaussWeight L (hs.trans_le hss'))

/-- **Gaussian mass of a shrunk lattice.** Let $E$ be a finite-dimensional real inner product space,
$L \subseteq E$ a discrete $\mathbb{Z}$-submodule, $s > 0$, and $0 < c \le 1$. Then
$\rho_s(L) \le \rho_s(cL)$, where $cL = \{cy : y \in L\}$ and
$\rho_s(M) = \sum_{y \in M} e^{-\pi \lVert y\rVert^2/s^2}$ denotes the Gaussian mass of a
$\mathbb{Z}$-submodule $M$ (taken to be $0$ when the series is not summable). -/
theorem latticeMass_le_map_smul (L : Submodule ℤ E) [DiscreteTopology L] {s c : ℝ} (hs : 0 < s)
    (hc : 0 < c) (hc1 : c ≤ 1) :
    latticeMass s L ≤ latticeMass s (L.map ((c • LinearMap.id : E →ₗ[ℝ] E).restrictScalars ℤ)) := by
  rw [latticeMass_map_smul s hc.ne' L]
  exact latticeMass_mono L hs (le_div_self hs.le hc hc1)

/-- **Gaussian mass of a sublattice.** Let $E$ be a finite-dimensional real inner product space,
$L \subseteq E$ a discrete $\mathbb{Z}$-submodule, $L' \subseteq L$ a $\mathbb{Z}$-submodule, and
$s > 0$. Then $\rho_s(L') \le \rho_s(L)$, where
$\rho_s(M) = \sum_{y \in M} e^{-\pi \lVert y\rVert^2/s^2}$ denotes the Gaussian mass of a
$\mathbb{Z}$-submodule $M$ (taken to be $0$ when the series is not summable). -/
theorem latticeMass_le_of_le {L L' : Submodule ℤ E} [DiscreteTopology L] (h : L' ≤ L) {s : ℝ}
    (hs : 0 < s) : latticeMass s L' ≤ latticeMass s L := by
  have := discreteTopology_of_le h
  rw [← ENNReal.ofReal_le_ofReal_iff (latticeMass_nonneg s L), ofReal_latticeMass L' hs,
    ofReal_latticeMass L hs]
  exact tsum_comp_le_tsum_of_injective (Submodule.inclusion_injective h)
    (fun y : L => ENNReal.ofReal (gaussWeight s (y : E)))

/-! ### Orthogonal sums -/

/-- **Mass of an orthogonal sum.** Let $E$ be a finite-dimensional real inner product space,
$W \subseteq E$ a real subspace, $L_1 \subseteq W$ and $L_2 \subseteq W^\perp$ two discrete
$\mathbb{Z}$-submodules, and $s > 0$. Then $\rho_s(L_1 + L_2) = \rho_s(L_1) \rho_s(L_2)$, where
$\rho_s(M) = \sum_{y \in M} e^{-\pi \lVert y\rVert^2/s^2}$ denotes the Gaussian mass of a
$\mathbb{Z}$-submodule $M$ (taken to be $0$ when the series is not summable). -/
theorem latticeMass_orthogonal_sup {L₁ L₂ : Submodule ℤ E} [DiscreteTopology L₁]
    [DiscreteTopology L₂] {W : Submodule ℝ E} (h₁ : L₁ ≤ W.restrictScalars ℤ)
    (h₂ : L₂ ≤ Wᗮ.restrictScalars ℤ) {s : ℝ} (hs : 0 < s) :
    latticeMass s (L₁ ⊔ L₂) = latticeMass s L₁ * latticeMass s L₂ := by
  have horth : ∀ a ∈ L₁, ∀ b ∈ L₂, ⟪a, b⟫ = 0 := fun a ha b hb =>
    Submodule.inner_right_of_mem_orthogonal (K := W) (h₁ ha) (h₂ hb)
  let F : L₁ × L₂ → ↥(L₁ ⊔ L₂) := fun p =>
    ⟨(p.1 : E) + p.2, Submodule.add_mem_sup p.1.2 p.2.2⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h' : (a : E) + b = a' + b' := congrArg Subtype.val h
      have hmem1 : (a : E) - a' ∈ W := W.sub_mem (h₁ a.2) (h₁ a'.2)
      have hmem2 : (a : E) - a' ∈ Wᗮ := by
        have he : (a : E) - a' = b' - b := by
          rw [sub_eq_sub_iff_add_eq_add, h', add_comm]
        rw [he]
        exact Wᗮ.sub_mem (h₂ b'.2) (h₂ b.2)
      have h0 : (a : E) - a' = 0 :=
        inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hmem1 hmem2)
      have ha : a = a' := Subtype.ext (sub_eq_zero.mp h0)
      subst ha
      have hb : b = b' := Subtype.ext (add_left_cancel h')
      subst hb
      rfl
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩
  have hfac : ∀ p : L₁ × L₂, ENNReal.ofReal (gaussWeight s ((F p : E))) =
      ENNReal.ofReal (gaussWeight s (p.1 : E)) * ENNReal.ofReal (gaussWeight s (p.2 : E)) := by
    rintro ⟨a, b⟩
    rw [← ENNReal.ofReal_mul (gaussWeight_nonneg _ _)]
    exact congrArg ENNReal.ofReal (gaussWeight_add_of_inner_eq_zero s (horth a a.2 b b.2))
  have hE : ∑' x : ↥(L₁ ⊔ L₂), ENNReal.ofReal (gaussWeight s (x : E)) =
      (∑' a : L₁, ENNReal.ofReal (gaussWeight s (a : E))) *
        ∑' b : L₂, ENNReal.ofReal (gaussWeight s (b : E)) := by
    calc ∑' x : ↥(L₁ ⊔ L₂), ENNReal.ofReal (gaussWeight s (x : E))
        = ∑' p : L₁ × L₂, ENNReal.ofReal (gaussWeight s ((F p : E))) :=
          ((Equiv.ofBijective F hF).tsum_eq
            (fun x : ↥(L₁ ⊔ L₂) => ENNReal.ofReal (gaussWeight s (x : E)))).symm
      _ = ∑' p : L₁ × L₂, ENNReal.ofReal (gaussWeight s (p.1 : E)) *
            ENNReal.ofReal (gaussWeight s (p.2 : E)) := tsum_congr hfac
      _ = ∑' a : L₁, ∑' b : L₂, ENNReal.ofReal (gaussWeight s (a : E)) *
            ENNReal.ofReal (gaussWeight s (b : E)) :=
          tsum_prod (f := fun (a : L₁) (b : L₂) =>
            ENNReal.ofReal (gaussWeight s (a : E)) * ENNReal.ofReal (gaussWeight s (b : E)))
      _ = _ := by simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  have hsum : Summable fun x : ↥(L₁ ⊔ L₂) => gaussWeight s (x : E) := by
    refine summable_of_tsum_ofReal_ne_top (fun _ => gaussWeight_nonneg _ _) ?_
    rw [hE, ← ofReal_latticeMass L₁ hs, ← ofReal_latticeMass L₂ hs]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [← ofReal_latticeMass L₁ hs, ← ofReal_latticeMass L₂ hs,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => gaussWeight_nonneg _ _) hsum,
    ← ENNReal.ofReal_mul (latticeMass_nonneg s L₁)] at hE
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => gaussWeight_nonneg _ _)
    (mul_nonneg (latticeMass_nonneg s L₁) (latticeMass_nonneg s L₂))).mp hE

/-! ### Primitive sublattices and quotient lattices -/

/-- **Gaussian mass of a lattice and its quotient.** Let $E$ be a finite-dimensional real inner
product space, $L \subseteq E$ a discrete $\mathbb{Z}$-submodule, $L'$ a $\mathbb{Z}$-submodule
primitive in $L$, where $L'$ is primitive in $L$ when $L' \subseteq L$ and every point of $L$ in the
real span of $L'$ lies in $L'$, and $s > 0$; let $W = \operatorname{span}_{\mathbb{R}} L'$ and let
$P$ be the orthogonal projection of $E$ onto the orthogonal complement $W^\perp$. Then
$\rho_s(L) \le \rho_s(L') \rho_s(L/L')$ for the quotient lattice $L/L' = P(L)$, where
$\rho_s(M) = \sum_{y \in M} e^{-\pi \lVert y\rVert^2/s^2}$ denotes the Gaussian mass of a
$\mathbb{Z}$-submodule $M$ (taken to be $0$ when the series is not summable).

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 2.1, Lemma 2.3, the inequality (numbering of arXiv v6)
(not read; unverified). -/
theorem latticeMass_le_mul_quotLattice {L L' : Submodule ℤ E} [DiscreteTopology L]
    (hp : IsPrimitive L L') {s : ℝ} (hs : 0 < s) :
    latticeMass s L ≤ latticeMass s L' * latticeMass s (quotLattice L L') := by
  have : DiscreteTopology L' := discreteTopology_of_le hp.1
  have : DiscreteTopology (quotLattice L L') := discreteTopology_quotLattice hp
  have hQsum := summable_gaussWeight (quotLattice L L') hs
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℝ E, Submodule.span ℝ (L' : Set E) = W := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : E →L[ℝ] E, Wᗮ.starProjection = P := ⟨_, rfl⟩
  have hQdef : quotLattice L L' = L.map (P.toLinearMap.restrictScalars ℤ) := by
    change L.map ((Submodule.span ℝ (L' : Set E))ᗮ.starProjection.toLinearMap.restrictScalars ℤ)
      = _
    rw [hW, hP]
  rw [hQdef] at hQsum ⊢
  generalize hQ : L.map (P.toLinearMap.restrictScalars ℤ) = Q at hQsum ⊢
  -- Facts about the orthogonal projection `P` onto `Wᗮ`.
  have hPmem : ∀ x : E, P x ∈ Wᗮ := fun x => by
    rw [← hP]
    exact Wᗮ.starProjection_apply_mem x
  have hsubW : ∀ x : E, x - P x ∈ W := fun x => by
    rw [← hP]
    have h := Submodule.sub_starProjection_mem_orthogonal (K := Wᗮ) x
    rwa [Submodule.orthogonal_orthogonal (K := W)] at h
  have hsplit : ∀ x : E, gaussWeight s x = gaussWeight s (x - P x) * gaussWeight s (P x) :=
    fun x => by
      have h := gaussWeight_add_of_inner_eq_zero s
        (Submodule.inner_right_of_mem_orthogonal (hsubW x) (hPmem x))
      rwa [sub_add_cancel] at h
  have hfib : ∀ y ∈ L, ∀ z ∈ L, P y = P z → y - z ∈ L' := fun y hy z hz h =>
    (starProjection_eq_zero_iff_of_isPrimitive hp (L.sub_mem hy hz)).mp
      (by rw [hW, hP, map_sub, h, sub_self])
  -- Facts about the quotient lattice `Q`.
  have hQmem : ∀ y ∈ L, P y ∈ Q := fun y hy => by
    rw [← hQ]
    exact Submodule.mem_map.mpr ⟨y, hy, rfl⟩
  have hQ' : ∀ q ∈ Q, ∃ y ∈ L, P y = q := fun q hq => by
    rw [← hQ] at hq
    obtain ⟨y, hy, hyq⟩ := Submodule.mem_map.mp hq
    exact ⟨y, hy, hyq⟩
  -- The coset decomposition of `L` along the fibers of `y ↦ P y`.
  let φ : L → Q := fun y => ⟨P y, hQmem _ y.2⟩
  have key : ∀ q : Q, ∑' y : φ ⁻¹' {q}, ENNReal.ofReal (gaussWeight s ((y : L) : E)) ≤
      (∑' z : L', ENNReal.ofReal (gaussWeight s (z : E))) *
        ENNReal.ofReal (gaussWeight s (q : E)) := by
    intro q
    obtain ⟨t, ht, htq⟩ := hQ' q q.2
    have hmem : ∀ y : φ ⁻¹' {q}, ((y : L) : E) - t ∈ L' := fun y => by
      have hy : P ((y : L) : E) = q := congrArg Subtype.val (show φ y = q from y.2)
      exact hfib _ (y : L).2 _ ht (hy.trans htq.symm)
    let ψ : φ ⁻¹' {q} → L' := fun y => ⟨((y : L) : E) - t, hmem y⟩
    have hψ : Function.Injective ψ := fun y₁ y₂ h => by
      have h' : ((y₁ : L) : E) - t = ((y₂ : L) : E) - t := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext (sub_left_inj.mp h'))
    have hfy : ∀ y : φ ⁻¹' {q}, ENNReal.ofReal (gaussWeight s ((y : L) : E)) =
        ENNReal.ofReal (gaussWeight s (((ψ y : L') : E) - ((q : E) - t))) *
          ENNReal.ofReal (gaussWeight s (q : E)) := by
      intro y
      have hy : P ((y : L) : E) = q := congrArg Subtype.val (show φ y = q from y.2)
      have he : ((ψ y : L') : E) - ((q : E) - t) = ((y : L) : E) - P ((y : L) : E) := by
        rw [hy]
        change ((y : L) : E) - t - ((q : E) - t) = ((y : L) : E) - q
        abel
      rw [he, ← ENNReal.ofReal_mul (gaussWeight_nonneg _ _), ← hy, ← hsplit]
    calc ∑' y : φ ⁻¹' {q}, ENNReal.ofReal (gaussWeight s ((y : L) : E))
        = ∑' y : φ ⁻¹' {q}, ENNReal.ofReal (gaussWeight s (((ψ y : L') : E) - ((q : E) - t))) *
            ENNReal.ofReal (gaussWeight s (q : E)) := tsum_congr hfy
      _ ≤ ∑' z : L', ENNReal.ofReal (gaussWeight s ((z : E) - ((q : E) - t))) *
            ENNReal.ofReal (gaussWeight s (q : E)) :=
          tsum_comp_le_tsum_of_injective hψ (fun z : L' =>
            ENNReal.ofReal (gaussWeight s ((z : E) - ((q : E) - t))) *
              ENNReal.ofReal (gaussWeight s (q : E)))
      _ = (∑' z : L', ENNReal.ofReal (gaussWeight s ((z : E) - ((q : E) - t)))) *
            ENNReal.ofReal (gaussWeight s (q : E)) := ENNReal.tsum_mul_right
      _ ≤ (∑' z : L', ENNReal.ofReal (gaussWeight s (z : E))) *
            ENNReal.ofReal (gaussWeight s (q : E)) :=
          mul_le_mul_of_nonneg_right (tsum_ofReal_gaussWeight_sub_le L' hs _) (by positivity)
  have hmain : ∑' y : L, ENNReal.ofReal (gaussWeight s (y : E)) ≤
      (∑' z : L', ENNReal.ofReal (gaussWeight s (z : E))) *
        ∑' q : Q, ENNReal.ofReal (gaussWeight s (q : E)) := by
    rw [← tsum_fiberwise (fun y : L => ENNReal.ofReal (gaussWeight s (y : E))) φ,
      ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum (Pi.le_def.mpr key)
  have hQm : ENNReal.ofReal (latticeMass s Q) =
      ∑' q : Q, ENNReal.ofReal (gaussWeight s (q : E)) :=
    ENNReal.ofReal_tsum_of_nonneg (fun _ => gaussWeight_nonneg _ _) hQsum
  rw [← ofReal_latticeMass L hs, ← ofReal_latticeMass L' hs, ← hQm,
    ← ENNReal.ofReal_mul (latticeMass_nonneg s L')] at hmain
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (latticeMass_nonneg s L') (latticeMass_nonneg s Q))).mp hmain

end MathlibExt.GeometryOfNumbers
