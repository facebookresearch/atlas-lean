/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Viscosity solutions and hyperbolic motions: a new PDE method for the N-body problem

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Analysis.ViscositySolutions` —
annals_viscosity_solutions (manifest `manifests/problems/annals_viscosity_solutions.toml`,
rev 1, submitter David Ledvinka, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Analysis.ViscositySolutionsWanted` namespace.
The wanted theorem has since been proved and moved with its definitions. Mathematical
statements are unchanged. Source: E. Maderna and A. Venturelli, `Viscosity solutions and hyperbolic motions: a new PDE method for the N-body problem`, Annals of Math, 192 (2) 2020. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2020-192-2-ViscositySolutions.lean
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Asymptotics
import MathlibExt.Analysis.HyperbolicMotions.Regularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Analysis.ViscositySolutionsWanted
/-!
# Main Statement from Viscosity solutions and hyperbolic motions:
# a new PDE method for the N-body problem

We formalise the statement of the main result from E. Maderna and A. Venturelli,
`Viscosity solutions and hyperbolic motions: a new PDE method for the N-body problem`,
Annals of Math, 192 (2) 2020.

In a finite-dimensional real inner product space of dimension at least two, take any
number of bodies with positive masses, an initial configuration `x₀`, a collision-free
configuration `a` of unit mass-weighted norm, and `h > 0`. There are a solution `x`
starting at `x₀` and an error `o(t)` sublinear at positive infinity such that `x` has
no collisions at positive times and `x(t) = √(2h) t a + o(t)` for `t ≥ 0`. The proof uses
coordinates scaled by the square roots of the masses.
-/

set_option autoImplicit false

namespace ViscositySolutions

open Filter Gradient Real Set

/- Let `E` be a Euclidean Space. -/
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {N : ℕ}

local notation "ℝᴺ" => Fin N → ℝ

local notation "Eᴺ" => EuclideanSpace E (Fin N)

section Definitions

/-- **Mutual distances.** For a configuration $x = (x_1, \dots, x_N) \in E^N$ of $N$ points in a
finite-dimensional real inner product space $E$ and indices $i, j$, the mutual distance of the
$i$-th and $j$-th points is $r_{ij}(x) = \lVert x_i - x_j \rVert$. -/
def r (x : Eᴺ) (i j : Fin N) : ℝ := dist (x i) (x j)

/-- Given masses `m : ℝᴺ`, `x : Eᴺ` we define the norm of `x` with respect to the mass scalar
product by `‖x‖ₘ := √(∑ i, mᵢ * ‖xᵢ‖²)`. -/
noncomputable
def weightedNorm (m : ℝᴺ) (x : Eᴺ) : ℝ := sqrt (∑ i, m i * ‖x i‖ ^ 2)

/-- Given masses `m : ℝᴺ`, `f : Eᴺ → ℝ` we define the gradient of `f` with respect to the mass
scalar product by `(∇ₘ f x)ᵢ := mᵢ⁻¹ • (∇ f x)ᵢ` (so that `∇ₘ f x` is the unique vector such that
for any `v : Eᴺ`, `Df(x)(v) = ∑ i, ⟨∇f(x)ᵢ, vᵢ⟩ = ∑ i, mᵢ ⟨∇ₘf(x)ᵢ, vᵢ⟩ = ⟨∇ₘf(x),v⟩ₘ`). -/
noncomputable
def weightedGrad (m : ℝᴺ) (f : Eᴺ → ℝ) (x : Eᴺ) : Eᴺ where
  ofLp i := (m i)⁻¹ • (∇ f x) i

@[inherit_doc] notation "‖" x "‖_["m"]" => weightedNorm m x

@[inherit_doc] notation "∇_["m"]" => weightedGrad m

/-- We define the `Newtonian potential` by the formula:

`U(x) := ∑ i < j, mᵢ * mⱼ * rᵢⱼ⁻¹`. -/
noncomputable
def U (m : ℝᴺ) (x : Eᴺ) : ℝ := ∑ j, ∑ i < j, m i * m j * (r x i j)⁻¹

/-- **Configurations without collisions.** A configuration $x = (x_1, \dots, x_N) \in E^N$ of
$N$ points in a finite-dimensional real inner product space $E$ is without collisions if
$r_{ij}(x) = \lVert x_i - x_j \rVert \neq 0$ for all $i \neq j$. -/
def WithoutCollisions (x : Eᴺ) : Prop := ∀ i j, i ≠ j → r x i j ≠ 0

/-- **Solutions of the $N$-body problem.** Let $E$ be a finite-dimensional real inner product
space, let $N$ be a natural number, give $E^N$ the inner product
$\langle u, v \rangle = \sum_i \langle u_i, v_i \rangle$, and let
$m = (m_1, \dots, m_N) \in \mathbb{R}^N$ be masses. Let
$U(y) = \sum_{i < j} m_i m_j \lVert y_i - y_j \rVert^{-1}$ be the Newtonian potential on $E^N$,
and for $f : E^N \to \mathbb{R}$ let $\nabla_m f(y) \in E^N$ be the mass-weighted gradient, with
components $(\nabla_m f(y))_i = m_i^{-1} (\nabla f(y))_i$, where $\nabla f$ is the gradient of $f$.
A curve $x : \mathbb{R} \to E^N$ is a solution of the $N$-body problem with masses $m$ if $x$ is
$C^2$ on $(0, \infty)$, $x$ is continuous at $0$, and $x''(t) = \nabla_m U(x(t))$ for every
$t > 0$.

In the formalization $0^{-1} = 0$, so a collision term contributes $0$ to $U$ and a zero mass
gives a zero component of $\nabla_m f$. Moreover $\nabla f(y) = 0$ at every point $y$ where $f$
is not differentiable; for instance, a curve that stays at a collision with $x'' = 0$ can be a
solution in this sense. -/
structure IsNBodySolution (m : ℝᴺ) (x : ℝ → Eᴺ) where
  contDiff : ContDiffOn ℝ 2 x (Ioi 0)
  continuousAt_zero : ContinuousAt x 0
  eq : ∀ t > 0, iteratedDeriv 2 x t = ∇_[m] (U m) (x t)

end Definitions

open HyperbolicMotions
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

private abbrev Pair (n : ℕ) := (j : Fin n) × ↥(Finset.Iio j)

private def scale (s : ℝᴺ) : Eᴺ →L[ℝ] Eᴺ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z ↦ WithLp.toLp 2 fun i ↦ s i • z i
    map_add' := by intros; ext i; simp [smul_add]
    map_smul' := by intro c z; ext i; exact smul_comm (s i) c (z i) }

private def physical (m : ℝᴺ) : Eᴺ →L[ℝ] Eᴺ := scale fun i ↦ (√(m i))⁻¹

private def scaled (m : ℝᴺ) : Eᴺ →L[ℝ] Eᴺ := scale fun i ↦ √(m i)

private lemma physical_scaled {m : ℝᴺ} (hm : ∀ i, 0 < m i) (z : Eᴺ) :
    physical m (scaled m z) = z := by
  ext i
  exact inv_smul_smul₀ (sqrt_pos_of_pos (hm i)).ne' (z i)

private def separation (m : ℝᴺ) (p : Pair N) : Eᴺ →L[ℝ] E :=
  (m p.2 * m p.1)⁻¹ • (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ E) p.2) -
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ E) p.1).comp (physical m))

private lemma separation_apply (m : ℝᴺ) (p : Pair N) (z : Eᴺ) :
    separation m p z = (m p.2 * m p.1)⁻¹ • (physical m z p.2 - physical m z p.1) := rfl

private lemma separated_iff {m : ℝᴺ} (hm : ∀ i, 0 < m i) (z : Eᴺ) :
    WithoutCollisions (physical m z) ↔ ∀ p, separation m p z ≠ 0 := by
  constructor
  · intro h p
    have hp := Finset.mem_Iio.mp p.2.property
    rw [separation_apply]
    exact smul_ne_zero (inv_ne_zero (mul_ne_zero (hm _).ne' (hm _).ne'))
      (sub_ne_zero.mpr (dist_ne_zero.mp (h _ _ hp.ne)))
  · intro h i j hij
    have aux (i j : Fin N) (he : i < j) : physical m z i ≠ physical m z j := by
      intro e
      apply h ⟨j, ⟨i, Finset.mem_Iio.mpr he⟩⟩
      rw [separation_apply]
      simp [e]
    exact dist_ne_zero.mpr ((lt_or_gt_of_ne hij).elim (aux i j) (fun h ↦ (aux j i h).symm))

omit [FiniteDimensional ℝ E] in
private lemma direction_nc {a : Eᴺ} (ha : WithoutCollisions a) {s : ℝ} (hs : 0 < s) :
    WithoutCollisions (s • a) := by
  intro i j hij
  rw [r, dist_eq_norm, PiLp.smul_apply, PiLp.smul_apply, ← smul_sub, norm_ne_zero_iff]
  exact smul_ne_zero hs.ne' (sub_ne_zero.mpr (dist_ne_zero.mp (ha _ _ hij)))

private lemma potential_eq {m : ℝᴺ} (hm : ∀ i, 0 < m i) (z : Eᴺ)
    (hz : WithoutCollisions (physical m z)) :
    0 ≤ U m (physical m z) ∧ ENNReal.ofReal (U m (physical m z)) = potential (separation m) z := by
  have hn (j i : Fin N) : 0 ≤ m i * m j * (r (physical m z) i j)⁻¹ :=
    mul_nonneg (mul_pos (hm i) (hm j)).le (inv_nonneg.mpr dist_nonneg)
  have hj (j : Fin N) := Finset.sum_nonneg (s := Finset.Iio j) (fun i _ ↦ hn j i)
  refine ⟨Finset.sum_nonneg (fun j _ ↦ hj j), ?_⟩
  rw [U, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hj j), potential, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hn j i), ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he := (separated_iff hm z).mp hz ⟨j, i⟩
  rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr he),
    separation_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos (hm _) (hm _))),
    mul_inv, inv_inv, r, dist_eq_norm]

private lemma isOpen_free (m : ℝᴺ) (hm : ∀ i, 0 < m i) :
    IsOpen {z : Eᴺ | WithoutCollisions (physical m z)} := by
  simp only [separated_iff hm, ofPred_forall]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_ne_fun (separation m p).continuous continuous_const

omit [FiniteDimensional ℝ E] in
private lemma smooth_U (m : ℝᴺ) {z : Eᴺ} (hz : WithoutCollisions z) : ContDiffAt ℝ 1 (U m) z := by
  unfold U
  refine ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun i hi ↦ contDiffAt_const.mul ?_
  have he := hz i j (Finset.mem_Iio.mp hi).ne
  simp only [r, dist_eq_norm, norm_ne_zero_iff] at he ⊢
  have hf : ContDiffAt ℝ 1 (fun x : Eᴺ ↦ x i - x j) z :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ E) i).contDiff.contDiffAt.sub
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ E) j).contDiff.contDiffAt
  exact (hf.norm ℝ he).inv (norm_ne_zero_iff.mpr he)

private lemma shift_exists (hE : 2 ≤ Module.finrank ℝ E) {m : ℝᴺ} (hm : ∀ i, 0 < m i)
    (a : Eᴺ) (ha : weightedNorm m a = 1) : Nonempty (Shift (separation (E := E) m)) := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := by
    by_contra h
    rw [weightedNorm, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, sqrt_zero] at ha
    exact zero_ne_one ha
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ m hne
  obtain ⟨A⟩ := exists_plane hE
  let d (i : Fin N) : ℝ := i.val * m k ^ 2
  let D : ℂ →L[ℝ] Eᴺ := LinearMap.toContinuousLinearMap {
    toFun := fun y ↦ WithLp.toLp 2 fun i ↦ d i • A y
    map_add' := by intros; ext i; simp [smul_add]
    map_smul' := by
      intro c z
      ext i
      change d i • A (c • z) = c • d i • A z
      rw [map_smul, smul_comm (d i) c] }
  refine ⟨A, (scaled m).comp D, fun p ↦ (m p.2 * m p.1)⁻¹ * (d p.2 - d p.1),
    fun p ↦ ?_, fun p y ↦ ?_⟩
  · have hp : (p.2.val.val : ℝ) + 1 ≤ p.1.val := by
      exact_mod_cast (show p.2.val.val + 1 ≤ p.1.val from Finset.mem_Iio.mp p.2.property)
    have hle : m p.2 * m p.1 ≤ m k ^ 2 := by
      rw [sq]
      exact mul_le_mul (hk _ (Finset.mem_univ _)) (hk _ (Finset.mem_univ _)) (hm _).le (hm _).le
    rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos (hm _) (hm _))),
      le_inv_mul_iff₀ (mul_pos (hm _) (hm _)), mul_one]
    apply hle.trans
    rw [abs_sub_comm]
    apply le_trans _ (le_abs_self _)
    unfold d
    nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (m k))]
  · rw [separation_apply, ContinuousLinearMap.comp_apply, physical_scaled hm]
    change _ • (d p.2 • A y - d p.1 • A y) = _
    rw [← sub_smul, smul_smul]

private lemma gradient_transform {m : ℝᴺ} (hm : ∀ i, 0 < m i) {z : Eᴺ}
    (hz : WithoutCollisions (physical m z)) :
    physical m (∇ (U m ∘ physical m) z) = weightedGrad m (U m) (physical m z) := by
  have he : ∇ (U m ∘ physical m) z = physical m (∇ (U m) (physical m z)) := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_gradient_left, fderiv_comp z ((smooth_U m hz).differentiableAt one_ne_zero)
      (physical m).differentiableAt, (physical m).fderiv, ContinuousLinearMap.comp_apply,
      ← inner_gradient_left, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪_, (√(m i))⁻¹ • w i⟫ = ⟪(√(m i))⁻¹ • _, w i⟫
    rw [real_inner_smul_right, real_inner_smul_left]
  rw [he]
  ext i
  change (√(m i))⁻¹ • (√(m i))⁻¹ • (∇ (U m) (physical m z)) i = (m i)⁻¹ • _
  rw [smul_smul, ← sq, inv_pow, sq_sqrt (hm i).le]

omit [FiniteDimensional ℝ E] in
private lemma acceleration (T : Eᴺ →L[ℝ] Eᴺ) {y : ℝ → Eᴺ} (hy : ContDiffOn ℝ 2 y (Ioi 0))
    {t : ℝ} (ht : 0 < t) : iteratedDeriv 2 (T ∘ y) t = T (iteratedDeriv 2 y t) := by
  have hd : deriv (T ∘ y) =ᶠ[𝓝 t] T ∘ deriv y := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have he := (hy.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hs)
    exact (T.hasFDerivAt.comp_hasDerivAt s he.hasDerivAt).deriv
  have h' : ContDiffOn ℝ 1 (deriv y) (Ioi 0) := hy.deriv_of_isOpen isOpen_Ioi le_rfl
  have he := (h'.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds ht)
  rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ,
    iteratedDeriv_one, hd.deriv_eq]
  exact (T.hasFDerivAt.comp_hasDerivAt t he.hasDerivAt).deriv

end

/--
**Maderna–Venturelli theorem on hyperbolic motions.** Let $E$ be a finite-dimensional real
inner product space of dimension at least $2$, let $N$ be a natural number, and let
$m = (m_1, \dots, m_N)$ be positive masses. Let $x_0 \in E^N$, let $a \in E^N$ be a configuration
without collisions with $\lVert a \rVert_m = 1$, where
$\lVert a \rVert_m = \bigl(\sum_i m_i \lVert a_i \rVert^2\bigr)^{1/2}$, and let $h > 0$. Then
there are a solution $x : \mathbb{R} \to E^N$ of the $N$-body problem with masses $m$ and a
function $\varepsilon : \mathbb{R} \to E^N$ with $\lVert \varepsilon(t) \rVert / t \to 0$ as
$t \to \infty$ such that $x(0) = x_0$, the configuration $x(t)$ is without collisions for every
$t > 0$, and $x(t) = \sqrt{2h}\, t\, a + \varepsilon(t)$ for every $t \ge 0$.

Source: E. Maderna and A. Venturelli, `Viscosity solutions and hyperbolic motions: a new PDE method for the N-body problem`, Annals of Math, 192 (2) 2020. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2020-192-2-ViscositySolutions.lean Via leanprover/lean-eval@38361be, problem `annals_viscosity_solutions`.
-/
public theorem theorem_1_1 (hE : 2 ≤ Module.finrank ℝ E) (m : ℝᴺ) (hm : ∀ i, 0 < m i)
    (x₀ a : Eᴺ) (a_nc : WithoutCollisions a) (a_norm : ‖a‖_[m] = 1) (h : ℝ) (h_pos : h > 0) :
    ∃ x : ℝ → Eᴺ, ∃ o : ℝ → Eᴺ, (o =o[atTop] fun t ↦ t) ∧ x 0 = x₀ ∧
      IsNBodySolution m x ∧ (∀ t > 0, WithoutCollisions (x t)) ∧
        ∀ t ≥ 0, x t = (sqrt (2 * h) * t) • a + o t := by
  obtain ⟨P⟩ := shift_exists hE hm a a_norm
  let v := scaled m (√(2 * h) • a)
  have hv : ∀ p, separation m p v ≠ 0 := by
    apply (separated_iff hm v).mp
    unfold v
    rw [physical_scaled hm]
    exact direction_nc a_nc (by positivity)
  have ho := isOpen_free (E := E) m hm
  have hV : ContDiffOn ℝ 1 (U m ∘ physical m) {z : Eᴺ | WithoutCollisions (physical m z)} := by
    exact ho.contDiffOn_iff.mpr fun z hz ↦ (smooth_U m hz).comp z
      (physical (E := E) m).contDiff.contDiffAt
  obtain ⟨y, h0, hy, hl, hs, hd, he⟩ := exists_trajectory P (scaled m x₀) v hv ho
    (separated_iff hm) hV (potential_eq hm)
  refine ⟨physical m ∘ y, fun t ↦ physical m (y t - t • v),
    ((physical m).isBigO_comp _ _).trans_isLittleO hl, ?_, ⟨?_, ?_, ?_⟩, hs, ?_⟩
  · simp only [Function.comp_apply, h0, physical_scaled hm]
  · exact (physical m).contDiff.comp_contDiffOn hd
  · exact ((physical m).continuous.comp hy).continuousAt
  · intro t ht
    rw [acceleration _ hd ht, he t ht]
    exact gradient_transform hm (hs t ht)
  · intro t _
    dsimp only [v, Function.comp_apply]
    rw [map_sub, map_smul, physical_scaled hm, smul_smul, mul_comm t]
    abel

end ViscositySolutions

end MathlibExt.Analysis.ViscositySolutionsWanted
