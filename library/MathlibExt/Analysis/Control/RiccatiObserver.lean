/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.LinearAlgebra.Matrix.SchurStrictPositivity

/-!
# A Riccati-inequality observer for systems with a Lipschitz nonlinearity

Consider the system `ẋ = A x + G f(H x)` with measured output `y = C x`, where
`A ∈ ℝ^{n_x × n_x}`, `G ∈ ℝ^{n_x × n_f}`, `H ∈ ℝ^{k × n_x}`, `C ∈ ℝ^{n_y × n_x}` and
`f : ℝ^k → ℝ^{n_f}`. Niazi and Johansson (CDC 2022) estimate its state with the observer

  `ż = M z + (M L + J) y + N G f(v)`,   `v = H x̂ + K (y - C x̂)`,   `x̂ = z + L y`,

where `J, L ∈ ℝ^{n_x × n_y}` and `K ∈ ℝ^{k × n_y}` are gains, `M = A - L C A - J C` and
`N = 1 - L C` (`field`, `estimate`, `observerArgument`). The error `e = x - x̂` obeys
`ė = M e + N G (f(H x) - f(v))` (`hasDerivWithinAt_error`), and `H x - v = (H - K C) e`
(`mulVec_sub_observerArgument`).

Suppose `‖f(H x(t)) - f(v(t))‖_V² ≤ ‖(H - K C) e(t)‖_W²` for all `t ≥ 0`, where
`‖a‖_V² = aᵀ V a` and `‖b‖_W² = bᵀ W b`, the weight `V` is positive definite and `W` is any square
matrix. If `P` is positive semidefinite and the algebraic Riccati inequality

  `Mᵀ P + P M + P N G V⁻¹ Gᵀ Nᵀ P + (H - K C)ᵀ W (H - K C) ≺ 0`

holds (`riccatiMatrix`), then `e(t) → 0` (`tendsto_error_of_riccatiMatrix`, the source's
Theorem 3; with `V = 1` and `W = ℓ² 1` it is Theorem 1, `tendsto_error_of_lipschitz`). The proof
is a quadratic Lyapunov argument for a linear system driven by a quadratically constrained input
(`tendsto_zero_of_quadratic_constraint`). The source assumes `P` positive definite (and, in
Theorem 3, `W` positive definite); its Theorems 1 and 3 are the special cases. For positive
definite `V` and `W` and a symmetric invertible `P`, with `J = P⁻¹ S` and `L = P⁻¹ R`, the Riccati
inequality holds iff some positive definite `Q` satisfies two linear matrix inequalities in `P`,
`Q`, `K`, `R`, `S` (`neg_riccatiMatrix_inv_mul_posDef_iff`; the source's Corollary 3.1, for
positive definite `P`, is the special case); with `V = 1`, `W = ℓ² 1` and `ℓ ≠ 0` this generalizes
Corollary 1.1, stated for `ℓ > 0` (`neg_riccatiMatrix_one_smul_one_inv_mul_posDef_iff`). The
source's bound (13),
`‖f(H x(t)) - f(v(t))‖² ≤ ℓ² ‖(H - K C) e(t)‖²`, holds at time `t` when
`‖f(H a) - f(H b)‖² ≤ ℓ² ‖H (a - b)‖²` for all `a, b ∈ X`, `x(t) ∈ X` and `v(t) ∈ H(X)`
(`lipschitz_bound_of_mem`); its weighted form above holds at time `t` when
`‖f(H a) - f(H b)‖_V² ≤ ‖H (a - b)‖_W²` for all `a, b ∈ X`, `x(t) ∈ X` and `v(t) ∈ H(X)`
(`weighted_bound_of_mem`). Both lemmas need `v(t) ∈ H(X)` as well as `x(t) ∈ X`.
`riccati_inequality_observer` collects these statements.

## Conventions

Vectors are functions `ι → ℝ` on finite index types, so `‖·‖` on them is the sup norm. The
Euclidean and weighted norms of the source therefore appear squared, as dot products:
`‖a‖² = a ⬝ᵥ a`, `‖a‖_V² = a ⬝ᵥ V *ᵥ a` and `‖b‖_W² = b ⬝ᵥ W *ᵥ b`, and a bound `‖a‖ ≤ ℓ ‖b‖`
with `ℓ ≥ 0` is written `a ⬝ᵥ a ≤ ℓ² (b ⬝ᵥ b)`. A matrix `Y` is negative definite (`Y ≺ 0`) when
`-Y` is positive definite (`(-Y).PosDef`) and negative semidefinite when `-Y` is positive
semidefinite. Solutions are forward solutions on `[0, ∞)`, `IsIntegralCurveOn _ _ (Set.Ici 0)`;
the theorems do not construct them.

## References

* M. U. B. Niazi and K. H. Johansson, *Observer Design for the State Estimation of Epidemic
  Processes*, 2022 IEEE 61st Conference on Decision and Control (CDC), 2022, 4325–4332,
  doi:10.1109/CDC51059.2022.9993275; preprint arXiv:2207.11977. Section V, Theorems 1 and 3,
  Corollaries 1.1 and 3.1, Lemma 2.
-/

@[expose] public section

open Matrix Set Filter
open scoped Topology

namespace MathlibExt.Analysis.Control.RiccatiObserver

/-! ### Helpers -/

-- For a symmetric matrix `S`, `x ⬝ᵥ S y = (S x) ⬝ᵥ y`.
private theorem dotProduct_mulVec_of_symm {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : Sᵀ = S) (x y : n → ℝ) : x ⬝ᵥ (S *ᵥ y) = (S *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS]

-- Moving a rectangular matrix across the dot product: `x ⬝ᵥ A y = (Aᵀ x) ⬝ᵥ y`.
private theorem dotProduct_mulVec_eq_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : m → ℝ) (y : n → ℝ) : x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose]

-- A real positive definite matrix is symmetric.
private theorem PosDef.transpose_eq {n : Type*} {P : Matrix n n ℝ} (hP : P.PosDef) : Pᵀ = P := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq

-- A constant matrix commutes with the derivative.
private theorem hasDerivWithinAt_mulVec {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    {u : ℝ → n → ℝ} {u' : n → ℝ} {s : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun τ => A *ᵥ u τ) (A *ᵥ u') s t := by
  refine hasDerivWithinAt_pi.2 fun i => ?_
  simp only [mulVec, dotProduct]
  exact HasDerivWithinAt.fun_sum fun j _ => (hasDerivWithinAt_pi.1 hu j).const_mul (A i j)

-- The product rule for the dot product of two curves.
private theorem hasDerivWithinAt_dotProduct {n : Type*} [Fintype n] {u v : ℝ → n → ℝ}
    {u' v' : n → ℝ} {s : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' s t)
    (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun τ => u τ ⬝ᵥ v τ) (u' ⬝ᵥ v t + u t ⬝ᵥ v') s t := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun i _ => (hasDerivWithinAt_pi.1 hu i).mul (hasDerivWithinAt_pi.1 hv i))
  simpa [dotProduct, Finset.sum_add_distrib] using h

-- Young's inequality with a positive definite weight: `2 a ⬝ᵥ w ≤ aᵀ V⁻¹ a + wᵀ V w`.
private theorem two_mul_dotProduct_le {p : Type*} [Fintype p] [DecidableEq p]
    {V : Matrix p p ℝ} (hV : V.PosDef) (a w : p → ℝ) :
    2 * (a ⬝ᵥ w) ≤ a ⬝ᵥ (V⁻¹ *ᵥ a) + w ⬝ᵥ (V *ᵥ w) := by
  have hVs : Vᵀ = V := PosDef.transpose_eq hV
  have hdet : IsUnit V.det := (isUnit_iff_isUnit_det V).1 hV.isUnit
  set b := V⁻¹ *ᵥ a with hbdef
  have hb : V *ᵥ b = a := by rw [hbdef, mulVec_mulVec, mul_nonsing_inv V hdet, one_mulVec]
  have h0 := hV.posSemidef.dotProduct_mulVec_nonneg (b - w)
  simp only [star_trivial] at h0
  have hbw : b ⬝ᵥ (V *ᵥ w) = a ⬝ᵥ w := by rw [dotProduct_mulVec_of_symm hVs, hb]
  have hexp : (b - w) ⬝ᵥ (V *ᵥ (b - w)) = b ⬝ᵥ a - 2 * (a ⬝ᵥ w) + w ⬝ᵥ (V *ᵥ w) := by
    rw [mulVec_sub, hb, sub_dotProduct, dotProduct_sub, dotProduct_sub, hbw, dotProduct_comm w a]
    ring
  have hba : b ⬝ᵥ a = a ⬝ᵥ (V⁻¹ *ᵥ a) := dotProduct_comm _ _
  linarith

-- A positive definite matrix dominates a positive multiple of the squared sup norm. The same bound
-- for `Fin p` is `CoxAsymptoticsVector.exists_pos_mul_sq_le_dotProduct_mulVec`, in the module
-- `MathlibExt.Probability.Statistics.Survival.CoxAsymptoticsVector`, too heavy an import here.
private theorem exists_pos_mul_norm_sq_le {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosDef) : ∃ c > 0, ∀ v : n → ℝ, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ (P *ᵥ v) := by
  set q : (n → ℝ) → ℝ := fun v => v ⬝ᵥ (P *ᵥ v) with hqdef
  have hq : Continuous q := continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hpos : ∀ v ≠ 0, 0 < q v := fun v hv => by simpa using hP.dotProduct_mulVec_pos hv
  have hsmul : ∀ (c : ℝ) v, q (c • v) = c ^ 2 * q v := by
    intro c v
    simp only [q, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  by_cases hne : (Metric.sphere (0 : n → ℝ) 1).Nonempty
  · obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere 0 1).exists_isMinOn hne hq.continuousOn
    have hv₀ne : v₀ ≠ 0 := by
      rintro rfl
      simp at hv₀
    refine ⟨q v₀, hpos v₀ hv₀ne, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp [q]
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : n → ℝ) 1 := by
      simp [norm_smul, hn.ne']
    have hle : q v₀ ≤ q (‖v‖⁻¹ • v) := hmin hu
    rw [hsmul] at hle
    calc q v₀ * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ ^ 2 * q v) * ‖v‖ ^ 2 := by gcongr
      _ = q v := by field_simp
  · refine ⟨1, one_pos, fun v => ?_⟩
    have hv0 : v = 0 := by
      by_contra hv
      exact hne ⟨‖v‖⁻¹ • v, by simp [norm_smul, (norm_pos_iff.2 hv).ne']⟩
    simp [hv0]

-- Every quadratic form is dominated by a positive multiple of the squared sup norm.
private theorem exists_dotProduct_mulVec_le {n : Type*} [Fintype n] (P : Matrix n n ℝ) :
    ∃ C > 0, ∀ v : n → ℝ, v ⬝ᵥ (P *ᵥ v) ≤ C * ‖v‖ ^ 2 := by
  set q : (n → ℝ) → ℝ := fun v => v ⬝ᵥ (P *ᵥ v) with hqdef
  have hq : Continuous q := continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hsmul : ∀ (c : ℝ) v, q (c • v) = c ^ 2 * q v := by
    intro c v
    simp only [q, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  by_cases hne : (Metric.sphere (0 : n → ℝ) 1).Nonempty
  · obtain ⟨v₁, -, hmax⟩ := (isCompact_sphere 0 1).exists_isMaxOn hne hq.continuousOn
    refine ⟨max (q v₁) 1, lt_max_of_lt_right one_pos, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : n → ℝ) 1 := by
      simp [norm_smul, hn.ne']
    have hle : q (‖v‖⁻¹ • v) ≤ q v₁ := hmax hu
    rw [hsmul] at hle
    calc q v = (‖v‖⁻¹ ^ 2 * q v) * ‖v‖ ^ 2 := by field_simp
      _ ≤ q v₁ * ‖v‖ ^ 2 := by gcongr
      _ ≤ max (q v₁) 1 * ‖v‖ ^ 2 := by gcongr; exact le_max_left _ _
  · refine ⟨1, one_pos, fun v => ?_⟩
    have hv0 : v = 0 := by
      by_contra hv
      exact hne ⟨‖v‖⁻¹ • v, by simp [norm_smul, (norm_pos_iff.2 hv).ne']⟩
    simp [hv0]

/-! ### The observer -/

variable {nx ny nf nk : Type*}

/-- The state estimate `x̂ = z + L y` of the observer, from its internal state `z` and the measured
output `y`, where `L` is the feedforward gain. -/
def estimate [Fintype ny] (L : Matrix nx ny ℝ) (z : nx → ℝ) (y : ny → ℝ) : nx → ℝ :=
  z + L *ᵥ y

/-- The argument `v = H x̂ + K (y - C x̂)` at which the observer evaluates the nonlinearity, where
`x̂ = z + L y` is the estimate (`estimate L z y`), `y` the measured output, `C` the output matrix,
`y - C x̂` the innovation and `K` its gain. -/
def observerArgument [Fintype nx] [Fintype ny] (H : Matrix nk nx ℝ) (C : Matrix ny nx ℝ)
    (K : Matrix nk ny ℝ) (L : Matrix nx ny ℝ) (z : nx → ℝ) (y : ny → ℝ) : nk → ℝ :=
  H *ᵥ estimate L z y + K *ᵥ (y - C *ᵥ estimate L z y)

/-- The right-hand side `ż = M z + (M L + J) y + N G f(v)` of the observer for the system
`ẋ = A x + G f(H x)` with measured output `y = C x`, where `J`, `L` and `K` are the gains,
`M = A - L C A - J C`, `N = 1 - L C` and `v = H x̂ + K (y - C x̂)` with `x̂ = z + L y`
(`observerArgument H C K L z y`). -/
def field [Fintype nx] [Fintype ny] [Fintype nf] [DecidableEq nx] (A : Matrix nx nx ℝ)
    (G : Matrix nx nf ℝ) (H : Matrix nk nx ℝ) (C : Matrix ny nx ℝ) (J L : Matrix nx ny ℝ)
    (K : Matrix nk ny ℝ) (f : (nk → ℝ) → nf → ℝ) (y : ny → ℝ) (z : nx → ℝ) : nx → ℝ :=
  (A - L * C * A - J * C) *ᵥ z + ((A - L * C * A - J * C) * L + J) *ᵥ y +
    ((1 - L * C) * G) *ᵥ f (observerArgument H C K L z y)

/-- The left side `Mᵀ P + P M + P N G V⁻¹ Gᵀ Nᵀ P + (H - K C)ᵀ W (H - K C)` of the algebraic
Riccati inequality of the observer with gains `J`, `L`, `K`, Lyapunov matrix `P` and weights `V`
and `W`, where `M = A - L C A - J C`, `N = 1 - L C` and `V⁻¹` is the inverse of `V`, taken to be
`0` when `V` is singular. For `V = 1` and `W = ℓ² 1` it is
`Mᵀ P + P M + P N G Gᵀ Nᵀ P + ℓ² (H - K C)ᵀ (H - K C)` (`riccatiMatrix_one_smul_one`). -/
noncomputable def riccatiMatrix [Fintype nx] [Fintype ny] [Fintype nf] [Fintype nk]
    [DecidableEq nx] [DecidableEq nf] (A : Matrix nx nx ℝ)
    (G : Matrix nx nf ℝ) (H : Matrix nk nx ℝ) (C : Matrix ny nx ℝ) (J L : Matrix nx ny ℝ)
    (K : Matrix nk ny ℝ) (P : Matrix nx nx ℝ) (V : Matrix nf nf ℝ) (W : Matrix nk nk ℝ) :
    Matrix nx nx ℝ :=
  (A - L * C * A - J * C)ᵀ * P + P * (A - L * C * A - J * C) +
    P * (1 - L * C) * G * V⁻¹ * Gᵀ * (1 - L * C)ᵀ * P + (H - K * C)ᵀ * W * (H - K * C)

-- With `V = 1` and `W = ℓ² 1`, `riccatiMatrix` is the left side of the source's inequality (17).
theorem riccatiMatrix_one_smul_one [Fintype nx] [Fintype ny] [Fintype nf] [Fintype nk]
    [DecidableEq nx] [DecidableEq nf] [DecidableEq nk]
    (A : Matrix nx nx ℝ) (G : Matrix nx nf ℝ) (H : Matrix nk nx ℝ) (C : Matrix ny nx ℝ)
    (J L : Matrix nx ny ℝ) (K : Matrix nk ny ℝ) (P : Matrix nx nx ℝ) (ℓ : ℝ) :
    riccatiMatrix A G H C J L K P 1 (ℓ ^ 2 • 1) =
      (A - L * C * A - J * C)ᵀ * P + P * (A - L * C * A - J * C) +
        P * (1 - L * C) * G * Gᵀ * (1 - L * C)ᵀ * P + ℓ ^ 2 • ((H - K * C)ᵀ * (H - K * C)) := by
  simp [riccatiMatrix, Matrix.mul_smul, Matrix.smul_mul]

-- `H x - v = (H - K C) (x - x̂)` for the output `y = C x`.
theorem mulVec_sub_observerArgument [Fintype nx] [Fintype ny] (H : Matrix nk nx ℝ)
    (C : Matrix ny nx ℝ) (K : Matrix nk ny ℝ) (L : Matrix nx ny ℝ) (x z : nx → ℝ) :
    H *ᵥ x - observerArgument H C K L z (C *ᵥ x) = (H - K * C) *ᵥ (x - estimate L z (C *ᵥ x)) := by
  simp only [observerArgument, estimate, sub_mulVec, mulVec_sub, mulVec_add, mulVec_mulVec,
    Matrix.sub_mul, Matrix.mul_assoc]
  abel

-- The error equation `ė = M e + N G (f(H x) - f(v))` at a time `t`.
theorem hasDerivWithinAt_error [Fintype nx] [Fintype ny] [Fintype nf] [DecidableEq nx]
    (A : Matrix nx nx ℝ) (G : Matrix nx nf ℝ)
    (H : Matrix nk nx ℝ) (C : Matrix ny nx ℝ) (J L : Matrix nx ny ℝ) (K : Matrix nk ny ℝ)
    (f : (nk → ℝ) → nf → ℝ) {x z : ℝ → nx → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (A *ᵥ x t + G *ᵥ f (H *ᵥ x t)) s t)
    (hz : HasDerivWithinAt z (field A G H C J L K f (C *ᵥ x t) (z t)) s t) :
    HasDerivWithinAt (fun τ => x τ - estimate L (z τ) (C *ᵥ x τ))
      ((A - L * C * A - J * C) *ᵥ (x t - estimate L (z t) (C *ᵥ x t)) +
        ((1 - L * C) * G) *ᵥ (f (H *ᵥ x t) - f (observerArgument H C K L (z t) (C *ᵥ x t))))
      s t := by
  have h := hx.sub (hz.add (hasDerivWithinAt_mulVec L (hasDerivWithinAt_mulVec C hx)))
  convert h using 1
  · rfl
  · simp only [field, estimate, sub_mulVec, add_mulVec, mulVec_add, mulVec_sub, mulVec_mulVec,
      Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    abel

/-! ### Quadratic Lyapunov decay -/

-- Along `ė = M e + B w` with `wᵀ V w ≤ (Γ e)ᵀ W (Γ e)`, the derivative of `eᵀ P e` is at most
-- `eᵀ (Mᵀ P + P M + P B V⁻¹ Bᵀ P + Γᵀ W Γ) e` (Young's inequality with weight `V`).
private theorem dotProduct_deriv_le {n p q : Type*} [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq p] {M P : Matrix n n ℝ} {B : Matrix n p ℝ} {Γ : Matrix q n ℝ}
    {V : Matrix p p ℝ} {W : Matrix q q ℝ} (hPs : Pᵀ = P) (hV : V.PosDef) (e : n → ℝ) (w : p → ℝ)
    (hw : w ⬝ᵥ (V *ᵥ w) ≤ (Γ *ᵥ e) ⬝ᵥ (W *ᵥ (Γ *ᵥ e))) :
    (M *ᵥ e + B *ᵥ w) ⬝ᵥ (P *ᵥ e) + e ⬝ᵥ (P *ᵥ (M *ᵥ e + B *ᵥ w)) ≤
      e ⬝ᵥ ((Mᵀ * P + P * M + P * B * V⁻¹ * Bᵀ * P + Γᵀ * W * Γ) *ᵥ e) := by
  set a := Bᵀ *ᵥ (P *ᵥ e) with ha
  have hyoung := two_mul_dotProduct_le hV a w
  have hL : (M *ᵥ e + B *ᵥ w) ⬝ᵥ (P *ᵥ e) + e ⬝ᵥ (P *ᵥ (M *ᵥ e + B *ᵥ w)) =
      2 * ((P *ᵥ e) ⬝ᵥ (M *ᵥ e)) + 2 * (a ⬝ᵥ w) := by
    rw [dotProduct_mulVec_of_symm hPs e, dotProduct_comm (M *ᵥ e + B *ᵥ w), dotProduct_add,
      dotProduct_mulVec_eq_transpose B (P *ᵥ e) w]
    ring
  have t1 : e ⬝ᵥ (Mᵀ *ᵥ (P *ᵥ e)) = (P *ᵥ e) ⬝ᵥ (M *ᵥ e) := by
    rw [dotProduct_mulVec_eq_transpose, transpose_transpose, dotProduct_comm]
  have t2 : e ⬝ᵥ (P *ᵥ (M *ᵥ e)) = (P *ᵥ e) ⬝ᵥ (M *ᵥ e) := dotProduct_mulVec_of_symm hPs _ _
  have t3 : e ⬝ᵥ (P *ᵥ (B *ᵥ (V⁻¹ *ᵥ a))) = a ⬝ᵥ (V⁻¹ *ᵥ a) := by
    rw [dotProduct_mulVec_of_symm hPs, dotProduct_mulVec_eq_transpose B]
  have t4 : e ⬝ᵥ (Γᵀ *ᵥ (W *ᵥ (Γ *ᵥ e))) = (Γ *ᵥ e) ⬝ᵥ (W *ᵥ (Γ *ᵥ e)) := by
    rw [dotProduct_mulVec_eq_transpose, transpose_transpose]
  have hR : e ⬝ᵥ ((Mᵀ * P + P * M + P * B * V⁻¹ * Bᵀ * P + Γᵀ * W * Γ) *ᵥ e) =
      2 * ((P *ᵥ e) ⬝ᵥ (M *ᵥ e)) + a ⬝ᵥ (V⁻¹ *ᵥ a) + (Γ *ᵥ e) ⬝ᵥ (W *ᵥ (Γ *ᵥ e)) := by
    simp only [add_mulVec, dotProduct_add, ← mulVec_mulVec]
    rw [t1, t2, ← ha, t3, t4]
    ring
  rw [hL, hR]
  linarith

-- Quadratic Lyapunov decay for a linear system with a quadratically constrained input: if `e`
-- solves `ė = M e + B w(t)` on `[0, ∞)` (right derivative at `0`), where the input satisfies
-- `w(t)ᵀ V w(t) ≤ (Γ e(t))ᵀ W (Γ e(t))` for all `t ≥ 0`, and if `P` is positive semidefinite,
-- `V` is positive definite and `Mᵀ P + P M + P B V⁻¹ Bᵀ P + Γᵀ W Γ` is negative definite, then
-- `e(t) → 0` as `t → ∞`. This is the argument of Niazi and Johansson (CDC 2022, proofs of
-- Theorems 1 and 3) with the Lyapunov function `eᵀ P e`, for positive definite `P`, which is the
-- special case. A positive semidefinite `P` reduces to it: the strict Riccati inequality is
-- open, so it still holds for the positive definite `P + ε 1` with `ε > 0` small. It has a
-- comment rather than a docstring so that `riccati_inequality_observer` stays the one documented
-- theorem of the module.
theorem tendsto_zero_of_quadratic_constraint {n p q : Type*} [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq p] {e : ℝ → n → ℝ} {w : ℝ → p → ℝ} (M : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Γ : Matrix q n ℝ) {P : Matrix n n ℝ} {V : Matrix p p ℝ} (W : Matrix q q ℝ)
    (hP : P.PosSemidef) (hV : V.PosDef)
    (hR : (-(Mᵀ * P + P * M + P * B * V⁻¹ * Bᵀ * P + Γᵀ * W * Γ)).PosDef)
    (he : ∀ t, 0 ≤ t → HasDerivWithinAt e (M *ᵥ e t + B *ᵥ w t) (Ici 0) t)
    (hw : ∀ t, 0 ≤ t → w t ⬝ᵥ (V *ᵥ w t) ≤ (Γ *ᵥ e t) ⬝ᵥ (W *ᵥ (Γ *ᵥ e t))) :
    Tendsto e atTop (𝓝 0) := by
  -- Replace `P` by the positive definite `P + ε 1`, `ε > 0` small: the Riccati matrix becomes
  -- `R + ε S₁ + ε² S₂`, which stays negative definite.
  obtain ⟨P, hP, hR⟩ : ∃ P' : Matrix n n ℝ, P'.PosDef ∧
      (-(Mᵀ * P' + P' * M + P' * B * V⁻¹ * Bᵀ * P' + Γᵀ * W * Γ)).PosDef := by
    classical
    set R := Mᵀ * P + P * M + P * B * V⁻¹ * Bᵀ * P + Γᵀ * W * Γ with hRdef
    set S₁ : Matrix n n ℝ := Mᵀ + M + (P * B * V⁻¹ * Bᵀ + B * V⁻¹ * Bᵀ * P) with hS₁
    set S₂ : Matrix n n ℝ := B * V⁻¹ * Bᵀ with hS₂
    have hexp : ∀ ε : ℝ, Mᵀ * (P + ε • 1) + (P + ε • 1) * M +
        (P + ε • 1) * B * V⁻¹ * Bᵀ * (P + ε • 1) + Γᵀ * W * Γ = R + ε • S₁ + (ε ^ 2) • S₂ := by
      intro ε
      simp only [hRdef, hS₁, hS₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_add, smul_smul, pow_two]
      abel
    have hPs : Pᵀ = P := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
    have hVi : (V⁻¹)ᵀ = V⁻¹ := by rw [transpose_nonsing_inv, PosDef.transpose_eq hV]
    have hRs : Rᵀ = R := by
      have h := hR.isHermitian.eq
      rw [conjTranspose_eq_transpose_of_trivial, transpose_neg] at h
      exact neg_injective h
    have hS₂s : S₂ᵀ = S₂ := by
      simp only [hS₂, transpose_mul, transpose_transpose, hVi, Matrix.mul_assoc]
    have hS₁s : S₁ᵀ = S₁ := by
      simp only [hS₁, hS₂, transpose_add, transpose_mul, transpose_transpose, hPs, hVi,
        Matrix.mul_assoc]
      abel
    obtain ⟨c₃, hc₃, hneg⟩ := exists_pos_mul_norm_sq_le hR
    obtain ⟨C₁, hC₁, h₁⟩ := exists_dotProduct_mulVec_le S₁
    obtain ⟨C₂, hC₂, h₂⟩ := exists_dotProduct_mulVec_le S₂
    set ε : ℝ := min 1 (c₃ / (2 * (C₁ + C₂))) with hεdef
    have hε : 0 < ε := lt_min one_pos (by positivity)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hεc : ε * (C₁ + C₂) ≤ c₃ / 2 := by
      have : ε ≤ c₃ / (2 * (C₁ + C₂)) := min_le_right _ _
      calc ε * (C₁ + C₂) ≤ c₃ / (2 * (C₁ + C₂)) * (C₁ + C₂) := by gcongr
        _ = c₃ / 2 := by field_simp
    refine ⟨P + ε • 1, PosDef.posSemidef_add hP (PosDef.one.smul hε), ?_⟩
    rw [hexp ε]
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_add,
        transpose_add, transpose_smul, transpose_smul, hRs, hS₁s, hS₂s]
    · simp only [star_trivial, neg_mulVec, add_mulVec, smul_mulVec, dotProduct_neg,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
      have a := hneg v
      rw [neg_mulVec, dotProduct_neg] at a
      have b := h₁ v
      have c := h₂ v
      have hε2 : ε ^ 2 ≤ ε := by nlinarith
      have hb : ε * (v ⬝ᵥ (S₁ *ᵥ v)) ≤ ε * (C₁ * ‖v‖ ^ 2) := by gcongr
      have hc : ε ^ 2 * (v ⬝ᵥ (S₂ *ᵥ v)) ≤ ε * (C₂ * ‖v‖ ^ 2) := by
        calc ε ^ 2 * (v ⬝ᵥ (S₂ *ᵥ v)) ≤ ε ^ 2 * (C₂ * ‖v‖ ^ 2) := by gcongr
          _ ≤ ε * (C₂ * ‖v‖ ^ 2) := by gcongr
      have hv2 : 0 < ‖v‖ ^ 2 := by positivity
      nlinarith
  obtain ⟨c₁, hc₁, hlow⟩ := exists_pos_mul_norm_sq_le hP
  obtain ⟨c₂, hc₂, hup⟩ := exists_dotProduct_mulVec_le P
  obtain ⟨c₃, hc₃, hneg⟩ := exists_pos_mul_norm_sq_le hR
  have hPs := PosDef.transpose_eq hP
  set u : ℝ → ℝ := fun t => e t ⬝ᵥ (P *ᵥ e t) with hudef
  have hu : ∀ t, 0 ≤ t → HasDerivWithinAt u ((M *ᵥ e t + B *ᵥ w t) ⬝ᵥ (P *ᵥ e t) +
      e t ⬝ᵥ (P *ᵥ (M *ᵥ e t + B *ᵥ w t))) (Ici 0) t :=
    fun t ht => hasDerivWithinAt_dotProduct (he t ht) (hasDerivWithinAt_mulVec P (he t ht))
  have hα : 0 < c₃ / c₂ := div_pos hc₃ hc₂
  have hbound : ∀ t, 0 ≤ t → (M *ᵥ e t + B *ᵥ w t) ⬝ᵥ (P *ᵥ e t) +
      e t ⬝ᵥ (P *ᵥ (M *ᵥ e t + B *ᵥ w t)) ≤ -(c₃ / c₂) * u t := by
    intro t ht
    have h1 := dotProduct_deriv_le (M := M) (B := B) hPs hV (e t) (w t) (hw t ht)
    have h2 := hneg (e t)
    rw [neg_mulVec, dotProduct_neg] at h2
    have h3 : c₃ / c₂ * u t ≤ c₃ * ‖e t‖ ^ 2 :=
      calc c₃ / c₂ * u t ≤ c₃ / c₂ * (c₂ * ‖e t‖ ^ 2) := by gcongr; exact hup (e t)
        _ = c₃ * ‖e t‖ ^ 2 := by field_simp
    linarith
  have hdecay : ∀ t, 0 ≤ t → u t ≤ Real.exp (-(c₃ / c₂) * t) * u 0 := fun t ht =>
    le_exp_mul_of_hasDerivWithinAt_Ici hu hbound ht
  have hsq : ∀ t, 0 ≤ t → ‖e t‖ ^ 2 ≤ Real.exp (-(c₃ / c₂) * t) * (u 0 / c₁) := by
    intro t ht
    have h1 := hlow (e t)
    have h2 := hdecay t ht
    rw [← mul_div_assoc, le_div_iff₀ hc₁]
    nlinarith
  have hlim : Tendsto (fun t => Real.exp (-(c₃ / c₂) * t) * (u 0 / c₁)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t => Real.exp (-(c₃ / c₂) * t)) atTop (𝓝 0) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)).congr
        fun t => ?_
      simp [neg_mul]
    simpa using hexp.mul_const (u 0 / c₁)
  have hsq_lim : Tendsto (fun t => ‖e t‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => by positivity)
      (by filter_upwards [eventually_ge_atTop 0] with t ht using hsq t ht) hlim
  have hnorm : Tendsto (fun t => ‖e t‖) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h
  exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm

/-! ### Convergence of the observer -/

-- The source's Theorem 3, for positive semidefinite `P` (the source's positive definite `P`,
-- and positive definite `W`, are the special case): under the weighted bound on `f` along the
-- solution, the Riccati inequality with weights `V` and `W` gives `e(t) → 0`.
theorem tendsto_error_of_riccatiMatrix [Fintype nx] [Fintype ny] [Fintype nf] [Fintype nk]
    [DecidableEq nx] [DecidableEq nf] {A : Matrix nx nx ℝ} {G : Matrix nx nf ℝ}
    {H : Matrix nk nx ℝ} {C : Matrix ny nx ℝ} {J L : Matrix nx ny ℝ} {K : Matrix nk ny ℝ}
    {f : (nk → ℝ) → nf → ℝ} {P : Matrix nx nx ℝ} {V : Matrix nf nf ℝ} {W : Matrix nk nk ℝ}
    {x z : ℝ → nx → ℝ} (hP : P.PosSemidef) (hV : V.PosDef)
    (hR : (-riccatiMatrix A G H C J L K P V W).PosDef)
    (hx : IsIntegralCurveOn x (fun _ ξ => A *ᵥ ξ + G *ᵥ f (H *ᵥ ξ)) (Ici 0))
    (hz : IsIntegralCurveOn z (fun t => field A G H C J L K f (C *ᵥ x t)) (Ici 0))
    (hf : ∀ t, 0 ≤ t →
      (f (H *ᵥ x t) - f (observerArgument H C K L (z t) (C *ᵥ x t))) ⬝ᵥ
          (V *ᵥ (f (H *ᵥ x t) - f (observerArgument H C K L (z t) (C *ᵥ x t)))) ≤
        ((H - K * C) *ᵥ (x t - estimate L (z t) (C *ᵥ x t))) ⬝ᵥ
          (W *ᵥ ((H - K * C) *ᵥ (x t - estimate L (z t) (C *ᵥ x t))))) :
    Tendsto (fun t => x t - estimate L (z t) (C *ᵥ x t)) atTop (𝓝 0) := by
  have hRM : riccatiMatrix A G H C J L K P V W =
      (A - L * C * A - J * C)ᵀ * P + P * (A - L * C * A - J * C) +
        P * ((1 - L * C) * G) * V⁻¹ * ((1 - L * C) * G)ᵀ * P + (H - K * C)ᵀ * W * (H - K * C) := by
    simp only [riccatiMatrix, transpose_mul, Matrix.mul_assoc]
  rw [hRM] at hR
  exact tendsto_zero_of_quadratic_constraint _ _ _ W hP hV hR
    (fun t ht => hasDerivWithinAt_error A G H C J L K f (hx t ht) (hz t ht)) hf

-- The source's Theorem 1, for positive semidefinite `P` (the source's positive definite `P` is
-- the special case): under the bound (13) along the solution, the Riccati inequality (17)
-- gives `e(t) → 0`.
theorem tendsto_error_of_lipschitz [Fintype nx] [Fintype ny] [Fintype nf] [Fintype nk]
    [DecidableEq nx] [DecidableEq nf] [DecidableEq nk] {A : Matrix nx nx ℝ} {G : Matrix nx nf ℝ}
    {H : Matrix nk nx ℝ} {C : Matrix ny nx ℝ} {J L : Matrix nx ny ℝ} {K : Matrix nk ny ℝ}
    {f : (nk → ℝ) → nf → ℝ} {P : Matrix nx nx ℝ} {ℓ : ℝ} {x z : ℝ → nx → ℝ} (hP : P.PosSemidef)
    (hR : (-riccatiMatrix A G H C J L K P 1 (ℓ ^ 2 • 1)).PosDef)
    (hx : IsIntegralCurveOn x (fun _ ξ => A *ᵥ ξ + G *ᵥ f (H *ᵥ ξ)) (Ici 0))
    (hz : IsIntegralCurveOn z (fun t => field A G H C J L K f (C *ᵥ x t)) (Ici 0))
    (hf : ∀ t, 0 ≤ t →
      (f (H *ᵥ x t) - f (observerArgument H C K L (z t) (C *ᵥ x t))) ⬝ᵥ
          (f (H *ᵥ x t) - f (observerArgument H C K L (z t) (C *ᵥ x t))) ≤
        ℓ ^ 2 * (((H - K * C) *ᵥ (x t - estimate L (z t) (C *ᵥ x t))) ⬝ᵥ
          ((H - K * C) *ᵥ (x t - estimate L (z t) (C *ᵥ x t))))) :
    Tendsto (fun t => x t - estimate L (z t) (C *ᵥ x t)) atTop (𝓝 0) := by
  refine tendsto_error_of_riccatiMatrix hP PosDef.one hR hx hz fun t ht => ?_
  simpa [smul_mulVec, dotProduct_smul] using hf t ht

-- If `f` is Lipschitz from `H(X)` (`‖f(H a) - f(H b)‖ ≤ ℓ ‖H (a - b)‖` for `a, b ∈ X`, written
-- squared), `x ∈ X` and `v = H ξ` with `ξ ∈ X`, then the bound (13) holds at `(x, z)`.
theorem lipschitz_bound_of_mem [Fintype nx] [Fintype ny] [Fintype nf] [Fintype nk]
    {H : Matrix nk nx ℝ} {C : Matrix ny nx ℝ} {K : Matrix nk ny ℝ} {L : Matrix nx ny ℝ}
    {f : (nk → ℝ) → nf → ℝ} {X : Set (nx → ℝ)} {ℓ : ℝ}
    (hLip : ∀ a ∈ X, ∀ b ∈ X, (f (H *ᵥ a) - f (H *ᵥ b)) ⬝ᵥ (f (H *ᵥ a) - f (H *ᵥ b)) ≤
      ℓ ^ 2 * ((H *ᵥ (a - b)) ⬝ᵥ (H *ᵥ (a - b))))
    {x z ξ : nx → ℝ} (hx : x ∈ X) (hξ : ξ ∈ X) (hv : observerArgument H C K L z (C *ᵥ x) = H *ᵥ ξ) :
    (f (H *ᵥ x) - f (observerArgument H C K L z (C *ᵥ x))) ⬝ᵥ
        (f (H *ᵥ x) - f (observerArgument H C K L z (C *ᵥ x))) ≤
      ℓ ^ 2 * (((H - K * C) *ᵥ (x - estimate L z (C *ᵥ x))) ⬝ᵥ
        ((H - K * C) *ᵥ (x - estimate L z (C *ᵥ x)))) := by
  have he : (H - K * C) *ᵥ (x - estimate L z (C *ᵥ x)) = H *ᵥ (x - ξ) := by
    rw [← mulVec_sub_observerArgument, hv, mulVec_sub]
  rw [he, hv]
  exact hLip x hx ξ hξ

-- The weighted version of `lipschitz_bound_of_mem`, for the source's generalized Lipschitz
-- condition `‖f(H a) - f(H b)‖_V ≤ ‖H (a - b)‖_W` (written squared).
theorem weighted_bound_of_mem [Fintype nx] [Fintype ny] [Fintype nf] [Fintype nk]
    {H : Matrix nk nx ℝ} {C : Matrix ny nx ℝ} {K : Matrix nk ny ℝ} {L : Matrix nx ny ℝ}
    {f : (nk → ℝ) → nf → ℝ} {X : Set (nx → ℝ)} {V : Matrix nf nf ℝ} {W : Matrix nk nk ℝ}
    (hLip : ∀ a ∈ X, ∀ b ∈ X, (f (H *ᵥ a) - f (H *ᵥ b)) ⬝ᵥ (V *ᵥ (f (H *ᵥ a) - f (H *ᵥ b))) ≤
      (H *ᵥ (a - b)) ⬝ᵥ (W *ᵥ (H *ᵥ (a - b))))
    {x z ξ : nx → ℝ} (hx : x ∈ X) (hξ : ξ ∈ X) (hv : observerArgument H C K L z (C *ᵥ x) = H *ᵥ ξ) :
    (f (H *ᵥ x) - f (observerArgument H C K L z (C *ᵥ x))) ⬝ᵥ
        (V *ᵥ (f (H *ᵥ x) - f (observerArgument H C K L z (C *ᵥ x)))) ≤
      ((H - K * C) *ᵥ (x - estimate L z (C *ᵥ x))) ⬝ᵥ
        (W *ᵥ ((H - K * C) *ᵥ (x - estimate L z (C *ᵥ x)))) := by
  have he : (H - K * C) *ᵥ (x - estimate L z (C *ᵥ x)) = H *ᵥ (x - ξ) := by
    rw [← mulVec_sub_observerArgument, hv, mulVec_sub]
  rw [he, hv]
  exact hLip x hx ξ hξ

/-! ### Linear matrix inequalities -/

-- If `D` and the Schur complement `A - B D⁻¹ Bᵀ` are positive definite, so is `[[A, B], [Bᵀ, D]]`
-- (the converse of `MathlibExt.LinearAlgebra.Matrix.SchurStrictPositivity.schurComplement_posDef`).
private theorem posDef_fromBlocks_of_schur {m p : Type*} [Finite m] [Fintype p] [DecidableEq p]
    {A : Matrix m m ℝ} {B : Matrix m p ℝ} {D : Matrix p p ℝ} (hD : D.PosDef)
    (hS : (A - B * D⁻¹ * Bᵀ).PosDef) : (fromBlocks A B Bᵀ D).PosDef := by
  have := Fintype.ofFinite m
  have hBH : Bᴴ = Bᵀ := conjTranspose_eq_transpose_of_trivial B
  let _ : Invertible D := hD.isUnit.invertible
  have hherm : (fromBlocks A B Bᵀ D).IsHermitian := by
    rw [← hBH]
    exact (IsHermitian.fromBlocks₂₂ A B hD.isHermitian).2 (by rw [hBH]; exact hS.isHermitian)
  refine PosDef.of_dotProduct_mulVec_pos hherm fun x hx => ?_
  have hsplit := schur_complement_eq₂₂ A B (x ∘ Sum.inl) (x ∘ Sum.inr) hD.isHermitian
  rw [Sum.elim_comp_inl_inr, hBH] at hsplit
  rw [dotProduct_mulVec, hsplit]
  set y := (D⁻¹ * Bᵀ) *ᵥ (x ∘ Sum.inl) + x ∘ Sum.inr
  have h₂ : 0 ≤ star y ᵥ* D ⬝ᵥ y := by
    rw [← dotProduct_mulVec]
    exact hD.posSemidef.dotProduct_mulVec_nonneg y
  by_cases h₁ : x ∘ Sum.inl = 0
  · have hy : y = x ∘ Sum.inr := by simp [y, h₁]
    have hne : x ∘ Sum.inr ≠ 0 := by
      intro h
      apply hx
      rw [← Sum.elim_comp_inl_inr x, h₁, h]
      exact Sum.elim_zero_zero
    have hpos : 0 < star y ᵥ* D ⬝ᵥ y := by
      rw [← dotProduct_mulVec, hy]
      exact hD.dotProduct_mulVec_pos hne
    have h₀ : 0 ≤ star (x ∘ Sum.inl) ᵥ* (A - B * D⁻¹ * Bᵀ) ⬝ᵥ (x ∘ Sum.inl) := by
      rw [← dotProduct_mulVec]
      exact hS.posSemidef.dotProduct_mulVec_nonneg _
    linarith
  · have hpos : 0 < star (x ∘ Sum.inl) ᵥ* (A - B * D⁻¹ * Bᵀ) ⬝ᵥ (x ∘ Sum.inl) := by
      rw [← dotProduct_mulVec]
      exact hS.dotProduct_mulVec_pos h₁
    linarith

-- With `J = P⁻¹ S` and `L = P⁻¹ R` for a symmetric invertible `P`, the Riccati matrix is
-- `X + Xᵀ + T V⁻¹ Tᵀ + Γᵀ W Γ` with `X = P A - R C A - S C`, `T = (P - R C) G` and `Γ = H - K C`.
theorem riccatiMatrix_inv_mul [Fintype nx] [Fintype ny] [Fintype nf] [Fintype nk]
    [DecidableEq nx] [DecidableEq nf] (A : Matrix nx nx ℝ) (G : Matrix nx nf ℝ)
    (H : Matrix nk nx ℝ) (C : Matrix ny nx ℝ) (K : Matrix nk ny ℝ) (R S : Matrix nx ny ℝ)
    {P : Matrix nx nx ℝ} (V : Matrix nf nf ℝ) (W : Matrix nk nk ℝ) (hPs : Pᵀ = P)
    (hPu : IsUnit P) :
    riccatiMatrix A G H C (P⁻¹ * S) (P⁻¹ * R) K P V W =
      P * A - R * C * A - S * C + (P * A - R * C * A - S * C)ᵀ +
        (P - R * C) * G * V⁻¹ * (Gᵀ * (P - R * C)ᵀ) + (H - K * C)ᵀ * W * (H - K * C) := by
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv P ((isUnit_iff_isUnit_det P).1 hPu)
  have hPM : P * (A - P⁻¹ * R * C * A - P⁻¹ * S * C) = P * A - R * C * A - S * C := by
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hPP, Matrix.one_mul]
  have hPN : P * (1 - P⁻¹ * R * C) = P - R * C := by
    simp only [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hPP, Matrix.one_mul]
  have hMP : (A - P⁻¹ * R * C * A - P⁻¹ * S * C)ᵀ * P = (P * A - R * C * A - S * C)ᵀ := by
    rw [← hPM, transpose_mul, hPs]
  have hNP : (1 - P⁻¹ * R * C)ᵀ * P = (P - R * C)ᵀ := by
    rw [← hPN, transpose_mul, hPs]
  have hassoc : P * (1 - P⁻¹ * R * C) * G * V⁻¹ * Gᵀ * (1 - P⁻¹ * R * C)ᵀ * P =
      P * (1 - P⁻¹ * R * C) * G * V⁻¹ * (Gᵀ * ((1 - P⁻¹ * R * C)ᵀ * P)) := by
    simp only [Matrix.mul_assoc]
  rw [riccatiMatrix, hMP, hPM, hassoc, hNP, hPN]
  abel

-- The source's Corollary 3.1, for a symmetric invertible `P` (the source's positive definite `P`
-- is the special case): with `J = P⁻¹ S` and `L = P⁻¹ R`, the Riccati inequality with weights
-- `V` and `W` holds iff the two linear matrix inequalities have a positive definite solution `Q`.
theorem neg_riccatiMatrix_inv_mul_posDef_iff [Fintype nx] [Fintype ny] [Fintype nf] [Fintype nk]
    [DecidableEq nx] [DecidableEq nf] [DecidableEq nk] (A : Matrix nx nx ℝ) (G : Matrix nx nf ℝ)
    (H : Matrix nk nx ℝ) (C : Matrix ny nx ℝ) (K : Matrix nk ny ℝ) (R S : Matrix nx ny ℝ)
    {P : Matrix nx nx ℝ} {V : Matrix nf nf ℝ} {W : Matrix nk nk ℝ} (hPs : Pᵀ = P)
    (hPu : IsUnit P) (hV : V.PosDef) (hW : W.PosDef) :
    (-riccatiMatrix A G H C (P⁻¹ * S) (P⁻¹ * R) K P V W).PosDef ↔
      ∃ Q : Matrix nx nx ℝ, Q.PosDef ∧
        (-fromBlocks (P * A - R * C * A - S * C + (P * A - R * C * A - S * C)ᵀ + Q)
          ((P - R * C) * G) (Gᵀ * (P - R * C)ᵀ) (-V)).PosDef ∧
        (-fromBlocks (-Q) (H - K * C)ᵀ (H - K * C) (-W⁻¹)).PosSemidef := by
  rw [riccatiMatrix_inv_mul A G H C K R S V W hPs hPu]
  set X := P * A - R * C * A - S * C with hX
  set T := (P - R * C) * G with hT
  set Γ := H - K * C with hΓ
  have hTt : Gᵀ * (P - R * C)ᵀ = Tᵀ := (transpose_mul _ _).symm
  have hnegT : -Tᵀ = (-T)ᵀ := (transpose_neg T).symm
  have hWdet : IsUnit W.det := (isUnit_iff_isUnit_det W).1 hW.isUnit
  let _ : Invertible W⁻¹ := hW.inv.isUnit.invertible
  have hΓH : (-Γᵀ)ᴴ = -Γ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_transpose]
  have hΓW : (Γᵀ * W * Γ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hW.posSemidef.conjTranspose_mul_mul_same Γ
  -- the second LMI is `Γᵀ W Γ ⪯ Q`
  have hlmi₂ : ∀ Q : Matrix nx nx ℝ, (-fromBlocks (-Q) Γᵀ Γ (-W⁻¹)).PosSemidef ↔
      (Q - Γᵀ * W * Γ).PosSemidef := by
    intro Q
    rw [fromBlocks_neg, neg_neg, neg_neg, ← hΓH, PosDef.fromBlocks₂₂ _ _ hW.inv,
      nonsing_inv_nonsing_inv W hWdet, hΓH]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  -- the first LMI is `X + Xᵀ + Q + T V⁻¹ Tᵀ ≺ 0`
  have hlmi₁ : ∀ Q : Matrix nx nx ℝ, (-fromBlocks (X + Xᵀ + Q) T Tᵀ (-V)).PosDef →
      (-(X + Xᵀ + Q) - T * V⁻¹ * Tᵀ).PosDef := by
    intro Q h
    rw [fromBlocks_neg, neg_neg, hnegT] at h
    have h' := MathlibExt.LinearAlgebra.Matrix.SchurStrictPositivity.schurComplement_posDef h
    simpa [MathlibExt.LinearAlgebra.Matrix.SchurStrictPositivity.schurComplement,
      transpose_neg] using h'
  have hlmi₁' : ∀ Q : Matrix nx nx ℝ, (-(X + Xᵀ + Q) - T * V⁻¹ * Tᵀ).PosDef →
      (-fromBlocks (X + Xᵀ + Q) T Tᵀ (-V)).PosDef := by
    intro Q h
    rw [fromBlocks_neg, neg_neg, hnegT]
    refine posDef_fromBlocks_of_schur hV ?_
    simpa [transpose_neg] using h
  rw [hTt]
  constructor
  · intro hD
    refine ⟨(1 / 2 : ℝ) • -(X + Xᵀ + T * V⁻¹ * Tᵀ + Γᵀ * W * Γ) + Γᵀ * W * Γ,
      (hD.smul (by norm_num)).add_posSemidef hΓW, hlmi₁' _ ?_, (hlmi₂ _).2 ?_⟩
    · convert hD.smul (show (0 : ℝ) < 1 / 2 by norm_num) using 1
      module
    · convert (hD.smul (show (0 : ℝ) < 1 / 2 by norm_num)).posSemidef using 1
      abel
  · rintro ⟨Q, -, h₁, h₂⟩
    convert (hlmi₁ Q h₁).add_posSemidef ((hlmi₂ Q).1 h₂) using 1
    abel

-- The feasibility form of Corollary 3.1: some `P ≻ 0` and gains satisfy the Riccati inequality
-- with weights `V` and `W` iff the two linear matrix inequalities are feasible.
theorem exists_neg_riccatiMatrix_posDef_iff [Fintype nx] [Fintype ny] [Fintype nf] [Fintype nk]
    [DecidableEq nx] [DecidableEq nf] [DecidableEq nk] (A : Matrix nx nx ℝ) (G : Matrix nx nf ℝ)
    (H : Matrix nk nx ℝ) (C : Matrix ny nx ℝ) {V : Matrix nf nf ℝ} {W : Matrix nk nk ℝ}
    (hV : V.PosDef) (hW : W.PosDef) :
    (∃ (P : Matrix nx nx ℝ) (J L : Matrix nx ny ℝ) (K : Matrix nk ny ℝ),
        P.PosDef ∧ (-riccatiMatrix A G H C J L K P V W).PosDef) ↔
      ∃ (P Q : Matrix nx nx ℝ) (K : Matrix nk ny ℝ) (R S : Matrix nx ny ℝ), P.PosDef ∧ Q.PosDef ∧
        (-fromBlocks (P * A - R * C * A - S * C + (P * A - R * C * A - S * C)ᵀ + Q)
          ((P - R * C) * G) (Gᵀ * (P - R * C)ᵀ) (-V)).PosDef ∧
        (-fromBlocks (-Q) (H - K * C)ᵀ (H - K * C) (-W⁻¹)).PosSemidef := by
  constructor
  · rintro ⟨P, J, L, K, hP, hR⟩
    have hPP : P⁻¹ * P = 1 := nonsing_inv_mul P ((isUnit_iff_isUnit_det P).1 hP.isUnit)
    have hJ : P⁻¹ * (P * J) = J := by rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
    have hL : P⁻¹ * (P * L) = L := by rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
    obtain ⟨Q, hQ, h₁, h₂⟩ :=
      (neg_riccatiMatrix_inv_mul_posDef_iff A G H C K (P * L) (P * J) (PosDef.transpose_eq hP)
        hP.isUnit hV hW).1
        (by rwa [hJ, hL])
    exact ⟨P, Q, K, P * L, P * J, hP, hQ, h₁, h₂⟩
  · rintro ⟨P, Q, K, R, S, hP, hQ, h₁, h₂⟩
    exact ⟨P, P⁻¹ * S, P⁻¹ * R, K, hP,
      (neg_riccatiMatrix_inv_mul_posDef_iff A G H C K R S (PosDef.transpose_eq hP) hP.isUnit hV
        hW).2 ⟨Q, hQ, h₁, h₂⟩⟩

-- `(ℓ² 1)⁻¹ = ℓ⁻² 1` (at `ℓ = 0` both sides are `0`).
private theorem inv_sq_smul_one {n : Type*} [Fintype n] [DecidableEq n] {ℓ : ℝ} :
    (ℓ ^ 2 • (1 : Matrix n n ℝ))⁻¹ = (ℓ ^ 2)⁻¹ • 1 := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 hℓ), one_smul]

-- The source's Corollary 1.1, for `ℓ ≠ 0` and a symmetric invertible `P` (the source's `ℓ > 0`
-- and positive definite `P` are the special case): Corollary 3.1 with `V = 1` and `W = ℓ² 1`.
theorem neg_riccatiMatrix_one_smul_one_inv_mul_posDef_iff [Fintype nx] [Fintype ny] [Fintype nf]
    [Fintype nk] [DecidableEq nx] [DecidableEq nf] [DecidableEq nk] (A : Matrix nx nx ℝ)
    (G : Matrix nx nf ℝ) (H : Matrix nk nx ℝ) (C : Matrix ny nx ℝ) (K : Matrix nk ny ℝ)
    (R S : Matrix nx ny ℝ) {P : Matrix nx nx ℝ} {ℓ : ℝ} (hPs : Pᵀ = P) (hPu : IsUnit P)
    (hℓ : ℓ ≠ 0) :
    (-riccatiMatrix A G H C (P⁻¹ * S) (P⁻¹ * R) K P 1 (ℓ ^ 2 • 1)).PosDef ↔
      ∃ Q : Matrix nx nx ℝ, Q.PosDef ∧
        (-fromBlocks (P * A - R * C * A - S * C + (P * A - R * C * A - S * C)ᵀ + Q)
          ((P - R * C) * G) (Gᵀ * (P - R * C)ᵀ) (-1)).PosDef ∧
        (-fromBlocks (-Q) (H - K * C)ᵀ (H - K * C) (-((ℓ ^ 2)⁻¹ • 1))).PosSemidef := by
  have h := neg_riccatiMatrix_inv_mul_posDef_iff A G H C K R S hPs hPu PosDef.one
    (PosDef.one.smul ((pow_pos (abs_pos.2 hℓ) 2).trans_eq (sq_abs ℓ)))
  rwa [inv_sq_smul_one] at h

-- The feasibility form of Corollary 1.1, for `ℓ ≠ 0` (the source's `ℓ > 0` is the special case).
theorem exists_neg_riccatiMatrix_one_smul_one_posDef_iff [Fintype nx] [Fintype ny] [Fintype nf]
    [Fintype nk] [DecidableEq nx] [DecidableEq nf] [DecidableEq nk] (A : Matrix nx nx ℝ)
    (G : Matrix nx nf ℝ) (H : Matrix nk nx ℝ) (C : Matrix ny nx ℝ) {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    (∃ (P : Matrix nx nx ℝ) (J L : Matrix nx ny ℝ) (K : Matrix nk ny ℝ),
        P.PosDef ∧ (-riccatiMatrix A G H C J L K P 1 (ℓ ^ 2 • 1)).PosDef) ↔
      ∃ (P Q : Matrix nx nx ℝ) (K : Matrix nk ny ℝ) (R S : Matrix nx ny ℝ), P.PosDef ∧ Q.PosDef ∧
        (-fromBlocks (P * A - R * C * A - S * C + (P * A - R * C * A - S * C)ᵀ + Q)
          ((P - R * C) * G) (Gᵀ * (P - R * C)ᵀ) (-1)).PosDef ∧
        (-fromBlocks (-Q) (H - K * C)ᵀ (H - K * C) (-((ℓ ^ 2)⁻¹ • 1))).PosSemidef := by
  have h := exists_neg_riccatiMatrix_posDef_iff A G H C (V := 1) PosDef.one
    (PosDef.one.smul ((pow_pos (abs_pos.2 hℓ) 2).trans_eq (sq_abs ℓ)) :
      (ℓ ^ 2 • (1 : Matrix nk nk ℝ)).PosDef)
  rwa [inv_sq_smul_one] at h

/-! ### The observer theorem -/

/-- **Riccati-inequality observer for systems with a Lipschitz nonlinearity** (Niazi and
Johansson, CDC 2022, Theorems 1 and 3, Corollaries 1.1 and 3.1). Let `A`, `G`, `H`, `C` be real
matrices, `f : ℝ^k → ℝ^{n_f}` any map, `x` a solution of `ẋ = A x + G f(H x)` on `[0, ∞)` with
measured output `y = C x`, and `z` a solution on `[0, ∞)` of the observer
`ż = M z + (M L + J) y + N G f(v)` (`field`), where `J`, `L`, `K` are gains, `M = A - L C A - J C`,
`N = 1 - L C`, `x̂ = z + L y` (`estimate`), `v = H x̂ + K (y - C x̂)` (`observerArgument`) and
`e = x - x̂`. Euclidean norms appear squared: `‖a‖² = a ⬝ᵥ a`, `‖a‖_V² = a ⬝ᵥ V *ᵥ a` and
`‖b‖_W² = b ⬝ᵥ W *ᵥ b`; a matrix `Y` is negative definite when `-Y` is positive definite.

1. `ė = M e + N G (f(H x) - f(v))` on `[0, ∞)`.
2. `H x - v = (H - K C) (x - x̂)` for every `x` and `z`, with `y = C x`.
3. If `‖f(H a) - f(H b)‖² ≤ ℓ² ‖H (a - b)‖²` for all `a, b ∈ X`, `x ∈ X` and `v = H ξ` with
   `ξ ∈ X`, then `‖f(H x) - f(v)‖² ≤ ℓ² ‖(H - K C) (x - x̂)‖²`, the source's bound (13).
4. `riccatiMatrix A G H C J L K P 1 (ℓ² 1)` is
   `Mᵀ P + P M + P N G Gᵀ Nᵀ P + ℓ² (H - K C)ᵀ (H - K C)`.
5. (Theorem 1) If `P` is positive semidefinite, this matrix is negative definite and
   `‖f(H x(t)) - f(v(t))‖² ≤ ℓ² ‖(H - K C) e(t)‖²` for all `t ≥ 0`, then `e(t) → 0`. The source
   takes `P` positive definite, a special case.
6. (Corollary 1.1) For `ℓ ≠ 0`, symmetric invertible `P` and any `K`, `R`, `S`, the matrix of 4
   with `J = P⁻¹ S` and `L = P⁻¹ R` is negative definite iff some positive definite `Q` satisfies
   `[[sym(P A - R C A - S C) + Q, (P - R C) G], [Gᵀ (P - R C)ᵀ, -1]] ≺ 0` and
   `[[-Q, (H - K C)ᵀ], [H - K C, -ℓ⁻² 1]] ⪯ 0`, where `sym(Z) = Z + Zᵀ`. The source takes `ℓ > 0`
   and `P` positive definite, a special case.
7. (Corollary 1.1) For `ℓ ≠ 0`, some positive definite `P` and gains `J`, `L`, `K` make the matrix
   of 4 negative definite iff some `P`, `Q` positive definite and `K`, `R`, `S` satisfy the two
   inequalities of 6. The source takes `ℓ > 0`, a special case.
8. If `‖f(H a) - f(H b)‖_V² ≤ ‖H (a - b)‖_W²` for all `a, b ∈ X`, `x ∈ X` and `v = H ξ` with
   `ξ ∈ X`, then `‖f(H x) - f(v)‖_V² ≤ ‖(H - K C) (x - x̂)‖_W²`.
9. (Theorem 3) If `V` is positive definite, `P` is positive semidefinite,
   `riccatiMatrix A G H C J L K P V W`, that is
   `Mᵀ P + P M + P N G V⁻¹ Gᵀ Nᵀ P + (H - K C)ᵀ W (H - K C)`, is negative definite and
   `‖f(H x(t)) - f(v(t))‖_V² ≤ ‖(H - K C) e(t)‖_W²` for all `t ≥ 0`, then `e(t) → 0`; `W` is any
   square matrix. The source takes `V`, `W` and `P` positive definite, a special case.
10. (Corollary 3.1) For positive definite `V`, `W`, symmetric invertible `P` and any `K`, `R`,
    `S`, the matrix of 9 with `J = P⁻¹ S` and `L = P⁻¹ R` is negative definite iff some positive
    definite `Q` satisfies the inequalities of 6 with `-1` replaced by `-V` and `-ℓ⁻² 1` by
    `-W⁻¹`. The source takes `P` positive definite, a special case.
11. (Corollary 3.1) For positive definite `V` and `W`, some positive definite `P` and gains make
    the matrix of 9 negative definite iff the inequalities of 10 are feasible with positive
    definite `P` and `Q`. -/
theorem riccati_inequality_observer [Fintype nx] [Fintype ny] [Fintype nf] [Fintype nk]
    [DecidableEq nx] [DecidableEq nf] [DecidableEq nk] (A : Matrix nx nx ℝ) (G : Matrix nx nf ℝ)
    (H : Matrix nk nx ℝ) (C : Matrix ny nx ℝ) (f : (nk → ℝ) → nf → ℝ) :
    (∀ (J L : Matrix nx ny ℝ) (K : Matrix nk ny ℝ) (x z : ℝ → nx → ℝ),
      IsIntegralCurveOn x (fun _ ξ => A *ᵥ ξ + G *ᵥ f (H *ᵥ ξ)) (Ici 0) →
      IsIntegralCurveOn z (fun t => field A G H C J L K f (C *ᵥ x t)) (Ici 0) →
      IsIntegralCurveOn (fun t => x t - estimate L (z t) (C *ᵥ x t))
        (fun t e => (A - L * C * A - J * C) *ᵥ e +
          ((1 - L * C) * G) *ᵥ (f (H *ᵥ x t) - f (observerArgument H C K L (z t) (C *ᵥ x t))))
        (Ici 0)) ∧
    (∀ (L : Matrix nx ny ℝ) (K : Matrix nk ny ℝ) (x z : nx → ℝ),
      H *ᵥ x - observerArgument H C K L z (C *ᵥ x) = (H - K * C) *ᵥ (x - estimate L z (C *ᵥ x))) ∧
    (∀ (X : Set (nx → ℝ)) (ℓ : ℝ) (L : Matrix nx ny ℝ) (K : Matrix nk ny ℝ) (x z ξ : nx → ℝ),
      (∀ a ∈ X, ∀ b ∈ X, (f (H *ᵥ a) - f (H *ᵥ b)) ⬝ᵥ (f (H *ᵥ a) - f (H *ᵥ b)) ≤
        ℓ ^ 2 * ((H *ᵥ (a - b)) ⬝ᵥ (H *ᵥ (a - b)))) →
      x ∈ X → ξ ∈ X → observerArgument H C K L z (C *ᵥ x) = H *ᵥ ξ →
      (f (H *ᵥ x) - f (observerArgument H C K L z (C *ᵥ x))) ⬝ᵥ
          (f (H *ᵥ x) - f (observerArgument H C K L z (C *ᵥ x))) ≤
        ℓ ^ 2 * (((H - K * C) *ᵥ (x - estimate L z (C *ᵥ x))) ⬝ᵥ
          ((H - K * C) *ᵥ (x - estimate L z (C *ᵥ x))))) ∧
    (∀ (J L : Matrix nx ny ℝ) (K : Matrix nk ny ℝ) (P : Matrix nx nx ℝ) (ℓ : ℝ),
      riccatiMatrix A G H C J L K P 1 (ℓ ^ 2 • 1) =
        (A - L * C * A - J * C)ᵀ * P + P * (A - L * C * A - J * C) +
          P * (1 - L * C) * G * Gᵀ * (1 - L * C)ᵀ * P + ℓ ^ 2 • ((H - K * C)ᵀ * (H - K * C))) ∧
    (∀ (J L : Matrix nx ny ℝ) (K : Matrix nk ny ℝ) (P : Matrix nx nx ℝ) (ℓ : ℝ)
        (x z : ℝ → nx → ℝ),
      P.PosSemidef → (-riccatiMatrix A G H C J L K P 1 (ℓ ^ 2 • 1)).PosDef →
      IsIntegralCurveOn x (fun _ ξ => A *ᵥ ξ + G *ᵥ f (H *ᵥ ξ)) (Ici 0) →
      IsIntegralCurveOn z (fun t => field A G H C J L K f (C *ᵥ x t)) (Ici 0) →
      (∀ t, 0 ≤ t →
        (f (H *ᵥ x t) - f (observerArgument H C K L (z t) (C *ᵥ x t))) ⬝ᵥ
            (f (H *ᵥ x t) - f (observerArgument H C K L (z t) (C *ᵥ x t))) ≤
          ℓ ^ 2 * (((H - K * C) *ᵥ (x t - estimate L (z t) (C *ᵥ x t))) ⬝ᵥ
            ((H - K * C) *ᵥ (x t - estimate L (z t) (C *ᵥ x t))))) →
      Tendsto (fun t => x t - estimate L (z t) (C *ᵥ x t)) atTop (𝓝 0)) ∧
    (∀ (ℓ : ℝ) (P : Matrix nx nx ℝ) (K : Matrix nk ny ℝ) (R S : Matrix nx ny ℝ),
      ℓ ≠ 0 → Pᵀ = P → IsUnit P →
      ((-riccatiMatrix A G H C (P⁻¹ * S) (P⁻¹ * R) K P 1 (ℓ ^ 2 • 1)).PosDef ↔
        ∃ Q : Matrix nx nx ℝ, Q.PosDef ∧
          (-fromBlocks (P * A - R * C * A - S * C + (P * A - R * C * A - S * C)ᵀ + Q)
            ((P - R * C) * G) (Gᵀ * (P - R * C)ᵀ) (-1)).PosDef ∧
          (-fromBlocks (-Q) (H - K * C)ᵀ (H - K * C) (-((ℓ ^ 2)⁻¹ • 1))).PosSemidef)) ∧
    (∀ ℓ : ℝ, ℓ ≠ 0 →
      ((∃ (P : Matrix nx nx ℝ) (J L : Matrix nx ny ℝ) (K : Matrix nk ny ℝ),
          P.PosDef ∧ (-riccatiMatrix A G H C J L K P 1 (ℓ ^ 2 • 1)).PosDef) ↔
        ∃ (P Q : Matrix nx nx ℝ) (K : Matrix nk ny ℝ) (R S : Matrix nx ny ℝ),
          P.PosDef ∧ Q.PosDef ∧
          (-fromBlocks (P * A - R * C * A - S * C + (P * A - R * C * A - S * C)ᵀ + Q)
            ((P - R * C) * G) (Gᵀ * (P - R * C)ᵀ) (-1)).PosDef ∧
          (-fromBlocks (-Q) (H - K * C)ᵀ (H - K * C) (-((ℓ ^ 2)⁻¹ • 1))).PosSemidef)) ∧
    (∀ (X : Set (nx → ℝ)) (V : Matrix nf nf ℝ) (W : Matrix nk nk ℝ) (L : Matrix nx ny ℝ)
        (K : Matrix nk ny ℝ) (x z ξ : nx → ℝ),
      (∀ a ∈ X, ∀ b ∈ X, (f (H *ᵥ a) - f (H *ᵥ b)) ⬝ᵥ (V *ᵥ (f (H *ᵥ a) - f (H *ᵥ b))) ≤
        (H *ᵥ (a - b)) ⬝ᵥ (W *ᵥ (H *ᵥ (a - b)))) →
      x ∈ X → ξ ∈ X → observerArgument H C K L z (C *ᵥ x) = H *ᵥ ξ →
      (f (H *ᵥ x) - f (observerArgument H C K L z (C *ᵥ x))) ⬝ᵥ
          (V *ᵥ (f (H *ᵥ x) - f (observerArgument H C K L z (C *ᵥ x)))) ≤
        ((H - K * C) *ᵥ (x - estimate L z (C *ᵥ x))) ⬝ᵥ
          (W *ᵥ ((H - K * C) *ᵥ (x - estimate L z (C *ᵥ x))))) ∧
    (∀ (V : Matrix nf nf ℝ) (W : Matrix nk nk ℝ) (J L : Matrix nx ny ℝ) (K : Matrix nk ny ℝ)
        (P : Matrix nx nx ℝ) (x z : ℝ → nx → ℝ),
      V.PosDef → P.PosSemidef → (-riccatiMatrix A G H C J L K P V W).PosDef →
      IsIntegralCurveOn x (fun _ ξ => A *ᵥ ξ + G *ᵥ f (H *ᵥ ξ)) (Ici 0) →
      IsIntegralCurveOn z (fun t => field A G H C J L K f (C *ᵥ x t)) (Ici 0) →
      (∀ t, 0 ≤ t →
        (f (H *ᵥ x t) - f (observerArgument H C K L (z t) (C *ᵥ x t))) ⬝ᵥ
            (V *ᵥ (f (H *ᵥ x t) - f (observerArgument H C K L (z t) (C *ᵥ x t)))) ≤
          ((H - K * C) *ᵥ (x t - estimate L (z t) (C *ᵥ x t))) ⬝ᵥ
            (W *ᵥ ((H - K * C) *ᵥ (x t - estimate L (z t) (C *ᵥ x t))))) →
      Tendsto (fun t => x t - estimate L (z t) (C *ᵥ x t)) atTop (𝓝 0)) ∧
    (∀ (V : Matrix nf nf ℝ) (W : Matrix nk nk ℝ) (P : Matrix nx nx ℝ) (K : Matrix nk ny ℝ)
        (R S : Matrix nx ny ℝ),
      V.PosDef → W.PosDef → Pᵀ = P → IsUnit P →
      ((-riccatiMatrix A G H C (P⁻¹ * S) (P⁻¹ * R) K P V W).PosDef ↔
        ∃ Q : Matrix nx nx ℝ, Q.PosDef ∧
          (-fromBlocks (P * A - R * C * A - S * C + (P * A - R * C * A - S * C)ᵀ + Q)
            ((P - R * C) * G) (Gᵀ * (P - R * C)ᵀ) (-V)).PosDef ∧
          (-fromBlocks (-Q) (H - K * C)ᵀ (H - K * C) (-W⁻¹)).PosSemidef)) ∧
    (∀ (V : Matrix nf nf ℝ) (W : Matrix nk nk ℝ), V.PosDef → W.PosDef →
      ((∃ (P : Matrix nx nx ℝ) (J L : Matrix nx ny ℝ) (K : Matrix nk ny ℝ),
          P.PosDef ∧ (-riccatiMatrix A G H C J L K P V W).PosDef) ↔
        ∃ (P Q : Matrix nx nx ℝ) (K : Matrix nk ny ℝ) (R S : Matrix nx ny ℝ),
          P.PosDef ∧ Q.PosDef ∧
          (-fromBlocks (P * A - R * C * A - S * C + (P * A - R * C * A - S * C)ᵀ + Q)
            ((P - R * C) * G) (Gᵀ * (P - R * C)ᵀ) (-V)).PosDef ∧
          (-fromBlocks (-Q) (H - K * C)ᵀ (H - K * C) (-W⁻¹)).PosSemidef)) :=
  ⟨fun J L K _ _ hx hz t ht => hasDerivWithinAt_error A G H C J L K f (hx t ht) (hz t ht),
    fun L K x z => mulVec_sub_observerArgument H C K L x z,
    fun _ _ _ _ _ _ _ hLip hx hξ hv => lipschitz_bound_of_mem hLip hx hξ hv,
    fun J L K P ℓ => riccatiMatrix_one_smul_one A G H C J L K P ℓ,
    fun _ _ _ _ _ _ _ hP hR hx hz hf => tendsto_error_of_lipschitz hP hR hx hz hf,
    fun _ _ K R S hℓ hPs hPu =>
      neg_riccatiMatrix_one_smul_one_inv_mul_posDef_iff A G H C K R S hPs hPu hℓ,
    fun _ hℓ => exists_neg_riccatiMatrix_one_smul_one_posDef_iff A G H C hℓ,
    fun _ _ _ _ _ _ _ _ hLip hx hξ hv => weighted_bound_of_mem hLip hx hξ hv,
    fun _ _ _ _ _ _ _ _ hV hP hR hx hz hf => tendsto_error_of_riccatiMatrix hP hV hR hx hz hf,
    fun _ _ _ K R S hV hW hPs hPu =>
      neg_riccatiMatrix_inv_mul_posDef_iff A G H C K R S hPs hPu hV hW,
    fun _ _ hV hW => exists_neg_riccatiMatrix_posDef_iff A G H C hV hW⟩

end MathlibExt.Analysis.Control.RiccatiObserver
