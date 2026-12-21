/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic

/-!
# Control Lyapunov functions for control-affine systems

For a control-affine system $\dot x = f(x) + g(x) u$ with state $x$ in a real normed space and
unrestricted controls $u$ in another, write $L_f V(x) = DV(x)\,f(x)$ and
$L_g V(x) = DV(x) \circ g(x)$ for the Lie derivatives of a differentiable function $V$. This
module defines control Lyapunov functions, the small control property and exponentially
stabilizing control Lyapunov functions (E. D. Sontag, *Mathematical Control Theory*, 2nd ed.,
1998, Section 5.9; A. D. Ames, X. Xu, J. W. Grizzle and P. Tabuada, IEEE TAC 62 (2017),
Section IV-A), and proves that the two forms of the decrease condition of a control Lyapunov
function agree at every state $x$: "$L_g V(x) = 0$ implies $L_f V(x) < 0$", and
"$\inf_u (L_f V(x) + L_g V(x)\,u) < 0$" with the infimum taken in the extended reals.

## Main definitions

* `ControlTheory.IsControlLyapunovFunction`: global control Lyapunov functions.
* `ControlTheory.HasSmallControlProperty`: the small control property of a control Lyapunov
  function.
* `ControlTheory.IsExpStabilizingCLF`: exponentially stabilizing control Lyapunov functions on an
  open domain containing the origin.
* `WantedExt.Physics.controlLyapunovFunction_definitions`: the three predicates on Euclidean
  state and control spaces, together with their defining equivalences, including both forms of
  the decrease condition.

## Implementation notes

If $L_g V(x) \ne 0$, the affine map $u \mapsto L_f V(x) + L_g V(x)\,u$ takes every real value,
so its infimum is $-\infty$ and the decrease condition holds at $x$ in both forms; if
$L_g V(x) = 0$, both forms say $L_f V(x) < 0$.

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed.,
  Springer, 1998.
* E. D. Sontag, *A 'universal' construction of Artstein's theorem on nonlinear stabilization*,
  Systems & Control Letters 13 (1989) 117–123.
* A. D. Ames, X. Xu, J. W. Grizzle and P. Tabuada, *Control barrier function based quadratic
  programs for safety critical systems*, IEEE Trans. Automat. Control 62 (2017) 3861–3876.
-/

@[expose] public section

open Filter
open scoped ContDiff

namespace ControlTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

-- `V` is a control Lyapunov function for `x' = f x + g x u` on all of `E`: `f` and `g` are smooth
-- with `f 0 = 0`; `V` is smooth, nonnegative and positive definite, and tends to infinity with
-- `‖x‖`; and `L_f V(x) < 0` at every `x ≠ 0` where `L_g V(x) = 0`.
@[nolint docBlame]
def IsControlLyapunovFunction (f : E → E) (g : E → F →L[ℝ] E) (V : E → ℝ) : Prop :=
  (ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ f 0 = 0) ∧
    (ContDiff ℝ ∞ V ∧ (∀ x, 0 ≤ V x) ∧ V 0 = 0 ∧ (∀ x, x ≠ 0 → 0 < V x) ∧
      Tendsto V (comap (fun x : E => ‖x‖) atTop) atTop) ∧
    ∀ x : E, x ≠ 0 → (fderiv ℝ V x).comp (g x) = 0 → fderiv ℝ V x (f x) < 0

-- The small control property of a control Lyapunov function `V`: for every `ε > 0` there is
-- `δ > 0` such that every `x` with `0 < ‖x‖ < δ` has a control `u` with `‖u‖ < ε` and
-- `L_f V(x) + L_g V(x) u < 0`.
@[nolint docBlame]
def HasSmallControlProperty (f : E → E) (g : E → F →L[ℝ] E) (V : E → ℝ) : Prop :=
  IsControlLyapunovFunction f g V ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : E, 0 < ‖x‖ → ‖x‖ < δ →
      ∃ u : F, ‖u‖ < ε ∧ fderiv ℝ V x (f x) + (fderiv ℝ V x).comp (g x) u < 0

-- `V` is an exponentially stabilizing control Lyapunov function on `D` with constants
-- `c₁, c₂, c₃ > 0`: `D` is open and contains `0`, `f` and `g` are smooth on `D` with `f 0 = 0`,
-- `V` is `C¹` and nonnegative on `D`, and on `D`, `c₁ ‖x‖² ≤ V x ≤ c₂ ‖x‖²` and
-- `inf_u (L_f V(x) + L_g V(x) u) ≤ -c₃ V x`, the infimum taken in the extended reals.
@[nolint docBlame]
def IsExpStabilizingCLF (D : Set E) (f : E → E) (g : E → F →L[ℝ] E) (c₁ c₂ c₃ : ℝ)
    (V : E → ℝ) : Prop :=
  IsOpen D ∧ (0 : E) ∈ D ∧ ContDiffOn ℝ ∞ f D ∧ ContDiffOn ℝ ∞ g D ∧
    f 0 = 0 ∧ ContDiffOn ℝ 1 V D ∧ (∀ x ∈ D, 0 ≤ V x) ∧
    0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
    ∀ x ∈ D, c₁ * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ c₂ * ‖x‖ ^ 2 ∧
      (⨅ u : F, ((fderiv ℝ V x (f x) + (fderiv ℝ V x).comp (g x) u : ℝ) : EReal)) ≤
        ((-c₃ * V x : ℝ) : EReal)

-- The two forms of the decrease condition agree: for `α : ℝ` and a continuous linear functional
-- `L`, `L = 0 → α < 0` holds exactly when the extended-real infimum of `α + L u` over `u` is
-- negative.
private theorem imp_lt_zero_iff_iInf_lt_zero (α : ℝ) (L : F →L[ℝ] ℝ) :
    (L = 0 → α < 0) ↔ (⨅ u : F, ((α + L u : ℝ) : EReal)) < 0 := by
  by_cases hL : L = 0
  · subst hL
    simp only [zero_apply, add_zero, iInf_const, forall_const]
    exact_mod_cast Iff.rfl
  · simp only [hL, IsEmpty.forall_iff, true_iff]
    obtain ⟨u₀, hu₀⟩ : ∃ u₀, L u₀ ≠ 0 := by
      by_contra h
      simp only [ne_eq, not_exists, not_not] at h
      exact hL (ContinuousLinearMap.ext h)
    refine lt_of_le_of_lt (iInf_le _ ((-(α + 1) / L u₀) • u₀)) ?_
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu₀]
    exact_mod_cast (show α + -(α + 1) < 0 by linarith)

-- Control Lyapunov functions, characterized with the decrease condition in its infimum form.
theorem isControlLyapunovFunction_iff_iInf (f : E → E) (g : E → F →L[ℝ] E) (V : E → ℝ) :
    IsControlLyapunovFunction f g V ↔
      (ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ f 0 = 0) ∧
        (ContDiff ℝ ∞ V ∧ (∀ x, 0 ≤ V x) ∧ V 0 = 0 ∧ (∀ x, x ≠ 0 → 0 < V x) ∧
          Tendsto V (comap (fun x : E => ‖x‖) atTop) atTop) ∧
        ∀ x : E, x ≠ 0 →
          (⨅ u : F, ((fderiv ℝ V x (f x) + (fderiv ℝ V x).comp (g x) u : ℝ) : EReal)) < 0 :=
  and_congr_right' <| and_congr_right' <| forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    imp_lt_zero_iff_iInf_lt_zero _ _

end ControlTheory

namespace WantedExt.Physics

/-- **Control Lyapunov functions for control-affine systems.**
For `x' = f x + g x u` with unrestricted real controls, `f` and `g` are smooth and `f 0 = 0`.
These conditions hold on the whole state space for the global CLF and small control property,
and on the open domain `D` containing `0` for the exponentially stabilizing CLF.
The three predicates are recorded together with their defining equivalences.

States and controls use Euclidean norms. The matrix `g x` is represented by a continuous linear
map, and `a` and `b` are the Lie derivatives `L_f V` and `L_g V`. Global CLFs are smooth,
nonnegative, positive definite and radially unbounded. Their decrease condition is recorded both
as `L_g V = 0 → L_f V < 0` off the origin and as a strictly negative control infimum. The small
control property requires arbitrarily small controls uniformly near the origin. ES-CLFs require
only `C¹` regularity of `V` on an open domain containing the origin, positive constants and the
quadratic and decay bounds there. Ambient representatives may be arbitrary outside that domain.
Infima are taken in the extended reals to include the value `-∞` for unbounded control directions.

Source: E. D. Sontag, *A 'Universal' Construction of Artstein's Theorem on Nonlinear
Stabilization*, Systems & Control Letters 13 (1989), 117–123, §§1–2: global CLFs and the
small control property. doi:10.1016/0167-6911(89)90028-5.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Springer, 1998, §5.9, (5.52)–(5.54): the two decrease tests and the small control
property. doi:10.1007/978-1-4612-0577-7.

Source: A. D. Ames, X. Xu, J. W. Grizzle and P. Tabuada, *Control Barrier Function Based
Quadratic Programs for Safety Critical Systems*, IEEE TAC 62 (2017), 3861–3876, §IV-A
(arXiv:1609.06408v2, Definition 6, (30)–(31)). Here the controlled coordinate is the whole
state, the input set is all of Euclidean control space, and the three positive constants are
given. doi:10.1109/TAC.2016.2638961. -/
@[nolint defsWithUnderscore]
def controlLyapunovFunction_definitions (n m : ℕ) :
    let X := EuclideanSpace ℝ (Fin n)
    let U := EuclideanSpace ℝ (Fin m)
    let P := (X → X) → (X → U →L[ℝ] X) → (X → ℝ) → Prop
    let Q := Set X → (X → X) → (X → U →L[ℝ] X) → ℝ → ℝ → ℝ → (X → ℝ) → Prop
    let a := fun (f : X → X) (V : X → ℝ) (x : X) => fderiv ℝ V x (f x)
    let b := fun (g : X → U →L[ℝ] X) (V : X → ℝ) (x : X) =>
      (fderiv ℝ V x).comp (g x)
    let globalSystem := fun (f : X → X) (g : X → U →L[ℝ] X) =>
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ f 0 = 0
    let positiveProper := fun (V : X → ℝ) =>
      ContDiff ℝ ∞ V ∧ (∀ x, 0 ≤ V x) ∧ V 0 = 0 ∧
      (∀ x, x ≠ 0 → 0 < V x) ∧
      Tendsto V (comap (fun x : X => ‖x‖) atTop) atTop
    { predicates : P × P × Q //
      let IsCLF := predicates.1
      let HasSCP := predicates.2.1
      let IsESCLF := predicates.2.2
      (∀ f g V, IsCLF f g V ↔
        globalSystem f g ∧ positiveProper V ∧
          ∀ x : X, x ≠ 0 → b g V x = 0 → a f V x < 0) ∧
      (∀ f g V, IsCLF f g V ↔
        globalSystem f g ∧ positiveProper V ∧
          ∀ x : X, x ≠ 0 →
            (⨅ u : U, ((a f V x + b g V x u : ℝ) : EReal)) < 0) ∧
      (∀ f g V, HasSCP f g V ↔
        IsCLF f g V ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x : X, 0 < ‖x‖ → ‖x‖ < δ →
            ∃ u : U, ‖u‖ < ε ∧ a f V x + b g V x u < 0) ∧
      (∀ D f g c₁ c₂ c₃ V, IsESCLF D f g c₁ c₂ c₃ V ↔
        IsOpen D ∧ (0 : X) ∈ D ∧ ContDiffOn ℝ ∞ f D ∧ ContDiffOn ℝ ∞ g D ∧
          f 0 = 0 ∧ ContDiffOn ℝ 1 V D ∧ (∀ x ∈ D, 0 ≤ V x) ∧
          0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
          ∀ x ∈ D, c₁ * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ c₂ * ‖x‖ ^ 2 ∧
            (⨅ u : U, ((a f V x + b g V x u : ℝ) : EReal)) ≤
              ((-c₃ * V x : ℝ) : EReal)) } :=
  ⟨(fun f g V ↦ ControlTheory.IsControlLyapunovFunction f g V,
      fun f g V ↦ ControlTheory.HasSmallControlProperty f g V,
      fun D f g c₁ c₂ c₃ V ↦ ControlTheory.IsExpStabilizingCLF D f g c₁ c₂ c₃ V),
    fun _ _ _ ↦ Iff.rfl,
    fun f g V ↦ ControlTheory.isControlLyapunovFunction_iff_iInf f g V,
    fun _ _ _ ↦ Iff.rfl,
    fun _ _ _ _ _ _ _ ↦ Iff.rfl⟩

end WantedExt.Physics
