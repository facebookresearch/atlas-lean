/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import MathlibExt.LinearAlgebra.Matrix.MMatrix

/-!
# Lyapunov, asymptotic and bounded-input bounded-output stability of linear systems (wanted)

For real matrices `A`, `B`, `C`, `D` of sizes `n × n`, `n × m`, `p × n` and `p × m`, acting on
Euclidean spaces, this module states the relations between Lyapunov stability, asymptotic
stability, exponential stability and the Hurwitz property of `A`, and bounded-input
bounded-output stability of `ẋ = A x + B u`, `y = C x + D u`, together with the discrete-time
analogues for `x (k + 1) = A x k + B u k`, the witnesses that separate the notions, and the
finite-horizon output bound.

## References

* [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  2nd ed. (§5.5, Proposition 5.5.5, pp. 212–213; §7.3, pp. 327–328; Appendix C.5,
  Proposition C.5.1 and Definition C.5.2, pp. 491–492)][sontag1998mathematical]
-/

@[expose] public section

open Filter
open scoped Topology

namespace WantedExt.Analysis.LinearSystemStabilityWanted

/-- **Lyapunov, asymptotic and bounded-input bounded-output stability of linear systems.**
Vectors lie in the Euclidean spaces `ℝⁿ`, and a real `k × l` matrix `M` acts as the continuous
linear map `ℝˡ → ℝᵏ`, `x ↦ M x`; `‖M‖` is its operator norm for the Euclidean norms. A matrix
`A ∈ ℝⁿˣⁿ` is called

* *Lyapunov stable* if some `K` bounds `‖exp (t A)‖` for every `t ≥ 0`;
* *asymptotically stable* if `exp (t A) x₀ → 0` as `t → ∞` for every `x₀ ∈ ℝⁿ`;
* *exponentially stable* if there are `M > 0` and `c > 0` with
  `‖exp (t A)‖ ≤ M e^{-c t}` for every `t ≥ 0`;
* *Hurwitz* if every complex eigenvalue has negative real part (`Matrix.IsHurwitz`).

For `B ∈ ℝⁿˣᵐ`, `C ∈ ℝᵖˣⁿ` and `D ∈ ℝᵖˣᵐ`, the system `ẋ = A x + B u`, `y = C x + D u` is
*bounded-input bounded-output stable with gain `γ`* if for every input `u : ℝ → ℝᵐ` that is
continuous on `[0, ∞)` with `‖u‖` bounded there, and every `x : ℝ → ℝⁿ` with `x 0 = 0` and
derivative `A x t + B u t` within `[0, ∞)` at every `t ≥ 0`, the output satisfies
`‖C x t + D u t‖ ≤ γ · sup_{s ≥ 0} ‖u s‖` for every `t ≥ 0`. Then, for all sizes `n`, `m`, `p`:

(1) `A` is asymptotically stable if and only if it is exponentially stable, and exponentially
stable if and only if it is Hurwitz.

(2) `A` is Lyapunov stable if and only if every `x : ℝ → ℝⁿ` with derivative `A x t` within
`[0, ∞)` at every `t ≥ 0` is bounded on `[0, ∞)`.

(3) Asymptotic stability implies Lyapunov stability. The `1 × 1` zero matrix is Lyapunov stable
and not asymptotically stable. The matrix `J = !![0, 1; 0, 0]` has only complex eigenvalues
with nonpositive real part, `exp (t J) = !![1, t; 0, 1]` for every real `t`, and `J` is not
Lyapunov stable.

(4) If `‖exp (t A)‖ ≤ M e^{-c t}` for every `t ≥ 0`, with `M > 0` and `c > 0`, the system is
bounded-input bounded-output stable with gain `‖C‖ ‖B‖ M / c + ‖D‖`, for every `B`, `C`, `D`.
For `A = !![1, 0; 0, -1]`, `B = !![0; 1]`, `C = !![0, 1]` and `D = 0`, the system is
bounded-input bounded-output stable with gain `1`, and `A` is not Hurwitz.

(5) For every `T > 0`, every `x₀ ∈ ℝⁿ`, every input `u` continuous on `[0, T]` and every
`x : ℝ → ℝⁿ` with `x 0 = x₀` and derivative `A x t + B u t` within `[0, T]` at every
`t ∈ [0, T]`, the output satisfies
`‖C x t + D u t‖ ≤ ‖C‖ K_T (‖x₀‖ + T ‖B‖ U) + ‖D‖ U` for every `t ∈ [0, T]`, where
`K_T = sup_{0 ≤ s ≤ T} ‖exp (s A)‖` and `U = sup_{0 ≤ s ≤ T} ‖u s‖`. The `1 × 1` identity
matrix is not Lyapunov stable.

In discrete time, `A` is called Lyapunov stable if some `K` bounds `‖A ^ k‖` for every
`k ∈ ℕ`; asymptotically stable if `A ^ k x₀ → 0` for every `x₀`; geometrically stable if there
are `M > 0` and `0 ≤ r < 1` with `‖A ^ k‖ ≤ M r ^ k` for every `k`; and convergent if every
complex eigenvalue has modulus less than `1`. The system `x (k + 1) = A x k + B u k`,
`y k = C x k + D u k` is bounded-input bounded-output stable with gain `γ` if for every input
`u : ℕ → ℝᵐ` with `‖u‖` bounded and every such `x` with `x 0 = 0`,
`‖C x k + D u k‖ ≤ γ · sup_j ‖u j‖` for every `k`. Then:

(6) `A` is asymptotically stable if and only if it is geometrically stable, and geometrically
stable if and only if it is convergent.

(7) `A` is Lyapunov stable if and only if every solution of `x (k + 1) = A x k` is bounded.

(8) Asymptotic stability implies Lyapunov stability. The `1 × 1` identity matrix is Lyapunov
stable and not asymptotically stable. The matrix `J = !![1, 1; 0, 1]` has only complex
eigenvalues of modulus at most `1`, `J ^ k = !![1, k; 0, 1]` for every `k`, and `J` is not
Lyapunov stable.

(9) If `‖A ^ k‖ ≤ M r ^ k` for every `k`, with `M > 0` and `0 ≤ r < 1`, the system is
bounded-input bounded-output stable with gain `‖C‖ ‖B‖ M / (1 - r) + ‖D‖`, for every `B`,
`C`, `D`. For `A = !![2, 0; 0, 1/2]` with the same `B`, `C` and `D = 0` as in item 4, the
system is bounded-input bounded-output stable with some gain, and `A` is not convergent.

(10) For every `T ∈ ℕ`, every `x₀`, every input `u : ℕ → ℝᵐ` and every `x` with `x 0 = x₀` and
`x (k + 1) = A x k + B u k` for every `k < T`, the output satisfies
`‖C x k + D u k‖ ≤ ‖C‖ K_T (‖x₀‖ + T ‖B‖ U) + ‖D‖ U` for every `k ≤ T`, where
`K_T = max_{j ≤ T} ‖A ^ j‖` and `U = max_{j ≤ T} ‖u j‖`.

Source: [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*
(Appendix C.5, Proposition C.5.1 and Definition C.5.2, pp. 491–492)][sontag1998mathematical]
for the equivalence of asymptotic stability and the Hurwitz (convergent) property in items 1
and 6; [the same book (§5.5, Proposition 5.5.5 and its proof, pp. 212–213)][sontag1998mathematical]
for the uniform bound on `‖exp (t A)‖` and `‖A ^ k‖` behind items 3 and 8; and [the same book
(§7.3, the definition of uniform bounded-input bounded-output stability and Lemma 7.3.1,
p. 327, and Proposition 7.3.3, p. 328)][sontag1998mathematical] for the fact that a Hurwitz
(convergent) `A` makes the system with `D = 0` and essentially bounded inputs uniformly
bounded-input bounded-output stable, in items 4 and 9. The source does not prove the
exponential and geometric bounds of items 1 and 6 (stated for any norm by
`isHurwitz_iff_exponential_stability` in `MathlibExt.Analysis.ExponentialStability` and
`exponential_stability_linear_difference_equations` in
`MathlibExt.Analysis.ExponentialStabilityLinearDifferenceEquations`), items 2 and 7, the
witnesses of items 3, 4, 5, 8 and 9, the explicit gains of items 4 and 9 (the source bounds
the gain by the `L¹` norm of the impulse response, not in terms of `M`, `c` or `r`, and its
system has no `D` term), or the finite-horizon bounds of items 5 and 10. -/
theorem_wanted lyapunov_asymptotic_and_bibo_stability_of_linear_systems :
    let act : ∀ {k l : ℕ}, Matrix (Fin k) (Fin l) ℝ →
        EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      fun M => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
    -- continuous time
    let lyapunov : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Prop := fun A =>
      ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → ‖act (NormedSpace.exp (t • A))‖ ≤ K
    let asymptotic : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Prop := fun A =>
      ∀ x₀, Tendsto (fun t : ℝ => act (NormedSpace.exp (t • A)) x₀) atTop (𝓝 0)
    let exponential : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Prop := fun A =>
      ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
        ‖act (NormedSpace.exp (t • A))‖ ≤ M * Real.exp (-(c * t))
    let bibo : ∀ {n m p : ℕ}, Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ →
        Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin m) ℝ → ℝ → Prop :=
      fun A B C D γ => ∀ (u : ℝ → EuclideanSpace ℝ (Fin _)) (x : ℝ → EuclideanSpace ℝ (Fin _)),
        ContinuousOn u (Set.Ici 0) → BddAbove ((fun s => ‖u s‖) '' Set.Ici 0) → x 0 = 0 →
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (act A (x t) + act B (u t)) (Set.Ici 0) t) →
        ∀ t : ℝ, 0 ≤ t →
          ‖act C (x t) + act D (u t)‖ ≤ γ * sSup ((fun s => ‖u s‖) '' Set.Ici 0)
    -- discrete time
    let lyapunovD : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Prop := fun A =>
      ∃ K : ℝ, ∀ k : ℕ, ‖act (A ^ k)‖ ≤ K
    let asymptoticD : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Prop := fun A =>
      ∀ x₀, Tendsto (fun k : ℕ => act (A ^ k) x₀) atTop (𝓝 0)
    let geometricD : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Prop := fun A =>
      ∃ M r : ℝ, 0 < M ∧ 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ, ‖act (A ^ k)‖ ≤ M * r ^ k
    let convergent : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Prop := fun A =>
      ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖μ‖ < 1
    let biboD : ∀ {n m p : ℕ}, Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ →
        Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin m) ℝ → ℝ → Prop :=
      fun A B C D γ => ∀ (u : ℕ → EuclideanSpace ℝ (Fin _)) (x : ℕ → EuclideanSpace ℝ (Fin _)),
        BddAbove (Set.range fun k => ‖u k‖) → x 0 = 0 →
        (∀ k : ℕ, x (k + 1) = act A (x k) + act B (u k)) →
        ∀ k : ℕ, ‖act C (x k) + act D (u k)‖ ≤ γ * ⨆ j : ℕ, ‖u j‖
    -- the witnesses
    let B₀ : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C₀ : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    -- items 1–5 (continuous time)
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (asymptotic A ↔ exponential A) ∧ (exponential A ↔ A.IsHurwitz)) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      lyapunov A ↔ ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (act A (x t)) (Set.Ici 0) t) →
          ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ K) ∧
    ((∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), asymptotic A → lyapunov A) ∧
      (lyapunov (0 : Matrix (Fin 1) (Fin 1) ℝ) ∧ ¬ asymptotic (0 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      ((∀ μ ∈ spectrum ℂ ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)),
          μ.re ≤ 0) ∧
        (∀ t : ℝ, NormedSpace.exp (t • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) =
          !![1, t; 0, 1]) ∧
        ¬ lyapunov (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    ((∀ (n m p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
        (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (M c : ℝ),
        0 < M → 0 < c →
        (∀ t : ℝ, 0 ≤ t → ‖act (NormedSpace.exp (t • A))‖ ≤ M * Real.exp (-(c * t))) →
          bibo A B C D (‖act C‖ * ‖act B‖ * M / c + ‖act D‖)) ∧
      (bibo (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) B₀ C₀ 0 1 ∧
        ¬ (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz)) ∧
    ((∀ (n m p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
        (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (T : ℝ)
        (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m))
        (x : ℝ → EuclideanSpace ℝ (Fin n)),
        0 < T → ContinuousOn u (Set.Icc 0 T) → x 0 = x₀ →
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (act A (x t) + act B (u t)) (Set.Icc 0 T) t) →
        ∀ t ∈ Set.Icc 0 T, ‖act C (x t) + act D (u t)‖ ≤
          ‖act C‖ * sSup ((fun s => ‖act (NormedSpace.exp (s • A))‖) '' Set.Icc 0 T) *
              (‖x₀‖ + T * ‖act B‖ * sSup ((fun s => ‖u s‖) '' Set.Icc 0 T)) +
            ‖act D‖ * sSup ((fun s => ‖u s‖) '' Set.Icc 0 T)) ∧
      ¬ lyapunov (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    -- items 6–10 (discrete time)
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (asymptoticD A ↔ geometricD A) ∧ (geometricD A ↔ convergent A)) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      lyapunovD A ↔ ∀ x : ℕ → EuclideanSpace ℝ (Fin n),
        (∀ k : ℕ, x (k + 1) = act A (x k)) → ∃ K : ℝ, ∀ k : ℕ, ‖x k‖ ≤ K) ∧
    ((∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), asymptoticD A → lyapunovD A) ∧
      (lyapunovD (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
        ¬ asymptoticD (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      ((∀ μ ∈ spectrum ℂ ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)),
          ‖μ‖ ≤ 1) ∧
        (∀ k : ℕ, (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ k = !![1, (k : ℝ); 0, 1]) ∧
        ¬ lyapunovD (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    ((∀ (n m p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
        (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (M r : ℝ),
        0 < M → 0 ≤ r → r < 1 → (∀ k : ℕ, ‖act (A ^ k)‖ ≤ M * r ^ k) →
          biboD A B C D (‖act C‖ * ‖act B‖ * M / (1 - r) + ‖act D‖)) ∧
      ((∃ γ : ℝ, biboD (!![2, 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) B₀ C₀ 0 γ) ∧
        ¬ convergent (!![2, 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    (∀ (n m p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
        (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (T : ℕ)
        (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
        (x : ℕ → EuclideanSpace ℝ (Fin n)),
        x 0 = x₀ → (∀ k < T, x (k + 1) = act A (x k) + act B (u k)) →
        ∀ k ≤ T, ‖act C (x k) + act D (u k)‖ ≤
          ‖act C‖ * (⨆ j : Fin (T + 1), ‖act (A ^ (j : ℕ))‖) *
              (‖x₀‖ + T * ‖act B‖ * ⨆ j : Fin (T + 1), ‖u j‖) +
            ‖act D‖ * ⨆ j : Fin (T + 1), ‖u j‖)

end WantedExt.Analysis.LinearSystemStabilityWanted
