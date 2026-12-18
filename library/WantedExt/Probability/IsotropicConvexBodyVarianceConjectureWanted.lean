/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The variance conjecture for convex bodies (general and isotropic forms)

Mini-Workshop: Perspectives in High-Dimensional Probability and Convexity, Oberwolfach Rep. 14
(2017), no. 1, 499–526, doi:10.4171/owr/2017/10.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OWR-15215-005`), CC BY 4.0.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Compactness.Compact
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Probability.IsotropicConvexBodyVarianceConjectureWanted

open MeasureTheory

/-- `ℝⁿ`. -/
abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `K` is an isotropic convex body: compact, convex, with nonempty interior, volume `1`,
barycentre `0` and `∫_K xᵢ xⱼ = L² δᵢⱼ` for some `L`. -/
def IsIsotropicConvexBody {n : ℕ} (K : Set (Rn n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ volume K = 1 ∧
    (∀ i, ∫ x in K, x i = 0) ∧ ∃ L : ℝ, ∀ i j, ∫ x in K, x i * x j = if i = j then L ^ 2 else 0

/-- `K` is a convex body: compact, convex, with nonempty interior. -/
def IsConvexBody {n : ℕ} (K : Set (Rn n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- The expectation `E f(X) = vol(K)⁻¹ ∫_K f` for `X` uniformly distributed on `K`. -/
noncomputable def uniformMean {n : ℕ} (K : Set (Rn n)) (f : Rn n → ℝ) : ℝ :=
  (volume K).toReal⁻¹ * ∫ x in K, f x

/-- The variance conjecture as stated in the source: there is an absolute constant `C` such that
for every convex body `K ⊂ ℝⁿ` and `X` uniformly distributed on `K`,
`Var |X|² ≤ C sup_{θ ∈ S^{n-1}} E⟨X, θ⟩² E|X|²`. -/
def conjecture : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (K : Set (Rn n)), IsConvexBody K →
    uniformMean K (fun x => ‖x‖ ^ 4) - uniformMean K (fun x => ‖x‖ ^ 2) ^ 2 ≤
      C * (⨆ θ : {θ : Rn n // ‖θ‖ = 1}, uniformMean K fun x => inner ℝ x θ.1 ^ 2) *
        uniformMean K fun x => ‖x‖ ^ 2

/-- The isotropic case of the Oberwolfach report's statement: for `X` uniform on an isotropic convex
body `K ⊂ ℝⁿ` (volume `1`, so expectations are plain integrals over `K`),
`Var |X|² ≤ C sup_{θ ∈ S^{n-1}} E⟨X, θ⟩² E|X|²` with one absolute constant `C`. -/
def conjectureIsotropic : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (K : Set (Rn n)), IsIsotropicConvexBody K →
    (∫ x in K, ‖x‖ ^ 4) - (∫ x in K, ‖x‖ ^ 2) ^ 2 ≤
      C * (⨆ θ : {θ : Rn n // ‖θ‖ = 1}, ∫ x in K, inner ℝ x θ.1 ^ 2) * ∫ x in K, ‖x‖ ^ 2

/--
The statement that there is a real `C` such that for every `n` and every compact convex `K ⊆ ℝⁿ`
with nonempty interior, writing `E f = vol(K)⁻¹ ∫_K f` for `X` uniformly distributed on `K`,
`E ‖X‖⁴ - (E ‖X‖²)² ≤ C * (⨆ θ, E ⟨X, θ⟩²) * E ‖X‖²`, the supremum over unit vectors `θ`.

Alonso-Gutiérrez and Bastero (2018) state the variance conjecture for isotropic log-concave random
vectors (their Conjecture 1.1) and a general form for centred log-concave random vectors (their
Conjecture 1.3), and write that "Not many examples are known to verify these conjectures".

Unrefereed preprints claim bounds for log-concave random vectors `X` in `ℝⁿ` with mean zero and
identity covariance: Y. Chen and B. Klartag, Digesting the proof of the sharp thin-shell inequality,
arXiv:2607.23307 (25 July 2026), claim `Var(|X|²) ≤ 8n`; B. Klartag and J. Lehec, Thin-shell bounds
via parallel coupling, arXiv:2507.15495 (v1 21 July 2025), claim `E(|X| - √n)² ≤ C`; and P. Bizeul,
B. Klartag and J. Lehec, Presenting a proof of the Kannan-Lovasz-Simonovits conjecture,
arXiv:2610.05474 (4 October 2026), claim a proof of the KLS conjecture and write that it "implies
(7) simply by applying the Poincaré inequality to x ↦ |x|²", (7) being `Var(|X|²) ≤ Cn`.

Source: Mini-Workshop: Perspectives in High-Dimensional Probability and Convexity, Oberwolfach Rep.
14 (2017), no. 1, 499–526, doi:10.4171/owr/2017/10; D. Alonso-Gutiérrez and J. Bastero, The variance
conjecture on hyperplane projections of the ℓ_p^n balls, Rev. Mat. Iberoam. 34 (2018), no. 2,
879–904, doi:10.4171/rmi/1007, §1.
-/
public theorem_wanted conjecture_holds : conjecture

/--
The statement that there is a real `C` such that for every `n` and every isotropic convex body
`K ⊆ ℝⁿ` (compact, convex, with nonempty interior, volume `1`, `∫_K xᵢ = 0` for every `i`, and
`∫_K xᵢ xⱼ = L² δᵢⱼ` for some real `L`),
`∫_K ‖x‖⁴ - (∫_K ‖x‖²)² ≤ C * (⨆ θ, ∫_K ⟨x, θ⟩²) * ∫_K ‖x‖²`, the supremum over unit vectors `θ`.

Alonso-Gutiérrez and Bastero (2018) state the variance conjecture for isotropic log-concave random
vectors as their Conjecture 1.1 ("for every isotropic log-concave random vector X,
Var|X|² ≤ C E|X|² = Cn") and write that "Not many examples are known to verify these conjectures".

Unrefereed preprints claim bounds for log-concave random vectors `X` in `ℝⁿ` with mean zero and
identity covariance: Y. Chen and B. Klartag, Digesting the proof of the sharp thin-shell inequality,
arXiv:2607.23307 (25 July 2026), claim `Var(|X|²) ≤ 8n`; B. Klartag and J. Lehec, Thin-shell bounds
via parallel coupling, arXiv:2507.15495 (v1 21 July 2025), claim `E(|X| - √n)² ≤ C`; and P. Bizeul,
B. Klartag and J. Lehec, Presenting a proof of the Kannan-Lovasz-Simonovits conjecture,
arXiv:2610.05474 (4 October 2026), claim a proof of the KLS conjecture and write that it "implies
(7) simply by applying the Poincaré inequality to x ↦ |x|²", (7) being `Var(|X|²) ≤ Cn`. Chen and
Klartag also write that "among isotropic random vectors distributed uniformly on convex bodies in
ℝⁿ, the quantity Var(|X|²) is maximized by the uniform distribution on a regular simplex".

Source: Mini-Workshop: Perspectives in High-Dimensional Probability and Convexity, Oberwolfach Rep.
14 (2017), no. 1, 499–526, doi:10.4171/owr/2017/10; D. Alonso-Gutiérrez and J. Bastero, The variance
conjecture on hyperplane projections of the ℓ_p^n balls, Rev. Mat. Iberoam. 34 (2018), no. 2,
879–904, doi:10.4171/rmi/1007, §1.
-/
public theorem_wanted conjectureIsotropic_holds : conjectureIsotropic

end MathlibExt.Probability.IsotropicConvexBodyVarianceConjectureWanted
