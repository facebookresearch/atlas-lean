/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.CylinderSobolev

/-!
# The spaces `H(div; Ω)` and `H(curl; Ω)`

On a bounded Lipschitz domain `Ω`, the graph norms on `L²` classes with `L²` weak divergence
or (in dimension three) `L²` weak curl are `(‖q‖² + ‖div q‖²)^{1/2}` and
`(‖u‖² + ‖curl u‖²)^{1/2}`. On arbitrary sets the formulas take supplied witnesses.
The weak divergence is `MathlibExt.Analysis.PDE.CylinderSobolev.IsWeakDivergenceOn`; test
functions are `MathlibExt.Analysis.PDE.EllipticRegularityWanted.IsTestFunctionOn`.

## Main definitions

* `MemHDivOn Ω q`: `q ∈ L²(Ω)^d` with a weak divergence in `L²(Ω)`.
* `hDivNorm Ω q g`: the `H(div)` norm of a vector field `q` with weak divergence `g`.
* `curl φ`: the curl of a vector field on `ℝ³`, from the partial derivatives `partialDeriv`.
* `IsWeakCurlOn Ω u w` and `MemHCurlOn Ω u`: the weak curl on `Ω ⊆ ℝ³` and `H(curl; Ω)`.
* `hCurlNorm Ω u w`: the `H(curl)` norm of `u` with weak curl `w`.

## References

* R. C. Kirby, A. Logg, M. E. Rognes and A. R. Terrel, "Common and unusual finite elements",
  Chapter 3 of A. Logg, K.-A. Mardal and G. N. Wells (eds.), *Automated Solution of Differential
  Equations by the Finite Element Method*, Lecture Notes in Computational Science and Engineering
  84, Springer (2012), §3.4, https://doi.org/10.1007/978-3-642-23099-8_3.
* J. Schöberl, *Interactive Finite Elements*, lecture notes, notebooks `secondorder/hdiv.ipynb`
  and `Maxwell/HCurl.ipynb` at commit `a4ab841c4e5ec726e9b7742c9dcb352cb9645736`,
  https://github.com/JSchoeberl/iFEM.
* J.-L. Guermond, *Finite elements*, lecture notes, Texas A&M University, Math 661, Fall 2015,
  Chapter 4, https://people.tamu.edu/~guermond/M661_FALL_2015/chap4.pdf.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.HDivHCurl

open MeasureTheory
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDivergenceOn)

/-- **The space `H(div; Ω)`.** A vector field `q = (q₀, …, q_{d-1})` on `ℝ^d` belongs to
`H(div; Ω)` when every component `qᵢ` lies in `L²(Ω)` and `q` has a weak divergence `g ∈ L²(Ω)`
on `Ω` (`IsWeakDivergenceOn Ω q g`: `∫_Ω ∑ᵢ qᵢ ∂ᵢψ = -∫_Ω g ψ` for every `ψ ∈ C_c^∞(Ω)`).

Source: R. C. Kirby, A. Logg, M. E. Rognes and A. R. Terrel, "Common and unusual finite
elements", in A. Logg, K.-A. Mardal and G. N. Wells (eds.), *Automated Solution of Differential
Equations by the Finite Element Method*, Springer (2012), Chapter 3, §3.4,
https://doi.org/10.1007/978-3-642-23099-8_3; J.-L. Guermond, *Finite elements*, lecture notes,
Texas A&M University, Math 661, Fall 2015, Chapter 4, (4.7) with `s = 0` and `p = 2`, p. 50,
https://people.tamu.edu/~guermond/M661_FALL_2015/chap4.pdf. -/
def MemHDivOn {d : ℕ} (Ω : Set (E d)) (q : Fin d → E d → ℝ) : Prop :=
  (∀ i, MemLp (q i) 2 (volume.restrict Ω)) ∧
    ∃ g : E d → ℝ, MemLp g 2 (volume.restrict Ω) ∧ IsWeakDivergenceOn Ω q g

/-- **The `H(div)` norm.** On a bounded Lipschitz domain `Ω`, this is the graph norm for
`L²` classes with `L²` weak divergence. On arbitrary sets the formula uses a supplied witness.
For a vector field `q = (q₀, …, q_{d-1})` on `ℝ^d` with weak divergence
`g` on `Ω`, `‖q‖_{H(div; Ω)} = (‖q‖²_{L²(Ω)} + ‖g‖²_{L²(Ω)})^{1/2}`, with
`‖q‖²_{L²(Ω)} = ∑ᵢ ∫_Ω qᵢ²`. The integrals are Bochner integrals, `0` for a non-integrable
integrand.

Source: J. Schöberl, *Interactive Finite Elements*, lecture notes, notebook
`secondorder/hdiv.ipynb` ("The function space H(div)") at commit
`a4ab841c4e5ec726e9b7742c9dcb352cb9645736`, https://github.com/JSchoeberl/iFEM (written there
for planar fields, `[L₂]²`). -/
noncomputable def hDivNorm {d : ℕ} (Ω : Set (E d)) (q : Fin d → E d → ℝ) (g : E d → ℝ) : ℝ :=
  Real.sqrt ((∑ i, ∫ x in Ω, q i x ^ 2) + ∫ x in Ω, g x ^ 2)

/-- **Curl of a vector field on `ℝ³`.** For `φ = (φ₀, φ₁, φ₂)`, the `i`-th component of `curl φ`
is `∂_{i+1} φ_{i+2} - ∂_{i+2} φ_{i+1}`, indices modulo `3`: that is, `(∇×φ)ᵢ = εᵢⱼₖ ∂ⱼ φₖ` with
the Levi-Civita symbol `ε`. Partial derivatives are `partialDeriv`, `0` at points of
non-differentiability.

Source: J.-L. Guermond, *Finite elements*, lecture notes, Texas A&M University, Math 661, Fall
2015, Chapter 4, proof of Lemma 4.10, p. 50,
https://people.tamu.edu/~guermond/M661_FALL_2015/chap4.pdf. -/
noncomputable def curl (φ : Fin 3 → E 3 → ℝ) : Fin 3 → E 3 → ℝ :=
  fun i x => partialDeriv (i + 1) (φ (i + 2)) x - partialDeriv (i + 2) (φ (i + 1)) x

/-- **Weak curl on a set.** For vector fields `u` and `w` on `ℝ³`, `w` is a weak curl of `u` on
`Ω` when `∫_Ω w · φ = ∫_Ω u · curl φ` for every vector field `φ` whose three components are test
functions on `Ω` (`IsTestFunctionOn Ω`): smooth vector fields compactly supported in `Ω`.

The integrals are Bochner integrals, which are `0` when the integrand is not integrable. For `u` and
`w` with components locally integrable on `Ω` this is the usual weak curl. Local integrability is
not part of the definition: for other fields it is only the stated equality of these integrals, some
of which may be `0` for lack of integrability. `MemHCurlOn` asks for components in `L²(Ω)`, for
which all the integrals exist.

Source: J. Schöberl, *Interactive Finite Elements*, lecture notes, notebook
`Maxwell/HCurl.ipynb` ("The function space H(curl)") at commit
`a4ab841c4e5ec726e9b7742c9dcb352cb9645736`, https://github.com/JSchoeberl/iFEM. -/
def IsWeakCurlOn (Ω : Set (E 3)) (u w : Fin 3 → E 3 → ℝ) : Prop :=
  ∀ φ : Fin 3 → E 3 → ℝ, (∀ j, IsTestFunctionOn Ω (φ j)) →
    ∫ x in Ω, ∑ i, w i x * φ i x = ∫ x in Ω, ∑ i, u i x * curl φ i x

/-- **The space `H(curl; Ω)`.** A vector field `u = (u₀, u₁, u₂)` on `ℝ³` belongs to `H(curl; Ω)`
when every component `uᵢ` lies in `L²(Ω)` and `u` has a weak curl `w` on `Ω` (`IsWeakCurlOn`)
whose components lie in `L²(Ω)`.

Source: J. Schöberl, *Interactive Finite Elements*, lecture notes, notebook
`Maxwell/HCurl.ipynb` ("The function space H(curl)") at commit
`a4ab841c4e5ec726e9b7742c9dcb352cb9645736`, https://github.com/JSchoeberl/iFEM. -/
def MemHCurlOn (Ω : Set (E 3)) (u : Fin 3 → E 3 → ℝ) : Prop :=
  (∀ i, MemLp (u i) 2 (volume.restrict Ω)) ∧
    ∃ w : Fin 3 → E 3 → ℝ, (∀ i, MemLp (w i) 2 (volume.restrict Ω)) ∧ IsWeakCurlOn Ω u w

/-- **The `H(curl)` norm.** On a bounded Lipschitz domain `Ω`, this is the graph norm for
`L²` classes with `L²` weak curl. On arbitrary sets the formula uses a supplied witness.
For a vector field `u` on `ℝ³` with weak curl `w` on `Ω`,
`‖u‖_{H(curl; Ω)} = (‖u‖²_{L²(Ω)} + ‖w‖²_{L²(Ω)})^{1/2}`, with `‖u‖²_{L²(Ω)} = ∑ᵢ ∫_Ω uᵢ²`. The
integrals are Bochner integrals, `0` for a non-integrable integrand.

Source: J. Schöberl, *Interactive Finite Elements*, lecture notes, notebook
`Maxwell/HCurl.ipynb` ("The function space H(curl)") at commit
`a4ab841c4e5ec726e9b7742c9dcb352cb9645736`, https://github.com/JSchoeberl/iFEM. -/
noncomputable def hCurlNorm (Ω : Set (E 3)) (u w : Fin 3 → E 3 → ℝ) : ℝ :=
  Real.sqrt ((∑ i, ∫ x in Ω, u i x ^ 2) + ∑ i, ∫ x in Ω, w i x ^ 2)

end MathlibExt.Analysis.PDE.HDivHCurl
