/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.Algebra.Support

/-!
# Electrons in the field of clamped nuclei

The nonrelativistic Hamiltonian of $N$ electrons in the field of $K$ point nuclei held at fixed
positions, in atomic units, its self-adjoint realization from smooth compactly supported
functions, wavefunctions that are antisymmetric under exchange of electrons, and the spectrum,
eigenspaces, discrete spectrum and essential spectrum of a self-adjoint operator relative to a
subspace.

## Conventions

* Atomic units: the kinetic energy of an electron is $-\frac12\Delta$.
* A point of $\mathbb R^3$ is a triple of reals. Distances in $\mathbb R^3$ and the norm on
  $\mathbb R^{3N}$ are the Euclidean ones, written out as square roots.
* Lebesgue measure on $\mathbb R^{3N}$ is the product measure. A spin configuration assigns to
  each electron a label in $\{0, 1\}$, with $0$ for spin up and $1$ for spin down, and carries
  counting measure.
* Electrons, nuclei and coordinates are numbered from $0$.
* An unbounded operator is a linear map defined on a subspace, its domain; self-adjointness
  refers to the adjoint of such a map.
* Division by $0$ gives $0$, so each Coulomb term $1/r$ is $0$ at $r = 0$, a set of measure
  zero.

## References

* I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
  Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, Eq. (1.3), and §2,
  Theorem 2.1; numbers from arXiv:1205.4652v2; https://doi.org/10.1002/cpa.21695.
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.MolecularDynamics

open MeasureTheory

/-! ## Configuration spaces and Coulomb potentials -/

/-- The positions $(x_0, \dots, x_{N-1})$ of $N$ electrons in $\mathbb R^3$, a point of
$\mathbb R^{3N}$.

Source: derived here. -/
abbrev ElectronConfig (N : ℕ) : Type := Fin N → Fin 3 → ℝ

/-- The spin labels $(s_0, \dots, s_{N-1})$ of $N$ electrons, each $0$ (spin up) or $1$ (spin
down).

Source: derived here. -/
abbrev SpinConfig (N : ℕ) : Type := Fin N → Fin 2

/-- The Euclidean distance $|u - v| = \big(\sum_{a=0}^{2} (u_a - v_a)^2\big)^{1/2}$ of two points
of $\mathbb R^3$.

Source: derived here. -/
def distR3 (u v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ a, (u a - v a) ^ 2)

/-- The Euclidean norm $|x| = \big(\sum_{i} \sum_{a} x_{i,a}^2\big)^{1/2}$ of a configuration
$x \in \mathbb R^{3N}$.

Source: derived here. -/
def configNorm {N : ℕ} (x : ElectronConfig N) : ℝ :=
  Real.sqrt (∑ i, ∑ a, x i a ^ 2)

/-- Lebesgue measure on $\mathbb R^{3N}$ times counting measure on the spin configurations: the
measure of $L^2\big((\mathbb R^3 \times \{\uparrow, \downarrow\})^N\big)$, with the positions
and the spins grouped separately.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, the state space of
functions of positions and spins defined after Theorem 1.1; numbers from arXiv:1205.4652v2;
https://doi.org/10.1002/cpa.21695. -/
def spinMeasure (N : ℕ) : Measure (ElectronConfig N × SpinConfig N) :=
  (volume : Measure (ElectronConfig N)).prod Measure.count

/-- The unit vector of $\mathbb R^{3N}$ along coordinate $a$ of electron $i$.

Source: derived here. -/
def electronCoord {N : ℕ} (i : Fin N) (a : Fin 3) : ElectronConfig N :=
  Pi.single i (Pi.single a (1 : ℝ))

/-- For vectors $(e_k)_{k \in I}$ of a real vector space and a function $f$, the sum
$\sum_{k \in I} \partial_{e_k}^2 f(x)$ of its second derivatives along the lines through $x$ in
the directions $e_k$, where $\partial_v g(x)$ is the derivative of $t \mapsto g(x + tv)$ at
$t = 0$ (and $0$ where that derivative does not exist). For the standard unit vectors of
$\mathbb R^n$ this is the Laplacian $\Delta f(x)$ of a twice differentiable $f$.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, the Laplacian in the
coordinates of one electron after Eq. (1.3); numbers from arXiv:1205.4652v2;
https://doi.org/10.1002/cpa.21695. The sum along arbitrary directions is the form used here to
write it. -/
def directionalLaplacian {E F ι : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : ι → E) (f : E → F) (x : E) : F :=
  ∑ k, lineDeriv ℝ (fun y => lineDeriv ℝ f y (e k)) x (e k)

/-- The kinetic-energy expression $-\frac12 \sum_{i} \Delta_{x_i} f(x)$ of $N$ electrons in
atomic units, with each Laplacian the sum of the second derivatives along the three coordinate
directions of electron $i$, as for the sum just defined.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, Eq. (1.3), with the
electron mass and charge equal to $1$; numbers from arXiv:1205.4652v2;
https://doi.org/10.1002/cpa.21695. -/
def kineticTerm {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ElectronConfig N → F) (x : ElectronConfig N) : F :=
  (-(1 / 2 : ℝ)) • directionalLaplacian (fun p : Fin N × Fin 3 => electronCoord p.1 p.2) f x

/-- The attraction $-\sum_{i} \sum_{A} Z_A / |x_i - R_A|$ of $N$ electrons at $x$ to $K$ nuclei
of real charges $Z_A$ at positions $R_A \in \mathbb R^3$.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, Eq. (1.3), with the
electron charge equal to $1$; numbers from arXiv:1205.4652v2;
https://doi.org/10.1002/cpa.21695. -/
def electronNucleusAttraction {N K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ)
    (x : ElectronConfig N) : ℝ :=
  -∑ i, ∑ A, Z A / distR3 (x i) (R A)

/-- The repulsion $\sum_{i < j} 1 / |x_i - x_j|$ of $N$ electrons at $x$.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, Eq. (1.3), with the
electron charge equal to $1$; numbers from arXiv:1205.4652v2;
https://doi.org/10.1002/cpa.21695. -/
def electronElectronRepulsion {N : ℕ} (x : ElectronConfig N) : ℝ :=
  ∑ i, ∑ j, if i < j then 1 / distR3 (x i) (x j) else 0

/-- The repulsion $\sum_{A < B} Z_A Z_B / |R_A - R_B|$ of $K$ nuclei of real charges $Z_A$ at
positions $R_A$.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, Eq. (1.3), with the
electron charge equal to $1$; numbers from arXiv:1205.4652v2;
https://doi.org/10.1002/cpa.21695. -/
def nucleusNucleusRepulsion {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ) : ℝ :=
  ∑ A, ∑ B, if A < B then Z A * Z B / distR3 (R A) (R B) else 0

/-- The clamped-nuclei electronic potential
$-\sum_{i} \sum_{A} Z_A / |x_i - R_A| + \sum_{i < j} 1 / |x_i - x_j|$, without the repulsion of
the nuclei.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, Eq. (1.3), whose
Hamiltonian adds the repulsion of the nuclei; numbers from arXiv:1205.4652v2;
https://doi.org/10.1002/cpa.21695. -/
def electronicPotential {N K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ)
    (x : ElectronConfig N) : ℝ :=
  electronNucleusAttraction Z R x + electronElectronRepulsion x

/-! ## Self-adjoint realizations -/

/-- Let $\mu$ be a measure on $X$, $F$ a complex Hilbert space, $\mathcal C$ a set of functions
$X \to F$ and $L$ a map from functions to functions. An operator $H$ on $L^2(\mu; F)$ is the
self-adjoint realization of $L$ from $\mathcal C$ when $H$ is self-adjoint, every
$f \in \mathcal C$ is square integrable, lies in the domain of $H$ and satisfies $Hf = Lf$
almost everywhere, and $H$ is the closure of its restriction to the span of $\mathcal C$. The
last condition says that the span of $\mathcal C$ is a core of $H$, so there is at most one such
$H$. Since a self-adjoint operator is closed, each of its restrictions has a closure.

Source: derived here. -/
def IsSelfAdjointRealization {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (μ : Measure X) (𝒞 : Set (X → F))
    (op : (X → F) → X → F) (H : Lp F 2 μ →ₗ.[ℂ] Lp F 2 μ) : Prop :=
  IsSelfAdjoint H ∧
    (∀ f ∈ 𝒞, ∃ hf : MemLp f 2 μ, ∃ hd : hf.toLp f ∈ H.domain,
      ⇑(H ⟨hf.toLp f, hd⟩) =ᵐ[μ] op f) ∧
    H = (H.domRestrict
      (Submodule.span ℂ {ψ | ∃ f ∈ 𝒞, ∃ hf : MemLp f 2 μ, ψ = hf.toLp f})).closure

/-- For a real potential $V$ on $\mathbb R^{3N}$, the operator $H$ is the Schrödinger operator
$-\frac12 \sum_{i} \Delta_{x_i} + V$ on $L^2(\mathbb R^{3N})$ (no spin and no symmetry
constraint): its self-adjoint realization from the smooth compactly supported complex functions.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, Eq. (1.3), for the
Coulomb potential of clamped nuclei; numbers from arXiv:1205.4652v2;
https://doi.org/10.1002/cpa.21695. -/
def IsSchrodingerOperator {N : ℕ} (V : ElectronConfig N → ℝ)
    (H : Lp ℂ 2 (volume : Measure (ElectronConfig N)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (ElectronConfig N))) : Prop :=
  IsSelfAdjointRealization volume {f | (∀ k : ℕ, ContDiff ℝ k f) ∧ HasCompactSupport f}
    (fun f x => kineticTerm f x + (V x : ℂ) * f x) H

/-- For a real potential $V$ on $\mathbb R^{3N}$, the operator $H$ is the Schrödinger operator
$-\frac12 \sum_{i} \Delta_{x_i} + V$, acting as the identity on spin, on
$L^2\big((\mathbb R^3 \times \{\uparrow, \downarrow\})^N\big)$: its self-adjoint realization
from the functions that, for each spin configuration, are smooth and compactly supported in the
positions.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, Eq. (1.3) and the
state space with spin defined after Theorem 1.1; numbers from arXiv:1205.4652v2;
https://doi.org/10.1002/cpa.21695. -/
def IsSpinSchrodingerOperator {N : ℕ} (V : ElectronConfig N → ℝ)
    (H : Lp ℂ 2 (spinMeasure N) →ₗ.[ℂ] Lp ℂ 2 (spinMeasure N)) : Prop :=
  IsSelfAdjointRealization (spinMeasure N)
    {f | ∀ s : SpinConfig N,
      (∀ k : ℕ, ContDiff ℝ k (fun x => f (x, s))) ∧ HasCompactSupport (fun x => f (x, s))}
    (fun f z => kineticTerm (fun x => f (x, z.2)) z.1 + (V z.1 : ℂ) * f z) H

/-- A square-integrable wavefunction $\psi(x; s)$ of $N$ electrons with spin is antisymmetric:
for every permutation $\pi$ of the electrons,
$\psi(x_{\pi(0)}, \dots, x_{\pi(N-1)}; s_{\pi(0)}, \dots, s_{\pi(N-1)}) =
\operatorname{sign}(\pi)\,\psi(x; s)$ for almost every $(x, s)$.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, the antisymmetric
state space defined after Theorem 1.1; numbers from arXiv:1205.4652v2;
https://doi.org/10.1002/cpa.21695. -/
def IsAntisymmetricSpinWave {N : ℕ} (ψ : Lp ℂ 2 (spinMeasure N)) : Prop :=
  ∀ π : Equiv.Perm (Fin N),
    (fun z : ElectronConfig N × SpinConfig N => ψ (fun i => z.1 (π i), fun i => z.2 (π i)))
      =ᵐ[spinMeasure N] fun z => ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ z

/-- A square-integrable function $\psi$ of the positions of $N$ electrons, without spin, is
antisymmetric: for every permutation $\pi$ of the electrons,
$\psi(x_{\pi(0)}, \dots, x_{\pi(N-1)}) = \operatorname{sign}(\pi)\,\psi(x)$ for almost every
$x$.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, Theorem 1.1, the space
of purely antisymmetric functions of the positions; numbers from arXiv:1205.4652v2;
https://doi.org/10.1002/cpa.21695. -/
def IsAntisymmetricWave {N : ℕ} (ψ : Lp ℂ 2 (volume : Measure (ElectronConfig N))) : Prop :=
  ∀ π : Equiv.Perm (Fin N),
    (fun x : ElectronConfig N => ψ (fun i => x (π i)))
      =ᵐ[volume] fun x => ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ x

/-! ## Spectra relative to a subspace -/

section Spectrum

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- The real spectrum of an operator $A$ relative to a subspace $W$: the real numbers $E$ such
that $A - E$ is not a bijection from the part of the domain of $A$ in $W$ onto $W$. For a
self-adjoint $A$ that $W$ reduces, this is the spectrum of the part of $A$ in $W$, and for $W$
the whole space it is the spectrum of $A$; a closed operator that is such a bijection has a
bounded inverse.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, the ground-state energy
of a symmetry type defined after Eq. (1.8) as the bottom of the spectrum of a restriction;
numbers from arXiv:1205.4652v2; https://doi.org/10.1002/cpa.21695. -/
def relSpectrum (A : 𝓗 →ₗ.[ℂ] 𝓗) (W : Submodule ℂ 𝓗) : Set ℝ :=
  {E | ¬ ∀ φ ∈ W, ∃! ψ : A.domain, (ψ : 𝓗) ∈ W ∧ A ψ - (E : ℂ) • (ψ : 𝓗) = φ}

/-- The eigenspace $\ker(A - E) \cap W$ of an operator $A$ relative to a subspace $W$, as a
subspace of the domain of $A$.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §1, Condition (D), the
ground-state subspace of a restricted atomic Hamiltonian; numbers from arXiv:1205.4652v2;
https://doi.org/10.1002/cpa.21695. -/
def relEigenspace (A : 𝓗 →ₗ.[ℂ] 𝓗) (W : Submodule ℂ 𝓗) (E : ℝ) : Submodule ℂ A.domain :=
  LinearMap.ker (A.toFun - (E : ℂ) • A.domain.subtype) ⊓ W.comap A.domain.subtype

/-- The discrete spectrum of an operator $A$ relative to a subspace $W$: the isolated points of
the spectrum relative to $W$ that are eigenvalues of finite multiplicity in $W$.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §2, Theorems 2.1 and 2.2,
which use the essential spectrum and the eigenvalues below it; numbers from
arXiv:1205.4652v2; https://doi.org/10.1002/cpa.21695. -/
def relDiscreteSpectrum (A : 𝓗 →ₗ.[ℂ] 𝓗) (W : Submodule ℂ 𝓗) : Set ℝ :=
  {E | E ∈ relSpectrum A W ∧
    (∃ ε > 0, ∀ E' ∈ relSpectrum A W, |E' - E| < ε → E' = E) ∧
    relEigenspace A W E ≠ ⊥ ∧ FiniteDimensional ℂ (relEigenspace A W E)}

/-- The essential spectrum of an operator $A$ relative to a subspace $W$: its spectrum relative
to $W$ minus its discrete spectrum relative to $W$.

Source: I. Anapolitanos and I. M. Sigal, *Long-Range Behavior of the van der Waals Force*,
Communications on Pure and Applied Mathematics 70 (2017), 1633–1671, §2, Theorem 2.1 and its
form for fixed symmetry types after Theorem 2.3; numbers from arXiv:1205.4652v2;
https://doi.org/10.1002/cpa.21695. -/
def relEssentialSpectrum (A : 𝓗 →ₗ.[ℂ] 𝓗) (W : Submodule ℂ 𝓗) : Set ℝ :=
  relSpectrum A W \ relDiscreteSpectrum A W

end Spectrum

end Domains.Chemistry.MolecularDynamics
