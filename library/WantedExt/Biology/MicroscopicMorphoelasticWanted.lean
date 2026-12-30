/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain
public import MathlibExt.Analysis.PDE.CylinderSobolev
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.MetricSpace.Holder

@[expose] public section

namespace WantedExt.Biology.MicroscopicMorphoelasticWanted

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff Matrix.Norms.L2Operator
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
  (IsH1 IsTrace surfaceMeasure cylMeasure contract apply4)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakTimeDerivOn)

/-- **Well-posedness of the microscopic morphoelastic model of plant tissue growth.**
Let $d\in\{2,3\}$, $T>0$, and let $\Omega\subset\mathbb R^d$ be a nonempty bounded
Lipschitz domain, either convex or with $C^{1,\tilde\gamma}$ boundary, where
$0<\tilde\gamma<1$. A lattice basis defines the open unit cell $Y$. The cell interiors
are finitely many nonempty Lipschitz domains with disjoint closures compactly contained
in $Y$, and $Y_w=Y\setminus\overline{Y_c}$ is connected. Remove only complete interior
cells separated from $\partial\Omega$ by at least $\kappa\delta$, where $\kappa>0$;
the remaining connected Lipschitz wall domain is $\Omega^\delta$. Every cell-wall
average used in the growth law has positive wall volume.

The elasticity tensor is measurable along every microscopic sampling map,
$Y$-periodic, $\gamma$-Hölder in the macroscopic variable with values in
$L^\infty(Y)$, uniformly coercive and bounded on symmetric matrices, with minor and
major symmetries. The traction and pressures have the stated $\gamma$-Hölder
regularity, $P_1\in C^\gamma([0,T];C^1(\overline\Omega))$, and
$P^\delta=P_1+\delta P_2(t,x,x/\delta)$. The growth parameters satisfy $\eta,M>0$
and the threshold tensor is symmetric. Growth uses either the cell-wall average
of $\mathbb E\varepsilon^{\rm el}$ or of $\varepsilon^{\rm el}$, takes the spectral
positive part after subtracting the threshold, and clips each entry to $[-M,M]$.
Here $\varepsilon^{\rm el}=\operatorname{sym}(\nabla u F_g^{-1})+
\operatorname{sym}(F_g^{-1})-I$ and $\partial_t F_g=G^\delta F_g$, with initial
trace $F_g(0)=I$.

On a clamped boundary of positive surface measure, the displacement trace is zero.
Sliding boundaries have zero normal displacement and zero translation and rotation
moments for the compatible rigid motions. The translation space has dimension at
most $d-1$; the rotation space is zero in dimension two and has dimension at most
one in dimension three. With no Dirichlet boundary, all translation and skew-gradient
moments vanish. Extensions and traces are Sobolev extensions and traces; boundary
values of the cellwise growth tensor are interior average traces. Equilibrium is
tested against the same normalized displacement space, with traction
$J_g f\lvert F_g^{-T}N\rvert$ and pressure traction $-J_g P^\delta F_g^{-T}N$.

There is a unique weak solution, up to equality almost everywhere of $(u^\delta,F_g^\delta)$,
with $u^\delta\in L^2(0,T;V_\delta)$ and
$F_g^\delta\in W^{1,\infty}(0,T;L^q(\Omega^\delta))\cap
L^\infty((0,T)\times\Omega^\delta)$ for every $1<q<\infty$. Moreover,
$\lVert u^\delta\rVert_{L^\infty(0,T;V_\delta)}+
\lVert F_g^\delta\rVert_{L^\infty}+\lVert\partial_tF_g^\delta\rVert_{L^\infty}+
\lVert F_g^\delta\rVert_{W^{1,\infty}(0,T;L^q)}\le C_q$ independently of $\delta$.
The displacement norm is the sum of its spatial $L^2$ norm and its gradient's
spatial $L^2$ norm; matrix norms are operator norms. The auxiliary Korn lemma is
not part of this statement.

Source: A. Boudaoud, A. Kiss and M. Ptashnyk, *Multiscale modelling and analysis of
growth of plant tissues* (2023), Section 2, Lemma 2.3 and Theorem 2.4; Definition 2.2,
https://doi.org/10.48550/arXiv.2302.08449. -/
public theorem_wanted microscopic_morphoelastic_existsUnique
    (d : ℕ) (hd : d = 2 ∨ d = 3) (T δ₀ κ η M : ℝ)
    (hT : 0 < T) (hδ₀ : 0 < δ₀ ∧ δ₀ ≤ 1) (hκ : 0 < κ)
    (hη : 0 < η) (hM : 0 < M) (γ : ℝ≥0) (hγ : 0 < γ ∧ γ < 1)
    (Ω : Set (E d)) (hΩ : IsBoundedLipschitzDomain Ω) (hΩne : Ω.Nonempty)
    (hΩregular : Convex ℝ Ω ∨ ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧
      ∀ x₀ ∈ frontier Ω, ∃ r > 0, ∃ ν : E d, ‖ν‖ = 1 ∧
        ∃ g : E d → ℝ, ContDiff ℝ 1 g ∧
          (∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ g) (Metric.ball x₀ r)) ∧
          (∀ (y : E d) (c : ℝ), g (y + c • ν) = g y) ∧
          Ω ∩ Metric.ball x₀ r = {y | y ∈ Metric.ball x₀ r ∧ g y < inner ℝ y ν})
    (b : Module.Basis (Fin d) ℝ (E d)) (m : ℕ) (hm : 0 < m)
    (holes : Fin m → Set (E d))
    (Ξ : ℝ → Finset (Fin d → ℤ)) (ΓD : Set (E d))
    (hΓD : MeasurableSet ΓD ∧ IsClosed ΓD ∧ ΓD ⊆ frontier Ω)
    (hΓDpos : ΓD = ∅ ∨ 0 < surfaceMeasure Ω ΓD)
    (clamped stressDriven : Bool) (A : Submodule ℝ (E d))
    (R : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (N : ℝ → E d → E d) (N₀ : E d → E d)
    (𝔈 : E d → E d → Fin d → Fin d → Fin d → Fin d → ℝ)
    (f : ℝ → E d → E d) (P₁ : ℝ → E d → ℝ)
    (P₂ : ℝ → E d → E d → ℝ) (τ : Matrix (Fin d) (Fin d) ℝ)
    (hτ : τ.IsHermitian) :
    let lattice := fun k : Fin d → ℤ => ∑ i, (k i : ℝ) • b i
    let Y := {y : E d | ∀ i, 0 < b.repr y i ∧ b.repr y i < 1}
    let Yc := ⋃ i, holes i
    let tile := fun (δ : ℝ) (k : Fin d → ℤ) (U : Set (E d)) =>
      (fun y => δ • (lattice k + y)) '' U
    let wall := fun δ => Ω \ ⋃ k ∈ Ξ δ, tile δ k (closure Yc)
    let Γ := fun δ => frontier (wall δ) \ frontier Ω
    let μ := fun δ => volume.restrict (wall δ)
    let σ := fun δ => surfaceMeasure (wall δ)
    let I := volume.restrict (Ioo 0 T)
    let Q := fun δ => cylMeasure T (wall δ)
    let cell := fun (δ : ℝ) (x : E d) => fun i => ⌊b.repr (δ⁻¹ • x) i⌋
    let cellWall := fun δ x => Ω ∩ tile δ (cell δ x) (Y \ closure Yc)
    let sym := fun B : Matrix (Fin d) (Fin d) ℝ => (1 / 2 : ℝ) • (B + B.transpose)
    let strain := fun (D F : Matrix (Fin d) (Fin d) ℝ) => sym (D * F⁻¹) + sym F⁻¹ - 1
    let stress := fun δ x D F => Matrix.of (apply4 (𝔈 x (δ⁻¹ • x)) (strain D F))
    let growth := fun δ (D F : E d → Matrix (Fin d) (Fin d) ℝ) x =>
      let avg := (volume (cellWall δ x)).toReal⁻¹ •
        ∫ z in cellWall δ x, if stressDriven then stress δ z (D z) (F z)
          else strain (D z) (F z)
      let positive := cfc (fun s : ℝ => max s 0) (avg - τ)
      Matrix.of (fun i j => max (-M) (min M (η * positive i j)))
    let V := fun δ (u û tr : E d → E d)
        (D Dhat : E d → Matrix (Fin d) (Fin d) ℝ) =>
      (∀ i, IsH1 (wall δ) (fun x => u x i) (fun j x => D x i j) ∧
        IsTrace (wall δ) (fun x => u x i) (fun j x => D x i j) (fun x => tr x i) ∧
        IsH1 Ω (fun x => û x i) (fun j x => Dhat x i j)) ∧
      (u =ᵐ[μ δ] û) ∧
      (if ΓD = ∅ then (∫ x in wall δ, u x) = 0 ∧
        ∀ i j, i ≠ j → (∫ x in Ω, Dhat x i j - Dhat x j i) = 0
      else if clamped then ∀ᵐ x ∂(σ δ).restrict ΓD, tr x = 0
      else (∀ᵐ x ∂(σ δ).restrict ΓD, inner ℝ (tr x) (N δ x) = 0) ∧
        (∀ a ∈ A, (∫ x in wall δ, inner ℝ (u x) a) = 0) ∧
        ∀ B ∈ R, (∫ x in Ω, contract (Dhat x - (Dhat x).transpose) B) = 0)
    let h1 := fun δ (u : E d → E d) (D : E d → Matrix (Fin d) (Fin d) ℝ) =>
      eLpNorm u 2 (μ δ) + eLpNorm D 2 (μ δ)
    let wq := fun δ q (F H : ℝ → E d → Matrix (Fin d) (Fin d) ℝ) =>
      eLpNorm (fun t => eLpNorm (F t) q (μ δ)) ∞ I +
        eLpNorm (fun t => eLpNorm (H t) q (μ δ)) ∞ I
    ∀ (hholes : (∀ i, IsBoundedLipschitzDomain (holes i) ∧ (holes i).Nonempty ∧
        closure (holes i) ⊆ Y) ∧
      (∀ i j, i ≠ j → Disjoint (closure (holes i)) (closure (holes j))) ∧
      IsConnected (Y \ closure Yc))
      (hindices : ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ k,
        k ∈ Ξ δ ↔ tile δ k Y ⊆ Ω ∧
          ∀ y ∈ closure Yc, ∀ z ∈ frontier Ω, κ * δ ≤ dist (δ • (lattice k + y)) z)
      (hwall : ∀ δ, 0 < δ → δ ≤ δ₀ →
        IsBoundedLipschitzDomain (wall δ) ∧ IsConnected (wall δ) ∧
        frontier Ω ⊆ frontier (wall δ))
      (hcellWall : ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ᵐ x ∂μ δ,
        0 < volume (cellWall δ x))
      (hN : ∀ δ, 0 < δ → δ ≤ δ₀ →
        AEStronglyMeasurable (N δ) (σ δ) ∧ (∀ᵐ x ∂σ δ, ‖N δ x‖ = 1) ∧
        (N δ =ᵐ[surfaceMeasure Ω] N₀) ∧
        ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i,
          (∫ x in wall δ, partialDeriv i φ x) = ∫ x, φ x * N δ x i ∂σ δ)
      (hA : ΓD ≠ ∅ → (Module.finrank ℝ A ≤ d - 1) ∧
        ∀ a, a ∈ A ↔ ∀ᵐ x ∂(surfaceMeasure Ω).restrict ΓD, inner ℝ a (N₀ x) = 0)
      (hR : ΓD ≠ ∅ → (d = 2 → R = ⊥) ∧ (d = 3 → Module.finrank ℝ R ≤ 1) ∧
        ∀ B, B ∈ R ↔ B.transpose = -B ∧ ∃ a : E d,
          ∀ᵐ x ∂(surfaceMeasure Ω).restrict ΓD,
            ∑ i, (a i + ∑ j, B i j * x j) * N₀ x i = 0)
      (hEperiodic : ∀ x y k, 𝔈 x (y + lattice k) = 𝔈 x y)
      (hEmeas : ∀ δ, 0 < δ → δ ≤ δ₀ → Measurable (fun x => 𝔈 x (δ⁻¹ • x)))
      (hEholder : ∃ K : ℝ≥0, ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω,
        eLpNorm (fun y => 𝔈 x y - 𝔈 x' y) ∞ (volume.restrict Y) ≤
          ENNReal.ofReal (K * dist x x' ^ (γ : ℝ)))
      (hEelliptic : ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧
        ∀ x ∈ closure Ω, ∀ y, (∀ i j k l,
          𝔈 x y i j k l = 𝔈 x y k l i j ∧
          𝔈 x y i j k l = 𝔈 x y j i k l ∧
          𝔈 x y i j k l = 𝔈 x y i j l k) ∧
        ∀ B : Matrix (Fin d) (Fin d) ℝ, B.IsHermitian →
          α₁ * contract B B ≤ contract (apply4 (𝔈 x y) B) B ∧
          contract (apply4 (𝔈 x y) B) B ≤ α₂ * contract B B)
      (hf : ∃ K : ℝ≥0, HolderOnWith K γ (Function.uncurry f)
        (Icc 0 T ×ˢ frontier Ω))
      (hP₁ : (∀ t ∈ Icc 0 T, ContDiffOn ℝ 1 (P₁ t) (closure Ω)) ∧
        ∃ K : ℝ≥0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
          |P₁ s x - P₁ t x| +
            ‖fderivWithin ℝ (P₁ s) (closure Ω) x -
              fderivWithin ℝ (P₁ t) (closure Ω) x‖ ≤ K * |s - t| ^ (γ : ℝ))
      (hP₂ : (∃ K : ℝ≥0, HolderOnWith K γ
        (fun p : ℝ × E d × E d => P₂ p.1 p.2.1 p.2.2)
        (Icc 0 T ×ˢ closure Ω ×ˢ frontier Yc)) ∧
        ∀ t x y k, P₂ t x (y + lattice k) = P₂ t x y),
    let weakSolution := fun δ (u û tr : ℝ → E d → E d)
        (D Dhat : ℝ → E d → Matrix (Fin d) (Fin d) ℝ)
        (F H Fb : ℝ → E d → Matrix (Fin d) (Fin d) ℝ) =>
      AEStronglyMeasurable (Function.uncurry u) (Q δ) ∧
      AEStronglyMeasurable (Function.uncurry D) (Q δ) ∧
      MemLp (fun t => h1 δ (u t) (D t)) 2 I ∧
      (∀ᵐ t ∂I, V δ (u t) (û t) (tr t) (D t) (Dhat t)) ∧
      MemLp (Function.uncurry F) ∞ (Q δ) ∧
      MemLp (Function.uncurry H) ∞ (Q δ) ∧
      (∀ i j, IsWeakTimeDerivOn T (wall δ) (fun t x => F t x i j)
        (fun t x => H t x i j)) ∧
      (∀ q : ℝ, 1 < q →
        MemLp (fun t => eLpNorm (F t) (ENNReal.ofReal q) (μ δ)) ∞ I ∧
        MemLp (fun t => eLpNorm (H t) (ENNReal.ofReal q) (μ δ)) ∞ I ∧
        Tendsto (fun t => eLpNorm (fun x => F t x - 1) (ENNReal.ofReal q) (μ δ))
          (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
      (∀ᵐ p ∂Q δ, 0 < (F p.1 p.2).det ∧
        H p.1 p.2 = growth δ (D p.1) (F p.1) p.2 * F p.1 p.2) ∧
      (∀ᵐ t ∂I, ∃ C : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ,
        ∀ᵐ x ∂μ δ, F t x = C (cell δ x)) ∧
      (∀ᵐ t ∂I, ∀ᵐ x ∂σ δ,
        Tendsto (fun r : ℝ => (volume (Metric.ball x r ∩ wall δ)).toReal⁻¹ •
          ∫ z in Metric.ball x r ∩ wall δ, F t z) (𝓝[>] (0 : ℝ)) (𝓝 (Fb t x))) ∧
      ∀ᵐ t ∂I, ∀ (v vhat vtr : E d → E d)
          (Dv Dvhat : E d → Matrix (Fin d) (Fin d) ℝ), V δ v vhat vtr Dv Dvhat →
        let bulk := fun x => (F t x).det * contract (stress δ x (D t x) (F t x))
          (Dv x * (F t x)⁻¹)
        let pressure := fun x => -(Fb t x).det * (P₁ t x + δ * P₂ t x (δ⁻¹ • x)) *
          ∑ i, (∑ j, ((Fb t x)⁻¹).transpose i j * N δ x j) * vtr x i
        let traction := fun x => (Fb t x).det * inner ℝ (f t x) (vtr x) *
          ‖WithLp.toLp 2 (fun i => ∑ j, ((Fb t x)⁻¹).transpose i j * N δ x j)‖
        Integrable bulk (μ δ) ∧ Integrable pressure ((σ δ).restrict (Γ δ)) ∧
          Integrable traction ((σ δ).restrict (frontier Ω \ ΓD)) ∧
          (∫ x, bulk x ∂μ δ) = (∫ x in Γ δ, pressure x ∂σ δ) +
            ∫ x in frontier Ω \ ΓD, traction x ∂σ δ
    ∃ C : ℝ → ℝ≥0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∃ u û tr D Dhat F H Fb, weakSolution δ u û tr D Dhat F H Fb ∧
        (∀ u' û' tr' D' Dhat' F' H' Fb', weakSolution δ u' û' tr' D' Dhat' F' H' Fb' →
          Function.uncurry u =ᵐ[Q δ] Function.uncurry u' ∧
          Function.uncurry F =ᵐ[Q δ] Function.uncurry F') ∧
        ∀ q : ℝ, 1 < q →
          eLpNorm (fun t => h1 δ (u t) (D t)) ∞ I +
            eLpNorm (Function.uncurry F) ∞ (Q δ) +
            eLpNorm (Function.uncurry H) ∞ (Q δ) + wq δ (ENNReal.ofReal q) F H ≤ C q

end WantedExt.Biology.MicroscopicMorphoelasticWanted
