/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Domains.Chemistry.ElectronicStructure.DensityFunctional

/-! # Janak's theorem in Kohn–Sham density-functional theory

The setting is finite-dimensional: the one-particle space is $\mathbb C^d$, $h$ is a Hermitian
$d \times d$ matrix, and $G$ is a continuously differentiable real function on the complex
$d \times d$ matrices, viewed as a real vector space, whose derivative at each Hermitian
$\gamma$ in each Hermitian direction $A$ is $\mathrm{Re}\operatorname{tr}(\nabla G(\gamma)A)$
for a given Hermitian matrix $\nabla G(\gamma)$. The effective Hamiltonian is
$h_\gamma = h + \nabla G(\gamma)$, and the energy of $M$ orbitals $\varphi_i$ with occupations
$n_i$ is $E(n, \varphi) = \sum_i n_i\,\mathrm{Re}\langle\varphi_i, h\varphi_i\rangle + G(\gamma)$
with $\gamma = \sum_i n_i|\varphi_i\rangle\langle\varphi_i|$. -/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

/-- Janak's theorem at fixed orbitals. Let $M \le d$, let $h$ and $G$ be as in the module
description, let $n \in [0, 1]^M$, and let $\varphi_1, \dots, \varphi_M$ be orthonormal in
$\mathbb C^d$ for the standard inner product. Then, with $\gamma = \sum_i n_i|\varphi_i\rangle
\langle\varphi_i|$:

1. for each $i$, the function $t \mapsto E(n', \varphi)$, where $n'$ is $n$ with its $i$-th
   entry replaced by $t$, has derivative $\mathrm{Re}\langle\varphi_i, h_\gamma\varphi_i\rangle$
   at $t = n_i$;
2. if $h_\gamma\varphi_i = \varepsilon_i\varphi_i$ for real $\varepsilon_i$ and all $i$, then
   that derivative is $\varepsilon_i$.

Source: J. F. Janak, *Proof that $\partial E/\partial n_i = \varepsilon_i$ in density-functional
theory*, Physical Review B 18 (1978), 7165–7168, abstract (the derivative of the total energy with
respect to an orbital occupation is that orbital's eigenvalue);
https://doi.org/10.1103/physrevb.18.7165. Total energies that depend on the orbitals and their
occupations through the one-body density matrix: E. J. Baerends, *On derivatives of the energy with
respect to total electron number and orbital occupation numbers. A critique of Janak's theorem*,
Molecular Physics (2019), §I, Eq. (1) and the paragraph after it (Slater's relation $\partial
E/\partial n_i = \varepsilon_i$, whose derivation relies only on the chain rule for density and
density-matrix dependent functionals), and §III, Eqs. (18)–(19), p. 7 (part 1: at fixed orbitals the
derivative is $\langle\varphi_p, h\varphi_p\rangle$ for the effective one-particle Hamiltonian $h$);
numbers from arXiv:1911.05651v1; https://doi.org/10.1080/00268976.2019.1612955. -/
public theorem_wanted janak_fixed_orbitals (M d : ℕ) (hM : M ≤ d)
    (h : Matrix (Fin d) (Fin d) ℂ) (hh : h.IsHermitian) (G : (Fin d → Fin d → ℂ) → ℝ)
    (hG : ContDiff ℝ 1 G) (gradG : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hgradH : ∀ γ, (gradG γ).IsHermitian)
    (hgrad : ∀ γ A : Matrix (Fin d) (Fin d) ℂ, γ.IsHermitian → A.IsHermitian →
      fderiv ℝ G (Matrix.of.symm γ) (Matrix.of.symm A) = (Matrix.trace (gradG γ * A)).re)
    (n : Fin M → ℝ) (hn : ∀ i, n i ∈ Set.Icc 0 1) (φ : Fin M → Fin d → ℂ)
    (hφ : Orthonormal ℂ fun i => (WithLp.toLp 2 (φ i) : EuclideanSpace ℂ (Fin d))) :
    (∀ i, HasDerivAt (fun t => janakEnergy h G (Function.update n i t) φ)
      (dotProduct (star (φ i))
        ((h + gradG (occupationDensityMatrix n φ)).mulVec (φ i))).re (n i)) ∧
    ∀ ε : Fin M → ℝ,
      (∀ i, (h + gradG (occupationDensityMatrix n φ)).mulVec (φ i) = (ε i : ℂ) • φ i) →
      ∀ i, HasDerivAt (fun t => janakEnergy h G (Function.update n i t) φ) (ε i) (n i)

/-- Janak's theorem along self-consistent orbitals. Let $M \le d$ and $h$, $G$ be as in the
module description, let $U \subseteq \mathbb R^M$ be open with $U \subseteq (0, 1)^M$, and let
$n \mapsto \varphi(n)$ be continuously differentiable on $U$ with $\varphi(n)$ orthonormal in
$\mathbb C^d$ and $h_{\gamma(n)}\varphi_i(n) = \varepsilon_i(n)\varphi_i(n)$ for every
$n \in U$ and every $i$, where $\gamma(n) = \sum_i n_i|\varphi_i(n)\rangle\langle\varphi_i(n)|$
and $\varepsilon_i(n)$ is real. Then for every $n \in U$ and every $i$, the function
$t \mapsto E(n', \varphi(n'))$, where $n'$ is $n$ with its $i$-th entry replaced by $t$, has
derivative $\varepsilon_i(n)$ at $t = n_i$.

Source: J. F. Janak, *Proof that $\partial E/\partial n_i = \varepsilon_i$ in density-functional
theory*, Physical Review B 18 (1978), 7165–7168, abstract (the derivative of the total energy with
respect to an orbital occupation is that orbital's eigenvalue);
https://doi.org/10.1103/physrevb.18.7165. Total energies that depend on the orbitals and their
occupations through the one-body density matrix: E. J. Baerends, *On derivatives of the energy with
respect to total electron number and orbital occupation numbers. A critique of Janak's theorem*,
Molecular Physics (2019), §I, Eq. (1) and the paragraph after it (Slater's relation $\partial
E/\partial n_i = \varepsilon_i$, whose derivation relies only on the chain rule for density and
density-matrix dependent functionals); numbers from arXiv:1911.05651v1;
https://doi.org/10.1080/00268976.2019.1612955. -/
public theorem_wanted janak_self_consistent (M d : ℕ) (hM : M ≤ d)
    (h : Matrix (Fin d) (Fin d) ℂ) (hh : h.IsHermitian) (G : (Fin d → Fin d → ℂ) → ℝ)
    (hG : ContDiff ℝ 1 G) (gradG : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hgradH : ∀ γ, (gradG γ).IsHermitian)
    (hgrad : ∀ γ A : Matrix (Fin d) (Fin d) ℂ, γ.IsHermitian → A.IsHermitian →
      fderiv ℝ G (Matrix.of.symm γ) (Matrix.of.symm A) = (Matrix.trace (gradG γ * A)).re)
    (U : Set (Fin M → ℝ)) (hU : IsOpen U) (hU01 : ∀ n ∈ U, ∀ i, n i ∈ Set.Ioo 0 1)
    (φ : (Fin M → ℝ) → Fin M → Fin d → ℂ) (hφ : ContDiffOn ℝ 1 φ U)
    (ε : (Fin M → ℝ) → Fin M → ℝ)
    (horth : ∀ n ∈ U,
      Orthonormal ℂ fun i => (WithLp.toLp 2 (φ n i) : EuclideanSpace ℂ (Fin d)))
    (hscf : ∀ n ∈ U, ∀ i,
      (h + gradG (occupationDensityMatrix n (φ n))).mulVec (φ n i) = (ε n i : ℂ) • φ n i) :
    ∀ n ∈ U, ∀ i, HasDerivAt
      (fun t => janakEnergy h G (Function.update n i t) (φ (Function.update n i t)))
      (ε n i) (n i)

end WantedExt.Chemistry.ElectronicStructure
