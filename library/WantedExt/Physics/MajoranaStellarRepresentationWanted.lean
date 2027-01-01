/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Sym.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Majorana stellar representation of spin states -/

open MvPolynomial
open scoped LinearAlgebra.Projectivization

@[expose] public section

namespace WantedExt.Physics

/-- **Majorana stellar representation of spin states.** Let $n = 2j \ge 1$, and realize the
spin-$j$ representation as the space $V_n$ of homogeneous polynomials $P(u, v)$ of degree $n$ in
two complex variables, with $g \in SU(2)$ acting by $(g \cdot P)(u, v) = P(g^{-1}(u, v))$. Then
$V_n$ has dimension $n + 1$.

Call a map $\Phi$, from the classes $[P]$ of nonzero $P \in V_n$ up to nonzero scalars to the
unordered collections of $n$ points of the Riemann sphere counted with multiplicity, a zero map
if, for every $[P]$, $P$ is a nonzero constant times $\prod_k (\beta_k u - \alpha_k v)$, the
product over the points $[\alpha_k : \beta_k]$ of $\Phi([P])$. Here the Riemann sphere is the
complex projective line of points $[u : v]$, the points of $\Phi([P])$ are the zeros of $P$, and
a factor $v$ gives the zero $[1 : 0]$. Exactly one zero map exists. Every zero map is a bijection
from pure spin-$j$ states up to nonzero scalars onto the unordered collections of $n$ points of
the Riemann sphere counted with multiplicity, and satisfies $\Phi(g \cdot [P]) = g \cdot \Phi([P])$
for every $g \in SU(2)$, where $SU(2)$ acts on the Riemann sphere through its linear action on
$\mathbb C^2$, that is, by Möbius transformations.

Source: [E. Majorana, *Atomi orientati in campo magnetico variabile*, Il Nuovo Cimento 9 (1932),
43–50][majorana1932atomi] (not read; unverified).

Source: [H. Bacry, *Orbits of the rotation group on spin states*, Journal of Mathematical
Physics 15 (1974), 1686–1688][bacry1974orbits] (not read; unverified).

Source: [M. R. Dennis, *Canonical representation of spherical functions: Sylvester's theorem,
Maxwell's multipoles and Majorana's sphere*, Journal of Physics A 37 (2004), 9487–9500;
arXiv:math-ph/0408046v1, eq. (2.9) and Section 3, eq. (3.1)][dennis2004canonical] (not read;
unverified), for the $2j$ roots of the Majorana polynomial as points of the sphere, which rotate
rigidly when the state is rotated.

Source: ATLAS, *Majorana stellar representation of spin states*, theorem, setting and parts 1–2,
in *Relativity and mathematical physics*, *Lorentz spinors and the celestial sphere*. -/
public theorem_wanted majorana_stellar_representation (n : ℕ) (hn : 1 ≤ n) :
    let V := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ n
    let ℓ : (Fin 2 → ℂ) → MvPolynomial (Fin 2) ℂ := fun w => C (w 1) * X 0 - C (w 0) * X 1
    let act : Matrix.SpecialLinearGroup (Fin 2) ℂ → MvPolynomial (Fin 2) ℂ →
        MvPolynomial (Fin 2) ℂ :=
      fun g P => aeval (fun i => ∑ j, C (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) i j) * X j) P
    let IsZeroMap : (ℙ ℂ V → Sym (ℙ ℂ (Fin 2 → ℂ)) n) → Prop := fun Φ =>
      ∀ P : ℙ ℂ V, ∃ c : ℂ, c ≠ 0 ∧
        ((P.rep : V) : MvPolynomial (Fin 2) ℂ) =
          c • ((Φ P : Multiset (ℙ ℂ (Fin 2 → ℂ))).map (fun x => ℓ x.rep)).prod
    Module.finrank ℂ V = n + 1 ∧
    (∃! Φ : ℙ ℂ V → Sym (ℙ ℂ (Fin 2 → ℂ)) n, IsZeroMap Φ) ∧
    ∀ Φ : ℙ ℂ V → Sym (ℙ ℂ (Fin 2 → ℂ)) n, IsZeroMap Φ →
      Function.Bijective Φ ∧
      ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
        (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
        ∀ P Q : ℙ ℂ V,
          (∃ c : ℂ, ((Q.rep : V) : MvPolynomial (Fin 2) ℂ) =
            c • act g ((P.rep : V) : MvPolynomial (Fin 2) ℂ)) →
          Φ Q = (Φ P).map (fun x => g • x)

end WantedExt.Physics
