/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.MolecularDynamics.AngularMomentumMatrices
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix

/-!
# Wigner–Eckart theorem for molecular spherical tensor operators

A matrix element of a component of a rank-$k$ spherical tensor operator between standard
angular-momentum bases is a Clebsch–Gordan coefficient, which carries all dependence on the
magnetic quantum numbers, times a constant independent of them.

## Conventions

* Angular momenta are half-integers $j = n/2$; the index $i \in \{0, \dots, n\}$ stands for the
  magnetic quantum number $m_i = i - j$.
* $SU(2)$ is the group of unitary $2 \times 2$ complex matrices of determinant $1$, acting on
  $\mathbb C^2$ with spin up first.
* The representation $D^j$ of $SU(2)$ is characterized as a continuous homomorphism into the
  $(2j + 1) \times (2j + 1)$ matrices whose generators
  $J_a = \mathrm i \frac{d}{dt} D^j(\exp(-\mathrm i t\sigma_a/2))|_{t=0}$ are the
  Condon–Shortley matrices; since $SU(2)$ is connected, this determines $D^j$. A vector
  $e_m$ is sent to $\sum_\mu D^j_{\mu m}(g) e_\mu$.
* Clebsch–Gordan coefficients $\langle j m; k q | l M \rangle$ are characterized by: they vanish
  unless $|j - k| \le l \le j + k$ and $j + k + l$ is an integer; otherwise the coupled vectors
  $w_{lM} = \sum \langle j m; k q | l M \rangle\, e_m \otimes e_q$ carry the standard action of
  the total $J_z$, $J_+$, $J_-$, the top vector $w_{ll}$ has norm $1$, and
  $\langle j j; k (l - j) | l l \rangle > 0$.
* The inner product is conjugate-linear in its first argument, and the matrix element
  $\langle \alpha' j' m' | T_q | \alpha j m \rangle$ is $\langle b_{m'}, T_q a_m \rangle$.

## References

* DLMF §34.1, Eq. (34.1.1), and §34.2, Eqs. (34.2.1)–(34.2.3), NIST Digital Library of
  Mathematical Functions, release 1.2.8 of 2026-09-15, https://dlmf.nist.gov/34.1,
  https://dlmf.nist.gov/34.2.
* R. G. Littlejohn, *Physics 221A lecture notes*, University of California, Berkeley, 2021–22,
  https://bohr.physics.berkeley.edu/classes/221/notes/: Notes 12, *Rotations in Quantum Mechanics,
  and Rotations of Spin-1/2 Systems*, §3, Eqs. (2)–(5), §4, Eq. (11), and §13, Eq. (52); Notes 13,
  *Representations of the Angular Momentum Operators and Rotations*, §5, Eqs. (47)–(49), and §6,
  Eq. (58); Notes 18, *Coupling of Ket Spaces and the Addition of Angular Momenta*, §10, Eq. (45),
  and §11, Eqs. (47a), (48), (51) and (52), crediting E. U. Condon and G. H. Shortley, *The Theory
  of Atomic Spectra*, Cambridge University Press, 1935, for the sign convention (48); Notes 20, *The
  Wigner-Eckart Theorem*, §5, Eq. (30), and §7, Eq. (44) and the selection rules after Eq. (45).
* P. Rudra, *Irreducible Tensor Operators and the Wigner-Eckart Theorem for Finite Magnetic Groups*,
  Bulletin de l'Académie Polonaise des Sciences, Série des sciences math., astr. et phys. 25 (1977),
  521, §3, Eq. (10), and §1, p. 1, references [3]–[5], crediting C. Eckart, *The Application of
  Group Theory to the Quantum Dynamics of Monatomic Systems*, Reviews of Modern Physics 2 (1930),
  305–380, https://doi.org/10.1103/revmodphys.2.305, with the theorem; numbers from
  arXiv:0911.0276v1.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  American Mathematical Society, 2009, §2.1, Eq. (2.10), p. 57.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.MolecularDynamics

open Domains.Chemistry.MolecularDynamics

open scoped InnerProductSpace

local notation "SU₂" => (Matrix.specialUnitaryGroup (Fin 2) ℂ)

/-- A homomorphism $D$ from $SU(2)$ to the $(n + 1) \times (n + 1)$ complex matrices is the
standard irreducible representation of angular momentum $j = n/2$ in the Condon–Shortley basis:
$D$ is continuous, and for each $a \in \{x, y, z\}$ and every path $\gamma$ in $SU(2)$ with
$\gamma(t) = \exp(-\mathrm i t\sigma_a/2)$, every entry satisfies
$\frac{d}{dt} D(\gamma(t))_{\mu m}|_{t=0} = -\mathrm i (J_a)_{\mu m}$.

Source: R. G. Littlejohn, *Physics 221A lecture notes*, University of California, Berkeley,
2021–22, https://bohr.physics.berkeley.edu/classes/221/notes/: Notes 12, §4, Eq. (11), the
generators $J_k = \mathrm i\hbar\, \partial U/\partial\theta_k$ at $\theta = 0$, and §13,
Eq. (52), the rotations about the coordinate axes; Notes 13, §5, Eqs. (47)–(49), the matrices of
the generators in the standard angular momentum basis, and §6, Eq. (58), the action of a rotation
on that basis through $D^j_{m'm}$. The cited notes do not require $D$ to be continuous; that
requirement is part of this definition. -/
def IsStandardIrrep (twoJ : ℕ) (D : SU₂ →* Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ) :
    Prop :=
  Continuous D ∧
    (∀ γ : ℝ → SU₂, (∀ t, (γ t : Matrix (Fin 2) (Fin 2) ℂ) = su2RotX t) →
      ∀ μ m, HasDerivAt (fun t => D (γ t) μ m) (-Complex.I * angMomXMatrix twoJ μ m) 0) ∧
    (∀ γ : ℝ → SU₂, (∀ t, (γ t : Matrix (Fin 2) (Fin 2) ℂ) = su2RotY t) →
      ∀ μ m, HasDerivAt (fun t => D (γ t) μ m) (-Complex.I * angMomYMatrix twoJ μ m) 0) ∧
    (∀ γ : ℝ → SU₂, (∀ t, (γ t : Matrix (Fin 2) (Fin 2) ℂ) = su2RotZ t) →
      ∀ μ m, HasDerivAt (fun t => D (γ t) μ m) (-Complex.I * angMomZMatrix twoJ μ m) 0)

/-- The angular momenta $j = n/2$ and $k = n'/2$ couple to $l = n''/2$: $|j - k| \le l \le j + k$
and $j + k + l$ is an integer.

Source: DLMF §34.2, Eq. (34.2.1) and the paragraph before it (NIST Digital Library of
Mathematical Functions, release 1.2.8 of 2026-09-15), https://dlmf.nist.gov/34.2. -/
def IsAdmissibleCoupling (twoJ twoK twoL : ℕ) : Prop :=
  twoK ≤ twoJ + twoL ∧ twoJ ≤ twoK + twoL ∧ twoL ≤ twoJ + twoK ∧ Even (twoJ + twoK + twoL)

/-- A real function $c(j, m, k, q, l, M)$ gives the Condon–Shortley Clebsch–Gordan coefficients
$\langle j m; k q | l M \rangle$ at all half-integer arguments of the standard form: for each
$j$, $k$, $l$, with $w_M = \sum_{m,q} \langle j m; k q | l M \rangle\, e_m \otimes e_q$, the
coefficients vanish when $j$, $k$, $l$ do not couple; when they do, the total $J_z$, $J_+$ and
$J_-$ act on the $w_M$ by the standard matrices of angular momentum $l$, the vector $w_l$ has
norm $1$, and $\langle j j; k (l - j) | l l \rangle > 0$.

Source: DLMF §34.1, Eq. (34.1.1), and §34.2, Eqs. (34.2.1)–(34.2.3) (NIST Digital Library of
Mathematical Functions, release 1.2.8 of 2026-09-15), https://dlmf.nist.gov/34.1, for the
coefficients and when they vanish. R. G. Littlejohn, *Physics 221A lecture notes*, University of
California, Berkeley, 2021–22, Notes 18, *Coupling of Ket Spaces and the Addition of Angular
Momenta*, §11, Eq. (47a), the coupled vectors, Eq. (52), the action of the total $J_-$ on them,
and Eq. (48), the sign condition, crediting E. U. Condon and G. H. Shortley, *The Theory of
Atomic Spectra*, Cambridge University Press, 1935; §11 refers to Notes 13, §4, for the standard
action of $J_\pm$; https://bohr.physics.berkeley.edu/classes/221/notes/jjcouple.pdf. -/
def IsCondonShortleyCG (cg : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ twoJ twoK twoL : ℕ,
    let w : Fin (twoL + 1) → Fin (twoJ + 1) × Fin (twoK + 1) → ℝ := fun r ip =>
      cg ((twoJ : ℝ) / 2) (magneticNumber twoJ ip.1) ((twoK : ℝ) / 2)
        (magneticNumber twoK ip.2) ((twoL : ℝ) / 2) (magneticNumber twoL r)
    (¬ IsAdmissibleCoupling twoJ twoK twoL → ∀ r, w r = 0) ∧
    (IsAdmissibleCoupling twoJ twoK twoL →
      (∀ r, coupledAngMomApply twoJ twoK angMomZReal (w r) =
        ∑ r', angMomZReal twoL r' r • w r') ∧
      (∀ r, coupledAngMomApply twoJ twoK raisingMatrix (w r) =
        ∑ r', raisingMatrix twoL r' r • w r') ∧
      (∀ r, coupledAngMomApply twoJ twoK loweringMatrix (w r) =
        ∑ r', loweringMatrix twoL r' r • w r') ∧
      ∑ ip, w (Fin.last twoL) ip ^ 2 = 1 ∧
      0 < cg ((twoJ : ℝ) / 2) ((twoJ : ℝ) / 2) ((twoK : ℝ) / 2)
        ((twoL : ℝ) / 2 - (twoJ : ℝ) / 2) ((twoL : ℝ) / 2) ((twoL : ℝ) / 2))

/-- A homomorphism $U$ from $SU(2)$ to the bounded operators on a complex Hilbert space is a
strongly continuous unitary representation: each $U(g)$ is unitary and $g \mapsto U(g)v$ is
continuous for every vector $v$.

Source: R. G. Littlejohn, *Physics 221A lecture notes*, University of California, Berkeley,
2021–22, Notes 12, *Rotations in Quantum Mechanics, and Rotations of Spin-1/2 Systems*, §3,
Eqs. (2)–(5), a representation of rotations by unitary operators;
https://bohr.physics.berkeley.edu/classes/221/notes/spinrot.pdf. G. Teschl, *Mathematical Methods
in Quantum Mechanics*, Graduate Studies in Mathematics 99, American Mathematical Society, 2009,
§2.1, Eq. (2.10), p. 57, strong continuity, stated there for one-parameter unitary groups. -/
def IsStronglyContinuousUnitaryRep {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] (U : SU₂ →* (𝓗 →L[ℂ] 𝓗)) : Prop :=
  (∀ g, U g ∈ unitary (𝓗 →L[ℂ] 𝓗)) ∧ ∀ v : 𝓗, Continuous fun g => U g v

/-- **Wigner–Eckart theorem.** Let $U$ be a strongly continuous unitary representation of
$SU(2)$ on a complex Hilbert space (for a molecule: the rotations of all electronic and nuclear
coordinates together with the spin rotations). Let $(a_m)$ and $(b_{m'})$ be orthonormal
families that transform by $D^j$ and $D^{j'}$, and let $T_q$, $q = -k, \dots, k$, be bounded
operators forming a rank-$k$ spherical tensor operator:
$U(g) T_q = \sum_p D^k_{pq}(g)\, T_p U(g)$ for every $g$. Then there is a complex number $c$,
independent of $m$, $q$ and $m'$, with
$\langle \alpha' j' m' | T_q | \alpha j m \rangle = \langle j m; k q | j' m' \rangle\, c$ for all
$m$, $q$, $m'$. In particular a nonzero matrix element has $m' = m + q$ and
$|j - k| \le j' \le j + k$ with $j + k + j'$ an integer.

Source: R. G. Littlejohn, *Physics 221A lecture notes*, University of California, Berkeley,
2021–22, Notes 20, *The Wigner-Eckart Theorem*, §7, Eq. (44), which states that the matrix
element is the Clebsch–Gordan coefficient times a reduced matrix element independent of the
magnetic quantum numbers, and the selection rules after Eq. (45), for irreducible tensor
operators defined by §5, Eq. (30);
https://bohr.physics.berkeley.edu/classes/221/notes/wigeck.pdf. P. Rudra, *Irreducible Tensor
Operators and the Wigner-Eckart Theorem for Finite Magnetic Groups*, Bulletin de l'Académie
Polonaise des Sciences, Série des sciences math., astr. et phys. 25 (1977), 521, §3, Eq. (10),
the theorem for groups with only linear elements, and §1, p. 1, references [3]–[5], crediting C.
Eckart, *The Application of Group Theory to the Quantum Dynamics of Monatomic Systems*, Reviews
of Modern Physics 2 (1930), 305–380; numbers from arXiv:0911.0276v1;
https://doi.org/10.1103/revmodphys.2.305. The vanishing conditions are those of DLMF §34.2,
Eqs. (34.2.1)–(34.2.3) (NIST Digital Library of Mathematical Functions, release 1.2.8 of
2026-09-15), https://dlmf.nist.gov/34.2. The cited notes state the theorem for the rotation
operators of a quantum system, with standard angular momentum bases of kets and, in §5, tensor
operators of integer order. They do not state it for half-integer order, for bounded operators on
a Hilbert space carrying a strongly continuous unitary representation of $SU(2)$, or for
orthonormal families that transform by $D^j$ and $D^{j'}$; these are part of the statement to
prove. -/
public theorem_wanted wigner_eckart {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] (twoJ twoK twoJ' : ℕ)
    (Dj : SU₂ →* Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ) (hDj : IsStandardIrrep twoJ Dj)
    (Dk : SU₂ →* Matrix (Fin (twoK + 1)) (Fin (twoK + 1)) ℂ) (hDk : IsStandardIrrep twoK Dk)
    (Dj' : SU₂ →* Matrix (Fin (twoJ' + 1)) (Fin (twoJ' + 1)) ℂ)
    (hDj' : IsStandardIrrep twoJ' Dj')
    (cg : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (hcg : IsCondonShortleyCG cg)
    (U : SU₂ →* (𝓗 →L[ℂ] 𝓗)) (hU : IsStronglyContinuousUnitaryRep U)
    (a : Fin (twoJ + 1) → 𝓗) (ha : Orthonormal ℂ a)
    (haU : ∀ g m, U g (a m) = ∑ μ, Dj g μ m • a μ)
    (b : Fin (twoJ' + 1) → 𝓗) (hb : Orthonormal ℂ b)
    (hbU : ∀ g m', U g (b m') = ∑ μ, Dj' g μ m' • b μ)
    (T : Fin (twoK + 1) → 𝓗 →L[ℂ] 𝓗)
    (hTU : ∀ g q, U g * T q = ∑ p, Dk g p q • (T p * U g)) :
    (∃ c : ℂ, ∀ m q m', ⟪b m', T q (a m)⟫_ℂ =
      ((cg ((twoJ : ℝ) / 2) (magneticNumber twoJ m) ((twoK : ℝ) / 2) (magneticNumber twoK q)
        ((twoJ' : ℝ) / 2) (magneticNumber twoJ' m') : ℝ) : ℂ) * c) ∧
    ∀ m q m', ⟪b m', T q (a m)⟫_ℂ ≠ 0 →
      magneticNumber twoJ' m' = magneticNumber twoJ m + magneticNumber twoK q ∧
        IsAdmissibleCoupling twoJ twoK twoJ'

end WantedExt.Chemistry.MolecularDynamics
