/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Coulomb Hamiltonians of charged quantum particles

Definitions shared by the stability-of-matter and molecular-spectra statements. Hartree atomic
units are used throughout, $\hbar = m_e = e = 1$: a particle of mass $m$ has kinetic energy
$-\frac{1}{2m}\Delta$, so an electron has $-\frac12\Delta$.

Particles are numbered $1, \dots, n$. A wavefunction of $n$ particles with $q$ spin states each
is a function $\psi(\sigma, x)$ of spin labels $\sigma = (\sigma_1, \dots, \sigma_n) \in
\{1, \dots, q\}^n$ and positions $x = (x_1, \dots, x_n) \in (\mathbb{R}^3)^n$. The Hilbert space
is $L^2$ for counting measure on spin labels times Lebesgue measure on $\mathbb{R}^{3n}$, that is
$L^2((\mathbb{R}^3 \times \{1, \dots, q\})^n)$. Permutations of particles act jointly on
positions and spin labels. Distances between points of $\mathbb{R}^3$ are Euclidean. On the
null set where two charges coincide, a Coulomb term $1/|y - y'|$ takes the value $0$.

A Hamiltonian is given by its differential expression on smooth compactly supported test
functions that satisfy a prescribed admissibility condition, such as a permutation symmetry.
Its graph is the closure, in $L^2 \times L^2$, of the graph of that expression on admissible
test functions; eigenpairs are defined from this closure. The spectrum and the essential
spectrum are defined by Weyl sequences of normalized admissible test functions, and the ground
state energy as the infimum of the energy over normalized admissible test functions.
-/

@[expose] public section

namespace Domains.Chemistry.StabilityOfMatter

open MeasureTheory Filter Topology

/-- The Euclidean distance between two points $u$ and $v$ of $\mathbb{R}^3$,

$$|u - v| = \Big(\sum_{a=1}^{3} (u_a - v_a)^2\Big)^{1/2}.$$

Source: derived here. -/
noncomputable def euclidDist3 (u v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ a : Fin 3, (u a - v a) ^ 2)

/-- Configurations $x = (x_1, \dots, x_n) \in (\mathbb{R}^3)^n$ of $n$ particles.

Source: derived here. -/
abbrev ParticlePositions (n : ℕ) : Type := Fin n → Fin 3 → ℝ

/-- Spin labels $\sigma = (\sigma_1, \dots, \sigma_n) \in \{1, \dots, q\}^n$ of $n$ particles with
$q$ spin states each.

Source: derived here. -/
abbrev SpinLabels (n q : ℕ) : Type := Fin n → Fin q

/-- A wavefunction of $n$ particles with $q$ spin states, written as a complex function
$\psi(\sigma, x)$ of the spin labels $\sigma$ and the positions $x$.

Source: derived here. -/
abbrev SpinWaveFn (n q : ℕ) : Type := SpinLabels n q → ParticlePositions n → ℂ

/-- The product of counting measure on $\{1, \dots, q\}^n$ and Lebesgue measure on
$(\mathbb{R}^3)^n$.

Source: derived here. -/
noncomputable def configMeasure (n q : ℕ) : Measure (SpinLabels n q × ParticlePositions n) :=
  (Measure.count : Measure (SpinLabels n q)).prod (volume : Measure (ParticlePositions n))

/-- The Hilbert space $L^2((\mathbb{R}^3 \times \{1, \dots, q\})^n)$ of complex square-integrable
functions of $n$ particles with $q$ spin states.

Source: derived here. -/
abbrev WaveSpace (n q : ℕ) : Type := Lp ℂ 2 (configMeasure n q)

/-- A wavefunction $\psi$ read as the function $(\sigma, x) \mapsto \psi(\sigma, x)$ on
$\{1, \dots, q\}^n \times (\mathbb{R}^3)^n$.

Source: derived here. -/
def onConfig {n q : ℕ} (φ : SpinWaveFn n q) : SpinLabels n q × ParticlePositions n → ℂ :=
  fun p => φ p.1 p.2

/-- The coordinate direction $e_{i,a} \in (\mathbb{R}^3)^n$: the unit vector along axis $a$ of
particle $i$.

Source: derived here. -/
def coordDir {n : ℕ} (i : Fin n) (a : Fin 3) : ParticlePositions n :=
  fun j b => if j = i ∧ b = a then 1 else 0

/-- The second directional derivative $\partial_v^2 f(x)$ of $f : (\mathbb{R}^3)^n \to
\mathbb{C}$ along $v$, computed from Fréchet derivatives; it is $0$ where they do not exist.

Source: derived here. -/
noncomputable def secondDirDeriv {n : ℕ} (f : ParticlePositions n → ℂ)
    (v x : ParticlePositions n) : ℂ :=
  fderiv ℝ (fun y => fderiv ℝ f y v) x v

/-- The Laplacian $\Delta_i f(x) = \sum_{a=1}^{3} \partial_{e_{i,a}}^2 f(x)$ in the three
coordinates of particle $i$.

Source: derived here. -/
noncomputable def laplacianAt {n : ℕ} (i : Fin n) (f : ParticlePositions n → ℂ)
    (x : ParticlePositions n) : ℂ :=
  ∑ a : Fin 3, secondDirDeriv f (coordDir i a) x

/-- The full Laplacian $\sum_{i=1}^{n} \Delta_i$ on $\mathbb{R}^{3n}$, applied to each spin
component $\psi(\sigma, \cdot)$ of a wavefunction.

Source: derived here. -/
noncomputable def fullLaplacian {n q : ℕ} (φ : SpinWaveFn n q) : SpinWaveFn n q :=
  fun σ x => ∑ i : Fin n, laplacianAt i (φ σ) x

/-- The Coulomb energy of $n$ charges $e_1, \dots, e_n$ at $y_1, \dots, y_n$ and $K$ clamped
charges $Z_1, \dots, Z_K$ at $R_1, \dots, R_K$, plus a real constant $U$:

$$\sum_{1 \le i < j \le n} \frac{e_i e_j}{|y_i - y_j|}
  + \sum_{i=1}^{n} \sum_{k=1}^{K} \frac{e_i Z_k}{|y_i - R_k|} + U.$$

There is no interaction among the clamped charges beyond $U$, and a term whose two points
coincide is $0$.

Sources: E. H. Lieb, Quantum mechanics, the stability of matter and quantum electrodynamics,
arXiv:math-ph/0401004v1, §2, equation (4), p. 6, for electrons of charge $-1$ and fixed nuclei;
C. Hainzl, M. Lewin and J. P. Solovej, The thermodynamic limit of quantum Coulomb systems. Part II.
Applications, arXiv:0806.1709v2, §2.2, equation (43), pp. 26–27, for mobile nuclei. Charges $e_i$ of
either sign and the value $0$ at coinciding points are conventions of this module. -/
noncomputable def coulombPotential {n K : ℕ} (e : Fin n → ℝ) (Z : Fin K → ℝ)
    (R : Fin K → Fin 3 → ℝ) (U : ℝ) (y : ParticlePositions n) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, if i < j then e i * e j / euclidDist3 (y i) (y j) else 0) +
    (∑ i : Fin n, ∑ k : Fin K, e i * Z k / euclidDist3 (y i) (R k)) + U

/-- The nuclear repulsion $U = \sum_{1 \le k < l \le K} Z_k Z_l / |R_k - R_l|$ of $K$ clamped
charges $Z_k$ at $R_k$; a term with $R_k = R_l$ is $0$.

Sources: E. H. Lieb, Quantum mechanics, the stability of matter and quantum electrodynamics,
arXiv:math-ph/0401004v1, §2, the third sum of equation (4), p. 6; S. Fournais, M. Hoffmann-Ostenhof,
T. Hoffmann-Ostenhof and T. Ø. Sørensen, Sharp regularity results for Coulombic many-electron wave
functions, Comm. Math. Phys. 255 (2005), 183–227, arXiv:math-ph/0312060v1, §1.1, p. 1, the
internuclear repulsion $U$. The value $0$ at coinciding positions is a convention of this module. -/
noncomputable def nuclearRepulsion {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ l : Fin K, if k < l then Z k * Z l / euclidDist3 (R k) (R l) else 0

/-- The Coulomb Hamiltonian

$$H\psi = \sum_{i=1}^{n} -\frac{1}{2 m_i} \Delta_i \psi + V \psi,$$

with $V$ the Coulomb energy of the charges $e_i$, the clamped charges $Z_k$ at $R_k$ and the
constant $U$, applied pointwise to each spin component; the masses $m_i$ are real numbers, and
$1/(2 m_i) = 0$ when $m_i = 0$.

Sources: M. Lewin, Geometric methods for nonlinear many-body quantum systems, J. Funct. Anal. 260
(2011), 3535–3595, §2.2, equation (2.6), p. 20, and Example 2.7, p. 21 (numbers from
arXiv:1009.2836v3), for electrons of mass $1$; D. Lundholm, Methods of modern mathematical physics:
Uncertainty and exclusion principles in quantum mechanics, lecture notes, arXiv:1805.03063v1, §3.1,
Example 3.4, equation (3.6), p. 17, for the kinetic energy $p^2/(2m)$ of a particle of mass $m$;
C. Hainzl, M. Lewin and J. P. Solovej, The thermodynamic limit of quantum Coulomb systems. Part II.
Applications, arXiv:0806.1709v2, §2.2, equation (43), pp. 26–27, for nuclei of finite mass. The
value $1/(2 m_i) = 0$ for $m_i = 0$ is a convention of this module. -/
noncomputable def coulombAction {n q K : ℕ} (m e : Fin n → ℝ) (Z : Fin K → ℝ)
    (R : Fin K → Fin 3 → ℝ) (U : ℝ) (φ : SpinWaveFn n q) : SpinWaveFn n q :=
  fun σ x => (∑ i : Fin n, -((1 / (2 * m i) : ℝ) : ℂ) * laplacianAt i (φ σ) x) +
    (coulombPotential e Z R U x : ℂ) * φ σ x

/-- The molecular Hamiltonian with dynamic nuclei: $N$ electrons of mass $1$ and charge $-1$
(particles $1, \dots, N$) and $K$ nuclei of masses $M_k$ and charges $Z_k$ (particles
$N + 1, \dots, N + K$), all mobile, with every Coulomb pair interacting, no clamped charge
and no constant term.

Sources: C. Hainzl, M. Lewin and J. P. Solovej, The thermodynamic limit of quantum Coulomb systems.
Part II. Applications, arXiv:0806.1709v2, §2.2, equation (43), pp. 26–27, for electrons and one kind
of mobile nuclei, with vector potential zero and with electron mass $\frac12$ there; M. Lewin,
Geometric methods for nonlinear many-body quantum systems, J. Funct. Anal. 260 (2011), 3535–3595,
Remark 2.6, p. 23 (numbers from arXiv:1009.2836v3), for systems of several kinds of particles. -/
noncomputable def moleculeAction {q : ℕ} (N K : ℕ) (M Z : Fin K → ℝ)
    (φ : SpinWaveFn (N + K) q) : SpinWaveFn (N + K) q :=
  coulombAction (Fin.append (fun _ : Fin N => (1 : ℝ)) M) (Fin.append (fun _ : Fin N => (-1 : ℝ)) Z)
    (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → Fin 3 → ℝ) 0 φ

/-- The clamped-nuclei electronic Hamiltonian of $N$ electrons in the field of $K$ nuclei of
charges $Z_k$ at $R_k$, nuclear repulsion included:

$$H_N = \sum_{i=1}^{N} \Big(-\frac12 \Delta_i - \sum_{k=1}^{K} \frac{Z_k}{|x_i - R_k|}\Big)
  + \sum_{1 \le i < j \le N} \frac{1}{|x_i - x_j|}
  + \sum_{1 \le k < l \le K} \frac{Z_k Z_l}{|R_k - R_l|}.$$

Sources: M. Lewin, Geometric methods for nonlinear many-body quantum systems, J. Funct. Anal. 260
(2011), 3535–3595, §2.2, equation (2.6), p. 20, and Example 2.7, p. 21 (numbers from
arXiv:1009.2836v3), without the nuclear repulsion; E. H. Lieb, Quantum mechanics, the stability of
matter and quantum electrodynamics, arXiv:math-ph/0401004v1, §2, equation (4), p. 6, for the Coulomb
energy with the nuclear repulsion; P. T. Nam, The ionization problem in quantum mechanics, in The
Physics and Mathematics of Elliott Lieb, EMS Press, 2022, 93–120, §1, equation (2), p. 1 (numbers
from arXiv:2206.15393v1), for an atom, with kinetic energy $-\Delta$ there. -/
noncomputable def electronicAction {N q K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ)
    (φ : SpinWaveFn N q) : SpinWaveFn N q :=
  coulombAction (fun _ => 1) (fun _ => -1) Z R (nuclearRepulsion Z R) φ

/-- A test function: every spin component $\psi(\sigma, \cdot)$ is infinitely differentiable on
$\mathbb{R}^{3n}$ and has compact support.

Source: derived here. -/
def IsSmoothCompactWave {n q : ℕ} (φ : SpinWaveFn n q) : Prop :=
  ∀ σ : SpinLabels n q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ σ) ∧ HasCompactSupport (φ σ)

/-- Exchange symmetry for particles sorted into species, each species fermionic or bosonic:
for any two distinct particles $i \ne j$ of the same species, exchanging their positions and
their spin labels multiplies $\psi$ by $-1$ if the species is fermionic and by $1$ if it is
bosonic. Particles of different species are not exchanged.

Sources: D. Lundholm, Methods of modern mathematical physics: Uncertainty and exclusion principles
in quantum mechanics, lecture notes, arXiv:1805.03063v1, §3.7, equations (3.44)–(3.47), p. 36, for
bosons and fermions without spin, and §5.2, p. 73, for spin as an internal degree of freedom with
$q$ states; M. Lewin, Geometric methods for nonlinear many-body quantum systems, J. Funct. Anal. 260
(2011), 3535–3595, §1.1, p. 8, and Remark 2.6, p. 23 (numbers from arXiv:1009.2836v3), for several
kinds of particles. Exchanging positions and spin labels jointly is how this module encodes spin. -/
def IsExchangeSymmetric {n q : ℕ} {S : Type} (species : Fin n → S) (fermionic : S → Bool)
    (φ : SpinWaveFn n q) : Prop :=
  ∀ i j : Fin n, i ≠ j → species i = species j → ∀ (σ : SpinLabels n q) (x : ParticlePositions n),
    φ (σ ∘ ⇑(Equiv.swap i j)) (x ∘ ⇑(Equiv.swap i j)) =
      (if fermionic (species i) then (-1 : ℂ) else 1) * φ σ x

/-- The statistics of a system of identical particles.

Source: derived here. -/
inductive ParticleStatistics where
  /-- No symmetry condition: the full space. -/
  | distinguishable
  /-- Wavefunctions symmetric under every exchange of two particles. -/
  | bosonic
  /-- Wavefunctions antisymmetric under every exchange of two particles. -/
  | fermionic

/-- The symmetry condition that a statistics imposes on a wavefunction of $n$ identical
particles: none for distinguishable particles, symmetry under every exchange of two particles
(positions and spin labels jointly) for bosons, and antisymmetry for fermions.

Sources: D. Lundholm, Methods of modern mathematical physics: Uncertainty and exclusion principles
in quantum mechanics, lecture notes, arXiv:1805.03063v1, §3.7, equations (3.46)–(3.47), p. 36;
M. Lewin, Geometric methods for nonlinear many-body quantum systems, J. Funct. Anal. 260 (2011),
3535–3595, §1.1, p. 8 (numbers from arXiv:1009.2836v3); P. T. Nam, The ionization problem in quantum
mechanics, in The Physics and Mathematics of Elliott Lieb, EMS Press, 2022, 93–120, §1, equation
(1), p. 1 (numbers from arXiv:2206.15393v1). -/
def ParticleStatistics.SymmetryCondition {n q : ℕ} : ParticleStatistics → SpinWaveFn n q → Prop
  | .distinguishable, _ => True
  | .bosonic, φ => IsExchangeSymmetric (fun _ : Fin n => ()) (fun _ => false) φ
  | .fermionic, φ => IsExchangeSymmetric (fun _ : Fin n => ()) (fun _ => true) φ

/-- An admissible electronic wavefunction for a statistics: a test function that satisfies the
symmetry condition of that statistics.

Source: derived here. -/
def electronicAdmissible {n q : ℕ} (stat : ParticleStatistics) (φ : SpinWaveFn n q) : Prop :=
  IsSmoothCompactWave φ ∧ stat.SymmetryCondition φ

/-- The pair $(f, g)$ of elements of $L^2$ lies in the closure of the graph of a Hamiltonian $H$
on admissible test functions: there are admissible test functions $\varphi_k$ with
$\|\varphi_k - f\|_2 \to 0$ and $\|H\varphi_k - g\|_2 \to 0$.

Source: derived here. -/
def InClosureGraph {n q : ℕ} (adm : SpinWaveFn n q → Prop)
    (act : SpinWaveFn n q → SpinWaveFn n q) (f g : WaveSpace n q) : Prop :=
  ∃ φ : ℕ → SpinWaveFn n q, (∀ k, adm (φ k)) ∧
    Tendsto (fun k => eLpNorm (fun p => onConfig (φ k) p - f p) 2 (configMeasure n q))
      atTop (𝓝 0) ∧
    Tendsto (fun k => eLpNorm (fun p => onConfig (act (φ k)) p - g p) 2 (configMeasure n q))
      atTop (𝓝 0)

/-- An eigenpair $(f, E)$ of the closure of a Hamiltonian $H$ on admissible test functions:
$f \ne 0$ in $L^2$, and the pair $(f, Ef)$ lies in the closure of the graph of $H$.

Source: G. Teschl, Mathematical Methods in Quantum Mechanics, Graduate Studies in Mathematics 99,
American Mathematical Society, 2009, read in the author's online edition, §2.2, p. 63, the closure
of an operator as the closure of its graph, and §2.4, p. 74, eigenvalues and eigenvectors,
https://doi.org/10.1090/gsm/099. -/
def IsEigenpair {n q : ℕ} (adm : SpinWaveFn n q → Prop)
    (act : SpinWaveFn n q → SpinWaveFn n q) (f : WaveSpace n q) (E : ℝ) : Prop :=
  f ≠ 0 ∧ InClosureGraph adm act f ((E : ℂ) • f)

/-- A real number $E$ in the spectrum of a Hamiltonian $H$, defined by a Weyl sequence of
admissible test functions: there are admissible test functions $\varphi_k$ with
$\|\varphi_k\|_2 = 1$ and $\|(H - E)\varphi_k\|_2 \to 0$.

Source: G. Teschl, Mathematical Methods in Quantum Mechanics, Graduate Studies in Mathematics 99,
American Mathematical Society, 2009, read in the author's online edition, §2.4, Lemma 2.16, p. 76,
Weyl sequences, https://doi.org/10.1090/gsm/099. -/
def InSpectrum {n q : ℕ} (adm : SpinWaveFn n q → Prop)
    (act : SpinWaveFn n q → SpinWaveFn n q) (E : ℝ) : Prop :=
  ∃ φ : ℕ → SpinWaveFn n q, (∀ k, adm (φ k)) ∧
    (∀ k, eLpNorm (onConfig (φ k)) 2 (configMeasure n q) = 1) ∧
    Tendsto (fun k => eLpNorm (fun p => onConfig (act (φ k)) p - (E : ℂ) * onConfig (φ k) p) 2
      (configMeasure n q)) atTop (𝓝 0)

/-- A real number $E$ in the essential spectrum of a Hamiltonian $H$, defined by a singular
Weyl sequence of admissible test functions: there are admissible test functions $\varphi_k$
with $\|\varphi_k\|_2 = 1$, $\langle g, \varphi_k \rangle \to 0$ for every $g$ in $L^2$, and
$\|(H - E)\varphi_k\|_2 \to 0$.

Sources: G. Teschl, Mathematical Methods in Quantum Mechanics, Graduate Studies in Mathematics 99,
American Mathematical Society, 2009, read in the author's online edition, §6.4, Lemma 6.17 (Weyl
criterion), p. 145, singular Weyl sequences, https://doi.org/10.1090/gsm/099; M. Lewin, Geometric
methods for nonlinear many-body quantum systems, J. Funct. Anal. 260 (2011), 3535–3595, §2.2,
equation (2.9) and the text after it, p. 22 (numbers from arXiv:1009.2836v3). -/
def InEssentialSpectrum {n q : ℕ} (adm : SpinWaveFn n q → Prop)
    (act : SpinWaveFn n q → SpinWaveFn n q) (E : ℝ) : Prop :=
  ∃ φ : ℕ → SpinWaveFn n q, (∀ k, adm (φ k)) ∧
    (∀ k, eLpNorm (onConfig (φ k)) 2 (configMeasure n q) = 1) ∧
    (∀ g : WaveSpace n q, Tendsto (fun k =>
      ∫ p, starRingEnd ℂ (g p) * onConfig (φ k) p ∂configMeasure n q) atTop (𝓝 0)) ∧
    Tendsto (fun k => eLpNorm (fun p => onConfig (act (φ k)) p - (E : ℂ) * onConfig (φ k) p) 2
      (configMeasure n q)) atTop (𝓝 0)

/-- The squared norm $\|\psi\|^2 = \sum_{\sigma} \int |\psi(\sigma, x)|^2 \, dx$, as a Bochner
integral, which is $0$ when the integrand is not integrable.

Source: derived here. -/
noncomputable def waveNormSq {n q : ℕ} (φ : SpinWaveFn n q) : ℝ :=
  ∫ p, ‖onConfig φ p‖ ^ 2 ∂configMeasure n q

/-- The energy $\operatorname{Re} \langle \psi, H\psi \rangle =
\operatorname{Re} \sum_{\sigma} \int \overline{\psi(\sigma, x)} \, (H\psi)(\sigma, x) \, dx$ of
a wavefunction, as a Bochner integral, which is $0$ when the integrand is not integrable.

Source: derived here. -/
noncomputable def energyExpectation {n q : ℕ} (act : SpinWaveFn n q → SpinWaveFn n q)
    (φ : SpinWaveFn n q) : ℝ :=
  (∫ p, starRingEnd ℂ (onConfig φ p) * onConfig (act φ) p ∂configMeasure n q).re

/-- The ground state energy of a Hamiltonian $H$ on admissible test functions: $E$ is the
greatest lower bound of the energies $\operatorname{Re} \langle \psi, H\psi \rangle$ of the
admissible test functions $\psi$ with $\|\psi\|^2 = 1$.

Sources: P. T. Nam, The ionization problem in quantum mechanics, in The Physics and Mathematics of
Elliott Lieb, EMS Press, 2022, 93–120, §1, equations (2)–(4), pp. 1–2 (numbers from
arXiv:2206.15393v1), with smooth compactly supported functions as a core there; M. Lewin, Geometric
methods for nonlinear many-body quantum systems, J. Funct. Anal. 260 (2011), 3535–3595, §2.2,
equation (2.9), p. 22 (numbers from arXiv:1009.2836v3). -/
def IsGroundStateEnergy {n q : ℕ} (adm : SpinWaveFn n q → Prop)
    (act : SpinWaveFn n q → SpinWaveFn n q) (E : ℝ) : Prop :=
  IsGLB {e : ℝ | ∃ φ, adm φ ∧ waveNormSq φ = 1 ∧ energyExpectation act φ = e} E

/-- The ground state energy $E_N$ of $N$ electrons with $q$ spin states and a given statistics in
the field of $K$ clamped nuclei of charges $Z_k$ at $R_k$, nuclear repulsion included: for
$N \ge 1$, the ground state energy of the clamped-nuclei electronic Hamiltonian on admissible
test functions, and for $N = 0$, the nuclear repulsion $E_0 = U$.

Source: derived here. -/
def IsElectronicGroundEnergy (stat : ParticleStatistics) (N q : ℕ) {K : ℕ} (Z : Fin K → ℝ)
    (R : Fin K → Fin 3 → ℝ) (E : ℝ) : Prop :=
  if N = 0 then E = nuclearRepulsion Z R else
    IsGroundStateEnergy (electronicAdmissible (n := N) (q := q) stat) (electronicAction Z R) E

end Domains.Chemistry.StabilityOfMatter
