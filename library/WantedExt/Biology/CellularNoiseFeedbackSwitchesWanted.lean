/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.HeatKernel
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Function.Iterate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Matrix

/-!
# Cellular noise, feedback and switches

Thirteen statements to prove about feedback, noise and switching in cellular networks, in eight
groups. The exact hypotheses and conclusions, and the sources each follows, with locators, are
in the docstrings of the statements.

1. **Goodwin–Griffith secant threshold and the Mallet-Paret–Smith theorem.** For $m \ge 3$
   and $S = \sec(\pi / m)^m$ ($S = 8$ for $m = 3$): the positive equilibrium of the $m$-stage
   Goodwin repression loop with Hill exponent $n > 0$, its Hurwitz Jacobian when $n \le S$,
   the secant threshold $S$ for the loop gain with equal decay rates and a nonconstant positive
   periodic solution above it (Arcak and Sontag 2006, crediting Tyson and Othmer 1978 and Thron
   1991); and, for a monotone cyclic feedback system, Mallet-Paret and Smith's (1990)
   Poincaré–Bendixson alternative for the $\omega$-limit set of a solution that stays in a
   compact set.
2. **Lestas–Vinnicombe–Paulsson bound for the exact jump process.** Whether the stationary
   normalized variance of a molecule $X_1$, born at a rate that is an arbitrary causal
   functional of the birth history of a signal $X_2$, is at least
   $2 / (\langle x_1 \rangle (1 + \sqrt{1 + 4 \alpha \tau_1}))$ when $X_1$ is the exact jump
   process; Lestas, Vinnicombe and Paulsson (2010) derive this bound with $X_1$ modeled by a
   stochastic differential equation, and the exact form is posed as an open question.
3. **Paulsson's fluctuation–dissipation decomposition.** The closed-form solution of the
   two-species Lyapunov equation $M \eta + \eta M^{\mathsf T} + D = 0$ and its form without
   feedback (Paulsson 2004), and the stationary means and variances of the linear two-stage
   gene-expression master equation (Thattai and van Oudenaarden 2001; Paulsson 2004).
4. **Berg–Purcell and Bialek–Setayeshgar chemoreception limits.** The long-time limits of $T$
   times the relative variance of the time-averaged count, $3 / (5 \pi D a c)$ for a perfectly
   monitoring sphere and $2 / (k_+ c (1 - \bar n))$ for a single two-state receptor (Berg and
   Purcell 1977; Bialek and Setayeshgar 2005).
5. **Barkai–Leibler robust exact adaptation.** The rate $V_R - V_B A / (K_B + A)$ of the total
   methylation and the adapted activity $K_B V_R / (V_B - V_R)$ for every ligand level in the
   Barkai–Leibler methylation model (Barkai and Leibler 1997; Yi et al. 2000).
6. **Derrida–Pomeau annealed approximation.** The one-step mismatch probability
   $2 p (1 - p) (1 - (1 - d)^K)$ of annealed random Boolean networks, and the order–chaos
   transition of its iteration at $2 p (1 - p) K = 1$ (Derrida and Pomeau 1986).
7. **Tyson–Novák hysteresis.** For the parameter values of Tyson and Novák (2001), one
   equilibrium of the CycB–Cdh1 model in the region of interest for small and for large cell
   mass, and three, two of them stable, for masses between saddle-node values in $(0.10, 0.11)$
   and $(0.52, 0.53)$.
8. **Peskin–Odell–Oster Brownian ratchets.** The mean first-passage time and velocity of the
   ideal ratchet, and the force–velocity law $\delta (\alpha e^{-f \delta / k_B T} - \beta)$ of
   the polymerization ratchet, with stall force $(k_B T / \delta) \log(\alpha / \beta)$
   (Peskin, Odell and Oster 1993).

## References

Works read first-hand, with the copy read:
- M. Arcak and E. D. Sontag, *Diagonal stability of a class of cyclic systems and its connection
  with the secant criterion*, Automatica 42 (2006), 1531–1537; journal-typeset copy.
- C. S. Peskin, G. M. Odell and G. F. Oster, *Cellular motions and thermal fluctuations: the
  Brownian ratchet*, Biophys. J. 65 (1993), 316–324; journal-typeset copy.
- H. C. Berg and E. M. Purcell, *Physics of chemoreception*, Biophys. J. 20 (1977), 193–219;
  journal-typeset copy.
- W. Bialek and S. Setayeshgar, *Physical limits to biochemical signaling*, Proc. Natl. Acad.
  Sci. USA 102 (2005), 10040–10045; PubMed Central copy PMC1177398.
- N. Barkai and S. Leibler, *Robustness in simple biochemical networks*, Nature 387 (1997),
  913–917; journal-typeset copy.
- T.-M. Yi, Y. Huang, M. I. Simon and J. Doyle, *Robust perfect adaptation in bacterial
  chemotaxis through integral feedback control*, Proc. Natl. Acad. Sci. USA 97 (2000),
  4649–4653; PubMed Central copy PMC18287.
- I. Lestas, G. Vinnicombe and J. Paulsson, *Fundamental limits on the suppression of molecular
  fluctuations*, Nature 467 (2010), 174–178; journal-typeset copy and authors' manuscript,
  PubMed Central PMC2996232.
- J. Paulsson, *Summing up the noise in gene networks*, Nature 427 (2004), 415–418;
  journal-typeset copy and the author's manuscript with its Supplementary Information.
- M. Thattai and A. van Oudenaarden, *Intrinsic noise in gene regulatory networks*, Proc. Natl.
  Acad. Sci. USA 98 (2001), 8614–8619; PubMed Central copy PMC37484.
- B. Derrida and Y. Pomeau, *Random networks of automata: a simple annealed approximation*,
  Europhys. Lett. 1 (1986), 45–49; journal-typeset copy.
- J. J. Tyson and B. Novák, *Regulation of the eukaryotic cell cycle: molecular antagonism,
  hysteresis, and irreversible transitions*, J. Theor. Biol. 210 (2001), 249–263;
  journal-typeset copy.
- D. Gonze and W. Abou-Jaoudé, *The Goodwin model: behind the Hill function*, PLoS ONE 8 (2013),
  e69573; PubMed Central copy PMC3731313.
- D. F. Anderson and T. G. Kurtz, *Continuous time Markov chain models for chemical reaction
  networks*, in Design and Analysis of Biomolecular Circuits, Springer, 2011, Chapter 1;
  authors' version, Section 1.
- E. Dettweiler, *Poisson approximation for point processes*, Dresdner Schriften zur
  Versicherungsmathematik 5/2007, TU Dresden, 2007; Section 1.
- M. Aldana, S. Coppersmith and L. P. Kadanoff, *Boolean dynamics with random couplings*,
  arXiv:nlin/0204062v2 (2002); Section 2.4.
- R. Katz, G. Giordano and M. Margaliot, *Instability of equilibrium and convergence to periodic
  orbits in strongly 2-cooperative systems*, arXiv:2503.09155v1 (2025), an unrefereed preprint;
  Section 4.
- T. Gedeon, *Additive neural networks and periodic patterns*, manuscript dated 8 April 1998, an
  unrefereed manuscript; Section 4.

Works credited through the works above, not read:
- B. C. Goodwin, *Oscillatory behavior in enzymatic control processes*, Adv. Enzyme Regul. 3
  (1965), 425–438 (not read; unverified).
- J. S. Griffith, *Mathematics of cellular control processes I. Negative feedback to one gene*,
  J. Theor. Biol. 20 (1968), 202–208 (not read; unverified).
- J. J. Tyson and H. G. Othmer, *The dynamics of feedback control circuits in biochemical
  pathways*, Prog. Theor. Biol. 5 (1978), 1–62 (not read; unverified).
- C. D. Thron, *The secant condition for instability in biochemical feedback control I. The role
  of cooperativity and saturability*, Bull. Math. Biol. 53 (1991), 383–401 (not read;
  unverified).
- S. Hastings, J. Tyson and D. Webster, *Existence of periodic solutions for negative feedback
  cellular control systems*, J. Differential Equations 25 (1977), 39–64 (not read; unverified).
- J. Mallet-Paret and H. L. Smith, *The Poincaré–Bendixson theorem for monotone cyclic feedback
  systems*, J. Dynam. Differential Equations 2 (1990), 367–421 (not read; unverified).
- S. A. Kauffman, *Metabolic stability and epigenesis in randomly constructed genetic nets*,
  J. Theor. Biol. 22 (1969), 437–467 (not read; unverified).
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory

namespace WantedExt.Biology.CellularNoiseFeedbackSwitchesWanted

/-! ## Linearization of vector fields -/

/-- **Unstable eigenvalue.**

A real $k \times k$ matrix $A$ has an unstable eigenvalue when some complex eigenvalue $\mu$ of
$A$, that is, some $\mu \in \mathbb{C}$ for which $\mu I - A$ is not invertible as a complex
matrix, has positive real part.

Source: the instability condition that a Jacobian has an eigenvalue with positive real part, as
used for the Goodwin system in R. Katz, G. Giordano and M. Margaliot, *Instability of
equilibrium and convergence to periodic orbits in strongly 2-cooperative systems*,
arXiv:2503.09155v1 (2025), Section 4, Corollary 3. Reading the real matrix as a complex one and
taking its spectrum over $\mathbb{C}$ is chosen here. -/
def HasUnstableEigenvalue {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re

/-! ## Goodwin–Griffith secant threshold and Mallet-Paret–Smith -/

/-- **Griffith's secant threshold for the Goodwin oscillator, as a statement to prove.**

Let $m \ge 3$ and $n > 0$. For decay rates $\alpha = (\alpha_0, \dots, \alpha_{m-1})$, the
$m$-stage Goodwin loop is the vector field $G_\alpha$ on the open positive orthant of
$\mathbb{R}^m$ given by
$$G_\alpha(x)_0 = \frac{1}{1 + x_{m-1}^n} - \alpha_0 x_0, \qquad
  G_\alpha(x)_i = x_{i-1} - \alpha_i x_i \quad (1 \le i \le m - 1),$$
where $x_{m-1}^n$ is a real power of a positive number. For $y > 0$ let
$g(y) = n y^n / (1 + y^n)$, the loop gain, and put $S = \sec(\pi / m)^m$, so that $S = 8$
for $m = 3$. The Jacobian of $G_\alpha$ at $x$ is the matrix of partial derivatives
$\partial G_\alpha(x)_i / \partial x_j$ when $G_\alpha$ is differentiable at $x$, and the zero
matrix otherwise. A real square matrix is Hurwitz when every complex eigenvalue has negative
real part. The statement to prove is that the following three statements hold.

1. (Unique equilibrium and Griffith's bound.) If every $\alpha_i > 0$, then $G_\alpha$ has
   exactly one zero in the open positive orthant; $G_\alpha$ is differentiable at every zero
   $x$ in the open positive orthant, and if $n \le S$ its Jacobian at $x$ is Hurwitz.
2. (Equal decay rates.) Let $a > 0$, let $\alpha_i = a$ for every $i$, and let $x$ be a zero
   of $G_\alpha$ in the open positive orthant. Then the Jacobian at $x$ is Hurwitz if and only
   if $g(x_{m-1}) < S$, and it has an eigenvalue with positive real part if and only if
   $S < g(x_{m-1})$. If $S < g(x_{m-1})$, there are $T > 0$ and a differentiable
   $p : \mathbb{R} \to \mathbb{R}^m$ such that, for every real $t$, $p'(t) = G_\alpha(p(t))$,
   $p(t + T) = p(t)$ and every coordinate of $p(t)$ is positive, and $p(t) \ne p(0)$ for some
   $t$.
3. (Large exponent.) If $S < n$, there is $a_0 > 0$ such that for every $a \in (0, a_0)$, with
   $\alpha_i = a$ for every $i$, the Jacobian of $G_\alpha$ at every zero in the open positive
   orthant has an eigenvalue with positive real part.

Source: M. Arcak and E. D. Sontag, *Diagonal stability of a class of cyclic systems and its
connection with the secant criterion*, Automatica 42 (2006), 1531–1537, read in the journal's
typeset version, Section 1, criterion (3): a cyclic Jacobian with diagonal $-\alpha_i$,
subdiagonal $\beta_i > 0$ and corner $-\beta_m$ is Hurwitz when
$\beta_1 \cdots \beta_m / (\alpha_1 \cdots \alpha_m) < \sec(\pi / m)^m$, a bound equal to $8$ for
$m = 3$, and with equal $\alpha_i$ the criterion is also necessary for stability; they credit it
to J. J. Tyson and H. G. Othmer, *The dynamics of feedback control circuits in biochemical
pathways*, Prog. Theor. Biol. 5 (1978), 1–62 (not read; unverified), and C. D. Thron, *The secant
condition for instability in biochemical feedback control I. The role of cooperativity and
saturability*, Bull. Math. Biol. 53 (1991), 383–401 (not read; unverified). At a positive zero
of $G_\alpha$ that ratio is $g(x_{m-1})$, which is below $n$; this gives the Hurwitz clauses of
items 1 and 2. D. Gonze and W. Abou-Jaoudé, *The Goodwin model: behind the Hill function*, PLoS
ONE 8 (2013), e69573, read in the PubMed Central copy PMC3731313, Results, first subsection,
report that Griffith showed that the three-variable model has limit cycles only for Hill
exponents above $8$, crediting J. S. Griffith, *Mathematics of cellular control processes I.
Negative feedback to one gene*, J. Theor. Biol. 20 (1968), 202–208 (not read; unverified), and
the loop to B. C. Goodwin, *Oscillatory behavior in enzymatic control processes*, Adv. Enzyme
Regul. 3 (1965), 425–438 (not read; unverified). For the periodic solution of item 2, S.
Hastings, J. Tyson and D. Webster, *Existence of periodic solutions for negative feedback
cellular control systems*, J. Differential Equations 25 (1977), 39–64 (not read; unverified),
state that the $m$-dimensional Goodwin system has a nonconstant periodic orbit when the
Jacobian at its equilibrium has no repeated eigenvalue and one with positive real part, as
stated in R. Katz, G. Giordano and M. Margaliot, arXiv:2503.09155v1 (2025), Section 4, before
Corollary 3; with equal decay rates the $m$ eigenvalues are distinct. The credits do not cover
the uniqueness of the positive zero, the equivalence for an eigenvalue with positive real part
in item 2, or item 3. -/
theorem_wanted goodwin_griffith_secant_threshold {m : ℕ} [NeZero m] (hm : 3 ≤ m) (n : ℝ)
    (hn : 0 < n) :
    let J : ((Fin m → ℝ) → Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ :=
      fun F z => LinearMap.toMatrix' (fderiv ℝ F z).toLinearMap
    let G : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ := fun α z i =>
      (if i = 0 then 1 / (1 + z (i - 1) ^ n) else z (i - 1)) - α i * z i
    let g : ℝ → ℝ := fun y => n * y ^ n / (1 + y ^ n)
    let S : ℝ := (Real.cos (Real.pi / m))⁻¹ ^ m
    (∀ α : Fin m → ℝ, (∀ i, 0 < α i) →
      (∃! x : Fin m → ℝ, (∀ i, 0 < x i) ∧ G α x = 0) ∧
      ∀ x : Fin m → ℝ, (∀ i, 0 < x i) → G α x = 0 →
        DifferentiableAt ℝ (G α) x ∧ (n ≤ S → (J (G α) x).IsHurwitz)) ∧
    (∀ a : ℝ, 0 < a → ∀ x : Fin m → ℝ, (∀ i, 0 < x i) →
      G (fun _ => a) x = 0 →
      ((J (G (fun _ => a)) x).IsHurwitz ↔ g (x (0 - 1)) < S) ∧
      (HasUnstableEigenvalue (J (G (fun _ => a)) x) ↔ S < g (x (0 - 1))) ∧
      (S < g (x (0 - 1)) →
        ∃ p : ℝ → Fin m → ℝ, ∃ T : ℝ, 0 < T ∧
          (∀ t, HasDerivAt p (G (fun _ => a) (p t)) t) ∧
          (∀ t, p (t + T) = p t) ∧ (∀ t i, 0 < p t i) ∧ ∃ t, p t ≠ p 0)) ∧
    (S < n → ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
      ∀ x : Fin m → ℝ, (∀ i, 0 < x i) → G (fun _ => a) x = 0 →
        HasUnstableEigenvalue (J (G (fun _ => a)) x))

/-- **Poincaré–Bendixson theorem for monotone cyclic feedback systems, as a statement to
prove.**

Let $m \ge 1$, let $f_0, \dots, f_{m-1} : \mathbb{R}^2 \to \mathbb{R}$, and let $F$ be the
vector field on $\mathbb{R}^m$ with $F(z)_i = f_i(z_i, z_{i-1})$, indices read modulo $m$.
Let $O \subseteq \mathbb{R}^m$ be open and convex, and assume the following.

- $F$ is continuously differentiable on $O$.
- (Monotone feedback.) For each $i$, either at every $z \in O$ the partial derivative of
  $f_i$ in its second argument at $(z_i, z_{i-1})$ exists and is positive, or at every
  $z \in O$ it exists and is negative.
- $x : \mathbb{R} \to \mathbb{R}^m$ satisfies $x'(t) = F(x(t))$ for every $t > 0$, and there
  is a compact set $K \subseteq O$ with $x(t) \in K$ for every $t > 0$.

Let $\omega(x)$ be the set of points $y$ such that for every neighborhood $U$ of $y$ and every
real $t_0$ there is $t \ge t_0$ with $x(t) \in U$. Call $y : \mathbb{R} \to \mathbb{R}^m$ an
entire solution when $y'(t) = F(y(t))$ for every real $t$; a point $z$ is a forward (backward)
limit point of $y$ when for every neighborhood $U$ of $z$ and every real $t_0$ there is
$t \ge t_0$ ($t \le t_0$) with $y(t) \in U$. The statement to prove is that at least one of the
following holds.

1. $\omega(x)$ is the range of a nonconstant entire solution $p$ with a period $T > 0$, that
   is, $p(t + T) = p(t)$ for every real $t$.
2. For every entire solution $y$ with $y(t) \in \omega(x)$ for every real $t$, every forward
   or backward limit point $z$ of $y$ satisfies $F(z) = 0$.

Source: J. Mallet-Paret and H. L. Smith, *The Poincaré–Bendixson theorem for monotone cyclic
feedback systems*, J. Dynam. Differential Equations 2 (1990), 367–421 (not read; unverified),
state a Poincaré–Bendixson theorem for monotone cyclic feedback systems: as restated in T.
Gedeon, *Additive neural networks and periodic patterns*, manuscript dated 8 April 1998,
Theorem 4.1, the $\omega$-limit set of a bounded solution is an equilibrium, a periodic orbit,
or a set of equilibria together with orbits connecting them. The statement above is this file's
formulation of that claim, on an open convex set $O$ and with alternative 2 for the first and
third cases. -/
theorem_wanted mallet_paret_smith_poincare_bendixson {m : ℕ} [NeZero m]
    (f : Fin m → ℝ → ℝ → ℝ) (O : Set (Fin m → ℝ)) (hO : IsOpen O) (hOc : Convex ℝ O)
    (hmono : ∀ i, (∀ x ∈ O, 0 < deriv (fun s => f i (x i) s) (x (i - 1))) ∨
      ∀ x ∈ O, deriv (fun s => f i (x i) s) (x (i - 1)) < 0)
    (x : ℝ → Fin m → ℝ) (K : Set (Fin m → ℝ)) (hK : IsCompact K) (hKO : K ⊆ O)
    (hxK : ∀ t, 0 < t → x t ∈ K) :
    let F : (Fin m → ℝ) → Fin m → ℝ := fun z i => f i (z i) (z (i - 1))
    ContDiffOn ℝ 1 F O →
    (∀ t, 0 < t → HasDerivAt x (F (x t)) t) →
    (∃ p : ℝ → Fin m → ℝ, ∃ T : ℝ, 0 < T ∧
        (∀ t, HasDerivAt p (F (p t)) t) ∧ (∀ t, p (t + T) = p t) ∧
        (∃ t, p t ≠ p 0) ∧ {y | MapClusterPt y atTop x} = Set.range p) ∨
      ∀ y : ℝ → Fin m → ℝ, (∀ t, HasDerivAt y (F (y t)) t) →
        (∀ t, MapClusterPt (y t) atTop x) →
        ∀ z, (MapClusterPt z atTop y ∨ MapClusterPt z atBot y) → F z = 0

/-! ## Lestas–Vinnicombe–Paulsson fluctuation bound -/

/-- **Counting path.**

A function $N : \mathbb{R} \to \mathbb{Z}$ is a counting path when $N(0) = 0$, $N$ is
nondecreasing, and for every real $t$ there is $\varepsilon > 0$ with $N(s) = N(t)$ for every
$s \in [t, t + \varepsilon)$.

Source: the paths of a counting process. D. F. Anderson and T. G. Kurtz, *Continuous time Markov
chain models for chemical reaction networks*, in Design and Analysis of Biomolecular Circuits,
Springer, 2011, Chapter 1, Section 1, the paragraph after equation (1.2), numbered as in the
authors' version (the number of reaction events by time $t$ is $0$ at time $0$ and constant
except for jumps of $+1$); E. Dettweiler, *Poisson approximation for point processes*, Dresdner
Schriften zur Versicherungsmathematik 5/2007, TU Dresden, 2007, Section 1 (the counting process
of a point process counts the points at or before $t$). Here paths are indexed by all real $t$,
and the unit size of the jumps is imposed in the signaling-feedback system below, on the sum of
the three counts. -/
def IsCountingPath (N : ℝ → ℤ) : Prop :=
  N 0 = 0 ∧ Monotone N ∧ ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ico t (t + ε), N s = N t

/-- **Intensity of a counting process.**

Let $(\Omega, P)$ be a measure space with a filtration $(\mathcal F_t)_{t \in \mathbb{R}}$ of
its $\sigma$-algebra, and let $N(t, \omega) \in \mathbb{Z}$ and $\lambda(t, \omega) \in
\mathbb{R}$ for $t \in \mathbb{R}$ and $\omega \in \Omega$. Then $N$ has intensity $\lambda$
with respect to the filtration when all of the following hold:

- $\lambda(t, \cdot)$ is $\mathcal F_t$-measurable for every $t$, and
  $\omega \mapsto N(t, \omega) - N(s, \omega)$ is $\mathcal F_t$-measurable for all $s \le t$;
- $\lambda$ is jointly measurable in $(t, \omega)$ and nonnegative;
- for all $s \le t$, the functions $\omega \mapsto N(t, \omega) - N(s, \omega)$ and
  $\omega \mapsto \int_s^t \lambda(r, \omega) \, dr$ are $P$-integrable, and
  $$\int_A (N(t, \omega) - N(s, \omega)) \, P(d\omega) =
    \int_A \int_s^t \lambda(r, \omega) \, dr \, P(d\omega)$$
  for every $\mathcal F_s$-measurable set $A$.

Here an integral over $[s, t]$ of a function that is not integrable there is read as $0$.

Source: the intensity of a counting process with respect to a filtration. E. Dettweiler,
*Poisson approximation for point processes*, Dresdner Schriften zur Versicherungsmathematik
5/2007, TU Dresden, 2007, Section 1, the definition after (1): a nonnegative adapted rate with
finite integrals is the intensity of a nonexplosive counting process when the count minus the
integrated rate is a martingale for the filtration; the equality of integrals over every
$\mathcal F_s$-measurable set required here is that martingale property written out. D. F.
Anderson and T. G. Kurtz, *Continuous time Markov chain models for chemical reaction
networks*, in Design and Analysis of Biomolecular Circuits, Springer, 2011, Chapter 1,
equation (1.1), numbered as in the authors' version, describe the same rate through the
conditional probability of an event in a short interval. The measurability and integrability
clauses, the time axis $\mathbb{R}$ and the reading of a nonintegrable integral as $0$ are
chosen here. Measurability is asked of the increments and not of $N(t, \cdot)$, because for a
path that vanishes at $0$ and a time $t < 0$ the value of $N$ at $t$ counts events after $t$. -/
def HasIntensity {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (N : ℝ → Ω → ℤ) (lam : ℝ → Ω → ℝ) : Prop :=
  (∀ s t, s ≤ t → Measurable[ℱ t] (fun ω => N t ω - N s ω)) ∧ (∀ t, Measurable[ℱ t] (lam t)) ∧
    Measurable (Function.uncurry lam) ∧ (∀ t ω, 0 ≤ lam t ω) ∧
    ∀ s t, s ≤ t →
      Integrable (fun ω => ((N t ω - N s ω : ℤ) : ℝ)) P ∧
      Integrable (fun ω => ∫ r in s..t, lam r ω) P ∧
      ∀ A, MeasurableSet[ℱ s] A →
        ∫ ω in A, ((N t ω - N s ω : ℤ) : ℝ) ∂P = ∫ ω in A, (∫ r in s..t, lam r ω) ∂P

/-- **Signaling-feedback system.**

Let $(\Omega, P)$ be a measure space with a filtration $(\mathcal F_t)_{t \in \mathbb{R}}$,
let $\tau_1$ and $\alpha$ be real numbers, and for $t \in \mathbb{R}$ and $\omega \in \Omega$
let $x_1(t, \omega) \in \mathbb{N}$, let $B_1(t, \omega), D_1(t, \omega), B_2(t, \omega) \in
\mathbb{Z}$, and let $u(t, \omega) \in \mathbb{R}$. These form a signaling-feedback system
when all of the following hold.

1. For every $\omega$, each of $B_1(\cdot, \omega)$, $D_1(\cdot, \omega)$ and
   $B_2(\cdot, \omega)$ is a counting path: it vanishes at $0$, is nondecreasing, and for
   every $t$ is constant on $[t, t + \varepsilon)$ for some $\varepsilon > 0$.
2. For every $\omega$ and $t$ there is $\varepsilon > 0$ such that the sum
   $\Sigma = B_1 + D_1 + B_2$ satisfies $\Sigma(t, \omega) \le \Sigma(s, \omega) + 1$ for every
   $s \in (t - \varepsilon, t)$.
3. For every $\omega$ and all real $s, t$,
   $x_1(t, \omega) - x_1(s, \omega) = (B_1(t, \omega) - B_1(s, \omega)) -
   (D_1(t, \omega) - D_1(s, \omega))$.
4. $x_1(t, \cdot)$ is $\mathcal F_t$-measurable for every $t$.
5. With respect to the filtration, $B_1$ has intensity $u$, $D_1$ has intensity
   $x_1 / \tau_1$, and $B_2$ has intensity $\alpha x_1$, where $N$ has intensity $\lambda$
   when $\lambda(t, \cdot)$ is $\mathcal F_t$-measurable for every $t$, $\lambda$ is jointly
   measurable and nonnegative, and for all $s \le t$ the increment
   $N(t, \cdot) - N(s, \cdot)$ is $\mathcal F_t$-measurable and this increment and
   $\int_s^t \lambda(r, \cdot) \, dr$ are $P$-integrable with equal integrals over every
   $\mathcal F_s$-measurable set (an integral over $[s, t]$ of a function that is not
   integrable there is read as $0$).
6. For every $t$, $u(t, \cdot)$ is measurable with respect to the $\sigma$-algebra generated
   by the increments $B_2(t, \cdot) - B_2(s, \cdot)$ with $s \le t$.

Source: the reaction scheme of I. Lestas, G. Vinnicombe and J. Paulsson, *Fundamental limits on
the suppression of molecular fluctuations*, Nature 467 (2010), 174–178, read in the journal's
typeset version and in the authors' manuscript (PubMed Central PMC2996232), equation (1): $X_1$
is born at a rate $u$ set by the whole past of $X_2$ and dies at rate $x_1 / \tau_1$, and $X_2$
is born at rate $f(x_1)$, here $f(x_1) = \alpha x_1$ as in their equation (2); the rates are
probabilistic reaction intensities. The encoding by counting paths and intensities uses the
two definitions above; the unit-jump condition of item 2 and the measurability conventions are
chosen here. -/
def IsSignalingFeedbackSystem {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℝ mΩ) (τ₁ α : ℝ) (x₁ : ℝ → Ω → ℕ) (B₁ D₁ B₂ : ℝ → Ω → ℤ)
    (u : ℝ → Ω → ℝ) : Prop :=
  (∀ ω, IsCountingPath (fun t => B₁ t ω) ∧ IsCountingPath (fun t => D₁ t ω) ∧
      IsCountingPath (fun t => B₂ t ω)) ∧
    (∀ ω t, ∃ ε > 0, ∀ s ∈ Set.Ioo (t - ε) t,
      B₁ t ω + D₁ t ω + B₂ t ω ≤ B₁ s ω + D₁ s ω + B₂ s ω + 1) ∧
    (∀ ω s t, (x₁ t ω : ℤ) - (x₁ s ω : ℤ) = (B₁ t ω - B₁ s ω) - (D₁ t ω - D₁ s ω)) ∧
    (∀ t, Measurable[ℱ t] (x₁ t)) ∧
    HasIntensity P ℱ B₁ u ∧
    HasIntensity P ℱ D₁ (fun t ω => (x₁ t ω : ℝ) / τ₁) ∧
    HasIntensity P ℱ B₂ (fun t ω => α * (x₁ t ω : ℝ)) ∧
    ∀ t, Measurable[⨆ s ≤ t, MeasurableSpace.comap (fun ω => B₂ t ω - B₂ s ω)
      (inferInstance : MeasurableSpace ℤ)] (u t)

/-- **Lestas–Vinnicombe–Paulsson bound for the exact jump process, as a statement to prove.**

Let $(\Omega, P)$ be a probability space with a filtration $(\mathcal F_t)_{t \in \mathbb{R}}$,
let $\tau_1 > 0$ and $\alpha \ge 0$, and for $t \in \mathbb{R}$ let $x_1(t) \in \mathbb{N}$,
$B_1(t), D_1(t), B_2(t) \in \mathbb{Z}$ and $u(t) \in \mathbb{R}$ be random variables with the
following properties.

1. For every $\omega$, each of the paths of $B_1$, $D_1$ and $B_2$ vanishes at $0$, is
   nondecreasing, and for every $t$ is constant on $[t, t + \varepsilon)$ for some
   $\varepsilon > 0$; and for every $t$ there is $\varepsilon > 0$ such that
   $\Sigma = B_1 + D_1 + B_2$ satisfies $\Sigma(t) \le \Sigma(s) + 1$ for every
   $s \in (t - \varepsilon, t)$.
2. For all real $s, t$, $x_1(t) - x_1(s) = (B_1(t) - B_1(s)) - (D_1(t) - D_1(s))$, and
   $x_1(t)$ is $\mathcal F_t$-measurable for every $t$.
3. $B_1$, $D_1$ and $B_2$ have intensities $u$, $x_1 / \tau_1$ and $\alpha x_1$ with respect
   to the filtration. Here $N$ has intensity $\lambda$ when $\lambda(t)$ is
   $\mathcal F_t$-measurable for every $t$, $\lambda$ is jointly measurable in time and
   $\omega$ and nonnegative, and for all $s \le t$ the increment $N(t) - N(s)$ is
   $\mathcal F_t$-measurable and this increment and $\int_s^t \lambda(r) \, dr$ are integrable
   and have equal expectations on every $\mathcal F_s$-measurable event; an integral over
   $[s, t]$ of a function that is not integrable there is read as $0$.
4. For every $t$, $u(t)$ is measurable with respect to the $\sigma$-algebra generated by the
   increments $B_2(t) - B_2(s)$ with $s \le t$.
5. (Stationarity.) For every real $h$, the process
   $t \mapsto (x_1(t + h), B_2(t + h) - B_2(h), u(t + h))$ has the same law as the process
   $t \mapsto (x_1(t), B_2(t), u(t))$, as random elements of the space of paths with the
   product $\sigma$-algebra.
6. $\mathbb{E}[x_1(0)^2] < \infty$, and the mean $\langle x_1 \rangle = \mathbb{E}[x_1(0)]$ is
   positive.

The statement to prove, posed here as an open question, is the inequality
$$\frac{2}{\langle x_1 \rangle \left(1 + \sqrt{1 + 4 \alpha \tau_1}\right)} \le
  \frac{\operatorname{Var}(x_1(0))}{\langle x_1 \rangle^2}.$$

Source: I. Lestas, G. Vinnicombe and J. Paulsson, *Fundamental limits on the suppression of
molecular fluctuations*, Nature 467 (2010), 174–178, read in the journal's typeset version and in
the authors' manuscript (PubMed Central PMC2996232): reaction scheme (1) and, for a signal born
at rate $\alpha x_1$, the lower bound of equation (2) on the squared relative standard deviation
of $X_1$, in terms of $N_1 = \langle x_1 \rangle$ and $N_2 = \alpha \langle x_1 \rangle \tau_1$,
so that $4 N_2 / N_1 = 4 \alpha \tau_1$. In the first section of the paper and in Box 1 they say
that they derive their bounds with the dynamics of $X_1$ modeled by a continuous stochastic
differential equation, keeping the signaling and control events discrete. The inequality above
is the same bound for the exact jump process of scheme (1). Status: Lestas, Vinnicombe and
Paulsson (2010) derive the bound only for that approximation, and on that basis this exact form
is posed as an open question. -/
theorem_wanted lestas_vinnicombe_paulsson_bound_jump_process {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ mΩ) (τ₁ α : ℝ) (hτ₁ : 0 < τ₁)
    (_hα : 0 ≤ α) (x₁ : ℝ → Ω → ℕ) (B₁ D₁ B₂ : ℝ → Ω → ℤ) (u : ℝ → Ω → ℝ)
    (hsys : IsSignalingFeedbackSystem P ℱ τ₁ α x₁ B₁ D₁ B₂ u)
    (hstat : ∀ h : ℝ, P.map (fun ω t => (x₁ (t + h) ω, B₂ (t + h) ω - B₂ h ω, u (t + h) ω)) =
      P.map (fun ω t => (x₁ t ω, B₂ t ω, u t ω)))
    (hsq : Integrable (fun ω => (x₁ 0 ω : ℝ) ^ 2) P)
    (_hmean : 0 < ∫ ω, (x₁ 0 ω : ℝ) ∂P) :
    2 / ((∫ ω, (x₁ 0 ω : ℝ) ∂P) * (1 + Real.sqrt (1 + 4 * α * τ₁))) ≤
      variance (fun ω => (x₁ 0 ω : ℝ)) P / (∫ ω, (x₁ 0 ω : ℝ) ∂P) ^ 2

/-! ## Paulsson's fluctuation–dissipation decomposition -/

/-- **Paulsson's fluctuation–dissipation theorem for two species, as a statement to prove.**

Let $\tau_1, \tau_2, x_1, x_2, H_{11}, H_{22} > 0$, and let $H_{12}, H_{21}$ be real numbers
with $H_{12} H_{21} < H_{11} H_{22}$. Put
$$M = \begin{pmatrix} -H_{11} / \tau_1 & -H_{12} / \tau_1 \\
  -H_{21} / \tau_2 & -H_{22} / \tau_2 \end{pmatrix}, \qquad
  D = \begin{pmatrix} 2 / (\tau_1 x_1) & 0 \\ 0 & 2 / (\tau_2 x_2) \end{pmatrix},$$
$$\eta^*_{12} = -\frac{H_{21} H_{22} \tau_1 / x_1 + H_{11} H_{12} \tau_2 / x_2}
  {(H_{11} \tau_2 + H_{22} \tau_1)(H_{11} H_{22} - H_{12} H_{21})}.$$
The statement to prove is that the following three statements hold, where $\eta_{ij}$ are the
entries of a real $2 \times 2$ matrix $\eta$ and $\eta^{\mathsf T}$ is its transpose.

1. There is exactly one real $2 \times 2$ matrix $\eta$ with
   $M \eta + \eta M^{\mathsf T} + D = 0$.
2. Every such $\eta$ has $\eta_{12} = \eta_{21} = \eta^*_{12}$,
   $\eta_{11} = (1 / x_1 - H_{12} \eta^*_{12}) / H_{11}$ and
   $\eta_{22} = (1 / x_2 - H_{21} \eta^*_{12}) / H_{22}$.
3. If $H_{12} = 0$, every such $\eta$ has $\eta_{11} = 1 / (x_1 H_{11})$ and
   $$\eta_{22} = \frac{1}{x_2 H_{22}} + \eta_{11} \left(\frac{H_{21}}{H_{22}}\right)^2
     \frac{\tau_1}{\tau_1 + \tau_2 H_{11} / H_{22}}.$$

Source: J. Paulsson, *Summing up the noise in gene networks*, Nature 427 (2004), 415–418, read
in the journal's typeset version and in the author's manuscript with its Supplementary
Information. Equation (1), p. 415, gives the stationary normalized variance of $X_2$ for two
species with mean numbers $\langle n_i \rangle$, lifetimes $\tau_i$ and logarithmic gains
$H_{ij}$, when $X_1$ affects the rates of $X_2$ but not conversely: an intrinsic term
$1 / (\langle n_2 \rangle H_{22})$ plus the normalized variance of $X_1$, there
$1 / (\langle n_1 \rangle H_{11})$, times the squared susceptibility $(H_{21} / H_{22})^2$ and a
time-averaging factor in $H_{11} / \tau_1$ and $H_{22} / \tau_2$; that is item 3. The
manuscript's Supplementary Information, Theory, Eqs. (S1)–(S6), obtains equation (1) from the
linear-noise approximation: the normalized covariance matrix $V$ solves
$M V + (M V)^{\mathsf T} + D = 0$, with $M$ the matrix of gains over lifetimes and $D$ diagonal
with entries $2 / (\tau_i \langle n_i \rangle)$. In that work $\eta$ is this matrix of
normalized covariances of linearized stationary fluctuations; that modeling step is not part of
the statement. The credits do not cover items 1 and 2 when $H_{12} \ne 0$. -/
theorem_wanted paulsson_fluctuation_dissipation_two_species
    (τ₁ τ₂ x₁ x₂ H₁₁ H₁₂ H₂₁ H₂₂ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (_hx₁ : 0 < x₁)
    (_hx₂ : 0 < x₂) (hH₁₁ : 0 < H₁₁) (hH₂₂ : 0 < H₂₂) (hdet : H₁₂ * H₂₁ < H₁₁ * H₂₂) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-H₁₁ / τ₁, -H₁₂ / τ₁; -H₂₁ / τ₂, -H₂₂ / τ₂]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![2 / (τ₁ * x₁), 0; 0, 2 / (τ₂ * x₂)]
    let η₁₂ : ℝ := -(H₂₁ * H₂₂ * τ₁ / x₁ + H₁₁ * H₁₂ * τ₂ / x₂) /
      ((H₁₁ * τ₂ + H₂₂ * τ₁) * (H₁₁ * H₂₂ - H₁₂ * H₂₁))
    (∃! η : Matrix (Fin 2) (Fin 2) ℝ, M * η + η * M.transpose + D = 0) ∧
    ∀ η : Matrix (Fin 2) (Fin 2) ℝ, M * η + η * M.transpose + D = 0 →
      η 0 1 = η₁₂ ∧ η 1 0 = η₁₂ ∧ η 0 0 = (1 / x₁ - H₁₂ * η₁₂) / H₁₁ ∧
      η 1 1 = (1 / x₂ - H₂₁ * η₁₂) / H₂₂ ∧
      (H₁₂ = 0 → η 0 0 = 1 / (x₁ * H₁₁) ∧
        η 1 1 = 1 / (x₂ * H₂₂) + η 0 0 * (H₂₁ / H₂₂) ^ 2 * (τ₁ / (τ₁ + τ₂ * H₁₁ / H₂₂)))

/-- **Stationary distribution of two-stage gene expression.**

Let $k_r, k_p, \tau_1, \tau_2$ be real numbers. A function $q : \mathbb{N} \times \mathbb{N}
\to \mathbb{R}$ is a stationary distribution of the two-stage master equation when $q \ge 0$,
the series $\sum_{(r, p)} q(r, p)$ converges to $1$, and for all $r, p \in \mathbb{N}$
$$\Bigl(k_r + \frac{r}{\tau_1} + k_p r + \frac{p}{\tau_2}\Bigr) q(r, p) =
  [r > 0] \, k_r \, q(r - 1, p) + \frac{r + 1}{\tau_1} q(r + 1, p)
  + [p > 0] \, k_p r \, q(r, p - 1) + \frac{p + 1}{\tau_2} q(r, p + 1),$$
where $[\cdot]$ is $1$ if the condition holds and $0$ otherwise. This is global balance for
transcription $r \to r + 1$ at rate $k_r$, mRNA decay $r \to r - 1$ at rate $r / \tau_1$,
translation $p \to p + 1$ at rate $k_p r$ and protein decay $p \to p - 1$ at rate
$p / \tau_2$.

Source: the stationary distribution of the master equation of the two-stage model. J. Paulsson,
*Summing up the noise in gene networks*, Nature 427 (2004), 415–418, read in the journal's
typeset version: p. 415 (a birth-and-death Markov process of two species, with events
$n_i \to n_i \pm 1$) and p. 417 (the rates $k_1$, $n_1 / \tau_1$, $k_2 n_1$ and $n_2 / \tau_2$ of
transcription, mRNA decay, translation and protein decay); the master equation of that process,
a gain term from each neighboring state and a loss term, is equation (B1) in Box 1 of the
author's manuscript of the paper. M. Thattai and A. van Oudenaarden, *Intrinsic noise in gene
regulatory networks*, Proc. Natl. Acad. Sci. USA 98 (2001), 8614–8619, read in the PubMed
Central copy PMC37484, Fig. 1a, for the same four reactions, with $\gamma_R = 1 / \tau_1$ and
$\gamma_P = 1 / \tau_2$. A stationary distribution is a probability distribution at which the
time derivative in that master equation vanishes, which is the balance equation above; the
summability conditions are chosen here. -/
def IsTwoStageStationary (kr kp τ₁ τ₂ : ℝ) (q : ℕ × ℕ → ℝ) : Prop :=
  (∀ s, 0 ≤ q s) ∧ HasSum q 1 ∧ ∀ r p : ℕ,
    (kr + (r : ℝ) / τ₁ + kp * r + (p : ℝ) / τ₂) * q (r, p) =
      (if 0 < r then kr * q (r - 1, p) else 0) + ((r : ℝ) + 1) / τ₁ * q (r + 1, p) +
        (if 0 < p then kp * r * q (r, p - 1) else 0) + ((p : ℝ) + 1) / τ₂ * q (r, p + 1)

/-- **Exact noise decomposition for two-stage gene expression, as a statement to prove.**

Let $k_r, k_p, \tau_1, \tau_2 > 0$, and put $x_1 = k_r \tau_1$ and
$x_2 = k_r k_p \tau_1 \tau_2$. Call $q : \mathbb{N} \times \mathbb{N} \to \mathbb{R}$ a
stationary distribution when $q \ge 0$, $\sum_{(r, p)} q(r, p) = 1$, and for all
$r, p \in \mathbb{N}$
$$\Bigl(k_r + \frac{r}{\tau_1} + k_p r + \frac{p}{\tau_2}\Bigr) q(r, p) =
  [r > 0] \, k_r \, q(r - 1, p) + \frac{r + 1}{\tau_1} q(r + 1, p)
  + [p > 0] \, k_p r \, q(r, p - 1) + \frac{p + 1}{\tau_2} q(r, p + 1),$$
where $[\cdot]$ is $1$ if the condition holds and $0$ otherwise. The statement to prove is that
the following two statements hold.

1. There is exactly one stationary distribution.
2. Every stationary distribution $q$ satisfies the four identities
   $\sum_{(r, p)} q(r, p) \, r = x_1$, $\sum_{(r, p)} q(r, p) \, p = x_2$,
   $\sum_{(r, p)} q(r, p) (r - x_1)^2 = x_1$ and
   $\sum_{(r, p)} q(r, p) (p - x_2)^2 = x_2^2 (1 / x_2 + (1 / x_1) \, \tau_1 / (\tau_1 + \tau_2))$,
   each series converging to the stated value.

Source: M. Thattai and A. van Oudenaarden, *Intrinsic noise in gene regulatory networks*, Proc.
Natl. Acad. Sci. USA 98 (2001), 8614–8619, read in the PubMed Central copy PMC37484: Fig. 1a
(transcription at rate $k_R$, translation at rate $k_P$ per mRNA, decay at rates $\gamma_R$ and
$\gamma_P$, all reactions Poisson), Results, subsection on a single gene (at steady state the
mRNA number is Poisson with mean $k_R / \gamma_R$), and the Appendix on the master equation
(the stationary means and variances of such linear networks solve linear equations obtained
from the master equation by differentiating its generating function, Eqs. A1–A3). Their Eq. 1
for the protein Fano factor is displayed as an image in that copy (formula not read;
unverified). J. Paulsson, *Summing up the noise in gene networks*, Nature 427 (2004), 415–418,
read in the journal's typeset version, p. 417, paragraph on transcription and translation noise
in Bacillus subtilis: for this model (rates $k_1$, $n_1 / \tau_1$, $k_2 n_1$ and
$n_2 / \tau_2$) his equation (1) applies with $H_{11} = H_{22} = -H_{21} = 1$, the mean protein
number is $\langle n_1 \rangle k_2 \tau_2$, and with those gains equation (1) gives the fourth
identity, with $\gamma_R = 1 / \tau_1$ and $\gamma_P = 1 / \tau_2$. The credits do not cover
item 1. -/
theorem_wanted two_stage_gene_expression_noise (kr kp τ₁ τ₂ : ℝ) (hkr : 0 < kr) (hkp : 0 < kp)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    (∃! q : ℕ × ℕ → ℝ, IsTwoStageStationary kr kp τ₁ τ₂ q) ∧
    ∀ q : ℕ × ℕ → ℝ, IsTwoStageStationary kr kp τ₁ τ₂ q →
      let x₁ := kr * τ₁
      let x₂ := kr * kp * τ₁ * τ₂
      HasSum (fun s => q s * (s.1 : ℝ)) x₁ ∧ HasSum (fun s => q s * (s.2 : ℝ)) x₂ ∧
      HasSum (fun s => q s * ((s.1 : ℝ) - x₁) ^ 2) x₁ ∧
      HasSum (fun s => q s * ((s.2 : ℝ) - x₂) ^ 2)
        (x₂ ^ 2 * (1 / x₂ + 1 / x₁ * (τ₁ / (τ₁ + τ₂))))

/-! ## Berg–Purcell and Bialek–Setayeshgar chemoreception limits -/

/-- **Berg–Purcell limit for a perfectly monitoring sphere, as a statement to prove.**

Let $D, a, c > 0$, let $B \subseteq \mathbb{R}^3$ be the open ball of radius $a$ about the
origin, with Lebesgue measure, and for $s > 0$ let
$h_s(z) = (4 \pi s)^{-3/2} e^{-|z|^2 / (4 s)}$ be the Gaussian density on $\mathbb{R}^3$ with
covariance $2 s I$. For $t > 0$ put
$$C(t) = c \int_B \int_B h_{D t}(x - y) \, dy \, dx,$$
and for $T > 0$ put
$$V(T) = \frac{1}{T^2} \int_0^T \int_0^T C(|t - s|) \, ds \, dt,$$
which does not depend on the value at lag $0$. Let $\langle N \rangle = c \cdot \frac{4}{3}
\pi a^3$. The statement to prove is that the following two statements hold.

1. $C(t) \to \langle N \rangle$ as $t \to 0^+$.
2. $T \, V(T) / \langle N \rangle^2 \to 3 / (5 \pi D a c)$ as $T \to \infty$.

Source: H. C. Berg and E. M. Purcell, *Physics of chemoreception*, Biophys. J. 20 (1977),
193–219, read in a journal-typeset copy: section on measuring concentration, subsection on the
perfect instrument, Eqs. (31)–(41), and Appendix C, Eqs. (C1)–(C6). The instrument counts the
molecules inside a sphere of radius $a$; the variance of the time average of the count over a
time $T$ is the double integral of its autocorrelation (Eq. (34)); the autocorrelation minus
$\langle N \rangle^2$ is $\langle N \rangle u(t)$, where $u(t)$ is the fraction of molecules
spread uniformly in the sphere at time $0$ that is inside it at time $t$, written in Appendix C
as a double integral of the Gaussian kernel over the ball (Eqs. (C1)–(C2)), so that it is
$C(t)$ and $u(0) = 1$; the integral of $u$ over $(0, \infty)$ is $2 a^2 / (5 D)$ (Eq. (C6));
and for long $T$ the variance is $4 a^2 \langle N \rangle / (5 D T)$, a relative error
$(5 \pi T D a c / 3)^{-1/2}$ (Eqs. (39)–(41)). In their model the molecules form a stationary
field of density $c$ of independent Brownian particles with diffusion coefficient $D$; that
modeling step is not part of the statement. -/
theorem_wanted berg_purcell_monitoring_sphere_limit (D a c : ℝ) (hD : 0 < D) (ha : 0 < a)
    (_hc : 0 < c) :
    let C : ℝ → ℝ := fun t => c * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) a,
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) a,
        MathlibExt.Analysis.PDE.HeatKernel.heatKernel (EuclideanSpace ℝ (Fin 3)) (D * t) (x - y)
    let V : ℝ → ℝ := fun T => (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, C |t - s|) / T ^ 2
    Tendsto C (𝓝[>] 0) (𝓝 (c * (4 / 3 * Real.pi * a ^ 3))) ∧
    Tendsto (fun T : ℝ => T * V T / (c * (4 / 3 * Real.pi * a ^ 3)) ^ 2) atTop
      (𝓝 (3 / (5 * Real.pi * D * a * c)))

/-- **Binding noise of a single receptor, as a statement to prove.**

Let $k_+, k_-, c > 0$. For $s$ real let $\nu(s) = k_+ s / (k_+ s + k_-)$, and put
$\bar n = \nu(c)$. Let
$$Q = \begin{pmatrix} -k_+ c & k_+ c \\ k_- & -k_- \end{pmatrix},$$
let $P_{22}(t)$ be the entry in the second row and second column of the matrix exponential
$e^{t Q}$, and for $t \ge 0$ and $T > 0$ put
$$R(t) = \bar n \, (P_{22}(t) - \bar n), \qquad
  V(T) = \frac{1}{T^2} \int_0^T \int_0^T R(|t - s|) \, ds \, dt.$$
The statement to prove is that the following two statements hold.

1. $\nu$ is differentiable at $c$ with derivative $\bar n (1 - \bar n) / c$.
2. $T \, V(T) / (\bar n (1 - \bar n))^2 \to 2 / (k_+ c (1 - \bar n))$ as $T \to \infty$.

Source: H. C. Berg and E. M. Purcell, *Physics of chemoreception*, Biophys. J. 20 (1977),
193–219, read in a journal-typeset copy, subsection on a single receptor, Eqs. (42)–(53): mean
occupancy $c / (c + c_{1/2})$ (Eq. (42)); binding at rate $4 D s c$ when vacant and release at
rate $1 / \tau_b$ (Eqs. (43)–(44)); occupancy correlation
$\bar p^2 + \bar p (1 - \bar p) e^{-|t| / ((1 - \bar p) \tau_b)}$ (Eq. (49)); variance of the
occupancy averaged over a long time $T$ equal to $2 \bar p (1 - \bar p)^2 \tau_b / T$
(Eq. (50)); relative error in $c$ with square $2 \tau_b / (T \bar p)$ (Eq. (51)), which equals
$2 / \nu$ for the number $\nu = 4 D s c (1 - \bar p) T$ of new bindings (Eqs. (52)–(53)). With
$k_+ = 4 D s$ and $k_- = 1 / \tau_b$ these give statement 2, and statement 1 is the error
propagation from occupancy to concentration. W. Bialek and S. Setayeshgar, *Physical limits to
biochemical signaling*, Proc. Natl. Acad. Sci. USA 102 (2005), 10040–10045, read in the PubMed
Central copy PMC1177398, Theory, subsection on binding to a single receptor, give the variance
$\bar n (1 - \bar n)$ and the correlation time $1 / (k_+ c + k_-)$ (Eqs. 15–16), and their limit
for a diffusing ligand adds a diffusion term (Eqs. 26–33), which is not part of this
statement. In these models $Q$ is the generator of a receptor that is unbound (first state) or
bound (second state); that modeling step is not part of the statement. -/
theorem_wanted bialek_setayeshgar_receptor_binding_noise (kplus kminus c : ℝ) (hkplus : 0 < kplus)
    (hkminus : 0 < kminus) (hc : 0 < c) :
    let occ : ℝ → ℝ := fun s => kplus * s / (kplus * s + kminus)
    let nbar := occ c
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![-(kplus * c), kplus * c; kminus, -kminus]
    let cov : ℝ → ℝ := fun t => nbar * (NormedSpace.exp (t • Q) 1 1 - nbar)
    let V : ℝ → ℝ := fun T => (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, cov |t - s|) / T ^ 2
    HasDerivAt occ (nbar * (1 - nbar) / c) c ∧
    Tendsto (fun T : ℝ => T * V T / (nbar * (1 - nbar)) ^ 2) atTop
      (𝓝 (2 / (kplus * c * (1 - nbar))))

/-! ## Barkai–Leibler robust exact adaptation -/

/-- **Robust exact adaptation in bacterial chemotaxis, as a statement to prove.**

Let $M \ge 0$ be an integer and let $0 < V_R < V_B$ and $K_B > 0$. For every real $L$ (the
ligand level) let $a(L) = (a_0(L), \dots, a_M(L))$ with every $a_k(L) \ge 0$ and
$a_0(L) = 0$, and let $w(L, x) = (w_0(L, x), \dots, w_{M-1}(L, x))$ for
$x \in \mathbb{R}^{M+1}$, with $\sum_{j < M} w_j(L, x) = 1$ whenever every $x_k \ge 0$ and
$\sum_{j < M} x_j > 0$. Call such an $x$ admissible. For $x \in \mathbb{R}^{M+1}$ let
$A_L(x) = \sum_{k = 0}^{M} a_k(L) x_k$, let
$$J_j(x) = V_R \, w_j(L, x) - \frac{V_B \, a_{j+1}(L) \, x_{j+1}}{K_B + A_L(x)}
  \qquad (0 \le j < M),$$
and let $\Phi_L(x) \in \mathbb{R}^{M+1}$ have coordinates
$\Phi_L(x)_k = J_{k-1}(x) - J_k(x)$, where $J_{-1} = J_M = 0$. The statement to prove is that
for every $L$ the following two statements hold.

1. Every admissible $x$ with $\Phi_L(x) = 0$ has $A_L(x) = K_B V_R / (V_B - V_R)$.
2. Let $x : \mathbb{R} \to \mathbb{R}^{M+1}$ have, at every $t \ge 0$, right derivative
   $x'(t) = \Phi_L(x(t))$ relative to $[0, \infty)$, and let $x(t)$ be admissible for every
   $t \ge 0$. Write $A(t) = A_L(x(t))$. Then, for every $t \ge 0$, the function
   $s \mapsto \sum_k k \, x_k(s)$ has derivative $V_R - V_B A(t) / (K_B + A(t))$ at $t$
   relative to $[0, \infty)$, and $\sum_k x_k(t) = \sum_k x_k(0)$; moreover
   $$\frac{1}{T} \int_0^T \frac{A(t)}{K_B + A(t)} \, dt \to \frac{V_R}{V_B}
     \quad (T \to \infty),$$
   and if $A(t)$ converges as $t \to \infty$, its limit is $K_B V_R / (V_B - V_R)$.

Source: N. Barkai and S. Leibler, *Robustness in simple biochemical networks*, Nature 387
(1997), 913–917, read in a journal-typeset copy: Box 1, p. 914 (receptor complexes at several
methylation levels, each active with a probability set by its level and the ligand, CheB
demethylating only active complexes), and Eq. (1), p. 916, for the module of Fig. 1b: when only
modified enzymes are active, the modifying enzyme works at saturation and the reverse enzyme
acts only on active enzymes, the modified concentration changes at rate
$V_R - V_B A / (K_B + A)$, so that the steady-state activity $K_B V_R / (V_B - V_R)$ does not
depend on the ligand level. T.-M. Yi, Y. Huang, M. I. Simon and J. Doyle, *Robust perfect
adaptation in bacterial chemotaxis through integral feedback control*, Proc. Natl. Acad. Sci.
USA 97 (2000), 4649–4653, read in the PubMed Central copy PMC18287, Results, Eq. 1: an
integral-control equation for the Barkai–Leibler model whose steady-state activity reduces to
$K_B V_R / (V_B - V_R)$ when CheR works at saturation. Item 1 and the rate of the total
methylation in item 2 are Eq. (1) of Barkai and Leibler for several methylation levels; the
credits do not cover the conservation of the total, the time average and the limit in item 2.
In their model $x_k$ is the concentration of receptor complexes at methylation level $k$ and
$a_k(L)$ their active fraction; that modeling step is not part of the statement. -/
theorem_wanted barkai_leibler_robust_perfect_adaptation (M : ℕ) (VR VB KB : ℝ) (_hVR : 0 < VR)
    (hVRB : VR < VB) (hKB : 0 < KB) (a : ℝ → Fin (M + 1) → ℝ) (ha₀ : ∀ L, a L 0 = 0)
    (ha : ∀ L m, 0 ≤ a L m) (w : ℝ → (Fin (M + 1) → ℝ) → Fin M → ℝ)
    (hw : ∀ L (x : Fin (M + 1) → ℝ), (∀ m, 0 ≤ x m) → 0 < ∑ j : Fin M, x j.castSucc →
      ∑ j, w L x j = 1) :
    let act : (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ) → ℝ := fun b z => ∑ k, b k * z k
    let flux : (Fin M → ℝ) → (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ) → Fin M → ℝ :=
      fun v b z j => VR * v j - VB * b j.succ * z j.succ / (KB + act b z)
    let Φ : (Fin M → ℝ) → (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ) → Fin (M + 1) → ℝ :=
      fun v b z k => ∑ j : Fin M, ((if j.succ = k then flux v b z j else 0) -
        (if j.castSucc = k then flux v b z j else 0))
    ∀ L : ℝ,
      (∀ x : Fin (M + 1) → ℝ, (∀ m, 0 ≤ x m) → 0 < ∑ j : Fin M, x j.castSucc →
        Φ (w L x) (a L) x = 0 →
        act (a L) x = KB * VR / (VB - VR)) ∧
      ∀ x : ℝ → Fin (M + 1) → ℝ,
        (∀ t, 0 ≤ t → HasDerivWithinAt x
          (Φ (w L (x t)) (a L) (x t)) (Set.Ici 0) t) →
        (∀ t, 0 ≤ t → (∀ m, 0 ≤ x t m) ∧ 0 < ∑ j : Fin M, x t j.castSucc) →
        (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => ∑ m : Fin (M + 1), (m.1 : ℝ) * x s m)
          (VR - VB * act (a L) (x t) / (KB + act (a L) (x t)))
          (Set.Ici 0) t) ∧
        (∀ t, 0 ≤ t → ∑ m, x t m = ∑ m, x 0 m) ∧
        Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, act (a L) (x t) /
            (KB + act (a L) (x t))) / T) atTop (𝓝 (VR / VB)) ∧
        ∀ Ainf : ℝ, Tendsto (fun t => act (a L) (x t)) atTop (𝓝 Ainf) →
          Ainf = KB * VR / (VB - VR)

/-! ## Kauffman and Derrida–Pomeau random Boolean networks -/

/-- **Exact one-step annealed mismatch probability, as a statement to prove.**

Let $N, K \ge 0$ be integers, let $p$ be any real number, and let $x, y \in \{0, 1\}^N$ be two
configurations of $N$ genes. A gene draws an input map $I : \{1, \dots, K\} \to \{1, \dots,
N\}$ and a Boolean function $F : \{0, 1\}^K \to \{0, 1\}$; give the pair $(I, F)$ the weight
$$N^{-K} \prod_{v \in \{0, 1\}^K} \begin{cases} p & \text{if } F(v) = 1, \\
  1 - p & \text{if } F(v) = 0. \end{cases}$$
Let $d = d_H(x, y) / N$, where $d_H$ is the Hamming distance. The statement to prove is that the
total weight of the pairs $(I, F)$ with $F(x \circ I) \ne F(y \circ I)$ equals
$$2 p (1 - p) \bigl(1 - (1 - d)^K\bigr).$$
Here a quotient whose denominator vanishes is read as $0$.

Source: B. Derrida and Y. Pomeau, *Random networks of automata: a simple annealed
approximation*, Europhys. Lett. 1 (1986), 45–49, read in a journal-typeset copy: p. 46,
Kauffman's model (each spin reads $K$ inputs chosen at random, not necessarily distinct, through
a random Boolean function); p. 47, the exact distribution of the distance between the images of
two configurations at one step (a spin whose inputs all lie where the configurations agree stays
equal, and any other differs with probability $1/2$), whose mean fraction is
$(1 - (1 - x)^K) / 2$ (Eq. (8)); and p. 49, Eq. (15), the same map with $1/2$ replaced by
$2 p (1 - p)$ when a function is weighted by $p$ to the number of its values $1$ times $1 - p$
to the number of its values $0$. The statement is the one-spin form of that one-step mean for
fixed configurations. The networks are those of S. A. Kauffman, *Metabolic stability and
epigenesis in randomly constructed genetic nets*, J. Theor. Biol. 22 (1969), 437–467 (not read;
unverified), as described by Derrida and Pomeau, p. 46. -/
theorem_wanted derrida_pomeau_annealed_one_step {N : ℕ} (K : ℕ) (p : ℝ) (x y : Fin N → Bool) :
    let step : ℝ → ℝ := fun d => 2 * p * (1 - p) * (1 - (1 - d) ^ K)
    (∑ I : Fin K → Fin N, ∑ F : (Fin K → Bool) → Bool,
        (∏ v : Fin K → Bool, if F v then p else 1 - p) *
          (if F (x ∘ I) = F (y ∘ I) then (0 : ℝ) else 1)) / (N : ℝ) ^ K =
      step ((hammingDist x y : ℝ) / N)

/-- **Order–chaos transition of the Derrida–Pomeau map, as a statement to prove.**

Let $0 < p < 1$ and let $K \ge 1$ be an integer. Put
$\phi(d) = 2 p (1 - p) (1 - (1 - d)^K)$ for real $d$, let $\phi^t$ be its $t$-fold iterate,
and let $s = 2 p (1 - p) K$. The statement to prove is that the following three statements
hold.

1. $\phi$ is differentiable at $0$ with derivative $s$.
2. (Ordered phase.) If $s \le 1$, then $\phi^t(d_0) \to 0$ as $t \to \infty$ for every
   $d_0 \in [0, 1]$.
3. (Chaotic phase.) If $s > 1$, there is $d^* \in (0, 1)$ with $\phi(d^*) = d^*$ such that
   the only fixed points of $\phi$ in $[0, 1]$ are $0$ and $d^*$, and
   $\phi^t(d_0) \to d^*$ as $t \to \infty$ for every $d_0 \in (0, 1]$.

Source: B. Derrida and Y. Pomeau, *Random networks of automata: a simple annealed
approximation*, Europhys. Lett. 1 (1986), 45–49, read in a journal-typeset copy, p. 48: for
their map (9), the case $p = 1/2$ and $s = K/2$ of $\phi$, the fixed point $0$ is the only one and
attracts every starting value when $K \le 2$, while for $K > 2$ it is unstable and a second,
attracting fixed point appears, so that the critical connectivity is $2$; this is items 2 and 3
for $p = 1/2$. Their Eq. (15), p. 49, is $\phi$ for general $p$, and the threshold $s = 1$, that
is $K = 1 / (2 p (1 - p))$, is stated in M. Aldana, S. Coppersmith and L. P. Kadanoff, *Boolean
dynamics with random couplings*, arXiv:nlin/0204062v2 (2002), Section 2.4, Eqs. (2.7)–(2.9) and
Fig. 2.3 (in terms of the overlap $1 - d$: one fixed point, at distance $0$, up to the
threshold, and above it a second, stable fixed point), crediting Derrida and Pomeau. The random
networks are those of S. A. Kauffman, *Metabolic stability and epigenesis in randomly
constructed genetic nets*, J. Theor. Biol. 22 (1969), 437–467 (not read; unverified), as
described by Derrida and Pomeau, p. 46. The credits do not cover item 1. -/
theorem_wanted derrida_pomeau_phase_transition (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) (K : ℕ)
    (_hK : 0 < K) :
    let step : ℝ → ℝ := fun d => 2 * p * (1 - p) * (1 - (1 - d) ^ K)
    HasDerivAt step (2 * p * (1 - p) * K) 0 ∧
    (2 * p * (1 - p) * K ≤ 1 → ∀ d₀ ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun t : ℕ => step^[t] d₀) atTop (𝓝 0)) ∧
    (1 < 2 * p * (1 - p) * K →
      ∃ dstar : ℝ, 0 < dstar ∧ dstar < 1 ∧ step dstar = dstar ∧
        (∀ d ∈ Set.Icc (0 : ℝ) 1, step d = d → d = 0 ∨ d = dstar) ∧
        ∀ d₀ ∈ Set.Ioc (0 : ℝ) 1,
          Tendsto (fun t : ℕ => step^[t] d₀) atTop (𝓝 dstar))

/-! ## Tyson–Novák cell-cycle hysteresis -/

/-- **Bistability and hysteresis of the G1/S switch, as a statement to prove.**

Let $k_1 = 0.04$, $k_2' = 0.04$, $k_2'' = 1$, $k_3 = 1$, $k_4 = 35$ and $J_3 = J_4 = 0.04$.
For a cell mass $m$ let $F_m$ be the vector field on $\mathbb{R}^2$ with
$$F_m(z) = \Bigl(k_1 - (k_2' + k_2'' z_2) z_1, \;
  \frac{k_3 (1 - z_2)}{J_3 + 1 - z_2} - \frac{k_4 m z_1 z_2}{J_4 + z_2}\Bigr),$$
and let $\Omega = \{z \in \mathbb{R}^2 : z_1 > 0, \ 0 < z_2 < 1\}$. The Jacobian of $F_m$ at
$z$ is the matrix of partial derivatives $\partial F_m(z)_i / \partial z_j$ when $F_m$ is
differentiable at $z$, and the zero matrix otherwise; a real square matrix is Hurwitz when
every complex eigenvalue has negative real part. The statement to prove is that there are
$m_{\mathrm{low}} \in (0.10, 0.11)$ and $m_{\mathrm{high}} \in (0.52, 0.53)$ such that the
following three statements hold.

1. If $0 < m < m_{\mathrm{low}}$, then $F_m$ has exactly one zero $z$ in $\Omega$; it has
   $z_2 > 1/2$ and a Hurwitz Jacobian, and every $x : \mathbb{R} \to \mathbb{R}^2$ with
   $x(0) \in \Omega$ and right derivative $x'(t) = F_m(x(t))$ relative to $[0, \infty)$ at
   every $t \ge 0$ satisfies $x(t) \to z$ as $t \to \infty$.
2. If $m_{\mathrm{low}} < m < m_{\mathrm{high}}$, then $F_m$ has exactly three zeros
   $z^G, z^S, z^M$ in $\Omega$, with $z^M_2 < z^S_2 < z^G_2$; the Jacobians at $z^G$ and $z^M$
   are Hurwitz, and the Jacobian at $z^S$ has negative determinant.
3. If $m > m_{\mathrm{high}}$, then $F_m$ has exactly one zero $z$ in $\Omega$; it has
   $z_2 < 1/2$ and a Hurwitz Jacobian, and every $x$ as in statement 1 satisfies
   $x(t) \to z$ as $t \to \infty$.

Source: J. J. Tyson and B. Novák, *Regulation of the eukaryotic cell cycle: molecular
antagonism, hysteresis, and irreversible transitions*, J. Theor. Biol. 210 (2001), 249–263, read
in a journal-typeset copy: section on hysteresis between cyclin B/Cdk and Cdh1/APC, eqns (1)–(2)
for $z_1 = [\mathrm{CycB}]$ and $z_2 = [\mathrm{Cdh1}]$ with $k_3 = k_3' + k_3'' A$; Table 1
($k_1 = 0.04$, $k_2' = 0.04$, $k_2'' = 1$, $k_3' = 1$, $k_4 = 35$, $J_3 = J_4 = 0.04$), so that
$k_3 = 1$ for $A = 0$; Fig. 2 (for $A = 0$ and $m = 0.3$, a stable node near $(0.039, 0.97)$, a
saddle near $(0.10, 0.36)$ and a stable node near $(0.90, 0.0045)$, and the loss of the first in
a saddle-node bifurcation near $m = 0.53$); and Fig. 3 (saddle-node bifurcations near
$p = 0.0545$ and $p = 0.261$ of $p = (k_3' + k_3'' A) / (k_4 m)$, that is, near $m = 0.524$ and
$m = 0.109$ when $A = 0$). They call the states with high and low Cdh1 the G1 and S/G2/M
states. The credits do not cover the uniqueness and convergence clauses of items 1 and 3. -/
theorem_wanted tyson_novak_cdk1_cdh1_hysteresis :
    let J : ((Fin 2 → ℝ) → Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun G z => LinearMap.toMatrix' (fderiv ℝ G z).toLinearMap
    let F : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ := fun m z =>
      ![0.04 - (0.04 + 1 * z 1) * z 0,
        1 * (1 - z 1) / (0.04 + 1 - z 1) - 35 * m * z 0 * z 1 / (0.04 + z 1)]
    let box : Set (Fin 2 → ℝ) := {z | 0 < z 0 ∧ 0 < z 1 ∧ z 1 < 1}
    ∃ mlow mhigh : ℝ, 0.10 < mlow ∧ mlow < 0.11 ∧ 0.52 < mhigh ∧ mhigh < 0.53 ∧
      (∀ m : ℝ, 0 < m → m < mlow → ∃ z ∈ box, F m z = 0 ∧ (∀ w ∈ box, F m w = 0 → w = z) ∧
        1 / 2 < z 1 ∧ (J (F m) z).IsHurwitz ∧
        ∀ x : ℝ → Fin 2 → ℝ, x 0 ∈ box →
          (∀ t, 0 ≤ t → HasDerivWithinAt x (F m (x t)) (Set.Ici 0) t) →
          Tendsto x atTop (𝓝 z)) ∧
      (∀ m : ℝ, mlow < m → m < mhigh → ∃ zG zS zM : Fin 2 → ℝ,
        zG ∈ box ∧ zS ∈ box ∧ zM ∈ box ∧ F m zG = 0 ∧ F m zS = 0 ∧ F m zM = 0 ∧
        zM 1 < zS 1 ∧ zS 1 < zG 1 ∧ (∀ w ∈ box, F m w = 0 → w = zG ∨ w = zS ∨ w = zM) ∧
        (J (F m) zG).IsHurwitz ∧ (J (F m) zM).IsHurwitz ∧
        (J (F m) zS).det < 0) ∧
      (∀ m : ℝ, mhigh < m → ∃ z ∈ box, F m z = 0 ∧ (∀ w ∈ box, F m w = 0 → w = z) ∧
        z 1 < 1 / 2 ∧ (J (F m) z).IsHurwitz ∧
        ∀ x : ℝ → Fin 2 → ℝ, x 0 ∈ box →
          (∀ t, 0 ≤ t → HasDerivWithinAt x (F m (x t)) (Set.Ici 0) t) →
          Tendsto x atTop (𝓝 z))

/-! ## Peskin–Odell–Oster Brownian ratchets -/

/-- **The ideal Brownian ratchet, as a statement to prove.**

Let $D, \delta > 0$ and let $\theta > 0$ be the thermal energy $k_B T$. For $f > 0$ and real
$x$ put
$$\tau_f(x) = \Bigl(\frac{\theta}{f}\Bigr)^2 \frac{e^{f \delta / \theta} - e^{f x / \theta}}{D}
  - \frac{\theta}{f} \cdot \frac{\delta - x}{D}, \qquad
  \sigma_f(x) = \frac{\theta}{f} \cdot \frac{1 - e^{f x / \theta}}{D},$$
and $\omega_f = f \delta / \theta$. The statement to prove is that the following two statements
hold.

1. For every $f > 0$:
   - for every real $x$, $\tau_f$ has derivative $\sigma_f(x)$ at $x$, and $\sigma_f$ has
     derivative $(f / \theta) \sigma_f(x) - 1 / D$ at $x$;
   - $\sigma_f(0) = 0$ and $\tau_f(\delta) = 0$;
   - (uniqueness) if $g, g' : \mathbb{R} \to \mathbb{R}$ are such that, relative to
     $[0, \delta]$, at every $x \in [0, \delta]$ the function $g$ has derivative $g'(x)$ and
     $g'$ has derivative $(f / \theta) g'(x) - 1 / D$, and $g'(0) = 0$ and $g(\delta) = 0$,
     then $g = \tau_f$ on $[0, \delta]$;
   - $\tau_f(0) = \delta^2 (e^{\omega_f} - 1 - \omega_f) / (D \omega_f^2)$ and
     $\delta / \tau_f(0) = (D / \delta) \, \omega_f^2 / (e^{\omega_f} - 1 - \omega_f)$.
2. The function $f \mapsto \delta / \tau_f(0)$ is strictly decreasing on $(0, \infty)$ and
   tends to $2 D / \delta$ as $f \to 0^+$.

Source: C. S. Peskin, G. M. Odell and G. F. Oster, *Cellular motions and thermal fluctuations:
the Brownian ratchet*, Biophys. J. 65 (1993), 316–324, read in a journal-typeset copy: p. 316,
the speed $2 D / \delta$ of a perfect ratchet, from the mean time $\delta^2 / (2 D)$ to diffuse
a distance $\delta$; and Appendix B, Eqs. (B5)–(B7), p. 323: under a load $f$ the velocity of
the perfect translocation ratchet, computed from the stationary density of an ensemble, is
$(2 D / \delta)(\omega^2 / 2) / (e^\omega - 1 - \omega)$ with $\omega = f \delta / (k_B T)$,
which reduces to $2 D / \delta$ at zero load. This is the closed form of $\delta / \tau_f(0)$
in item 1 and the limit in item 2. The description through mean passage times and the
boundary-value problem of item 1 is chosen here; the credits do not cover it, nor the strict
monotonicity in item 2. -/
theorem_wanted peskin_odell_oster_ideal_brownian_ratchet (D δ kT : ℝ) (hD : 0 < D)
    (hδ : 0 < δ) (hkT : 0 < kT) :
    let passage : ℝ → ℝ → ℝ := fun f x =>
      (kT / f) ^ 2 * (Real.exp (f * δ / kT) - Real.exp (f * x / kT)) / D - kT / f * (δ - x) / D
    (∀ f : ℝ, 0 < f →
      let T := passage f
      let T' : ℝ → ℝ := fun x => kT / f * (1 - Real.exp (f * x / kT)) / D
      (∀ x, HasDerivAt T (T' x) x ∧ HasDerivAt T' (f / kT * T' x - 1 / D) x) ∧
      T' 0 = 0 ∧ T δ = 0 ∧
      (∀ g g' : ℝ → ℝ,
        (∀ x ∈ Set.Icc 0 δ, HasDerivWithinAt g (g' x) (Set.Icc 0 δ) x) →
        (∀ x ∈ Set.Icc 0 δ, HasDerivWithinAt g' (f / kT * g' x - 1 / D) (Set.Icc 0 δ) x) →
        g' 0 = 0 → g δ = 0 → ∀ x ∈ Set.Icc 0 δ, g x = T x) ∧
      T 0 = δ ^ 2 * (Real.exp (f * δ / kT) - 1 - f * δ / kT) / (D * (f * δ / kT) ^ 2) ∧
      δ / T 0 = D / δ * (f * δ / kT) ^ 2 / (Real.exp (f * δ / kT) - 1 - f * δ / kT)) ∧
    StrictAntiOn (fun f => δ / passage f 0) (Set.Ioi 0) ∧
    Tendsto (fun f => δ / passage f 0) (𝓝[>] 0) (𝓝 (2 * D / δ))

/-- **Force–velocity law of the polymerization ratchet, as a statement to prove.**

Let $\delta, \alpha, \beta > 0$ and let $\theta > 0$ be the thermal energy $k_B T$. For real
$f$ and $x$ put
$$\rho_f(x) = \frac{f}{\theta} e^{-f x / \theta}, \qquad
  v(f) = \delta \bigl(\alpha e^{-f \delta / \theta} - \beta\bigr), \qquad
  f_s = \frac{\theta}{\delta} \log \frac{\alpha}{\beta}.$$
The statement to prove is that the following four statements hold.

1. For every $f > 0$:
   - (uniqueness) if $\rho, \rho' : \mathbb{R} \to \mathbb{R}$ are such that at every $x > 0$
     the function $\rho$ has derivative $\rho'(x)$ and $\rho'$ has derivative
     $-(f / \theta) \rho'(x)$, and $\rho$ is Lebesgue integrable on $(0, \infty)$ with
     $\int_0^\infty \rho(x) \, dx = 1$, then $\rho(x) = \rho_f(x)$ for every $x > 0$;
   - $\int_0^\infty \rho_f(x) \, dx = 1$ and
     $\int_\delta^\infty \rho_f(x) \, dx = e^{-f \delta / \theta}$;
   - $\delta \bigl(\alpha \int_\delta^\infty \rho_f(x) \, dx - \beta\bigr) = v(f)$.
2. $v$ is strictly decreasing on $\mathbb{R}$.
3. For every real $f$, $v(f) = 0$ if and only if $f = f_s$.
4. If $\beta < \alpha$, then $f_s > 0$.

Source: C. S. Peskin, G. M. Odell and G. F. Oster, *Cellular motions and thermal fluctuations:
the Brownian ratchet*, Biophys. J. 65 (1993), 316–324, read in a journal-typeset copy: Eq. (3),
p. 318 (when polymerization at rate $\alpha$ and depolymerization at rate $\beta$ are slow
compared with the perfect-ratchet speed, the velocity is $\delta (\alpha e^{-\omega} - \beta)$
with $\omega = f \delta / (k_B T)$, the polymerization rate weighted by the probability that the
load leaves a gap of at least $\delta$); Eq. (4), p. 319 (the stall force
$(k_B T / \delta) \log(\alpha / \beta)$, which they state holds for all parameter values); and
Appendix A, Eqs. (A1)–(A5), p. 322 (the diffusion equations for the gap density, reflection at
$0$, and the velocity as $\delta$ times the net polymerization rate per filament computed from
that density). The density $\rho_f$, whose mass beyond $\delta$ is $e^{-\omega}$, is chosen
here to express that probability; the credits do not cover the uniqueness clause of item 1, or
items 2 and 4. -/
theorem_wanted peskin_odell_oster_polymerization_ratchet (δ α β kT : ℝ) (hδ : 0 < δ)
    (hα : 0 < α) (hβ : 0 < β) (hkT : 0 < kT) :
    let dens : ℝ → ℝ → ℝ := fun f x => f / kT * Real.exp (-(f * x / kT))
    let V : ℝ → ℝ := fun f => δ * (α * Real.exp (-(f * δ / kT)) - β)
    let fstall : ℝ := kT / δ * Real.log (α / β)
    (∀ f : ℝ, 0 < f →
      (∀ ρ ρ' : ℝ → ℝ,
        (∀ x, 0 < x → HasDerivAt ρ (ρ' x) x ∧ HasDerivAt ρ' (-(f / kT) * ρ' x) x) →
        IntegrableOn ρ (Set.Ioi 0) → ∫ x in Set.Ioi 0, ρ x = 1 →
        ∀ x, 0 < x → ρ x = dens f x) ∧
      ∫ x in Set.Ioi 0, dens f x = 1 ∧
      ∫ x in Set.Ioi δ, dens f x = Real.exp (-(f * δ / kT)) ∧
      δ * (α * (∫ x in Set.Ioi δ, dens f x) - β) = V f) ∧
    StrictAnti V ∧
    (∀ f : ℝ, V f = 0 ↔ f = fstall) ∧
    (β < α → 0 < fstall)

end WantedExt.Biology.CellularNoiseFeedbackSwitchesWanted
