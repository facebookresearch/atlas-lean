/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.AbsoluteConcentrationRobustness
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Topology.Connected.Basic
public import MathlibExt.RingTheory.MvPolynomial.GroebnerBasis
import MathlibExt.Algebra.Ring.SumsOfSquares
import MathlibExt.Analysis.ODE.GatedOrthantInvariance
import MathlibExt.Analysis.ODE.InvariantRegions
import MathlibExt.Dynamics.PolynomialNetworks.MassAction
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Steady-state ideals and absolute concentration robustness

A mass-action system with rate constants `k` has polynomial right-hand sides `f_k(x)_s`
(`massActionPoly`). They generate the steady-state ideal `I(N, k)` (`steadyStateIdeal`), whose
positive real zeros are the positive steady states (`positiveSteadyStates_eq`). Adding the
polynomials `x_s z_s ^ 2 - 1` gives the positive-restriction ideal `J(N, k)`
(`positiveRestrictionIdeal`), in the variables `x_s = X (Sum.inl s)` and `z_s = X (Sum.inr s)`.
The rate constants may lie in any commutative ring; the statements about real zeros take them
in a field `K` with an algebra map `K → ℝ`, such as `ℚ` or `ℝ`.

Absolute concentration robustness (ACR) in species `i` with value `α`, as García Puente et al.
define it, means that every positive steady state has `i`-th coordinate `α`; it holds vacuously
when there is no positive steady state. `ConcentrationSystem.IsStaticACR` also requires
`α > 0` and a positive steady state. The fixed-value criterion is stated for every concentration
system, the other results for any concentration system whose vector field is the mass-action
field; such a system exists for nonnegative rate constants (`exists_concentrationSystem`).

## Main results

* `exists_concentrationSystem`: for nonnegative rate constants, the mass-action field is the
  vector field of a concentration system.
* `acr_iff_exists_pos_mem_vanishingIdeal`: for the mass-action system, ACR in species `i` (for
  some `α > 0`, every positive steady state has `x_i = α`) holds if and only if `x_i - α` vanishes
  on the positive zeros of the steady-state ideal for some `α > 0`, and in the two geometric forms.
* `acr_of_sufficient`: each of the three sufficient conditions, with `α > 0` and with a unique
  positive root in the third, gives ACR in species `i`.
* `forall_eq_iff_mem_vanishingIdeal`: every positive steady state has `x_i = α` if and only if
  `x_i - α` vanishes on the positive steady states, if and only if the real zero set of that
  vanishing ideal lies in the hyperplane `x_i = α`, if and only if each of its connected
  components does.
* `isStaticACR_iff_mem_vanishingIdeal`: the same criterion for static ACR.
* `forall_eq_of_sufficient`: each of three conditions on the steady-state ideal forces every
  positive steady state to have `x_i = α`.
* `acr_without_sufficient_conditions`: for `B → A`, `2A + B → A + 2B` with positive rate
  constants, `A` has static ACR although none of the three conditions holds.
* `positiveRestrictionIdeal_projection`: `(x; z) ↦ x` maps the real zero set of `J(N, k)` onto
  the positive steady states, with exactly `2 ^ |S|` points over each of them.
* `forall_eq_of_mem_realRadical`: if `x_i - α` lies in the real radical of `J(N, k)`, every
  positive steady state has `x_i = α`.
* `forall_eq_of_mem_of_eq_inf`: if `J(N, k) = Q₁ ⊓ Q₂` where `Q₂` has no real zero, then
  `x_i - α ∈ Q₁` forces every positive steady state to have `x_i = α`.
* `exists_reduced_remainder_of_isGroebnerBasis`: in that situation, `x_i - α` has a remainder on
  division by the nonzero elements of a Gröbner basis of `Q₁`, and it lies in `Q₁` exactly when
  that remainder is zero.

## References

* [L. D. García Puente, E. Gross, H. A. Harrington, M. Johnston, N. Meshkat, M. Pérez Millán and
  A. Shiu, *Absolute concentration robustness: Algebra and geometry*][garciapuente2024absolute]
* The ATLAS roadmap page *Ideal-theoretic characterization of absolute concentration robustness*,
  for the Gröbner-basis membership test in the decidable case.
-/

public section

open MathlibExt.Biology.Dynamics.ComplexBalanced MvPolynomial Set

namespace Domains.Biology.Dynamics.ACRIdealCharacterization

variable {S ρ : Type*} [Fintype S] [Fintype ρ]

/-- **Mass-action polynomials.** Let $N$ be a reaction network with finitely many species $S$
and finitely many reactions, reaction $r$ turning the complex $\mathrm{src}(r) \in \mathbb N^S$
into $\mathrm{prod}(r) \in \mathbb N^S$, and let the rate constants $k_r$ lie in a commutative
ring $R$. For a species $s$ this is the polynomial

$$f_k(x)_s = \sum_r k_r\, x^{\mathrm{src}(r)} \big(\mathrm{prod}(r)_s - \mathrm{src}(r)_s\big)
\in R[x_{s'} : s' \in S], \qquad x^{y} = \prod_{s'} x_{s'}^{y_{s'}},$$

the $s$-th coordinate of the right-hand side of the mass-action equations $\dot x = f_k(x)$.

Source: introduced here, for the right-hand side $f_\kappa(x)$ of the mass-action system
$(G, \kappa)$ of [L. D. García Puente et al., *Absolute concentration robustness: Algebra and
geometry* (Definition 2.3, equation (2), p. 3)][garciapuente2024absolute], where García Puente et
al. define it for positive real rate constants. -/
@[expose]
noncomputable def massActionPoly {R : Type*} [CommRing R] (N : ReactionNetwork S ρ) (k : ρ → R)
    (s : S) : MvPolynomial S R :=
  ∑ r, C (k r * ((N.prod r s : R) - N.src r s)) * ∏ s', X s' ^ N.src r s'

/-- **Steady-state ideal.** Let $N$ be a reaction network with finitely many species $S$ and
finitely many reactions, reaction $r$ turning the complex $\mathrm{src}(r) \in \mathbb N^S$ into
$\mathrm{prod}(r) \in \mathbb N^S$, and let the rate constants $k_r$ lie in a commutative ring
$R$. The steady-state ideal $I(N, k)$ is the ideal of $R[x_s : s \in S]$ generated by the
polynomials $f_k(x)_s = \sum_r k_r\, x^{\mathrm{src}(r)} (\mathrm{prod}(r)_s - \mathrm{src}(r)_s)$
for $s \in S$, where $x^{y} = \prod_{s'} x_{s'}^{y_{s'}}$.

Source: introduced here, for the steady-state ideal $I(G, \kappa)$ of [L. D. García Puente et
al., *Absolute concentration robustness: Algebra and geometry* (Definition 2.5(3), p. 4)]
[garciapuente2024absolute], where García Puente et al. define it in $\mathbb R[x]$ for positive
real rate constants. -/
@[expose]
noncomputable def steadyStateIdeal {R : Type*} [CommRing R] (N : ReactionNetwork S ρ)
    (k : ρ → R) : Ideal (MvPolynomial S R) :=
  Ideal.span (range (massActionPoly N k))

/-- **Positive-restriction ideal.** Let $N$ be a reaction network with finitely many species $S$
and finitely many reactions, reaction $r$ turning the complex $\mathrm{src}(r) \in \mathbb N^S$
into $\mathrm{prod}(r) \in \mathbb N^S$, and let the rate constants $k_r$ lie in a commutative
ring $R$. The positive-restriction ideal $J(N, k)$ is the ideal of
$R[x_s, z_s : s \in S]$ generated by the polynomials
$f_k(x)_s = \sum_r k_r\, x^{\mathrm{src}(r)} (\mathrm{prod}(r)_s - \mathrm{src}(r)_s)$ and
$x_s z_s^2 - 1$ for $s \in S$, where $x^{y} = \prod_{s'} x_{s'}^{y_{s'}}$. The variables $x_s$
and $z_s$ are indexed by the first and the second copy of $S$ in $S \sqcup S$.

Source: introduced here, for the positive-restriction ideal $J(G, \kappa)$ of [L. D. García
Puente et al., *Absolute concentration robustness: Algebra and geometry* (Definition 3.18,
equation (16), p. 14)][garciapuente2024absolute], where García Puente et al. define it in
$\mathbb Q[x, z]$ for positive rational rate constants. -/
@[expose]
noncomputable def positiveRestrictionIdeal {R : Type*} [CommRing R] (N : ReactionNetwork S ρ)
    (k : ρ → R) : Ideal (MvPolynomial (S ⊕ S) R) :=
  Ideal.span (range (fun s => rename Sum.inl (massActionPoly N k s)) ∪
    range (fun s => X (Sum.inl s) * X (Sum.inr s) ^ 2 - 1))

/-- The mass-action field of a network is the field of `MetaMathlibExt.massActionField` with
net stoichiometric coefficients `prod - src` and exponents `src`. -/
private theorem massActionField_eq_meta (N : ReactionNetwork S ρ) (k : ρ → ℝ) :
    N.massActionField k =
      MetaMathlibExt.massActionField (fun s r => (N.prod r s : ℤ) - N.src r s) N.src k := by
  funext x s
  simp only [ReactionNetwork.massActionField, MetaMathlibExt.massActionField]
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast
  ring

/-- **Mass-action fields define concentration systems.** Let $N$ be a reaction network with
finitely many species $S$ and finitely many reactions, reaction $r$ turning the complex
$\mathrm{src}(r) \in \mathbb N^S$ into $\mathrm{prod}(r) \in \mathbb N^S$, and let the rate
constants $k_r \ge 0$ be real. Then the mass-action field

$$f_k(x) = \sum_r k_r\, x^{\mathrm{src}(r)} \big(\mathrm{prod}(r) - \mathrm{src}(r)\big),
\qquad x^{y} = \prod_{s} x_{s}^{y_{s}},$$

is the vector field of a concentration system on $S$: it is smooth at every nonnegative state,
and every solution of $\dot x = f_k(x)$ that starts in the nonnegative orthant stays there while
it exists.

Source: García Puente et al. state, for positive rate constants, that solutions starting in the
nonnegative orthant stay there ([L. D. García Puente et al., *Absolute concentration robustness:
Algebra and geometry* (Section 2.2, p. 4)][garciapuente2024absolute]); the version for nonnegative
rate constants, together with the smoothness, is derived here. -/
theorem exists_concentrationSystem (N : ReactionNetwork S ρ) (k : ρ → ℝ) (hk : ∀ r, 0 ≤ k r) :
    ∃ D : ConcentrationSystem S, D.field = N.massActionField k := by
  refine ⟨ConcentrationSystem.mk (N.massActionField k)
    (fun _ _ => (N.massActionField_contDiff k).contDiffAt.of_le le_top)
    (fun T hT γ h0 hγ => ?_), rfl⟩
  have hlip : LocallyLipschitz (N.massActionField k) :=
    ContDiff.locallyLipschitz ((N.massActionField_contDiff k).of_le le_top)
  have hcompat : ∀ (s : S) (r : ρ), ((N.prod r s : ℤ) - N.src r s) < 0 → 1 ≤ N.src r s :=
    fun s r h => by omega
  have hin : ∀ y : S → ℝ, (∀ j, 0 ≤ y j) → ∀ i, y i = 0 → 0 ≤ N.massActionField k y i := by
    intro y hy i hi
    rw [massActionField_eq_meta]
    exact MetaMathlibExt.massActionField_nonneg_of_eq_zero hk hcompat hy hi
  intro i
  exact MathlibExt.Analysis.ODE.preserves_nonnegative_of_lipschitzOnWith_of_inward
    (f := fun _ => N.massActionField k) ordConnected_Icc
    (fun _ _ _ _ _ R => (hlip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall 0 R)).imp fun _ hL _ _ => hL)
    (fun _ _ => hin) hγ (left_mem_Icc.2 hT) (fun j => h0 j) T (right_mem_Icc.2 hT) hT i

/-- Evaluating the mass-action polynomials at a real point gives the mass-action field. -/
private theorem aeval_massActionPoly {K : Type*} [Field K] [Algebra K ℝ]
    (N : ReactionNetwork S ρ) (k : ρ → K) (x : S → ℝ) (s : S) :
    aeval x (massActionPoly N k s) = N.massActionField (fun r => algebraMap K ℝ (k r)) x s := by
  simp only [massActionPoly, ReactionNetwork.massActionField, map_sum, map_mul, map_prod,
    map_pow, aeval_C, aeval_X, map_sub, map_natCast]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- The real zeros of the steady-state ideal are the zeros of the mass-action field. -/
private theorem mem_zeroLocus_steadyStateIdeal {K : Type*} [Field K] [Algebra K ℝ]
    (N : ReactionNetwork S ρ) (k : ρ → K) (x : S → ℝ) :
    x ∈ zeroLocus ℝ (steadyStateIdeal N k) ↔
      N.massActionField (fun r => algebraMap K ℝ (k r)) x = 0 := by
  rw [steadyStateIdeal, zeroLocus_span]
  simp only [mem_ofPred_eq, forall_mem_range, aeval_massActionPoly]
  exact funext_iff.symm

/-- The real zeros of the positive-restriction ideal. -/
private theorem mem_zeroLocus_positiveRestrictionIdeal {K : Type*} [Field K] [Algebra K ℝ]
    (N : ReactionNetwork S ρ) (k : ρ → K) (p : S ⊕ S → ℝ) :
    p ∈ zeroLocus ℝ (positiveRestrictionIdeal N k) ↔
      N.massActionField (fun r => algebraMap K ℝ (k r)) (fun s => p (Sum.inl s)) = 0 ∧
        ∀ s, p (Sum.inl s) * p (Sum.inr s) ^ 2 = 1 := by
  rw [positiveRestrictionIdeal, zeroLocus_span]
  simp only [mem_ofPred_eq, mem_union, mem_range, or_imp, forall_and, forall_exists_index,
    forall_apply_eq_imp_iff, aeval_rename, map_sub, map_mul, map_pow, aeval_X, map_one,
    sub_eq_zero]
  refine and_congr ?_ Iff.rfl
  simp only [Function.comp_def, aeval_massActionPoly]
  exact funext_iff.symm

/-- **Positive steady states are the positive zeros of the steady-state ideal.** Let $N$ be a
reaction network with finitely many species $S$ and finitely many reactions, reaction $r$
turning the complex $\mathrm{src}(r) \in \mathbb N^S$ into $\mathrm{prod}(r) \in \mathbb N^S$;
let $K$ be a field with an algebra map $\iota : K \to \mathbb R$ (for instance $\mathbb Q$ or
$\mathbb R$) and $k_r \in K$; and let $D$ be a concentration system on $S$ (a vector field on
$\mathbb R^S$, smooth at every nonnegative state, whose solutions starting in the nonnegative
orthant stay there while they exist) whose vector field is the mass-action field
$x \mapsto \sum_r \iota(k_r)\, x^{\mathrm{src}(r)} (\mathrm{prod}(r) - \mathrm{src}(r))$, where
$x^{y} = \prod_s x_s^{y_s}$. Then the positive steady states of $D$, the points $x$ with every
$x_s > 0$ at which this field vanishes, are exactly the points $x \in \mathbb R^S$ with every
$x_s > 0$ at which every polynomial of the steady-state ideal $I(N, k) \subseteq
K[x_s : s \in S]$ vanishes: the positive part $V_{>0}(I(N, k))$ of the real zero set of
$I(N, k)$. Here $I(N, k)$ is generated by the polynomials
$f_k(x)_s = \sum_r k_r\, x^{\mathrm{src}(r)} (\mathrm{prod}(r)_s - \mathrm{src}(r)_s)$, $s \in S$.

Source: García Puente et al. define the positive steady states as the points with all coordinates
positive at which $f_\kappa$ vanishes, for positive real rate constants, and write their set as
$V_{>0}(I(G, \kappa))$ in a lemma stated for positive rational rate constants ([L. D. García
Puente et al., *Absolute concentration robustness: Algebra and geometry* (Definition 2.5, p. 4;
Lemma 3.20, p. 14)][garciapuente2024absolute]); the version for rate constants in $K$ and any
concentration system with this vector field is derived here. -/
theorem positiveSteadyStates_eq {K : Type*} [Field K] [Algebra K ℝ] {N : ReactionNetwork S ρ}
    {k : ρ → K} {D : ConcentrationSystem S}
    (hD : D.field = N.massActionField fun r => algebraMap K ℝ (k r)) :
    D.positiveSteadyStates = {x | (∀ s, 0 < x s) ∧ x ∈ zeroLocus ℝ (steadyStateIdeal N k)} := by
  ext x
  simp only [ConcentrationSystem.positiveSteadyStates, mem_ofPred_eq,
    mem_zeroLocus_steadyStateIdeal, hD]

/-- **Ideal-theoretic criterion for absolute concentration robustness.** Let $D$ be a
concentration system on a finite set $S$ of species (a vector field on $\mathbb R^S$, smooth at
every nonnegative state, whose solutions starting in the nonnegative orthant stay there while
they exist), let $V_{>0}$ be its set of positive steady states (the points with all coordinates
positive at which the vector field vanishes), let
$\mathcal I = \{h \in \mathbb R[x_s : s \in S] : h(x) = 0 \text{ for all } x \in V_{>0}\}$ be
the ideal of $V_{>0}$ and
$Z = \{x \in \mathbb R^S : h(x) = 0 \text{ for all } h \in \mathcal I\}$ the real zero set of
$\mathcal I$, and let $i \in S$ and $\alpha \in \mathbb R$. Then the following are equivalent:

1. every positive steady state $x$ has $x_i = \alpha$ (for $\alpha > 0$, absolute concentration
   robustness in species $i$ with value $\alpha$, which holds vacuously when there is no
   positive steady state);
2. $x_i - \alpha \in \mathcal I$;
3. $Z$ lies in the hyperplane $\{x \in \mathbb R^S : x_i = \alpha\}$;
4. every connected component of $Z$ lies in that hyperplane.

Source: García Puente et al. define ACR and state the three criteria for mass-action systems with
positive rate constants, the criteria with some $\alpha > 0$ ([L. D. García Puente et al.,
*Absolute concentration robustness: Algebra and geometry* (Definition 2.11 and Proposition 2.15,
p. 6; Proposition 5.2 and Corollary 5.3, p. 25)][garciapuente2024absolute]); the version for a
given $\alpha$ and any concentration system is derived here. -/
theorem forall_eq_iff_mem_vanishingIdeal (D : ConcentrationSystem S) (i : S) (α : ℝ) :
    ((∀ x ∈ D.positiveSteadyStates, x i = α) ↔
        X i - C α ∈ vanishingIdeal ℝ D.positiveSteadyStates) ∧
      ((∀ x ∈ D.positiveSteadyStates, x i = α) ↔
        zeroLocus ℝ (vanishingIdeal ℝ D.positiveSteadyStates) ⊆ {x | x i = α}) ∧
      ((∀ x ∈ D.positiveSteadyStates, x i = α) ↔
        ∀ x ∈ zeroLocus ℝ (vanishingIdeal ℝ D.positiveSteadyStates),
          connectedComponentIn (zeroLocus ℝ (vanishingIdeal ℝ D.positiveSteadyStates)) x ⊆
            {y | y i = α}) := by
  have h1 : (∀ x ∈ D.positiveSteadyStates, x i = α) ↔
      X i - C α ∈ vanishingIdeal ℝ D.positiveSteadyStates := by
    simp [mem_vanishingIdeal_iff, sub_eq_zero]
  have h2 : (∀ x ∈ D.positiveSteadyStates, x i = α) ↔
      zeroLocus ℝ (vanishingIdeal ℝ D.positiveSteadyStates) ⊆ {x | x i = α} := by
    refine ⟨fun h x hx => ?_, fun h x hx => h (zeroLocus_vanishingIdeal_le _ hx)⟩
    simpa [sub_eq_zero] using hx _ (h1.1 h)
  refine ⟨h1, h2, h2.trans ⟨fun h x _ => (connectedComponentIn_subset _ _).trans h,
    fun h x hx => h x hx (mem_connectedComponentIn hx)⟩⟩

/-- **Static absolute concentration robustness via the vanishing ideal.** Let $D$ be a
concentration system on a finite set $S$ of species (a vector field on $\mathbb R^S$, smooth at
every nonnegative state, whose solutions starting in the nonnegative orthant stay there while
they exist), let $V_{>0}$ be its set of positive steady states (the points with all coordinates
positive at which the vector field vanishes) and $\mathcal I$ the ideal of the real polynomials
in $x_s$, $s \in S$, that vanish at every point of $V_{>0}$, and let $i \in S$ and
$\alpha \in \mathbb R$. Then $D$ has static ACR in species $i$ with value
$\alpha$ (that is, $\alpha > 0$, $V_{>0} \ne \varnothing$, and every positive steady state $x$
has $x_i = \alpha$) if and only if $\alpha > 0$, $V_{>0} \ne \varnothing$ and
$x_i - \alpha \in \mathcal I$.

Source: García Puente et al. state the criterion for mass-action systems with positive rate
constants and an ACR notion that holds vacuously when there is no positive steady state ([L. D.
García Puente et al., *Absolute concentration robustness: Algebra and geometry* (Proposition 2.15,
p. 6)][garciapuente2024absolute]); the version for static ACR is derived here. -/
theorem isStaticACR_iff_mem_vanishingIdeal (D : ConcentrationSystem S) (i : S) (α : ℝ) :
    D.IsStaticACR i α ↔ 0 < α ∧ D.positiveSteadyStates.Nonempty ∧
      X i - C α ∈ vanishingIdeal ℝ D.positiveSteadyStates := by
  rw [ConcentrationSystem.IsStaticACR, (forall_eq_iff_mem_vanishingIdeal D i α).1]

/-- **Positive-value criterion for absolute concentration robustness.** Let $N$ be a reaction
network with finitely many species $S$ and finitely many reactions, reaction $r$ turning the complex
$\mathrm{src}(r) \in \mathbb N^S$ into $\mathrm{prod}(r) \in \mathbb N^S$, with real rate constants
$k_r$; let $D$ be a concentration system on $S$ (a vector field on $\mathbb R^S$, smooth at every
nonnegative state, whose solutions starting in the nonnegative orthant stay there while they exist)
whose vector field is the mass-action field
$x \mapsto \sum_r k_r\, x^{\mathrm{src}(r)} (\mathrm{prod}(r) - \mathrm{src}(r))$, where
$x^{y} = \prod_s x_s^{y_s}$; let $I \subseteq \mathbb R[x_s : s \in S]$ be the steady-state ideal,
generated by the polynomials
$f_k(x)_s = \sum_r k_r\, x^{\mathrm{src}(r)} (\mathrm{prod}(r)_s - \mathrm{src}(r)_s)$; and let
$i \in S$. Say that $D$ has ACR in species $i$ when, for some $\alpha > 0$, every positive steady
state $x$ of $D$ (a point with all coordinates positive at which the vector field vanishes) has
$x_i = \alpha$; this holds vacuously when there is no positive steady state. Let $V_{>0}(I)$ be the
set of points of $\mathbb R^S$ with all coordinates positive at which every element of $I$ vanishes,
$\mathcal I$ the ideal of the real polynomials in $x_s$, $s \in S$, that vanish at every point of
$V_{>0}(I)$, and $Z$ the real zero set of $\mathcal I$. Then the following are equivalent:

1. $D$ has ACR in species $i$;
2. $x_i - \alpha \in \mathcal I$ for some $\alpha > 0$;
3. $Z$ lies in the hyperplane $\{x \in \mathbb R^S : x_i = \alpha\}$ for some $\alpha > 0$;
4. for some $\alpha > 0$, every connected component of $Z$ lies in the hyperplane
   $\{x \in \mathbb R^S : x_i = \alpha\}$.

Source: García Puente et al. define ACR and state these criteria for mass-action systems with
positive rate constants in [L. D. García Puente et al., *Absolute concentration robustness:
Algebra and geometry* (Definition 2.11 and Proposition 2.15, p. 6; Proposition 5.2 and
Corollary 5.3, p. 25)][garciapuente2024absolute]; the version for any real rate constants is
derived here. -/
theorem acr_iff_exists_pos_mem_vanishingIdeal {N : ReactionNetwork S ρ} {k : ρ → ℝ}
    {D : ConcentrationSystem S} (hD : D.field = N.massActionField k) (i : S) :
    ((∃ α > 0, ∀ x ∈ D.positiveSteadyStates, x i = α) ↔
        ∃ α > 0, X i - C α ∈ vanishingIdeal ℝ
          {x : S → ℝ | (∀ s, 0 < x s) ∧ x ∈ zeroLocus ℝ (steadyStateIdeal N k)}) ∧
      ((∃ α > 0, ∀ x ∈ D.positiveSteadyStates, x i = α) ↔
        ∃ α > 0, zeroLocus ℝ (vanishingIdeal ℝ
          {x : S → ℝ | (∀ s, 0 < x s) ∧ x ∈ zeroLocus ℝ (steadyStateIdeal N k)}) ⊆
            {x | x i = α}) ∧
      ((∃ α > 0, ∀ x ∈ D.positiveSteadyStates, x i = α) ↔
        ∃ α > 0, ∀ x ∈ zeroLocus ℝ (vanishingIdeal ℝ
            {x : S → ℝ | (∀ s, 0 < x s) ∧ x ∈ zeroLocus ℝ (steadyStateIdeal N k)}),
          connectedComponentIn (zeroLocus ℝ (vanishingIdeal ℝ
            {x : S → ℝ | (∀ s, 0 < x s) ∧ x ∈ zeroLocus ℝ (steadyStateIdeal N k)})) x ⊆
            {y | y i = α}) := by
  rw [← positiveSteadyStates_eq (K := ℝ) (k := k) (by simpa using hD)]
  exact ⟨exists_congr fun α => and_congr_right fun _ =>
      (forall_eq_iff_mem_vanishingIdeal D i α).1,
    exists_congr fun α => and_congr_right fun _ => (forall_eq_iff_mem_vanishingIdeal D i α).2.1,
    exists_congr fun α => and_congr_right fun _ => (forall_eq_iff_mem_vanishingIdeal D i α).2.2⟩

/-- **Sufficient conditions for absolute concentration robustness.** Let $N$ be a reaction
network with finitely many species $S$ and finitely many reactions, reaction $r$ turning the
complex $\mathrm{src}(r) \in \mathbb N^S$ into $\mathrm{prod}(r) \in \mathbb N^S$, with real
rate constants $k_r$; let $D$ be a concentration system on $S$ (a vector field on
$\mathbb R^S$, smooth at every nonnegative state, whose solutions starting in the nonnegative
orthant stay there while they exist) whose vector field is the mass-action field
$x \mapsto \sum_r k_r\, x^{\mathrm{src}(r)} (\mathrm{prod}(r) - \mathrm{src}(r))$, where
$x^{y} = \prod_s x_s^{y_s}$; let $I \subseteq \mathbb R[x_s : s \in S]$ be the steady-state
ideal, generated by the polynomials
$f_k(x)_s = \sum_r k_r\, x^{\mathrm{src}(r)} (\mathrm{prod}(r)_s - \mathrm{src}(r)_s)$; and let
$i \in S$ and $\alpha \in \mathbb R$. Suppose that one of the following holds:

1. $x_i - \alpha \in I$;
2. $x_i - \alpha$ lies in the saturation $I : (\prod_s x_s)^\infty$, that is,
   $(\prod_s x_s)^m (x_i - \alpha) \in I$ for some $m \ge 0$;
3. $g(x_i) \in I$ for some univariate real polynomial $g$ with no positive root other than
   $\alpha$.

Then every positive steady state of $D$, that is, every point $x$ with all coordinates positive
at which the vector field vanishes, has $x_i = \alpha$.

Source: García Puente et al. state this for positive rate constants and $\alpha > 0$, with
conclusion ACR in species $i$ and, in (3), an element of $I \cap \mathbb R[x_i]$ with a unique
positive root ([L. D. García Puente et al., *Absolute concentration robustness: Algebra and
geometry* (Definition 3.1, p. 8; Proposition 3.8, p. 9)][garciapuente2024absolute]); the version
for any real rate constants and any $\alpha \in \mathbb R$, with (3) asking only that $g$ have no
positive root other than $\alpha$, is derived here. -/
theorem forall_eq_of_sufficient {N : ReactionNetwork S ρ} {k : ρ → ℝ} {D : ConcentrationSystem S}
    (hD : D.field = N.massActionField k) {i : S} {α : ℝ}
    (h : X i - C α ∈ steadyStateIdeal N k ∨
      (∃ m : ℕ, (∏ s, X s) ^ m * (X i - C α) ∈ steadyStateIdeal N k) ∨
      ∃ g : Polynomial ℝ, Polynomial.aeval (X i) g ∈ steadyStateIdeal N k ∧
        ∀ t, 0 < t → g.IsRoot t → t = α) :
    ∀ x ∈ D.positiveSteadyStates, x i = α := by
  intro x hx
  have hx' : x ∈ zeroLocus ℝ (steadyStateIdeal N k) := by
    rw [positiveSteadyStates_eq (K := ℝ) (k := k) (by simpa using hD)] at hx
    exact hx.2
  rcases h with h | ⟨m, hm⟩ | ⟨g, hg, hgu⟩
  · simpa [sub_eq_zero] using hx' _ h
  · have hm' := hx' _ hm
    simp only [map_mul, map_pow, map_prod, aeval_X, map_sub, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply] at hm'
    have hprod : (∏ s, x s) ^ m ≠ 0 :=
      pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun s _ => (hx.1 s).ne')
    exact sub_eq_zero.1 ((mul_eq_zero.1 hm').resolve_left hprod)
  · have hg' := hx' _ hg
    rw [← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.coe_aeval_eq_eval] at hg'
    exact hgu _ (hx.1 i) hg'

/-- **Positive-value sufficient conditions for absolute concentration robustness.** Let $N$ be a
reaction network with finitely many species $S$ and finitely many reactions, reaction $r$ turning
the complex $\mathrm{src}(r) \in \mathbb N^S$ into $\mathrm{prod}(r) \in \mathbb N^S$, with real
rate constants $k_r$; let $D$ be a concentration system on $S$ (a vector field on $\mathbb R^S$,
smooth at every nonnegative state, whose solutions starting in the nonnegative orthant stay there
while they exist) whose vector field is the mass-action field
$x \mapsto \sum_r k_r\, x^{\mathrm{src}(r)} (\mathrm{prod}(r) - \mathrm{src}(r))$, where
$x^{y} = \prod_s x_s^{y_s}$; let $I \subseteq \mathbb R[x_s : s \in S]$ be the steady-state ideal,
generated by the polynomials
$f_k(x)_s = \sum_r k_r\, x^{\mathrm{src}(r)} (\mathrm{prod}(r)_s - \mathrm{src}(r)_s)$; and let
$i \in S$. Say that $D$ has ACR in species $i$ when, for some $\alpha > 0$, every positive steady
state $x$ of $D$ (a point with all coordinates positive at which the vector field vanishes) has
$x_i = \alpha$; this holds vacuously when there is no positive steady state. Suppose that one of the
following holds:

1. $x_i - \alpha \in I$ for some $\alpha > 0$;
2. for some $\alpha > 0$, $x_i - \alpha$ lies in the saturation $I : (\prod_s x_s)^\infty$, that
   is, $(\prod_s x_s)^m (x_i - \alpha) \in I$ for some $m \ge 0$;
3. $g(x_i) \in I$ for some univariate real polynomial $g$ with exactly one positive root.

Then $D$ has ACR in species $i$.

Source: García Puente et al. state this for positive rate constants in [L. D. García Puente et al.,
*Absolute concentration robustness: Algebra and geometry* (Definition 3.1, p. 8; Proposition 3.8,
p. 9)][garciapuente2024absolute]; the version for any real rate constants is derived here. -/
theorem acr_of_sufficient {N : ReactionNetwork S ρ} {k : ρ → ℝ} {D : ConcentrationSystem S}
    (hD : D.field = N.massActionField k) {i : S}
    (h : (∃ α > 0, X i - C α ∈ steadyStateIdeal N k) ∨
      (∃ α > 0, ∃ m : ℕ, (∏ s, X s) ^ m * (X i - C α) ∈ steadyStateIdeal N k) ∨
      ∃ g : Polynomial ℝ, Polynomial.aeval (X i) g ∈ steadyStateIdeal N k ∧
        ∃! t : ℝ, 0 < t ∧ g.IsRoot t) :
    ∃ α > 0, ∀ x ∈ D.positiveSteadyStates, x i = α := by
  rcases h with ⟨α, hα, h1⟩ | ⟨α, hα, h2⟩ | ⟨g, hg, t, ⟨ht, -⟩, huniq⟩
  · exact ⟨α, hα, forall_eq_of_sufficient hD (Or.inl h1)⟩
  · exact ⟨α, hα, forall_eq_of_sufficient hD (Or.inr (Or.inl h2))⟩
  · exact ⟨t, ht, forall_eq_of_sufficient hD (Or.inr (Or.inr ⟨g, hg,
      fun s hs hroot => huniq s ⟨hs, hroot⟩⟩))⟩

/-- **Real Rabinowitsch trick for the positive-restriction ideal.** Let $N$ be a reaction network
with finitely many species $S$ and finitely many reactions, reaction $r$ turning the complex
$\mathrm{src}(r) \in \mathbb N^S$ into $\mathrm{prod}(r) \in \mathbb N^S$; let $K$ be a field
with an algebra map $\iota : K \to \mathbb R$ (for instance $\mathbb Q$ or $\mathbb R$) and
$k_r \in K$; and let $D$ be a concentration system on $S$ (a vector field on $\mathbb R^S$,
smooth at every nonnegative state, whose solutions starting in the nonnegative orthant stay there
while they exist) whose vector field is the mass-action field
$x \mapsto \sum_r \iota(k_r)\, x^{\mathrm{src}(r)} (\mathrm{prod}(r) - \mathrm{src}(r))$, where
$x^{y} = \prod_s x_s^{y_s}$. Let $V_{\mathbb R}(J) \subseteq \mathbb R^{S \sqcup S}$, with points
written $(x; z)$, be the real zero set of the positive-restriction ideal $J(N, k)$, generated in
$K[x_s, z_s : s \in S]$ by the polynomials
$f_k(x)_s = \sum_r k_r\, x^{\mathrm{src}(r)} (\mathrm{prod}(r)_s - \mathrm{src}(r)_s)$ and
$x_s z_s^2 - 1$. Then the projection $(x; z) \mapsto x$ maps $V_{\mathbb R}(J)$ into the set of
positive steady states of $D$ (the points with all coordinates positive at which the vector
field vanishes) and onto it, and exactly $2^{|S|}$ points of $V_{\mathbb R}(J)$ lie over each
positive steady state.

Source: García Puente et al. state this for positive rational rate constants ([L. D. García
Puente et al., *Absolute concentration robustness: Algebra and geometry* (Lemma 3.20, p. 14)]
[garciapuente2024absolute]); the version for any field $K$ with an algebra map to $\mathbb R$
and any rate constants in $K$ is derived here. -/
theorem positiveRestrictionIdeal_projection {K : Type*} [Field K] [Algebra K ℝ]
    {N : ReactionNetwork S ρ} {k : ρ → K} {D : ConcentrationSystem S}
    (hD : D.field = N.massActionField fun r => algebraMap K ℝ (k r)) :
    MapsTo (fun p : S ⊕ S → ℝ => fun s => p (Sum.inl s))
        (zeroLocus ℝ (positiveRestrictionIdeal N k)) D.positiveSteadyStates ∧
      SurjOn (fun p : S ⊕ S → ℝ => fun s => p (Sum.inl s))
        (zeroLocus ℝ (positiveRestrictionIdeal N k)) D.positiveSteadyStates ∧
      ∀ x ∈ D.positiveSteadyStates,
        {p ∈ zeroLocus ℝ (positiveRestrictionIdeal N k) | (fun s => p (Sum.inl s)) = x}.encard =
          2 ^ Fintype.card S := by
  classical
  -- the points over a positive steady state `x`: `z_s = ± 1 / √(x_s)`
  let φ : (S → ℝ) → (S → Bool) → S ⊕ S → ℝ := fun x ε =>
    Sum.elim x fun s => (if ε s then 1 else -1) / Real.sqrt (x s)
  have hfib : ∀ x ∈ D.positiveSteadyStates,
      {p ∈ zeroLocus ℝ (positiveRestrictionIdeal N k) | (fun s => p (Sum.inl s)) = x} =
        range (φ x) := by
    intro x hx
    have hsq : ∀ s, Real.sqrt (x s) ^ 2 = x s := fun s => Real.sq_sqrt (hx.1 s).le
    have hne : ∀ s, Real.sqrt (x s) ≠ 0 := fun s => (Real.sqrt_pos.2 (hx.1 s)).ne'
    ext p
    simp only [mem_ofPred_eq, mem_zeroLocus_positiveRestrictionIdeal, mem_range]
    constructor
    · rintro ⟨⟨-, hz⟩, hpx⟩
      have hpx' : ∀ s, p (Sum.inl s) = x s := fun s => congrFun hpx s
      refine ⟨fun s => decide (0 < p (Sum.inr s)), funext fun v => ?_⟩
      rcases v with s | s
      · simp [φ, hpx']
      · have hpos : 0 < 1 / Real.sqrt (x s) := one_div_pos.2 (Real.sqrt_pos.2 (hx.1 s))
        have hzs : p (Sum.inr s) ^ 2 = (1 / Real.sqrt (x s)) ^ 2 := by
          rw [div_pow, hsq, one_pow, eq_div_iff (hx.1 s).ne', mul_comm, ← hpx' s, hz s]
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hzs with h | h
        · simp [φ, h, hx.1 s]
        · simp [φ, h, not_lt.2 (Real.sqrt_nonneg (x s)), neg_div]
    · rintro ⟨ε, rfl⟩
      refine ⟨⟨?_, fun s => ?_⟩, rfl⟩
      · have := hx.2
        rw [hD] at this
        simpa [φ] using this
      · simp only [φ, Sum.elim_inl, Sum.elim_inr, div_pow, hsq]
        split_ifs <;> field_simp [(hx.1 s).ne']
  have hinj : ∀ x ∈ D.positiveSteadyStates, Function.Injective (φ x) := by
    intro x hx ε ε' h
    funext s
    have hs := congrFun h (Sum.inr s)
    simp only [φ, Sum.elim_inr] at hs
    have hne : Real.sqrt (x s) ≠ 0 := (Real.sqrt_pos.2 (hx.1 s)).ne'
    rw [div_left_inj₀ hne] at hs
    cases hε : ε s <;> cases hε' : ε' s <;> simp_all <;> norm_num at hs
  refine ⟨fun p hp => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [mem_zeroLocus_positiveRestrictionIdeal] at hp
    refine ⟨fun s => ?_, ?_⟩
    · by_contra hneg
      have := hp.2 s
      nlinarith [sq_nonneg (p (Sum.inr s)), not_lt.1 hneg]
    · rw [hD]
      exact hp.1
  · have hmem : φ x (fun _ => true) ∈
        {p ∈ zeroLocus ℝ (positiveRestrictionIdeal N k) | (fun s => p (Sum.inl s)) = x} := by
      rw [hfib x hx]
      exact mem_range_self _
    exact ⟨_, hmem.1, hmem.2⟩
  · rw [hfib x hx, (hinj x hx).encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fun,
      Fintype.card_bool]
    push_cast
    rfl

/-- **Real-radical membership forces absolute concentration robustness.** Let $N$ be a reaction
network with finitely many species $S$ and finitely many reactions, reaction $r$ turning the
complex $\mathrm{src}(r) \in \mathbb N^S$ into $\mathrm{prod}(r) \in \mathbb N^S$; let $K$ be a
field with an algebra map $\iota : K \to \mathbb R$ (for instance $\mathbb Q$ or $\mathbb R$)
and $k_r \in K$; and let $D$ be a concentration system on $S$ (a vector field on $\mathbb R^S$,
smooth at every nonnegative state, whose solutions starting in the nonnegative orthant stay there
while they exist) whose vector field is the mass-action field
$x \mapsto \sum_r \iota(k_r)\, x^{\mathrm{src}(r)} (\mathrm{prod}(r) - \mathrm{src}(r))$, where
$x^{y} = \prod_s x_s^{y_s}$. Let $J \subseteq K[x_s, z_s : s \in S]$ be the
positive-restriction ideal, generated by the polynomials
$f_k(x)_s = \sum_r k_r\, x^{\mathrm{src}(r)} (\mathrm{prod}(r)_s - \mathrm{src}(r)_s)$ and
$x_s z_s^2 - 1$, and let $i \in S$ and $\alpha \in K$. If $x_i - \alpha$ lies in the real
radical of $J$, that is, $(x_i - \alpha)^{2m} + \sigma \in J$ for some $m \ge 0$ and some sum of
squares $\sigma$ of polynomials of $K[x_s, z_s : s \in S]$, then every positive steady state of
$D$, that is, every point $x$ with all coordinates positive at which the vector field vanishes,
has $x_i = \iota(\alpha)$.

Source: García Puente et al. state this for $K = \mathbb Q$, positive rate constants and
$\alpha > 0$ ([L. D. García Puente et al., *Absolute concentration robustness: Algebra and
geometry* (Definition 3.6, p. 9; Proposition 3.22, implication (3) ⇒ (1), p. 14)]
[garciapuente2024absolute]); the version for any such field $K$, any rate constants in $K$ and any
$\alpha \in K$ is derived here. -/
theorem forall_eq_of_mem_realRadical {K : Type*} [Field K] [Algebra K ℝ]
    {N : ReactionNetwork S ρ} {k : ρ → K} {D : ConcentrationSystem S}
    (hD : D.field = N.massActionField fun r => algebraMap K ℝ (k r)) {i : S} {α : K}
    (h : ∃ m : ℕ, ∃ σ : MvPolynomial (S ⊕ S) K, IsSumSq σ ∧
      (X (Sum.inl i) - C α) ^ (2 * m) + σ ∈ positiveRestrictionIdeal N k) :
    ∀ x ∈ D.positiveSteadyStates, x i = algebraMap K ℝ α := by
  obtain ⟨m, σ, hσ, hmem⟩ := h
  intro x hx
  obtain ⟨p, hp, rfl⟩ := (positiveRestrictionIdeal_projection hD).2.1 hx
  have h0 := hp _ hmem
  simp only [map_add, map_pow, map_sub, aeval_X, aeval_C] at h0
  have hσ' : 0 ≤ aeval p σ := (hσ.map (aeval p).toRingHom).nonneg
  have hpow : 0 ≤ (p (Sum.inl i) - algebraMap K ℝ α) ^ (2 * m) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hz : (p (Sum.inl i) - algebraMap K ℝ α) ^ (2 * m) = 0 := by linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp at hz
  · exact sub_eq_zero.1 ((pow_eq_zero_iff (by omega)).1 hz)

/-- **Membership in a component of the positive-restriction ideal forces ACR.** Let $N$ be a
reaction network with finitely many species $S$ and finitely many reactions, reaction $r$ turning
the complex $\mathrm{src}(r) \in \mathbb N^S$ into $\mathrm{prod}(r) \in \mathbb N^S$; let $K$ be a
field with an algebra map $\iota : K \to \mathbb R$ (for instance $\mathbb Q$ or $\mathbb R$) and
$k_r \in K$; and let $D$ be a concentration system on $S$ (a vector field on $\mathbb R^S$, smooth
at every nonnegative state, whose solutions starting in the nonnegative orthant stay there while
they exist) whose vector field is the mass-action field
$x \mapsto \sum_r \iota(k_r)\, x^{\mathrm{src}(r)} (\mathrm{prod}(r) - \mathrm{src}(r))$, where
$x^{y} = \prod_s x_s^{y_s}$. Let $J \subseteq K[x_s, z_s : s \in S]$ be the positive-restriction
ideal, generated by the polynomials
$f_k(x)_s = \sum_r k_r\, x^{\mathrm{src}(r)} (\mathrm{prod}(r)_s - \mathrm{src}(r)_s)$ and
$x_s z_s^2 - 1$, and suppose that $J = Q_1 \cap Q_2$ for ideals $Q_1$, $Q_2$ of
$K[x_s, z_s : s \in S]$ where $Q_2$ has no real zero. Let $i \in S$ and $\alpha \in K$ with
$x_i - \alpha \in Q_1$. Then every positive steady state of $D$, that is, every point $x$ with all
coordinates positive at which the vector field vanishes, has $x_i = \iota(\alpha)$.

Source: García Puente et al. state this, as the "if" direction of their Theorem 3.28, for positive
rational rate constants and $\alpha > 0$, under the further hypotheses that $Q_1$ is the
intersection of finitely many ideals with real zeros, each prime over $\mathbb R$ with a
non-singular real zero ([L. D. García Puente et al., *Absolute concentration robustness: Algebra
and geometry* (Theorem 3.28, p. 16)][garciapuente2024absolute]); the version without these
hypotheses, for rate constants in $K$, is derived here. -/
theorem forall_eq_of_mem_of_eq_inf {K : Type*} [Field K] [Algebra K ℝ]
    {N : ReactionNetwork S ρ} {k : ρ → K} {D : ConcentrationSystem S}
    (hD : D.field = N.massActionField fun r => algebraMap K ℝ (k r))
    {Q₁ Q₂ : Ideal (MvPolynomial (S ⊕ S) K)} (hJ : positiveRestrictionIdeal N k = Q₁ ⊓ Q₂)
    (hQ₂ : zeroLocus ℝ Q₂ = ∅) {i : S} {α : K} (hmem : X (Sum.inl i) - C α ∈ Q₁) :
    ∀ x ∈ D.positiveSteadyStates, x i = algebraMap K ℝ α := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := (positiveRestrictionIdeal_projection hD).2.1 hx
  have hp₁ : p ∈ zeroLocus ℝ Q₁ := by
    rw [mem_zeroLocus_iff]
    intro f hf
    by_contra hf0
    obtain ⟨g, hg, hg0⟩ : ∃ g ∈ Q₂, aeval p g ≠ 0 := by
      by_contra! h
      have hp₂ : p ∈ zeroLocus ℝ Q₂ := mem_zeroLocus_iff.2 h
      rw [hQ₂] at hp₂
      exact hp₂
    have hfg : f * g ∈ positiveRestrictionIdeal N k := by
      rw [hJ]
      exact Ideal.mem_inf.2 ⟨Ideal.mul_mem_right _ _ hf, Ideal.mul_mem_left _ _ hg⟩
    have h0 := mem_zeroLocus_iff.1 hp _ hfg
    rw [map_mul] at h0
    exact mul_ne_zero hf0 hg0 h0
  have h0 := mem_zeroLocus_iff.1 hp₁ _ hmem
  simp only [map_sub, aeval_X, aeval_C] at h0
  exact sub_eq_zero.1 h0

/-- **Gröbner test in the decidable case.** Let $N$ be a reaction network with finitely many species
$S$ and finitely many reactions, reaction $r$ turning the complex $\mathrm{src}(r) \in \mathbb N^S$
into $\mathrm{prod}(r) \in \mathbb N^S$; let $K$ be a field with an algebra map
$\iota : K \to \mathbb R$ (for instance $\mathbb Q$ or $\mathbb R$) and $k_r \in K$; and let $D$ be
a concentration system on $S$ (a vector field on $\mathbb R^S$, smooth at every nonnegative state,
whose solutions starting in the nonnegative orthant stay there while they exist) whose vector field
is the mass-action field
$x \mapsto \sum_r \iota(k_r)\, x^{\mathrm{src}(r)} (\mathrm{prod}(r) - \mathrm{src}(r))$, where
$x^{y} = \prod_s x_s^{y_s}$. Let $J \subseteq K[x_s, z_s : s \in S]$ be the positive-restriction
ideal, generated by the polynomials
$f_k(x)_s = \sum_r k_r\, x^{\mathrm{src}(r)} (\mathrm{prod}(r)_s - \mathrm{src}(r)_s)$ and
$x_s z_s^2 - 1$, and suppose that $J = Q_1 \cap Q_2$ for ideals $Q_1$, $Q_2$ of
$K[x_s, z_s : s \in S]$ where $Q_2$ has no real zero. Let $G$ be a Gröbner basis of $Q_1$ for a
monomial order: $G \subseteq Q_1$, and the leading monomial of every nonzero element of $Q_1$ is
divisible by the leading monomial of some nonzero element of $G$. Let $i \in S$ and $\alpha \in K$.
Then there are polynomials $q_b$, one for each nonzero $b \in G$ and finitely many of them nonzero,
and a polynomial $r$ no monomial of which is divisible by the leading monomial of any nonzero
element of $G$, such that $x_i - \alpha = \sum_b q_b\, b + r$, $x_i - \alpha \in Q_1$ if and only if
$r = 0$, and, if $r = 0$, every positive steady state of $D$, that is, every point $x$ with all
coordinates positive at which the vector field vanishes, has $x_i = \iota(\alpha)$.

Source: García Puente et al. state the "if" direction of their Theorem 3.28, that $x_i - \alpha \in
Q_1$ forces this, for positive rational rate constants and $\alpha > 0$ under the further
hypotheses of that theorem ([L. D. García Puente et al., *Absolute concentration robustness:
Algebra and geometry* (Theorem 3.28, p. 16)][garciapuente2024absolute]). That membership in
$Q_1$ is tested with a Gröbner basis is stated on the ATLAS roadmap page *Ideal-theoretic
characterization of absolute concentration robustness*. The division by the nonzero elements of
$G$, the test for its remainder and the version without the further hypotheses are derived
here. -/
theorem exists_reduced_remainder_of_isGroebnerBasis {K : Type*} [Field K] [Algebra K ℝ]
    {N : ReactionNetwork S ρ} {k : ρ → K} {D : ConcentrationSystem S}
    (hD : D.field = N.massActionField fun r => algebraMap K ℝ (k r))
    {Q₁ Q₂ : Ideal (MvPolynomial (S ⊕ S) K)} (hJ : positiveRestrictionIdeal N k = Q₁ ⊓ Q₂)
    (hQ₂ : zeroLocus ℝ Q₂ = ∅) {m : MonomialOrder (S ⊕ S)}
    {G : Set (MvPolynomial (S ⊕ S) K)}
    (hG : MathlibExt.RingTheory.MvPolynomial.GroebnerBasis.IsGroebnerBasis m G Q₁) (i : S)
    (α : K) :
    ∃ (q : ↥(G \ {0}) →₀ MvPolynomial (S ⊕ S) K) (r : MvPolynomial (S ⊕ S) K),
      X (Sum.inl i) - C α =
          Finsupp.linearCombination _ (fun b : ↥(G \ {0}) ↦ (b : MvPolynomial (S ⊕ S) K)) q + r ∧
        (∀ c ∈ r.support, ∀ b ∈ G \ {0}, ¬ m.degree b ≤ c) ∧
        (X (Sum.inl i) - C α ∈ Q₁ ↔ r = 0) ∧
        (r = 0 → ∀ x ∈ D.positiveSteadyStates, x i = algebraMap K ℝ α) := by
  -- The division by the nonzero elements of `G` is adapted from the proof of
  -- `IsGroebnerBasis.span_eq` in `MathlibExt.RingTheory.MvPolynomial.GroebnerBasis`.
  have hunit : ∀ b ∈ G \ {0}, IsUnit (m.leadingCoeff b) := fun b hb =>
    (m.leadingCoeff_ne_zero_iff.2 hb.2).isUnit
  have hG' : MathlibExt.RingTheory.MvPolynomial.GroebnerBasis.IsGroebnerBasis m (G \ {0}) Q₁ := by
    refine ⟨fun b hb => hG.1 hb.1, fun f hf hf0 => ?_⟩
    obtain ⟨g, hgG, hg0, hgf⟩ := hG.2 f hf hf0
    exact ⟨g, ⟨hgG, hg0⟩, hg0, hgf⟩
  obtain ⟨q, r, hdiv, -, hr⟩ := m.div_set hunit (X (Sum.inl i) - C α)
  have htest := hG'.mem_iff_remainder_eq_zero m _ q r hdiv hr
  exact ⟨q, r, hdiv, hr, htest, fun hr0 => forall_eq_of_mem_of_eq_inf hD hJ hQ₂ (htest.2 hr0)⟩

/-- **Absolute concentration robustness not detected by the steady-state ideal.** Consider the
reaction network with species $A$, $B$ (indices $0$, $1$) and the reactions $B \to A$ and
$2A + B \to A + 2B$ (indices $0$, $1$), with positive rate constants $k_0$, $k_1$ and
mass-action equations $\dot x_A = -\dot x_B = x_B (k_0 - k_1 x_A^2)$, and let $D$ be a
concentration system on $\{A, B\}$ (a vector field on $\mathbb R^2$, smooth at every nonnegative
state, whose solutions starting in the nonnegative orthant stay there while they exist) with
this vector field. Then $D$ has static ACR in $A$ with value $\sqrt{k_0 / k_1}$: $D$ has a
positive steady state (a point with both coordinates positive at which the vector field
vanishes), and every positive steady state has $x_A = \sqrt{k_0 / k_1}$. Yet the steady-state
ideal $I = \langle x_B (k_0 - k_1 x_A^2), -x_B (k_0 - k_1 x_A^2) \rangle \subseteq
\mathbb R[x_A, x_B]$ contains no polynomial $x_A - \alpha$ and no polynomial
$(x_A x_B)^m (x_A - \alpha)$, for any $\alpha \in \mathbb R$ and $m \ge 0$, and the only
polynomial $g(x_A)$ in $I$, for $g$ a univariate real polynomial, is the zero polynomial.

Source: García Puente et al. state that this network has ACR in $A$ with value
$\sqrt{k_0 / k_1}$ and that its steady-state ideal contains no nonzero univariate polynomial; they
state the property about $(x_A x_B)^m (x_A - \alpha)$ only for $\alpha > 0$, in the form that the
saturation of the steady-state ideal by $x_A x_B$ contains no polynomial $x_A - \alpha$ with
$\alpha > 0$ ([L. D. García Puente et al., *Absolute concentration robustness: Algebra and
geometry* (Example 2.9, p. 5; Example 3.10, p. 10)][garciapuente2024absolute]); its version for
every real $\alpha$ is derived here. -/
theorem acr_without_sufficient_conditions {N : ReactionNetwork (Fin 2) (Fin 2)}
    (hsrc : N.src = ![![0, 1], ![2, 1]]) (hprod : N.prod = ![![1, 0], ![1, 2]])
    {k : Fin 2 → ℝ} (hk : ∀ r, 0 < k r) {D : ConcentrationSystem (Fin 2)}
    (hD : D.field = N.massActionField k) :
    D.IsStaticACR 0 (Real.sqrt (k 0 / k 1)) ∧
      (∀ α : ℝ, X 0 - C α ∉ steadyStateIdeal N k) ∧
      (∀ (α : ℝ) (m : ℕ), (∏ s, X s) ^ m * (X 0 - C α) ∉ steadyStateIdeal N k) ∧
      ∀ g : Polynomial ℝ, Polynomial.aeval (X 0) g ∈ steadyStateIdeal N k → g = 0 := by
  -- the mass-action field of the network
  have hf0 : ∀ x : Fin 2 → ℝ, N.massActionField k x 0 = x 1 * (k 0 - k 1 * x 0 ^ 2) := by
    intro x
    simp [ReactionNetwork.massActionField, hsrc, hprod, Fin.sum_univ_two, Fin.prod_univ_two]
    ring
  have hf1 : ∀ x : Fin 2 → ℝ, N.massActionField k x 1 = -(x 1 * (k 0 - k 1 * x 0 ^ 2)) := by
    intro x
    simp [ReactionNetwork.massActionField, hsrc, hprod, Fin.sum_univ_two, Fin.prod_univ_two]
    ring
  have hfield : ∀ x : Fin 2 → ℝ, N.massActionField k x = 0 ↔ x 1 * (k 0 - k 1 * x 0 ^ 2) = 0 := by
    intro x
    rw [funext_iff, Fin.forall_fin_two, hf0, hf1, Pi.zero_apply, Pi.zero_apply, neg_eq_zero,
      and_self]
  have hzero : ∀ x : Fin 2 → ℝ, x 1 * (k 0 - k 1 * x 0 ^ 2) = 0 →
      x ∈ zeroLocus ℝ (steadyStateIdeal N k) := fun x hx =>
    (mem_zeroLocus_steadyStateIdeal (K := ℝ) N k x).2 (by simpa using (hfield x).2 hx)
  have hc : 0 < k 0 / k 1 := div_pos (hk 0) (hk 1)
  have hsqrt : k 1 * Real.sqrt (k 0 / k 1) ^ 2 = k 0 := by
    rw [Real.sq_sqrt hc.le]
    field_simp [(hk 1).ne']
  refine ⟨⟨Real.sqrt_pos.2 hc, ⟨![Real.sqrt (k 0 / k 1), 1], ?_, ?_⟩, fun x hx => ?_⟩, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact Real.sqrt_pos.2 hc
    · exact one_pos
  · rw [hD, hfield]
    simp [hsqrt]
  · have h2 := hx.2
    rw [hD, hfield] at h2
    have hx1 := (hx.1 1).ne'
    have hsq : x 0 ^ 2 = Real.sqrt (k 0 / k 1) ^ 2 := by
      rw [Real.sq_sqrt hc.le]
      field_simp [(hk 1).ne']
      have := (mul_eq_zero.1 h2).resolve_left hx1
      linarith
    exact (sq_eq_sq₀ (hx.1 0).le (Real.sqrt_nonneg _)).1 hsq
  · intro α hα
    have := hzero ![α + 1, 0] (by simp) _ hα
    simp at this
  · intro α m hα
    -- one of `±√(k₀/k₁)` differs from `α`
    obtain ⟨β, hβ, hβα⟩ : ∃ β : ℝ, k 1 * β ^ 2 = k 0 ∧ β ≠ α := by
      by_cases h : Real.sqrt (k 0 / k 1) = α
      · refine ⟨-Real.sqrt (k 0 / k 1), by rw [neg_sq]; exact hsqrt, fun h' => ?_⟩
        have := Real.sqrt_pos.2 hc
        linarith
      · exact ⟨_, hsqrt, h⟩
    have hβ0 : β ≠ 0 := by
      rintro rfl
      simp at hβ
      exact (hk 0).ne' hβ.symm
    have := hzero ![β, 1] (by simp [hβ]) _ hα
    simp [Fin.prod_univ_two, hβ0, sub_eq_zero, hβα] at this
  · intro g hg
    refine Polynomial.funext fun u => ?_
    have := hzero ![u, 0] (by simp) _ hg
    rw [← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.coe_aeval_eq_eval] at this
    simpa using this

end Domains.Biology.Dynamics.ACRIdealCharacterization
