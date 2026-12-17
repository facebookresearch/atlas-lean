/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Subjective expected utility and ambiguity preferences

Savage, Anscombe–Aumann, Schmeidler (Choquet), Gilboa–Schmeidler (maxmin),
Maccheroni–Marinacci–Rustichini (variational) and Wakker–Tversky (cumulative prospect theory)
representation theorems.

## References

* L. J. Savage, The Foundations of Statistics, Wiley, 1954; 2nd rev. ed., Dover, 1972
* P. C. Fishburn, Utility Theory for Decision Making, Wiley, 1970
* G. Frahm and L. Hartmann, Some notes on Savage's representation theorem, Theory and
  Decision 98(1) (2025), 85–93, https://doi.org/10.1007/s11238-024-10003-1
* F. J. Anscombe and R. J. Aumann, A definition of subjective probability, The Annals of
  Mathematical Statistics 34(1) (1963), 199–205, https://doi.org/10.1214/aoms/1177704255
* D. Schmeidler, Subjective probability and expected utility without additivity,
  Econometrica 57(3) (1989), 571–587, https://doi.org/10.2307/1911053
* I. Gilboa and D. Schmeidler, Maxmin expected utility with non-unique prior, Journal of
  Mathematical Economics 18(2) (1989), 141–153, https://doi.org/10.1016/0304-4068(89)90018-9
* F. Maccheroni, M. Marinacci and A. Rustichini, Ambiguity aversion, robustness, and the
  variational representation of preferences, Econometrica 74(6) (2006), 1447–1498,
  https://doi.org/10.1111/j.1468-0262.2006.00716.x
* A. Tversky and D. Kahneman, Advances in prospect theory: cumulative representation of
  uncertainty, Journal of Risk and Uncertainty 5(4) (1992), 297–323,
  https://doi.org/10.1007/bf00122574
* P. Wakker and A. Tversky, An axiomatization of cumulative prospect theory, Journal of Risk
  and Uncertainty 7(2) (1993), 147–175, https://doi.org/10.1007/bf01065812
-/

set_option autoImplicit false

namespace WantedExt.Economics.SubjectiveAmbiguityPreferencesWanted

open MeasureTheory

-- R is complete and transitive on the elements of D.
private def IsWeakOrderOn {A : Type*} (D : Set A) (R : A → A → Prop) : Prop :=
  (∀ f ∈ D, ∀ g ∈ D, R f g ∨ R g f) ∧
    ∀ f ∈ D, ∀ g ∈ D, ∀ h ∈ D, R f g → R g h → R f h

-- The asymmetric part of R.
private def StrictPref {A : Type*} (R : A → A → Prop) (f g : A) : Prop :=
  R f g ∧ ¬ R g f

-- The symmetric part of R.
private def Indiff {A : Type*} (R : A → A → Prop) (f g : A) : Prop :=
  R f g ∧ R g f

/-! ### Savage model -/

open Classical in
-- The Savage act equal to f on the event A and to g off A.
private noncomputable def splice {S X : Type*} (A : Set S) (f g : S → X) : S → X :=
  fun s => if s ∈ A then f s else g s

-- Conditional preference given A: f spliced on A with h beats g spliced on A with h, for all h.
private def CondPref {S X : Type*} (R : (S → X) → (S → X) → Prop) (A : Set S) (f g : S → X) :
    Prop :=
  ∀ h : S → X, R (splice A f h) (splice A g h)

-- A is null: every two acts are conditionally indifferent given A.
private def IsNullEvent {S X : Type*} (R : (S → X) → (S → X) → Prop) (A : Set S) : Prop :=
  ∀ f g : S → X, CondPref R A f g ∧ CondPref R A g f

-- P is a finitely additive probability on the family ev (used for algebras ev).
private def IsFAProb {S : Type*} (ev : Set (Set S)) (P : Set S → ℝ) : Prop :=
  (∀ A ∈ ev, 0 ≤ P A) ∧ P Set.univ = 1 ∧
    ∀ A ∈ ev, ∀ B ∈ ev, Disjoint A B → P (A ∪ B) = P A + P B

-- μ is convex-ranged.
private def IsConvexRanged {S : Type*} (μ : Set S → ℝ) : Prop :=
  ∀ A : Set S, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∃ B ⊆ A, μ B = a * μ A

-- Integral of a finite-range function: the sum over values c of c times the mass of the
-- level set of c.
private noncomputable def simpleIntegral {S : Type*} (P : Set S → ℝ) (φ : S → ℝ) : ℝ :=
  ∑ᶠ c : ℝ, c * P (φ ⁻¹' {c})

-- Integral of a bounded function: the supremum of integrals of finite-range minorants.
private noncomputable def boundedIntegral {S : Type*} (μ : Set S → ℝ) (φ : S → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ ψ : S → ℝ, (Set.range ψ).Finite ∧ (∀ s, ψ s ≤ φ s) ∧
    r = simpleIntegral μ ψ}

-- Savage's postulates P1–P7 (Savage 1954, Sections 5.3–5.4).
private structure SavageAxioms {S X : Type*} (R : (S → X) → (S → X) → Prop) : Prop where
  -- P1: weak order.
  p1 : IsWeakOrderOn Set.univ R
  -- P2: sure-thing principle.
  p2 : ∀ (f g h h' : S → X) (A : Set S),
    R (splice A f h) (splice A g h) ↔ R (splice A f h') (splice A g h')
  -- P3: conditional ranking of consequences on non-null events.
  p3 : ∀ A : Set S, ¬ IsNullEvent R A → ∀ x y : X,
    (CondPref R A (fun _ => x) (fun _ => y) ↔ R (fun _ => x) (fun _ => y))
  -- P4: comparative likelihood does not depend on the stakes.
  p4 : ∀ (A B : Set S) (x y x' y' : X),
    StrictPref R (fun _ => x) (fun _ => y) → StrictPref R (fun _ => x') (fun _ => y') →
    (R (splice A (fun _ => x) (fun _ => y)) (splice B (fun _ => x) (fun _ => y)) ↔
      R (splice A (fun _ => x') (fun _ => y')) (splice B (fun _ => x') (fun _ => y')))
  -- P5: nondegeneracy.
  p5 : ∃ x y : X, StrictPref R (fun _ => x) (fun _ => y)
  -- P6: small-event continuity.
  p6 : ∀ f g : S → X, StrictPref R f g → ∀ x : X, ∃ (n : ℕ) (A : Fin n → Set S),
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (⋃ i, A i) = Set.univ ∧
    ∀ i, StrictPref R (splice (A i) (fun _ => x) f) g ∧
      StrictPref R f (splice (A i) (fun _ => x) g)
  -- P7: dominance on events.
  p7 : ∀ (A : Set S) (f g : S → X),
    ((∀ s ∈ A, CondPref R A f (fun _ => g s)) → CondPref R A f g) ∧
    ((∀ s ∈ A, CondPref R A (fun _ => g s) f) → CondPref R A g f)

-- (u, μ) is a subjective expected utility representation of R.
private def IsSEURep {S X : Type*} (R : (S → X) → (S → X) → Prop) (u : X → ℝ)
    (μ : Set S → ℝ) : Prop :=
  BddAbove (Set.range u) ∧ BddBelow (Set.range u) ∧ IsFAProb Set.univ μ ∧
    ∀ f g : S → X, R f g ↔ boundedIntegral μ (u ∘ g) ≤ boundedIntegral μ (u ∘ f)

-- Savage's representation class: μ convex-ranged and u nonconstant.
private def IsSavageRep {S X : Type*} (R : (S → X) → (S → X) → Prop) (u : X → ℝ)
    (μ : Set S → ℝ) : Prop :=
  IsSEURep R u μ ∧ IsConvexRanged μ ∧ ∃ x y : X, u x ≠ u y

/-- **Savage's subjective expected utility theorem.** Let $S$ be a nonempty set of states
(every subset of $S$ is an event) and $X$ a nonempty set of consequences. An *act* is any
function $f\colon S \to X$; each $x \in X$ also denotes the constant act $s \mapsto x$. For
acts $f, g$ and an event $A$, $f_A g$ is the act equal to $f$ on $A$ and to $g$ on
$S \setminus A$. Let $\succsim$ be a binary relation on acts, with asymmetric part $f \succ g$
($f \succsim g$ and not $g \succsim f$). For an event $A$ write $f \succsim_A g$ if
$f_A h \succsim g_A h$ for every act $h$; $A$ is *null* if $f \succsim_A g$ for all acts
$f, g$. The postulates are:

- **P1** $\succsim$ is complete and transitive;
- **P2** $f_A h \succsim g_A h \iff f_A h' \succsim g_A h'$ for all acts $f, g, h, h'$ and
  every event $A$;
- **P3** $x \succsim_A y \iff x \succsim y$ for every non-null event $A$ and all
  $x, y \in X$;
- **P4** $x_A y \succsim x_B y \iff x'_A y' \succsim x'_B y'$ for all events $A, B$ and all
  $x, y, x', y' \in X$ with $x \succ y$ and $x' \succ y'$;
- **P5** $x \succ y$ for some $x, y \in X$;
- **P6** for all acts $f, g$ with $f \succ g$ and every $x \in X$ there are finitely many
  pairwise disjoint events $A_1, \dots, A_n$ with union $S$ such that $x_{A_i} f \succ g$ and
  $f \succ x_{A_i} g$ for every $i$;
- **P7** for every event $A$ and all acts $f, g$: if $f \succsim_A g(s)$ for every $s \in A$,
  then $f \succsim_A g$; and if $g(s) \succsim_A f$ for every $s \in A$, then
  $g \succsim_A f$.

A *finitely additive probability* on $S$ is a function $\mu$ on the subsets of $S$ with
$\mu \ge 0$, $\mu(S) = 1$ and $\mu(A \cup B) = \mu(A) + \mu(B)$ for disjoint $A, B$; it is
*convex-ranged* if for every event $A$ and every $a \in [0,1]$ some event $B \subseteq A$ has
$\mu(B) = a\,\mu(A)$. For bounded $\varphi\colon S \to \mathbb{R}$, $\int \varphi\,d\mu$ is the
supremum, over all $\psi\colon S \to \mathbb{R}$ with finitely many values and $\psi \le
\varphi$, of $\sum_{c} c\,\mu(\{s : \psi(s) = c\})$, the sum running over the values $c$ of
$\psi$. A *Savage representation* of $\succsim$ is a pair $(u, \mu)$ of a bounded function
$u\colon X \to \mathbb{R}$ taking at least two values and a convex-ranged finitely additive
probability $\mu$ on $S$ such that $f \succsim g \iff \int u \circ f\,d\mu \ge
\int u \circ g\,d\mu$ for all acts $f, g$. Savage (1954, Sections 5.3 and 5.4; not read;
unverified) states that P1–P6 give a subjective expected utility representation of $\succsim$ on
acts with finitely many values and that P7 extends it to all acts, and Fishburn (1970,
Section 14.1; not read; unverified) states that P1–P7 force the utility to be bounded. The
statement to prove here: $\succsim$ satisfies P1–P7 if and only if it has a Savage
representation; and if $(u, \mu)$ is a Savage representation, then every Savage representation
$(u', \mu')$ has $\mu' = \mu$ and $u' = a u + b$ for some real $a > 0$ and $b$, and an event $A$
is null if and only if $\mu(A) = 0$.

Sources: Leonard J. Savage, *The Foundations of Statistics*, Wiley, 1954; 2nd rev. ed., Dover,
1972, Section 5.3 (postulates P1–P6 and the representation for acts with finitely many values),
Section 5.4 (postulate P7 and the extension to all acts) and 2nd ed., p. 80 (boundedness of
utility) (not read; unverified); Peter C. Fishburn, *Utility Theory for Decision Making*, Wiley,
1970, Chapter 14, Section 14.1 (boundedness of $u$ under Savage's postulates) (not read;
unverified). These places in Savage and Fishburn are the ones given in Gabriel Frahm and Lorenz
Hartmann, *Some notes on Savage's representation theorem*, Theory and Decision 98(1), 2025,
pp. 85–93, https://doi.org/10.1007/s11238-024-10003-1, Section 2. -/
public theorem_wanted savage_subjective_expected_utility {S X : Type*} [Nonempty S]
    [Nonempty X] (R : (S → X) → (S → X) → Prop) :
    (SavageAxioms R ↔ ∃ (u : X → ℝ) (μ : Set S → ℝ), IsSavageRep R u μ) ∧
      ∀ (u : X → ℝ) (μ : Set S → ℝ), IsSavageRep R u μ →
        (∀ (u' : X → ℝ) (μ' : Set S → ℝ), IsSavageRep R u' μ' →
          μ' = μ ∧ ∃ a b : ℝ, 0 < a ∧ ∀ x, u' x = a * u x + b) ∧
        ∀ A : Set S, IsNullEvent R A ↔ μ A = 0

/-! ### Anscombe–Aumann model -/

-- ev is an algebra of subsets of S.
private def IsAlgebra {S : Type*} (ev : Set (Set S)) : Prop :=
  Set.univ ∈ ev ∧ (∀ A ∈ ev, Aᶜ ∈ ev) ∧ ∀ A ∈ ev, ∀ B ∈ ev, A ∪ B ∈ ev

-- p is a simple lottery: nonnegative, vanishing off a finite set on which it sums to one.
private def IsSimpleLottery {X : Type*} (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∃ t : Finset X, (∀ x ∉ t, p x = 0) ∧ ∑ x ∈ t, p x = 1

-- An Anscombe–Aumann act: lottery-valued, finitely many values, each preimage in ev.
private def IsAAAct {S X : Type*} (ev : Set (Set S)) (f : S → X → ℝ) : Prop :=
  (∀ s, IsSimpleLottery (f s)) ∧ (Set.range f).Finite ∧ ∀ p : X → ℝ, f ⁻¹' {p} ∈ ev

-- The set of Anscombe–Aumann acts.
private def AAActs {S X : Type*} (ev : Set (Set S)) : Set (S → X → ℝ) :=
  {f | IsAAAct ev f}

-- Statewise mixture a f + (1 - a) g of acts.
private def mixAct {S X : Type*} (a : ℝ) (f g : S → X → ℝ) : S → X → ℝ :=
  fun s x => a * f s x + (1 - a) * g s x

-- U is a nonconstant affine utility on simple lotteries.
private def IsNonconstantAffine {X : Type*} (U : (X → ℝ) → ℝ) : Prop :=
  (∀ p q : X → ℝ, IsSimpleLottery p → IsSimpleLottery q → ∀ a ∈ Set.Icc (0 : ℝ) 1,
    U (fun x => a * p x + (1 - a) * q x) = a * U p + (1 - a) * U q) ∧
  ∃ p q : X → ℝ, IsSimpleLottery p ∧ IsSimpleLottery q ∧ U p ≠ U q

-- U' is a positive affine transformation of U on simple lotteries.
private def PosAffineEquiv {X : Type*} (U U' : (X → ℝ) → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ ∀ p : X → ℝ, IsSimpleLottery p → U' p = a * U p + b

open Classical in
-- Extension by zero of a set function on ev to all subsets.
private noncomputable def extendToSets {S : Type*} {ev : Set (Set S)} (P : ev → ℝ) :
    Set S → ℝ :=
  fun A => if h : A ∈ ev then P ⟨A, h⟩ else 0

-- Finitely additive probabilities on ev, as functions on ev; the product topology on
-- functions on ev is the weak-star topology.
private def FAProbs {S : Type*} (ev : Set (Set S)) : Set (ev → ℝ) :=
  {P | IsFAProb ev (extendToSets P)}

-- Integral of a finite-range function against a set function on ev.
private noncomputable def aaIntegral {S : Type*} {ev : Set (Set S)} (P : ev → ℝ)
    (φ : S → ℝ) : ℝ :=
  simpleIntegral (extendToSets P) φ

-- Monotonicity on a set F of acts.
private def Monotonicity {S X : Type*} (F : Set (S → X → ℝ))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, (∀ s, R (fun _ => f s) (fun _ => g s)) → R f g

-- Archimedean continuity on a set F of acts.
private def ArchimedeanContinuity {S X : Type*} (F : Set (S → X → ℝ))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, ∀ h ∈ F,
    StrictPref R f g → StrictPref R g h → ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ b ∈ Set.Ioo (0 : ℝ) 1,
      StrictPref R (mixAct a f h) g ∧ StrictPref R g (mixAct b f h)

-- Nondegeneracy on a set F of acts.
private def Nondegenerate {S X : Type*} (F : Set (S → X → ℝ))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) : Prop :=
  ∃ f ∈ F, ∃ g ∈ F, StrictPref R f g

-- Uncertainty aversion on a set F of acts.
private def UncertaintyAversion {S X : Type*} (F : Set (S → X → ℝ))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, Indiff R f g → ∀ a ∈ Set.Ioo (0 : ℝ) 1, R (mixAct a f g) f

-- Independence on a set F of acts.
private def Independence {S X : Type*} (F : Set (S → X → ℝ))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, ∀ h ∈ F, ∀ a ∈ Set.Ioc (0 : ℝ) 1,
    (R f g ↔ R (mixAct a f h) (mixAct a g h))

-- (U, P) is an Anscombe–Aumann subjective expected utility representation.
private def IsAASEURep {S X : Type*} (ev : Set (Set S))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) (U : (X → ℝ) → ℝ) (P : ev → ℝ) : Prop :=
  IsNonconstantAffine U ∧ P ∈ FAProbs ev ∧ ∀ f ∈ AAActs ev, ∀ g ∈ AAActs ev,
    (R f g ↔ aaIntegral P (fun s => U (g s)) ≤ aaIntegral P (fun s => U (f s)))

/-- **Anscombe–Aumann subjective expected utility theorem.** Let $S$ be a nonempty set of
states, $\Sigma$ an algebra of subsets of $S$ (it contains $S$ and is closed under complements
and finite unions), and $X$ a nonempty set of prizes. A *simple lottery* on $X$ is a function
$p\colon X \to \mathbb{R}$ with $p \ge 0$ that vanishes outside some finite set
$t \subseteq X$ with $\sum_{x \in t} p(x) = 1$; $\Delta(X)$ is the set of simple lotteries.
An *act* is a function $f\colon S \to \mathbb{R}^X$ such that every $f(s)$ is a simple
lottery, $f$ takes finitely many values, and $f^{-1}(p) \in \Sigma$ for every
$p \in \mathbb{R}^X$; $\mathcal{F}$ is the set of acts. Mixtures
$a f + (1-a) g\colon s \mapsto a f(s) + (1-a) g(s)$ are taken statewise, and each
$p \in \Delta(X)$ also denotes the constant act $s \mapsto p$. Let $\succsim$ be a binary
relation on functions $S \to \mathbb{R}^X$, with asymmetric part $f \succ g$ ($f \succsim g$
and not $g \succsim f$). The axioms are:

- *weak order*: $\succsim$ is complete and transitive on $\mathcal{F}$;
- *independence*: $f \succsim g \iff a f + (1-a) h \succsim a g + (1-a) h$ for all
  $f, g, h \in \mathcal{F}$ and $a \in (0,1]$;
- *Archimedean continuity*: for $f, g, h \in \mathcal{F}$ with $f \succ g \succ h$ there are
  $a, b \in (0,1)$ with $a f + (1-a) h \succ g \succ b f + (1-b) h$;
- *monotonicity*: for $f, g \in \mathcal{F}$, if $f(s) \succsim g(s)$ for every $s \in S$
  (comparing constant acts), then $f \succsim g$;
- *nondegeneracy*: $f \succ g$ for some $f, g \in \mathcal{F}$.

A *finitely additive probability* on $\Sigma$ is a function $P\colon \Sigma \to \mathbb{R}$
with $P \ge 0$, $P(S) = 1$ and $P(A \cup B) = P(A) + P(B)$ for disjoint $A, B \in \Sigma$.
For $\varphi\colon S \to \mathbb{R}$ with finitely many values,
$\int \varphi\,dP = \sum_{c} c\,P(\{s : \varphi(s) = c\})$, summing over the values $c$ of
$\varphi$, with $P$ extended by $0$ to subsets of $S$ outside $\Sigma$. A function
$U\colon \mathbb{R}^X \to \mathbb{R}$ is a *nonconstant affine utility* if
$U(a p + (1-a) q) = a U(p) + (1-a) U(q)$ for all $p, q \in \Delta(X)$ and $a \in [0,1]$, and
$U(p) \ne U(q)$ for some $p, q \in \Delta(X)$; $U \circ f$ is $s \mapsto U(f(s))$. A pair
$(U, P)$ *represents* $\succsim$ if $U$ is a nonconstant affine utility, $P$ is a finitely
additive probability on $\Sigma$, and $f \succsim g \iff \int U \circ f\,dP \ge
\int U \circ g\,dP$ for all $f, g \in \mathcal{F}$. Schmeidler (1989, Section 2, the
Anscombe–Aumann Theorem, p. 578; not read; unverified) and Anscombe and Aumann (1963, Section 4,
the Theorem, p. 202, for finitely many states; not read; unverified) state that these five
axioms characterize the preferences with a subjective expected utility representation. The
statement to prove here: $\succsim$ satisfies weak order, independence, Archimedean continuity,
monotonicity and nondegeneracy if and only if some $(U, P)$ represents $\succsim$; and if
$(U, P)$ and $(U', P')$ both represent $\succsim$, then $P' = P$ and there are real $a > 0$ and
$b$ with $U'(p) = a U(p) + b$ for every $p \in \Delta(X)$.

Sources: David Schmeidler, *Subjective probability and expected utility without additivity*,
Econometrica 57(3), 1989, pp. 571–587, https://doi.org/10.2307/1911053, Section 2,
Anscombe–Aumann Theorem, p. 578 (the statement on an arbitrary algebra and simple acts)
(not read; unverified); F. J. Anscombe and R. J. Aumann, *A definition of subjective
probability*, The Annals of Mathematical Statistics 34(1), 1963, pp. 199–205,
https://doi.org/10.1214/aoms/1177704255, Section 4, Theorem, p. 202 (finitely many states)
(not read; unverified). -/
public theorem_wanted anscombe_aumann_subjective_expected_utility {S X : Type*} [Nonempty S]
    [Nonempty X] (ev : Set (Set S)) (R : (S → X → ℝ) → (S → X → ℝ) → Prop) :
    IsAlgebra ev →
    ((IsWeakOrderOn (AAActs ev) R ∧ Independence (AAActs ev) R ∧
        ArchimedeanContinuity (AAActs ev) R ∧ Monotonicity (AAActs ev) R ∧
        Nondegenerate (AAActs ev) R) ↔
      ∃ (U : (X → ℝ) → ℝ) (P : ev → ℝ), IsAASEURep ev R U P) ∧
    ∀ (U U' : (X → ℝ) → ℝ) (P P' : ev → ℝ), IsAASEURep ev R U P → IsAASEURep ev R U' P' →
      P' = P ∧ PosAffineEquiv U U'

/-! ### Choquet expected utility -/

-- ν (on ev, extended by zero) is a capacity.
private def IsCapacity {S : Type*} {ev : Set (Set S)} (ν : ev → ℝ) : Prop :=
  extendToSets ν ∅ = 0 ∧ extendToSets ν Set.univ = 1 ∧
    ∀ A ∈ ev, ∀ B ∈ ev, A ⊆ B → extendToSets ν A ≤ extendToSets ν B

-- ν is a convex capacity.
private def IsConvexCapacity {S : Type*} {ev : Set (Set S)} (ν : ev → ℝ) : Prop :=
  ∀ A ∈ ev, ∀ B ∈ ev, extendToSets ν A + extendToSets ν B ≤
    extendToSets ν (A ∪ B) + extendToSets ν (A ∩ B)

-- The Choquet integral of φ with respect to ν.
private noncomputable def choquetIntegral {S : Type*} (ν : Set S → ℝ) (φ : S → ℝ) : ℝ :=
  (∫ t in Set.Ioi (0 : ℝ), ν {s | t ≤ φ s}) + ∫ t in Set.Iic (0 : ℝ), (ν {s | t ≤ φ s} - 1)

-- Acts f and g are comonotonic (comparing constant acts by R).
private def ComonotonicActs {S X : Type*} (R : (S → X → ℝ) → (S → X → ℝ) → Prop)
    (f g : S → X → ℝ) : Prop :=
  ¬ ∃ s t : S, StrictPref R (fun _ => f s) (fun _ => f t) ∧
    StrictPref R (fun _ => g t) (fun _ => g s)

-- Comonotonic independence on a set F of acts.
private def ComonotonicIndependence {S X : Type*} (F : Set (S → X → ℝ))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, ∀ h ∈ F, ComonotonicActs R f g →
    ComonotonicActs R g h → ComonotonicActs R f h → ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      StrictPref R f g → StrictPref R (mixAct a f h) (mixAct a g h)

-- (U, ν) is a Choquet expected utility representation on the acts.
private def IsChoquetRep {S X : Type*} (ev : Set (Set S))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) (U : (X → ℝ) → ℝ) (ν : ev → ℝ) : Prop :=
  IsNonconstantAffine U ∧ IsCapacity ν ∧ ∀ f ∈ AAActs ev, ∀ g ∈ AAActs ev,
    (R f g ↔ choquetIntegral (extendToSets ν) (fun s => U (g s)) ≤
      choquetIntegral (extendToSets ν) (fun s => U (f s)))

-- f is a bounded measurable act for R: lottery-valued, the upper sets of f against every
-- constant act lie in ev, and f lies between two constant acts (Schmeidler 1989, p. 581).
private def IsBoundedMeasurableAct {S X : Type*} (ev : Set (Set S))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) (f : S → X → ℝ) : Prop :=
  (∀ s, IsSimpleLottery (f s)) ∧
  (∀ p : X → ℝ, IsSimpleLottery p →
    {s | StrictPref R (fun _ => f s) (fun _ => p)} ∈ ev ∧
      {s | R (fun _ => f s) (fun _ => p)} ∈ ev) ∧
  ∃ p q : X → ℝ, IsSimpleLottery p ∧ IsSimpleLottery q ∧
    ∀ s, R (fun _ => p) (fun _ => f s) ∧ R (fun _ => f s) (fun _ => q)

-- The set of bounded measurable acts for R.
private def BoundedMeasurableActs {S X : Type*} (ev : Set (Set S))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) : Set (S → X → ℝ) :=
  {f | IsBoundedMeasurableAct ev R f}

-- R' agrees with R on the acts and satisfies the Choquet axioms on the bounded measurable
-- acts for R.
private def IsChoquetExtension {S X : Type*} (ev : Set (Set S))
    (R R' : (S → X → ℝ) → (S → X → ℝ) → Prop) : Prop :=
  (∀ f ∈ AAActs ev, ∀ g ∈ AAActs ev, (R' f g ↔ R f g)) ∧
    IsWeakOrderOn (BoundedMeasurableActs ev R) R' ∧
    ComonotonicIndependence (BoundedMeasurableActs ev R) R' ∧
    ArchimedeanContinuity (BoundedMeasurableActs ev R) R' ∧
    Monotonicity (BoundedMeasurableActs ev R) R' ∧
    Nondegenerate (BoundedMeasurableActs ev R) R'

-- R' reveals uncertainty aversion on F: a mixture in F of two acts weakly better than h is weakly
-- better than h.
private def RevealsUncertaintyAversion {S X : Type*} (F : Set (S → X → ℝ))
    (R' : (S → X → ℝ) → (S → X → ℝ) → Prop) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, ∀ h ∈ F, ∀ a ∈ Set.Icc (0 : ℝ) 1, mixAct a f g ∈ F →
    R' f h → R' g h → R' (mixAct a f g) h

/-- **Schmeidler's Choquet expected utility theorem.** Let $S$ be a nonempty set of states,
$\Sigma$ an algebra of subsets of $S$ (it contains $S$ and is closed under complements and
finite unions), and $X$ a nonempty set of prizes. A *simple lottery* on $X$ is a function
$p\colon X \to \mathbb{R}$ with $p \ge 0$ that vanishes outside some finite set
$t \subseteq X$ with $\sum_{x \in t} p(x) = 1$; $\Delta(X)$ is the set of simple lotteries.
An *act* is a function $f\colon S \to \mathbb{R}^X$ such that every $f(s)$ is a simple
lottery, $f$ takes finitely many values, and $f^{-1}(p) \in \Sigma$ for every
$p \in \mathbb{R}^X$; $\mathcal{F}$ is the set of acts. Mixtures
$a f + (1-a) g\colon s \mapsto a f(s) + (1-a) g(s)$ are taken statewise, and each
$p \in \Delta(X)$ also denotes the constant act $s \mapsto p$. For a binary relation
$\succsim$ on functions $S \to \mathbb{R}^X$, write $f \succ g$ for $f \succsim g$ and not
$g \succsim f$; two functions $f, g$ are *comonotonic* for $\succsim$ if there are no
$s, t \in S$ with $f(s) \succ f(t)$ and $g(t) \succ g(s)$ (comparing constant acts). For a
set $\mathcal{G}$ of such functions, $\succsim$ satisfies on $\mathcal{G}$:

- *weak order* if it is complete and transitive on $\mathcal{G}$;
- *comonotonic independence* if for pairwise comonotonic $f, g, h \in \mathcal{G}$ and
  $a \in (0,1)$, $f \succ g$ implies $a f + (1-a) h \succ a g + (1-a) h$;
- *Archimedean continuity* if for $f, g, h \in \mathcal{G}$ with $f \succ g \succ h$ there are
  $a, b \in (0,1)$ with $a f + (1-a) h \succ g \succ b f + (1-b) h$;
- *monotonicity* if for $f, g \in \mathcal{G}$ with $f(s) \succsim g(s)$ for every $s \in S$
  (comparing constant acts), $f \succsim g$;
- *nondegeneracy* if $f \succ g$ for some $f, g \in \mathcal{G}$.

A *capacity* is a function $\nu\colon \Sigma \to \mathbb{R}$ with $\nu(\emptyset) = 0$,
$\nu(S) = 1$ and $\nu(A) \le \nu(B)$ for $A \subseteq B$ in $\Sigma$; it is *convex* if
$\nu(A \cup B) + \nu(A \cap B) \ge \nu(A) + \nu(B)$ for all $A, B \in \Sigma$. Extending $\nu$
by $0$ to subsets of $S$ outside $\Sigma$, the Choquet integral of a bounded $\Sigma$-measurable
payoff $\varphi\colon S \to
\mathbb{R}$ is $\int \varphi\,d\nu = \int_0^{\infty} \nu(\{s : \varphi(s) \ge t\})\,dt +
\int_{-\infty}^{0} (\nu(\{s : \varphi(s) \ge t\}) - 1)\,dt$ (Lebesgue integrals). A function
$U\colon \mathbb{R}^X \to \mathbb{R}$ is a *nonconstant affine utility* if
$U(a p + (1-a) q) = a U(p) + (1-a) U(q)$ for all $p, q \in \Delta(X)$ and $a \in [0,1]$, and
$U(p) \ne U(q)$ for some $p, q \in \Delta(X)$; $U \circ f$ is $s \mapsto U(f(s))$.

Let $\succsim$ be a binary relation on functions $S \to \mathbb{R}^X$. A pair $(U, \nu)$
*represents* $\succsim$ if $U$ is a nonconstant affine utility, $\nu$ is a capacity, and
$f \succsim g \iff \int U \circ f\,d\nu \ge \int U \circ g\,d\nu$ for all $f, g \in
\mathcal{F}$. A function $f\colon S \to \mathbb{R}^X$ is a *bounded $\Sigma$-measurable act*
if every $f(s)$ is a simple lottery, the sets $\{s : f(s) \succ p\}$ and
$\{s : f(s) \succsim p\}$ belong to $\Sigma$ for every $p \in \Delta(X)$, and there are
$p, q \in \Delta(X)$ with $p \succsim f(s) \succsim q$ for every $s \in S$; $L(\succsim)$ is
the set of bounded $\Sigma$-measurable acts. An *extension* of $\succsim$ to $L(\succsim)$ is
a binary relation $\succsim'$ on functions $S \to \mathbb{R}^X$ that agrees with $\succsim$ on
$\mathcal{F}$ and satisfies weak order, comonotonic independence, Archimedean continuity,
monotonicity and nondegeneracy on $L(\succsim)$, all read with $\succsim'$ in place of
$\succsim$. It *reveals uncertainty aversion* if for all $f, g, h \in L(\succsim)$ and
$a \in [0,1]$ with $a f + (1-a) g \in L(\succsim)$, $f \succsim' h$ and $g \succsim' h$ imply
$a f + (1-a) g \succsim' h$. (If $(U, \nu)$ represents $\succsim$, the mixture is in
$L(\succsim)$ when $\Sigma$ is a $\sigma$-algebra; for an algebra it need not be.) Schmeidler
(1989, Section 3: the Theorem, pp. 578–580, the Corollary, p. 581, and the Proposition,
pp. 582–583; not read; unverified) states that these axioms characterize Choquet expected
utility with a unique capacity, that the representation extends to $L(\succsim)$, and that
uncertainty aversion corresponds to convexity of the capacity. The statement to prove here:

1. $\succsim$ satisfies weak order, comonotonic independence, Archimedean continuity,
   monotonicity and nondegeneracy on $\mathcal{F}$ if and only if some $(U, \nu)$ represents
   $\succsim$; and if $(U, \nu)$ and $(U', \nu')$ both represent $\succsim$, then
   $\nu' = \nu$ and there are real $a > 0$ and $b$ with $U'(p) = a U(p) + b$ for every
   $p \in \Delta(X)$;
2. if $(U, \nu)$ represents $\succsim$, then $\succsim$ has an extension to $L(\succsim)$, any
   two extensions agree on $L(\succsim)$, and every extension $\succsim'$ satisfies
   $f \succsim' g \iff \int U \circ f\,d\nu \ge \int U \circ g\,d\nu$ for all
   $f, g \in L(\succsim)$, and reveals uncertainty aversion if and only if $\nu$ is convex.

Source: David Schmeidler, *Subjective probability and expected utility without additivity*,
Econometrica 57(3), 1989, pp. 571–587, https://doi.org/10.2307/1911053, Section 3: Theorem,
pp. 578–580 (part 1); Corollary, p. 581 (the extension to $L(\succsim)$); Proposition,
pp. 582–583, equivalence of conditions (i) and (ix) (part 2) (not read; unverified). -/
public theorem_wanted schmeidler_choquet_expected_utility {S X : Type*} [Nonempty S]
    [Nonempty X] (ev : Set (Set S)) (R : (S → X → ℝ) → (S → X → ℝ) → Prop) :
    IsAlgebra ev →
    ((IsWeakOrderOn (AAActs ev) R ∧ ComonotonicIndependence (AAActs ev) R ∧
        ArchimedeanContinuity (AAActs ev) R ∧ Monotonicity (AAActs ev) R ∧
        Nondegenerate (AAActs ev) R) ↔
      ∃ (U : (X → ℝ) → ℝ) (ν : ev → ℝ), IsChoquetRep ev R U ν) ∧
    (∀ (U U' : (X → ℝ) → ℝ) (ν ν' : ev → ℝ), IsChoquetRep ev R U ν →
      IsChoquetRep ev R U' ν' → ν' = ν ∧ PosAffineEquiv U U') ∧
    ∀ (U : (X → ℝ) → ℝ) (ν : ev → ℝ), IsChoquetRep ev R U ν →
      (∃ R' : (S → X → ℝ) → (S → X → ℝ) → Prop, IsChoquetExtension ev R R') ∧
      (∀ R₁ R₂ : (S → X → ℝ) → (S → X → ℝ) → Prop, IsChoquetExtension ev R R₁ →
        IsChoquetExtension ev R R₂ → ∀ f ∈ BoundedMeasurableActs ev R,
          ∀ g ∈ BoundedMeasurableActs ev R, (R₁ f g ↔ R₂ f g)) ∧
      ∀ R' : (S → X → ℝ) → (S → X → ℝ) → Prop, IsChoquetExtension ev R R' →
        (∀ f ∈ BoundedMeasurableActs ev R, ∀ g ∈ BoundedMeasurableActs ev R,
          (R' f g ↔ choquetIntegral (extendToSets ν) (fun s => U (g s)) ≤
            choquetIntegral (extendToSets ν) (fun s => U (f s)))) ∧
        (RevealsUncertaintyAversion (BoundedMeasurableActs ev R) R' ↔ IsConvexCapacity ν)

/-! ### Maxmin expected utility -/

-- Certainty independence on a set F of acts.
private def CertaintyIndependence {S X : Type*} (F : Set (S → X → ℝ))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, ∀ p : X → ℝ, IsSimpleLottery p →
    ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      (StrictPref R f g ↔ StrictPref R (mixAct a f (fun _ => p)) (mixAct a g (fun _ => p)))

-- Maxmin value of an act: the infimum over C of the expected utility of the act.
private noncomputable def maxminValue {S X : Type*} {ev : Set (Set S)} (C : Set (ev → ℝ))
    (U : (X → ℝ) → ℝ) (f : S → X → ℝ) : ℝ :=
  sInf ((fun P => aaIntegral P (fun s => U (f s))) '' C)

-- (U, C) is a maxmin representation: C nonempty, convex and closed in the finitely additive
-- probabilities.
private def IsMaxminRep {S X : Type*} (ev : Set (Set S))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) (U : (X → ℝ) → ℝ) (C : Set (ev → ℝ)) : Prop :=
  IsNonconstantAffine U ∧ C ⊆ FAProbs ev ∧ C.Nonempty ∧ Convex ℝ C ∧ IsClosed C ∧
    ∀ f ∈ AAActs ev, ∀ g ∈ AAActs ev, (R f g ↔ maxminValue C U g ≤ maxminValue C U f)

/-- **Gilboa–Schmeidler maxmin expected utility theorem.** Let $S$ be a nonempty set of states,
$\Sigma$ an algebra of subsets of $S$ (it contains $S$ and is closed under complements and
finite unions), and $X$ a nonempty set of prizes. A *simple lottery* on $X$ is a function
$p\colon X \to \mathbb{R}$ with $p \ge 0$ that vanishes outside some finite set
$t \subseteq X$ with $\sum_{x \in t} p(x) = 1$; $\Delta(X)$ is the set of simple lotteries.
An *act* is a function $f\colon S \to \mathbb{R}^X$ such that every $f(s)$ is a simple
lottery, $f$ takes finitely many values, and $f^{-1}(p) \in \Sigma$ for every
$p \in \mathbb{R}^X$; $\mathcal{F}$ is the set of acts. Mixtures
$a f + (1-a) g\colon s \mapsto a f(s) + (1-a) g(s)$ are taken statewise, and each
$p \in \Delta(X)$ also denotes the constant act $s \mapsto p$. Let $\succsim$ be a binary
relation on functions $S \to \mathbb{R}^X$, with asymmetric part $f \succ g$ ($f \succsim g$
and not $g \succsim f$) and symmetric part $f \sim g$ ($f \succsim g$ and $g \succsim f$).
The axioms are:

- *weak order*: $\succsim$ is complete and transitive on $\mathcal{F}$;
- *certainty independence*: $f \succ g \iff a f + (1-a) p \succ a g + (1-a) p$ for all
  $f, g \in \mathcal{F}$, $p \in \Delta(X)$ and $a \in (0,1)$;
- *Archimedean continuity*: for $f, g, h \in \mathcal{F}$ with $f \succ g \succ h$ there are
  $a, b \in (0,1)$ with $a f + (1-a) h \succ g \succ b f + (1-b) h$;
- *monotonicity*: for $f, g \in \mathcal{F}$, if $f(s) \succsim g(s)$ for every $s \in S$
  (comparing constant acts), then $f \succsim g$;
- *uncertainty aversion*: for $f, g \in \mathcal{F}$ with $f \sim g$ and $a \in (0,1)$,
  $a f + (1-a) g \succsim f$;
- *nondegeneracy*: $f \succ g$ for some $f, g \in \mathcal{F}$.

A *finitely additive probability* on $\Sigma$ is a function $P\colon \Sigma \to \mathbb{R}$
with $P \ge 0$, $P(S) = 1$ and $P(A \cup B) = P(A) + P(B)$ for disjoint $A, B \in \Sigma$;
$\Delta(\Sigma)$ is the set of them, a subset of $\mathbb{R}^{\Sigma}$, which carries the
topology of pointwise convergence on $\Sigma$ (on $\Delta(\Sigma)$ this is the
weak-star topology). For $\varphi\colon S \to \mathbb{R}$ with finitely many values,
$\int \varphi\,dP = \sum_{c} c\,P(\{s : \varphi(s) = c\})$, summing over the values $c$ of
$\varphi$, with $P$ extended by $0$ to subsets of $S$ outside $\Sigma$. A function
$U\colon \mathbb{R}^X \to \mathbb{R}$ is a *nonconstant affine utility* if
$U(a p + (1-a) q) = a U(p) + (1-a) U(q)$ for all $p, q \in \Delta(X)$ and $a \in [0,1]$, and
$U(p) \ne U(q)$ for some $p, q \in \Delta(X)$; $U \circ f$ is $s \mapsto U(f(s))$. A pair
$(U, C)$ *represents* $\succsim$ if $U$ is a nonconstant affine utility, $C \subseteq
\Delta(\Sigma)$ is nonempty, convex and closed in $\mathbb{R}^{\Sigma}$, and
$f \succsim g \iff \inf_{P \in C} \int U \circ f\,dP \ge \inf_{P \in C} \int U \circ g\,dP$
for all $f, g \in \mathcal{F}$. Gilboa and Schmeidler (1989, Section 2: axioms A.1–A.6, p. 144,
and Theorem 1, p. 145; not read; unverified) state that these axioms characterize maxmin
expected utility over a closed convex set of priors. The statement to prove here: $\succsim$
satisfies weak order, certainty independence, Archimedean continuity, monotonicity, uncertainty
aversion and nondegeneracy if and only if some $(U, C)$ represents $\succsim$; if $(U, C)$ and
$(U', C')$ both represent $\succsim$, then $C' = C$ and there are real $a > 0$ and $b$ with
$U'(p) = a U(p) + b$ for every $p \in \Delta(X)$; and if $(U, C)$ represents $\succsim$, then
for every act $f$ the infimum $\inf_{P \in C} \int U \circ f\,dP$ is attained at some $P \in C$.

Source: Itzhak Gilboa and David Schmeidler, *Maxmin expected utility with non-unique prior*,
Journal of Mathematical Economics 18(2), 1989, pp. 141–153,
https://doi.org/10.1016/0304-4068(89)90018-9, Section 2, axioms A.1–A.6, p. 144, and
Theorem 1, p. 145 (not read; unverified). -/
public theorem_wanted gilboa_schmeidler_maxmin_expected_utility {S X : Type*} [Nonempty S]
    [Nonempty X] (ev : Set (Set S)) (R : (S → X → ℝ) → (S → X → ℝ) → Prop) :
    IsAlgebra ev →
    ((IsWeakOrderOn (AAActs ev) R ∧ CertaintyIndependence (AAActs ev) R ∧
        ArchimedeanContinuity (AAActs ev) R ∧ Monotonicity (AAActs ev) R ∧
        UncertaintyAversion (AAActs ev) R ∧ Nondegenerate (AAActs ev) R) ↔
      ∃ (U : (X → ℝ) → ℝ) (C : Set (ev → ℝ)), IsMaxminRep ev R U C) ∧
    (∀ (U U' : (X → ℝ) → ℝ) (C C' : Set (ev → ℝ)), IsMaxminRep ev R U C →
      IsMaxminRep ev R U' C' → C' = C ∧ PosAffineEquiv U U') ∧
    ∀ (U : (X → ℝ) → ℝ) (C : Set (ev → ℝ)), IsMaxminRep ev R U C → ∀ f ∈ AAActs ev,
      IsLeast ((fun P => aaIntegral P (fun s => U (f s))) '' C) (maxminValue C U f)

/-! ### Variational preferences -/

-- Weak certainty independence on a set F of acts.
private def WeakCertaintyIndependence {S X : Type*} (F : Set (S → X → ℝ))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, ∀ p q : X → ℝ, IsSimpleLottery p → IsSimpleLottery q →
    ∀ a ∈ Set.Ioo (0 : ℝ) 1, R (mixAct a f (fun _ => p)) (mixAct a g (fun _ => p)) →
      R (mixAct a f (fun _ => q)) (mixAct a g (fun _ => q))

-- Mixture continuity on a set F of acts.
private def MixtureContinuity {S X : Type*} (F : Set (S → X → ℝ))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, ∀ h ∈ F,
    IsClosed {a : ℝ | a ∈ Set.Icc (0 : ℝ) 1 ∧ R (mixAct a f g) h} ∧
    IsClosed {a : ℝ | a ∈ Set.Icc (0 : ℝ) 1 ∧ R h (mixAct a f g)}

-- Variational value of an act: the infimum over dom of expected utility plus cost.
private noncomputable def variationalValue {S X : Type*} {ev : Set (Set S)}
    (dom : Set (ev → ℝ)) (c : (ev → ℝ) → ℝ) (U : (X → ℝ) → ℝ) (f : S → X → ℝ) : ℝ :=
  sInf ((fun P => aaIntegral P (fun s => U (f s)) + c P) '' dom)

-- (U, c) is a variational representation; the extended-valued cost is encoded by its
-- effective domain dom and its finite values c: grounded, convex and lower semicontinuous.
private def IsVariationalRep {S X : Type*} (ev : Set (Set S))
    (R : (S → X → ℝ) → (S → X → ℝ) → Prop) (U : (X → ℝ) → ℝ) (dom : Set (ev → ℝ))
    (c : (ev → ℝ) → ℝ) : Prop :=
  IsNonconstantAffine U ∧ dom ⊆ FAProbs ev ∧ dom.Nonempty ∧ (∀ P ∈ dom, 0 ≤ c P) ∧
    (∀ ε : ℝ, 0 < ε → ∃ P ∈ dom, c P < ε) ∧ ConvexOn ℝ dom c ∧
    (∀ r : ℝ, IsClosed {P | P ∈ dom ∧ c P ≤ r}) ∧
    ∀ f ∈ AAActs ev, ∀ g ∈ AAActs ev,
      (R f g ↔ variationalValue dom c U g ≤ variationalValue dom c U f)

/-- **Variational preferences representation theorem.** Let $S$ be a nonempty set of states,
$\Sigma$ an algebra of subsets of $S$ (it contains $S$ and is closed under complements and
finite unions), and $X$ a nonempty set of prizes. A *simple lottery* on $X$ is a function
$p\colon X \to \mathbb{R}$ with $p \ge 0$ that vanishes outside some finite set
$t \subseteq X$ with $\sum_{x \in t} p(x) = 1$; $\Delta(X)$ is the set of simple lotteries.
An *act* is a function $f\colon S \to \mathbb{R}^X$ such that every $f(s)$ is a simple
lottery, $f$ takes finitely many values, and $f^{-1}(p) \in \Sigma$ for every
$p \in \mathbb{R}^X$; $\mathcal{F}$ is the set of acts. Mixtures
$a f + (1-a) g\colon s \mapsto a f(s) + (1-a) g(s)$ are taken statewise, and each
$p \in \Delta(X)$ also denotes the constant act $s \mapsto p$. Let $\succsim$ be a binary
relation on functions $S \to \mathbb{R}^X$, with asymmetric part $f \succ g$ ($f \succsim g$
and not $g \succsim f$) and symmetric part $f \sim g$ ($f \succsim g$ and $g \succsim f$).
The axioms are:

- *weak order*: $\succsim$ is complete and transitive on $\mathcal{F}$;
- *weak certainty independence*: for all $f, g \in \mathcal{F}$, $p, q \in \Delta(X)$ and
  $a \in (0,1)$, $a f + (1-a) p \succsim a g + (1-a) p$ implies
  $a f + (1-a) q \succsim a g + (1-a) q$;
- *mixture continuity*: for all $f, g, h \in \mathcal{F}$ the sets
  $\{a \in [0,1] : a f + (1-a) g \succsim h\}$ and $\{a \in [0,1] : h \succsim a f + (1-a) g\}$
  are closed in $\mathbb{R}$;
- *monotonicity*: for $f, g \in \mathcal{F}$, if $f(s) \succsim g(s)$ for every $s \in S$
  (comparing constant acts), then $f \succsim g$;
- *uncertainty aversion*: for $f, g \in \mathcal{F}$ with $f \sim g$ and $a \in (0,1)$,
  $a f + (1-a) g \succsim f$;
- *nondegeneracy*: $f \succ g$ for some $f, g \in \mathcal{F}$.

A *finitely additive probability* on $\Sigma$ is a function $P\colon \Sigma \to \mathbb{R}$
with $P \ge 0$, $P(S) = 1$ and $P(A \cup B) = P(A) + P(B)$ for disjoint $A, B \in \Sigma$;
$\Delta(\Sigma)$ is the set of them, a subset of $\mathbb{R}^{\Sigma}$, which carries the
topology of pointwise convergence on $\Sigma$ (on $\Delta(\Sigma)$ this is the
weak-star topology). For $\varphi\colon S \to \mathbb{R}$ with finitely many values,
$\int \varphi\,dP = \sum_{c} c\,P(\{s : \varphi(s) = c\})$, summing over the values $c$ of
$\varphi$, with $P$ extended by $0$ to subsets of $S$ outside $\Sigma$. A function
$U\colon \mathbb{R}^X \to \mathbb{R}$ is a *nonconstant affine utility* if
$U(a p + (1-a) q) = a U(p) + (1-a) U(q)$ for all $p, q \in \Delta(X)$ and $a \in [0,1]$, and
$U(p) \ne U(q)$ for some $p, q \in \Delta(X)$; $U \circ f$ is $s \mapsto U(f(s))$. A triple
$(U, E, c)$ *represents* $\succsim$ if $U$ is a nonconstant affine utility, $E \subseteq
\Delta(\Sigma)$ is nonempty, and $c\colon \mathbb{R}^{\Sigma} \to \mathbb{R}$ satisfies
$c(P) \ge 0$ for $P \in E$ and $\inf_{P \in E} c(P) = 0$ (grounded), $E$ is convex and $c$ is
convex on $E$, the set $\{P \in E : c(P) \le r\}$ is closed in $\mathbb{R}^{\Sigma}$ for every
$r \in \mathbb{R}$ (lower semicontinuous), and for all $f, g \in \mathcal{F}$
$$f \succsim g \iff \inf_{P \in E} \Big( \int U \circ f\,dP + c(P) \Big) \ge
\inf_{P \in E} \Big( \int U \circ g\,dP + c(P) \Big);$$
here $E$ and $c$ encode the cost $\Delta(\Sigma) \to [0, \infty]$ equal to $c$ on $E$ and to
$\infty$ off $E$. Maccheroni, Marinacci and Rustichini (2006, Theorem 3; not read; unverified)
state that these axioms characterize variational preferences. The statement to prove here:
$\succsim$ satisfies weak order, weak certainty independence, mixture continuity, monotonicity,
uncertainty aversion and nondegeneracy if and only if some $(U, E, c)$ represents $\succsim$;
and if $(U, E, c)$ and $(U', E', c')$ both represent $\succsim$, then there are real $a > 0$ and
$b$ with $U'(p) = a U(p) + b$ for every $p \in \Delta(X)$.

Source: Fabio Maccheroni, Massimo Marinacci and Aldo Rustichini, *Ambiguity aversion,
robustness, and the variational representation of preferences*, Econometrica 74(6), 2006,
pp. 1447–1498, https://doi.org/10.1111/j.1468-0262.2006.00716.x, Theorem 3
(not read; unverified). -/
public theorem_wanted maccheroni_marinacci_rustichini_variational_representation {S X : Type*}
    [Nonempty S] [Nonempty X] (ev : Set (Set S)) (R : (S → X → ℝ) → (S → X → ℝ) → Prop) :
    IsAlgebra ev →
    ((IsWeakOrderOn (AAActs ev) R ∧ WeakCertaintyIndependence (AAActs ev) R ∧
        MixtureContinuity (AAActs ev) R ∧ Monotonicity (AAActs ev) R ∧
        UncertaintyAversion (AAActs ev) R ∧ Nondegenerate (AAActs ev) R) ↔
      ∃ (U : (X → ℝ) → ℝ) (dom : Set (ev → ℝ)) (c : (ev → ℝ) → ℝ),
        IsVariationalRep ev R U dom c) ∧
    ∀ (U U' : (X → ℝ) → ℝ) (dom dom' : Set (ev → ℝ)) (c c' : (ev → ℝ) → ℝ),
      IsVariationalRep ev R U dom c → IsVariationalRep ev R U' dom' c' →
        PosAffineEquiv U U'

/-! ### Cumulative prospect theory -/

-- The sign-comonotonic set for the ranking ρ with the first k ranks gains (0-indexed ranks).
private def SignComonotonicSet (n : ℕ) (ρ : Equiv.Perm (Fin n)) (k : ℕ) : Set (Fin n → ℝ) :=
  {f | (∀ i j : Fin n, i ≤ j → f (ρ j) ≤ f (ρ i)) ∧
    ∀ j : Fin n, ((j : ℕ) < k → 0 ≤ f (ρ j)) ∧ (k ≤ (j : ℕ) → f (ρ j) ≤ 0)}

-- Four acts lie in one sign-comonotonic set.
private def InOneSignComonotonicSet (n : ℕ) (f₁ f₂ f₃ f₄ : Fin n → ℝ) : Prop :=
  ∃ (ρ : Equiv.Perm (Fin n)) (k : ℕ), k ≤ n ∧ f₁ ∈ SignComonotonicSet n ρ k ∧
    f₂ ∈ SignComonotonicSet n ρ k ∧ f₃ ∈ SignComonotonicSet n ρ k ∧
    f₄ ∈ SignComonotonicSet n ρ k

-- Wakker–Tversky axioms: weak order, strong monotonicity, continuity, sign-comonotonic
-- tradeoff consistency.
private structure CPTAxioms (n : ℕ) (R : (Fin n → ℝ) → (Fin n → ℝ) → Prop) : Prop where
  -- Weak order.
  weakOrder : IsWeakOrderOn Set.univ R
  -- Strong monotonicity.
  strongMono : ∀ f g : Fin n → ℝ, (∀ s, g s ≤ f s) → f ≠ g → StrictPref R f g
  -- Continuity.
  continuity : ∀ f : Fin n → ℝ, IsClosed {g | R g f} ∧ IsClosed {g | R f g}
  -- Sign-comonotonic tradeoff consistency.
  tradeoff : ∀ (i j : Fin n) (a b c d : ℝ) (f g f' g' : Fin n → ℝ),
    InOneSignComonotonicSet n (Function.update f i a) (Function.update g i b)
      (Function.update f i c) (Function.update g i d) →
    InOneSignComonotonicSet n (Function.update f' j a) (Function.update g' j b)
      (Function.update f' j c) (Function.update g' j d) →
    R (Function.update g i b) (Function.update f i a) →
    R (Function.update f i c) (Function.update g i d) →
    R (Function.update f' j a) (Function.update g' j b) →
    R (Function.update f' j c) (Function.update g' j d)

-- W is a strictly monotone capacity on the subsets of the states.
private def IsStrictCapacity {n : ℕ} (W : Set (Fin n) → ℝ) : Prop :=
  W ∅ = 0 ∧ W Set.univ = 1 ∧ (∀ A B, A ⊆ B → W A ≤ W B) ∧ ∀ A B, A ⊂ B → W A < W B

-- The cumulative prospect theory value of an act.
private noncomputable def cptValue {n : ℕ} (v : ℝ → ℝ) (Wp Wm : Set (Fin n) → ℝ)
    (f : Fin n → ℝ) : ℝ :=
  (∫ t in Set.Ioi (0 : ℝ), Wp {s | t < v (f s)}) - ∫ t in Set.Iio (0 : ℝ), Wm {s | v (f s) < t}

-- (v, Wp, Wm) is a cumulative prospect theory representation of R.
private def IsCPTRep (n : ℕ) (R : (Fin n → ℝ) → (Fin n → ℝ) → Prop) (v : ℝ → ℝ)
    (Wp Wm : Set (Fin n) → ℝ) : Prop :=
  Continuous v ∧ StrictMono v ∧ v 0 = 0 ∧ IsStrictCapacity Wp ∧ IsStrictCapacity Wm ∧
    ∀ f g : Fin n → ℝ, R f g ↔ cptValue v Wp Wm g ≤ cptValue v Wp Wm f

/-- **Cumulative prospect theory representation theorem.** Let $n \ge 3$ be an integer and
$S = \{1, \dots, n\}$ the set of states. An act is a vector $f \in \mathbb{R}^S$, with the
topology of $\mathbb{R}^S$; for an act $f$, a state $i$ and $a \in \mathbb{R}$, $a_i f$ is the
act equal to $a$ at $i$ and to $f$ elsewhere. For a permutation $\rho$ of $S$ and an integer
$0 \le k \le n$, the *sign-comonotonic set* $C_{\rho,k}$ consists of the acts $f$ with
$f(\rho(1)) \ge f(\rho(2)) \ge \dots \ge f(\rho(n))$, $f(\rho(j)) \ge 0$ for $j \le k$, and
$f(\rho(j)) \le 0$ for $j > k$. Let $\succsim$ be a binary relation on $\mathbb{R}^S$, with
asymmetric part $f \succ g$ ($f \succsim g$ and not $g \succsim f$). The axioms are:

- *weak order*: $\succsim$ is complete and transitive;
- *strong monotonicity*: if $f(s) \ge g(s)$ for every $s$ and $f \ne g$, then $f \succ g$;
- *continuity*: for every $f$ the sets $\{g : g \succsim f\}$ and $\{g : f \succsim g\}$ are
  closed in $\mathbb{R}^S$;
- *sign-comonotonic tradeoff consistency*: for all states $i, j$, all
  $a, b, c, d \in \mathbb{R}$ and all acts $f, g, f', g'$ such that the four acts
  $a_i f, b_i g, c_i f, d_i g$ lie in one sign-comonotonic set and the four acts
  $a_j f', b_j g', c_j f', d_j g'$ lie in one sign-comonotonic set: if $b_i g \succsim a_i f$,
  $c_i f \succsim d_i g$ and $a_j f' \succsim b_j g'$, then $c_j f' \succsim d_j g'$.

A *strictly monotone capacity* on $S$ is a function $W$ on the subsets of $S$ with
$W(\emptyset) = 0$, $W(S) = 1$, $W(A) \le W(B)$ for $A \subseteq B$, and $W(A) < W(B)$ for
$A \subsetneq B$. For $v\colon \mathbb{R} \to \mathbb{R}$ and strictly monotone capacities
$W^{+}, W^{-}$ on $S$, the *cumulative prospect theory value* of an act $f$ is
$$\mathrm{CPT}(f) = \int_0^{\infty} W^{+}(\{s : v(f(s)) > t\})\,dt - \int_{-\infty}^{0}
W^{-}(\{s : v(f(s)) < t\})\,dt$$
(Lebesgue integrals). A triple $(v, W^{+}, W^{-})$ *represents* $\succsim$ if $v$ is
continuous and strictly increasing with $v(0) = 0$, $W^{+}$ and $W^{-}$ are strictly
monotone capacities, and $f \succsim g \iff \mathrm{CPT}(f) \ge \mathrm{CPT}(g)$ for all acts
$f, g$. Wakker and Tversky (1993, Theorem 6.3, p. 159, with Observation 8.1, p. 160; not read;
unverified) state that, for $n \ge 3$, these axioms characterize cumulative prospect theory
representations. The statement to prove here: $\succsim$ satisfies weak order, strong
monotonicity, continuity and sign-comonotonic tradeoff consistency if and only if some
$(v, W^{+}, W^{-})$ represents $\succsim$; and if $(v, W^{+}, W^{-})$ and $(v', W'^{+}, W'^{-})$
both represent $\succsim$, then $W'^{+} = W^{+}$, $W'^{-} = W^{-}$ and $v' = a v$ for some real
$a > 0$.

Sources: Peter Wakker and Amos Tversky, *An axiomatization of cumulative prospect theory*,
Journal of Risk and Uncertainty 7(2), 1993, pp. 147–175, https://doi.org/10.1007/bf01065812,
Theorem 6.3, p. 159, with Observation 8.1, p. 160 (the axioms and the representation, for
$n \ge 3$ under strong monotonicity) (not read; unverified); Amos Tversky and Daniel
Kahneman, *Advances in prospect theory: cumulative representation of uncertainty*, Journal
of Risk and Uncertainty 5(4), 1992, pp. 297–323, https://doi.org/10.1007/bf00122574,
Section 1.1 (the cumulative functional) (not read; unverified). -/
public theorem_wanted tversky_kahneman_cumulative_prospect_theory_representation (n : ℕ)
    (R : (Fin n → ℝ) → (Fin n → ℝ) → Prop) :
    3 ≤ n →
    (CPTAxioms n R ↔ ∃ (v : ℝ → ℝ) (Wp Wm : Set (Fin n) → ℝ), IsCPTRep n R v Wp Wm) ∧
    ∀ (v v' : ℝ → ℝ) (Wp Wm Wp' Wm' : Set (Fin n) → ℝ), IsCPTRep n R v Wp Wm →
      IsCPTRep n R v' Wp' Wm' → Wp' = Wp ∧ Wm' = Wm ∧ ∃ a : ℝ, 0 < a ∧ ∀ x, v' x = a * v x

end WantedExt.Economics.SubjectiveAmbiguityPreferencesWanted
