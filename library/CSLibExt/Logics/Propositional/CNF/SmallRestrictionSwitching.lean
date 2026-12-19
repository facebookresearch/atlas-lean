/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.Certificate
public import CSLibExt.Logics.Propositional.CNF.ResK
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.UnitInterval

/-!
# Restrictions of k-DNFs, strong representation and small random restrictions

This file defines the notions of the switching lemma for small restrictions of Segerlind, Buss
and Impagliazzo, for the terms and DNFs of `Cslib.Logic.LegacyPL.ResK`: a term is a finite set of
literals `(x, b)`, read as their conjunction (the empty term is the constant `1`), and a DNF is a
finite set of terms, read as their disjunction (the empty DNF is the constant `0`).

A restriction is a map `ρ : ℕ → Option Bool`, where `ρ x = none` leaves the variable `x` unset
(the value `∗`). Decision trees are `StatMech.OSSS.DecisionTree ℕ`, whose height is
`StatMech.OSSS.DecisionTree.depth`.

## Main definitions

* `Cslib.Logic.LegacyPL.ResK.DNF.restrict`: the restriction `F↾ρ` of a DNF.
* `StatMech.OSSS.DecisionTree.branches`: the set `Br_v(T)` of paths ending in a leaf `v`.
* `Cslib.Logic.LegacyPL.ResK.StronglyRepresents` and
  `Cslib.Logic.LegacyPL.ResK.DNF.representationHeight`: strong representation and `h(F)`.
* `Cslib.Logic.LegacyPL.ResK.DNF.IsCover` and `Cslib.Logic.LegacyPL.ResK.DNF.coveringNumber`:
  covers and the covering number `c(F)`.
* `Cslib.Logic.LegacyPL.ResK.DNF.vars` and `Cslib.Logic.LegacyPL.ResK.DNF.TermsConsistent`:
  the variables of a DNF, and the condition that no term contains a literal and its negation.
* `Cslib.Logic.LegacyPL.ResK.randomRestriction`: the distribution `𝒟_p` on restrictions of
  `n` variables.

## References

* Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
  Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
  doi:10.1137/S0097539703428555 (Definitions 3.1, 3.2 and 3.5).
-/

@[expose] public section

namespace StatMech.OSSS.DecisionTree

variable {E : Type*} [DecidableEq E]

/-- **Branches of a decision tree.** For a decision tree $T$ on the variables $E$ and
$v \in \{0, 1\}$, $\mathrm{Br}_v(T)$ is the set of the root-to-leaf paths of $T$ that end in a
leaf labelled $v$, each viewed as the partial assignment that sets every variable queried on the
path to the answer taken there and leaves every other variable unset; a variable queried more
than once on a path keeps the answer of its query nearest the root. That is, for a single leaf
labelled $u$, $\mathrm{Br}_v$ is $\{\rho_\ast\}$ if $u = v$ and $\emptyset$ otherwise, where
$\rho_\ast$ leaves every variable unset; and for a tree $T$ that queries $e$ at its root and
continues in the subtree $T_1$ if $e = 1$ and in the subtree $T_0$ if $e = 0$,
$\mathrm{Br}_v(T) = \{\pi[e \mapsto 1] \mid \pi \in \mathrm{Br}_v(T_1)\} \cup
\{\pi[e \mapsto 0] \mid \pi \in \mathrm{Br}_v(T_0)\}$, where $\pi[e \mapsto b]$ agrees with $\pi$
except that it sets $e$ to $b$.

Source: Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
doi:10.1137/S0097539703428555 (Definition 3.1; read in the SIAM version posted on Sam Buss's web
page). -/
def branches : DecisionTree E → Bool → Set (E → Option Bool)
  | leaf u, v => if u = v then {fun _ => none} else ∅
  | node e t f, v =>
      (fun π => Function.update π e (some true)) '' t.branches v ∪
        (fun π => Function.update π e (some false)) '' f.branches v

end StatMech.OSSS.DecisionTree

namespace Cslib.Logic.LegacyPL.ResK

open StatMech.OSSS (DecisionTree)
open scoped ENNReal

/-- **A restriction falsifies a term.** A restriction $\rho : \mathbb{N} \to
\{0, 1, \ast\}$ ($\ast$ leaves a variable unset) falsifies the term $t$, written
$t{\upharpoonright_\rho} = 0$, when it sets some literal of $t$ to false: some $(x, b) \in t$ has
$\rho(x) = \lnot b$.

Source: Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
doi:10.1137/S0097539703428555 (Section 2, restriction of a formula; Definition 3.1, the notation
$t{\upharpoonright_\pi} = 0$; read in the SIAM version posted on Sam Buss's web page). -/
def Term.FalsifiedBy (ρ : ℕ → Option Bool) (t : Term) : Prop :=
  ∃ l ∈ t, ρ l.1 = some (!l.2)

instance (ρ : ℕ → Option Bool) (t : Term) : Decidable (t.FalsifiedBy ρ) :=
  inferInstanceAs (Decidable (∃ l ∈ t, ρ l.1 = some (!l.2)))

/-- **A restriction satisfies a term.** A restriction $\rho : \mathbb{N} \to
\{0, 1, \ast\}$ ($\ast$ leaves a variable unset) satisfies the term $t$, written
$t{\upharpoonright_\rho} = 1$, when it sets every literal of $t$ to true: every $(x, b) \in t$
has $\rho(x) = b$.

Source: Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
doi:10.1137/S0097539703428555 (Section 2, restriction of a formula; Definition 3.1, the notation
$t{\upharpoonright_\pi} = 1$; read in the SIAM version posted on Sam Buss's web page). -/
def Term.SatisfiedBy (ρ : ℕ → Option Bool) (t : Term) : Prop :=
  ∀ l ∈ t, ρ l.1 = some l.2

instance (ρ : ℕ → Option Bool) (t : Term) : Decidable (t.SatisfiedBy ρ) :=
  inferInstanceAs (Decidable (∀ l ∈ t, ρ l.1 = some l.2))

/-- **Unset part of a term.** For a restriction $\rho : \mathbb{N} \to \{0, 1, \ast\}$
($\ast$ leaves a variable unset) and a term $t$, the unset part of $t$ is the term
$\{(x, b) \in t \mid \rho(x) = \ast\}$ of the literals of $t$ whose variable $\rho$ leaves unset.

Source: Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
doi:10.1137/S0097539703428555 (Section 2, terms as sets of literals and restriction of a formula;
read in the SIAM version posted on Sam Buss's web page). -/
def Term.restrict (ρ : ℕ → Option Bool) (t : Term) : Term :=
  t.filter fun l => ρ l.1 = none

/-- **Restriction of a DNF.** For a restriction $\rho : \mathbb{N} \to \{0, 1, \ast\}$ ($\ast$
leaves a variable unset) and a DNF $F$, the restriction $F{\upharpoonright_\rho}$ substitutes the
values that $\rho$ sets and simplifies only where a subexpression becomes explicitly constant. If
$\rho$ satisfies some term of $F$, then $F{\upharpoonright_\rho} = 1$, the DNF $\{\emptyset\}$
whose only term is the empty conjunction. Otherwise
$F{\upharpoonright_\rho} =
\{\{(x, b) \in t \mid \rho(x) = \ast\} \mid t \in F,\ \rho \text{ does not falsify } t\}$:
the terms that $\rho$ falsifies are deleted, and the literals that $\rho$ sets to true are
deleted from the other terms. This is the empty DNF $0$ when $\rho$ falsifies every term of $F$.

Source: Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
doi:10.1137/S0097539703428555 (Section 2, terms and DNFs as sets and restriction of a formula; read
in the SIAM version posted on Sam Buss's web page). -/
def DNF.restrict (ρ : ℕ → Option Bool) (F : DNF) : DNF :=
  if ∃ t ∈ F, t.SatisfiedBy ρ then {∅} else
    (F.filter fun t => ¬ t.FalsifiedBy ρ).image (Term.restrict ρ)

/-- **Strong representation.** A decision tree $T$ on the variables $\mathbb{N}$ strongly
represents a DNF $F$ if every path $\pi \in \mathrm{Br}_0(T)$ falsifies every term of $F$
($t{\upharpoonright_\pi} = 0$ for all $t \in F$) and every path $\pi \in \mathrm{Br}_1(T)$
satisfies some term of $F$ ($t{\upharpoonright_\pi} = 1$ for some $t \in F$), where
$\mathrm{Br}_v(T)$ is the set of branches of $T$ ending in a leaf labelled $v$, as defined for
decision trees above.

Source: Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
doi:10.1137/S0097539703428555 (Definition 3.1; read in the SIAM version posted on Sam Buss's web
page). -/
def StronglyRepresents (T : DecisionTree ℕ) (F : DNF) : Prop :=
  (∀ π ∈ T.branches false, ∀ t ∈ F, t.FalsifiedBy π) ∧
    ∀ π ∈ T.branches true, ∃ t ∈ F, t.SatisfiedBy π

/-- **Representation height.** The representation height $h(F)$ of a DNF $F$ is the minimum
height of a decision tree strongly representing $F$:
$h(F) = \min \{\mathrm{height}(T) \mid T \text{ strongly represents } F\}$, where the height of a
tree is the number of queries on a longest root-to-leaf path. The minimum of the empty set of
natural numbers is taken to be $0$.

Source: Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
doi:10.1137/S0097539703428555 (Definition 3.1; read in the SIAM version posted on Sam Buss's web
page). -/
noncomputable def DNF.representationHeight (F : DNF) : ℕ :=
  sInf {m | ∃ T : DecisionTree ℕ, StronglyRepresents T F ∧ T.depth = m}

/-- **Cover of a DNF.** A finite set $S$ of variables is a cover of a DNF $F$ if every term of
$F$ contains a variable of $S$: every $t \in F$ has a literal $(x, b) \in t$ with $x \in S$.

Source: Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
doi:10.1137/S0097539703428555 (Definition 3.2; read in the SIAM version posted on Sam Buss's web
page). -/
def DNF.IsCover (S : Finset ℕ) (F : DNF) : Prop :=
  ∀ t ∈ F, ∃ l ∈ t, l.1 ∈ S

instance (S : Finset ℕ) (F : DNF) : Decidable (F.IsCover S) :=
  inferInstanceAs (Decidable (∀ t ∈ F, ∃ l ∈ t, l.1 ∈ S))

/-- **Covering number.** The covering number $c(F)$ of a DNF $F$ is the minimum size of a cover of
$F$: $c(F) = \min \{|S| \mid S \text{ is a cover of } F\}$. The minimum of the empty set of natural
numbers is taken to be $0$: a DNF that contains the empty term has no cover, and its covering number
is $0$.

Source: Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
doi:10.1137/S0097539703428555 (Definition 3.2; read in the SIAM version posted on Sam Buss's web
page). -/
noncomputable def DNF.coveringNumber (F : DNF) : ℕ :=
  sInf {m | ∃ S : Finset ℕ, F.IsCover S ∧ S.card = m}

/-- **Variables of a DNF.** The variables of a DNF $F$ form the finite set of the $x$ such that
some term of $F$ contains a literal $(x, b)$ for some $b$.

Source: Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
doi:10.1137/S0097539703428555 (Section 2, the variables a term contains; read in the SIAM version
posted on Sam Buss's web page). -/
def DNF.vars (F : DNF) : Finset ℕ :=
  F.biUnion fun t => t.image Prod.fst

/-- **DNF with consistent terms.** No term of the DNF $F$ contains a literal together with its
negation: for every $t \in F$ and every $(x, b) \in t$, $(x, \lnot b) \notin t$.

Source: Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
doi:10.1137/S0097539703428555 (Section 2, the convention that a literal together with its negation
is the constant $0$; read in the SIAM version posted on Sam Buss's web page). -/
def DNF.TermsConsistent (F : DNF) : Prop :=
  ∀ t ∈ F, ∀ l ∈ t, (l.1, !l.2) ∉ t

instance (F : DNF) : Decidable F.TermsConsistent :=
  inferInstanceAs (Decidable (∀ t ∈ F, ∀ l ∈ t, (l.1, !l.2) ∉ t))

/-- **One-variable weights of $\mathcal D_p$.** For $p \in [0, 1]$, the probability that
$\mathcal D_p$ gives one variable the value $o \in \{0, 1, \ast\}$ ($\ast$ for unset):
$w_p(\ast) = 1 - p$ and $w_p(0) = w_p(1) = p / 2$.

Source: Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
doi:10.1137/S0097539703428555 (Definition 3.5; read in the SIAM version posted on Sam Buss's web
page). -/
noncomputable def randomRestrictionWeight (p : unitInterval) : Option Bool → ℝ≥0∞
  | none => ENNReal.ofReal (1 - p)
  | some _ => ENNReal.ofReal (p / 2)

/-- **The weights of $\mathcal D_p$ sum to one.** For $n \in \mathbb{N}$ and $p \in [0, 1]$,
$\sum_{\sigma} \prod_{x < n} w_p(\sigma(x)) = 1$, where $\sigma$ runs over the maps
$\{0, \dots, n - 1\} \to \{0, 1, \ast\}$, and $w_p(\ast) = 1 - p$ and
$w_p(0) = w_p(1) = p / 2$ are the one-variable weights of $\mathcal D_p$. This makes
$\mathcal D_p$ a probability distribution; the computation is derived here.

Source: Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
doi:10.1137/S0097539703428555 (Definition 3.5; read in the SIAM version posted on Sam Buss's web
page). -/
theorem sum_prod_randomRestrictionWeight (n : ℕ) (p : unitInterval) :
    ∑ σ : Fin n → Option Bool, ∏ x, randomRestrictionWeight p (σ x) = 1 := by
  have h0 := unitInterval.nonneg p
  have h1 := unitInterval.le_one p
  have hsum : ∑ o : Option Bool, randomRestrictionWeight p o = 1 := by
    rw [Fintype.sum_option, Fintype.sum_bool]
    simp only [randomRestrictionWeight]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith),
      show (1 - (p : ℝ)) + (p / 2 + p / 2) = 1 by ring, ENNReal.ofReal_one]
  rw [← Fintype.prod_sum (fun (_ : Fin n) => randomRestrictionWeight p)]
  simp [hsum]

/-- **The distribution $\mathcal D_p$.** For $n \in \mathbb{N}$ and $p \in [0, 1]$,
$\mathcal D_p$ is the distribution on restrictions that leaves each of the $n$ variables
$x_0, \dots, x_{n-1}$ unset with probability $1 - p$ and sets it to $0$ or to $1$ with
probability $p / 2$ each, independently, and leaves every variable $x \ge n$ unset: for
$\sigma : \{0, \dots, n - 1\} \to \{0, 1, \ast\}$, the restriction $\rho$ with
$\rho(x) = \sigma(x)$ for $x < n$ and $\rho(x) = \ast$ for $x \ge n$ has probability
$\prod_{x < n} w_p(\sigma(x))$, where $w_p(\ast) = 1 - p$ and $w_p(0) = w_p(1) = p / 2$ are
the one-variable weights above.

Source: Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
doi:10.1137/S0097539703428555 (Definition 3.5; read in the SIAM version posted on Sam Buss's web
page). -/
noncomputable def randomRestriction (n : ℕ) (p : unitInterval) : PMF (ℕ → Option Bool) :=
  (PMF.ofFintype (fun σ : Fin n → Option Bool => ∏ x, randomRestrictionWeight p (σ x))
    (sum_prod_randomRestrictionWeight n p)).map fun σ => Function.extend Fin.val σ fun _ => none

end Cslib.Logic.LegacyPL.ResK
