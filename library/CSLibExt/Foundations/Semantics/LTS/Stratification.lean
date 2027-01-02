/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Bisimulation

/-!
# Observational equivalence by stratification

For a family of observation relations on a set of processes, the relations $\sim_n$ are defined by
$\sim_0 = P \times P$ and $\sim_{n+1} = E(\sim_n)$, where $E(S)$ holds of $(p, q)$ when every
experiment on either process is matched by an experiment on the other ending in a pair of $S$.
Observational equivalence $\sim$ holds of $p$ and $q$ when $p \sim_n q$ for every $n$, and a
relation is image-finite when every process has finitely many experiments.

## Main results

* The relation $\sim_{n+1}$ is $E(\sim_n)$, given by the two matching clauses, and $\sim_n$ is the
  stratum of bisimilarity at the natural number $n$.
* Observational equivalence is $\bigcap_n E^n(P \times P)$, and it is the stratum of bisimilarity
  at $\omega$; neither needs image-finiteness.
* Every observation relation is image-finite exactly when the labelled transition system is
  image-finite.
-/

public section

namespace Cslib.LTS

variable {State Label : Type*}

/-- **The approximants of observational equivalence.** Let $P$ be a set of processes and
$(R_i)_{i \in I}$ a family of binary relations on $P$, the observation relations, where
$(p, p') \in R_i$ is an $i$-experiment on $p$. For a relation $S \subseteq P \times P$, let $E(S)$
hold of $(p, q)$ when for every $i \in I$: $(p, p') \in R_i$ implies $(q, q') \in R_i$ and
$(p', q') \in S$ for some $q'$, and $(q, q') \in R_i$ implies $(p, p') \in R_i$ and
$(p', q') \in S$ for some $p'$. The relations $\sim_n$ on $P$ are $\sim_n = E^n(P \times P)$:
$\sim_0 = P \times P$ and $\sim_{n+1} = E(\sim_n)$.

The page reads the family as the labelled transition system on $P$ with labels $I$ that has a
transition from $p$ to $p'$ labelled $i$ exactly when $(p, p') \in R_i$.

Source: as defined on the repository page
[Observational equivalence by stratification](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/process-calculi/hennessy-milner-logic/observational-equivalence-by-stratification.md),
which credits the CSLib contributors, *cslib* (revision 22b39634), whose declarations are used here,
and Matthew Hennessy and Robin Milner, *Algebraic Laws for Nondeterminism and Concurrency*, Journal
of the ACM 32(1):137–161, 1985 (§2.1, p. 139: the relations $\sim_n$, the map $E$ and the definition
of image-finiteness) (not read; unverified). -/
def observationApprox (lts : LTS State Label) (n : ℕ) : State → State → Prop :=
  -- This equals Cslib's `HomBisimilarityApprox lts n` at natural numbers (see
  -- `observationApprox_eq_homBisimilarityApprox` below). It is stated here because a page can
  -- credit only an ATLAS declaration or a flagged Mathlib one (docs/graph/maintaining.md), so
  -- Cslib's declarations cannot be the link targets.
  (bisimulationStep lts lts)^[n] ⊤

/-- **Observational equivalence.** Let $P$ be a set of processes and $(R_i)_{i \in I}$ a family of
binary relations on $P$, the observation relations, where $(p, p') \in R_i$ is an $i$-experiment on
$p$. For a relation $S \subseteq P \times P$, let $E(S)$ hold of $(p, q)$ when for every
$i \in I$: $(p, p') \in R_i$ implies $(q, q') \in R_i$ and $(p', q') \in S$ for some $q'$, and
$(q, q') \in R_i$ implies $(p, p') \in R_i$ and $(p', q') \in S$ for some $p'$; and let
$\sim_0 = P \times P$ and $\sim_{n+1} = E(\sim_n)$. Processes $p$ and $q$ are observationally
equivalent, $p \sim q$, if $p \sim_n q$ for every $n$. It does not require the observation
relations to be image-finite.

The page reads the family as the labelled transition system on $P$ with labels $I$ that has a
transition from $p$ to $p'$ labelled $i$ exactly when $(p, p') \in R_i$.

Source: as defined on the repository page
[Observational equivalence by stratification](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/process-calculi/hennessy-milner-logic/observational-equivalence-by-stratification.md),
which credits the CSLib contributors, *cslib* (revision 22b39634), whose declarations are used here,
and Matthew Hennessy and Robin Milner, *Algebraic Laws for Nondeterminism and Concurrency*, Journal
of the ACM 32(1):137–161, 1985 (§2.1, p. 139: the relations $\sim_n$, the map $E$ and the definition
of image-finiteness) (not read; unverified). -/
def ObservationallyEquivalent (lts : LTS State Label) (p q : State) : Prop :=
  ∀ n : ℕ, observationApprox lts n p q

/-- **Image-finite observation relation.** Let $P$ be a set of processes and $(R_i)_{i \in I}$ a
family of binary relations on $P$, the observation relations. A relation $R_i$ is image-finite if
$\{p' \mid (p, p') \in R_i\}$ is finite for every $p \in P$.

The page reads the family as the labelled transition system on $P$ with labels $I$ that has a
transition from $p$ to $p'$ labelled $i$ exactly when $(p, p') \in R_i$.

Source: as defined on the repository page
[Observational equivalence by stratification](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/process-calculi/hennessy-milner-logic/observational-equivalence-by-stratification.md),
which credits the CSLib contributors, *cslib* (revision 22b39634), whose declarations are used here,
and Matthew Hennessy and Robin Milner, *Algebraic Laws for Nondeterminism and Concurrency*, Journal
of the ACM 32(1):137–161, 1985 (§2.1, p. 139: the relations $\sim_n$, the map $E$ and the definition
of image-finiteness) (not read; unverified). -/
def ImageFiniteAt (lts : LTS State Label) (μ : Label) : Prop :=
  ∀ s, (lts.image s μ).Finite

variable {lts : LTS State Label}

theorem observationApprox_def (n : ℕ) :
    observationApprox lts n = (bisimulationStep lts lts)^[n] ⊤ := by
  rw [observationApprox]

theorem observationallyEquivalent_iff {p q : State} :
    ObservationallyEquivalent lts p q ↔ ∀ n : ℕ, observationApprox lts n p q := by
  rw [ObservationallyEquivalent]

theorem imageFiniteAt_iff {μ : Label} : lts.ImageFiniteAt μ ↔ ∀ s, (lts.image s μ).Finite := by
  rw [ImageFiniteAt]

/-! ### The approximants -/

theorem observationApprox_zero (p q : State) : observationApprox lts 0 p q := by
  rw [observationApprox_def]
  trivial

theorem observationApprox_succ (n : ℕ) :
    observationApprox lts (n + 1) = bisimulationStep lts lts (observationApprox lts n) := by
  rw [observationApprox_def, observationApprox_def, Function.iterate_succ_apply']

theorem observationApprox_succ_iff {n : ℕ} {p q : State} :
    observationApprox lts (n + 1) p q ↔ ∀ μ,
      (∀ p', lts.Tr p μ p' → ∃ q', lts.Tr q μ q' ∧ observationApprox lts n p' q') ∧
      (∀ q', lts.Tr q μ q' → ∃ p', lts.Tr p μ p' ∧ observationApprox lts n p' q') := by
  rw [observationApprox_succ]
  rfl

theorem observationApprox_eq_homBisimilarityApprox (n : ℕ) :
    observationApprox lts n = HomBisimilarityApprox lts n := by
  rw [observationApprox_def, ← BisimilarityApprox.natCast_eq_iterate]

/-! ### Observational equivalence -/

theorem observationallyEquivalent_eq_iInf :
    ObservationallyEquivalent lts = ⨅ n : ℕ, (bisimulationStep lts lts)^[n] ⊤ := by
  funext p q
  simp only [observationallyEquivalent_iff, observationApprox_def, iInf_apply, iInf_Prop_eq]

open scoped Ordinal in
theorem observationallyEquivalent_iff_homBisimilarityApprox_omega {p q : State} :
    ObservationallyEquivalent lts p q ↔ HomBisimilarityApprox lts ω p q := by
  rw [observationallyEquivalent_iff]
  refine Iff.trans ?_ BisimilarityApprox.omega_iff.symm
  exact forall_congr' fun n => by rw [observationApprox_eq_homBisimilarityApprox]

/-! ### Image-finiteness -/

theorem forall_imageFiniteAt_iff_imageFinite : (∀ μ, lts.ImageFiniteAt μ) ↔ lts.ImageFinite := by
  simp only [imageFiniteAt_iff, ← Set.finite_coe_iff]
  exact forall_comm

end Cslib.LTS
