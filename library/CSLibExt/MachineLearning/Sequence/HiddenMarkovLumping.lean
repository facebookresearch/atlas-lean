/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sequence.HiddenMarkov
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Lumping equivalent hidden states of a hidden Markov model

* `Cslib.MachineLearning.Sequence.HiddenMarkov.HMM.lump`: the hidden Markov model on the classes
  of an equivalence relation on the hidden states whose classes have equal emission weights and
  equal total transition weights into every class.
* `Cslib.MachineLearning.Sequence.HiddenMarkov.likelihood_lump_of_stochastic`: for a hidden Markov
  model whose weights are probabilities, lumping such classes preserves the likelihood of every
  observation sequence.
* `Cslib.MachineLearning.Sequence.HiddenMarkov.likelihood_lump`: the same for weights in any
  semiring.
-/

public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Sequence.HiddenMarkov

variable {S O R : Type*} [Fintype S] [Semiring R]

-- Exposed so that importers can unfold the weights of the lumped model, which has no separate
-- unfolding lemmas.
/-- **Lumped hidden Markov model.** Let $h$ be a hidden Markov model with a finite set of hidden
states $\mathcal{S}$, initial weights $P(s)$, transition weights $P(s \mid s')$ from $s'$ to $s$
and emission weights $P(o \mid s)$ of an observation $o$, and let $\mathcal{S}$ be partitioned
into the classes $[s]$ of an equivalence relation such that the emission weights are equal within
each class (Condition I) and the transition weight into a class,
$P([s] \mid s') = \sum_{u \in [s]} P(u \mid s')$, takes the same value for all $s'$ in a given
class (Condition II). The lumped model has the classes as hidden states, the same observations,
and the weights

$$P([s]) = \sum_{u \in [s]} P(u), \qquad P([s] \mid [s']) = P([s] \mid s'), \qquad
P(o \mid [s]) = P(o \mid s),$$

which by Conditions II and I do not depend on the choice of $s'$ in $[s']$ or of $s$ in $[s]$.

The page takes the weights to be probabilities; here they lie in any semiring.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`ibd-sharing-hmm-with-linkage-disequilibrium/`
`lumped-hidden-markov-likelihood-under-state-equivalence.md`, which credits [S. Bercovici,
C. Meek, Y. Wexler and D. Geiger, *Estimating genome-wide IBD sharing from SNP data via an
efficient hidden Markov model of LD with application to gene mapping* (Section 2, Eqs. (1)-(3)
and Conditions I-II)][bercovici2010estimating] (not read; unverified). -/
@[expose] def HMM.lump (h : HMM S O R) (r : Setoid S) [DecidableRel (fun a b : S => a ≈ b)]
    (hI : ∀ s₁ s₂ : S, s₁ ≈ s₂ → ∀ o, h.emit s₁ o = h.emit s₂ o)
    (hII : ∀ s₁ s₂ : S, s₁ ≈ s₂ → ∀ s : S,
      ∑ u with u ≈ s, h.trans s₁ u = ∑ u with u ≈ s, h.trans s₂ u) :
    HMM (Quotient r) O R where
  init := Quotient.lift (fun s => ∑ u with u ≈ s, h.init u) fun s₁ s₂ hs =>
    Finset.sum_congr (Finset.filter_congr fun u _ =>
      ⟨fun hu => Setoid.trans hu hs, fun hu => Setoid.trans hu (Setoid.symm hs)⟩) fun _ _ => rfl
  trans := Quotient.lift₂ (fun s₁ s => ∑ u with u ≈ s, h.trans s₁ u) fun s₁ s t₁ t hs ht => by
    rw [hII s₁ t₁ hs s]
    exact Finset.sum_congr (Finset.filter_congr fun u _ =>
      ⟨fun hu => Setoid.trans hu ht, fun hu => Setoid.trans hu (Setoid.symm ht)⟩) fun _ _ => rfl
  emit c o := Quotient.lift (fun s => h.emit s o) (fun s₁ s₂ hs => hI s₁ s₂ hs o) c

section Lumping

variable (h : HMM S O R) (r : Setoid S) [DecidableRel (fun a b : S => a ≈ b)]
  (hI : ∀ s₁ s₂ : S, s₁ ≈ s₂ → ∀ o, h.emit s₁ o = h.emit s₂ o)
  (hII : ∀ s₁ s₂ : S, s₁ ≈ s₂ → ∀ s : S,
    ∑ u with u ≈ s, h.trans s₁ u = ∑ u with u ≈ s, h.trans s₂ u) (x : ℕ → O)

-- The states of the class of `s` are the states whose class is the class of `s`.
private theorem filter_mk_eq (s : S) :
    (Finset.univ.filter fun u : S => Quotient.mk r u = Quotient.mk r s) =
      Finset.univ.filter fun u : S => u ≈ s := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Quotient.eq

-- The forward variable of the lumped model at a class is the sum of the forward variables of `h`
-- over the class: induction on time, using Condition I for the emissions and Condition II for
-- the transitions; only distributivity is used, so the weights may lie in any semiring.
private theorem forward_lump : ∀ (t : ℕ) (s : S),
    forward (h.lump r hI hII) x t (Quotient.mk r s) = ∑ u with u ≈ s, forward h x t u
  | 0, s => by
      simp only [forward, HMM.lump, Quotient.lift_mk]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hI u s (Finset.mem_filter.1 hu).2]
  | t + 1, s => by
      have hstep : ∀ c : Quotient r, forward (h.lump r hI hII) x t c * (h.lump r hI hII).trans c
          (Quotient.mk r s) = ∑ u with Quotient.mk r u = c,
            forward h x t u * ∑ v with v ≈ s, h.trans u v := by
        intro c
        induction c using Quotient.inductionOn with
        | h s' =>
          rw [forward_lump t s', filter_mk_eq r s', Finset.sum_mul]
          refine Finset.sum_congr rfl fun u hu => ?_
          simp only [HMM.lump, Quotient.lift₂_mk]
          rw [hII u s' (Finset.mem_filter.1 hu).2 s]
      simp only [forward]
      simp only [HMM.lump, Quotient.lift_mk] at hstep ⊢
      rw [Finset.sum_congr rfl fun c _ => hstep c,
        Finset.sum_fiberwise Finset.univ (fun u : S => Quotient.mk r u)
          (fun u => forward h x t u * ∑ v with v ≈ s, h.trans u v)]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hI v s (Finset.mem_filter.1 hv).2]

/-- **Lumping preserves the likelihood for weights in any semiring.** Let $h$ be a hidden Markov
model with a finite set of hidden states $\mathcal{S}$ and initial weights $P(s)$, transition
weights $P(s \mid s')$ from $s'$ to $s$ and emission weights $P(o \mid s)$ of an observation $o$ in
a semiring, and let $\mathcal{S}$ be partitioned into the classes $[s]$ of an equivalence relation
such that

- Condition I: $P(o \mid s) = P(o \mid s')$ for all $s, s'$ in the same class and every
  observation $o$;
- Condition II: the transition weight into a class,
  $P([s] \mid s') = \sum_{u \in [s]} P(u \mid s')$, takes the same value for all $s'$ in a given
  class.

Put $P([s]) = \sum_{u \in [s]} P(u)$, $P([s] \mid [s']) = P([s] \mid s')$ and
$P(o \mid [s]) = P(o \mid s)$. Then for all observations $x_0, \dots, x_t$,

$$\sum_{s_0, \dots, s_t} P(s_0) P(x_0 \mid s_0) \prod_{i=1}^{t} P(s_i \mid s_{i-1}) P(x_i \mid s_i)
= \sum_{[s_0], \dots, [s_t]} P([s_0]) P(x_0 \mid [s_0]) \prod_{i=1}^{t} P([s_i] \mid [s_{i-1}])
P(x_i \mid [s_i]),$$

with the products taken from left to right: the likelihood of $x_0, \dots, x_t$ in $h$ equals its
likelihood in the lumped model.

Source: derived here for weights in any semiring; the repository page
`graph/roadmap/Biology/bioinformatics/` `ibd-sharing-hmm-with-linkage-disequilibrium/`
`lumped-hidden-markov-likelihood-under-state-equivalence.md` states the result for probabilities
and credits [S. Bercovici, C. Meek, Y. Wexler and D. Geiger, *Estimating genome-wide IBD sharing
from SNP data via an efficient hidden Markov model of LD with application to gene mapping*
(Section 2, Eqs. (1)-(3) and Conditions I-II)][bercovici2010estimating] (not read; unverified). -/
theorem likelihood_lump (t : ℕ) : likelihood h x t = likelihood (h.lump r hI hII) x t := by
  rw [likelihood_eq_sum_forward, likelihood_eq_sum_forward,
    ← Finset.sum_fiberwise Finset.univ (fun u : S => Quotient.mk r u) (forward h x t)]
  refine Finset.sum_congr rfl fun c _ => ?_
  induction c using Quotient.inductionOn with
  | h s => rw [forward_lump h r hI hII x t s, filter_mk_eq r s]

end Lumping

/-- **Lumping equivalent hidden states preserves the likelihood.** Let $h$ be a hidden Markov
model with a finite set of hidden states $\mathcal{S}$ whose weights are probabilities: an initial
law $P(s)$, transition probabilities $P(s \mid s')$ from $s'$ to $s$ and emission probabilities
$P(o \mid s)$ of the observations $o$, all nonnegative, with $\sum_{s} P(s) = 1$,
$\sum_{s} P(s \mid s') = 1$ for every $s'$ and $\sum_{o} P(o \mid s) = 1$ for every $s$. Let
$\mathcal{S}$ be partitioned into the classes $[s]$ of an equivalence relation such that

- Condition I: $P(o \mid s) = P(o \mid s')$ for all $s, s'$ in the same class and every
  observation $o$;
- Condition II: the transition probability into a class,
  $P([s] \mid s') = \sum_{u \in [s]} P(u \mid s')$, takes the same value for all $s'$ in a given
  class.

Put $P([s]) = \sum_{u \in [s]} P(u)$, $P([s] \mid [s']) = P([s] \mid s')$ and
$P(o \mid [s]) = P(o \mid s)$. Then for all observations $x_0, \dots, x_t$ (the page's
$x_1, \dots, x_L$, with $L = t + 1$),

$$\sum_{s_0, \dots, s_t} P(s_0) P(x_0 \mid s_0) \prod_{i=1}^{t} P(s_i \mid s_{i-1}) P(x_i \mid s_i)
= \sum_{[s_0], \dots, [s_t]} P([s_0]) P(x_0 \mid [s_0]) \prod_{i=1}^{t} P([s_i] \mid [s_{i-1}])
P(x_i \mid [s_i]),$$

that is, the likelihood of $x_0, \dots, x_t$ in $h$ equals its likelihood in the lumped model.

The hypotheses that the weights are probabilities are the page's; the proof does not use them,
since the identity holds for weights in any semiring (`likelihood_lump`). The page's remark that
the forward algorithm then runs on the classes, in time quadratic in the number of classes, is not
formalized here.

Source: as stated on the repository page `graph/roadmap/Biology/bioinformatics/`
`ibd-sharing-hmm-with-linkage-disequilibrium/`
`lumped-hidden-markov-likelihood-under-state-equivalence.md`, which credits [S. Bercovici,
C. Meek, Y. Wexler and D. Geiger, *Estimating genome-wide IBD sharing from SNP data via an
efficient hidden Markov model of LD with application to gene mapping* (Section 2, Eqs. (1)-(3)
and Conditions I-II)][bercovici2010estimating] (not read; unverified). -/
theorem likelihood_lump_of_stochastic (h : HMM S O ℝ) (_hn : h.Nonneg)
    (_hinit : ∑ s, h.init s = 1) (_htrans : ∀ s, ∑ s', h.trans s s' = 1)
    (_hemit : ∀ s, ∑' o, h.emit s o = 1) (r : Setoid S) [DecidableRel (fun a b : S => a ≈ b)]
    (hI : ∀ s₁ s₂ : S, s₁ ≈ s₂ → ∀ o, h.emit s₁ o = h.emit s₂ o)
    (hII : ∀ s₁ s₂ : S, s₁ ≈ s₂ → ∀ s : S,
      ∑ u with u ≈ s, h.trans s₁ u = ∑ u with u ≈ s, h.trans s₂ u) (x : ℕ → O) (t : ℕ) :
    likelihood h x t = likelihood (h.lump r hI hII) x t :=
  likelihood_lump h r hI hII x t

end Cslib.MachineLearning.Sequence.HiddenMarkov
