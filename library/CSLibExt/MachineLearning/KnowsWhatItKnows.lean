/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Halving
public import CSLibExt.MachineLearning.OnlineClassification
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Never wrong but sometimes silent

A learner must never give a wrong label, but may say that it does not know and is then told the
label. How often must it say so? For a finite class of hypotheses with labels in $\{\mathrm{true},
\mathrm{false}\}$, the answer in the worst case is a combinatorial number of the class, its
splitting depth: the learner that answers only when all hypotheses consistent with the labels seen
agree never abstains more often, and every deterministic learner that is never wrong can be forced
to abstain that often.

**Setting.** A deterministic learner sees the inputs one at a time; an adversary chooses the inputs
and a target hypothesis of the class. On each input the learner gives a label or abstains; after an
abstention, and only then, it is told the label of the target. The learner is never wrong on the
class when, for every target of the class and every list of inputs, every label it gives is right.
The splitting depth of a class is the length of the longest list of inputs along which, for one
target, every input still splits the hypotheses consistent with the earlier labels.

* `Learner`, `abstentions`, `wrongAnswers`, `IsNeverWrong`: deterministic learners that may abstain,
  their numbers of abstentions and of wrong labels, and learners that are never wrong on a class.
* `vsLearner`: the learner that gives a label exactly when all hypotheses consistent with the
  revealed labels agree on it.
* `labeled`, `IsSplittingChain`, `splitDepth`: labels of a target, lists of splitting inputs, and
  the splitting depth $D(C)$ of a class $C$.
* `vsLearner_spec`: the version-space learner is never wrong and, for every target of the class and
  every list of inputs chosen by an adversary, abstains at most $D(C) \le |C| - 1$ times.
* `exists_abstentions_eq_splitDepth`: every deterministic learner that is never wrong on a nonempty
  class abstains $D(C)$ times on some target and some list of $D(C)$ inputs chosen by an adversary.
* `singletons`, `thresholds`, `firstTrue`, `splitDepth_singletons`, `splitDepth_thresholds`: the
  class of the $n \ge 1$ singletons needs $n - 1$ abstentions while a learner that may err makes at
  most one mistake; thresholds need $n$ while halving makes at most $\log_2(n + 1)$ mistakes.

**Reading.** Forbidding wrong labels can cost far more than allowing a few: on the $n \ge 1$
singletons an adversary forces $n - 1$ abstentions from every deterministic learner that is never
wrong, while a learner that may err and sees every label makes at most one mistake.

## References

* L. Li, M. L. Littman, T. J. Walsh and A. L. Strehl, *Knows what it knows: a framework for
  self-aware learning*, Machine Learning 82 (2011).
* L. Li, M. L. Littman and T. J. Walsh, *Knows what it knows: a framework for self-aware learning*,
    Proceedings of the 25th International Conference on Machine Learning (ICML 2008).
* A. Sayedi, M. Zadimoghaddam and A. Blum, *Trading off mistakes and don't-know predictions*,
  Advances in Neural Information Processing Systems 23 (NIPS 2010).
* C. Zhang and K. Chaudhuri, *The extended Littlestone's dimension for learning with mistakes and
  abstentions*, Conference on Learning Theory (COLT 2016).
* N. Littlestone, *Learning quickly when irrelevant attributes abound: a new linear-threshold
  algorithm*, Machine Learning 2 (1988).
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*,
  Cambridge University Press, 2014, Chapter 21.
-/

@[expose] public section

namespace Cslib.MachineLearning.KnowsWhatItKnows

open Finset Cslib.MachineLearning.Halving Cslib.MachineLearning.OnlineClassification

variable {X : Type*}

/-- **Deterministic learner that may abstain.** For a set $X$ of inputs, a map that gives, from the
list of labeled inputs revealed so far and a new input $x$, either a label in
$\{\mathrm{true}, \mathrm{false}\}$ or no label, an abstention: the learner says that it does not
know.

Source: the protocol of L. Li, M. L. Littman, T. J. Walsh and A. L. Strehl, *Knows what it knows: a
framework for self-aware learning*, Machine Learning 82 (2011) and L. Li, M. L. Littman and T. J.
Walsh, *Knows what it knows: a framework for self-aware learning*, Proceedings of the 25th
International Conference on Machine Learning (ICML 2008); written here for binary labels and
deterministic learners. -/
abbrev Learner (X : Type*) := List (X × Bool) → X → Option Bool

/-- **Number of abstentions of a learner.** For a deterministic learner $L$, a target
$c : X \to \{\mathrm{true}, \mathrm{false}\}$, a list $S$ of labeled inputs already revealed and a
list of inputs $x_1, \dots, x_m$: the inputs are processed in order. On $x_k$ the learner sees the
labeled inputs revealed so far; if it abstains, the pair $(x_k, c(x_k))$ is revealed and the count
increases by one; if it gives a label, nothing is revealed. The number is the count after $x_m$,
starting from $S$.

Source: the protocol of L. Li, M. L. Littman, T. J. Walsh and A. L. Strehl, *Knows what it knows: a
framework for self-aware learning*, Machine Learning 82 (2011); written here as a recursion on the
inputs. -/
def abstentions (L : Learner X) (c : X → Bool) : List (X × Bool) → List X → ℕ
  | _, [] => 0
  | seen, x :: rest =>
    match L seen x with
    | none => abstentions L c (seen ++ [(x, c x)]) rest + 1
    | some _ => abstentions L c seen rest

/-- **Number of wrong labels of a learner.** For a deterministic learner $L$, a target
$c : X \to \{\mathrm{true}, \mathrm{false}\}$, a list $S$ of labeled inputs already revealed and a
list of inputs $x_1, \dots, x_m$, processed as for the number of abstentions: on $x_k$ the learner
sees the labeled inputs revealed so far; after an abstention the pair $(x_k, c(x_k))$ is revealed; a
label $y \ne c(x_k)$ counts one. The number is the count after $x_m$, starting from $S$.

Source: the protocol of L. Li, M. L. Littman, T. J. Walsh and A. L. Strehl, *Knows what it knows: a
framework for self-aware learning*, Machine Learning 82 (2011); written here as a recursion on the
inputs. -/
def wrongAnswers (L : Learner X) (c : X → Bool) : List (X × Bool) → List X → ℕ
  | _, [] => 0
  | seen, x :: rest =>
    match L seen x with
    | none => wrongAnswers L c (seen ++ [(x, c x)]) rest
    | some y => wrongAnswers L c seen rest + if y = c x then 0 else 1

/-- **A learner that is never wrong on a class.** For a deterministic learner $L$ and a finite class
$C$ of maps $X \to \{\mathrm{true}, \mathrm{false}\}$: for every target $c \in C$ and every list of
inputs, starting from no revealed input, every label that $L$ gives equals the label of $c$.

Source: the accuracy condition of the protocol of L. Li, M. L. Littman, T. J. Walsh and A. L.
Strehl, *Knows what it knows: a framework for self-aware learning*, Machine Learning 82 (2011);
written here in its exact form, for a finite class with binary labels. -/
def IsNeverWrong (L : Learner X) (C : Finset (X → Bool)) : Prop :=
  ∀ c ∈ C, ∀ xs : List X, wrongAnswers L c [] xs = 0

/-- **Version-space learner.** For a finite class $C$ of maps
$X \to \{\mathrm{true}, \mathrm{false}\}$: on a list $S$ of revealed labeled inputs and an input
$x$, let $V$ be the set of hypotheses of $C$ that agree with every label in $S$. The learner gives
true if every $h \in V$ has $h(x) = \mathrm{true}$, else false if every $h \in V$ has
$h(x) = \mathrm{false}$, and abstains otherwise. When $V$ is empty it gives true.

Source: the enumeration algorithm of L. Li, M. L. Littman, T. J. Walsh and A. L. Strehl, *Knows what
it knows: a framework for self-aware learning*, Machine Learning 82 (2011); written here with the
version space of the halving algorithm of N. Littlestone, *Learning quickly when irrelevant
attributes abound: a new linear-threshold algorithm*, Machine Learning 2 (1988). -/
def vsLearner (C : Finset (X → Bool)) : Learner X := fun S x =>
  if ∀ c ∈ versionSpace C S, c x = true then some true
  else if ∀ c ∈ versionSpace C S, c x = false then some false else none

/-- **Labels of a target on a list of inputs.** For a map
$c : X \to \{\mathrm{true}, \mathrm{false}\}$ and a list of inputs $x_1, \dots, x_m$, the list of
pairs $(x_1, c(x_1)), \dots, (x_m, c(x_m))$.

Source: introduced here, as notation. -/
def labeled (c : X → Bool) (xs : List X) : List (X × Bool) := xs.map fun x => (x, c x)

/-- **List of splitting inputs for a target.** For a finite class $C$ of maps $X \to
\{\mathrm{true}, \mathrm{false}\}$, a map $c$ and a list of inputs $x_1, \dots, x_m$: for every $k$
with $1 \le k \le m$, some hypothesis of $C$ that agrees with $c$ on $x_1, \dots, x_{k-1}$ differs
from $c$ at $x_k$, that is, $x_k$ still splits the hypotheses consistent with the earlier labels of
$c$.

Source: introduced here, as notation. -/
def IsSplittingChain (C : Finset (X → Bool)) (c : X → Bool) (xs : List X) : Prop :=
  ∀ i (hi : i < xs.length), ∃ c' ∈ versionSpace C (labeled c (xs.take i)), c' xs[i] ≠ c xs[i]

/-- **Splitting depth of a class.** For a finite class $C$ of maps
$X \to \{\mathrm{true}, \mathrm{false}\}$, the length of the longest list of inputs along which, for
one target $c \in C$, every input still splits the hypotheses of $C$ consistent with the earlier
labels of $c$: the supremum of the lengths of such lists over the targets $c \in C$. These lengths
are at most $|C| - 1$, and the supremum is $0$ for the empty class.

Source: introduced here, as notation. -/
noncomputable def splitDepth (C : Finset (X → Bool)) : ℕ :=
  sSup {k | ∃ c ∈ C, ∃ xs : List X, xs.length = k ∧ IsSplittingChain C c xs}

/-! ### Version spaces and chains -/

-- Membership in a version space.
private theorem mem_versionSpace {C : Finset (X → Bool)} {S : List (X × Bool)} {c : X → Bool} :
    c ∈ versionSpace C S ↔ c ∈ C ∧ ∀ e ∈ S, c e.1 = e.2 := by
  simp [versionSpace, List.all_eq_true]

-- A target is consistent with its own labels.
private theorem consistent_labeled (c : X → Bool) (xs : List X) :
    ∀ e ∈ labeled c xs, c e.1 = e.2 := by
  intro e he
  simp only [labeled, List.mem_map] at he
  obtain ⟨x, -, rfl⟩ := he
  rfl

-- Labels of the first `i + 1` inputs.
private theorem labeled_take_succ (c : X → Bool) (xs : List X) (i : ℕ) (hi : i < xs.length) :
    labeled c (xs.take (i + 1)) = labeled c (xs.take i) ++ [(xs[i], c xs[i])] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [labeled, List.map_append, Option.toList_some, List.map_cons, List.map_nil]

-- Two targets that agree on the inputs give the same labels.
private theorem labeled_congr {c c' : X → Bool} {xs : List X} (h : ∀ x ∈ xs, c' x = c x) :
    labeled c' xs = labeled c xs := by
  simp only [labeled]
  exact List.map_congr_left fun x hx => by rw [h x hx]

-- A chain of splitting queries from a given history.
private def ChainFrom (C : Finset (X → Bool)) (c : X → Bool) (seen : List (X × Bool))
    (xs : List X) : Prop :=
  ∀ i (hi : i < xs.length), ∃ c' ∈ versionSpace C (seen ++ labeled c (xs.take i)),
    c' xs[i] ≠ c xs[i]

-- A chain from the history `seen` that starts with `y`.
private theorem chainFrom_cons {C : Finset (X → Bool)} {c : X → Bool} {seen : List (X × Bool)}
    {y : X} {ys : List X} (h0 : ∃ c' ∈ versionSpace C seen, c' y ≠ c y)
    (h : ChainFrom C c (seen ++ [(y, c y)]) ys) : ChainFrom C c seen (y :: ys) := by
  intro i hi
  cases i with
  | zero => simpa [labeled] using h0
  | succ i =>
    have := h i (by simpa using hi)
    simpa [labeled, List.take_succ_cons] using this

-- The tail of a chain is a chain from the history extended by the first labeled input.
private theorem chainFrom_tail {C : Finset (X → Bool)} {c : X → Bool} {seen : List (X × Bool)}
    {y : X} {ys : List X} (h : ChainFrom C c seen (y :: ys)) :
    (∃ c' ∈ versionSpace C seen, c' y ≠ c y) ∧ ChainFrom C c (seen ++ [(y, c y)]) ys := by
  refine ⟨?_, fun i hi => ?_⟩
  · obtain ⟨c', hc', hne⟩ := h 0 (by simp)
    simp only [List.getElem_cons_zero] at hne
    exact ⟨c', by simpa [labeled] using hc', hne⟩
  have := h (i + 1) (by simpa using hi)
  simpa [labeled, List.take_succ_cons] using this

-- Along a chain the version space loses a hypothesis at every query.
private theorem length_add_one_le_card {C : Finset (X → Bool)} {c : X → Bool} :
    ∀ (ys : List X) (seen : List (X × Bool)), ChainFrom C c seen ys →
      c ∈ versionSpace C seen → ys.length + 1 ≤ (versionSpace C seen).card
  | [], seen, _, hc => by simpa using Finset.card_pos.2 ⟨c, hc⟩
  | y :: ys, seen, h, hc => by
    obtain ⟨⟨c', hc', hne⟩, htail⟩ := chainFrom_tail h
    have hc1 : c ∈ versionSpace C (seen ++ [(y, c y)]) := by
      rw [versionSpace_append_singleton]
      exact Finset.mem_filter.2 ⟨hc, rfl⟩
    have ih := length_add_one_le_card ys _ htail hc1
    have hlt : (versionSpace C (seen ++ [(y, c y)])).card < (versionSpace C seen).card := by
      rw [versionSpace_append_singleton]
      refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => hne ?_⟩
      exact (Finset.mem_filter.1 (hsub hc')).2
    simp only [List.length_cons]
    omega

-- Every chain is at most one shorter than the class.
private theorem chain_length_le {C : Finset (X → Bool)} {c : X → Bool} (hc : c ∈ C)
    {xs : List X} (h : IsSplittingChain C c xs) : xs.length ≤ C.card - 1 := by
  have hv : versionSpace C [] = C := by ext c; simp [versionSpace]
  have := length_add_one_le_card (C := C) (c := c) xs [] (fun i hi => by
    simpa using h i hi) (by rw [hv]; exact hc)
  rw [hv] at this
  omega

-- The set of chain lengths is bounded.
private theorem bddAbove_chains (C : Finset (X → Bool)) :
    BddAbove {k | ∃ c ∈ C, ∃ xs : List X, xs.length = k ∧ IsSplittingChain C c xs} := by
  refine ⟨C.card - 1, ?_⟩
  rintro k ⟨c, hc, xs, rfl, h⟩
  exact chain_length_le hc h

-- Every chain is at most as long as the splitting depth.
private theorem le_splitDepth {C : Finset (X → Bool)} {c : X → Bool} (hc : c ∈ C)
    {xs : List X} (h : IsSplittingChain C c xs) : xs.length ≤ splitDepth C :=
  le_csSup (bddAbove_chains C) ⟨c, hc, xs, rfl, h⟩

/-! ### The version-space learner -/

-- The version-space learner is never wrong after a history consistent with the target.
private theorem wrongAnswers_vsLearner {C : Finset (X → Bool)} {c : X → Bool} :
    ∀ (xs : List X) (seen : List (X × Bool)), c ∈ versionSpace C seen →
      wrongAnswers (vsLearner C) c seen xs = 0
  | [], _, _ => rfl
  | x :: xs, seen, hc => by
    have hc1 : c ∈ versionSpace C (seen ++ [(x, c x)]) := by
      rw [versionSpace_append_singleton]
      exact Finset.mem_filter.2 ⟨hc, rfl⟩
    by_cases h1 : ∀ c' ∈ versionSpace C seen, c' x = true
    · have hv : vsLearner C seen x = some true := by unfold vsLearner; exact ite_eq_left h1
      simp only [wrongAnswers, hv, h1 c hc, ↓reduceIte, add_zero]
      exact wrongAnswers_vsLearner xs seen hc
    · by_cases h2 : ∀ c' ∈ versionSpace C seen, c' x = false
      · have hv : vsLearner C seen x = some false := by
          unfold vsLearner; rw [ite_eq_right h1]; exact ite_eq_left h2
        simp only [wrongAnswers, hv, h2 c hc, ↓reduceIte, add_zero]
        exact wrongAnswers_vsLearner xs seen hc
      · have hv : vsLearner C seen x = none := by
          unfold vsLearner; rw [ite_eq_right h1, ite_eq_right h2]
        simp only [wrongAnswers, hv]
        exact wrongAnswers_vsLearner xs _ hc1

-- The abstentions of the version-space learner form a chain.
private theorem exists_chain_vsLearner {C : Finset (X → Bool)} {c : X → Bool} :
    ∀ (xs : List X) (seen : List (X × Bool)), c ∈ versionSpace C seen →
      ∃ ys : List X, ys.length = abstentions (vsLearner C) c seen xs ∧ ChainFrom C c seen ys
  | [], _, _ => ⟨[], rfl, fun i hi => absurd hi (by simp)⟩
  | x :: xs, seen, hc => by
    have hc1 : c ∈ versionSpace C (seen ++ [(x, c x)]) := by
      rw [versionSpace_append_singleton]
      exact Finset.mem_filter.2 ⟨hc, rfl⟩
    by_cases h1 : ∀ c' ∈ versionSpace C seen, c' x = true
    · have hv : vsLearner C seen x = some true := by unfold vsLearner; exact ite_eq_left h1
      simp only [abstentions, hv]
      exact exists_chain_vsLearner xs seen hc
    · by_cases h2 : ∀ c' ∈ versionSpace C seen, c' x = false
      · have hv : vsLearner C seen x = some false := by
          unfold vsLearner; rw [ite_eq_right h1]; exact ite_eq_left h2
        simp only [abstentions, hv]
        exact exists_chain_vsLearner xs seen hc
      · have hv : vsLearner C seen x = none := by
          unfold vsLearner; rw [ite_eq_right h1, ite_eq_right h2]
        simp only [abstentions, hv]
        obtain ⟨ys, hlen, hch⟩ := exists_chain_vsLearner xs _ hc1
        refine ⟨x :: ys, by simp [hlen], chainFrom_cons ?_ hch⟩
        push Not at h1 h2
        obtain ⟨c1, hc1', h1'⟩ := h1
        obtain ⟨c2, hc2', h2'⟩ := h2
        cases hcx : c x
        · exact ⟨c2, hc2', by simpa [hcx] using h2'⟩
        · exact ⟨c1, hc1', by simpa [hcx] using h1'⟩

/-- **For every finite class of binary hypotheses, the deterministic version-space learner is never
wrong and, for every target of the class and every list of inputs chosen by an adversary, abstains
at most as many times as the splitting depth of the class, which is at most the number of hypotheses
minus one.** Let $C$ be a finite class of maps $X \to \{\mathrm{true}, \mathrm{false}\}$ and $D(C)$
its splitting depth: the length of the longest list of inputs along which, for one target $c \in C$,
every input still splits the hypotheses of $C$ consistent with the earlier labels of $c$. Then:

1. the version-space learner, which gives a label exactly when all hypotheses of $C$ consistent with
   the revealed labels agree on it, is never wrong on $C$;
2. for every target $c \in C$ and every list of inputs, starting from no revealed input, it abstains
   at most $D(C)$ times;
3. every list of inputs along which, for a target $c \in C$, every input splits the hypotheses
   consistent with the earlier labels of $c$ has length at most $|C| - 1$;
4. $D(C) \le |C| - 1$.

For the empty class, items 1 to 3 are vacuous, and $|C| - 1$ is read as $0$.

Source: in substance, the enumeration algorithm and its bound $|C| - 1$ on the abstentions are in L.
Li, M. L. Littman, T. J. Walsh and A. L. Strehl, *Knows what it knows: a framework for self-aware
learning*, Machine Learning 82 (2011) and L. Li, M. L. Littman and T. J. Walsh, *Knows what it
knows: a framework for self-aware learning*, Proceedings of the 25th International Conference on
Machine Learning (ICML 2008). Derived here: the bound by the splitting depth. -/
theorem vsLearner_spec (C : Finset (X → Bool)) :
    IsNeverWrong (vsLearner C) C ∧
    (∀ c ∈ C, ∀ xs : List X, abstentions (vsLearner C) c [] xs ≤ splitDepth C) ∧
    (∀ c ∈ C, ∀ xs : List X, IsSplittingChain C c xs → xs.length ≤ C.card - 1) ∧
    splitDepth C ≤ C.card - 1 := by
  have hv : versionSpace C [] = C := by ext c; simp [versionSpace]
  refine ⟨fun c hc xs => wrongAnswers_vsLearner xs [] (by rw [hv]; exact hc),
    fun c hc xs => ?_, fun c hc xs h => chain_length_le hc h, ?_⟩
  · obtain ⟨ys, hlen, hch⟩ := exists_chain_vsLearner (C := C) xs [] (by rw [hv]; exact hc)
    rw [← hlen]
    exact le_splitDepth hc fun i hi => by simpa using hch i hi
  · refine csSup_le' ?_
    rintro k ⟨c, hc, xs, rfl, h⟩
    exact chain_length_le hc h

/-! ### The lower bound -/

-- Inputs on which the learner abstains add their labels to the history.
private theorem append_of_abstain (L : Learner X) (c : X → Bool) :
    ∀ (l r : List X) (seen : List (X × Bool)),
      (∀ j (hj : j < l.length), L (seen ++ labeled c (l.take j)) l[j] = none) →
      abstentions L c seen (l ++ r) = abstentions L c (seen ++ labeled c l) r + l.length ∧
      wrongAnswers L c seen (l ++ r) = wrongAnswers L c (seen ++ labeled c l) r
  | [], r, seen, _ => by simp [labeled]
  | x :: l, r, seen, h => by
    have h0 : L seen x = none := by
      have h0' := h 0 (by simp)
      rw [List.getElem_cons_zero] at h0'
      simpa [labeled] using h0'
    have h' : ∀ j (hj : j < l.length),
        L ((seen ++ [(x, c x)]) ++ labeled c (l.take j)) l[j] = none := by
      intro j hj
      have hj' := h (j + 1) (by simpa using hj)
      rw [List.getElem_cons_succ] at hj'
      simpa [labeled, List.take_succ_cons] using hj'
    obtain ⟨ih1, ih2⟩ := append_of_abstain L c l r (seen ++ [(x, c x)]) h'
    have e : seen ++ [(x, c x)] ++ labeled c l = seen ++ labeled c (x :: l) := by
      simp [labeled]
    refine ⟨?_, ?_⟩
    · simp only [List.cons_append, abstentions, h0, ih1, e, List.length_cons]
      ring
    · simp only [List.cons_append, wrongAnswers, h0, ih2, e]

-- Along a chain, a never-wrong learner abstains at every input.
private theorem abstain_of_chain {C : Finset (X → Bool)} {L : Learner X}
    (hL : IsNeverWrong L C) {c : X → Bool} (hc : c ∈ C) {xs : List X}
    (hch : IsSplittingChain C c xs) :
    ∀ i (hi : i < xs.length), L (labeled c (xs.take i)) xs[i] = none := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    obtain ⟨c', hc', hne⟩ := hch i hi
    rw [mem_versionSpace] at hc'
    obtain ⟨hc'C, hcons⟩ := hc'
    -- `c'` agrees with `c` on the first `i` inputs
    have hagree : ∀ x ∈ xs.take i, c' x = c x := by
      intro x hx
      have := hcons (x, c x) (by simp only [labeled, List.mem_map]; exact ⟨x, hx, rfl⟩)
      exact this
    -- both targets see the same history before input `i`
    have hpre : ∀ (d : X → Bool), (∀ x ∈ xs.take i, d x = c x) →
        ∀ j (hj : j < (xs.take i).length),
          L ([] ++ labeled d ((xs.take i).take j)) (xs.take i)[j] = none := by
      intro d hd j hj
      have hji : j < i := by simp at hj; omega
      have hjx : j < xs.length := by simp at hj; omega
      have htake : (xs.take i).take j = xs.take j := by
        rw [List.take_take, min_eq_left hji.le]
      rw [htake, List.nil_append, List.getElem_take]
      rw [labeled_congr (c := c) (c' := d) fun x hx => hd x (by
        rw [← htake] at hx; exact List.mem_of_mem_take hx)]
      exact ih j hji hjx
    have hrun : ∀ (d : X → Bool), d ∈ C → (∀ x ∈ xs.take i, d x = c x) →
        wrongAnswers L d [] (xs.take i ++ [xs[i]]) =
          match L (labeled c (xs.take i)) xs[i] with
          | none => 0
          | some y => if y = d xs[i] then 0 else 1 := by
      intro d hdC hd
      rw [(append_of_abstain L d (xs.take i) [xs[i]] [] (hpre d hd)).2, List.nil_append,
        labeled_congr hd]
      cases hLy : L (labeled c (xs.take i)) xs[i] with
      | none => simp [wrongAnswers, hLy]
      | some y => simp [wrongAnswers, hLy]
    cases hLy : L (labeled c (xs.take i)) xs[i] with
    | none => rfl
    | some y =>
      exfalso
      have h1 := hrun c hc fun x _ => rfl
      have h2 := hrun c' hc'C hagree
      rw [hL c hc, hLy] at h1
      rw [hL c' hc'C, hLy] at h2
      simp only at h1 h2
      by_cases hy : y = c xs[i]
      · rw [ite_eq_right (by rw [hy]; exact fun h => hne h.symm)] at h2
        exact absurd h2 (by norm_num)
      · rw [ite_eq_right hy] at h1
        exact absurd h1 (by norm_num)

/-- **Every deterministic learner that is never wrong on a nonempty finite class of binary
hypotheses abstains, for some target of the class and some list of inputs chosen by an adversary, as
many times as the splitting depth of the class.** Let $C$ be a nonempty finite class of maps
$X \to \{\mathrm{true}, \mathrm{false}\}$, $D(C)$ its splitting depth, the length of the longest
list of inputs along which, for one target $c \in C$, every input still splits the hypotheses of $C$
consistent with the earlier labels of $c$, and $L$ a deterministic learner that is never wrong on
$C$. Then there are a target $c \in C$ and a list of $D(C)$ inputs on which $L$, starting from no
revealed input, abstains $D(C)$ times, that is, at every input.

Source: in substance, for learners that may make no mistake, the least number of abstentions on a
finite class is the case of no mistake of the dimension of C. Zhang and K. Chaudhuri, *The extended
Littlestone's dimension for learning with mistakes and abstentions*, Conference on Learning Theory
(COLT 2016), which gives the least number of abstentions when a given number of mistakes is allowed;
the trade-off between mistakes and abstentions is the subject of A. Sayedi, M. Zadimoghaddam and A.
Blum, *Trading off mistakes and don't-know predictions*, Advances in Neural Information Processing
Systems 23 (NIPS 2010). Derived here: this number as the length of a longest list of splitting
inputs for one target, with its proof. -/
theorem exists_abstentions_eq_splitDepth {C : Finset (X → Bool)} (hC : C.Nonempty)
    {L : Learner X} (hL : IsNeverWrong L C) :
    ∃ c ∈ C, ∃ xs : List X, xs.length = splitDepth C ∧ abstentions L c [] xs = splitDepth C := by
  obtain ⟨c₀, hc₀⟩ := hC
  have hne : {k | ∃ c ∈ C, ∃ xs : List X, xs.length = k ∧ IsSplittingChain C c xs}.Nonempty :=
    ⟨0, c₀, hc₀, [], rfl, fun i hi => absurd hi (by simp)⟩
  obtain ⟨c, hc, xs, hlen, hch⟩ := Nat.sSup_mem hne (bddAbove_chains C)
  refine ⟨c, hc, xs, hlen, ?_⟩
  have h := (append_of_abstain L c xs [] [] fun j hj => by
    simpa using abstain_of_chain hL hc hch j hj).1
  rw [List.append_nil] at h
  rw [h]
  simp only [abstentions, zero_add]
  exact hlen

/-- **Singletons on $n$ points.** For a natural number $n$, the class of the maps $e_j$,
$j \in \{0, \dots, n - 1\}$, on $\{0, \dots, n - 1\}$ with $e_j(i) = \mathrm{true}$ exactly when
$i = j$.

Source: introduced here, as notation. -/
def singletons (n : ℕ) : Finset (Fin n → Bool) := univ.image fun j i => decide (i = j)

/-- **Thresholds on $n$ points.** For a natural number $n$, the class of the maps $t_j$,
$j \in \{0, \dots, n\}$, on $\{0, \dots, n - 1\}$ with $t_j(i) = \mathrm{true}$ exactly when
$j \le i$.

Source: introduced here, as notation. -/
def thresholds (n : ℕ) : Finset (Fin n → Bool) :=
  univ.image fun j : Fin (n + 1) => fun i : Fin n => decide (j.val ≤ i.val)

/-- **Learner that predicts true at points already labeled true.** For a natural number $n$, the
deterministic learner on $\{0, \dots, n - 1\}$ that sees every earlier labeled example, as in online
classification with mistakes, and predicts true at $x$ exactly when the pair $(x, \mathrm{true})$ is
among the earlier labeled examples.

Source: introduced here, as notation. -/
def firstTrue {n : ℕ} (S : List (Fin n × Bool)) (x : Fin n) : Bool := decide ((x, true) ∈ S)

/-! ### Singletons and thresholds -/

-- Entries of the first inputs `0, 1, …` of `Fin n`.
private theorem val_getElem_take_finRange {n m i : ℕ}
    (hi : i < ((List.finRange n).take m).length) : ((List.finRange n).take m)[i].val = i := by
  simp

-- Inputs among the first `i` points of `Fin n` are below `i`.
private theorem val_lt_of_mem_take {n i : ℕ} {y : Fin n} (hy : y ∈ (List.finRange n).take i) :
    y.val < i := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hy
  rw [val_getElem_take_finRange]
  simp at hk
  omega

-- The labels of a target on the first inputs.
private theorem mem_labeled {c : X → Bool} {xs : List X} {e : X × Bool}
    (he : e ∈ labeled c xs) : e.1 ∈ xs ∧ e.2 = c e.1 := by
  simp only [labeled, List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact ⟨hx, rfl⟩

-- The class of singletons has `n` hypotheses.
private theorem card_singletons (n : ℕ) : (singletons n).card = n := by
  rw [singletons, card_image_of_injective _ fun j k h => ?_, card_univ, Fintype.card_fin]
  have := congrFun h j
  simpa using this.symm

-- The class of thresholds has `n + 1` hypotheses.
private theorem card_thresholds (n : ℕ) : (thresholds n).card = n + 1 := by
  rw [thresholds, card_image_of_injective _ fun j k h => ?_, card_univ, Fintype.card_fin]
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have := congrFun h ⟨j.val, by omega⟩
    simp at this
    omega
  · have := congrFun h ⟨k.val, by omega⟩
    simp at this
    omega

-- A learner that predicts `true` exactly at a point already labeled `true` errs at most once on
-- a singleton.
private theorem mistakes_firstTrue_aux {n : ℕ} (j : Fin n) :
    ∀ (S p : List (Fin n × Bool)), (∀ e ∈ p, e.2 = decide (e.1 = j)) →
      (∀ e ∈ S, e.2 = decide (e.1 = j)) →
      mistakes (fun s => firstTrue (p ++ s)) S + (if (j, true) ∈ p then 1 else 0) ≤ 1
  | [], p, _, _ => by
    simp only [mistakes_nil, zero_add]
    split_ifs <;> omega
  | (x, b) :: S, p, hp, hS => by
    have hb : b = decide (x = j) := hS (x, b) (by simp)
    have hp' : ∀ e ∈ p ++ [(x, b)], e.2 = decide (e.1 = j) := by
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact hp e he
      · rw [List.mem_singleton] at he
        rw [he]
        exact hb
    have ih := mistakes_firstTrue_aux j S (p ++ [(x, b)]) hp' fun e he => hS e (by simp [he])
    have hfun : (fun s => firstTrue (p ++ (x, b) :: s)) =
        fun s => firstTrue ((p ++ [(x, b)]) ++ s) := by simp
    rw [mistakes_cons, hfun]
    -- a point labeled `true` in the history is `j`
    have htrue : ∀ y, (y, true) ∈ p → y = j := by
      intro y hy
      have := hp (y, true) hy
      simpa using this.symm
    simp only [firstTrue, List.append_nil]
    by_cases hx : x = j
    · subst hx
      have hjb : b = true := by simp [hb]
      subst hjb
      have hmem : ((x, true) ∈ p ++ [(x, true)]) := by simp
      rw [ite_eq_left hmem] at ih
      by_cases hin : (x, true) ∈ p
      · simp only [hin, decide_true, ↓reduceIte]
        omega
      · simp only [hin, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
    · have hbf : b = false := by simp [hb, hx]
      subst hbf
      have hnx : (x, true) ∉ p := fun h => hx (htrue x h)
      have hiff : ((j, true) ∈ p ++ [(x, false)]) ↔ (j, true) ∈ p := by simp
      simp only [hnx, decide_false, ↓reduceIte, zero_add]
      by_cases hin : (j, true) ∈ p
      · rw [ite_eq_left (hiff.2 hin)] at ih
        simp only [hin, ↓reduceIte]
        omega
      · rw [ite_eq_right (fun h => hin (hiff.1 h))] at ih
        simp only [hin, ↓reduceIte]
        omega

/-- **The class of the $n \ge 1$ singletons on $n$ points has splitting depth $n - 1$, while a
deterministic learner that may err, and sees every earlier label, makes at most one mistake on every
list of examples labeled by a singleton.** Let $n \ge 1$ and let $C$ consist of the $n$ maps $e_j$
on $\{0, \dots, n - 1\}$ with $e_j(i) = \mathrm{true}$ exactly when $i = j$. Then:

1. the splitting depth of $C$, the length of the longest list of inputs along which, for one target
   in $C$, every input still splits the hypotheses of $C$ consistent with the earlier labels, is
   $n - 1$;
2. the learner that predicts true at $x$ exactly when $(x, \mathrm{true})$ is among the earlier
   labeled examples makes at most one mistake on every list of labeled examples that some $e_j$
   labels.

Source: derived here. -/
theorem splitDepth_singletons {n : ℕ} (hn : 1 ≤ n) :
    splitDepth (singletons n) = n - 1 ∧
    ∀ S : List (Fin n × Bool), (∃ c ∈ singletons n, ∀ e ∈ S, c e.1 = e.2) →
      mistakes firstTrue S ≤ 1 := by
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · have := (vsLearner_spec (singletons n)).2.2.2
    rwa [card_singletons] at this
  · -- the chain of the first n − 1 points for the singleton at the last point
    set last : Fin n := ⟨n - 1, by omega⟩ with hlast
    set c : Fin n → Bool := fun i => decide (i = last) with hc
    set xs := (List.finRange n).take (n - 1) with hxs
    have hlen : xs.length = n - 1 := by simp [hxs]
    rw [← hlen]
    refine le_splitDepth (c := c) (mem_image.2 ⟨last, mem_univ _, rfl⟩) fun i hi => ?_
    have hval : xs[i].val = i := val_getElem_take_finRange hi
    have hin : i < n - 1 := by simpa [hlen] using hi
    refine ⟨fun y => decide (y = ⟨i, by omega⟩), mem_versionSpace.2
      ⟨mem_image.2 ⟨⟨i, by omega⟩, mem_univ _, rfl⟩, fun e he => ?_⟩, ?_⟩
    · obtain ⟨hy, he2⟩ := mem_labeled he
      have hlt : e.1.val < i := by
        rw [hxs, List.take_take, min_eq_left (by omega)] at hy
        exact val_lt_of_mem_take hy
      rw [he2, hc]
      have h1 : e.1 ≠ ⟨i, by omega⟩ := fun h => by rw [h] at hlt; simp at hlt
      have h2 : e.1 ≠ last := fun h => by rw [h, hlast] at hlt; simp at hlt; omega
      simp [h1, h2]
    · have h1 : xs[i] = ⟨i, by omega⟩ := Fin.ext hval
      have h2 : (⟨i, by omega⟩ : Fin n) ≠ last := fun h => by
        rw [hlast, Fin.mk.injEq] at h; omega
      simp [hc, h1, h2]
  · rintro S ⟨c, hc, hcS⟩
    obtain ⟨j, -, rfl⟩ := mem_image.1 hc
    have := mistakes_firstTrue_aux j S [] (by simp) fun e he => (hcS e he).symm
    simpa using this

/-- **The class of the $n + 1$ thresholds on $n$ points has splitting depth $n$, while the halving
algorithm makes at most $\log_2(n + 1)$ mistakes on every list of examples labeled by a threshold.**
Let $n$ be a natural number and let $C$ consist of the maps $t_j$, $j \in \{0, \dots, n\}$, on
$\{0, \dots, n - 1\}$ with $t_j(i) = \mathrm{true}$ exactly when $j \le i$. Then:

1. the splitting depth of $C$, the length of the longest list of inputs along which, for one target
   in $C$, every input still splits the hypotheses of $C$ consistent with the earlier labels, is
   $n$;
2. for every list of labeled examples that some $t_j$ labels, the number $M$ of mistakes of the
   halving algorithm on $C$, which predicts the majority label of the hypotheses consistent with the
   earlier labels, satisfies $2^M \le n + 1$.

Source: item 2 is a case of the mistake bound of the halving algorithm, N. Littlestone, *Learning
quickly when irrelevant attributes abound: a new linear-threshold algorithm*, Machine Learning 2
(1988); S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014, Chapter 21. Derived here: item 1. -/
theorem splitDepth_thresholds (n : ℕ) :
    splitDepth (thresholds n) = n ∧
    ∀ S : List (Fin n × Bool), (∃ c ∈ thresholds n, ∀ e ∈ S, c e.1 = e.2) →
      2 ^ mistakes (halvingPredict (thresholds n)) S ≤ n + 1 := by
  refine ⟨le_antisymm ?_ ?_, fun S hS => ?_⟩
  · have := (vsLearner_spec (thresholds n)).2.2.2
    rwa [card_thresholds, Nat.add_sub_cancel] at this
  · -- the chain of all points in increasing order for the threshold above every point
    set top : Fin (n + 1) := ⟨n, by omega⟩ with htop
    set c : Fin n → Bool := fun i => decide (top.val ≤ i.val) with hc
    have hlen : (List.finRange n).length = n := List.length_finRange
    conv_lhs => rw [← hlen]
    refine le_splitDepth (c := c) (mem_image.2 ⟨top, mem_univ _, rfl⟩) fun i hi => ?_
    have hval : (List.finRange n)[i].val = i := by simp
    have hin : i < n := by simpa using hi
    refine ⟨fun y => decide ((⟨i, by omega⟩ : Fin (n + 1)).val ≤ y.val), mem_versionSpace.2
      ⟨mem_image.2 ⟨⟨i, by omega⟩, mem_univ _, rfl⟩, fun e he => ?_⟩, ?_⟩
    · obtain ⟨hy, he2⟩ := mem_labeled he
      have hlt : e.1.val < i := val_lt_of_mem_take hy
      have h3 : e.1.val < n := e.1.isLt
      rw [he2, hc]
      simp only [htop]
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]
    · simp only [hc, htop, hval]
      rw [decide_eq_true (le_refl i), decide_eq_false (by omega)]
      simp
  · have h := halving_mistakes_bound (thresholds n) S hS
    rwa [halvingMistakes_eq_mistakes, card_thresholds] at h

end Cslib.MachineLearning.KnowsWhatItKnows
