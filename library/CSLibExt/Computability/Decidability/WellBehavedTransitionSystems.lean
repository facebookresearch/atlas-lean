/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Decidability.Undecidable
public import CSLibExt.Foundations.Semantics.LTS.WSTS
public import Mathlib.Data.Set.Card

/-!
# Termination and boundedness of well behaved transition systems are undecidable

An ordered transition system is a set of states with a transition relation and a quasi-ordering.
It is well behaved when it is monotone and its ordering has no infinite antichain; unlike for a
well-structured system, the ordering need not be well founded.

A countable class of ordered transition systems, with states coded by natural numbers, is
post-effective when Turing machines decide its transition relations and its orderings and compute
the number of successors of a state, all uniformly in the index of the system. For one such class
of finitely branching well behaved systems, with strong and strict monotonicity and partial
orderings, no Turing machine decides termination and none decides boundedness.

## Main definitions

* `WSTS.StrictlyStronglyCompatible`: strong and strict monotonicity.
* `IsWBTS`: well behaved transition systems.
* `OrderedTransitionSystemClass`: countable classes of ordered transition systems with coded
  states; `IsEffective`, `IsPostEffective`, `TerminationProblem` and `BoundednessProblem`.

## Main results

* `exists_isPostEffective_not_tm2Decidable_termination_boundedness`: the undecidability theorem.

## Implementation notes

The witness runs partial recursive codes with the step-bounded evaluator
`Nat.Partrec.Code.evaln`. System `i` has the nonpositive integers as states, and `x` steps to
`x - 1` exactly when the code numbered `i` does not halt on input `0` within `|x|` steps. From `0`
the system has an infinite run, equivalently infinitely many reachable states, exactly when that
code does not halt on input `0`.

## References

* M. Blondin, A. Finkel and P. McKenzie, *Well Behaved Transition Systems*, Logical Methods in
  Computer Science 13(3), 2017, https://doi.org/10.23638/LMCS-13(3:24)2017, Lemma 5.1 in the
  numbering of arXiv:1608.02636v3 (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib

open Computability Turing Encodable
open Cslib.Decidability
open Nat.Partrec (Code)

/-- **Strong and strict monotonicity.** Let $S$ be a set with a quasi-ordering $\le$ and a
transition relation $\to$, and write $x < y$ when $x \le y$ and not $y \le x$. The system is
strongly and strictly monotone when both of the following hold:

* if $s \to s'$ and $s \le t$, then $t \to t'$ for some $t'$ with $s' \le t'$;
* if $s \to s'$ and $s < t$, then $t \to t'$ for some $t'$ with $s' < t'$. -/
def WSTS.StrictlyStronglyCompatible {S : Type*} [Preorder S] (step : S → S → Prop) : Prop :=
  WSTS.StronglyCompatible step ∧
    ∀ {s t s'}, s < t → step s s' → ∃ t', step t t' ∧ s' < t'

/-- **Well behaved transition systems.** Let $S$ be a set with a quasi-ordering $\le$ and a
transition relation $\to$. The system is well behaved when

* it is monotone: if $s \to s'$ and $s \le t$, then $t$ reaches in zero or more steps some $t'$
  with $s' \le t'$;
* it has no infinite antichain: every set of pairwise incomparable states is finite.

The ordering is not assumed to be well founded or antisymmetric. -/
structure IsWBTS {S : Type*} [Preorder S] (step : S → S → Prop) : Prop where
  /-- Monotonicity of the transition relation. -/
  compat : ∀ {s t s'}, s ≤ t → step s s' → ∃ t', Relation.ReflTransGen step t t' ∧ s' ≤ t'
  /-- Every antichain is finite. -/
  finite_of_isAntichain : ∀ A : Set S, IsAntichain (· ≤ ·) A → A.Finite

/-- **Countable classes of ordered transition systems with coded states.** Such a class is a
sequence of ordered transition systems $\mathcal{S}_i = (X_i, \to_i, \le_i)$ for
$i \in \mathbb{N}$, where $X_i$ is a set of states, all contained in one ambient set, $\to_i$ is a
relation on $X_i$ and $\le_i$ is a quasi-ordering of $X_i$. It comes with a set
$K \subseteq \mathbb{N}$ of codes and a surjective map from $K$ onto the union of the sets $X_i$,
such that a multi-stack Turing machine decides, for $i, c \in \mathbb{N}$, whether $(i, c)$ is a
valid pair, that is, whether $c \in K$ and $c$ is mapped to a state of $\mathcal{S}_i$. -/
structure OrderedTransitionSystemClass where
  /-- The ambient set, which contains the states of all the systems. -/
  Ambient : Type
  /-- The set of states of each system. -/
  states : ℕ → Set Ambient
  /-- The quasi-ordering of each system. -/
  preorder : ∀ i, Preorder (states i)
  /-- The transition relation of each system. -/
  step : ∀ i, states i → states i → Prop
  /-- The set of codes. -/
  codes : Set ℕ
  /-- The state that a code stands for. -/
  decode : codes → Ambient
  /-- The codes are mapped onto the states of the systems. -/
  range_decode : Set.range decode = ⋃ i, states i
  /-- The valid pairs of the index of a system and the code of one of its states are decidable. -/
  tm2Decidable_valid :
    TM2Decidable fun p : ℕ × ℕ ↦ ∃ h : p.2 ∈ codes, decode ⟨p.2, h⟩ ∈ states p.1

namespace OrderedTransitionSystemClass

attribute [instance] OrderedTransitionSystemClass.preorder

/-- **Codes of a state.** In a countable class of ordered transition systems with coded states, the
number $c$ is a code of the state $x$ of the $i$-th system when $c$ belongs to the set of codes and
is mapped to $x$. -/
def IsCode (C : OrderedTransitionSystemClass) {i : ℕ} (c : ℕ) (x : C.states i) : Prop :=
  ∃ h : c ∈ C.codes, C.decode ⟨c, h⟩ = x

/-- **Effective classes.** A countable class of ordered transition systems
$\mathcal{S}_i = (X_i, \to_i, \le_i)$ with coded states is effective when multi-stack Turing
machines decide, uniformly in the index $i$, the transition relation and the ordering: given
$(i, c, d) \in \mathbb{N}^3$, one machine decides whether $c$ and $d$ are codes of states
$x, y \in X_i$ with $x \to_i y$, and one decides whether they are codes of states $x, y \in X_i$
with $x \le_i y$. -/
structure IsEffective (C : OrderedTransitionSystemClass) : Prop where
  /-- The transition relation is decidable uniformly in the index of the system. -/
  step : TM2Decidable fun p : ℕ × ℕ × ℕ ↦
    ∃ x y : C.states p.1, C.IsCode p.2.1 x ∧ C.IsCode p.2.2 y ∧ C.step p.1 x y
  /-- The ordering is decidable uniformly in the index of the system. -/
  le : TM2Decidable fun p : ℕ × ℕ × ℕ ↦
    ∃ x y : C.states p.1, C.IsCode p.2.1 x ∧ C.IsCode p.2.2 y ∧ x ≤ y

/-- **Post-effective classes.** A countable class of ordered transition systems
$\mathcal{S}_i = (X_i, \to_i, \le_i)$ with coded states is post-effective when it is effective and
a multi-stack Turing machine computes the number
$|\mathrm{Post}(x)| \in \mathbb{N} \cup \{\infty\}$ of successors $y$ of a state $x$, those with
$x \to_i y$, uniformly in the index $i$. The machine is given the pair $(i, c)$ of the index and a
code $c$ of $x \in X_i$, encoded as a natural number; its output is $0$ if $x$ has infinitely many
successors, and $n + 1$ if $x$ has exactly $n$ successors. Its output on pairs $(i, c)$ where $c$
is not the code of a state of $\mathcal{S}_i$ is unconstrained. -/
structure IsPostEffective (C : OrderedTransitionSystemClass) : Prop extends C.IsEffective where
  /-- The number of successors is computable uniformly in the index of the system. -/
  post : ∃ f : ℕ → ℕ, Nonempty (TM2Computable encodeNat encodeNat f) ∧
    ∀ (i c : ℕ) (x : C.states i), C.IsCode c x →
      {y | C.step i x y}.encard = match f (encode (i, c)) with
        | 0 => ⊤
        | n + 1 => (n : ℕ∞)

/-- **The termination problem.** For a countable class of ordered transition systems
$\mathcal{S}_i = (X_i, \to_i, \le_i)$ with coded states, this is the set of pairs $(i, c)$ of
natural numbers such that $c$ is the code of a state $x \in X_i$ from which $\mathcal{S}_i$
terminates: there is no infinite run $x = x_0 \to_i x_1 \to_i x_2 \to_i \cdots$. -/
def TerminationProblem (C : OrderedTransitionSystemClass) (p : ℕ × ℕ) : Prop :=
  ∃ x : C.states p.1, C.IsCode p.2 x ∧
    ¬∃ r : ℕ → C.states p.1, r 0 = x ∧ ∀ n, C.step p.1 (r n) (r (n + 1))

/-- **The boundedness problem.** For a countable class of ordered transition systems
$\mathcal{S}_i = (X_i, \to_i, \le_i)$ with coded states, this is the set of pairs $(i, c)$ of
natural numbers such that $c$ is the code of a state $x \in X_i$ from which $\mathcal{S}_i$ is
bounded: the set of states reachable from $x$ in zero or more steps is finite. -/
def BoundednessProblem (C : OrderedTransitionSystemClass) (p : ℕ × ℕ) : Prop :=
  ∃ x : C.states p.1, C.IsCode p.2 x ∧ {y | Relation.ReflTransGen (C.step p.1) x y}.Finite

end OrderedTransitionSystemClass

/-! ### The class of step-bounded runs of partial recursive codes -/

/-- The code numbered `i` halts on input `0` within `k` steps. -/
private def haltsBy (i k : ℕ) : Bool :=
  (Code.evaln k (Denumerable.ofNat Code i) 0).isSome

private theorem primrec₂_haltsBy : Primrec₂ haltsBy :=
  Primrec.option_isSome.comp (Code.primrec_evaln.comp (Primrec.pair
    (Primrec.pair Primrec.snd ((Primrec.ofNat Code).comp Primrec.fst)) (Primrec.const 0)))

private theorem haltsBy_mono {i j k : ℕ} (hjk : j ≤ k) (h : haltsBy i j = true) :
    haltsBy i k = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨x, Code.evaln_mono hjk hx⟩

private theorem exists_haltsBy_encode_iff {c : Code} :
    (∃ k, haltsBy (encode c) k = true) ↔ (c.eval 0).Dom := by
  simp only [haltsBy, Denumerable.ofNat_encode, Option.isSome_iff_exists, Part.dom_iff_mem,
    Code.evaln_complete, Option.mem_def]
  exact exists_comm

/-- The `i`-th system of the witness: `x` steps to `x - 1` when the code numbered `i` does not
halt on input `0` within `|x|` steps. -/
private def haltStep (i : ℕ) (x y : Set.Iic (0 : ℤ)) : Prop :=
  (y : ℤ) = x - 1 ∧ haltsBy i (x : ℤ).natAbs = false

/-- The nonpositive integer `-n`. -/
private def negState (n : ℕ) : Set.Iic (0 : ℤ) := ⟨-n, by simp⟩

private theorem negState_natAbs (x : Set.Iic (0 : ℤ)) : negState (x : ℤ).natAbs = x := by
  have hx : (x : ℤ) ≤ 0 := x.2
  exact Subtype.ext (by simp only [negState]; omega)

private theorem negState_injective : Function.Injective negState := fun m n h ↦ by
  have := congrArg Subtype.val h
  simp only [negState] at this
  omega

private theorem negState_le {m n : ℕ} : negState m ≤ negState n ↔ n ≤ m := by
  rw [← Subtype.coe_le_coe]
  simp only [negState]
  omega

private theorem haltStep_negState {i m n : ℕ} :
    haltStep i (negState m) (negState n) ↔ n = m + 1 ∧ haltsBy i m = false := by
  simp only [haltStep, negState, Int.natAbs_neg, Int.natAbs_natCast]
  refine and_congr_left fun _ ↦ ?_
  omega

/-- The witness class: the `i`-th system has the nonpositive integers with their usual order as
states and `haltStep i` as transition relation, and `c` is the code of `-c` in every system. -/
private def haltClass : OrderedTransitionSystemClass where
  Ambient := ℤ
  states _ := Set.Iic 0
  preorder _ := inferInstance
  step := haltStep
  codes := Set.univ
  decode c := -(c : ℤ)
  range_decode := by
    rw [Set.iUnion_const]
    ext z
    simp only [Set.mem_range, Subtype.exists, Set.mem_univ, exists_true_left, Set.mem_Iic]
    exact ⟨fun ⟨n, hn⟩ ↦ by omega, fun hz ↦ ⟨z.natAbs, by omega⟩⟩
  tm2Decidable_valid := tm2Decidable_iff_computablePred.mpr
    (ComputablePred.of_eq (p := fun _ : ℕ × ℕ ↦ True)
      (PrimrecPred.computablePred ⟨fun _ ↦ .isTrue trivial, Primrec.const true⟩) fun p ↦ by simp)

private theorem haltClass_isCode {i c : ℕ} {x : haltClass.states i} :
    haltClass.IsCode c x ↔ x = negState c := by
  simp only [OrderedTransitionSystemClass.IsCode, haltClass, Set.mem_univ, exists_true_left]
  exact ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ congrArg Subtype.val h.symm⟩

private theorem haltClass_exists_isCode {i c : ℕ} {p : haltClass.states i → Prop} :
    (∃ x, haltClass.IsCode c x ∧ p x) ↔ p (negState c) :=
  ⟨fun ⟨_, hx, h⟩ ↦ haltClass_isCode.mp hx ▸ h, fun h ↦ ⟨_, haltClass_isCode.mpr rfl, h⟩⟩

private theorem haltClass_exists_isCode₂ {i c d : ℕ}
    {p : haltClass.states i → haltClass.states i → Prop} :
    (∃ x y, haltClass.IsCode c x ∧ haltClass.IsCode d y ∧ p x y) ↔ p (negState c) (negState d) :=
  ⟨fun ⟨_, _, hx, hy, h⟩ ↦ haltClass_isCode.mp hx ▸ haltClass_isCode.mp hy ▸ h,
    fun h ↦ ⟨_, _, haltClass_isCode.mpr rfl, haltClass_isCode.mpr rfl, h⟩⟩

private theorem haltClass_successors (i c : ℕ) :
    {y | haltStep i (negState c) y} = if haltsBy i c then ∅ else {negState (c + 1)} := by
  ext y
  rw [Set.mem_ofPred_eq, ← negState_natAbs y, haltStep_negState]
  cases haltsBy i c <;> simp [negState_injective.eq_iff]

private theorem haltClass_isPostEffective : haltClass.IsPostEffective where
  step := by
    refine tm2Decidable_iff_computablePred.mpr (PrimrecPred.computablePred
      (p := fun p : ℕ × ℕ × ℕ ↦ p.2.2 = p.2.1 + 1 ∧ haltsBy p.1 p.2.1 = false) ?_ |>.of_eq ?_)
    · exact (Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))).and
          (Primrec.eq.comp (primrec₂_haltsBy.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
            (Primrec.const false))
    · exact fun p ↦ haltStep_negState.symm.trans haltClass_exists_isCode₂.symm
  le := by
    refine tm2Decidable_iff_computablePred.mpr (PrimrecPred.computablePred
      (p := fun p : ℕ × ℕ × ℕ ↦ p.2.2 ≤ p.2.1) ?_ |>.of_eq ?_)
    · exact Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
    · exact fun p ↦ negState_le.symm.trans haltClass_exists_isCode₂.symm
  post := by
    have hf : Primrec fun n : ℕ ↦ bif haltsBy n.unpair.1 n.unpair.2 then 1 else 2 :=
      Primrec.cond (primrec₂_haltsBy.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp Primrec.unpair)) (Primrec.const 1) (Primrec.const 2)
    refine ⟨_, MetaMathlibExt.TM2Recursive.tm2Computable_of_computable hf.to_comp,
      fun i c x hx ↦ ?_⟩
    obtain rfl := haltClass_isCode.mp hx
    refine (congrArg Set.encard (haltClass_successors i c)).trans ?_
    cases h : haltsBy i c <;> simp [h]

private theorem strictlyStronglyCompatible_haltStep (i : ℕ) :
    WSTS.StrictlyStronglyCompatible (haltStep i) := by
  have key {s t s' : Set.Iic (0 : ℤ)} (hst : s ≤ t) (h : haltStep i s s') :
      ∃ t', haltStep i t t' ∧ (t' : ℤ) = t - 1 := by
    have hst' : (s : ℤ) ≤ t := hst
    have ht : (t : ℤ) ≤ 0 := t.2
    refine ⟨⟨t - 1, by simp only [Set.mem_Iic]; omega⟩, ⟨rfl, ?_⟩, rfl⟩
    by_contra hh
    have := haltsBy_mono (by omega : (t : ℤ).natAbs ≤ (s : ℤ).natAbs)
      (Bool.eq_true_of_not_eq_false hh)
    simp [h.2] at this
  constructor
  · intro s t s' hst h
    obtain ⟨t', ht', heq⟩ := key hst h
    refine ⟨t', ht', ?_⟩
    have hst' : (s : ℤ) ≤ t := hst
    have := h.1
    exact Subtype.coe_le_coe.mp (by omega)
  · intro s t s' hst h
    obtain ⟨t', ht', heq⟩ := key hst.le h
    refine ⟨t', ht', ?_⟩
    have hst' : (s : ℤ) < t := hst
    have := h.1
    exact Subtype.coe_lt_coe.mp (by omega)

private theorem isWBTS_haltStep (i : ℕ) : IsWBTS (haltStep i) where
  compat := WSTS.StronglyCompatible.compat (strictlyStronglyCompatible_haltStep i).1
  finite_of_isAntichain _ hA := hA.subsingleton.finite

private theorem finitelyBranching_haltStep (i : ℕ) : WSTS.FinitelyBranching (haltStep i) :=
  fun _ ↦ Set.Subsingleton.finite fun _ hy _ hz ↦ Subtype.ext (hy.1.trans hz.1.symm)

/-- The `i`-th system has an infinite run from `0` exactly when the code numbered `i` halts on input
`0` within no number of steps. -/
private theorem exists_run_iff {i : ℕ} :
    (∃ r : ℕ → Set.Iic (0 : ℤ), r 0 = negState 0 ∧ ∀ n, haltStep i (r n) (r (n + 1))) ↔
      ∀ k, haltsBy i k = false := by
  constructor
  · rintro ⟨r, h0, hr⟩ k
    have hrk : ∀ n, r n = negState n := by
      intro n
      induction n with
      | zero => exact h0
      | succ n ih =>
        have h := hr n
        rw [ih, ← negState_natAbs (r (n + 1)), haltStep_negState] at h
        rw [← negState_natAbs (r (n + 1)), h.1]
    have h := hr k
    rw [hrk, hrk, haltStep_negState] at h
    exact h.2
  · exact fun h ↦ ⟨negState, rfl, fun n ↦ haltStep_negState.mpr ⟨rfl, h n⟩⟩

/-- In the `i`-th system finitely many states are reachable from `0` exactly when the code numbered
`i` halts on input `0` within some number of steps. -/
private theorem finite_reachable_iff {i : ℕ} :
    {y | Relation.ReflTransGen (haltStep i) (negState 0) y}.Finite ↔
      ∃ k, haltsBy i k = true := by
  constructor
  · intro hfin
    by_contra! h
    refine Set.infinite_of_injective_forall_mem negState_injective (fun n ↦ ?_) hfin
    induction n with
    | zero => exact .refl
    | succ n ih => exact ih.tail (haltStep_negState.mpr ⟨rfl, Bool.eq_false_of_not_eq_true (h n)⟩)
  · rintro ⟨k, hk⟩
    refine ((Set.finite_Iic k).image negState).subset fun y hy ↦ ?_
    refine ⟨(y : ℤ).natAbs, ?_, negState_natAbs y⟩
    induction hy with
    | refl => simp [negState]
    | @tail y z _ hyz ih =>
      rw [← negState_natAbs y, ← negState_natAbs z, haltStep_negState] at hyz
      rw [Set.mem_Iic, hyz.1]
      by_contra hlt
      have := haltsBy_mono (by omega : k ≤ (y : ℤ).natAbs) hk
      simp [hyz.2] at this

private theorem haltClass_terminationProblem_iff {i : ℕ} :
    haltClass.TerminationProblem (i, 0) ↔ ∃ k, haltsBy i k = true :=
  (haltClass_exists_isCode (p := fun x ↦ ¬∃ r : ℕ → haltClass.states i, r 0 = x ∧
    ∀ n, haltStep i (r n) (r (n + 1)))).trans ((not_congr exists_run_iff).trans (by simp))

private theorem haltClass_boundednessProblem_iff {i : ℕ} :
    haltClass.BoundednessProblem (i, 0) ↔ ∃ k, haltsBy i k = true :=
  (haltClass_exists_isCode
    (p := fun x ↦ {y | Relation.ReflTransGen (haltStep i) x y}.Finite)).trans finite_reachable_iff

private theorem computable_encode_zero : Computable fun c : Code ↦ (encode c, 0) :=
  Computable.encode.pair (Computable.const 0)

/-- **Termination and boundedness of well behaved transition systems are undecidable.** There is a
countable class of ordered transition systems $\mathcal{S}_i = (X_i, \to_i, \le_i)$,
$i \in \mathbb{N}$, with states coded by natural numbers, such that:

* the class is post-effective: multi-stack Turing machines decide the valid pairs of an index $i$
  and a code of a state of $\mathcal{S}_i$, decide $\to_i$ and $\le_i$, and compute the number of
  successors of a state, all uniformly in $i$;
* every $\mathcal{S}_i$ is a well behaved transition system, that is, it is monotone and $\le_i$
  has no infinite antichain;
* every $\mathcal{S}_i$ is finitely branching: each state has finitely many successors;
* every $\mathcal{S}_i$ is strongly and strictly monotone: if $x \to_i y$ and $x \le_i x'$, then
  $x' \to_i y'$ for some $y'$ with $y \le_i y'$, and if $x \to_i y$ and $x <_i x'$, then
  $x' \to_i y'$ for some $y'$ with $y <_i y'$;
* every $\le_i$ is a partial ordering, that is, antisymmetric;
* no multi-stack Turing machine decides, given $i$ and a code of a state $x$ of $\mathcal{S}_i$,
  whether $\mathcal{S}_i$ has no infinite run from $x$ (termination);
* no multi-stack Turing machine decides, given $i$ and a code of a state $x$ of $\mathcal{S}_i$,
  whether the set of states reachable from $x$ is finite (boundedness).

Source: M. Blondin, A. Finkel and P. McKenzie, *Well Behaved Transition Systems*, Logical Methods
in Computer Science 13(3), 2017, https://doi.org/10.23638/LMCS-13(3:24)2017, Lemma 5.1 in the
numbering of arXiv:1608.02636v3 (not read; unverified). -/
theorem exists_isPostEffective_not_tm2Decidable_termination_boundedness :
    ∃ C : OrderedTransitionSystemClass, C.IsPostEffective ∧
      (∀ i, IsWBTS (C.step i) ∧ WSTS.FinitelyBranching (C.step i) ∧
        WSTS.StrictlyStronglyCompatible (C.step i) ∧
        ∀ x y : C.states i, x ≤ y → y ≤ x → x = y) ∧
      ¬TM2Decidable C.TerminationProblem ∧ ¬TM2Decidable C.BoundednessProblem := by
  refine ⟨haltClass, haltClass_isPostEffective, fun i ↦ ⟨isWBTS_haltStep i,
    finitelyBranching_haltStep i, strictlyStronglyCompatible_haltStep i,
    fun x y ↦ le_antisymm (α := Set.Iic (0 : ℤ))⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · refine not_tm2Decidable_halting 0
      (tm2Decidable_of_manyOneReducible ⟨_, computable_encode_zero, fun c ↦ ?_⟩ h)
    exact exists_haltsBy_encode_iff.symm.trans haltClass_terminationProblem_iff.symm
  · refine not_tm2Decidable_halting 0
      (tm2Decidable_of_manyOneReducible ⟨_, computable_encode_zero, fun c ↦ ?_⟩ h)
    exact exists_haltsBy_encode_iff.symm.trans haltClass_boundednessProblem_iff.symm

end Cslib
