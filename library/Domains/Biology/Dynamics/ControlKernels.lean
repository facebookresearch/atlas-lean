/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases
import MathlibExt.Dynamics.FiniteTransformationPowers

/-!
# Control kernels of synchronous Boolean networks

A synchronous Boolean network on $n$ nodes is a map $F : \{0,1\}^n \to \{0,1\}^n$: from a state
$x$ every node $i$ moves at once to $F(x)_i$, and the trajectory of $x$ is $x, F(x), F^2(x), \dots$.
Every trajectory ends in a periodic orbit, a fixed point or a cycle; these orbits are the attractors
of $F$, and the basin of an attractor is the set of states whose trajectories reach it. Pinning a
set $S$ of nodes to values $c$ replaces the update rule of each node $i \in S$ by the constant
$c_i$.

A control kernel of an attractor $A$ is a set of nodes of least size whose pinning to their values
on $A$ makes the basin of $A$ the whole configuration space of the pinned network. Following
Borriello and Daniels, this file shows that every control kernel contains the input nodes (the
nodes whose update rule is the identity) and is a set of distinguishing nodes of $A$, and bounds
the size of a control kernel below by the number $m$ of input nodes plus the size of a smallest
set of distinguishing nodes of $A$ in the network with its input nodes pinned, and above by $m$
plus the sizes of the successive smallest sets of distinguishing nodes of the networks pinned round
by round. These rounds are empty after the $n$-th, and once the input nodes and the nodes of the
first $n$ rounds are pinned, $A$ is the only attractor of the pinned network.

## Main definitions

* `pin F S c`: the network $F$ with the nodes of $S$ pinned to the values $c$.
* `inputNodes F`: the input nodes of $F$.
* `IsControlSet F a S`: the nodes of $S$ are constant on the forward orbit $A$ of $a$, and
  pinning them to their values at $a$ makes every state of the pinned network reach $A$.
* `IsControlKernel F a K`: $K$ is a control set of least size.
* `IsWitnessSet 𝒜 v W`: every vector of the family `𝒜` other than $v$ differs from $v$ on $W$.
* `IsDistinguishingSet F a D`: the nodes of $D$ are constant on the forward orbit $A$ of $a$, and
  every other attractor of $F$ has a state that differs from $a$ at a node of $D$.
* `IsIterativePinning F a w`: the sets $w^{(1)}, w^{(2)}, \dots$ are successive smallest sets of
  distinguishing nodes of the orbit of $a$ in the networks pinned by the input nodes and the earlier
  sets.

## Main results

* `IsControlSet.inputNodes_subset`: every control set, in particular every control kernel,
  contains every input node (Proposition 1 of Borriello and Daniels).
* `IsControlSet.isDistinguishingSet`: every control set is a set of distinguishing nodes
  (Proposition 2 of Borriello and Daniels); `IsControlSet.isWitnessSet` is its form for a fixed
  point and the other fixed points.
* `isDistinguishingSet_iff_of_isFixedPt`, `isDistinguishingSet_iff_isWitnessSet`: the
  distinguishing sets of a fixed point are its witness sets among the attractors, a node that
  varies along a cycle counting as different from every constant value.
* `exists_isControlKernel_of_isFixedPt`, `exists_cycle_forall_not_isControlSet`: a fixed point
  always has a control kernel, while a cycle may have none.
* `periodicPts_pin_of_subset_inputNodes`: pinning input nodes creates no attractor.
* `IsControlSet.card_inputNodes_add_le`: the lower bound on the size of a control set.
* `IsControlKernel.card_bounds_of_isIterativePinning`: the lower and upper bounds on the size of a
  control kernel for successive smallest sets of distinguishing nodes, whose rounds are empty after
  the $n$-th. `IsControlKernel.card_bounds` states the same bounds for any sets of nodes constant on
  the attractor after which it is the only attractor.
* `IsDistinguishingSet.exists_mem_notMem_of_mem_periodicPts`: while another attractor remains, every
  set of distinguishing nodes contains a node not pinned before.
* `exists_isIterativePinning_of_isFixedPt`: every fixed point has an iterative pinning.

## Implementation notes

* The update is synchronous: the state after $t$ steps from $x$ is the iterate $F^t(x)$.
* An attractor is given by a state $a$ on it, as the forward orbit $\{F^t(a) : t \in \mathbb N\}$ of
  $a$, which is a fixed point or a cycle exactly when $a$ is periodic. The definitions and results
  take any state $a$; periodicity is assumed only where stated. Another attractor is the orbit of
  a periodic state $b$ that does not lie on the orbit of $a$.
* Pinning keeps the state space $\{0,1\}^n$. The states that carry the pinned values correspond to
  the states of the unpinned nodes, on which the controlled network of Borriello and Daniels lives.
  `IsControlSet` asks control from these states; `isControlSet_iff_forall` states that asking it
  from every state is equivalent.
* Only nodes constant on the attractor are pinned, to their values on it. A control kernel is a
  control set of least size: a minimum, not merely a set no proper subset of which controls.
* `IsIterativePinning` follows the rounds of Borriello and Daniels: after the input nodes, each
  round is a smallest set of distinguishing nodes of the orbit in the network pinned by the earlier
  rounds (Results, Additional control nodes, Eq. (2)). They choose, among smallest sets, one that
  creates the fewest new attractors; `IsIterativePinning` allows any smallest set. Rounds are
  indexed from $1$, and the value of the sequence at $0$ is not used.
* The upper bound of `IsControlKernel.card_bounds` takes any sets $w^{(1)}, \dots, w^{(k)}$ of nodes
  constant on the attractor such that, once the input nodes and the nodes of these sets are pinned
  to their values on the attractor, every periodic state of the pinned network lies on the
  attractor.
* The cycle without a control kernel in `exists_cycle_forall_not_isControlSet` is the cycle
  $\{(1, 0), (0, 1)\}$ of the swap network $F(x_0, x_1) = (x_1, x_0)$.

## References

* [E. Borriello, B. C. Daniels,
  *The basis of easy controllability in Boolean networks*][borriello2021controllability]
* The ATLAS roadmap page *Control kernel bounds from input nodes and witness sets*, for the reading
  of the distinguishing nodes of a fixed point as its witness sets among the attractors.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.ControlKernels

open Function

variable {n : ℕ}

/-- **Pinning nodes of a Boolean network.** Let $F : \{0,1\}^n \to \{0,1\}^n$ be a synchronous
Boolean network on the nodes $0, \dots, n - 1$, let $S$ be a set of nodes and $c \in \{0,1\}^n$. The
network with the nodes of $S$ pinned to $c$ maps a state $x$ to the state whose value at a node $i$
is $c_i$ if $i \in S$ and $F(x)_i$ otherwise: the update rule of each node of $S$ is replaced by a
constant, and the other update rules are unchanged.

Source: introduced here, for the pinning of nodes of [E. Borriello, B. C. Daniels, *The basis of
easy controllability in Boolean networks* (Results, Logarithmic scaling of control kernel size;
Distinguishing nodes)][borriello2021controllability], which there turns the network on $n$ nodes
into a network on the $n - |S|$ unpinned nodes. -/
def pin (F : (Fin n → Bool) → Fin n → Bool) (S : Finset (Fin n)) (c : Fin n → Bool)
    (x : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ S then c i else F x i

/-- **Input nodes of a Boolean network.** The input nodes of a synchronous Boolean network
$F : \{0,1\}^n \to \{0,1\}^n$ form the set of nodes $p$ whose update rule is the identity:
$F(x)_p = x_p$ for every state $x$.

Source: [E. Borriello, B. C. Daniels, *The basis of easy controllability in Boolean networks*
(Definition 2)][borriello2021controllability]. -/
def inputNodes (F : (Fin n → Bool) → Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun p => ∀ x, F x p = x p

/-- **Pinning set controlling a Boolean network to an attractor.** Let
$F : \{0,1\}^n \to \{0,1\}^n$ be a synchronous Boolean network, $a$ a state and
$A = \{F^t(a) : t \in \mathbb N\}$ the forward orbit of $a$ (with $F^0(a) = a$), which is the
attractor through $a$ when $a$ is periodic. A set $S$ of nodes controls $F$ to $A$ when

* every node $i \in S$ is constant on $A$: $F^t(a)_i = a_i$ for every $t$; and
* in the network with each node $i \in S$ pinned to $a_i$, every state $x$ with $x_i = a_i$ for all
  $i \in S$ reaches $A$: some iterate of the pinned network maps $x$ to a state of $A$.

In words: pinning each node of $S$ to its value on $A$ makes the basin of $A$ the whole
configuration space of the pinned network, whose states are those of the unpinned nodes.

Source: introduced here, for the pinnings in the definition of control kernels of [E. Borriello,
B. C. Daniels, *The basis of easy controllability in Boolean networks* (Definition 1 and the two
paragraphs after it)][borriello2021controllability], which are applied there to an attractor $A$
and pin only nodes constant on $A$, to their values on $A$. -/
def IsControlSet (F : (Fin n → Bool) → Fin n → Bool) (a : Fin n → Bool) (S : Finset (Fin n)) :
    Prop :=
  (∀ i ∈ S, ∀ t, (F^[t] a) i = a i) ∧
    ∀ x : Fin n → Bool, (∀ i ∈ S, x i = a i) → ∃ t s, (pin F S a)^[t] x = F^[s] a

/-- **Control kernel of an attractor of a Boolean network.** Let
$F : \{0,1\}^n \to \{0,1\}^n$ be a synchronous Boolean network, $a$ a state and
$A = \{F^t(a) : t \in \mathbb N\}$ its forward orbit (the attractor through $a$ when $a$ is
periodic). A set $K$ of nodes is a control kernel of $A$ when $K$ controls $F$ to $A$ (its nodes are
constant on $A$, and pinning each node $i \in K$ to $a_i$ makes every state with these values reach
$A$) and no set with fewer nodes does: $|K| \le |S|$ for every set $S$ of nodes that controls $F$ to
$A$. Minimality is minimum size, not minimality under inclusion.

Source: introduced here, for the control kernels of [E. Borriello, B. C. Daniels, *The basis of easy
controllability in Boolean networks* (Definition 1 and the paragraph after
it)][borriello2021controllability], which are defined there for an attractor $A$. -/
def IsControlKernel (F : (Fin n → Bool) → Fin n → Bool) (a : Fin n → Bool)
    (K : Finset (Fin n)) : Prop :=
  IsControlSet F a K ∧ ∀ S, IsControlSet F a S → K.card ≤ S.card

/-- **Witness set of a binary vector.** For a family $\mathcal A \subseteq \{0,1\}^n$ of binary
vectors and a vector $v \in \{0,1\}^n$, a set $W$ of coordinates is a witness set for $v$ in
$\mathcal A$ when every vector $u \in \mathcal A$ with $u \ne v$ differs from $v$ at some coordinate
of $W$: $u_i \ne v_i$ for some $i \in W$. Coordinates are indexed $0, \dots, n - 1$.

Source: introduced here, for the witness sets of [E. Borriello, B. C. Daniels, *The basis of easy
controllability in Boolean networks* (Definition 4)][borriello2021controllability], which are
defined there for a member $v$ of a family $\mathcal A$ of distinct vectors, with coordinates
indexed $1, \dots, n$. -/
def IsWitnessSet (𝒜 : Set (Fin n → Bool)) (v : Fin n → Bool) (W : Finset (Fin n)) : Prop :=
  ∀ u ∈ 𝒜, u ≠ v → ∃ i ∈ W, u i ≠ v i

/-- **Distinguishing nodes of an attractor of a Boolean network.** Let
$F : \{0,1\}^n \to \{0,1\}^n$ be a synchronous Boolean network, $a$ a state and
$A = \{F^t(a) : t \in \mathbb N\}$ its forward orbit (the attractor through $a$ when $a$ is
periodic). A set $D$ of nodes is a set of distinguishing nodes of $A$ when pinning each node
$i \in D$ to $a_i$ is compatible with $A$ and incompatible with every other attractor of $F$:

* every node $i \in D$ is constant on $A$: $F^t(a)_i = a_i$ for every $t$; and
* for every periodic state $b$ of $F$ that does not lie on $A$, some state of the orbit of $b$
  differs from $a$ at some node of $D$: $F^t(b)_i \ne a_i$ for some $t$ and some $i \in D$.

Source: introduced here, for the distinguishing nodes of [E. Borriello, B. C. Daniels, *The basis
of easy controllability in Boolean networks* (Definition 3 and the paragraph before
it)][borriello2021controllability], which are defined there for an attractor $A$ against the
other attractors of the network. -/
def IsDistinguishingSet (F : (Fin n → Bool) → Fin n → Bool) (a : Fin n → Bool)
    (D : Finset (Fin n)) : Prop :=
  (∀ i ∈ D, ∀ t, (F^[t] a) i = a i) ∧
    ∀ b ∈ periodicPts F, (∀ t, F^[t] a ≠ b) → ∃ t, ∃ i ∈ D, (F^[t] b) i ≠ a i

variable {F : (Fin n → Bool) → Fin n → Bool} {a : Fin n → Bool} {S K : Finset (Fin n)}

-- Membership in the input nodes, unfolded.
@[simp]
theorem mem_inputNodes {p : Fin n} : p ∈ inputNodes F ↔ ∀ x, F x p = x p := by
  simp [inputNodes]

-- A pinned node takes its pinned value.
theorem pin_apply_of_mem {c x : Fin n → Bool} {i : Fin n} (hi : i ∈ S) : pin F S c x i = c i :=
  ite_eq_left hi

-- An unpinned node follows its update rule.
theorem pin_apply_of_notMem {c x : Fin n → Bool} {i : Fin n} (hi : i ∉ S) :
    pin F S c x i = F x i :=
  ite_eq_right hi

-- A coordinate that one step leaves unchanged keeps its value along the whole trajectory.
private theorem iterate_apply_eq_self {G : (Fin n → Bool) → Fin n → Bool} {p : Fin n}
    (hG : ∀ y, G y p = y p) (x : Fin n → Bool) (t : ℕ) : (G^[t] x) p = x p :=
  congrFun (iterate_invariant (f := G) (g := fun y : Fin n → Bool => y p) (funext hG) t) x

-- An input node keeps its value along every trajectory.
theorem iterate_apply_of_mem_inputNodes {p : Fin n} (hp : p ∈ inputNodes F) (x : Fin n → Bool)
    (t : ℕ) : (F^[t] x) p = x p :=
  iterate_apply_eq_self (mem_inputNodes.mp hp) x t

-- After at least one step of the pinned network, every pinned node carries its pinned value.
private theorem iterate_pin_apply_of_mem {c x : Fin n → Bool} {i : Fin n} (hi : i ∈ S) {t : ℕ}
    (ht : t ≠ 0) : ((pin F S c)^[t] x) i = c i := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
  rw [iterate_succ_apply']
  exact pin_apply_of_mem hi

-- Along a trajectory of `F` that carries the pinned values, the pinned network moves as `F` does.
theorem iterate_pin_eq_iterate {c x : Fin n → Bool} (h : ∀ t, ∀ i ∈ S, (F^[t] x) i = c i)
    (t : ℕ) : (pin F S c)^[t] x = F^[t] x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply']
    funext i
    by_cases hi : i ∈ S
    · rw [pin_apply_of_mem hi, ← iterate_succ_apply' F t x]
      exact (h (t + 1) i hi).symm
    · exact pin_apply_of_notMem hi

-- Asking control from every state instead of the states carrying the pinned values is equivalent.
theorem isControlSet_iff_forall :
    IsControlSet F a S ↔
      (∀ i ∈ S, ∀ t, (F^[t] a) i = a i) ∧ ∀ x, ∃ t s, (pin F S a)^[t] x = F^[s] a := by
  refine ⟨fun h => ⟨h.1, fun x => ?_⟩, fun h => ⟨h.1, fun x _ => h.2 x⟩⟩
  obtain ⟨t, s, hts⟩ := h.2 (pin F S a x) fun i hi => pin_apply_of_mem hi
  exact ⟨t + 1, s, by rw [iterate_succ_apply, hts]⟩

/-- **Every control set contains the input nodes.** Let
$F : \{0,1\}^n \to \{0,1\}^n$ be a synchronous Boolean network, $a$ a state with forward orbit
$A = \{F^t(a) : t \in \mathbb N\}$, and $S$ a set of nodes that controls $F$ to $A$: the nodes of
$S$ are constant on $A$, and pinning each node $i \in S$ to $a_i$ makes every state with these
values reach $A$. Then every input node of $F$ (a node $p$ with $F(x)_p = x_p$ for every state $x$)
lies in $S$. In particular, every control kernel of $A$ contains every input node.

Source: [E. Borriello, B. C. Daniels, *The basis of easy controllability in Boolean networks*
(Proposition 1)][borriello2021controllability], which is stated there for the control kernels of
an attractor; the statement for every control set is derived here. -/
theorem IsControlSet.inputNodes_subset (h : IsControlSet F a S) : inputNodes F ⊆ S := by
  intro p hp
  by_contra hpS
  have hstay : ∀ y, pin F S a y p = y p := fun y => by
    rw [pin_apply_of_notMem hpS]
    exact mem_inputNodes.mp hp y
  obtain ⟨t, s, hts⟩ := h.2 (update a p (!a p)) fun i hi =>
    update_of_ne (ne_of_mem_of_not_mem hi hpS) _ _
  have h1 := iterate_apply_eq_self hstay (update a p (!a p)) t
  simp only [hts, iterate_apply_of_mem_inputNodes hp, update_self] at h1
  cases hap : a p <;> simp [hap] at h1

/-- **Every control set is a set of distinguishing nodes.** Let
$F : \{0,1\}^n \to \{0,1\}^n$ be a synchronous Boolean network, $a$ a state with forward orbit
$A = \{F^t(a) : t \in \mathbb N\}$, and $S$ a set of nodes that controls $F$ to $A$: the nodes of
$S$ are constant on $A$, and pinning each node $i \in S$ to $a_i$ makes every state with these
values reach $A$. Then $S$ is a set of distinguishing nodes of $A$: for every periodic state $b$ of
$F$ that does not lie on $A$, some state of the orbit of $b$ differs from $a$ at some node of $S$.
In particular, every control kernel of $A$ is a set of distinguishing nodes of $A$ with respect to
the attractors of $F$.

Source: [E. Borriello, B. C. Daniels, *The basis of easy controllability in Boolean networks*
(Proposition 2)][borriello2021controllability], which states that every control kernel of an
attractor includes a set of distinguishing nodes; the statement that every control set is itself
one is derived here. -/
theorem IsControlSet.isDistinguishingSet (h : IsControlSet F a S) :
    IsDistinguishingSet F a S := by
  refine ⟨h.1, fun b hb hba => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨t, s, hts⟩ := h.2 b fun i hi => hcon 0 i hi
  rw [iterate_pin_eq_iterate hcon] at hts
  obtain ⟨p, hp, hpb⟩ := mem_periodicPts.mp hb
  apply hba (p * (t + 1) - t + s)
  rw [iterate_add_apply, ← hts, ← iterate_add_apply, Nat.sub_add_cancel
    ((Nat.le_succ t).trans (Nat.le_mul_of_pos_left _ hp))]
  exact (hpb.mul_const (t + 1)).eq

/-- **Control sets of a fixed point are witness sets.** Let $F : \{0,1\}^n \to \{0,1\}^n$ be a
synchronous Boolean network, $a$ a fixed point of $F$, and $S$ a set of nodes such that pinning each
node $i \in S$ to $a_i$ makes every state with these values reach $a$. Then $S$ is a witness set for
$a$ among the fixed points of $F$: every fixed point $b \ne a$ of $F$ differs from $a$ at some node
of $S$. In particular, every control kernel of $a$ is such a witness set.

Source: [E. Borriello, B. C. Daniels, *The basis of easy controllability in Boolean networks*
(Proposition 2; Results, Witness sets)][borriello2021controllability], which states that every
control kernel of an attractor includes a set of distinguishing nodes and relates distinguishing
nodes to witness sets, and the ATLAS roadmap page *Control kernel bounds from input nodes and
witness sets*, which identifies the distinguishing nodes of a fixed point with its witness sets
among the original attractors; the statement for every control set of a fixed point, against the
fixed points of any network, is derived here. -/
theorem IsControlSet.isWitnessSet (h : IsControlSet F a S) (ha : IsFixedPt F a) :
    IsWitnessSet (fixedPoints F) a S := by
  intro b hb hba
  have hb' : IsFixedPt F b := mem_fixedPoints.mp hb
  obtain ⟨t, i, hi, hne⟩ := h.isDistinguishingSet.2 b (mk_mem_periodicPts one_pos
    (hb'.isPeriodicPt 1)) fun t e => hba (e.symm.trans (iterate_fixed ha t))
  exact ⟨i, hi, by rwa [iterate_fixed hb' t] at hne⟩

/-- **Distinguishing nodes of a fixed point.** Let $F : \{0,1\}^n \to \{0,1\}^n$ be a synchronous
Boolean network and $a$ a fixed point of $F$. A set $D$ of nodes is a set of distinguishing nodes
of $a$ if and only if, for every periodic state $b \ne a$ of $F$, some node $i \in D$ varies along
the orbit of $b$ ($F^t(b)_i \ne b_i$ for some $t$) or has $b_i \ne a_i$. That is, $D$ is a witness
set for $a$ among the attractors of $F$, where a node that varies along a cycle counts as different
from every constant value.

Source: [E. Borriello, B. C. Daniels, *The basis of easy controllability in Boolean networks*
(Definitions 3 and 4; Results, Witness sets)][borriello2021controllability], which relates the
distinguishing nodes of a fixed point to its witness sets among the attractors, counting a node that
varies along a cycle as distinguished from every constant value; the equivalence for every set of
nodes is stated on the ATLAS roadmap page *Control kernel bounds from input nodes and witness
sets*. -/
theorem isDistinguishingSet_iff_of_isFixedPt (ha : IsFixedPt F a) {D : Finset (Fin n)} :
    IsDistinguishingSet F a D ↔
      ∀ b ∈ periodicPts F, b ≠ a → ∃ i ∈ D, (∃ t, (F^[t] b) i ≠ b i) ∨ b i ≠ a i := by
  have hfix : ∀ t, F^[t] a = a := iterate_fixed ha
  constructor
  · rintro ⟨-, h⟩ b hb hba
    obtain ⟨t, i, hi, hne⟩ := h b hb fun t e => hba (e.symm.trans (hfix t))
    refine ⟨i, hi, ?_⟩
    by_cases hbi : b i = a i
    · exact Or.inl ⟨t, by rwa [hbi]⟩
    · exact Or.inr hbi
  · intro h
    refine ⟨fun i _ t => by rw [hfix], fun b hb hba => ?_⟩
    obtain ⟨i, hi, ⟨t, ht⟩ | hbi⟩ := h b hb fun e => hba 0 e.symm
    · by_cases hti : (F^[t] b) i = a i
      · exact ⟨0, i, hi, fun e => ht (hti.trans e.symm)⟩
      · exact ⟨t, i, hi, hti⟩
    · exact ⟨0, i, hi, hbi⟩

/-- **Distinguishing nodes as witness sets.** Let $F : \{0,1\}^n \to \{0,1\}^n$ be a synchronous
Boolean network whose attractors are all fixed points (every periodic state of $F$ is fixed), and
$a$ a fixed point of $F$. A set $D$ of nodes is a set of distinguishing nodes of $a$ if and only if
$D$ is a witness set for $a$ among the fixed points of $F$: every fixed point $b \ne a$ differs from
$a$ at some node of $D$.

Source: [E. Borriello, B. C. Daniels, *The basis of easy controllability in Boolean networks*
(Definitions 3 and 4; Results, Witness sets)][borriello2021controllability], which states that,
when every attractor is a fixed point, the smallest witness sets of a fixed point are its smallest
sets of distinguishing nodes; the equivalence for every set of nodes is a special case of the
reading of the distinguishing nodes of a fixed point as its witness sets on the ATLAS roadmap page
*Control kernel bounds from input nodes and witness sets*. -/
theorem isDistinguishingSet_iff_isWitnessSet (ha : IsFixedPt F a)
    (hF : periodicPts F ⊆ fixedPoints F) {D : Finset (Fin n)} :
    IsDistinguishingSet F a D ↔ IsWitnessSet (fixedPoints F) a D := by
  rw [isDistinguishingSet_iff_of_isFixedPt ha]
  constructor
  · intro h b hb hba
    have hb' : IsFixedPt F b := mem_fixedPoints.mp hb
    obtain ⟨i, hi, ⟨t, ht⟩ | hbi⟩ := h b (mk_mem_periodicPts one_pos (hb'.isPeriodicPt 1)) hba
    · exact absurd (by rw [iterate_fixed hb' t]) ht
    · exact ⟨i, hi, hbi⟩
  · intro h b hb hba
    obtain ⟨i, hi, hne⟩ := h b (hF hb) hba
    exact ⟨i, hi, Or.inr hne⟩

-- Some set of least size controls the network as soon as some set does.
theorem exists_isControlKernel (h : ∃ S, IsControlSet F a S) : ∃ K, IsControlKernel F a K := by
  obtain ⟨K, hK, hmin⟩ := Set.exists_min_image {S | IsControlSet F a S} Finset.card
    (Set.toFinite _) h
  exact ⟨K, hK, hmin⟩

/-- **A fixed point has a control kernel.** For every synchronous Boolean network
$F : \{0,1\}^n \to \{0,1\}^n$ and every fixed point $a$ of $F$, some set of nodes is a control
kernel of $a$.

Source: [E. Borriello, B. C. Daniels, *The basis of easy controllability in Boolean networks*
(second paragraph after Definition 1)][borriello2021controllability]. -/
theorem exists_isControlKernel_of_isFixedPt (ha : IsFixedPt F a) :
    ∃ K, IsControlKernel F a K :=
  exists_isControlKernel ⟨Finset.univ, fun i _ t => by rw [iterate_fixed ha],
    fun x hx => ⟨0, 0, funext fun i => hx i (Finset.mem_univ i)⟩⟩

/-- **A cycle may have no control kernel.** There are a synchronous Boolean network
$F : \{0,1\}^2 \to \{0,1\}^2$ and a periodic state $a$ that is not a fixed point (its orbit is a
cycle) such that no set of nodes controls $F$ to that cycle (pins only nodes constant on the cycle,
to their values at $a$, and makes every state with these values reach the cycle). In particular the
cycle has no control kernel.

Source: [E. Borriello, B. C. Daniels, *The basis of easy controllability in Boolean networks*
(second paragraph after Definition 1)][borriello2021controllability], which states that a cycle
need not have a control kernel; the example is derived here. -/
theorem exists_cycle_forall_not_isControlSet :
    ∃ (F : (Fin 2 → Bool) → Fin 2 → Bool) (a : Fin 2 → Bool),
      a ∈ periodicPts F ∧ ¬ IsFixedPt F a ∧ ∀ S, ¬ IsControlSet F a S := by
  -- The swap network: both nodes vary along the cycle through `(1, 0)`, and `(0, 0)` is fixed.
  let F : (Fin 2 → Bool) → Fin 2 → Bool := fun x => ![x 1, x 0]
  have hF0 : ∀ x, F x 0 = x 1 := fun x => rfl
  have hF1 : ∀ x, F x 1 = x 0 := fun x => rfl
  have hswap : ∀ s (x : Fin 2 → Bool), x 0 ≠ x 1 → (F^[s] x) 0 ≠ (F^[s] x) 1 := by
    intro s
    induction s with
    | zero => exact fun x h => h
    | succ s ih =>
      intro x h
      rw [iterate_succ_apply', hF0, hF1]
      exact (ih x h).symm
  refine ⟨F, ![true, false], mk_mem_periodicPts (by decide : 0 < (2 : ℕ)) ?_, fun h => ?_, ?_⟩
  · funext i
    fin_cases i <;> rfl
  · have h0 := congrFun h 0
    simp [hF0] at h0
  · rintro S ⟨hconst, hreach⟩
    have hS : S = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
      have h1 := hconst i hi 1
      fin_cases i <;> simp_all
    subst hS
    obtain ⟨t, s, hts⟩ := hreach (fun _ => false) (by simp)
    have hfix : (pin F ∅ ![true, false])^[t] (fun _ => false) = fun _ => false :=
      iterate_fixed (by funext i; fin_cases i <;> simp [pin, hF0, hF1]) t
    rw [hfix] at hts
    exact hswap s _ (by decide) ((congrFun hts 0).symm.trans (congrFun hts 1))

/-- **Pinning input nodes creates no attractor.** Let $F : \{0,1\}^n \to \{0,1\}^n$ be a synchronous
Boolean network, $S$ a set of input nodes of $F$ (nodes $p$ with $F(x)_p = x_p$ for every state
$x$), $c \in \{0,1\}^n$, and $G$ the network $F$ with the nodes of $S$ pinned to $c$. For every
state $b$:

* $b$ is a periodic state of $G$ if and only if $b$ is a periodic state of $F$ with $b_i = c_i$ for
  all $i \in S$; and
* if $b_i = c_i$ for all $i \in S$, then $G$ and $F$ have the same trajectory from $b$:
  $G^t(b) = F^t(b)$ for every $t$.

Source: [E. Borriello, B. C. Daniels, *The basis of easy controllability in Boolean networks*
(Results, Distinguishing nodes; Additional control nodes)][borriello2021controllability], which
states that pinning a node removes exactly the attractors through the states it deletes and that
pinning an input node creates no attractor; the statement for a set of input nodes is derived
here. -/
theorem periodicPts_pin_of_subset_inputNodes (hS : S ⊆ inputNodes F) (c b : Fin n → Bool) :
    (b ∈ periodicPts (pin F S c) ↔ b ∈ periodicPts F ∧ ∀ i ∈ S, b i = c i) ∧
      ((∀ i ∈ S, b i = c i) → ∀ t, (pin F S c)^[t] b = F^[t] b) := by
  have hagree : (∀ i ∈ S, b i = c i) → ∀ t, (pin F S c)^[t] b = F^[t] b := fun hb =>
    iterate_pin_eq_iterate fun t i hi =>
      (iterate_apply_of_mem_inputNodes (hS hi) b t).trans (hb i hi)
  refine ⟨⟨fun hb => ?_, fun ⟨hb, hbc⟩ => ?_⟩, hagree⟩
  · obtain ⟨p, hp, hpb⟩ := mem_periodicPts.mp hb
    have hbc : ∀ i ∈ S, b i = c i := fun i hi =>
      (congrFun hpb.eq i).symm.trans (iterate_pin_apply_of_mem hi hp.ne')
    refine ⟨mk_mem_periodicPts hp ?_, hbc⟩
    change F^[p] b = b
    rw [← hagree hbc p]
    exact hpb
  · obtain ⟨p, hp, hpb⟩ := mem_periodicPts.mp hb
    refine mk_mem_periodicPts hp ?_
    change (pin F S c)^[p] b = b
    rw [hagree hbc p]
    exact hpb

-- If pinning nodes constant on the orbit of `a` leaves that orbit as the only attractor, the
-- pinning controls the network to it.
theorem isControlSet_of_periodicPts_subset (hS : ∀ i ∈ S, ∀ t, (F^[t] a) i = a i)
    (h : periodicPts (pin F S a) ⊆ Set.range fun t => F^[t] a) : IsControlSet F a S := by
  refine ⟨hS, fun x _ => ?_⟩
  obtain ⟨s, hs⟩ := h (iterate_card_mem_periodicPts (pin F S a) x)
  exact ⟨_, s, hs.symm⟩

/-- **Lower bound on the size of control sets of Boolean networks.** Let
$F : \{0,1\}^n \to \{0,1\}^n$ be a synchronous Boolean network with $m$ input nodes (nodes $p$
with $F(x)_p = x_p$ for every state $x$), $a$ a state with forward orbit
$A = \{F^t(a) : t \in \mathbb N\}$, and $S$ a set of nodes that controls $F$ to $A$: the nodes of
$S$ are constant on $A$, and pinning each node $i \in S$ to $a_i$ makes every state with these
values reach $A$. Let $G_0$ be $F$ with its input nodes pinned to their values at $a$, and
$w^{(1)}$ a set of nodes such that $|w^{(1)}| \le |D|$ for every set $D$ of distinguishing nodes,
in $G_0$, of the orbit of $a$ (for instance a smallest such set). Then $m + |w^{(1)}| \le |S|$. In
particular, every control kernel of $A$ has at least $m + |w^{(1)}|$ nodes.

Source: [E. Borriello, B. C. Daniels, *The basis of easy controllability in Boolean networks*
(Propositions 1 and 2; Results, Distinguishing nodes, last
paragraph)][borriello2021controllability], which states this bound for the control kernels of an
attractor and a smallest set $w^{(1)}$ of distinguishing nodes in $G_0$; the statement for every
control set and any such $w^{(1)}$ is derived here. -/
theorem IsControlSet.card_inputNodes_add_le (h : IsControlSet F a S) {w₁ : Finset (Fin n)}
    (hw₁ : ∀ D, IsDistinguishingSet (pin F (inputNodes F) a) a D → w₁.card ≤ D.card) :
    (inputNodes F).card + w₁.card ≤ S.card := by
  have hI : inputNodes F ⊆ S := h.inputNodes_subset
  have hpa : ∀ t, (pin F (inputNodes F) a)^[t] a = F^[t] a :=
    iterate_pin_eq_iterate fun t i hi => iterate_apply_of_mem_inputNodes hi a t
  have hD : IsDistinguishingSet (pin F (inputNodes F) a) a (S \ inputNodes F) := by
    refine ⟨fun i hi t => by rw [hpa]; exact h.1 i (Finset.mem_sdiff.mp hi).1 t,
      fun b hb hba => ?_⟩
    obtain ⟨hbF, hbI⟩ := ((periodicPts_pin_of_subset_inputNodes subset_rfl a b).1).mp hb
    have hpb := (periodicPts_pin_of_subset_inputNodes subset_rfl a b).2 hbI
    obtain ⟨t, i, hi, hne⟩ := h.isDistinguishingSet.2 b hbF fun t e =>
      hba t (by rw [hpa]; exact e)
    refine ⟨t, i, Finset.mem_sdiff.mpr ⟨hi, fun hiI => hne ?_⟩, by rwa [hpb]⟩
    rw [iterate_apply_of_mem_inputNodes hiI]
    exact hbI i hiI
  have h1 := hw₁ _ hD
  have h2 := Finset.card_sdiff_add_card_eq_card hI
  omega

-- A control kernel is no larger than any pinning of constant nodes that leaves the orbit of `a`
-- as the only attractor.
theorem IsControlKernel.card_le_of_periodicPts_subset (hK : IsControlKernel F a K)
    (hS : ∀ i ∈ S, ∀ t, (F^[t] a) i = a i)
    (h : periodicPts (pin F S a) ⊆ Set.range fun t => F^[t] a) : K.card ≤ S.card :=
  hK.2 S (isControlSet_of_periodicPts_subset hS h)

/-- **Size bounds for control kernels, for any rounds that leave one attractor.** Let
$F : \{0,1\}^n \to \{0,1\}^n$ be a synchronous Boolean network with $m$ input nodes (nodes $p$
with $F(x)_p = x_p$ for every state $x$), $a$ a state with forward orbit
$A = \{F^t(a) : t \in \mathbb N\}$ (the attractor through $a$ when $a$ is periodic), and $K$ a
control kernel of $A$. Let $G_0$ be $F$ with its input nodes pinned to their values at $a$, and let
$w^{(1)}, w^{(2)}, \dots$ be sets of nodes such that
$|w^{(1)}| \le |D|$ for every set $D$ of distinguishing nodes, in $G_0$, of the orbit of $a$ (for
instance a smallest such set). Let $k$ be a natural number such that every node of $w^{(1)}$ and of
$w^{(i)}$, $2 \le i \le k$, is constant on $A$ and, once the input nodes and the nodes of these sets
are pinned to their values at $a$, every periodic state of the pinned network lies on $A$. Then

$$m + |w^{(1)}| \le |K| \le m + |w^{(1)}| + \sum_{i=2}^{k} |w^{(i)}|,$$

where the sum is empty when $k < 2$.

Source: [E. Borriello, B. C. Daniels, *The basis of easy controllability in Boolean networks*
(Propositions 1 and 2, Eq. (2))][borriello2021controllability], which states these bounds for a
smallest set $w^{(1)}$ of distinguishing nodes of $A$ in $G_0$ and, for $i \ge 2$, smallest sets
$w^{(i)}$ of distinguishing nodes of $A$ in the network pinned by the earlier rounds, taken until
$A$ is the only attractor; the statement for any sets with the properties above is derived here. -/
theorem IsControlKernel.card_bounds (hK : IsControlKernel F a K) (w : ℕ → Finset (Fin n))
    (k : ℕ) (hw₁ : ∀ D, IsDistinguishingSet (pin F (inputNodes F) a) a D → (w 1).card ≤ D.card)
    (hconst : ∀ i ∈ w 1 ∪ (Finset.Icc 2 k).biUnion w, ∀ t, (F^[t] a) i = a i)
    (hend : periodicPts (pin F (inputNodes F ∪ (w 1 ∪ (Finset.Icc 2 k).biUnion w)) a) ⊆
      Set.range fun t => F^[t] a) :
    (inputNodes F).card + (w 1).card ≤ K.card ∧
      K.card ≤ (inputNodes F).card + (w 1).card + ∑ i ∈ Finset.Icc 2 k, (w i).card := by
  refine ⟨hK.1.card_inputNodes_add_le hw₁, ?_⟩
  have h1 := hK.card_le_of_periodicPts_subset (fun i hi t => by
    rcases Finset.mem_union.mp hi with hi | hi
    · exact iterate_apply_of_mem_inputNodes hi a t
    · exact hconst i hi t) hend
  have h2 := Finset.card_union_le (inputNodes F) (w 1 ∪ (Finset.Icc 2 k).biUnion w)
  have h3 := Finset.card_union_le (w 1) ((Finset.Icc 2 k).biUnion w)
  have h4 := Finset.card_biUnion_le (s := Finset.Icc 2 k) (t := w)
  omega

end Domains.Biology.Dynamics.ControlKernels

end

public section

namespace Domains.Biology.Dynamics.ControlKernels

open Function

variable {n : ℕ} {F : (Fin n → Bool) → Fin n → Bool} {a : Fin n → Bool} {K : Finset (Fin n)}

/-- **Iterative pinning of a Boolean network by smallest distinguishing sets.** Let
$F : \{0,1\}^n \to \{0,1\}^n$ be a synchronous Boolean network, $a$ a state and
$w^{(1)}, w^{(2)}, \dots$ sets of nodes, indexed by $i \ge 1$ (the value at $0$ is not used). For
$i \ge 1$, let $G_{i-1}$ be $F$ with its input nodes (nodes $p$ with $F(x)_p = x_p$ for every state
$x$) and the nodes of $w^{(1)}, \dots, w^{(i-1)}$ pinned to their values at $a$. The sets form an
iterative pinning of the orbit of $a$ when, for every $i \ge 1$, $w^{(i)}$ is a set of
distinguishing nodes of the orbit $\{G_{i-1}^t(a) : t \in \mathbb N\}$ of $a$ in $G_{i-1}$ (its
nodes are constant on that orbit, and every periodic state of $G_{i-1}$ off the orbit has a state
of its orbit that differs from $a$ at a node of $w^{(i)}$), and no set of distinguishing nodes of
that orbit in $G_{i-1}$ has fewer nodes than $w^{(i)}$.

Source: introduced here, for the iterative pinning procedure of [E. Borriello, B. C. Daniels,
*The basis of easy controllability in Boolean networks* (Results, Additional control nodes;
Relative contributions of the successive rounds of pinning)][borriello2021controllability], which
pins the input nodes in round zero and then, in each round, a smallest set of nodes distinguishing
the attractor from the attractors that remain, choosing among smallest sets one that creates the
fewest new attractors. -/
def IsIterativePinning (F : (Fin n → Bool) → Fin n → Bool) (a : Fin n → Bool)
    (w : ℕ → Finset (Fin n)) : Prop :=
  ∀ i, 0 < i →
    IsDistinguishingSet (pin F (inputNodes F ∪ (Finset.Ico 1 i).biUnion w) a) a (w i) ∧
      ∀ D, IsDistinguishingSet (pin F (inputNodes F ∪ (Finset.Ico 1 i).biUnion w) a) a D →
        (w i).card ≤ D.card

-- Unfolds `IsIterativePinning`.
theorem isIterativePinning_iff {w : ℕ → Finset (Fin n)} :
    IsIterativePinning F a w ↔ ∀ i, 0 < i →
      IsDistinguishingSet (pin F (inputNodes F ∪ (Finset.Ico 1 i).biUnion w) a) a (w i) ∧
        ∀ D, IsDistinguishingSet (pin F (inputNodes F ∪ (Finset.Ico 1 i).biUnion w) a) a D →
          (w i).card ≤ D.card :=
  Iff.rfl

-- A periodic state of a pinned network carries the pinned values all along its orbit.
private theorem iterate_apply_of_mem_periodicPts_pin {S : Finset (Fin n)} {c b : Fin n → Bool}
    (hb : b ∈ periodicPts (pin F S c)) {i : Fin n} (hi : i ∈ S) (t : ℕ) :
    ((pin F S c)^[t] b) i = c i := by
  obtain ⟨p, hp, hpb⟩ := mem_periodicPts.mp hb
  rw [← (hpb.apply_iterate t).eq]
  exact iterate_pin_apply_of_mem hi hp.ne'

/-- **Distinguishing sets use a node not pinned before.** Let $F : \{0,1\}^n \to \{0,1\}^n$ be a
synchronous Boolean network, $P$ a set of nodes, $a$ a state, and $G$ the network $F$ with the
nodes of $P$ pinned to their values at $a$. Let $D$ be a set of distinguishing nodes of the orbit
$\{G^t(a) : t \in \mathbb N\}$ of $a$ in $G$: its nodes are constant on that orbit, and every
periodic state of $G$ off the orbit has a state of its orbit that differs from $a$ at a node of
$D$. If some periodic state of $G$ does not lie on the orbit of $a$, then $D$ contains a node that
is not in $P$.

Source: derived here. -/
theorem IsDistinguishingSet.exists_mem_notMem_of_mem_periodicPts {P D : Finset (Fin n)}
    (hD : IsDistinguishingSet (pin F P a) a D) {b : Fin n → Bool}
    (hb : b ∈ periodicPts (pin F P a)) (hba : ∀ t, (pin F P a)^[t] a ≠ b) : ∃ i ∈ D, i ∉ P := by
  obtain ⟨t, i, hi, hne⟩ := hD.2 b hb hba
  exact ⟨i, hi, fun hiP => hne (iterate_apply_of_mem_periodicPts_pin hb hiP t)⟩

-- The nodes pinned after the first `j` rounds: the input nodes and the nodes of `w 1, …, w j`.
private def pinnedUpTo (F : (Fin n → Bool) → Fin n → Bool) (w : ℕ → Finset (Fin n)) (j : ℕ) :
    Finset (Fin n) :=
  inputNodes F ∪ (Finset.Ico 1 (j + 1)).biUnion w

private theorem pinnedUpTo_zero (w : ℕ → Finset (Fin n)) : pinnedUpTo F w 0 = inputNodes F := by
  simp [pinnedUpTo]

private theorem pinnedUpTo_succ (w : ℕ → Finset (Fin n)) (j : ℕ) :
    pinnedUpTo F w (j + 1) = pinnedUpTo F w j ∪ w (j + 1) := by
  ext i
  simp only [pinnedUpTo, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico]
  constructor
  · rintro (h | ⟨r, ⟨h1, h2⟩, hr⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
      · exact Or.inl (Or.inr ⟨r, ⟨h1, h2⟩, hr⟩)
      · exact Or.inr hr
  · rintro ((h | ⟨r, ⟨h1, h2⟩, hr⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨r, ⟨h1, by omega⟩, hr⟩
    · exact Or.inr ⟨j + 1, ⟨by omega, by omega⟩, h⟩

-- Round `j + 1` of an iterative pinning, in the network pinned by the first `j` rounds.
private theorem IsIterativePinning.round {w : ℕ → Finset (Fin n)} (hw : IsIterativePinning F a w)
    (j : ℕ) :
    IsDistinguishingSet (pin F (pinnedUpTo F w j) a) a (w (j + 1)) ∧
      ∀ D, IsDistinguishingSet (pin F (pinnedUpTo F w j) a) a D → (w (j + 1)).card ≤ D.card :=
  hw (j + 1) j.succ_pos

-- Every node pinned by the first `j` rounds is constant on the orbit of `a`.
private theorem IsIterativePinning.iterate_apply_of_mem {w : ℕ → Finset (Fin n)}
    (hw : IsIterativePinning F a w) (j : ℕ) :
    ∀ i ∈ pinnedUpTo F w j, ∀ t, (F^[t] a) i = a i := by
  induction j with
  | zero =>
    intro i hi t
    rw [pinnedUpTo_zero] at hi
    exact iterate_apply_of_mem_inputNodes hi a t
  | succ j ih =>
    intro i hi t
    rw [pinnedUpTo_succ, Finset.mem_union] at hi
    rcases hi with hi | hi
    · exact ih i hi t
    · have h := (hw.round j).1.1 i hi t
      rwa [iterate_pin_eq_iterate (fun t i hi => ih i hi t)] at h

/-- **Size bounds for control kernels from successive smallest distinguishing sets.** Let
$F : \{0,1\}^n \to \{0,1\}^n$ be a synchronous Boolean network with $m$ input nodes (nodes $p$
with $F(x)_p = x_p$ for every state $x$), $a$ a state with forward orbit
$A = \{F^t(a) : t \in \mathbb N\}$ (the attractor through $a$ when $a$ is periodic), and $K$ a
control kernel of $A$. Let $w^{(1)}, w^{(2)}, \dots$ be successive smallest sets of distinguishing
nodes: for every $i \ge 1$, in the network $G_{i-1}$ that is $F$ with its input nodes and the nodes
of $w^{(1)}, \dots, w^{(i-1)}$ pinned to their values at $a$, the set $w^{(i)}$ is a set of
distinguishing nodes of the orbit of $a$ (its nodes are constant on that orbit, and every periodic
state of $G_{i-1}$ off the orbit has a state of its orbit that differs from $a$ at a node of
$w^{(i)}$), and no such set has fewer nodes. Then $w^{(i)}$ is empty for every $i > n$; once the
input nodes and the nodes of $w^{(1)}, \dots, w^{(n)}$ are pinned to their values at $a$, every
periodic state of the pinned network lies on $A$; and

$$m + |w^{(1)}| \le |K| \le m + |w^{(1)}| + \sum_{i=2}^{n} |w^{(i)}|,$$

where the sum is empty when $n < 2$.

Source: [E. Borriello, B. C. Daniels, *The basis of easy controllability in Boolean networks*
(Propositions 1 and 2; Results, Additional control nodes, Eq. (2))][borriello2021controllability],
which states these bounds for successive smallest sets of distinguishing nodes, taken round by
round until $A$ is the only attractor; that the rounds end within $n$ rounds is derived here. -/
theorem IsControlKernel.card_bounds_of_isIterativePinning (hK : IsControlKernel F a K)
    {w : ℕ → Finset (Fin n)} (hw : IsIterativePinning F a w) :
    (∀ i, n < i → w i = ∅) ∧
      periodicPts (pin F (inputNodes F ∪ (Finset.Icc 1 n).biUnion w) a) ⊆
        Set.range (fun t => F^[t] a) ∧
      (inputNodes F).card + (w 1).card ≤ K.card ∧
      K.card ≤ (inputNodes F).card + (w 1).card + ∑ i ∈ Finset.Icc 2 n, (w i).card := by
  have hconst := hw.iterate_apply_of_mem
  have horbit : ∀ j t, (pin F (pinnedUpTo F w j) a)^[t] a = F^[t] a := fun j =>
    iterate_pin_eq_iterate fun t i hi => hconst j i hi t
  -- When no other attractor is left after round `j`, round `j + 1` is empty.
  have hempty : ∀ j, periodicPts (pin F (pinnedUpTo F w j) a) ⊆ Set.range (fun t => F^[t] a) →
      w (j + 1) = ∅ := by
    intro j hj
    refine Finset.card_eq_zero.mp (Nat.le_zero.mp ((hw.round j).2 ∅
      ⟨fun i hi => absurd hi (Finset.notMem_empty i), fun b hb hba => absurd (hj hb) ?_⟩))
    rintro ⟨t, rfl⟩
    exact hba t (horbit j t)
  -- While another attractor is left after round `j`, round `j + 1` pins a node not pinned before.
  have hfresh : ∀ j, ¬ periodicPts (pin F (pinnedUpTo F w j) a) ⊆ Set.range (fun t => F^[t] a) →
      ∃ i ∈ w (j + 1), i ∉ pinnedUpTo F w j := by
    intro j hj
    obtain ⟨b, hb, hbr⟩ := Set.not_subset.mp hj
    exact (hw.round j).1.exists_mem_notMem_of_mem_periodicPts hb fun t e =>
      hbr ⟨t, (horbit j t).symm.trans e⟩
  -- So, while another attractor is left after round `j`, at least `j` nodes are pinned.
  have hcount : ∀ j, ¬ periodicPts (pin F (pinnedUpTo F w j) a) ⊆ Set.range (fun t => F^[t] a) →
      j ≤ (pinnedUpTo F w j).card := by
    intro j
    induction j with
    | zero => exact fun _ => Nat.zero_le _
    | succ j ih =>
      intro hj
      have hj' : ¬ periodicPts (pin F (pinnedUpTo F w j) a) ⊆ Set.range (fun t => F^[t] a) := by
        intro hsub
        apply hj
        rwa [pinnedUpTo_succ, hempty j hsub, Finset.union_empty]
      obtain ⟨i, hi, hiP⟩ := hfresh j hj'
      have hlt : (pinnedUpTo F w j).card < (pinnedUpTo F w (j + 1)).card := by
        rw [pinnedUpTo_succ]
        exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
          ⟨i, Finset.mem_union_right _ hi, hiP⟩)
      have := ih hj'
      omega
  -- Hence no other attractor is left after `n` rounds or more.
  have hterm : ∀ j, n ≤ j →
      periodicPts (pin F (pinnedUpTo F w j) a) ⊆ Set.range (fun t => F^[t] a) := by
    intro j hj
    by_contra h
    obtain ⟨i, -, hiP⟩ := hfresh j h
    have h1 := hcount j h
    have h2 : (pinnedUpTo F w j).card < Finset.univ.card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun e => hiP (e ▸ Finset.mem_univ i))
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hIcc : inputNodes F ∪ (Finset.Icc 1 n).biUnion w = pinnedUpTo F w n := by
    have h : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [pinnedUpTo, h]
  refine ⟨fun i hi => ?_, hIcc ▸ hterm n le_rfl, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact hempty j (hterm j (by omega))
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ s : Finset (Fin 0), s.card = 0 := fun s => by
        rw [Finset.eq_empty_of_isEmpty s, Finset.card_empty]
      simp [h0]
    · -- Apply the general bounds at the stopping index `n`.
      have hsplit : w 1 ∪ (Finset.Icc 2 n).biUnion w = (Finset.Icc 1 n).biUnion w := by
        ext i
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc]
        constructor
        · rintro (h | ⟨r, ⟨h1, h2⟩, h⟩)
          · exact ⟨1, ⟨le_rfl, hn⟩, h⟩
          · exact ⟨r, ⟨by omega, h2⟩, h⟩
        · rintro ⟨r, ⟨h1, h2⟩, h⟩
          rcases Nat.eq_or_lt_of_le h1 with rfl | h1
          · exact Or.inl h
          · exact Or.inr ⟨r, ⟨by omega, h2⟩, h⟩
      refine hK.card_bounds w n (fun D hD => (hw.round 0).2 D (by rwa [pinnedUpTo_zero]))
        (fun i hi t => hconst n i ?_ t) ?_
      · rw [← hIcc, ← hsplit]
        exact Finset.mem_union_right _ hi
      · rw [hsplit, hIcc]
        exact hterm n le_rfl

/-- **Iterative pinnings of fixed points exist.** For every synchronous Boolean network
$F : \{0,1\}^n \to \{0,1\}^n$ and every fixed point $a$ of $F$, there are sets of nodes
$w^{(1)}, w^{(2)}, \dots$ such that, for every $i \ge 1$, in the network $G_{i-1}$ that is $F$ with
its input nodes (nodes $p$ with $F(x)_p = x_p$ for every state $x$) and the nodes of
$w^{(1)}, \dots, w^{(i-1)}$ pinned to their values at $a$, the set $w^{(i)}$ is a set of
distinguishing nodes of $a$ (every periodic state $b \ne a$ of $G_{i-1}$ has a state of its orbit
that differs from $a$ at a node of $w^{(i)}$) and no such set has fewer nodes.

Source: derived here. -/
theorem exists_isIterativePinning_of_isFixedPt (ha : IsFixedPt F a) :
    ∃ w : ℕ → Finset (Fin n), IsIterativePinning F a w := by
  -- In every pinned network, `a` has a smallest set of distinguishing nodes.
  have hex : ∀ P : Finset (Fin n), ∃ D, IsDistinguishingSet (pin F P a) a D ∧
      ∀ D', IsDistinguishingSet (pin F P a) a D' → D.card ≤ D'.card := by
    intro P
    have hfix : IsFixedPt (pin F P a) a := by
      funext i
      by_cases hi : i ∈ P
      · exact pin_apply_of_mem hi
      · rw [pin_apply_of_notMem hi]
        exact congrFun ha i
    have huniv : IsDistinguishingSet (pin F P a) a Finset.univ := by
      refine ⟨fun i _ t => by rw [iterate_fixed hfix], fun b _ hba => ?_⟩
      obtain ⟨i, hi⟩ := Function.ne_iff.mp fun e : b = a => hba 0 e.symm
      exact ⟨0, i, Finset.mem_univ i, hi⟩
    obtain ⟨D, hD, hmin⟩ := Set.exists_min_image {D | IsDistinguishingSet (pin F P a) a D}
      Finset.card (Set.toFinite _) ⟨_, huniv⟩
    exact ⟨D, hD, hmin⟩
  choose step hstep using hex
  -- The pinned sets: the input nodes, then each time the chosen set of the network pinned so far.
  obtain ⟨Q, hQ0, hQs⟩ : ∃ Q : ℕ → Finset (Fin n), Q 0 = inputNodes F ∧
      ∀ j, Q (j + 1) = Q j ∪ step (Q j) :=
    ⟨fun j => (fun P => P ∪ step P)^[j] (inputNodes F), rfl, fun j => iterate_succ_apply' _ _ _⟩
  have hQ : ∀ j,
      inputNodes F ∪ (Finset.Ico 1 (j + 1)).biUnion (fun i => step (Q (i - 1))) = Q j := by
    intro j
    induction j with
    | zero => simp [hQ0]
    | succ j ih =>
      rw [hQs j]
      ext x
      have hx := Finset.ext_iff.mp ih x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico] at hx ⊢
      constructor
      · rintro (h | ⟨r, ⟨h1, h2⟩, h⟩)
        · exact Or.inl (hx.mp (Or.inl h))
        · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
          · exact Or.inl (hx.mp (Or.inr ⟨r, ⟨h1, h2⟩, h⟩))
          · exact Or.inr (by simpa using h)
      · rintro (h | h)
        · rcases hx.mpr h with h | ⟨r, ⟨h1, h2⟩, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨r, ⟨h1, by omega⟩, h⟩
        · exact Or.inr ⟨j + 1, ⟨by omega, by omega⟩, by simpa using h⟩
  refine ⟨fun i => step (Q (i - 1)), ?_⟩
  rw [isIterativePinning_iff]
  intro i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simpa only [hQ j, Nat.add_sub_cancel] using hstep (Q j)

end Domains.Biology.Dynamics.ControlKernels
