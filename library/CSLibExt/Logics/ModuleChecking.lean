/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.KripkeStructure
public import Mathlib.Data.List.Chain
public import Mathlib.Order.Setoid.Basic

/-!
# Module checking

A module, or open Kripke structure, is a Kripke structure with a single initial state whose
states are split into system states and environment states, together with an equivalence
relation relating the states the environment cannot distinguish. A strategy tree prunes the
computation tree of the module at environment nodes, uniformly in what the environment sees, and
the module reactively satisfies a CTL formula when every strategy tree satisfies it. Module
checking asks, given a module and a formula, whether the module reactively satisfies the formula.
An open pushdown system with `TurnVisible` induces a module on its configurations.

The computation tree is represented by its nodes, the finite paths `[s₀, s₁, …, sₚ]` of the
module from its initial state `s₀`; the children of a node `x` are the nodes `x ++ [t]`.

## References

* L. Bozzelli, *New results on pushdown module checking with imperfect information*, GandALF
  2011, EPTCS 54, pp. 162–177, <https://doi.org/10.4204/EPTCS.54.12>; Section 2 of
  [arXiv:1106.1239v1](https://arxiv.org/abs/1106.1239v1).
-/

@[expose] public section

namespace Cslib

/-- **Module (open Kripke structure).** A module $\mathcal M = \langle AP, S = S_{sy} \cup
S_{en}, s_0, R, L, \cong\rangle$ over a type `State` of states and a type `Atom` of atomic
propositions is a Kripke structure with transition relation $R \subseteq S \times S$, labelling
$L : S \to 2^{AP}$ and the single initial state $s_0$ (its set of initial states is $\{s_0\}$),
together with a set $S_{en}$ of *environment states*, the other states being the *system states*
$S_{sy}$, and an equivalence relation $\cong$ on $S$ relating the states the environment cannot
distinguish. Since the environment knows whose turn it is, $s \cong s'$ implies that $s \in
S_{en}$ iff $s' \in S_{en}$. With $\cong$ the equality relation, the environment has perfect
information.

The state type may be infinite. The source takes $AP$ finite; here `Atom` is any type, and the
source's modules are those with `Atom` finite. Source: L. Bozzelli, *New results on pushdown
module checking with imperfect information*, GandALF 2011, Section 2.1
(arXiv:1106.1239v1). -/
structure OpenKripkeStructure (State Atom : Type*) extends KripkeStructure State Atom where
  /-- The initial state $s_0$. -/
  init : State
  /-- The initial states are exactly $s_0$. -/
  initial_eq : initial = {init}
  /-- The environment states $S_{en}$; the other states are the system states $S_{sy}$. -/
  env : Set State
  /-- The indistinguishability relation $\cong$. -/
  indist : Setoid State
  /-- Indistinguishable states are both environment states or both system states. -/
  mem_env_iff_of_indist : ∀ ⦃s s' : State⦄, indist s s' → (s ∈ env ↔ s' ∈ env)

namespace OpenKripkeStructure

variable {State Atom : Type*} (M : OpenKripkeStructure State Atom)

/-- **Nodes of the computation tree.** The computation tree $T_{\mathcal M}$ unwinds the module
$\mathcal M$ from its initial state $s_0$. Its nodes are the finite paths of $\mathcal M$ from
$s_0$: the lists $[s_0, s_1, \dots, s_p]$ with $p \ge 0$ and $(s_i, s_{i+1}) \in R$ for every
$i < p$. The root is $[s_0]$, a node is labelled by its last state $s_p$, and the children of a
node $x$ labelled $s$ are the lists $x \mathbin{+\!\!+} [t]$ with $(s, t) \in R$, one for each
successor $t$ of $s$. Source: Bozzelli, GandALF 2011, Sections 2 and 2.1. -/
def IsNode (x : List State) : Prop :=
  x.head? = some M.init ∧ x.IsChain fun s t => M.lts.Tr s () t

namespace IsNode

variable {M}

/-- Every nonempty prefix of a node of the computation tree is a node. -/
theorem of_prefix {x y : List State} (hx : M.IsNode x) (hyx : y <+: x) (hy : y ≠ []) :
    M.IsNode y := by
  obtain ⟨l, rfl⟩ := hyx
  unfold IsNode at hx ⊢
  exact ⟨(List.head?_append_of_ne_nil y hy).symm.trans hx.1, (List.isChain_append.mp hx.2).1⟩

/-- Extending a node of the computation tree labelled $s$ by a successor $t$ of $s$ gives a node,
a child of the first. -/
theorem append_singleton {x : List State} {s t : State} (hx : M.IsNode x) (hs : s ∈ x.getLast?)
    (ht : M.lts.Tr s () t) : M.IsNode (x ++ [t]) := by
  have hne : x ≠ [] := by
    rintro rfl
    simp at hs
  unfold IsNode at hx ⊢
  refine ⟨(List.head?_append_of_ne_nil x hne).trans hx.1,
    List.isChain_append.mpr ⟨hx.2, List.isChain_singleton t, ?_⟩⟩
  intro a ha b hb
  obtain rfl := Option.mem_unique ha hs
  obtain rfl : t = b := Option.mem_some_iff.mp hb
  exact ht

end IsNode

/-- **Visible part of a node.** For a node $x = [s_1, \dots, s_p]$ of the computation tree,
$\mathrm{vis}(x)$ is the sequence $\mathrm{vis}(s_1), \dots, \mathrm{vis}(s_p)$ of the
$\cong$-classes of the states on the path from the root to $x$. Source: Bozzelli, GandALF 2011,
Section 2.1. -/
def vis (x : List State) : List (Quotient M.indist) :=
  x.map (Quotient.mk M.indist)

/-- **Strategy tree.** A strategy tree of a module $\mathcal M$ (from its initial state $s_0$),
an environment's view of the execution, is a set $T$ of nodes of the computation tree
$T_{\mathcal M}$ such that:
* $T$ contains the root $[s_0]$, and every nonempty prefix of a node in $T$ is in $T$, so that
  $T$ is a subtree of $T_{\mathcal M}$ containing the root;
* every node $x \in T$ labelled by a system state $s$ keeps all its children: $x \mathbin{+\!\!+}
  [t] \in T$ for every successor $t$ of $s$;
* every node $x \in T$ labelled by an environment state $s$ that has a successor keeps at least
  one child: $x \mathbin{+\!\!+} [t] \in T$ for some successor $t$ of $s$;
* for all nodes $x_1, x_2$ of $T_{\mathcal M}$ with $\mathrm{vis}(x_1) = \mathrm{vis}(x_2)$,
  $x_1 \in T$ iff $x_2 \in T$.

Source: Bozzelli, GandALF 2011, Section 2.1. -/
structure IsStrategyTree (T : Set (List State)) : Prop where
  /-- Every member of `T` is a node of the computation tree. -/
  isNode : ∀ x ∈ T, M.IsNode x
  /-- The root `[s₀]` is in `T`. -/
  root_mem : [M.init] ∈ T
  /-- Every nonempty prefix of a node in `T` is in `T`. -/
  prefix_mem : ∀ x ∈ T, ∀ y, y <+: x → y ≠ [] → y ∈ T
  /-- A node labelled by a system state keeps all its children. -/
  child_mem_of_not_mem_env : ∀ x ∈ T, ∀ s ∈ x.getLast?, s ∉ M.env →
    ∀ t, M.lts.Tr s () t → x ++ [t] ∈ T
  /-- A node labelled by an environment state with a successor keeps at least one child. -/
  exists_child_mem_of_mem_env : ∀ x ∈ T, ∀ s ∈ x.getLast?, s ∈ M.env →
    (∃ t, M.lts.Tr s () t) → ∃ t, M.lts.Tr s () t ∧ x ++ [t] ∈ T
  /-- Nodes with the same visible part are both in `T` or both outside it. -/
  mem_iff_of_vis_eq : ∀ x₁ x₂, M.IsNode x₁ → M.IsNode x₂ → M.vis x₁ = M.vis x₂ →
    (x₁ ∈ T ↔ x₂ ∈ T)

/-- The whole computation tree $T_{\mathcal M}$, the set of all its nodes, is a strategy tree:
that of the maximal environment, which prunes nothing. The source describes $T_{\mathcal M}$ as
the behaviour under the maximal environment (Bozzelli, GandALF 2011, Section 2.1); that it meets
the definition of a strategy tree is derived here. -/
theorem isStrategyTree_setOf_isNode : M.IsStrategyTree {x | M.IsNode x} where
  isNode _ hx := hx
  root_mem := show M.IsNode [M.init] by
    unfold IsNode
    exact ⟨rfl, List.isChain_singleton _⟩
  prefix_mem _ hx _ hyx hy := IsNode.of_prefix hx hyx hy
  child_mem_of_not_mem_env _ hx _ hs _ _ ht := IsNode.append_singleton hx hs ht
  exists_child_mem_of_mem_env _ hx _ hs _ := fun ⟨t, ht⟩ =>
    ⟨t, ht, IsNode.append_singleton hx hs ht⟩
  mem_iff_of_vis_eq _ _ h₁ h₂ _ := iff_of_true h₁ h₂

/-- **Tree of a set of nodes.** The transition system whose states are the members of a set $T$
of lists of states, with a transition from $x$ to $y$ exactly when $y = x \mathbin{+\!\!+} [t]$
for some state $t$: for a strategy tree, from each node to each of its children in $T$.
Source: Bozzelli, GandALF 2011, Section 2 (trees and their children). -/
def treeLTS (T : Set (List State)) : LTS T Unit where
  Tr x _ y := ∃ t, y.val = x.val ++ [t]

/-- **Labels of nodes.** The atomic propositions true at a node of the computation tree are
those true at the state labelling it, its last state: an atom $a$ holds at $x$ when $x$ has a
last state $s$ with $a \in L(s)$. The source sees a strategy tree as a $2^{AP}$-labelled tree in
this way (Bozzelli, GandALF 2011, Section 2.1). -/
def nodeLabel (x : List State) (a : Atom) : Prop :=
  ∃ s ∈ x.getLast?, M.label s a

/-- **Reactive satisfaction.** A module $\mathcal M$ *reactively satisfies* a CTL formula
$\varphi$, written $\mathcal M \models_r \varphi$, if every strategy tree of $\mathcal M$, with
each node labelled by $L$ of its last state, satisfies $\varphi$ at its root $[s_0]$. The *module
checking problem* asks, given $\mathcal M$ and $\varphi$, whether $\mathcal M \models_r \varphi$.
Thus $\mathcal M \not\models_r \varphi$ says only that some strategy tree does not satisfy
$\varphi$, whereas $\mathcal M \models_r \neg\varphi$ says that every strategy tree satisfies
$\neg\varphi$. The source takes $\varphi$ in positive normal form; here every CTL formula,
negations included, is allowed.

Satisfaction on a strategy tree is that of `Cslib.CTL.Satisfies` on its transition system
`treeLTS`, whose paths may end at leaves: at a leaf, $\mathsf{EX}\,\psi$ fails and
$\mathsf{AX}\,\psi = \neg\mathsf{EX}\,\neg\psi$ holds, $\mathsf{EG}\,\psi$ requires an infinite
path, and $\mathsf{A}[\psi\,\mathsf{U}\,\chi]$ ranges over the maximal paths, finite or infinite.
The source refers to the usual semantics of CTL on labelled trees.
Source: Bozzelli, GandALF 2011, Section 2.1. -/
def ReactivelySatisfies (φ : CTL.Formula Atom) : Prop :=
  ∀ T (hT : M.IsStrategyTree T),
    CTL.Satisfies (treeLTS T) (fun x => M.nodeLabel x.val) ⟨[M.init], hT.root_mem⟩ φ

end OpenKripkeStructure

namespace OpenPushdownSystem

/-- **Visible part of a stack symbol.** For a stack symbol given as a set $\gamma$ of stack
content variables, and the set $I_\Gamma$ of visible stack content variables (the others being
invisible), $\mathrm{vis}(\gamma)$ is the empty word $\varepsilon$, written `none`, if $\gamma$ is
nonempty and has no visible variable, and $\gamma \cap I_\Gamma$, written `some`, otherwise. In
particular the empty symbol $\gamma = \emptyset$ has visible part $\emptyset$, not
$\varepsilon$. Source: Bozzelli, GandALF 2011, Section 2.2. -/
noncomputable def visibleSymbol {SVar : Type*} (visible γ : Set SVar) : Option (Set SVar) := by
  classical
  exact if γ.Nonempty ∧ γ ⊆ visibleᶜ then none else some (γ ∩ visible)

end OpenPushdownSystem

/-- **Open pushdown system (OPD).** An OPD $\mathcal S = \langle AP, Q, q_0, \Gamma, \flat,
\Delta, \mu, \mathit{Env}\rangle$ consists of a type `Atom` of propositions $AP$, a type `Q` of
control states with initial state $q_0$, a type `Γ` of stack symbols, a bottom symbol
$\flat \notin \Gamma$ (written `none` in `Option Γ`, whose `some γ` are the symbols of
$\Gamma$), and:
* the transition relation $\Delta$, given by its internal transitions $q \to q'$ (pairs
  $(q, q')$), push transitions $q \xrightarrow{\mathtt{push}(\gamma)} q'$ with $\gamma \in \Gamma$
  (triples $(q, q', \gamma)$) and pop transitions $q \xrightarrow{\mathtt{pop}(\gamma)} q'$ with
  $\gamma \in \Gamma \cup \{\flat\}$ (triples $(q, \gamma, q')$);
* a labelling $\mu : Q \times (\Gamma \cup \{\flat\}) \to 2^{AP}$;
* a set $\mathit{Env} \subseteq Q \times (\Gamma \cup \{\flat\})$ of environment pairs (control
  state, top of stack).

Control states are sets of control variables and stack symbols are sets of stack content
variables: `ctrlVars` and `stackVars` identify them with such sets, injectively, so that $Q
\subseteq 2^{I \cup H}$ and $\Gamma \subseteq 2^{I_\Gamma \cup H_\Gamma}$, where the visible
control variables $I$ form the set `visibleCtrl`, the invisible ones $H$ are the other members of
`CVar`, and likewise $I_\Gamma$ is `visibleStack` and $H_\Gamma$ the rest of `SVar`. The visible
part of $q$ is $\mathrm{vis}(q) = q \cap I$, and that of a symbol is given by
`OpenPushdownSystem.visibleSymbol`, with $\mathrm{vis}(\flat) = \flat$. A configuration is a pair
$(q, \alpha)$ of a control state and a stack content $\alpha \in \Gamma^* \flat$, whose top
$\mathrm{top}(\alpha)$ is its leftmost symbol. The environment must know whose turn it is:
whenever $(\mathrm{vis}(q), \mathrm{vis}(\mathrm{top}(\alpha))) = (\mathrm{vis}(q'),
\mathrm{vis}(\mathrm{top}(\alpha')))$, $(q, \mathrm{top}(\alpha)) \in \mathit{Env}$ iff $(q',
\mathrm{top}(\alpha')) \in \mathit{Env}$. Here a stack content $\gamma_0 \dots \gamma_n \flat$
is the list $[\gamma_0, \dots, \gamma_n]$, whose head is the top unless the list is empty, when
the top is $\flat$.

The source takes $AP$, $Q$, $\Gamma$, $I$, $H$, $I_\Gamma$ and $H_\Gamma$ finite; here the types
are arbitrary, and the source's OPDs are those with finite types. Source: L. Bozzelli, *New
results on pushdown module checking with imperfect information*, GandALF 2011, Section 2.2
(arXiv:1106.1239v1). -/
structure OpenPushdownSystem (Atom Q Γ CVar SVar : Type*) where
  /-- The set of control variables that a control state is. -/
  ctrlVars : Q → Set CVar
  /-- Distinct control states are distinct sets of control variables. -/
  ctrlVars_injective : Function.Injective ctrlVars
  /-- The visible control variables $I$; the others are the invisible ones $H$. -/
  visibleCtrl : Set CVar
  /-- The set of stack content variables that a stack symbol is. -/
  stackVars : Γ → Set SVar
  /-- Distinct stack symbols are distinct sets of stack content variables. -/
  stackVars_injective : Function.Injective stackVars
  /-- The visible stack content variables $I_\Gamma$; the others are the invisible ones
  $H_\Gamma$. -/
  visibleStack : Set SVar
  /-- The initial control state $q_0$. -/
  init : Q
  /-- The internal transitions $q \to q'$, as pairs $(q, q')$. -/
  internal : Set (Q × Q)
  /-- The push transitions $q \xrightarrow{\mathtt{push}(\gamma)} q'$, as triples
  $(q, q', \gamma)$. -/
  push : Set (Q × Q × Γ)
  /-- The pop transitions $q \xrightarrow{\mathtt{pop}(\gamma)} q'$, as triples $(q, \gamma, q')$
  with `none` for $\gamma = \flat$. -/
  pop : Set (Q × Option Γ × Q)
  /-- The labelling $\mu$: the propositions true at a control state with a given top of stack. -/
  label : Q → Option Γ → Atom → Prop
  /-- The environment pairs $\mathit{Env}$ of a control state and a top of stack. -/
  env : Set (Q × Option Γ)
  /-- Configurations whose control states and tops of stack have the same visible parts agree on
  whether their pairs are environment pairs. -/
  mem_env_iff : ∀ (q q' : Q) (α α' : List Γ),
    ctrlVars q ∩ visibleCtrl = ctrlVars q' ∩ visibleCtrl →
    α.head?.map (fun γ => OpenPushdownSystem.visibleSymbol visibleStack (stackVars γ)) =
      α'.head?.map (fun γ => OpenPushdownSystem.visibleSymbol visibleStack (stackVars γ)) →
    ((q, α.head?) ∈ env ↔ (q', α'.head?) ∈ env)

namespace OpenPushdownSystem

variable {Atom Q Γ CVar SVar : Type*} (S : OpenPushdownSystem Atom Q Γ CVar SVar)

/-- **Visible part of a control state.** $\mathrm{vis}(q) = q \cap I$, the visible control
variables of $q$. Source: Bozzelli, GandALF 2011, Section 2.2. -/
def visCtrl (q : Q) : Set CVar :=
  S.ctrlVars q ∩ S.visibleCtrl

/-- **Visible part of a stack symbol of an OPD.** The visible part
`OpenPushdownSystem.visibleSymbol` of the stack symbol $\gamma$, as a set of stack content
variables: $\varepsilon$ (`none`) if $\gamma$ is nonempty and contained in $H_\Gamma$, and
$\gamma \cap I_\Gamma$ otherwise. Source: Bozzelli, GandALF 2011, Section 2.2. -/
noncomputable def visSym (γ : Γ) : Option (Set SVar) :=
  visibleSymbol S.visibleStack (S.stackVars γ)

/-- **Visible part of a stack content.** For $\alpha = \gamma_0 \dots \gamma_n \flat$, the
visible part $\mathrm{vis}(\alpha) = \mathrm{vis}(\gamma_0) \dots \mathrm{vis}(\gamma_n) \flat$,
in which each $\mathrm{vis}(\gamma_i) = \varepsilon$ erases its symbol; it is recorded as the list
of the remaining visible parts, the final $\flat$ being common to all stack contents.
Source: Bozzelli, GandALF 2011, Section 2.2. -/
noncomputable def visStack (α : List Γ) : List (Set SVar) :=
  α.filterMap S.visSym

/-- **Visible part of a configuration.** The visible part of a configuration $(q, \alpha)$ is
$(\mathrm{vis}(q), \mathrm{vis}(\alpha))$. Source: Bozzelli, GandALF 2011, Section 2.2. -/
noncomputable def visConfig (c : Q × List Γ) : Set CVar × List (Set SVar) :=
  (S.visCtrl c.1, S.visStack c.2)

/-- **Visible stack content depth.** The stack content depth of an OPD is visible if no stack
symbol has visible part $\varepsilon$: $\mathrm{vis}(\gamma) \neq \varepsilon$ for every
$\gamma \in \Gamma$, so that the environment always sees how many symbols are on the stack.
Source: Bozzelli, GandALF 2011, Section 2.2. -/
def VisibleStackDepth : Prop :=
  ∀ γ, S.visSym γ ≠ none

/-- **Transitions between configurations.** There is a transition from $(q, \alpha)$ to $(q',
\alpha')$ exactly when (1) $q \to q'$ is an internal transition and $\alpha' = \alpha$, or (2)
$q \xrightarrow{\mathtt{push}(\gamma)} q'$ is a push transition and $\alpha' = \gamma\alpha$, or
(3) $q \xrightarrow{\mathtt{pop}(\gamma)} q'$ is a pop transition and either $\alpha' = \alpha =
\gamma = \flat$, or $\gamma \neq \flat$ and $\alpha = \gamma\alpha'$. A pop of $\flat$ thus leaves
the empty stack unchanged. Source: Bozzelli, GandALF 2011, Section 2.2. -/
def step (c c' : Q × List Γ) : Prop :=
  ((c.1, c'.1) ∈ S.internal ∧ c'.2 = c.2) ∨
    (∃ γ, (c.1, c'.1, γ) ∈ S.push ∧ c'.2 = γ :: c.2) ∨
    ((c.1, none, c'.1) ∈ S.pop ∧ c.2 = [] ∧ c'.2 = []) ∨
    (∃ γ, (c.1, some γ, c'.1) ∈ S.pop ∧ c.2 = γ :: c'.2)

/-- **Environment configurations.** A configuration $(q, \alpha)$ is an environment configuration
when $(q, \mathrm{top}(\alpha)) \in \mathit{Env}$. Source: Bozzelli, GandALF 2011, Section 2.2. -/
def IsEnvConfig (c : Q × List Γ) : Prop :=
  (c.1, c.2.head?) ∈ S.env

/-- **The environment sees its turn.** Any two configurations with the same visible part are both
environment configurations or neither. This is the condition a module places on its
indistinguishability relation, for the module of an OPD (Bozzelli, GandALF 2011, Sections 2.1
and 2.2). -/
def TurnVisible : Prop :=
  ∀ c c' : Q × List Γ, S.visConfig c = S.visConfig c' → (S.IsEnvConfig c ↔ S.IsEnvConfig c')

/-- If the stack content depth of an OPD is visible, then any two configurations with the same
visible part are both environment configurations or neither. Two such configurations have tops of
stack with the same visible part, so this follows from the condition that the OPD places on its
environment pairs. Derived here from the definitions of Bozzelli, GandALF 2011, Section 2.2. -/
theorem turnVisible_of_visibleStackDepth (h : S.VisibleStackDepth) : S.TurnVisible := by
  rintro ⟨q, α⟩ ⟨q', α'⟩ hv
  simp only [visConfig, Prod.mk.injEq] at hv
  obtain ⟨hq, hα⟩ := hv
  refine S.mem_env_iff q q' α α' hq ?_
  change α.head?.map S.visSym = α'.head?.map S.visSym
  cases α with
  | nil =>
    cases α' with
    | nil => rfl
    | cons γ' r' =>
      obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.mp (h γ')
      simp [visStack, hv'] at hα
  | cons γ r =>
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (h γ)
    cases α' with
    | nil => simp [visStack, hv] at hα
    | cons γ' r' =>
      obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.mp (h γ')
      simp only [visStack, List.filterMap_cons, hv, hv', List.cons.injEq] at hα
      simp [hv, hv', hα.1]

/-- **Module of an OPD.** The module $\mathcal M_{\mathcal S}$ induced by an OPD $\mathcal S$
whose environment sees its turn (`TurnVisible`): its states are the configurations $(q, \alpha)$,
its initial state is $(q_0, \flat)$, with the empty stack, its transitions are those of `step`,
$L((q, \alpha)) = \mu(q, \mathrm{top}(\alpha))$, its environment states are the environment
configurations, those with $(q, \mathrm{top}(\alpha)) \in \mathit{Env}$, and $(q, \alpha) \cong
(q', \alpha')$ iff $(\mathrm{vis}(q), \mathrm{vis}(\alpha)) = (\mathrm{vis}(q'),
\mathrm{vis}(\alpha'))$.

The source defines $\mathcal M_{\mathcal S}$ for every OPD. The hypothesis is the module's
condition that indistinguishable states are both environment states or neither; it holds when the
stack content depth is visible (`turnVisible_of_visibleStackDepth`). Source: Bozzelli, GandALF
2011, Section 2.2. -/
noncomputable def toOpenKripkeStructure (h : S.TurnVisible) :
    OpenKripkeStructure (Q × List Γ) Atom where
  lts := ⟨fun c _ c' => S.step c c'⟩
  initial := {(S.init, [])}
  label c := S.label c.1 c.2.head?
  init := (S.init, [])
  initial_eq := rfl
  env := {c | S.IsEnvConfig c}
  indist := Setoid.ker S.visConfig
  mem_env_iff_of_indist c c' hc := h c c' (Setoid.ker_def.mp hc)

end OpenPushdownSystem

end Cslib
