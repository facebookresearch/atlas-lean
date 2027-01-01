/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Epistemic.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Parameterized public announcement logic over regular Kripke structures

A parameterized Kripke structure describes systems with arbitrarily many agents: each state has
a size, the number of agents in it, and agent `i` of a state of size `n`, for `i < n`, has an
indistinguishability relation and labels of its own. It is regular when its states are words, one
letter per agent, and its relations are recognized by a finite automaton reading the two states
and the position of the agent in parallel. Parameterized public announcement logic (PPAL) speaks
about such structures with quantifiers over agents and public announcements, and PPAL* adds an
announcement iterated any finite number of times. These are the definitions of Stan and Lin.

## Main definitions

* `ParamKripke`: parameterized Kripke structures, on `Cslib.Epistemic.Model` with the agents
  `ℕ` and the atoms `AP × ℕ` (the proposition `p` of agent `i`), and a size.
* `ParamKripke.IsRegular`: regular Kripke structures.
* `Formula`, `Formula.IsPPAL`, `Formula.IsClosed`: PPAL* formulas, those of PPAL, and closed
  formulas.
* `ParamKripke.SatIn`, `ParamKripke.satSet`: satisfaction in the substructure on a set of states,
  and the set of states that satisfy a closed formula.
* `complete`: the structure whose states are all words of sets of propositions, every agent
  considering every state of the same length possible.

## Implementation notes

Index variables are natural numbers, and a valuation gives every variable a natural number. The
quantifier `∃ i` ranges over the agents `0, …, |s| - 1` of the current state `s`, as do the agents
the possibility operator and the indexed atoms refer to; the source asks instead that the free
variables be valued below `|s|`, which for a closed formula changes nothing, since its variables
are then bound by quantifiers. A public announcement restricts the structure to the states that
satisfy the announced formula, with the valuation at the announcement, which is the source's
`M{ψ(μ)!}`; satisfaction is defined in the substructure on a set of states, as for the public
announcements of `CSLibExt.Logics.Epistemic.Basic`.

The source allows a structure with no states; an epistemic model has at least one world, so a
parameterized Kripke structure here has a state. A regular structure labels each letter of its
alphabet with a set of propositions; the source takes the labels of agent `i` at `s` from the
state `s_i` of length one, which presupposes that such words are states.

The satisfaction set values every index variable at `0`; for a closed formula, whose variables
are all bound, this is the source's set of states, whose valuations of free variables are empty.

Public helpers: `conv`, `iterAnnounce`, `Formula.freeVars`, the derived connectives
(`Formula.bot`, `Formula.or`, `Formula.imp`, `Formula.all`, `Formula.bigAnd`, `Formula.bigOr`,
`Formula.exList`), the `freeVars_subset_*` and `satIn_*` lemmas, `mem_conv_iff` and
`isRegular_complete`.

## References

* D. Stan and A. W. Lin, *Regular model checking approach to knowledge reasoning over
  parameterized systems*, Proceedings of the 20th International Conference on Autonomous Agents
  and Multiagent Systems (AAMAS 2021), IFAAMAS, 2021, 1254–1262; arXiv:2102.04361v3.
-/

@[expose] public section

namespace Cslib.Epistemic.Parameterized

universe u v

/-- **Parameterized Kripke structure.** Let $S$ be a type of states and $AP$ a finite type of
atomic propositions. A parameterized Kripke structure assigns to each state $s$ a size
$|s| \in \mathbb{N}$, the number of agents in $s$; it gives each agent $i < |s|$ a labelling
$L_i(s) \subseteq AP$, the propositions of agent $i$ true at $s$, and an indistinguishability
relation $s \to_i s'$, read "at $s$, agent $i$ considers $s'$ possible", which relates only
states of equal size and is reflexive: $s \to_i s$ for every $i < |s|$. It is an epistemic model
with worlds $S$, agents $\mathbb{N}$ and atoms $AP \times \mathbb{N}$, the atom $(p, i)$ true at
$s$ when $p \in L_i(s)$, and it has at least one state.

Source: introduced here, for the parameterized Kripke structures of D. Stan and A. W. Lin,
*Regular model checking approach to knowledge reasoning over parameterized systems*, AAMAS 2021,
1254–1262, Definition 3.1 (numbering of arXiv:2102.04361v3, the version read), which are defined
there with possibly no states. -/
structure ParamKripke (S : Type u) (AP : Type v) [Finite AP] extends Model S (AP × ℕ) ℕ where
  /-- The size of a state, its number of agents. -/
  size : S → ℕ
  rel_lt : ∀ {i : ℕ} {s t : S}, rel i s t → i < size s
  size_eq_of_rel : ∀ {i : ℕ} {s t : S}, rel i s t → size t = size s
  rel_refl : ∀ {i : ℕ} {s : S}, i < size s → rel i s s
  valuation_lt : ∀ {s : S} {p : AP} {i : ℕ}, valuation s (p, i) → i < size s

-- The convolution `s ⊗ V(i, |s|) ⊗ t` of two words and the one-hot vector of `i`: the word of the
-- triples `(s[k], k = i, t[k])` for `k` below both lengths.
def conv {α : Type*} : List α → ℕ → List α → List (α × Bool × α)
  | a :: s, 0, b :: t => (a, true, b) :: (s.zip t).map fun ab => (ab.1, false, ab.2)
  | a :: s, i + 1, b :: t => (a, false, b) :: conv s i t
  | _, _, _ => []

/-- **Regular Kripke structure.** A parameterized Kripke structure with states $S$ and atomic
propositions $AP$ is regular if there are a finite alphabet $\Gamma$, an injective map sending each
state $s$ to a word $w(s) \in \Gamma^*$ and a labelling $\lambda : \Gamma \to 2^{AP}$ such that the
size of $s$ is the length of $w(s)$, the propositions of agent $i$ true at $s$ are those of
$\lambda(w(s)_i)$, and the language of the convolutions
$w(s) \otimes V(i, |s|) \otimes w(t)$ over all $s \to_i t$, the words of the triples
$(w(s)_k, [k = i], w(t)_k)$ for $k < |s|$, is regular.

Source: introduced here, for the regular Kripke structures of D. Stan and A. W. Lin, *Regular
model checking approach to knowledge reasoning over parameterized systems*, AAMAS 2021,
1254–1262, Definition 3.6 (numbering of arXiv:2102.04361v3, the version read), which take there
the labels of agent $i$ at $s$ from the state $s_i$ of length one, $L_i(s) = L_0(s_i)$. -/
def ParamKripke.IsRegular {S : Type u} {AP : Type v} [Finite AP] (M : ParamKripke S AP) :
    Prop :=
  ∃ (Γ : Type) (_ : Fintype Γ) (word : S → List Γ) (label : Γ → AP → Prop),
    Function.Injective word ∧ (∀ s, M.size s = (word s).length) ∧
    (∀ s p i, M.valuation s (p, i) ↔ ∃ a, (word s)[i]? = some a ∧ label a p) ∧
    Language.IsRegular {x | ∃ i s t, M.rel i s t ∧ x = conv (word s) i (word t)}

/-- **Formulas of parameterized public announcement logic.** Let $AP$ be a type of atomic
propositions. The formulas of PPAL* are built from index variables $i, j$, natural numbers $k$ and
propositions $p \in AP$: $\top$; $\varphi \wedge \psi$; $\neg \varphi$; the quantifier
$\exists i\, \varphi$ over agents; the index constraints $i = 0$, $i \bmod k = 0$ and
$i = j + k$; the atom $p_i$ ($p$ holds for agent $i$); the possibility operator
$\langle i \rangle \varphi$ (agent $i$ considers a state satisfying $\varphi$ possible); the
public announcement $\{\varphi!\}\psi$; the announcement iterated $k$ times,
$\{\varphi!\}^k \psi$; and the announcement iterated any finite number of times,
$\{\varphi!\}^* \psi$. Index variables are natural numbers.

Source: D. Stan and A. W. Lin, *Regular model checking approach to knowledge reasoning over
parameterized systems*, AAMAS 2021, 1254–1262, Definitions 3.3 and 4.4 (numbering of
arXiv:2102.04361v3, the version read). -/
inductive Formula (AP : Type v) where
  | top : Formula AP
  | and (φ ψ : Formula AP) : Formula AP
  | not (φ : Formula AP) : Formula AP
  | ex (i : ℕ) (φ : Formula AP) : Formula AP
  | eqZero (i : ℕ) : Formula AP
  | modZero (i k : ℕ) : Formula AP
  | eqAdd (i j k : ℕ) : Formula AP
  | atom (p : AP) (i : ℕ) : Formula AP
  | poss (i : ℕ) (φ : Formula AP) : Formula AP
  | announce (φ ψ : Formula AP) : Formula AP
  | iter (k : ℕ) (φ ψ : Formula AP) : Formula AP
  | star (φ ψ : Formula AP) : Formula AP

namespace Formula

variable {AP : Type v}

/-- **Formulas of PPAL.** A formula of parameterized public announcement logic (PPAL) is a PPAL*
formula with no iterated announcement $\{\varphi!\}^k \psi$ or $\{\varphi!\}^* \psi$.

Source: D. Stan and A. W. Lin, *Regular model checking approach to knowledge reasoning over
parameterized systems*, AAMAS 2021, 1254–1262, Definition 3.3 (numbering of
arXiv:2102.04361v3, the version read). -/
def IsPPAL : Formula AP → Prop
  | top => True
  | and φ ψ => φ.IsPPAL ∧ ψ.IsPPAL
  | not φ => φ.IsPPAL
  | ex _ φ => φ.IsPPAL
  | eqZero _ => True
  | modZero _ _ => True
  | eqAdd _ _ _ => True
  | atom _ _ => True
  | poss _ φ => φ.IsPPAL
  | announce φ ψ => φ.IsPPAL ∧ ψ.IsPPAL
  | iter _ _ _ => False
  | star _ _ => False

/-- **Free index variables of a PPAL* formula.** The free index variables of a PPAL* formula are
the index variables of its index constraints $i = 0$, $i \bmod k = 0$ and $i = j + k$, of its atoms
$p_i$ and of its possibility operators $\langle i \rangle \varphi$ that no enclosing quantifier
$\exists i$ binds.

Source: as stated on the repository page `is-closed.md` in the folder `epistemic-logic/` of
`graph/roadmap/Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/`, which
credits [D. Stan and A. W. Lin, *Regular model checking approach to knowledge reasoning over
parameterized systems*][stan2021regular] (Section 3.1 (numbering of arXiv:2102.04361v3, the
version read)) (not read; unverified). -/
def freeVars : Formula AP → Finset ℕ
  | top => ∅
  | and φ ψ => φ.freeVars ∪ ψ.freeVars
  | not φ => φ.freeVars
  | ex i φ => φ.freeVars.erase i
  | eqZero i => {i}
  | modZero i _ => {i}
  | eqAdd i j _ => {i, j}
  | atom _ i => {i}
  | poss i φ => insert i φ.freeVars
  | announce φ ψ => φ.freeVars ∪ ψ.freeVars
  | iter _ φ ψ => φ.freeVars ∪ ψ.freeVars
  | star φ ψ => φ.freeVars ∪ ψ.freeVars

/-- **Closed formula.** A PPAL* formula is closed if every occurrence of an index variable in it
is bound by a quantifier $\exists i$: the index variables of its constraints, atoms and
possibility operators that no enclosing quantifier binds form the empty set.

Source: D. Stan and A. W. Lin, *Regular model checking approach to knowledge reasoning over
parameterized systems*, AAMAS 2021, 1254–1262, Section 3.1 (numbering of arXiv:2102.04361v3,
the version read). -/
def IsClosed (φ : Formula AP) : Prop := φ.freeVars = ∅

-- Derived connectives: `⊥`, `φ ∨ ψ`, `φ → ψ` and `∀ i, φ`, through `¬`, `∧` and `∃`.
def bot : Formula AP := .not .top

-- `φ ∨ ψ`.
def or (φ ψ : Formula AP) : Formula AP := .not (.and (.not φ) (.not ψ))

-- `φ → ψ`.
def imp (φ ψ : Formula AP) : Formula AP := .not (.and φ (.not ψ))

-- `∀ i, φ`.
def all (i : ℕ) (φ : Formula AP) : Formula AP := .not (.ex i (.not φ))

-- The conjunction of a list of formulas.
def bigAnd (l : List (Formula AP)) : Formula AP := l.foldr .and .top

-- The disjunction of a list of formulas.
def bigOr (l : List (Formula AP)) : Formula AP := l.foldr or bot

-- The quantifiers `∃ v₁, …, ∃ vₙ, φ` over a list of variables.
def exList (vs : List ℕ) (φ : Formula AP) : Formula AP := vs.foldr .ex φ

-- Bounds on the free variables, one connective at a time.
section FreeVars

variable {S : Finset ℕ}

@[simp] theorem freeVars_subset_top : (top : Formula AP).freeVars ⊆ S := Finset.empty_subset _

@[simp] theorem freeVars_subset_and {φ ψ : Formula AP} :
    (and φ ψ).freeVars ⊆ S ↔ φ.freeVars ⊆ S ∧ ψ.freeVars ⊆ S := Finset.union_subset_iff

@[simp] theorem freeVars_subset_not {φ : Formula AP} :
    (not φ).freeVars ⊆ S ↔ φ.freeVars ⊆ S := Iff.rfl

@[simp] theorem freeVars_subset_ex {i : ℕ} {φ : Formula AP} :
    (ex i φ).freeVars ⊆ S ↔ φ.freeVars ⊆ insert i S := Finset.subset_insert_iff.symm

@[simp] theorem freeVars_subset_eqZero {i : ℕ} : (eqZero i : Formula AP).freeVars ⊆ S ↔ i ∈ S :=
  Finset.singleton_subset_iff

@[simp] theorem freeVars_subset_eqAdd {i j k : ℕ} :
    (eqAdd i j k : Formula AP).freeVars ⊆ S ↔ i ∈ S ∧ j ∈ S := by
  simp [freeVars, Finset.insert_subset_iff]

@[simp] theorem freeVars_subset_atom {p : AP} {i : ℕ} : (atom p i).freeVars ⊆ S ↔ i ∈ S :=
  Finset.singleton_subset_iff

@[simp] theorem freeVars_subset_poss {i : ℕ} {φ : Formula AP} :
    (poss i φ).freeVars ⊆ S ↔ i ∈ S ∧ φ.freeVars ⊆ S := Finset.insert_subset_iff

@[simp] theorem freeVars_subset_announce {φ ψ : Formula AP} :
    (announce φ ψ).freeVars ⊆ S ↔ φ.freeVars ⊆ S ∧ ψ.freeVars ⊆ S := Finset.union_subset_iff

@[simp] theorem freeVars_subset_star {φ ψ : Formula AP} :
    (star φ ψ).freeVars ⊆ S ↔ φ.freeVars ⊆ S ∧ ψ.freeVars ⊆ S := Finset.union_subset_iff

@[simp] theorem freeVars_subset_bot : (bot : Formula AP).freeVars ⊆ S := Finset.empty_subset _

@[simp] theorem freeVars_subset_or {φ ψ : Formula AP} :
    (or φ ψ).freeVars ⊆ S ↔ φ.freeVars ⊆ S ∧ ψ.freeVars ⊆ S := Finset.union_subset_iff

@[simp] theorem freeVars_subset_imp {φ ψ : Formula AP} :
    (imp φ ψ).freeVars ⊆ S ↔ φ.freeVars ⊆ S ∧ ψ.freeVars ⊆ S := Finset.union_subset_iff

@[simp] theorem freeVars_subset_all {i : ℕ} {φ : Formula AP} :
    (all i φ).freeVars ⊆ S ↔ φ.freeVars ⊆ insert i S := Finset.subset_insert_iff.symm

@[simp] theorem freeVars_subset_bigAnd {l : List (Formula AP)} :
    (bigAnd l).freeVars ⊆ S ↔ ∀ φ ∈ l, φ.freeVars ⊆ S := by
  induction l with
  | nil => simp [bigAnd]
  | cons φ l ih => simp_all [bigAnd]

@[simp] theorem freeVars_subset_bigOr {l : List (Formula AP)} :
    (bigOr l).freeVars ⊆ S ↔ ∀ φ ∈ l, φ.freeVars ⊆ S := by
  induction l with
  | nil => simp [bigOr]
  | cons φ l ih => simp_all [bigOr]

theorem freeVars_subset_exList {vs : List ℕ} {φ : Formula AP} :
    (exList vs φ).freeVars ⊆ S ↔ φ.freeVars ⊆ S ∪ vs.toFinset := by
  induction vs generalizing S with
  | nil => simp [exList]
  | cons v vs ih =>
    change (ex v (exList vs φ)).freeVars ⊆ S ↔ _
    rw [freeVars_subset_ex, ih, List.toFinset_cons, Finset.union_insert, Finset.insert_union]

end FreeVars

end Formula

-- The iterated announcement `{φ!}^k ψ` at `s` in the substructure on `P`, from the satisfaction
-- of `φ` in each substructure and of `ψ` at `s`: `{φ!}^0 ψ` is `ψ`, and `{φ!}^(k+1) ψ` holds when
-- `φ` holding at `s` implies `{φ!}^k ψ` in the substructure on the states of `P` satisfying `φ`.
def iterAnnounce {S : Type u} (satφ : (S → Prop) → S → Prop) (satψ : (S → Prop) → Prop) (s : S) :
    ℕ → (S → Prop) → Prop
  | 0, P => satψ P
  | k + 1, P => satφ P s → iterAnnounce satφ satψ s k (fun t => P t ∧ satφ P t)

namespace ParamKripke

variable {S : Type u} {AP : Type v} [Finite AP]

/-- **Satisfaction of PPAL* formulas.** Let $M$ be a parameterized Kripke structure with states
$S$, let $P \subseteq S$ be the states of a substructure, $s$ a state and $\mu$ a valuation of the
index variables in $\mathbb{N}$. Satisfaction of a PPAL* formula at $s$ in the substructure on
$P$ is defined by recursion on the formula: $\top$ holds; $\varphi \wedge \psi$ when both hold;
$\neg\varphi$ when $\varphi$ does not; $\exists i\, \varphi$ when $\varphi$ holds with $i$ valued
at some $n < |s|$; $i = 0$, $i \bmod k = 0$ and $i = j + k$ when $\mu(i) = 0$,
$\mu(i) \bmod k = 0$ and $\mu(i) = \mu(j) + k$, with $n \bmod 0 = n$, so that $i \bmod 0 = 0$
holds when $\mu(i) = 0$; $p_i$ when $p \in L_{\mu(i)}(s)$;
$\langle i \rangle \varphi$ when some state $t \in P$ with $s \to_{\mu(i)} t$ satisfies
$\varphi$; $\{\varphi!\}\psi$ when, if $\varphi$ holds at $s$, then $\psi$ holds at $s$ in the
substructure on the states of $P$ that satisfy $\varphi$ with the valuation $\mu$;
$\{\varphi!\}^0 \psi$ when $\psi$ holds, and $\{\varphi!\}^{k+1}\psi$ when, if $\varphi$ holds at
$s$, then $\{\varphi!\}^k \psi$ holds in that substructure; and $\{\varphi!\}^* \psi$ when
$\{\varphi!\}^k \psi$ holds for some $k \in \mathbb{N}$.

Source: introduced here, for the satisfaction relation of D. Stan and A. W. Lin, *Regular model
checking approach to knowledge reasoning over parameterized systems*, AAMAS 2021, 1254–1262,
Definitions 3.4 and 4.4 (numbering of arXiv:2102.04361v3, the version read), which is defined
there for valuations of the free index variables below $|s|$. -/
def SatIn (M : ParamKripke S AP) : (S → Prop) → Formula AP → S → (ℕ → ℕ) → Prop
  | _, .top, _, _ => True
  | P, .and φ ψ, s, μ => SatIn M P φ s μ ∧ SatIn M P ψ s μ
  | P, .not φ, s, μ => ¬ SatIn M P φ s μ
  | P, .ex i φ, s, μ => ∃ n < M.size s, SatIn M P φ s (Function.update μ i n)
  | _, .eqZero i, _, μ => μ i = 0
  | _, .modZero i k, _, μ => μ i % k = 0
  | _, .eqAdd i j k, _, μ => μ i = μ j + k
  | _, .atom p i, s, μ => M.valuation s (p, μ i)
  | P, .poss i φ, s, μ => ∃ t, P t ∧ M.rel (μ i) s t ∧ SatIn M P φ t μ
  | P, .announce φ ψ, s, μ =>
      SatIn M P φ s μ → SatIn M (fun t => P t ∧ SatIn M P φ t μ) ψ s μ
  | P, .iter k φ ψ, s, μ =>
      iterAnnounce (fun Q t => SatIn M Q φ t μ) (fun Q => SatIn M Q ψ s μ) s k P
  | P, .star φ ψ, s, μ =>
      ∃ k, iterAnnounce (fun Q t => SatIn M Q φ t μ) (fun Q => SatIn M Q ψ s μ) s k P

/-- **Satisfaction set.** Let $M$ be a parameterized Kripke structure and $\varphi$ a PPAL*
formula. The satisfaction set $[\![\varphi]\!](M)$ is the set of states of $M$ at which $\varphi$
holds in $M$ with every index variable valued at $0$. The model-checking problem asks whether it
is nonempty.

Source: introduced here, for the satisfaction set of D. Stan and A. W. Lin, *Regular model
checking approach to knowledge reasoning over parameterized systems*, AAMAS 2021, 1254–1262,
Section 3.2 (numbering of arXiv:2102.04361v3, the version read), which consists there of the
pairs of a state and a valuation of the formula's free index variables. -/
def satSet (M : ParamKripke S AP) (φ : Formula AP) : Set S :=
  {s | M.SatIn (fun _ => True) φ s fun _ => 0}

section SatInLemmas

variable (M : ParamKripke S AP) (P : S → Prop) (s : S) (μ : ℕ → ℕ)

-- Satisfaction of the connectives, constraints, atoms and modalities, one step at a time.
@[simp] theorem satIn_top : M.SatIn P .top s μ := trivial

@[simp] theorem satIn_and (φ ψ : Formula AP) :
    M.SatIn P (.and φ ψ) s μ ↔ M.SatIn P φ s μ ∧ M.SatIn P ψ s μ := Iff.rfl

@[simp] theorem satIn_not (φ : Formula AP) : M.SatIn P (.not φ) s μ ↔ ¬ M.SatIn P φ s μ :=
  Iff.rfl

@[simp] theorem satIn_ex (i : ℕ) (φ : Formula AP) :
    M.SatIn P (.ex i φ) s μ ↔ ∃ n < M.size s, M.SatIn P φ s (Function.update μ i n) := Iff.rfl

@[simp] theorem satIn_eqZero (i : ℕ) : M.SatIn P (.eqZero i : Formula AP) s μ ↔ μ i = 0 :=
  Iff.rfl

@[simp] theorem satIn_modZero (i k : ℕ) :
    M.SatIn P (.modZero i k : Formula AP) s μ ↔ μ i % k = 0 := Iff.rfl

@[simp] theorem satIn_eqAdd (i j k : ℕ) :
    M.SatIn P (.eqAdd i j k : Formula AP) s μ ↔ μ i = μ j + k := Iff.rfl

@[simp] theorem satIn_atom (p : AP) (i : ℕ) :
    M.SatIn P (.atom p i) s μ ↔ M.valuation s (p, μ i) := Iff.rfl

@[simp] theorem satIn_poss (i : ℕ) (φ : Formula AP) :
    M.SatIn P (.poss i φ) s μ ↔ ∃ t, P t ∧ M.rel (μ i) s t ∧ M.SatIn P φ t μ := Iff.rfl

@[simp] theorem satIn_announce (φ ψ : Formula AP) :
    M.SatIn P (.announce φ ψ) s μ ↔
      (M.SatIn P φ s μ → M.SatIn (fun t => P t ∧ M.SatIn P φ t μ) ψ s μ) := Iff.rfl

@[simp] theorem satIn_star (φ ψ : Formula AP) :
    M.SatIn P (.star φ ψ) s μ ↔
      ∃ k, iterAnnounce (fun Q t => M.SatIn Q φ t μ) (fun Q => M.SatIn Q ψ s μ) s k P := Iff.rfl

@[simp] theorem satIn_bot : ¬ M.SatIn P .bot s μ := fun h => h trivial

@[simp] theorem satIn_or (φ ψ : Formula AP) :
    M.SatIn P (.or φ ψ) s μ ↔ M.SatIn P φ s μ ∨ M.SatIn P ψ s μ := by
  simp only [Formula.or, satIn_not, satIn_and]
  tauto

@[simp] theorem satIn_imp (φ ψ : Formula AP) :
    M.SatIn P (.imp φ ψ) s μ ↔ (M.SatIn P φ s μ → M.SatIn P ψ s μ) := by
  simp only [Formula.imp, satIn_not, satIn_and]
  tauto

@[simp] theorem satIn_all (i : ℕ) (φ : Formula AP) :
    M.SatIn P (.all i φ) s μ ↔ ∀ n < M.size s, M.SatIn P φ s (Function.update μ i n) := by
  simp [Formula.all]

@[simp] theorem satIn_bigAnd (l : List (Formula AP)) :
    M.SatIn P (.bigAnd l) s μ ↔ ∀ φ ∈ l, M.SatIn P φ s μ := by
  induction l with
  | nil => simp [Formula.bigAnd]
  | cons φ l ih => simp_all [Formula.bigAnd]

@[simp] theorem satIn_bigOr (l : List (Formula AP)) :
    M.SatIn P (.bigOr l) s μ ↔ ∃ φ ∈ l, M.SatIn P φ s μ := by
  induction l with
  | nil => simp [Formula.bigOr]
  | cons φ l ih => simp_all [Formula.bigOr]

-- Nested quantifiers range over the valuations that agree with `μ` off the quantified variables
-- and value those below the size of the state.
theorem satIn_exList (vs : List ℕ) (φ : Formula AP) :
    M.SatIn P (.exList vs φ) s μ ↔
      ∃ ν : ℕ → ℕ, (∀ v, v ∉ vs → ν v = μ v) ∧ (∀ v ∈ vs, ν v < M.size s) ∧
        M.SatIn P φ s ν := by
  induction vs generalizing μ with
  | nil =>
    constructor
    · intro h
      exact ⟨μ, fun _ _ => rfl, by simp, h⟩
    · rintro ⟨ν, h1, -, h3⟩
      have : ν = μ := funext fun v => h1 v (by simp)
      subst this
      exact h3
  | cons v vs ih =>
    change M.SatIn P (.ex v (.exList vs φ)) s μ ↔ _
    rw [satIn_ex]
    constructor
    · rintro ⟨n, hn, h⟩
      obtain ⟨ν, h1, h2, h3⟩ := (ih _).1 h
      refine ⟨ν, fun w hw => ?_, fun w hw => ?_, h3⟩
      · rw [List.mem_cons, not_or] at hw
        rw [h1 w hw.2, Function.update_of_ne hw.1]
      · rcases List.mem_cons.1 hw with rfl | hw
        · by_cases hv : w ∈ vs
          · exact h2 w hv
          · rw [h1 w hv, Function.update_self]
            exact hn
        · exact h2 w hw
    · rintro ⟨ν, h1, h2, h3⟩
      refine ⟨ν v, h2 v List.mem_cons_self, (ih _).2 ⟨ν, fun w hw => ?_,
        fun w hw => h2 w (List.mem_cons_of_mem _ hw), h3⟩⟩
      by_cases hwv : w = v
      · subst hwv
        rw [Function.update_self]
      · rw [Function.update_of_ne hwv, h1 w (by simp [hwv, hw])]

end SatInLemmas

end ParamKripke

/-! ### The complete structure -/

section Complete

variable (AP : Type) [Fintype AP]

/-- **The complete structure on sets of propositions.** Let $AP$ be a finite type of atomic
propositions. The complete structure has as states all words over the alphabet $2^{AP}$, a state
$s$ of length $n$ having the $n$ agents $0, \dots, n - 1$, agent $i$ having the propositions of the
letter $s_i$; every agent $i < |s|$ considers possible at $s$ every state of the same length.

Source: introduced here, for the structure of D. Stan and A. W. Lin, *Regular model checking
approach to knowledge reasoning over parameterized systems*, AAMAS 2021, 1254–1262, proof of
Theorem 4.5 (numbering of arXiv:2102.04361v3, the version read), which is stated there for the
three propositions $p$, $c^{(1)}$ and $c^{(2)}$. -/
def complete : ParamKripke (List (Finset AP)) AP where
  rel i s t := i < s.length ∧ t.length = s.length
  valuation s pi := ∃ a, s[pi.2]? = some a ∧ pi.1 ∈ a
  nonempty_world := ⟨[]⟩
  size s := s.length
  rel_lt h := h.1
  size_eq_of_rel h := h.2
  rel_refl h := ⟨h, rfl⟩
  valuation_lt := by
    rintro s p i ⟨a, ha, -⟩
    exact (List.getElem?_eq_some_iff.1 ha).1

end Complete

/-! ### Regularity of the complete structure -/

section Regular

variable {α : Type*}

-- A word over triples is the convolution of two words of equal length and the one-hot vector of
-- a position below their length exactly when its middle letters have exactly one `true`.
theorem mem_conv_iff (x : List (α × Bool × α)) :
    (∃ i s t, i < s.length ∧ t.length = s.length ∧ x = conv s i t) ↔
      (x.filter fun a => a.2.1).length = 1 := by
  constructor
  · rintro ⟨i, s, t, hi, hts, rfl⟩
    induction s generalizing i t with
    | nil => simp at hi
    | cons a s ih =>
      cases t with
      | nil => simp at hts
      | cons b t =>
        cases i with
        | zero => simp [conv, List.filter_map, Function.comp_def]
        | succ i =>
          simp only [conv, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
          exact ih i t (by simpa using hi) (by simpa using hts)
  · induction x with
    | nil => simp
    | cons a x ih =>
      obtain ⟨a1, a2, a3⟩ := a
      cases a2 with
      | true =>
        intro h
        simp only [List.filter_cons, ↓reduceIte, List.length_cons, Nat.add_eq_right,
          List.length_eq_zero_iff, List.filter_eq_nil_iff, Bool.not_eq_true] at h
        refine ⟨0, a1 :: x.map (·.1), a3 :: x.map (·.2.2), by simp, by simp, ?_⟩
        simp only [conv, List.cons.injEq, true_and, List.zip_map', List.map_map]
        conv_lhs => rw [← List.map_id x]
        refine List.map_congr_left fun c hc => ?_
        obtain ⟨c1, c2, c3⟩ := c
        have := h _ hc
        simp_all
      | false =>
        intro h
        simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨i, s, t, hi, hts, rfl⟩ := ih h
        exact ⟨i + 1, a1 :: s, a3 :: t, by simpa using hi, by simpa using hts, rfl⟩

-- The DFA counting, up to two, the letters with a `true` middle component.
private def countTrue (α : Type*) : DFA (α × Bool × α) (Fin 3) where
  step q a := if a.2.1 then (if q = 0 then 1 else 2) else q
  start := 0
  accept := {1}

-- The DFA reads the number of `true` middle letters, capped at `2`.
private theorem evalFrom_countTrue (q : Fin 3) (x : List (α × Bool × α)) :
    ((countTrue α).evalFrom q x : ℕ) = min 2 (q + (x.filter fun a => a.2.1).length) := by
  induction x generalizing q with
  | nil => simp [DFA.evalFrom_nil]; omega
  | cons a x ih =>
    rw [DFA.evalFrom_cons, ih]
    by_cases ha : a.2.1 <;> fin_cases q <;> simp [countTrue, ha] <;> omega

-- The complete structure is regular.
theorem isRegular_complete (AP : Type) [Fintype AP] :
    (complete AP).IsRegular := by
  refine ⟨Finset AP, inferInstance, id, fun a p => p ∈ a, Function.injective_id,
    fun _ => rfl, fun _ _ _ => Iff.rfl, ⟨Fin 3, inferInstance, countTrue _, ?_⟩⟩
  ext x
  have h := evalFrom_countTrue (α := Finset AP) 0 x
  simp only [Fin.val_zero, zero_add] at h
  change (countTrue _).evalFrom 0 x ∈ ({1} : Set (Fin 3)) ↔
    ∃ i s t, (i < s.length ∧ t.length = s.length) ∧ x = conv s i t
  have key : min 2 (x.filter fun a => a.2.1).length = 1 ↔
      (x.filter fun a => a.2.1).length = 1 := by
    generalize (x.filter fun a => a.2.1).length = n
    constructor <;> intro h <;> omega
  rw [Set.mem_singleton_iff, Fin.ext_iff, h, Fin.val_one, key, ← mem_conv_iff]
  constructor
  · rintro ⟨i, s, t, hi, hts, rfl⟩
    exact ⟨i, s, t, ⟨hi, hts⟩, rfl⟩
  · rintro ⟨i, s, t, ⟨hi, hts⟩, rfl⟩
    exact ⟨i, s, t, hi, hts, rfl⟩

end Regular

end Cslib.Epistemic.Parameterized
