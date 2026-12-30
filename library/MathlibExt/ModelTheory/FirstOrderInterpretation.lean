/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.ModelTheory.Bundled
public import Mathlib.ModelTheory.Complexity
public import MathlibExt.ModelTheory.RelationalLanguage
import Mathlib.Basic.Finite.Sum

/-!
# First-order interpretations with components

A first-order interpretation transforms the structures of one class into structures of another
by first-order formulas: each output element is a tuple of input elements, and finitely many
components allow tuples of different lengths in one output. This file defines notions of
Sections 3, 5 and 6.1 of Bojańczyk and Klin: vocabularies, classes of structures, first-order
interpretations with components, and the quantifier-free, non-copying, surjective and
equivalent ones.

## Main definitions

* `FirstOrder.Vocabulary`: a finite set of relation names with arities, and
  `FirstOrder.Vocabulary.toLanguage`, the relational first-order language it names.
* `FirstOrder.StructureClass`: a class of structures over a vocabulary, with nonempty universes,
  closed under isomorphism.
* `FirstOrder.Interpretation`: the components, dimensions and formulas of a first-order
  interpretation, and `FirstOrder.Interpretation.Output`, the universe of the structure they
  define from an input structure.
* `FirstOrder.Interpretation.Describes` and `FirstOrder.StructureClass.IsFirstOrderInterpretation`:
  a function between classes of structures is a first-order interpretation when such formulas
  give, up to isomorphism, its value at every input.
* `FirstOrder.Interpretation.IsQuantifierFree`, `FirstOrder.Interpretation.IsNonCopying`,
  `FirstOrder.StructureClass.IsSurjectiveUpToIso` and `FirstOrder.StructureClass.Equivalent`.

## Implementation notes

* A vocabulary is a finite type of relation names with an arity map. Everything about
  structures, formulas and isomorphisms is Mathlib's, for the language `Vocabulary.toLanguage`,
  which is relational with finitely many symbols. Structures are Mathlib's bundled structures,
  and a class of structures is a set of them whose universes are types of one fixed universe;
  the nonempty universes of the source's structures are a condition on the members of a class.
* The source describes `f(A)` as the structure with universe
  `∐ i ∈ I, {ā ∈ A^(k i) | A ⊨ φ i ā}` and relations given by the formulas. Here `f(A)` is
  required to be isomorphic to that structure (`Interpretation.Output` with its structure). Read
  literally, as an equality of universes, the identity map of a class would not be a first-order
  interpretation, since the elements of a structure of the class need not be pairs `(i, ā)`; the
  source states that it is (Remark 3.4), defines equivalence of interpretations there as
  isomorphism of their outputs, and treats functions on the natural numbers, represented by the
  structures of the type `M1`, up to isomorphism (Example 4, Proposition 3.5).
* A function into a class takes values with nonempty universes, so formulas describe a function
  into a class only if their output universe is nonempty at every input.
* The universe formula of a component `i` has the free variables `Fin (k i)`. The formula for a
  relation of arity `n` on components `c 0, …, c (n - 1)` has the free variables
  `Fin (∑ j, k (c j))`, evaluated at the concatenated tuple through `finSigmaFinEquiv`, which
  places the entries of the `j`-th tuple after those of the tuples before it.

## References

* [M. Bojańczyk and B. Klin, *Polyregular functions on unordered trees of bounded
  height*][bojanczyk2023polyregular]
-/

@[expose] public section

namespace FirstOrder

open Language CategoryTheory

universe w w'

/-- **Vocabulary.** A vocabulary is a finite set of relation names, each with an arity in
$\{0, 1, 2, \dots\}$.

Source: [M. Bojańczyk and B. Klin, *Polyregular functions on unordered trees of bounded height*
(Section 3, the paragraph before Definition 3.1)][bojanczyk2023polyregular]. -/
structure Vocabulary where
  /-- The relation names of a vocabulary. -/
  Name : Type
  /-- A vocabulary has finitely many relation names. -/
  [finite : Finite Name]
  /-- The arity of each relation name of a vocabulary, a natural number. -/
  arity : Name → ℕ

namespace Vocabulary

attribute [instance] Vocabulary.finite

/-- **First-order language of a vocabulary.** Let $V$ be a vocabulary. Its first-order language
has, for every $n \in \{0, 1, 2, \dots\}$, the relation names of $V$ of arity $n$ as its
$n$-ary relation symbols, and it has no function symbols.

Source: introduced here, for the vocabularies of [M. Bojańczyk and B. Klin, *Polyregular functions
on unordered trees of bounded height* (Section 3, the paragraph before
Definition 3.1)][bojanczyk2023polyregular]. -/
abbrev toLanguage (V : Vocabulary) : Language := Language.ofArity V.arity

/-- The first-order language of a vocabulary $V$ is relational: it has no function symbols. -/
instance instIsRelationalToLanguage (V : Vocabulary) : V.toLanguage.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- The first-order language of a vocabulary $V$ has finitely many symbols: its relation symbols
are the finitely many relation names of $V$, and it has no function symbols. -/
instance instFiniteSymbolsToLanguage (V : Vocabulary) : Finite V.toLanguage.Symbols := by
  have : Finite (Σ n, V.toLanguage.Relations n) := by
    refine Finite.of_injective (fun p : Σ n, V.toLanguage.Relations n => p.2.1) ?_
    rintro ⟨n, R, rfl⟩ ⟨n', R', rfl⟩ h
    cases h
    rfl
  have : IsEmpty (Σ n, V.toLanguage.Functions n) := ⟨fun p => isEmptyElim p.2⟩
  infer_instance

end Vocabulary

/-- **Class of structures.** Let $V$ be a vocabulary. A structure over $V$ consists of a nonempty
set $M$, its universe, and for each relation name $R$ of $V$, of arity $n$, a relation
$R^M \subseteq M^n$. A class of structures over $V$ is a class $\mathcal K$ of structures over $V$
that is closed under isomorphism: every structure over $V$ that is isomorphic to a structure of
$\mathcal K$ belongs to $\mathcal K$.

Source: [M. Bojańczyk and B. Klin, *Polyregular functions on unordered trees of bounded height*
(Section 3, the paragraph before Definition 3.1)][bojanczyk2023polyregular]. -/
structure StructureClass (V : Vocabulary) where
  /-- The structures over the vocabulary that belong to a class of structures. -/
  carrier : Set (Bundled.{w} V.toLanguage.Structure)
  /-- Every structure of a class of structures has a nonempty universe. -/
  nonempty : ∀ M ∈ carrier, Nonempty M
  /-- A structure over the vocabulary that is isomorphic to a structure of a class of structures
  belongs to that class. -/
  mem_of_equiv : ∀ M N : Bundled.{w} V.toLanguage.Structure, M ∈ carrier →
    Nonempty (M ≃[V.toLanguage] N) → N ∈ carrier

namespace StructureClass

variable {V : Vocabulary}

/-- A class of structures over a vocabulary $V$ is identified with the set of structures over $V$
that belong to it, which gives membership of a structure in the class. -/
instance instSetLike : SetLike (StructureClass.{w} V) (Bundled.{w} V.toLanguage.Structure) where
  coe K := K.carrier
  coe_injective K K' h := by
    cases K
    cases K'
    congr

end StructureClass

/-- **Formulas of a first-order interpretation with components.** Let $V$ and $W$ be
vocabularies. The formulas of a first-order interpretation from $V$ to $W$ consist of a finite set
$I$ of components, a dimension $k_i \in \{0, 1, 2, \dots\}$ for each component $i \in I$, a
first-order formula $\varphi_i$ over $V$ with free variables among $x_0, \dots, x_{k_i - 1}$ for
each component $i$, and, for each relation name $R$ of $W$, of arity $n$, and each tuple
$(i_1, \dots, i_n)$ of components, a first-order formula $\varphi_{R, i_1, \dots, i_n}$ over $V$
with free variables among $x_0, \dots, x_{m - 1}$, where $m = k_{i_1} + \dots + k_{i_n}$.

Source: [M. Bojańczyk and B. Klin, *Polyregular functions on unordered trees of bounded height*
(Section 3, Definition 3.1)][bojanczyk2023polyregular]. -/
structure Interpretation (V W : Vocabulary) where
  /-- The set of components of a first-order interpretation. -/
  Component : Type
  /-- A first-order interpretation has finitely many components. -/
  [finite : Finite Component]
  /-- The dimension of each component of a first-order interpretation, a natural number. -/
  dim : Component → ℕ
  /-- For each component $i$ of a first-order interpretation, its universe formula: a first-order
  formula over the input vocabulary with free variables among $x_0, \dots, x_{k_i - 1}$, where
  $k_i$ is the dimension of $i$. -/
  univFormula : ∀ i, V.toLanguage.Formula (Fin (dim i))
  /-- For each relation name $R$ of the output vocabulary, of arity $n$, and each tuple
  $(i_1, \dots, i_n)$ of components of a first-order interpretation, the formula that defines $R$
  on these components: a first-order formula over the input vocabulary with free variables among
  $x_0, \dots, x_{m - 1}$, where $m = k_{i_1} + \dots + k_{i_n}$ is the sum of the dimensions
  $k_{i_1}, \dots, k_{i_n}$ of $i_1, \dots, i_n$. -/
  relFormula : ∀ {n} (_R : W.toLanguage.Relations n) (c : Fin n → Component),
    V.toLanguage.Formula (Fin (∑ j, dim (c j)))

namespace Interpretation

attribute [instance] Interpretation.finite

variable {V W : Vocabulary}

/-- **Output universe of a first-order interpretation.** Let $V$ and $W$ be vocabularies, and take
the formulas of a first-order interpretation from $V$ to $W$: a finite set $I$ of components,
dimensions $k_i$ and universe formulas $\varphi_i$ for $i \in I$, and relation formulas. For a
set $A$ with a relation on $A$ of the right arity for each relation name of $V$ (a structure over
$V$, except that $A$ may here be empty), the output universe is the disjoint union

$$\coprod_{i \in I} \{\bar a \in A^{k_i} : A \models \varphi_i(\bar a)\},$$

whose elements are the pairs $(i, \bar a)$ of a component $i$ and a $k_i$-tuple $\bar a$ of
elements of $A$ that satisfies $\varphi_i$ in $A$. A component of dimension $0$ contributes the
empty tuple exactly when its formula $\varphi_i$, a sentence, holds in $A$.

Source: [M. Bojańczyk and B. Klin, *Polyregular functions on unordered trees of bounded height*
(Section 3, Definition 3.1; Section 4, Example 5)][bojanczyk2023polyregular]. -/
def Output (D : Interpretation V W) (M : Type w) [V.toLanguage.Structure M] : Type w :=
  Σ i : D.Component, {a : Fin (D.dim i) → M // (D.univFormula i).Realize a}

/-- **Concatenated tuple of output elements.** Let $V$ and $W$ be vocabularies, take the formulas
of a first-order interpretation from $V$ to $W$, with components $i$ of dimensions $k_i$, and let
$A$ be a set with a relation on $A$ of the right arity for each relation name of $V$. For elements
$(i_1, \bar a_1), \dots, (i_n, \bar a_n)$ of the output universe at $A$, their concatenated tuple
$\bar a_1 \cdots \bar a_n$ is the tuple of $k_{i_1} + \dots + k_{i_n}$ elements of $A$ whose entry
at position $k_{i_1} + \dots + k_{i_{j - 1}} + t$, for $1 \le j \le n$ and $0 \le t < k_{i_j}$,
is the entry of $\bar a_j$ at position $t$, positions being counted from $0$.

Source: [M. Bojańczyk and B. Klin, *Polyregular functions on unordered trees of bounded height*
(Section 3, Definition 3.1)][bojanczyk2023polyregular]. -/
def concat (D : Interpretation V W) {M : Type w} [V.toLanguage.Structure M] {n : ℕ}
    (x : Fin n → D.Output M) : Fin (∑ j, D.dim (x j).1) → M :=
  Sigma.uncurry (fun j => (x j).2.1) ∘ finSigmaFinEquiv.symm

/-- **Entries of the concatenated tuple.** Let $V$ and $W$ be vocabularies, take the formulas of a
first-order interpretation from $V$ to $W$, with components $i$ of dimensions $k_i$, and let $A$ be
a set with a relation on $A$ of the right arity for each relation name of $V$. For elements
$(i_1, \bar a_1), \dots, (i_n, \bar a_n)$ of the output universe at $A$, $1 \le j \le n$ and
$0 \le t < k_{i_j}$, the entry of the concatenated tuple $\bar a_1 \cdots \bar a_n$ at position
$k_{i_1} + \dots + k_{i_{j - 1}} + t$ is the entry of $\bar a_j$ at position $t$, positions being
counted from $0$.

Source: derived here. -/
@[simp]
private theorem concat_finSigmaFinEquiv (D : Interpretation V W) {M : Type w}
    [V.toLanguage.Structure M] {n : ℕ} (x : Fin n → D.Output M) (j : Fin n)
    (t : Fin (D.dim (x j).1)) :
    D.concat x (finSigmaFinEquiv ⟨j, t⟩) = (x j).2.1 t := by
  rw [concat, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

/-- The output universe of a first-order interpretation at a structure $A$ carries the structure
over the output vocabulary in which a relation name $R$, of arity $n$, holds of the elements
$(i_1, \bar a_1), \dots, (i_n, \bar a_n)$ exactly when $A$ satisfies the formula of $R$ for the
components $i_1, \dots, i_n$ at the concatenated tuple $\bar a_1 \cdots \bar a_n$. -/
instance instStructureOutput (D : Interpretation V W) (M : Type w) [V.toLanguage.Structure M] :
    W.toLanguage.Structure (D.Output M) where
  funMap := fun f => isEmptyElim f
  RelMap := fun R x => (D.relFormula R fun j => (x j).1).Realize (D.concat x)

/-- **Relations of the output structure, unfolded.** Let $V$ and $W$ be vocabularies, take the
formulas of a first-order interpretation from $V$ to $W$, and let $A$ be a set with a relation on
$A$ of the right arity for each relation name of $V$. In the structure over $W$ on the output
universe at $A$, a relation name $R$ of $W$, of arity $n$, holds of elements
$(i_1, \bar a_1), \dots, (i_n, \bar a_n)$ exactly when $A$ satisfies the formula of $R$ for the
components $i_1, \dots, i_n$ at the concatenated tuple $\bar a_1 \cdots \bar a_n$.

Source: derived here. -/
private theorem relMap_output_iff (D : Interpretation V W) {M : Type w} [V.toLanguage.Structure M]
    {n : ℕ} (R : W.toLanguage.Relations n) (x : Fin n → D.Output M) :
    Structure.RelMap R x ↔ (D.relFormula R fun j => (x j).1).Realize (D.concat x) :=
  Iff.rfl

/-- **Formulas describing a function between classes of structures.** Let $\Sigma$ and $\Gamma$ be
classes of structures over vocabularies $V$ and $W$, and take the formulas of a first-order
interpretation from $V$ to $W$: a finite set $I$ of components with dimensions $k_i$, universe
formulas $\varphi_i$ for $i \in I$, and relation formulas $\varphi_{R, i_1, \dots, i_n}$. They
describe a function $f \colon \Sigma \to \Gamma$ when for every $A \in \Sigma$ the structure
$f(A)$ is isomorphic to the structure over $W$ whose universe is the disjoint union
$\coprod_{i \in I} \{\bar a \in A^{k_i} : A \models \varphi_i(\bar a)\}$ of the pairs
$(i, \bar a)$, and in which $R((i_1, \bar a_1), \dots, (i_n, \bar a_n))$ holds exactly when
$A \models \varphi_{R, i_1, \dots, i_n}(\bar a_1 \cdots \bar a_n)$, where
$\bar a_1 \cdots \bar a_n$ is the concatenated tuple.

Source: [M. Bojańczyk and B. Klin, *Polyregular functions on unordered trees of bounded height*
(Section 3, Definition 3.1 and Remark 3.4)][bojanczyk2023polyregular]. -/
def Describes (D : Interpretation V W) {S : StructureClass.{w} V} {T : StructureClass.{w'} W}
    (f : S → T) : Prop :=
  ∀ A : S, Nonempty (D.Output A.1 ≃[W.toLanguage] (f A).1)

/-- **Quantifier-free first-order interpretation.** Let $V$ and $W$ be vocabularies. The formulas
of a first-order interpretation from $V$ to $W$, its universe formulas $\varphi_i$ for the
components $i$ and its relation formulas $\varphi_{R, i_1, \dots, i_n}$ for the relation names $R$
of $W$ and the tuples of components $i_1, \dots, i_n$, form a quantifier-free interpretation when
all of these formulas are quantifier-free, that is, contain no quantifier.

Source: [M. Bojańczyk and B. Klin, *Polyregular functions on unordered trees of bounded height*
(Section 5, the paragraph before Theorem 5.1)][bojanczyk2023polyregular]. -/
def IsQuantifierFree (D : Interpretation V W) : Prop :=
  (∀ i, (D.univFormula i).IsQF) ∧
    ∀ {n} (R : W.toLanguage.Relations n) (c : Fin n → D.Component), (D.relFormula R c).IsQF

/-- **Non-copying first-order interpretation.** Let $V$ and $W$ be vocabularies. The formulas of a
first-order interpretation from $V$ to $W$ form a non-copying interpretation when there is exactly
one component and that component has dimension $1$.

Source: [M. Bojańczyk and B. Klin, *Polyregular functions on unordered trees of bounded height*
(Section 6.1, second paragraph)][bojanczyk2023polyregular]. -/
def IsNonCopying (D : Interpretation V W) : Prop :=
  ∃ i : D.Component, (∀ j, j = i) ∧ D.dim i = 1

end Interpretation

namespace StructureClass

variable {V W : Vocabulary} {S : StructureClass.{w} V} {T : StructureClass.{w'} W}

/-- **First-order interpretation with components.** Let $\Sigma$ and $\Gamma$ be classes of
structures over vocabularies $V$ and $W$. A function $f \colon \Sigma \to \Gamma$ is a first-order
interpretation if there are a finite set $I$ of components, each component $i \in I$ with a
dimension $k_i \in \{0, 1, 2, \dots\}$, and first-order formulas over $V$ as follows, such that for
every input structure $A \in \Sigma$ the output structure $f(A)$ is isomorphic to the structure
over $W$ that they describe.

- For each component $i$ there is a formula $\varphi_i$ with free variables among
  $x_0, \dots, x_{k_i - 1}$. The universe of the described structure is the disjoint union
  $\coprod_{i \in I} \{\bar a \in A^{k_i} : A \models \varphi_i(\bar a)\}$, whose elements are
  the pairs $(i, \bar a)$. A component of dimension $0$ contributes the empty tuple exactly when
  its formula $\varphi_i$, a sentence, holds in $A$.
- For each relation name $R$ of $W$, of arity $n$, and each tuple of components
  $i_1, \dots, i_n \in I$ there is a formula $\varphi$ with free variables among
  $x_0, \dots, x_{m - 1}$, where $m = k_{i_1} + \dots + k_{i_n}$. In the described structure
  $R((i_1, \bar a_1), \dots, (i_n, \bar a_n))$ holds exactly when
  $A \models \varphi(\bar a_1 \cdots \bar a_n)$, where $\bar a_1 \cdots \bar a_n$ is the
  concatenated tuple.

No quotient of the universe is taken.

Source: [M. Bojańczyk and B. Klin, *Polyregular functions on unordered trees of bounded height*
(Section 3, Definition 3.1, Remarks 3.2 and 3.4; Section 4,
Example 5)][bojanczyk2023polyregular]. -/
def IsFirstOrderInterpretation (f : S → T) : Prop :=
  ∃ D : Interpretation V W, D.Describes f

/-- **Surjective function between classes of structures.** Let $\Sigma$ and $\Gamma$ be classes of
structures over vocabularies $V$ and $W$. A function $f \colon \Sigma \to \Gamma$ is surjective
when every structure $B \in \Gamma$ is isomorphic to $f(A)$ for some $A \in \Sigma$.

Source: [M. Bojańczyk and B. Klin, *Polyregular functions on unordered trees of bounded height*
(Section 6.1, second paragraph, and footnote 3)][bojanczyk2023polyregular]. -/
def IsSurjectiveUpToIso (f : S → T) : Prop :=
  ∀ B : T, ∃ A : S, Nonempty ((f A).1 ≃[W.toLanguage] B.1)

/-- **Equivalent functions between classes of structures.** Let $\Sigma$ and $\Gamma$ be classes
of structures over vocabularies $V$ and $W$. Two functions $f, g \colon \Sigma \to \Gamma$ are
equivalent when $f(A)$ and $g(A)$ are isomorphic for every $A \in \Sigma$.

Source: [M. Bojańczyk and B. Klin, *Polyregular functions on unordered trees of bounded height*
(Section 3, Remark 3.4)][bojanczyk2023polyregular]. -/
def Equivalent (f g : S → T) : Prop :=
  ∀ A : S, Nonempty ((f A).1 ≃[W.toLanguage] (g A).1)

end StructureClass

namespace Interpretation

variable {V W : Vocabulary} {S : StructureClass.{w} V} {T : StructureClass.{w'} W}

/-- **Formulas describing a function have nonempty output universes.** Let $\Sigma$ and $\Gamma$ be
classes of structures over vocabularies $V$ and $W$, and suppose that the formulas of a first-order
interpretation from $V$ to $W$ describe a function $f \colon \Sigma \to \Gamma$: for every
$A \in \Sigma$, the structure $f(A)$ is isomorphic to the structure that the formulas define on
their output universe at $A$. Then that output universe is nonempty for every $A \in \Sigma$, as
the universe of $f(A)$ is.

Source: derived here. -/
private theorem Describes.nonempty_output {D : Interpretation V W} {f : S → T} (h : D.Describes f)
    (A : S) : Nonempty (D.Output A.1) :=
  (T.nonempty _ (f A).2).map (h A).some.symm

/-- **Formulas describing a function describe the equivalent functions.** Let $\Sigma$ and
$\Gamma$ be classes of structures over vocabularies $V$ and $W$, and let
$f, g \colon \Sigma \to \Gamma$ be equivalent functions: $f(A)$ and $g(A)$ are isomorphic for
every $A \in \Sigma$. If the formulas of a first-order interpretation from $V$ to $W$ describe
$f$, that is, $f(A)$ is isomorphic to the structure that they define on their output universe at
$A$ for every $A \in \Sigma$, then they describe $g$.

Source: derived here. -/
private theorem Describes.of_equivalent {D : Interpretation V W} {f g : S → T} (h : D.Describes f)
    (hfg : StructureClass.Equivalent f g) : D.Describes g :=
  fun A => ⟨(hfg A).some.comp (h A).some⟩

/-- **The output structures of first-order formulas form a first-order interpretation.** Let
$\Sigma$ and $\Gamma$ be classes of structures over vocabularies $V$ and $W$, and take the formulas
of a first-order interpretation from $V$ to $W$ such that, for every $A \in \Sigma$, the structure
over $W$ that they define on their output universe at $A$ belongs to $\Gamma$. Then the function
from $\Sigma$ to $\Gamma$ that sends each $A$ to this structure is a first-order interpretation.

Source: derived here. -/
private theorem isFirstOrderInterpretation_output {S : StructureClass.{w} V}
    {T : StructureClass.{w} W} (D : Interpretation V W)
    (h : ∀ A : S, (Bundled.of (D.Output A.1) : Bundled.{w} W.toLanguage.Structure) ∈ T) :
    StructureClass.IsFirstOrderInterpretation
      (fun A : S => (⟨Bundled.of (D.Output A.1), h A⟩ : T)) :=
  ⟨D, fun A => ⟨Language.Equiv.refl W.toLanguage (D.Output A.1)⟩⟩

end Interpretation

namespace StructureClass

variable {V W : Vocabulary} {S : StructureClass.{w} V} {T : StructureClass.{w'} W}

/-- **Equivalence of functions between classes of structures is reflexive.** Let $\Sigma$ and
$\Gamma$ be classes of structures. Every function $f \colon \Sigma \to \Gamma$ is equivalent to
itself: $f(A)$ is isomorphic to $f(A)$ for every $A \in \Sigma$.

Source: derived here. -/
private theorem Equivalent.refl (f : S → T) : Equivalent f f :=
  fun A => ⟨Language.Equiv.refl W.toLanguage (f A).1⟩

/-- **Equivalence of functions between classes of structures is symmetric.** Let $\Sigma$ and
$\Gamma$ be classes of structures. If functions $f, g \colon \Sigma \to \Gamma$ are equivalent,
that is, $f(A)$ and $g(A)$ are isomorphic for every $A \in \Sigma$, then $g$ and $f$ are
equivalent.

Source: derived here. -/
private theorem Equivalent.symm {f g : S → T} (h : Equivalent f g) : Equivalent g f :=
  fun A => ⟨(h A).some.symm⟩

/-- **Equivalence of functions between classes of structures is transitive.** Let $\Sigma$ and
$\Gamma$ be classes of structures, and call two functions from $\Sigma$ to $\Gamma$ equivalent
when their values at every $A \in \Sigma$ are isomorphic. If functions
$f, g, h \colon \Sigma \to \Gamma$ are such that $f$ and $g$ are equivalent and $g$ and $h$ are
equivalent, then $f$ and $h$ are equivalent.

Source: derived here. -/
private theorem Equivalent.trans {f g h : S → T} (hfg : Equivalent f g) (hgh : Equivalent g h) :
    Equivalent f h :=
  fun A => ⟨(hgh A).some.comp (hfg A).some⟩

/-- **Functions equivalent to a first-order interpretation are first-order interpretations.** Let
$\Sigma$ and $\Gamma$ be classes of structures over vocabularies $V$ and $W$, and let
$f, g \colon \Sigma \to \Gamma$ be equivalent functions: $f(A)$ and $g(A)$ are isomorphic for
every $A \in \Sigma$. If $f$ is a first-order interpretation, given up to isomorphism at every
input by the formulas of a first-order interpretation from $V$ to $W$, then so is $g$.

Source: derived here. -/
private theorem IsFirstOrderInterpretation.of_equivalent {f g : S → T}
    (hf : IsFirstOrderInterpretation f) (hfg : Equivalent f g) : IsFirstOrderInterpretation g :=
  hf.imp fun _ h => h.of_equivalent hfg

end StructureClass

end FirstOrder

end
