/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Order.Zorn
public import MathlibExt.Logic.TreeIterationEqualLevel

/-!
# Logic fragments and theories of tree iterations with the equal-level relation

This module refines the full syntax `ChainFormula` of `MathlibExt.Logic.TreeIterationEqualLevel`
into the individual tree-iteration signatures and logic fragments of Spelten, Thomas, and Winter:

* `LogicFragment` and `InFragment`: select whether the clone predicate $C$ (`strong`), the
  equal-level relation $E$ (`sync`), chain set quantifiers (`chain`), sibling $\mathcal{L}$-formulas
  (`siblings`), and MSO quantification over subsets of a single tree level (`levels`) are
  permitted.
* `FragmentTheory`, `ChainTheory`, `SiblingChainTheory`, `LevelMSOChainTheory`, and
  `FirstOrderSiblingTheory`: the sets of true sentences of a tree iteration in pure chain logic,
  chain logic with $\mathcal{L}$ on siblings, chain logic with MSO on tree levels, and first-order
  logic with $\mathcal{L}$ on siblings.
* `isChainSet_iff_isChain`: equivalence between subsets of maximal prefix chains (`IsChainSet`)
  and sets linearly ordered by the prefix relation (`IsChain List.IsPrefix`).
* `exists_weak_equiv_of_namesElements`: when every element of the alphabet is named by a unary
  singleton predicate of the finite signature, every formula in a fragment $F$ is semantically
  equivalent to a formula in the corresponding weak-iteration fragment without the clone predicate.

## References

* [A. Spelten, W. Thomas and S. Winter, *Trees over Infinite Structures and Path Logics with
  Synchronization*][spelten2011trees]
-/

@[expose] public section

namespace MathlibExt.Logic.TreeIteration

open _root_.TreeIteration
open MathlibExt.Logic.TreeIterationEqualLevelWanted

universe u

/-- Switches selecting a tree-iteration signature and logic fragment inside `ChainFormula`:
whether the clone predicate $C$ (`strong`), the equal-level relation $E$ (`sync`), chain
quantifiers (`chain`), sibling $\mathcal{L}$-formulas (`siblings`), and monadic second-order
quantification over single tree levels (`levels`) are allowed.

Source: [A. Spelten, W. Thomas and S. Winter, *Trees over Infinite Structures and Path Logics with
Synchronization* (§1, pp. 20–22; §2, pp. 22–23; §5, pp. 30–32)][spelten2011trees]. -/
structure LogicFragment where
  /-- Whether the clone predicate $C$ of the strong tree iteration is permitted. -/
  strong : Bool
  /-- Whether the equal-level relation $E$ is permitted. -/
  sync : Bool
  /-- Whether monadic second-order quantification over chains is permitted. -/
  chain : Bool
  /-- Whether sibling formulas in the alphabet logic $\mathcal{L}$ are permitted. -/
  siblings : Bool
  /-- Whether monadic second-order quantification over subsets of a single tree level is
  permitted. -/
  levels : Bool

/-- Componentwise inclusion of logic fragments: $F_1 \le F_2$ holds when every signature symbol
and quantifier permitted by $F_1$ is also permitted by $F_2$. -/
instance instLELogicFragment : LE LogicFragment where
  le F₁ F₂ :=
    (F₁.strong = true → F₂.strong = true) ∧
    (F₁.sync = true → F₂.sync = true) ∧
    (F₁.chain = true → F₂.chain = true) ∧
    (F₁.siblings = true → F₂.siblings = true) ∧
    (F₁.levels = true → F₂.levels = true)

/-- Pure chain logic over a tree iteration: weak or strong according to `strong`, without or with
the equal-level relation according to `sync`, with set quantifiers restricted to chains and
neither sibling $\mathcal{L}$-formulas nor MSO on tree levels.

Source: [A. Spelten, W. Thomas and S. Winter, *Trees over Infinite Structures and Path Logics with
Synchronization* (§1, p. 20; §2, p. 23)][spelten2011trees]. -/
def LogicFragment.chainLogic (strong sync : Bool) : LogicFragment :=
  ⟨strong, sync, true, false, false⟩

/-- Chain logic with $\mathcal{L}$ on siblings over a tree iteration (weak or strong according to
`strong`, without or with the equal-level relation according to `sync`), without MSO on whole
tree levels. For `strong = false` and `sync = true`, this is the logic of $\mathcal{M}^\#_E$ with
$\mathcal{L}$ on siblings.

Source: [A. Spelten, W. Thomas and S. Winter, *Trees over Infinite Structures and Path Logics with
Synchronization* (§1, p. 21; §4, Lemma 11 and Theorem 12, pp. 29–30)][spelten2011trees]. -/
def LogicFragment.chainWithSiblings (strong sync : Bool) : LogicFragment :=
  ⟨strong, sync, true, true, false⟩

/-- Chain logic with monadic second-order quantification on tree levels over a tree iteration
(weak or strong according to `strong`, without or with the equal-level relation according to
`sync`), without sibling $\mathcal{L}$-formulas. This value only selects which syntactic atoms and
quantifiers are permitted; it does not fix an alphabet. Evaluated over the binary alphabet
`Sig2`/`Interp2` with `strong = false` and `sync = true`, it yields the logic of the binary tree
$\mathcal{M}^\#_{2,E}$ with MSO on tree levels.

Source: [A. Spelten, W. Thomas and S. Winter, *Trees over Infinite Structures and Path Logics with
Synchronization* (§1, p. 22; §5, Theorem 14, p. 32)][spelten2011trees]. -/
def LogicFragment.chainWithLevelMSO (strong sync : Bool) : LogicFragment :=
  ⟨strong, sync, true, false, true⟩

/-- First-order logic with $\mathcal{L}$ on siblings over a tree iteration (weak or strong
according to `strong`, without or with the equal-level relation according to `sync`), with no
chain or level set quantifiers. For `strong = true` and `sync = true`, this is the first-order
logic of $\mathcal{M}^*_E$ with $\mathcal{L}$ on siblings.

Source: [A. Spelten, W. Thomas and S. Winter, *Trees over Infinite Structures and Path Logics with
Synchronization* (§5, Theorem 13, p. 31)][spelten2011trees]. -/
def LogicFragment.firstOrderWithSiblings (strong sync : Bool) : LogicFragment :=
  ⟨strong, sync, false, true, false⟩

/-- Predicate selecting the formulas of `ChainFormula` that belong to a `LogicFragment`. Base
tree-iteration atoms (equality, prefix, immediate child, lifted alphabet relations), implication,
falsum, and node quantification are always permitted; the clone predicate requires `F.strong`,
the equal-level relation requires `F.sync`, sibling $\mathcal{L}$-formulas require `F.siblings`,
chain quantifiers require `F.chain`, level quantifiers require `F.levels`, and set-membership
atoms require at least one of `F.chain` or `F.levels`.

Source: [A. Spelten, W. Thomas and S. Winter, *Trees over Infinite Structures and Path Logics with
Synchronization* (§1, pp. 20–22; §2, pp. 22–23; §4, pp. 29–30; §5, pp. 30–32)][spelten2011trees]. -/
def InFragment {sig : AlphabetSignature} {M : Type u} {L : AlphabetLogic M}
    (F : LogicFragment) : ∀ {n m : ℕ}, ChainFormula sig L n m → Prop
  | _, _, .falsum => True
  | _, _, .nodeEq _ _ => True
  | _, _, .mem _ _ => F.chain = true ∨ F.levels = true
  | _, _, .prefix _ _ => True
  | _, _, .child _ _ => True
  | _, _, .liftRel _ _ => True
  | _, _, .clone _ => F.strong = true
  | _, _, .equalLevel _ _ => F.sync = true
  | _, _, .sibL _ _ _ => F.siblings = true
  | _, _, .imp φ ψ => InFragment F φ ∧ InFragment F ψ
  | _, _, .nodeAll φ => InFragment F φ
  | _, _, .chainAll φ => F.chain = true ∧ InFragment F φ
  | _, _, .levelAll _ φ => F.levels = true ∧ InFragment F φ

/-- Membership of a `ChainFormula` in any `LogicFragment` is decidable by structural recursion. -/
instance instDecidableInFragment {sig : AlphabetSignature} {M : Type u} {L : AlphabetLogic M}
    (F : LogicFragment) : ∀ {n m : ℕ} (φ : ChainFormula sig L n m), Decidable (InFragment F φ)
  | _, _, .falsum => isTrue trivial
  | _, _, .nodeEq _ _ => isTrue trivial
  | _, _, .mem _ _ => inferInstanceAs (Decidable (F.chain = true ∨ F.levels = true))
  | _, _, .prefix _ _ => isTrue trivial
  | _, _, .child _ _ => isTrue trivial
  | _, _, .liftRel _ _ => isTrue trivial
  | _, _, .clone _ => inferInstanceAs (Decidable (F.strong = true))
  | _, _, .equalLevel _ _ => inferInstanceAs (Decidable (F.sync = true))
  | _, _, .sibL _ _ _ => inferInstanceAs (Decidable (F.siblings = true))
  | _, _, .imp φ ψ =>
      letI := instDecidableInFragment F φ
      letI := instDecidableInFragment F ψ
      inferInstanceAs (Decidable (InFragment F φ ∧ InFragment F ψ))
  | _, _, .nodeAll φ => instDecidableInFragment F φ
  | _, _, .chainAll φ =>
      letI := instDecidableInFragment F φ
      inferInstanceAs (Decidable (F.chain = true ∧ InFragment F φ))
  | _, _, .levelAll _ φ =>
      letI := instDecidableInFragment F φ
      inferInstanceAs (Decidable (F.levels = true ∧ InFragment F φ))

/-- The theory of a tree iteration over $(M, I)$ in a logic fragment $F$ with sibling logic
$\mathcal{L}$: the set of sentences in `InFragment F` that hold in the tree iteration.

Source: [A. Spelten, W. Thomas and S. Winter, *Trees over Infinite Structures and Path Logics with
Synchronization* (§1, pp. 20–22; §2, pp. 22–23)][spelten2011trees]. -/
def FragmentTheory (F : LogicFragment) (sig : AlphabetSignature) {M : Type u}
    (I : AlphabetInterp sig M) (L : AlphabetLogic M) : Set (ChainSentence sig L) :=
  { ψ | InFragment F ψ ∧ ChainSentence.HoldsClosed I ψ }

/-- The pure chain theory of a tree iteration of $(M, I)$ (weak or strong according to `strong`,
without or with the equal-level relation according to `sync`): the set of chain-logic sentences,
with neither sibling $\mathcal{L}$-formulas nor MSO on tree levels, true in the structure.

Source: [A. Spelten, W. Thomas and S. Winter, *Trees over Infinite Structures and Path Logics with
Synchronization* (§1, p. 20; §2, p. 23)][spelten2011trees]. -/
def ChainTheory (strong sync : Bool) (sig : AlphabetSignature) {M : Type u}
    (I : AlphabetInterp sig M) (L : AlphabetLogic M) : Set (ChainSentence sig L) :=
  FragmentTheory (LogicFragment.chainLogic strong sync) sig I L

/-- The chain theory with $\mathcal{L}$ on siblings of a tree iteration of $(M, I)$ (weak or
strong according to `strong`, without or with the equal-level relation according to `sync`): the
set of chain-logic sentences with sibling $\mathcal{L}$-formulas (and no MSO on whole tree levels)
true in the structure. For `strong = false` and `sync = true`, this is the chain theory of
$\mathcal{M}^\#_E$ with $\mathcal{L}$ on siblings.

Source: [A. Spelten, W. Thomas and S. Winter, *Trees over Infinite Structures and Path Logics with
Synchronization* (§1, p. 21; §4, Theorem 12, p. 30)][spelten2011trees]. -/
def SiblingChainTheory (strong sync : Bool) (sig : AlphabetSignature) {M : Type u}
    (I : AlphabetInterp sig M) (L : AlphabetLogic M) : Set (ChainSentence sig L) :=
  FragmentTheory (LogicFragment.chainWithSiblings strong sync) sig I L

/-- The chain theory with MSO on tree levels of a tree iteration of $(M, I)$ (weak or strong
according to `strong`, without or with the equal-level relation according to `sync`): the set of
chain-logic sentences allowing monadic second-order quantification over subsets of a single tree
level (and no sibling $\mathcal{L}$-formulas) true in the structure. At `Sig2` and `Interp2` with
`strong = false` and `sync = true`, this is the chain theory of $\mathcal{M}^\#_{2,E}$ with MSO on
tree levels.

Source: [A. Spelten, W. Thomas and S. Winter, *Trees over Infinite Structures and Path Logics with
Synchronization* (§1, p. 22; §5, Theorem 14, p. 32)][spelten2011trees]. -/
def LevelMSOChainTheory (strong sync : Bool) (sig : AlphabetSignature) {M : Type u}
    (I : AlphabetInterp sig M) (L : AlphabetLogic M) : Set (ChainSentence sig L) :=
  FragmentTheory (LogicFragment.chainWithLevelMSO strong sync) sig I L

/-- The first-order theory with $\mathcal{L}$ on siblings of a tree iteration of $(M, I)$ (weak or
strong according to `strong`, without or with the equal-level relation according to `sync`): the
set of sentences with node quantification and sibling $\mathcal{L}$-formulas (and no chain or
level set quantifiers) true in the structure. For `strong = true` and `sync = true`, this is the
first-order theory of $\mathcal{M}^*_E$ with $\mathcal{L}$ on siblings.

Source: [A. Spelten, W. Thomas and S. Winter, *Trees over Infinite Structures and Path Logics with
Synchronization* (§5, Theorem 13, p. 31)][spelten2011trees]. -/
def FirstOrderSiblingTheory (strong sync : Bool) (sig : AlphabetSignature) {M : Type u}
    (I : AlphabetInterp sig M) (L : AlphabetLogic M) : Set (ChainSentence sig L) :=
  FragmentTheory (LogicFragment.firstOrderWithSiblings strong sync) sig I L

/-- A set of finite words is a chain in the tree iteration (`IsChainSet`, a subset of some maximal
prefix chain) if and only if it is linearly ordered by the prefix relation (`IsChain
List.IsPrefix`).

Source: [A. Spelten, W. Thomas and S. Winter, *Trees over Infinite Structures and Path Logics with
Synchronization* (§1, p. 20; §2, p. 23)][spelten2011trees]. -/
theorem isChainSet_iff_isChain {M : Type u} (S : Set (List M)) :
    IsChainSet S ↔ IsChain List.IsPrefix S := by
  constructor
  · rintro ⟨P, hP, hSP⟩
    exact hP.isChain.mono hSP
  · intro hS
    exact hS.exists_maxChain

-- Internal helper encoding the finite disjunction over a list of alphabet symbols for the clone
-- predicate: `∨_{i ∈ symbols} ∃ u, LiftUnary i u ∧ Child u (v a) ∧ LiftUnary i (v a)`.
private def cloneDefFormula {sig : AlphabetSignature} {M : Type u} {L : AlphabetLogic M} {n m : ℕ}
    (symbols : List (Fin sig.k)) (a : Fin n) : ChainFormula sig L n m :=
  match symbols with
  | [] => .falsum
  | i :: rest =>
      let disj : ChainFormula sig L n m :=
        .imp
          (.nodeAll
            (.imp (.liftRel i (fun _ => 0))
              (.imp (.child 0 a.succ) (.imp (.liftRel i (fun _ => a.succ)) .falsum))))
          .falsum
      .imp (.imp disj .falsum) (cloneDefFormula rest a)

private theorem cloneDefFormula_inFragment {sig : AlphabetSignature} {M : Type u}
    {L : AlphabetLogic M} (F : LogicFragment) {n m : ℕ}
    (symbols : List (Fin sig.k)) (a : Fin n) :
    InFragment F (cloneDefFormula (L := L) (m := m) symbols a) := by
  induction symbols with
  | nil => trivial
  | cons i rest ih =>
      exact ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, trivial⟩, trivial⟩, ih⟩

private theorem cloneDefFormula_holds_iff {sig : AlphabetSignature} {M : Type u}
    {L : AlphabetLogic M} (I : AlphabetInterp sig M) {n m : ℕ}
    (symbols : List (Fin sig.k)) (a : Fin n)
    (v : Fin n → List M) (V : Fin m → Set (List M)) :
    (cloneDefFormula (L := L) symbols a).Holds I v V ↔
      ∃ i ∈ symbols, ∃ u : List M,
        LiftUnary sig I i u ∧ Child u (v a) ∧ LiftUnary sig I i (v a) := by
  induction symbols with
  | nil =>
      simp [cloneDefFormula, ChainFormula.Holds]
  | cons i rest ih =>
      simp only [cloneDefFormula, ChainFormula.Holds, Fin.cons_zero, Fin.cons_succ,
        List.mem_cons, exists_eq_or_imp, ih]
      change (((¬∀ u : List M,
          LiftUnary sig I i u → Child u (v a) → ¬LiftUnary sig I i (v a)) → False) →
          ∃ j ∈ rest, ∃ u : List M,
            LiftUnary sig I j u ∧ Child u (v a) ∧ LiftUnary sig I j (v a)) ↔ _
      constructor
      · intro h
        by_cases h1 : ∃ u : List M,
            LiftUnary sig I i u ∧ Child u (v a) ∧ LiftUnary sig I i (v a)
        · exact Or.inl h1
        · right
          apply h
          intro hnot
          apply hnot
          intro u hLu hC hLv
          exact h1 ⟨u, hLu, hC, hLv⟩
      · rintro (⟨u, hLu, hC, hLv⟩ | hrest) hnot
        · exfalso
          apply hnot
          intro hall
          exact hall u hLu hC hLv
        · exact hrest

-- Internal helper substituting `cloneDefFormula symbols a` for every `.clone a` atom.
private def elimClone {sig : AlphabetSignature} {M : Type u} {L : AlphabetLogic M}
    (symbols : List (Fin sig.k)) :
    ∀ {n m : ℕ}, ChainFormula sig L n m → ChainFormula sig L n m
  | _, _, .falsum => .falsum
  | _, _, .nodeEq a b => .nodeEq a b
  | _, _, .mem a s => .mem a s
  | _, _, .prefix a b => .prefix a b
  | _, _, .child a b => .child a b
  | _, _, .liftRel i args => .liftRel i args
  | _, _, .clone a => cloneDefFormula symbols a
  | _, _, .equalLevel a b => .equalLevel a b
  | _, _, .sibL z γ σ => .sibL z γ σ
  | _, _, .imp φ ψ => .imp (elimClone symbols φ) (elimClone symbols ψ)
  | _, _, .nodeAll φ => .nodeAll (elimClone symbols φ)
  | _, _, .chainAll φ => .chainAll (elimClone symbols φ)
  | _, _, .levelAll z φ => .levelAll z (elimClone symbols φ)

private theorem elimClone_inFragment {sig : AlphabetSignature} {M : Type u} {L : AlphabetLogic M}
    (symbols : List (Fin sig.k)) {F : LogicFragment} {n m : ℕ}
    {φ : ChainFormula sig L n m} (hφ : InFragment F φ) :
    InFragment { F with strong := false } (elimClone symbols φ) := by
  induction φ with
  | falsum | nodeEq _ _ | «prefix» _ _ | child _ _ | liftRel _ _ => trivial
  | mem _ _ | equalLevel _ _ | sibL _ _ _ => exact hφ
  | clone a => exact cloneDefFormula_inFragment _ symbols a
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | nodeAll _ ih => exact ih hφ
  | chainAll _ ih => exact ⟨hφ.1, ih hφ.2⟩
  | levelAll _ _ ih => exact ⟨hφ.1, ih hφ.2⟩

private theorem elimClone_holds_iff {sig : AlphabetSignature} {M : Type u} {L : AlphabetLogic M}
    (I : AlphabetInterp sig M) (symbols : List (Fin sig.k))
    (hchar : ∀ w : List M,
      Clone w ↔ ∃ i ∈ symbols, ∃ u : List M,
        LiftUnary sig I i u ∧ Child u w ∧ LiftUnary sig I i w)
    {n m : ℕ} (φ : ChainFormula sig L n m)
    (v : Fin n → List M) (V : Fin m → Set (List M)) :
    (elimClone symbols φ).Holds I v V ↔ φ.Holds I v V := by
  induction φ with
  | falsum | nodeEq _ _ | mem _ _ | «prefix» _ _ | child _ _ | liftRel _ _ | equalLevel _ _
  | sibL _ _ _ => exact Iff.rfl
  | clone a =>
      rw [elimClone, cloneDefFormula_holds_iff, ChainFormula.Holds, ← hchar (v a)]
  | imp _ _ ih₁ ih₂ =>
      simp only [elimClone, ChainFormula.Holds, ih₁ v V, ih₂ v V]
  | nodeAll _ ih =>
      simp only [elimClone, ChainFormula.Holds]
      exact forall_congr' fun w => ih (Fin.cons w v) V
  | chainAll _ ih =>
      simp only [elimClone, ChainFormula.Holds]
      exact forall_congr' fun S => imp_congr_right fun _ => ih v (Fin.cons S V)
  | levelAll z _ ih =>
      simp only [elimClone, ChainFormula.Holds]
      exact forall_congr' fun S => imp_congr_right fun _ => ih v (Fin.cons S V)

/-- For any finite relational signature `sig` and alphabet `(M, I)` in which every element of `M`
is named by a unary singleton predicate (`NamesElements sig I`), every formula in a fragment `F`
is semantically equivalent to a formula in the corresponding weak-iteration fragment
`{ F with strong := false }`. Finiteness of `M` follows automatically from `NamesElements sig I`
because `sig` has finitely many symbols.

Source: [A. Spelten, W. Thomas and S. Winter, *Trees over Infinite Structures and Path Logics with
Synchronization* (§2, p. 23)][spelten2011trees]. -/
theorem exists_weak_equiv_of_namesElements {sig : AlphabetSignature} {M : Type u}
    {L : AlphabetLogic M} (I : AlphabetInterp sig M) (hNames : NamesElements sig I)
    {F : LogicFragment} {n m : ℕ} (φ : ChainFormula sig L n m) (hφ : InFragment F φ) :
    ∃ ψ : ChainFormula sig L n m,
      InFragment { F with strong := false } ψ ∧
      ∀ (v : Fin n → List M) (V : Fin m → Set (List M)),
        ψ.Holds I v V ↔ φ.Holds I v V := by
  classical
  have hinj : Function.Injective (fun m : M => (hNames m).choose) := by
    intro m₁ m₂ heq
    dsimp only at heq
    obtain ⟨h1, hm1⟩ := (hNames m₁).choose_spec
    obtain ⟨h2, hm2⟩ := (hNames m₂).choose_spec
    have hsat : I (hNames m₁).choose (fun _ => m₁) := (hm1 _).mpr fun _ => rfl
    have hsat2 : I (hNames m₂).choose (fun _ => m₁) := by
      have hcast : ∀ (i j : Fin sig.k), i = j → I i (fun _ => m₁) → I j (fun _ => m₁) := by
        rintro i _ rfl h; exact h
      exact hcast _ _ heq hsat
    have hpos : 0 < sig.ar (hNames m₂).choose := by omega
    exact (hm2 _).mp hsat2 ⟨0, hpos⟩
  let _ : Fintype M := Fintype.ofInjective _ hinj
  let symbols : List (Fin sig.k) :=
    ((Finset.univ : Finset (Fin sig.k)).filter fun i =>
      ∃ m : M, sig.ar i = 1 ∧ ∀ f : Fin (sig.ar i) → M, I i f ↔ ∀ j, f j = m).toList
  refine ⟨elimClone symbols φ, elimClone_inFragment symbols hφ, fun v V => ?_⟩
  refine elimClone_holds_iff I symbols (fun w => ?_) φ v V
  rw [clone_definable_of_namesElements.1 sig M I hNames w]
  constructor
  · rintro ⟨m, u, i, h1, hm, hLu, hC, hLw⟩
    refine ⟨i, ?_, u, hLu, hC, hLw⟩
    exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, m, h1, hm⟩)
  · rintro ⟨i, hi, u, hLu, hC, hLw⟩
    obtain ⟨m, h1, hm⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
    exact ⟨m, u, i, h1, hm, hLu, hC, hLw⟩

end MathlibExt.Logic.TreeIteration
