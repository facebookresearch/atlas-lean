/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.TreeIterationLogicFragments

/-!
# Tests for logic fragments and theories of tree iterations

Exercises fragment membership (positive and negative cases for each switch), decidability,
fragment order, theory membership and exclusion across `ChainTheory`, `SiblingChainTheory`,
`LevelMSOChainTheory`, and `FirstOrderSiblingTheory`, full level-set semantics on equal-depth
nodes with distinct parents (neither siblings nor a chain), syntactic rejection of the explicit
equal-level atom when `sync := false` versus syntactic legality and semantic equivalence of
expressing equal depth via a level-set quantifier, prefix-chain equivalence
(`isChainSet_iff_isChain`), and weak-iteration equivalence (`exists_weak_equiv_of_namesElements`)
on binary (`Sig2`/`Interp2`), empty (`PEmpty`), and mixed-arity ternary (`Fin 3`) alphabets.
-/

namespace MathlibExtTest.Logic.TreeIterationLogicFragments

open _root_.TreeIteration
open MathlibExt.Logic.TreeIterationEqualLevelWanted
open MathlibExt.Logic.TreeIteration

-- Local test-only alphabet logics.
private def emptyLogic (M : Type) : AlphabetLogic M where
  Formula _ := PEmpty
  Sat f _ := f.elim

private def trivialLogic (M : Type) : AlphabetLogic M where
  Formula _ := Unit
  Sat _ _ := True

-- Positive and negative fragment membership across all five switches.

private def cloneSentence : ChainSentence Sig2 (emptyLogic (Fin 2)) :=
  .nodeAll (.clone 0)

private def equalLevelSentence : ChainSentence Sig2 (emptyLogic (Fin 2)) :=
  .nodeAll (.equalLevel 0 0)

private def chainSentence : ChainSentence Sig2 (emptyLogic (Fin 2)) :=
  .chainAll (.nodeAll (.imp (.mem 0 0) (.prefix 0 0)))

private def levelSentence : ChainSentence Sig2 (emptyLogic (Fin 2)) :=
  .nodeAll (.levelAll 0 (.nodeAll (.imp (.mem 0 0) (.equalLevel 0 1))))

private def sibSentence : ChainSentence Sig2 (trivialLogic (Fin 2)) :=
  .nodeAll (.sibL 0 () Fin.elim0)

private def openMemFormula : ChainFormula Sig2 (trivialLogic (Fin 2)) 1 1 :=
  .mem 0 0

example : InFragment (LogicFragment.chainLogic true false) cloneSentence := by decide
example : ¬ InFragment (LogicFragment.chainLogic false true) cloneSentence := by decide

example : InFragment (LogicFragment.chainLogic false true) equalLevelSentence := by decide
example : ¬ InFragment (LogicFragment.chainLogic true false) equalLevelSentence := by decide

example : InFragment (LogicFragment.chainLogic false false) chainSentence := by decide
example : ¬ InFragment (LogicFragment.firstOrderWithSiblings true true)
    (.chainAll (.nodeAll (.nodeEq 0 0)) : ChainSentence Sig2 (trivialLogic (Fin 2))) := by decide

example : InFragment (LogicFragment.chainWithLevelMSO false true) levelSentence := by decide
example : ¬ InFragment (LogicFragment.chainWithSiblings true true)
    (.nodeAll (.levelAll 0 .falsum) : ChainSentence Sig2 (trivialLogic (Fin 2))) := by decide

example : InFragment (LogicFragment.chainWithSiblings false true) sibSentence := by decide
example : InFragment (LogicFragment.firstOrderWithSiblings true true) sibSentence := by decide
example : ¬ InFragment (LogicFragment.chainWithLevelMSO true true) sibSentence := by decide

-- Open membership atoms are disallowed in first-order fragments and allowed in chain/level ones.
example : ¬ InFragment (LogicFragment.firstOrderWithSiblings true true) openMemFormula := by decide
example : InFragment (LogicFragment.chainLogic false false) openMemFormula := by decide

-- Componentwise fragment inclusion.
example : LogicFragment.chainLogic false true ≤ LogicFragment.chainWithSiblings false true :=
  ⟨id, id, id, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

example : LogicFragment.firstOrderWithSiblings true true ≤
    LogicFragment.chainWithSiblings true true :=
  ⟨id, id, fun h => Bool.noConfusion h, id, fun h => Bool.noConfusion h⟩

-- Positive and negative membership across the four named theories.
example : equalLevelSentence ∈ ChainTheory false true Sig2 Interp2 (emptyLogic (Fin 2)) := by
  refine ⟨by decide, fun _ => rfl⟩

example : equalLevelSentence ∉ ChainTheory true false Sig2 Interp2 (emptyLogic (Fin 2)) := by
  intro h
  exact absurd h.1 (by decide)

example : chainSentence ∈ ChainTheory false false Sig2 Interp2 (emptyLogic (Fin 2)) := by
  refine ⟨by decide, fun _ _ w _ => List.prefix_refl w⟩

example : levelSentence ∈ LevelMSOChainTheory false true Sig2 Interp2 (emptyLogic (Fin 2)) := by
  refine ⟨by decide, fun _ _ hS _ hw => hS hw⟩

example : sibSentence ∉ LevelMSOChainTheory true true Sig2 Interp2 (trivialLogic (Fin 2)) := by
  intro h
  exact absurd h.1 (by decide)

example : sibSentence ∈ FirstOrderSiblingTheory true true Sig2 Interp2 (trivialLogic (Fin 2)) := by
  refine ⟨by decide, fun _ => ⟨Fin.elim0, fun j => Fin.elim0 j, trivial⟩⟩

example : sibSentence ∈ SiblingChainTheory false true Sig2 Interp2 (trivialLogic (Fin 2)) := by
  refine ⟨by decide, fun _ => ⟨Fin.elim0, fun j => Fin.elim0 j, trivial⟩⟩

example : (.nodeAll (.levelAll 0 .falsum) : ChainSentence Sig2 (trivialLogic (Fin 2))) ∉
    SiblingChainTheory true true Sig2 Interp2 (trivialLogic (Fin 2)) := by
  intro h
  exact absurd h.1 (by decide)

-- Local test-only formula abbreviations.
private def notF {sig : AlphabetSignature} {M : Type} {L : AlphabetLogic M} {n m : ℕ}
    (φ : ChainFormula sig L n m) : ChainFormula sig L n m :=
  .imp φ .falsum

private def andF {sig : AlphabetSignature} {M : Type} {L : AlphabetLogic M} {n m : ℕ}
    (φ ψ : ChainFormula sig L n m) : ChainFormula sig L n m :=
  notF (.imp φ (notF ψ))

private def exNode {sig : AlphabetSignature} {M : Type} {L : AlphabetLogic M} {n m : ℕ}
    (φ : ChainFormula sig L (n + 1) m) : ChainFormula sig L n m :=
  notF (.nodeAll (notF φ))

private def exLevel {sig : AlphabetSignature} {M : Type} {L : AlphabetLogic M} {n m : ℕ}
    (z : Fin n) (φ : ChainFormula sig L n (m + 1)) : ChainFormula sig L n m :=
  notF (.levelAll z (notF φ))

-- Full level-set semantics: `∃ z, ∃ S ⊆ level z, ∃ x y ∈ S, x ≠ y ∧ ¬∃ p, Child p x ∧ Child p y ∧
-- ¬(x <+: y) ∧ ¬(y <+: x)`. Witnessed by `S = {[0, 0], [1, 0]}`, two depth-2 nodes with distinct
-- parents `[0]` and `[1]`, so this fails if `levelAll` were narrowed to sibling sets or chains.
private def nonSiblingNonChainLevelSentence : ChainSentence Sig2 (emptyLogic (Fin 2)) :=
  exNode (exLevel 0 (exNode (exNode
    (andF (.mem 1 0)
      (andF (.mem 0 0)
        (andF (notF (.nodeEq 1 0))
          (andF (.nodeAll (notF (andF (.child 0 2) (.child 0 1))))
            (andF (notF (.prefix 1 0)) (notF (.prefix 0 1))))))))))

example : nonSiblingNonChainLevelSentence ∈
    LevelMSOChainTheory false false Sig2 Interp2 (emptyLogic (Fin 2)) := by
  refine ⟨by decide, ?_⟩
  intro hZ
  refine hZ [0, 0] fun hS => ?_
  have hsub : ({[0, 0], [1, 0]} : Set (List (Fin 2))) ⊆ level ([0, 0] : List (Fin 2)).length := by
    intro w hw
    rcases hw with rfl | rfl <;> rfl
  refine hS {[0, 0], [1, 0]} hsub fun hX => ?_
  refine hX [0, 0] fun hY => ?_
  refine hY [1, 0] fun hBody => ?_
  refine hBody (by simp [ChainFormula.Holds]) fun h2 => ?_
  refine h2 (by simp [ChainFormula.Holds]) fun h3 => ?_
  refine h3 (fun heq => by simp [ChainFormula.Holds] at heq) fun h4 => ?_
  refine h4 (fun p hp => hp fun hpx hpy => ?_) fun h5 => ?_
  · rcases hpx with ⟨a, ha⟩
    rcases hpy with ⟨b, hb⟩
    change ([0, 0] : List (Fin 2)) = p ++ [a] at ha
    change ([1, 0] : List (Fin 2)) = p ++ [b] at hb
    cases p with
    | nil => simp at ha
    | cons c cs =>
      cases cs with
      | nil => simp at ha hb; exact absurd (ha.1.trans hb.1.symm) (by decide)
      | cons d ds => simp at ha
  · exact h5
      (fun h => by rcases h with ⟨t, ht⟩; simp at ht)
      (fun h => by rcases h with ⟨t, ht⟩; simp at ht)

-- `sync := false` rejects the explicit `E` atom syntactically, while expressing equal depth via
-- `∃ S ⊆ level x, y ∈ S` remains legal in `chainWithLevelMSO false false` and semantically
-- equivalent to `E(x, y)`.
private def explicitEqualLevelFormula : ChainFormula Sig2 (emptyLogic (Fin 2)) 2 0 :=
  .equalLevel 0 1

private def levelDefinedEqualLevelFormula : ChainFormula Sig2 (emptyLogic (Fin 2)) 2 0 :=
  exLevel 0 (.mem 1 0)

example : ¬ InFragment (LogicFragment.chainWithLevelMSO false false) explicitEqualLevelFormula := by
  decide

example : equalLevelSentence ∉ LevelMSOChainTheory false false Sig2 Interp2 (emptyLogic (Fin 2)) := by
  intro h
  exact absurd h.1 (by decide)

example : InFragment (LogicFragment.chainWithLevelMSO false false) levelDefinedEqualLevelFormula := by
  decide

example (v : Fin 2 → List (Fin 2)) (V : Fin 0 → Set (List (Fin 2))) :
    levelDefinedEqualLevelFormula.Holds Interp2 v V ↔
      explicitEqualLevelFormula.Holds Interp2 v V := by
  constructor
  · intro h
    by_contra hne
    apply h
    intro S hS hv1
    exact hne (hS hv1).symm
  · intro heq hall
    exact hall {v 1} (fun w hw => by rcases hw with rfl; exact heq.symm) rfl

example : (.nodeAll (exLevel 0 (.mem 0 0)) : ChainSentence Sig2 (emptyLogic (Fin 2))) ∈
    LevelMSOChainTheory false false Sig2 Interp2 (emptyLogic (Fin 2)) := by
  refine ⟨by decide, fun w hall => ?_⟩
  exact hall {w} (fun u hu => by rcases hu with rfl; rfl) rfl

-- IsChainSet coincides with IsChain List.IsPrefix: positive and negative concrete witnesses.
example : IsChainSet ({[], [0], [0, 1]} : Set (List (Fin 2))) := by
  rw [isChainSet_iff_isChain]
  intro u hu v hv _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · left; exact List.prefix_refl _
  · left; exact ⟨[0], rfl⟩
  · left; exact ⟨[0, 1], rfl⟩
  · right; exact ⟨[0], rfl⟩
  · left; exact List.prefix_refl _
  · left; exact ⟨[1], rfl⟩
  · right; exact ⟨[0, 1], rfl⟩
  · right; exact ⟨[1], rfl⟩
  · left; exact List.prefix_refl _

example : ¬ IsChainSet ({[0], [1]} : Set (List (Fin 2))) := by
  rw [isChainSet_iff_isChain]
  intro h
  have h01 : ([0] : List (Fin 2)) ≠ [1] := by decide
  rcases h (by simp) (by simp) h01 with ⟨t, ht⟩ | ⟨t, ht⟩ <;> simp at ht

-- Weak-iteration equivalence on the binary alphabet M₂ = ({0, 1}, {0}, {1}):
-- `∃ x, C(x)` holds in M₂* and translates to a true weak-iteration sentence in M₂#.
private def existsCloneBinary : ChainSentence Sig2 (emptyLogic (Fin 2)) :=
  .imp (.nodeAll (.imp (.clone 0) .falsum)) .falsum

example : ∃ ψ : ChainSentence Sig2 (emptyLogic (Fin 2)),
    ψ ∈ ChainTheory false false Sig2 Interp2 (emptyLogic (Fin 2)) ∧
    (ChainSentence.HoldsClosed Interp2 ψ ↔
      ChainSentence.HoldsClosed Interp2 existsCloneBinary) := by
  obtain ⟨ψ, hfrag, hiff⟩ := exists_weak_equiv_of_namesElements Interp2
    (fun m => ⟨m, rfl, fun _ => Iff.rfl⟩)
    (F := LogicFragment.chainLogic true false) existsCloneBinary (by decide)
  have htrue : ChainSentence.HoldsClosed Interp2 existsCloneBinary :=
    fun hall => hall [0, 0] ⟨[], 0, rfl⟩
  exact ⟨ψ, ⟨hfrag, (hiff Fin.elim0 Fin.elim0).mpr htrue⟩, hiff Fin.elim0 Fin.elim0⟩

-- Degenerate case: empty alphabet PEmpty and empty signature k = 0 satisfy NamesElements,
-- and `∀ x, ¬ C(x)` translates to an equivalent weak-iteration sentence.
private def emptySig : AlphabetSignature := ⟨0, Fin.elim0⟩
private def emptyInterp : AlphabetInterp emptySig PEmpty.{1} := fun i => Fin.elim0 i
private def noCloneEmpty : ChainSentence emptySig (emptyLogic PEmpty.{1}) :=
  .nodeAll (.imp (.clone 0) .falsum)

example : ∃ ψ : ChainSentence emptySig (emptyLogic PEmpty.{1}),
    InFragment (LogicFragment.chainLogic false false) ψ ∧
    (ChainSentence.HoldsClosed emptyInterp ψ ↔
      ChainSentence.HoldsClosed emptyInterp noCloneEmpty) := by
  obtain ⟨ψ, hfrag, hiff⟩ := exists_weak_equiv_of_namesElements emptyInterp
    (fun m => m.elim) (F := LogicFragment.chainLogic true false) noCloneEmpty (by decide)
  exact ⟨ψ, hfrag, hiff Fin.elim0 Fin.elim0⟩

-- General finite alphabet with extra arity-0 and arity-2 symbols on Fin 3.
private def mixedSig : AlphabetSignature :=
  ⟨5, fun i => if i.val = 0 then 0 else if i.val = 1 then 2 else 1⟩

private def mixedInterp : AlphabetInterp mixedSig (Fin 3) := fun i f =>
  if i.val = 0 then True
  else if i.val = 1 then ∀ j k, f j = f k
  else ∀ j, (f j).val = i.val - 2

private theorem namesElements_mixed : NamesElements mixedSig mixedInterp := by
  intro m
  refine ⟨⟨m.val + 2, by change m.val + 2 < 5; omega⟩, ?_, ?_⟩
  · have h0 : m.val + 2 ≠ 0 := by omega
    have h1 : m.val + 2 ≠ 1 := by omega
    simp only [mixedSig, h0, h1, ↓reduceIte]
  · intro f
    have h0 : m.val + 2 ≠ 0 := by omega
    have h1 : m.val + 2 ≠ 1 := by omega
    simp only [mixedInterp, h0, h1, ↓reduceIte, Nat.add_sub_cancel, Fin.ext_iff]

private def existsCloneMixed : ChainSentence mixedSig (emptyLogic (Fin 3)) :=
  .imp (.nodeAll (.imp (.clone 0) .falsum)) .falsum

example : ∃ ψ : ChainSentence mixedSig (emptyLogic (Fin 3)),
    InFragment (LogicFragment.chainLogic false true) ψ ∧
    (ChainSentence.HoldsClosed mixedInterp ψ ↔
      ChainSentence.HoldsClosed mixedInterp existsCloneMixed) := by
  obtain ⟨ψ, hfrag, hiff⟩ := exists_weak_equiv_of_namesElements mixedInterp namesElements_mixed
    (F := LogicFragment.chainLogic true true) existsCloneMixed (by decide)
  exact ⟨ψ, hfrag, hiff Fin.elim0 Fin.elim0⟩

end MathlibExtTest.Logic.TreeIterationLogicFragments
