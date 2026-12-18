/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Defs
public import MathlibExt.ModelTheory.TreeIteration

/-!
# Clone equivalences in weak tree iterations

This module proves the semantic equivalence between the clone predicate and the
meaning of the source's defining formula when every alphabet element is named by a
unary singleton predicate (`clone_definable_of_namesElements`), together with the
binary-alphabet instance. The theorem retains `[Fintype M]` in its interface, but the
proof does not use it. It carries the alphabet signature (`AlphabetSignature`), its
interpretations (`AlphabetInterp`), the lifting of one alphabet symbol to words (`LiftUnary`), the
element-naming hypothesis (`NamesElements`), and the binary instance (`Sig2`,
`Interp2`, `BinaryLabel`) used by the statement.

Source: Alex Spelten, Wolfgang Thomas and Sarah Winter, "Trees over infinite structures
and path logics with synchronization", in Proceedings 13th International Workshop on
Verification of Infinite-State Systems (INFINITY 2011), Electronic Proceedings in
Theoretical Computer Science 73, 2011, pp. 20-34, doi:10.4204/EPTCS.73.5, read as
arXiv:1111.3107v1, https://arxiv.org/abs/1111.3107v1, Sections 1-2.
-/

@[expose] public section

namespace MathlibExt.Logic.TreeIterationEqualLevelWanted

open TreeIteration

universe u

/-- A finite relational signature: `k` relation symbols, `ar i` the arity of symbol `i`.
There are no function symbols, as the source's alphabet structures are relational. -/
structure AlphabetSignature where
  /-- Number of relation symbols. -/
  k : ℕ
  /-- Arity of each relation symbol. -/
  ar : Fin k → ℕ

/-- An interpretation of `sig` on a domain `M`: a relation on `M` per symbol. -/
def AlphabetInterp (sig : AlphabetSignature) (M : Type u) : Type u :=
  ∀ i : Fin sig.k, (Fin (sig.ar i) → M) → Prop

/-- The lifting of one alphabet symbol to a unary word predicate, via `LiftRelation`. -/
def LiftUnary (sig : AlphabetSignature) {M : Type u} (I : AlphabetInterp sig M)
    (i : Fin sig.k) (v : List M) : Prop :=
  LiftRelation (I i) (fun _ => v)

/-- Every element of `M` is named by a unary singleton predicate of `sig`: the source's
standing Section 2 assumption that each element of a finite alphabet is definable. -/
def NamesElements (sig : AlphabetSignature) {M : Type u}
    (I : AlphabetInterp sig M) : Prop :=
  ∀ m : M, ∃ i : Fin sig.k, sig.ar i = 1 ∧
    ∀ f : Fin (sig.ar i) → M, I i f ↔ ∀ j, f j = m

/-- The signature of `M₂`: two unary predicates. -/
def Sig2 : AlphabetSignature := ⟨2, fun _ => 1⟩

/-- `M₂ = ({0,1}, {0}, {1})`: symbol `i` names the singleton `{i}`. -/
def Interp2 : AlphabetInterp Sig2 (Fin 2) := fun i f => ∀ j, f j = i

/-- The label predicates of the binary tree with the equal-level relation: the liftings
of `{0}` and `{1}`, the alphabet relations of `M#_{2,E}`. -/
def BinaryLabel (b : Fin 2) (v : List (Fin 2)) : Prop :=
  LiftUnary Sig2 Interp2 b v

/-- A unary singleton naming predicate lifts to "the word ends with the named letter":
`LiftUnary` holds of `v` exactly when `v` is some parent word with `m` appended. -/
private theorem liftUnary_iff_append_singleton (sig : AlphabetSignature) {M : Type u}
    (I : AlphabetInterp sig M) (i : Fin sig.k) (m : M) (h1 : sig.ar i = 1)
    (hm : ∀ f : Fin (sig.ar i) → M, I i f ↔ ∀ j, f j = m) (v : List M) :
    LiftUnary sig I i v ↔ ∃ p : List M, v = p ++ [m] := by
  unfold LiftUnary LiftRelation
  constructor
  · rintro ⟨p, letters, hw, hR⟩
    have hR' := (hm letters).mp hR
    have hpos : 0 < sig.ar i := by omega
    have hw0 : v = p ++ [letters ⟨0, hpos⟩] := hw ⟨0, hpos⟩
    have hR0 : letters ⟨0, hpos⟩ = m := hR' ⟨0, hpos⟩
    exact ⟨p, by rw [hw0, hR0]⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p, fun _ => m, fun _ => rfl, (hm _).mpr fun _ => rfl⟩

/-- When every element of `M` is named by a unary singleton predicate
(`NamesElements sig I`), the clone predicate unfolds to a child step between two words
ending with the same named letter: `Clone v` holds exactly when, for some `m`, `u` and
symbol `i` with `sig.ar i = 1` naming the singleton `{m}`, both `u` and `v` lift `i`
and `u` is the parent of `v`. -/
private theorem clone_iff_of_namesElements (sig : AlphabetSignature) {M : Type u}
    (I : AlphabetInterp sig M) (hNames : NamesElements sig I) (v : List M) :
    Clone v ↔
      ∃ (m : M) (u : List M) (i : Fin sig.k),
        sig.ar i = 1 ∧
        (∀ f : Fin (sig.ar i) → M, I i f ↔ ∀ j, f j = m) ∧
        LiftUnary sig I i u ∧ Child u v ∧ LiftUnary sig I i v := by
  constructor
  · rintro ⟨p, a, rfl⟩
    obtain ⟨i, h1, hm⟩ := hNames a
    refine ⟨a, p ++ [a], i, h1, hm, ?_, ?_, ?_⟩
    · rw [liftUnary_iff_append_singleton sig I i a h1 hm]
      exact ⟨p, rfl⟩
    · exact ⟨a, by simp⟩
    · rw [liftUnary_iff_append_singleton sig I i a h1 hm]
      exact ⟨p ++ [a], by simp⟩
  · rintro ⟨m, u, i, h1, hm, hLu, hC, hLv⟩
    have hLu' := (liftUnary_iff_append_singleton sig I i m h1 hm u).mp hLu
    have hLv' := (liftUnary_iff_append_singleton sig I i m h1 hm v).mp hLv
    obtain ⟨pu, hu⟩ := hLu'
    obtain ⟨pv, hv⟩ := hLv'
    obtain ⟨a, ha⟩ := hC
    rw [hv, hu] at ha
    have hlen : pv.length = pu.length + 1 := by
      have h := congrArg List.length ha
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have hlen' : pv.length = (pu ++ [m]).length := by simpa using hlen
    obtain ⟨hpv, htail⟩ := List.append_inj ha hlen'
    have ham : m = a := by simpa using htail
    subst ham
    subst hpv
    exact ⟨pu, m, by rw [hv]; simp⟩

/-- The binary alphabet names its elements: symbol `m` is the singleton `{m}`. -/
private theorem namesElements_sig2 : NamesElements Sig2 Interp2 := by
  intro m
  exact ⟨m, rfl, fun _ => Iff.rfl⟩

/-- The clone predicate is definable in the weak tree iteration when `M` is finite and
every element is named by a singleton predicate: `C(v)` holds iff, for some `m` and `u`,
`R_m^*(u)`, `S(u, v)` and `R_m^*(v)` hold. Finiteness makes the disjunction over `m ∈ M`
finite, hence a genuine definition. The second conjunct is the `M₂` instance: the weak
and strong iterations of `M₂` are interdefinable.
Source: Alex Spelten, Wolfgang Thomas and Sarah Winter, "Trees over infinite structures
and path logics with synchronization", in Proceedings 13th International Workshop on
Verification of Infinite-State Systems (INFINITY 2011), Electronic Proceedings in
Theoretical Computer Science 73, 2011, pp. 20-34, doi:10.4204/EPTCS.73.5, Section 2,
https://arxiv.org/abs/1111.3107v1. -/
public theorem clone_definable_of_namesElements :
    (∀ (sig : AlphabetSignature) (M : Type u) [Fintype M] (I : AlphabetInterp sig M),
      NamesElements sig I →
      ∀ v : List M,
        Clone v ↔
          ∃ (m : M) (u : List M) (i : Fin sig.k),
            sig.ar i = 1 ∧
            (∀ f : Fin (sig.ar i) → M, I i f ↔ ∀ j, f j = m) ∧
            LiftUnary sig I i u ∧ Child u v ∧ LiftUnary sig I i v) ∧
    ∀ v : List (Fin 2),
      Clone v ↔
        ∃ (m : Fin 2) (u : List (Fin 2)),
          BinaryLabel m u ∧ Child u v ∧ BinaryLabel m v := by
  refine ⟨?_, ?_⟩
  · intro sig M _ I hNames v
    exact clone_iff_of_namesElements sig I hNames v
  · intro v
    have hmain := clone_iff_of_namesElements Sig2 Interp2 namesElements_sig2 v
    refine hmain.trans ⟨?_, ?_⟩
    · rintro ⟨m, u, i, h1, hm, hLu, hC, hLv⟩
      have h0 : 0 < Sig2.ar i := by omega
      have hi : i = m := (hm (fun _ => i)).mp (fun _ => rfl) ⟨0, h0⟩
      rw [hi] at hLu hLv
      exact ⟨m, u, hLu, hC, hLv⟩
    · rintro ⟨m, u, hBu, hC, hBv⟩
      exact ⟨m, u, m, rfl, fun _ => Iff.rfl, hBu, hC, hBv⟩

/-- The alphabet symbols of `sig` as an arity-indexed family, for
`TreeIteration.RelationSymbol`. -/
def AlphabetSymbols (sig : AlphabetSignature) (n : ℕ) : Type :=
  { i : Fin sig.k // sig.ar i = n }

/-- The interpretation of `AlphabetSymbols sig` in `M` induced by `I`. -/
def AlphabetSymbolsInterp {sig : AlphabetSignature} {M : Type u}
    (I : AlphabetInterp sig M) {n : ℕ} (r : AlphabetSymbols sig n)
    (f : Fin n → M) : Prop :=
  match r with
  | ⟨i, h⟩ => I i (fun j => f ⟨j.val, by rw [← h]; exact j.isLt⟩)

/-- The relation symbols of a tree iteration of `sig`: weak or strong (`strong`), without
or with the equal-level relation (`sync`), reusing `TreeIteration.RelationSymbol`. -/
abbrev IterationSymbols (sig : AlphabetSignature) (strong sync : Bool) (n : ℕ) : Type :=
  RelationSymbol (AlphabetSymbols sig) strong sync n

/-- The semantics of a tree iteration of `(M, I)` on finite words, reusing
`TreeIteration.realize`. -/
abbrev IterationRealize {sig : AlphabetSignature} {M : Type u}
    (I : AlphabetInterp sig M) {strong sync : Bool} {n : ℕ}
    (s : IterationSymbols sig strong sync n) (w : Fin n → List M) : Prop :=
  TreeIteration.realize (AlphabetSymbolsInterp I) s w

/-- An abstract alphabet logic `L` over `M`: formulas with `n` free variables and a
satisfaction relation. The source does not define "logic" precisely; first-order logic is
its standard example. -/
structure AlphabetLogic (M : Type u) where
  /-- Formulas with `n` free variables. -/
  Formula : ℕ → Type u
  /-- Satisfaction of a formula under a variable assignment. -/
  Sat : ∀ {n : ℕ}, Formula n → (Fin n → M) → Prop

/-- Chain-logic formulas over a tree iteration, with `L` on siblings and MSO on levels:
`n` free node variables over `List M` and `m` free set variables. The atoms cover the
strong iteration with the equal-level relation (prefix, successor, lifted alphabet
relations, clone, equal level). `sibL z γ σ` evaluates the `L`-formula `γ` on the letters
of the siblings `σ j` of `z`: the nodes `σ j` must be the children `z ++ [a j]`, and `γ`
holds of the letters `a` in `(M, I)`, its bound variables ranging over `M` (one letter
per sibling). `levelAll z φ` quantifies over subsets of the level of `z`. -/
inductive ChainFormula (sig : AlphabetSignature) {M : Type u} (L : AlphabetLogic M) :
    ℕ → ℕ → Type u
  | falsum {n m : ℕ} : ChainFormula sig L n m
  | nodeEq {n m : ℕ} : Fin n → Fin n → ChainFormula sig L n m
  | mem {n m : ℕ} : Fin n → Fin m → ChainFormula sig L n m
  | prefix {n m : ℕ} : Fin n → Fin n → ChainFormula sig L n m
  | child {n m : ℕ} : Fin n → Fin n → ChainFormula sig L n m
  | liftRel {n m : ℕ} : (i : Fin sig.k) → (Fin (sig.ar i) → Fin n) →
      ChainFormula sig L n m
  | clone {n m : ℕ} : Fin n → ChainFormula sig L n m
  | equalLevel {n m : ℕ} : Fin n → Fin n → ChainFormula sig L n m
  | sibL {n m l : ℕ} : Fin n → L.Formula l → (Fin l → Fin n) →
      ChainFormula sig L n m
  | imp {n m : ℕ} : ChainFormula sig L n m → ChainFormula sig L n m →
      ChainFormula sig L n m
  | nodeAll {n m : ℕ} : ChainFormula sig L (n + 1) m → ChainFormula sig L n m
  | chainAll {n m : ℕ} : ChainFormula sig L n (m + 1) → ChainFormula sig L n m
  | levelAll {n m : ℕ} : Fin n → ChainFormula sig L n (m + 1) →
      ChainFormula sig L n m

/-- Tarski semantics of `ChainFormula` in the tree iteration over `(M, I)`: node
quantifiers range over all finite words, chain quantifiers over `IsChainSet`s (subsets of
paths), and level quantifiers over subsets of the level of the given node. -/
def ChainFormula.Holds {sig : AlphabetSignature} {M : Type u} {L : AlphabetLogic M}
    (I : AlphabetInterp sig M) {n m : ℕ} : ChainFormula sig L n m →
      (Fin n → List M) → (Fin m → Set (List M)) → Prop
  | .falsum, _, _ => False
  | .nodeEq a b, v, _ => v a = v b
  | .mem a s, v, V => v a ∈ V s
  | .prefix a b, v, _ => List.IsPrefix (v a) (v b)
  | .child a b, v, _ => Child (v a) (v b)
  | .liftRel i args, v, _ => LiftRelation (I i) (fun j => v (args j))
  | .clone a, v, _ => Clone (v a)
  | .equalLevel a b, v, _ => EqualLevel (v a) (v b)
  | .sibL z γ σ, v, _ =>
      ∃ a : Fin _ → M, (∀ j, v (σ j) = v z ++ [a j]) ∧ L.Sat γ a
  | .imp φ ψ, v, V => φ.Holds I v V → ψ.Holds I v V
  | .nodeAll φ, v, V => ∀ w : List M, φ.Holds I (Fin.cons w v) V
  | .chainAll φ, v, V =>
      ∀ S : Set (List M), IsChainSet S → φ.Holds I v (Fin.cons S V)
  | .levelAll z φ, v, V =>
      ∀ S : Set (List M), S ⊆ level (v z).length → φ.Holds I v (Fin.cons S V)

/-- Chain sentences: formulas with no free node or set variables. -/
abbrev ChainSentence (sig : AlphabetSignature) {M : Type u} (L : AlphabetLogic M) :=
  ChainFormula sig L 0 0

/-- Truth of a chain sentence in the tree iteration over `(M, I)`. -/
def ChainSentence.HoldsClosed {sig : AlphabetSignature} {M : Type u}
    {L : AlphabetLogic M} (I : AlphabetInterp sig M)
    (ψ : ChainSentence sig L) : Prop :=
  ψ.Holds I Fin.elim0 Fin.elim0

/-- The theory of the tree iteration over `(M, I)` in chain logic with `L` on siblings
and MSO on levels: the set of its sentences true in the structure. -/
def Theory (sig : AlphabetSignature) {M : Type u} (I : AlphabetInterp sig M)
    (L : AlphabetLogic M) : Set (ChainSentence sig L) :=
  { ψ | ChainSentence.HoldsClosed I ψ }

end MathlibExt.Logic.TreeIterationEqualLevelWanted
