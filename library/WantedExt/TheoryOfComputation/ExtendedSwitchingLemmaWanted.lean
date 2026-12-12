/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.Basic
public import CSLibExt.Logics.Propositional.CNF.Semantics
public import CSLibExt.Logics.Propositional.CNF.Restriction
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi

@[expose] public section

set_option autoImplicit false

namespace Cslib.ExtendedSwitchingLemmaWanted

open Cslib.Logic.LegacyPL

/-- **DNF formula.** A DNF formula is a finite list of terms, each a finite list of literals,
read as the disjunction of its terms. This mirrors `Cslib.Logic.LegacyPL.CNF`, with the
dual reading. -/
abbrev DNF := List (List (Nat × Bool))

/-- **A `k`-CNF or `k`-DNF formula.** One element of the sequence in the extended switching
lemma, either a `Cslib.Logic.LegacyPL.CNF` formula or a `DNF` formula. -/
inductive CKForm where
  | cnf : CNF → CKForm
  | dnf : DNF → CKForm

/-- **Width bound.** A formula satisfies `WidthLE k` when every clause (for a CNF) or every
term (for a DNF) has at most `k` literals. -/
def CKForm.WidthLE (k : Nat) : CKForm → Prop
  | .cnf φ => ∀ C ∈ φ, C.length ≤ k
  | .dnf F => ∀ T ∈ F, T.length ≤ k

/-- **Same-`n`-variables condition.** A formula satisfies `InVars n` when all of its variables
are below `n`. -/
def CKForm.InVars (n : Nat) : CKForm → Prop
  | .cnf φ => ∀ x ∈ φ.vars, x < n
  | .dnf F => ∀ T ∈ F, ∀ l ∈ T, l.1 < n

/-- **Restriction of a DNF formula by a literal.** Given a literal `l = (x, b)`, drop every
term containing the opposite literal `(x, !b)` (falsified by setting `x` to `b`) and erase
the variable `x` from every remaining term. This is dual to `Cslib.Logic.LegacyPL.CNF.restrict`. -/
def dnfRestrict (l : Nat × Bool) (F : DNF) : DNF :=
  (F.filter (fun T => (l.1, !l.2) ∉ T)).map (fun T => T.filter (fun m => m.1 != l.1))

/-- **Restriction of a CNF formula by a list of literals.** Fold
`Cslib.Logic.LegacyPL.CNF.restrict` over the answers. -/
def cnfRestrictAll (ans : List (Nat × Bool)) (φ : CNF) : CNF :=
  ans.foldl (fun ψ l => CNF.restrict l ψ) φ

/-- **Restriction of a DNF formula by a list of literals.** Fold `dnfRestrict` over the
answers. -/
def dnfRestrictAll (ans : List (Nat × Bool)) (F : DNF) : DNF :=
  ans.foldl (fun G l => dnfRestrict l G) F

/-- **Restriction of a `k`-CNF or `k`-DNF formula by a list of literals.** -/
def CKForm.restrictAll (ans : List (Nat × Bool)) : CKForm → CKForm
  | .cnf φ => .cnf (cnfRestrictAll ans φ)
  | .dnf F => .dnf (dnfRestrictAll ans F)

/-- **Labelled decision tree.** A leaf carries a Boolean value; an internal node queries a
variable `x`, records the index `c` of the sequence element that contributes the node, and
branches to the `false`-subtree `l` and the `true`-subtree `r`. -/
inductive CDTree where
  | leaf : Bool → CDTree
  | node : Nat → Nat → CDTree → CDTree → CDTree

/-- **Query block.** Query the variables `xs` in order, attributing every node to contributor
`c`, then continue with `k` applied to the accumulated answers. -/
def queryBlock : List Nat → Nat → (List (Nat × Bool) → CDTree) → List (Nat × Bool) → CDTree
  | [], _, k, acc => k acc
  | x :: xs, c, k, acc =>
      CDTree.node x c (queryBlock xs c k ((x, false) :: acc))
        (queryBlock xs c k ((x, true) :: acc))

/-- **Variables of a clause or term in order.** The variables of a list of literals in order
of first appearance, used both for CNF clauses and for DNF terms. -/
def clauseVars (C : List (Nat × Bool)) : List Nat :=
  (C.map Prod.fst).dedup

/-- **Canonical decision tree of a CNF.** A leaf `false` if some clause is empty, a leaf
`true` if no clause remains; otherwise query, in order, all variables of the first clause,
restrict the formula by the answers and recurse. The `fuel` bounds the recursion depth; with
fuel exceeding the number of variables it is never exhausted. The out-of-fuel leaf is
unreachable under that convention. -/
def canonCNF : Nat → CNF → Nat → CDTree
  | 0, _, _ => CDTree.leaf false
  | fuel + 1, φ, c =>
      if [] ∈ φ then CDTree.leaf false
      else
        match φ with
        | [] => CDTree.leaf true
        | C :: _ =>
            queryBlock (clauseVars C) c
              (fun ans => canonCNF fuel (cnfRestrictAll ans φ) c) []

/-- **Canonical decision tree of a DNF**, dual to `canonCNF`: a leaf `true` if some term is
empty, a leaf `false` if no term remains; otherwise query, in order, all variables of the
first term, restrict the formula by the answers and recurse. -/
def canonDNF : Nat → DNF → Nat → CDTree
  | 0, _, _ => CDTree.leaf true
  | fuel + 1, F, c =>
      if [] ∈ F then CDTree.leaf true
      else
        match F with
        | [] => CDTree.leaf false
        | T :: _ =>
            queryBlock (clauseVars T) c
              (fun ans => canonDNF fuel (dnfRestrictAll ans F) c) []

/-- **Canonical decision tree of one sequence element**, attributing its nodes to
contributor `c`. -/
def canonOne : Nat → CKForm → Nat → CDTree
  | fuel, .cnf φ, c => canonCNF fuel φ c
  | fuel, .dnf F, c => canonDNF fuel F c

/-- **Grafting.** Replace every leaf of a tree by the continuation applied to the answers
along the path to that leaf. -/
def graft : CDTree → (List (Nat × Bool) → CDTree) → List (Nat × Bool) → CDTree
  | CDTree.leaf _, k, acc => k acc
  | CDTree.node x c l r, k, acc =>
      CDTree.node x c (graft l k ((x, false) :: acc)) (graft r k ((x, true) :: acc))

/-- **Shift contributor labels.** Add `d` to the contributor index of every node. -/
def shiftLabels (d : Nat) : CDTree → CDTree
  | CDTree.leaf b => CDTree.leaf b
  | CDTree.node x c l r => CDTree.node x (c + d) (shiftLabels d l) (shiftLabels d r)

/-- **Canonical decision tree of a sequence.** Build the tree of the first formula and, at
each leaf, restrict the remaining sequence by the answers along the path and recurse. The
nodes built while a formula's tree is under construction are attributed to that formula's
index. The `fuel` bounds both the per-formula trees and the sequence recursion; fuel `n + m
+ 1` (for `n` variables and `m` formulas) is never exhausted. The tree of the empty sequence
is a leaf by convention. -/
def canonSeq : Nat → List CKForm → CDTree
  | _, [] => CDTree.leaf true
  | 0, _ :: _ => CDTree.leaf true
  | fuel + 1, F :: Fs =>
      graft (canonOne fuel F 0)
        (fun ans => shiftLabels 1 (canonSeq fuel (Fs.map (CKForm.restrictAll ans)))) []

/-- **Root-to-leaf paths.** A path lists, from the root down, each queried variable with its
answer and the index of the contributing sequence element. -/
inductive IsPath : CDTree → List ((Nat × Bool) × Nat) → Prop where
  | leaf (b : Bool) : IsPath (CDTree.leaf b) []
  | queryFalse {x c l r p} : IsPath l p → IsPath (CDTree.node x c l r) (((x, false), c) :: p)
  | queryTrue {x c l r p} : IsPath r p → IsPath (CDTree.node x c l r) (((x, true), c) :: p)

/-- **Long paths.** A tree has a path of length at least `s`. -/
def HasLongPath (T : CDTree) (s : Nat) : Prop :=
  ∃ p, IsPath T p ∧ s ≤ p.length

/-- **Long paths with full contribution.** A tree has a path of length at least `s` to which
each of the `m` sequence elements contributes at least one node. -/
def HasLongContribPath (T : CDTree) (m s : Nat) : Prop :=
  ∃ p, IsPath T p ∧ s ≤ p.length ∧ ∀ i < m, ∃ e ∈ p, e.2 = i

/-- **A restriction of `n` variables.** `none` leaves a variable unset; `some b` sets it to
`b`. -/
abbrev Rho (n : Nat) := Fin n → Option Bool

/-- **Restrictions leaving exactly `t` variables unset.** -/
def rhoSpace (n t : Nat) : Finset (Rho n) :=
  Finset.univ.filter (fun ρ => (Finset.univ.filter (fun i => ρ i = none)).card = t)

/-- **Set literals of a restriction.** The `(variable, value)` pairs of the variables `ρ`
sets. -/
def rhoLiterals {n : Nat} (ρ : Rho n) : List (Nat × Bool) :=
  (List.finRange n).filterMap (fun i => (ρ i).map (fun b => (i.val, b)))

/-- **Restriction of a formula by `ρ`.** `F` restricted by all literals `ρ` sets. -/
def CKForm.restrictRho {n : Nat} (ρ : Rho n) (F : CKForm) : CKForm :=
  CKForm.restrictAll (rhoLiterals ρ) F

/-- **Uniform probability over `rhoSpace`.** The fraction of restrictions leaving exactly `t`
variables unset for which `P` holds (`0` if there are none). -/
noncomputable def rhoProb (n t : Nat) (P : Rho n → Prop) : ℝ :=
  haveI : DecidablePred P := fun ρ => Classical.propDecidable (P ρ)
  (((rhoSpace n t).filter P).card : ℝ) / ((rhoSpace n t).card : ℝ)

/-- **Impagliazzo–Matthews–Paturi extended switching lemma.** Let `φ₁, …, φₘ` be a nonempty
sequence of formulas in the same `n` variables, each a `k`-CNF or a `k`-DNF, and let `ρ` be
a restriction chosen uniformly among those leaving exactly `pn` variables unset, where `p ≤
1 / 13`. Then the canonical decision tree of the restricted sequence
`(φ₁|_ρ, …, φₘ|_ρ)` has a path of length at least `s` to which every formula contributes at
least one node with probability at most `(13pk)^s`, and it has a path of length at least `s`
at all with probability at most `(2^m - 1)(13pk)^s`. The nonempty-sequence hypothesis is
the source's standing assumption that the sequence is `φ₁, …, φₘ`.

Source: Russell Impagliazzo, William Matthews and Ramamohan Paturi, "A Satisfiability
Algorithm for AC0", Proceedings of the Twenty-Third Annual ACM-SIAM Symposium on Discrete
Algorithms (SODA 2012), pp. 961–972, https://doi.org/10.1137/1.9781611973099.77, read in
arXiv:1107.3127v1, https://arxiv.org/abs/1107.3127v1 (Lemma 1.4, the Extended Switching
Lemma, and Corollary 1.5; canonical decision trees of a sequence and contributed nodes in
Section 2). -/
theorem_wanted extended_switching_lemma
    {n k m t : Nat} {Fs : List CKForm} {p : ℝ} {s : Nat}
    (hm : Fs.length = m)
    (hCk : ∀ F ∈ Fs, F.WidthLE k)
    (hvars : ∀ F ∈ Fs, F.InVars n)
    (hp0 : 0 ≤ p) (hp13 : p ≤ 1 / 13)
    (hpn : p * (n : ℝ) = (t : ℝ))
    (hmpos : 0 < m) :
    rhoProb n t
        (fun ρ => HasLongContribPath
          (canonSeq (n + m + 1) (Fs.map (CKForm.restrictRho ρ))) m s)
        ≤ (13 * p * (k : ℝ)) ^ s
      ∧ rhoProb n t
        (fun ρ => HasLongPath
          (canonSeq (n + m + 1) (Fs.map (CKForm.restrictRho ρ))) s)
        ≤ ((2 : ℝ) ^ m - 1) * (13 * p * (k : ℝ)) ^ s

end Cslib.ExtendedSwitchingLemmaWanted
