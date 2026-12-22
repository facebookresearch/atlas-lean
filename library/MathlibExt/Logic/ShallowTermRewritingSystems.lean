/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.TermRewritingSystems

/-!
# Shallow term rewriting systems

A position of a first-order term is a list of positive integers that names a path from the root:
the empty list names the root, and `i :: p` names the position `p` inside the `i`-th argument. The
depth of a position is its length. A term is *shallow* when every variable occurs in it at depth
`0` or `1`, and a finite term rewriting system over a finite signature is *shallow* when both sides
of each of its rules are shallow terms.

## Main definitions

* `FirstOrder.Language.Term.SubtermAt`: a position of a term and the subterm there.
* `FirstOrder.Language.Term.IsShallow`: every variable of a term occurs at depth `0` or `1`.
* `FirstOrder.Language.TermRewritingWanted.IsShallowSystem`: a finite term rewriting system both
  sides of whose rules are shallow.

## References

* L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, *Termination of Rewriting with Right-Flat
  Rules Modulo Permutative Theories*, Logical Methods in Computer Science 6(3:8), 2010, Section 2,
  pp. 3–4 (not read; unverified).
-/

@[expose] public section

namespace FirstOrder.Language

universe u v w

namespace Term

variable {L : Language.{u, v}} {V : Type w}

/-- `t.SubtermAt p s` says that the list `p` is a position of the term `t` and that `s` is the
subterm of `t` at `p`. Positions are lists of positive integers. The empty list is a position of
every term, and the subterm there is the term itself. A term `f(t₁, …, tₘ)` has, besides, the
positions `i :: p` for `1 ≤ i ≤ m` and `p` a position of `tᵢ`, and its subterm at `i :: p` is the
subterm of `tᵢ` at `p`. A variable has no position other than the empty list. The subterm at a
position `p` lies at depth `p.length`. -/
inductive SubtermAt : L.Term V → List ℕ → L.Term V → Prop
  /-- The empty position of a term holds the term itself. -/
  | root (t : L.Term V) : SubtermAt t [] t
  /-- The position `(i + 1) :: p` of `func f ts` holds what the position `p` of the argument
  `ts i` holds: Lean indexes the arguments from `0`, and positions count them from `1`. -/
  | arg {m : ℕ} (f : L.Functions m) (ts : Fin m → L.Term V) (i : Fin m) {p : List ℕ}
      {s : L.Term V} : SubtermAt (ts i) p s → SubtermAt (func f ts) (((i : ℕ) + 1) :: p) s

/-- A term is shallow when every variable occurs in it at depth `0` or `1`: each position `p` of
`t` at which the subterm of `t` is a variable has length at most `1`, positions and subterms being
as in `FirstOrder.Language.Term.SubtermAt`. -/
def IsShallow (t : L.Term V) : Prop :=
  ∀ (p : List ℕ) (x : V), t.SubtermAt p (var x) → p.length ≤ 1

end Term

namespace TermRewritingWanted

/-- **Shallow term rewriting system.** Let `L` be a first-order language with finitely many
function symbols and `V` a type of variables. A set `R` of rules, pairs `(l, r)` of terms of
`L.Term V`, is a shallow term rewriting system when it is a term rewriting system (no left side
`l` is a variable, and every variable of `r` occurs in `l`), it is finite, and both sides of each
of its rules are shallow terms (`FirstOrder.Language.Term.IsShallow`): every variable occurs in
them at depth `0` or `1`, the depth of an occurrence being the length of its position, a list of
positive integers (`FirstOrder.Language.Term.SubtermAt`). The finiteness of the signature belongs to
the setting of this definition; no field uses it.

Source: L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, *Termination of Rewriting with
Right-Flat Rules Modulo Permutative Theories*, Logical Methods in Computer Science 6(3:8), 2010
(Section 2, pp. 3–4) (not read; unverified). -/
structure IsShallowSystem {L : Language.{u, v}} {V : Type w}
    [Finite ((n : ℕ) × L.Functions n)] (R : Set (L.Term V × L.Term V)) : Prop where
  /-- No left side is a variable, and every variable of a right side occurs in its left side. -/
  isSystem : (termRewritingSemantics L V).isSystem R
  /-- There are finitely many rules. -/
  finite : R.Finite
  /-- Both sides of each rule are shallow. -/
  shallow : ∀ ⦃l r : L.Term V⦄, (l, r) ∈ R → l.IsShallow ∧ r.IsShallow

end TermRewritingWanted

end FirstOrder.Language
