/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Set.Defs

/-!
# Background theories in typed first-order logic

Many-sorted first-order signatures, their structures (a nonempty carrier for each sort, a total
map for each function symbol and a subset of the product of the argument carriers for each
relation symbol), and background theories: nonempty classes of structures over one signature.
-/

@[expose] public section

namespace MathlibExt.ModelTheory.ManySorted

universe u v w z

/-- **Many-sorted signature.** A many-sorted first-order signature has a type of sorts, for each
finite list of argument sorts and each result sort a type of function symbols with those
argument sorts and that result sort (a constant has the empty list of argument sorts), and for
each finite list of argument sorts a type of relation symbols with those argument sorts. -/
structure Signature where
  /-- The sorts. -/
  S : Type u
  /-- Function symbols, indexed by their list of argument sorts and their result sort. -/
  Func : List S → S → Type v
  /-- Relation symbols, indexed by their list of argument sorts. -/
  Rel : List S → Type w

/-- **Structure for a many-sorted signature.** A structure gives each sort $s$ a nonempty
carrier $M_s$, each function symbol with argument sorts $s_1, \dots, s_n$ and result sort $s$
a total map $M_{s_1} \times \dots \times M_{s_n} \to M_s$, and each relation symbol with
argument sorts $s_1, \dots, s_n$ a subset of $M_{s_1} \times \dots \times M_{s_n}$.

Source: C. Barrett, P. Fontaine and C. Tinelli, *The SMT-LIB Standard*, version 2.6, release
2024-09-20, <https://smt-lib.org/papers/smt-lib-reference-v2.6-r2024-09-20.pdf>, §5.3,
Definition 6, p. 77 (each sort is given a nonempty domain and each function symbol a total
function between the domains of its sorts; SMT-LIB represents predicates as Boolean-valued
functions, so the relation symbols here follow the typed first-order vocabulary of Alur et al.,
*Syntax-Guided Synthesis*, FMCAD 2013, <https://rishabhmit.bitbucket.io/papers/fmcad13.pdf>,
§II, "Background Theory", p. 2). -/
structure Structure (sig : Signature.{u, v, w}) where
  /-- The carrier of each sort. -/
  carrier : sig.S → Type z
  /-- Every carrier is nonempty. -/
  nonempty : ∀ s, Nonempty (carrier s)
  /-- The total map interpreting a function symbol on the carriers of its argument sorts. -/
  func : ∀ {args : List sig.S} {res : sig.S}, sig.Func args res →
    (∀ i : Fin args.length, carrier (args.get i)) → carrier res
  /-- The subset interpreting a relation symbol in the product of its argument carriers. -/
  rel : ∀ {args : List sig.S}, sig.Rel args → Set (∀ i : Fin args.length, carrier (args.get i))

/-- **Background theory.** A background theory over a many-sorted signature is a nonempty
class of structures for that signature, with carriers in a fixed universe. No axiomatization
is part of the data: the class need not be presented by a finite or computable set of axioms.

Source: C. Barrett, P. Fontaine and C. Tinelli, *The SMT-LIB Standard*, version 2.6, release
2024-09-20, <https://smt-lib.org/papers/smt-lib-reference-v2.6-r2024-09-20.pdf>, §5.4,
Definition 11, p. 81 (a theory for a signature is a class of structures for it, with no
requirement that an axiom set be finite or recursive); R. Alur et al., *Syntax-Guided
Synthesis*, FMCAD 2013, <https://rishabhmit.bitbucket.io/papers/fmcad13.pdf>, §II,
"Background Theory", p. 2 (the background theory fixes the vocabulary, the values of each type
and the interpretation of the function and relation symbols). The requirement that the class
be nonempty is not in these sources. -/
structure BackgroundTheory (sig : Signature.{u, v, w}) where
  /-- The structures of the theory. -/
  models : Set (Structure.{u, v, w, z} sig)
  /-- The class of structures is nonempty. -/
  nonempty : models.Nonempty

end MathlibExt.ModelTheory.ManySorted
