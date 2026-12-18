/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Disjoint
public import MathlibExt.InformationTheory.PrefixFree

/-!
# Separating sets and set-separator codes

A separator contains the required set and avoids the forbidden set. On a finite universe a
set-separator code encodes every disjoint pair of required and forbidden subsets as a finite
binary word. Its decoder tests membership in a separator, with no prescribed answer off those two
subsets or on words not emitted by the encoder. Prefix-freeness is a separate condition on the
set of emitted words, not on the input pairs. No bound on word length is asserted here.

## References

* Tianxiao Li, Jingxun Liang, Huacheng Yu, and Renfei Zhou,
  *Tight Cell-Probe Lower Bounds for Dynamic Succinct Dictionaries*, FOCS 2023, pp. 1842–1862.
  See the Bloomier Filter statement in “Inner Game” (full version, §5.1, Theorem 5.2, p. 22).
* Bernard Chazelle, Joe Kilian, Ronitt Rubinfeld, and Ayellet Tal,
  *The Bloomier Filter: An Efficient Data Structure for Static Support Lookup Tables*,
  SODA 2004, pp. 30–39, §2, “A Warmup: the Bloom Filter Cascade,” for the two-set lookup problem.

Prefix-freeness of the encoder image is the convention of the ATLAS page, not a requirement of
those source statements.
-/

@[expose] public section

namespace MathlibExt.InformationTheory

/-- **Separating set.** A subset `S` of `U` separates `A` from `B` if `A ⊆ S` and `S` is
 disjoint from `B`. Disjointness of `A` and `B` follows from these requirements, and neither
 set has to be nonempty. The predicate makes sense even for an infinite `U`.

 This is the separating-set condition in Li, Liang, Yu, and Zhou, *Tight Cell-Probe Lower Bounds
 for Dynamic Succinct Dictionaries*, “Inner Game” (Theorem 5.2 in the full version). -/
def IsSeparatingSet {U : Type*} (A B S : Set U) : Prop :=
  A ⊆ S ∧ Disjoint S B

/-- **Set-separator code.** On a finite universe `U`, `enc` maps each ordered pair `(A, B)` of
 disjoint subsets, represented by finsets, to a finite list of bits (possibly empty). For every
 such pair, the set of elements for which `sep (enc (A, B))` returns `true` contains `A` and is
 disjoint from `B`. The decoder is defined on all binary words; correctness constrains it only
 on emitted words and only at elements of the corresponding `A` or `B`. The universe and either
 input set may be empty. Neither injectivity nor prefix-freeness is required.

 This packages the separator encoding of Li, Liang, Yu, and Zhou, *Tight Cell-Probe Lower Bounds
 for Dynamic Succinct Dictionaries*, “Inner Game” (Theorem 5.2 in the full version), without its
 expected-length bound. See also Chazelle, Kilian, Rubinfeld, and Tal, *The Bloomier Filter: An
 Efficient Data Structure for Static Support Lookup Tables*, §2, for the two-set lookup problem. -/
structure SetSeparatorCode (U : Type*) [Finite U] where
  /-- The binary word emitted for a disjoint pair of required and forbidden sets. -/
  enc : {p : Finset U × Finset U // Disjoint p.1 p.2} → List Bool
  /-- The decoder's membership bit for a word and an element of `U`. -/
  sep : List Bool → U → Bool
  /-- Decoding the word for a pair gives a separator for that pair. -/
  correct : ∀ p, IsSeparatingSet (↑p.val.1) (↑p.val.2) {x | sep (enc p) x = true}

/-- **Prefix-free set-separator code.** A set-separator code on a finite universe has this
 property when no emitted word is a prefix of a distinct emitted word. Different input pairs may
 emit the same word. The empty word is permitted, but if emitted it must be the only emitted
 word. This image-based condition is the convention of the ATLAS page. -/
def SetSeparatorCode.IsPrefixFree {U : Type*} [Finite U] (code : SetSeparatorCode U) : Prop :=
  MathlibExt.InformationTheory.IsPrefixFree (fun w : Set.range code.enc => w.val)

end MathlibExt.InformationTheory
