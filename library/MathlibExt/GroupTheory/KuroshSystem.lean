/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.DoubleCoset

/-!
# Kurosh systems

A Kurosh system for a subgroup $H$ of a free product $G = \ast_{\alpha \in A} G_\alpha$ consists of
one right transversal of $H$ and one system of representatives of the double cosets
$H \backslash G / G_\alpha$ for each $\alpha \in A$. The representatives of the double cosets have
least syllable length, and the choices made for different factors are compatible.

## Main definitions

* `Monoid.CoprodI.KuroshSystem`: a Kurosh system for a subgroup of a free product of groups.

## Implementation notes

The free product is `Monoid.CoprodI G`, and `G α` is identified with its image, the range of
`Monoid.CoprodI.of`. The normal form of `g` is the reduced word `Word.equiv g`. Its length is the
syllable length of `g`, and the index of its last letter, if there is one, is the syllable in which
`g` ends. A system of representatives is given by the function that sends a coset to its
representative, and the system itself is the range of this function.

## References

* [L. Ribes and B. Steinberg, *A Wreath Product Approach to Classical Subgroup Theorems*
  (L'Enseignement Mathématique 56 (2010), 49–72, §4.1 and Definition 4.2.1,
  p. 60)][ribes2008wreath]
-/

@[expose] public section

open scoped Pointwise

namespace Monoid.CoprodI

variable {ι : Type*} {G : ι → Type*} [∀ α, Group (G α)]

open Classical in
/-- **Kurosh system.** Let $(G_\alpha)_{\alpha \in A}$ be a family of groups, let
$G = \ast_{\alpha \in A} G_\alpha$ be their free product, and let $H$ be a subgroup of $G$. Let
$\ell(g)$ be the syllable length of $g \in G$, the number of factors of its normal form, and say
that $g \ne 1$ ends in the syllable $\beta$ when the last factor of its normal form lies in
$G_\beta$. A Kurosh system for $H$ in $G$ consists, for each $\alpha \in A$, of a right transversal
$T_\alpha$ of $H$ in $G$, whose representative of a coset $Hg$ is written $\alpha(Hg)$, with
$\alpha(H) = 1$, and of a system $D_\alpha$ of representatives $\alpha(HgG_\alpha)$ of the double
cosets $H \backslash G / G_\alpha$, such that for all $\alpha, \beta \in A$ and $g, x \in G$:

1. if $g = \alpha(HgG_\alpha)$, then $g = \alpha(Hg)$;
2. $\alpha(HgG_\alpha)$ is $1$ or ends in a syllable other than $\alpha$;
3. if $Hx \subseteq HgG_\alpha$ and $\alpha(HgG_\alpha) = g$, then $\alpha(Hx) \in gG_\alpha$;
4. if $1 \ne g = \alpha(HgG_\alpha)$ ends in the syllable $\beta$, then $\beta(Hg) = g$;
5. $\ell(\alpha(HgG_\alpha))$ is the least syllable length of an element of $HgG_\alpha$.

Here $T_\alpha$ and $D_\alpha$ are given by the functions $Hg \mapsto \alpha(Hg)$ and
$HgG_\alpha \mapsto \alpha(HgG_\alpha)$, whose ranges they are.

Source: [L. Ribes and B. Steinberg, *A Wreath Product Approach to Classical Subgroup Theorems*
(L'Enseignement Mathématique 56 (2010), 49–72, §4.1 and Definition 4.2.1,
p. 60)][ribes2008wreath]. -/
structure KuroshSystem (H : Subgroup (CoprodI G)) where
  /-- The representative $\alpha(Hg)$ of a right coset $Hg$. -/
  cosetRep (α : ι) : Quotient (QuotientGroup.rightRel H) → CoprodI G
  /-- The representative $\alpha(HgG_\alpha)$ of a double coset $HgG_\alpha$. -/
  doubleCosetRep (α : ι) :
    DoubleCoset.Quotient (H : Set (CoprodI G)) (of : G α →* CoprodI G).range → CoprodI G
  /-- The representative $\alpha(Hg)$ lies in $Hg$. -/
  mk_cosetRep (α : ι) (c : Quotient (QuotientGroup.rightRel H)) :
    Quotient.mk _ (cosetRep α c) = c
  /-- The representative $\alpha(H)$ is $1$. -/
  cosetRep_one (α : ι) : cosetRep α (Quotient.mk _ 1) = 1
  /-- The representative $\alpha(HgG_\alpha)$ lies in $HgG_\alpha$. -/
  mk_doubleCosetRep (α : ι)
    (d : DoubleCoset.Quotient (H : Set (CoprodI G)) (of : G α →* CoprodI G).range) :
    DoubleCoset.mk H (of : G α →* CoprodI G).range (doubleCosetRep α d) = d
  /-- If $g = \alpha(HgG_\alpha)$, then $g = \alpha(Hg)$. -/
  cosetRep_eq_self (α : ι) (g : CoprodI G) (hg : doubleCosetRep α (DoubleCoset.mk H _ g) = g) :
    cosetRep α (Quotient.mk _ g) = g
  /-- The representative $\alpha(HgG_\alpha)$ is $1$ or ends in a syllable other than $\alpha$. -/
  doubleCosetRep_eq_one_or (α : ι) (g : CoprodI G) :
    doubleCosetRep α (DoubleCoset.mk H _ g) = 1 ∨ ∃ β ≠ α,
      (Word.equiv (doubleCosetRep α (DoubleCoset.mk H _ g))).toList.getLast?.map Sigma.fst = some β
  /-- If $Hx \subseteq HgG_\alpha$ and $\alpha(HgG_\alpha) = g$, then $\alpha(Hx) \in gG_\alpha$. -/
  cosetRep_mem (α : ι) (g x : CoprodI G)
    (hx : MulOpposite.op x • (H : Set (CoprodI G)) ⊆
      DoubleCoset.doubleCoset g H (of : G α →* CoprodI G).range)
    (hg : doubleCosetRep α (DoubleCoset.mk H _ g) = g) :
    cosetRep α (Quotient.mk _ x) ∈ g • ((of : G α →* CoprodI G).range : Set (CoprodI G))
  /-- If $g = \alpha(HgG_\alpha)$ ends in the syllable $\beta$, then $\beta(Hg) = g$. -/
  cosetRep_eq_self_of_ends (α β : ι) (g : CoprodI G)
    (hg : doubleCosetRep α (DoubleCoset.mk H _ g) = g)
    (hβ : (Word.equiv g).toList.getLast?.map Sigma.fst = some β) :
    cosetRep β (Quotient.mk _ g) = g
  /-- The syllable length of $\alpha(HgG_\alpha)$ is least among the elements $x$ of
  $HgG_\alpha$. -/
  length_doubleCosetRep_le (α : ι) (g x : CoprodI G)
    (hx : x ∈ DoubleCoset.doubleCoset g H (of : G α →* CoprodI G).range) :
    (Word.equiv (doubleCosetRep α (DoubleCoset.mk H _ g))).toList.length ≤
      (Word.equiv x).toList.length

end Monoid.CoprodI
