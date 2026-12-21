/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.List.Permutation
import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Function
public import MathlibExt.Combinatorics.Enumerative.AscentToDescentRearrangement

/-!
# A bijection on words with prescribed ascents and descents

The rearrangement is injective on the finite set of words with a fixed multiset of letters,
so it permutes that set. The ascent set of the input equals the descent set of the output,
which lets us restrict the bijection to the corresponding fibres.
-/

namespace MetaMathlibExt

open ascList_eq_desList_ascentToDescentRearrangement

set_option quotPrecheck false in
/-- Ascent set (1-based positions) of a word `x : List ℕ`. -/
local notation "ascList" x:max =>
  Finset.image (· + 1)
    ((Finset.range (List.length x - 1)).filter fun i => List.getD x i 0 < List.getD x (i + 1) 0)

set_option quotPrecheck false in
/-- Descent set (1-based positions) of a word `x : List ℕ`. -/
local notation "desList" x:max =>
  Finset.image (· + 1)
    ((Finset.range (List.length x - 1)).filter fun i => List.getD x (i + 1) 0 < List.getD x i 0)

/-- **The ascent-to-descent rearrangement matches ascent and descent sets.** Let $y$ be a finite
word over $\mathbb{N}$ and $I$ a finite set of natural numbers. For a word $x = x_1 \cdots x_m$,
let the ascent set $\mathrm{Asc}(x)$ be the set of $i \in \{1, \dots, m - 1\}$ with
$x_i < x_{i+1}$, and the descent set $\mathrm{Des}(x)$ the set of those $i$ with $x_i > x_{i+1}$.
Then the ascent-to-descent rearrangement $\nu$ maps the set of rearrangements $x$ of $y$ with
$\mathrm{Asc}(x) = I$ bijectively onto the set of rearrangements $x$ of $y$ with
$\mathrm{Des}(x) = I$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6,
Proposition 10 (`jis-2024-24.8.6-prop-10`). -/
public theorem ascentToDescentRearrangement_bijOn (y : List ℕ) (I : Finset ℕ) :
    Set.BijOn ascentToDescentRearrangement {x | x.Perm y ∧ ascList x = I}
      {x | x.Perm y ∧ desList x = I} := by
  have hfin : {x : List ℕ | x.Perm y}.Finite := by
    simpa only [List.mem_permutations] using y.permutations.finite_toSet
  have hmap : Set.MapsTo ascentToDescentRearrangement {x | x.Perm y} {x | x.Perm y} :=
    fun x hx => (perm_aux x.length x).symm.trans hx
  have hbij := (hfin.injOn_iff_bijOn_of_mapsTo hmap).mp ascentToDescentRearrangement_injective.injOn
  exact hbij.inter_mapsTo (s₂ := {x : List ℕ | ascList x = I}) (t₂ := {x : List ℕ | desList x = I})
    (fun x hx => (ascList_eq_desList_ascentToDescentRearrangement x).symm.trans hx)
    (fun x hx => (ascList_eq_desList_ascentToDescentRearrangement x).trans hx.2)

end MetaMathlibExt
