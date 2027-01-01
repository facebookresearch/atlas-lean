/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finmap
public import Mathlib.Order.BoundedOrder.Basic

/-!
# Cohen forcing $\mathrm{Fn}(I, 2, \aleph_0)$

`MetaMathlibExt.CohenForcing I` is the forcing notion of finite partial functions from `I` to
$2 = \{0, 1\}$, ordered by reverse inclusion, with the empty function as its largest condition.
With this partial order and top element it is a forcing notion in the form that
`ZFSet.IsGenericForcingFilter` takes, a preorder with a top element. Two conditions are
compatible exactly when the union of their graphs is a function, that is, when they agree at
every point where both are defined (`MetaMathlibExt.CohenForcing.compatible_iff`).
-/

public section

namespace MetaMathlibExt

universe u

/-- **Cohen forcing $\mathrm{Fn}(I, 2, \aleph_0)$.** For a type $I$, the forcing notion
$\mathrm{Fn}(I, 2, \aleph_0)$ consists of the finite partial functions $p$ from $I$ to
$2 = \{0, 1\}$: functions with finite domain $\mathrm{dom}(p) \subseteq I$ and values in $2$. It is
ordered by reverse inclusion, $p \le q$ if and only if $p \supseteq q$, and its largest element is
the empty function.

The encoding of a condition as a finite map from $I$ to the booleans, with $2$ taken to be the
booleans and $I$ a type, is introduced here.

Source: as defined on the repository page
[Cohen forcing Fn(I, 2, ℵ₀)](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/SetTheory/forcing/generic-extensions/cohen-forcing-conditions.md),
which credits [P. Koepke, *Models of Set Theory I* (Section 8 and Section 13)][koepke2013models]
(not read; unverified). -/
@[ext]
structure CohenForcing (I : Type u) where
  /-- The condition as a finite map: its entries are the pairs $(i, p(i))$ for $i$ in its domain. -/
  map : Finmap fun _ : I => Bool

namespace CohenForcing

variable {I : Type u}

-- `p ≤ q` when every entry of `q` is an entry of `p`: `p` extends `q`.
instance : PartialOrder (CohenForcing I) where
  le p q := q.map.entries ⊆ p.map.entries
  le_refl p := Multiset.Subset.refl p.map.entries
  le_trans _ _ _ hpq hqr := Multiset.Subset.trans hqr hpq
  le_antisymm p q hpq hqp := CohenForcing.ext (Finmap.ext
    ((Multiset.Nodup.ext p.map.nodup_entries q.map.nodup_entries).mpr fun _ =>
      ⟨fun h => hqp h, fun h => hpq h⟩))

-- The empty function extends to every condition.
instance : OrderTop (CohenForcing I) where
  top := ⟨∅⟩
  le_top p := Multiset.zero_subset p.map.entries

theorem le_iff {p q : CohenForcing I} : p ≤ q ↔ q.map.entries ⊆ p.map.entries := Iff.rfl

theorem map_top : (⊤ : CohenForcing I).map = ∅ := rfl

theorem le_iff_lookup [DecidableEq I] {p q : CohenForcing I} :
    p ≤ q ↔ ∀ i b, q.map.lookup i = some b → p.map.lookup i = some b := by
  rw [le_iff]
  constructor
  · intro h i b hq
    exact Finmap.lookup_eq_some_iff.mpr (h (Finmap.lookup_eq_some_iff.mp hq))
  · rintro h ⟨i, b⟩ hq
    exact Finmap.lookup_eq_some_iff.mp (h i b (Finmap.lookup_eq_some_iff.mpr hq))

-- A common extension contains both graphs, so lookups agree where both are defined; conversely,
-- when they agree, the union of the two finite maps is a condition below both.
theorem compatible_iff [DecidableEq I] {p q : CohenForcing I} :
    (∃ r, r ≤ p ∧ r ≤ q) ↔
      ∀ i b c, p.map.lookup i = some b → q.map.lookup i = some c → b = c := by
  constructor
  · rintro ⟨r, hrp, hrq⟩ i b c hb hc
    rw [le_iff_lookup] at hrp hrq
    exact Option.some_injective _ ((hrp i b hb).symm.trans (hrq i c hc))
  · intro h
    refine ⟨⟨p.map ∪ q.map⟩, le_iff_lookup.mpr fun i b hb => ?_,
      le_iff_lookup.mpr fun i c hc => ?_⟩
    · exact (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hb)).trans hb
    · by_cases hi : i ∈ p.map
      · obtain ⟨b, hb⟩ := Finmap.mem_iff.mp hi
        rw [Finmap.lookup_union_left hi, hb, h i b c hb hc]
      · exact (Finmap.lookup_union_right hi).trans hc

end CohenForcing

end MetaMathlibExt
