/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.RelationalAlgebra

/-!
# Relational division

This file extends `CSLibExt.Databases.RelationalAlgebra` without changing it.

* `divide S T r s`: the division of a relation `r` over `S` by a relation `s` over `T`, the
  tuples `t` of the projection of `r` onto `S \ T` such that the join of `{t}` with `s` is
  contained in `r`.
* `divide_eq_sdiff`: division is expressed by projection, natural join and difference:
  `r ÷ s = π_X(r) \ π_X((π_X(r) ⋈ s) \ r)` with `X = S \ T`.
* `divide_mono_left` and `divide_anti_right`: division is monotone in the dividend and antitone
  in the divisor.

## References

* [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
  (Exercise 5.8)][abiteboul1995foundations].
-/

@[expose] public section

namespace Cslib.Databases

variable {A D : Type*}

/-- **Relational division.** Assume the set $A$ of attributes is finite. For finite sets $S$ and
$T$ of attributes and finite sets $r$ and $s$ of tuples, the division of $r$ by $s$ is the set of
the tuples $t \in \pi_{S \setminus T}(r)$ such that $\{t\} \bowtie s \subseteq r$, where
$\pi_{S \setminus T}$ is projection onto $S \setminus T$ and $\bowtie$ is the natural join.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(Exercise 5.8, p. 99)][abiteboul1995foundations], where division is defined for $r$ over $S$ and $s$
over $T$ with $T \subseteq S$; allowing arbitrary $S$, $T$, $r$ and $s$ is a modelling choice made
here. -/
def divide [DecidableEq A] [DecidableEq D] [Fintype A] (S T : Finset A)
    (r s : Finset (Tuple A D)) : Finset (Tuple A D) :=
  (project (S \ T) r).filter fun t => join {t} s ⊆ r

/-- **Membership in the relational division.** Assume the set $A$ of attributes is finite. For
finite sets $S$ and $T$ of attributes and finite sets $r$ and $s$ of tuples, a tuple $t$ lies in
the division of $r$ by $s$ if and only if $t \in \pi_{S \setminus T}(r)$ and
$\{t\} \bowtie s \subseteq r$.

Source: derived here, from the definition of division in [S. Abiteboul, R. Hull and V. Vianu,
*Foundations of Databases*, Addison-Wesley, 1995 (Exercise 5.8, p. 99)][abiteboul1995foundations].
-/
theorem mem_divide [DecidableEq A] [DecidableEq D] [Fintype A] {S T : Finset A}
    {r s : Finset (Tuple A D)} {t : Tuple A D} :
    t ∈ divide S T r s ↔ t ∈ project (S \ T) r ∧ join {t} s ⊆ r := by
  unfold divide
  exact Finset.mem_filter

/-- Membership in the join of a single tuple with a relation. -/
private theorem mem_join_singleton [DecidableEq D] [Fintype A] {t w : Tuple A D}
    {s : Finset (Tuple A D)} :
    w ∈ join {t} s ↔ ∃ v ∈ s, Tuple.Compatible t v ∧ Tuple.merge t v = w := by
  rw [mem_join]
  constructor
  · rintro ⟨u, hu, v, hv, hc, rfl⟩
    obtain rfl := Finset.mem_singleton.mp hu
    exact ⟨v, hv, hc, rfl⟩
  · rintro ⟨v, hv, hc, rfl⟩
    exact ⟨t, Finset.mem_singleton_self t, v, hv, hc, rfl⟩

/-- **Division in the named algebra.** Assume the set $A$ of attributes is finite. Let $S$ and $T$
be finite sets of attributes, write $X = S \setminus T$, and let $r$ be a relation over $S$, that
is, a finite set of tuples each defined exactly on $S$. Then for every finite set $s$ of tuples,
the division of $r$ by $s$ is $\pi_X(r) \setminus \pi_X((\pi_X(r) \bowtie s) \setminus r)$, an
expression in projection, natural join and difference.

Source: derived here, for [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*,
Addison-Wesley, 1995 (Exercise 5.8, p. 99)][abiteboul1995foundations], which asks for division to be
expressed in the named algebra. -/
theorem divide_eq_sdiff [DecidableEq A] [DecidableEq D] [Fintype A] {S T : Finset A}
    {r : Finset (Tuple A D)} (s : Finset (Tuple A D)) (hr : IsOver S r) :
    divide S T r s =
      project (S \ T) r \ project (S \ T) (join (project (S \ T) r) s \ r) := by
  have hP : IsOver (S \ T) (project (S \ T) r) :=
    isOver_project hr fun _ ha => (Finset.mem_sdiff.mp ha).1
  ext t
  rw [mem_divide, Finset.mem_sdiff]
  refine and_congr_right fun ht => ?_
  constructor
  · intro hsub hmem
    obtain ⟨w, hw, hwt⟩ := Finset.mem_image.mp hmem
    obtain ⟨hwj, hwr⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_join.mp hwj
    have hut : u = t := (Tuple.restrict_merge_left (hP u hu)).symm.trans hwt
    subst hut
    exact hwr (hsub (mem_join_singleton.mpr ⟨v, hv, huv, rfl⟩))
  · intro hnot w hw
    by_contra hwr
    obtain ⟨v, hv, htv, rfl⟩ := mem_join_singleton.mp hw
    exact hnot (Finset.mem_image.mpr ⟨Tuple.merge t v,
      Finset.mem_sdiff.mpr ⟨mem_join.mpr ⟨t, ht, v, hv, htv, rfl⟩, hwr⟩,
      Tuple.restrict_merge_left (hP t ht)⟩)

/-- **Division is monotone in the dividend.** Assume the set $A$ of attributes is finite. For all
finite sets $S$ and $T$ of attributes and all finite sets $r$, $r'$ and $s$ of tuples, if
$r \subseteq r'$, then the division of $r$ by $s$ is contained in the division of $r'$ by $s$.

Source: derived here, for [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*,
Addison-Wesley, 1995 (Exercise 5.8, p. 99)][abiteboul1995foundations], which asks whether division
is monotone. -/
theorem divide_mono_left [DecidableEq A] [DecidableEq D] [Fintype A] {S T : Finset A}
    {r r' s : Finset (Tuple A D)} (h : r ⊆ r') : divide S T r s ⊆ divide S T r' s := by
  intro t ht
  rw [mem_divide] at ht ⊢
  obtain ⟨htr, hsub⟩ := ht
  exact ⟨Finset.image_subset_image h htr, hsub.trans h⟩

/-- **Division is antitone in the divisor.** Assume the set $A$ of attributes is finite. For all
finite sets $S$ and $T$ of attributes and all finite sets $r$, $s$ and $s'$ of tuples, if
$s \subseteq s'$, then the division of $r$ by $s'$ is contained in the division of $r$ by $s$.

Source: derived here, for [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*,
Addison-Wesley, 1995 (Exercise 5.8, p. 99)][abiteboul1995foundations], which asks whether division
is monotone. -/
theorem divide_anti_right [DecidableEq A] [DecidableEq D] [Fintype A] {S T : Finset A}
    {r s s' : Finset (Tuple A D)} (h : s ⊆ s') : divide S T r s' ⊆ divide S T r s := by
  intro t ht
  rw [mem_divide] at ht ⊢
  obtain ⟨htr, hsub⟩ := ht
  refine ⟨htr, fun w hw => hsub ?_⟩
  obtain ⟨v, hv, htv, rfl⟩ := mem_join_singleton.mp hw
  exact mem_join_singleton.mpr ⟨v, h hv, htv, rfl⟩

end Cslib.Databases
