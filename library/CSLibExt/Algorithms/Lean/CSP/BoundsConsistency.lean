/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CSP.GeneralizedArcConsistency
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Finset.Max

/-!
# Bounds consistency and range consistency

Bounds consistency and range consistency weaken generalized arc consistency on nonempty finite
domains in a linear order with finite closed intervals by letting the other variables take any value
between their current least and greatest values. A value has an interval support when some allowed
tuple takes it and puts every other coordinate between the bounds of its domain; range consistency
asks for an interval support of every value, bounds consistency only of the least and the greatest
value of each domain. Domain consistency implies range consistency, which implies bounds
consistency, and range consistency is domain consistency when every domain is an interval.

**Setting.** Supports and generalized arc consistency (domain consistency) are those of
`GeneralizedArcConsistency`. The values form a linear order in which every closed interval is
finite, the integers being the leading case; the domains are nonempty finite sets, given with a
proof of nonemptiness. Enforcing range consistency may delete interior values, and both range and
bounds consistency depend on the order of the values, which domain consistency does not use; the
tests give an example of each.

* `hull`, `HasIntervalSupport`, `IsRangeConsistent`, `IsBoundsConsistent`: the interval between
  the bounds of a domain, interval supports, range consistency and bounds consistency.
* `subset_hull`, `HasSupport.hasIntervalSupport`: a domain support is an interval support.
* `IsGAC.isRangeConsistent`, `IsRangeConsistent.isBoundsConsistent`: domain consistency implies
  range consistency, which implies bounds consistency.
* `isBoundsConsistent_hull_iff`: bounds consistency depends on the domains only through their least
  and greatest values, so enforcing it moves these bounds only.
* `isRangeConsistent_iff_isGAC`: on interval domains, range consistency is domain consistency.

## References

* A. López-Ortiz, C.-G. Quimper, J. Tromp and P. van Beek, *A fast and simple algorithm for bounds
  consistency of the alldifferent constraint*, IJCAI 2003, Section 2, Definitions 1 and 2, in
  substance.
* C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh, *Decompositions of all
  different, global cardinality and related constraints*, IJCAI 2009, Section 2, in substance.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.ArcConsistency

open Finset

variable {ι V : Type*} [LinearOrder V] [LocallyFiniteOrder V]

/-- **The interval between the bounds of a domain.** For a nonempty finite domain $D(x_j)$, the
values from $\min D(x_j)$ to $\max D(x_j)$.

Source: A. López-Ortiz, C.-G. Quimper, J. Tromp and P. van Beek, *A fast and simple algorithm for
bounds consistency of the alldifferent constraint*, IJCAI 2003, Section 2, Definitions 1 and 2,
in substance. Introduced here, as notation: this definition. -/
def hull (D : ι → Finset V) (hD : ∀ j, (D j).Nonempty) (j : ι) : Finset V :=
  Icc ((D j).min' (hD j)) ((D j).max' (hD j))

/-- **An interval support.** A value $v$ of $x_i$ has an interval support in the constraint $C$ when
some tuple allowed by $C$ has $t_i = v$ and $t_j$ between $\min D(x_j)$ and $\max D(x_j)$ for every
$j$.

Source: A. López-Ortiz, C.-G. Quimper, J. Tromp and P. van Beek, *A fast and simple algorithm for
bounds consistency of the alldifferent constraint*, IJCAI 2003, Section 2, Definitions 1 and 2,
in substance. Introduced here, as notation: this definition. -/
def HasIntervalSupport (C : (ι → V) → Prop) (D : ι → Finset V) (hD : ∀ j, (D j).Nonempty)
    (m : ι) (v : V) : Prop :=
  HasSupport C (hull D hD) m v

/-- **Range consistency.** A constraint $C$ is range consistent on nonempty finite domains $D(x_i)$
when every value of every domain has an interval support.

Source: A. López-Ortiz, C.-G. Quimper, J. Tromp and P. van Beek, *A fast and simple algorithm for
bounds consistency of the alldifferent constraint*, IJCAI 2003, Section 2, Definitions 1 and 2,
in substance. Introduced here, as notation: this definition. -/
def IsRangeConsistent (C : (ι → V) → Prop) (D : ι → Finset V) (hD : ∀ j, (D j).Nonempty) :
    Prop :=
  ∀ m, ∀ v ∈ D m, HasIntervalSupport C D hD m v

/-- **Bounds consistency.** A constraint $C$ is bounds consistent on nonempty finite domains
$D(x_i)$ when for every variable the least and the greatest value of its domain have interval
supports.

Source: A. López-Ortiz, C.-G. Quimper, J. Tromp and P. van Beek, *A fast and simple algorithm for
bounds consistency of the alldifferent constraint*, IJCAI 2003, Section 2, Definitions 1 and 2,
in substance; C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh,
*Decompositions of all different, global cardinality and related constraints*, IJCAI 2009,
Section 2, in substance. Introduced here, as notation: this definition. -/
def IsBoundsConsistent (C : (ι → V) → Prop) (D : ι → Finset V) (hD : ∀ j, (D j).Nonempty) :
    Prop :=
  ∀ m, HasIntervalSupport C D hD m ((D m).min' (hD m)) ∧
    HasIntervalSupport C D hD m ((D m).max' (hD m))

variable {C : (ι → V) → Prop} {D : ι → Finset V} {hD : ∀ j, (D j).Nonempty}

/-- **Every nonempty finite domain lies in the interval between its least and its greatest value.**

Source: derived here. -/
theorem subset_hull (j : ι) : D j ⊆ hull D hD j := fun _ hv =>
  mem_Icc.2 ⟨min'_le _ _ hv, le_max' _ _ hv⟩

/-- **For nonempty finite domains, a domain support of a value is an interval support of it.**

Source: derived here. -/
theorem HasSupport.hasIntervalSupport {m : ι} {v : V} (h : HasSupport C D m v) :
    HasIntervalSupport C D hD m v := by
  obtain ⟨t, ht, hC, hti⟩ := h
  exact ⟨t, fun j => subset_hull j (ht j), hC, hti⟩

/-- **A constraint that is generalized arc consistent, that is, domain consistent, on nonempty
finite domains is range consistent on them.**

Source: derived here. -/
theorem IsGAC.isRangeConsistent (h : IsGAC C D) : IsRangeConsistent C D hD :=
  fun m v hv => (h m v hv).hasIntervalSupport

/-- **A constraint that is range consistent on nonempty finite domains is bounds consistent on
them.**

Source: derived here. -/
theorem IsRangeConsistent.isBoundsConsistent (h : IsRangeConsistent C D hD) :
    IsBoundsConsistent C D hD :=
  fun m => ⟨h m _ (min'_mem _ _), h m _ (max'_mem _ _)⟩

-- An interval is its own hull.
private theorem hull_eq_of_eq_Icc {j : ι} {a b : V} (h : D j = Icc a b) : hull D hD j = D j := by
  have hab : a ≤ b := by
    obtain ⟨x, hx⟩ := hD j
    rw [h, mem_Icc] at hx
    exact hx.1.trans hx.2
  have hmin : (D j).min' (hD j) = a := by
    refine le_antisymm (min'_le _ _ (h ▸ mem_Icc.2 ⟨le_rfl, hab⟩)) ?_
    have hm : (D j).min' (hD j) ∈ Icc a b := by rw [← h]; exact min'_mem _ _
    exact (mem_Icc.1 hm).1
  have hmax : (D j).max' (hD j) = b := by
    refine le_antisymm ?_ (le_max' _ _ (h ▸ mem_Icc.2 ⟨hab, le_rfl⟩))
    have hm : (D j).max' (hD j) ∈ Icc a b := by rw [← h]; exact max'_mem _ _
    exact (mem_Icc.1 hm).2
  rw [hull, hmin, hmax, h]

/-- **Bounds consistency depends on nonempty finite domains only through their least and greatest
values: a constraint is bounds consistent on the intervals between these values exactly when it is
bounds consistent on the domains.**

Source: derived here. -/
theorem isBoundsConsistent_hull_iff (hD' : ∀ j, (hull D hD j).Nonempty) :
    IsBoundsConsistent C (hull D hD) hD' ↔ IsBoundsConsistent C D hD := by
  have hle : ∀ j, (D j).min' (hD j) ≤ (D j).max' (hD j) := fun j => min'_le _ _ (max'_mem _ _)
  have hh : hull (hull D hD) hD' = hull D hD := funext fun j => hull_eq_of_eq_Icc rfl
  have hmin : ∀ j, (hull D hD j).min' (hD' j) = (D j).min' (hD j) := fun j =>
    le_antisymm (min'_le _ _ (mem_Icc.2 ⟨le_rfl, hle j⟩)) (mem_Icc.1 (min'_mem _ (hD' j))).1
  have hmax : ∀ j, (hull D hD j).max' (hD' j) = (D j).max' (hD j) := fun j =>
    le_antisymm (mem_Icc.1 (max'_mem _ (hD' j))).2 (le_max' _ _ (mem_Icc.2 ⟨hle j, le_rfl⟩))
  simp only [IsBoundsConsistent, HasIntervalSupport, hh, hmin, hmax]

/-- **When every domain is a nonempty closed interval, a constraint is range consistent exactly when
it is generalized arc consistent, that is, domain consistent.**

Source: derived here. -/
theorem isRangeConsistent_iff_isGAC (hint : ∀ j, ∃ a b, D j = Icc a b) :
    IsRangeConsistent C D hD ↔ IsGAC C D := by
  have hh : hull D hD = D := funext fun j => by
    obtain ⟨a, b, h⟩ := hint j
    exact hull_eq_of_eq_Icc h
  refine ⟨fun h m v hv => ?_, IsGAC.isRangeConsistent⟩
  have := h m v hv
  unfold HasIntervalSupport at this
  rwa [hh] at this

end Cslib.Algorithms.Lean.ArcConsistency
