/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.CardinalInter
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import MathlibExt.SetTheory.Cardinal.Cofinality.PkappaLambda

/-!
# Normal fine ultrafilters

On the set of subsets of $\lambda$ of cardinality less than $\kappa$, fineness consists of
$\kappa$-completeness and containing all inclusion cones. Normality of a fine ultrafilter can be
expressed using either regressive functions or diagonal intersections.

## References

* Philipp Schlicht, *Lecture notes - Advanced topics in mathematical logic*, University of Bonn,
  May 4, 2016, §1.1, Definitions 1.1.1, 1.1.2, 1.1.4 and 1.1.5, and Lemma 1.1.8 (pp. 1–3).
  For an ultrafilter the positive sets in these notes are exactly the ultrafilter members.
-/

@[expose] public section

open Cardinal Filter Set

namespace MetaMathlibExt

universe u

variable {κ lam : Cardinal.{u}} {U : Ultrafilter (powersetCardLT κ lam)}

/-- **Fine ultrafilter on $P_\kappa(\lambda)$.** For cardinals $\kappa\leq\lambda$, an
ultrafilter $U$ on $P_\kappa(\lambda)$ is fine in Schlicht's convention if the intersection of
fewer than $\kappa$ members of $U$ is in $U$ and, for each $x\in P_\kappa(\lambda)$, the cone
$\{y\in P_\kappa(\lambda):x\subseteq y\}$ is in $U$. Cardinals outside the range
$\kappa\leq\lambda$ do not satisfy this predicate. See Philipp Schlicht, *Lecture notes -
Advanced topics in mathematical logic*, Definitions 1.1.1 and 1.1.2 (p. 1). -/
structure IsFineUltrafilter (U : Ultrafilter (powersetCardLT κ lam)) : Prop where
  /-- The two parameters satisfy $\kappa\leq\lambda$. -/
  card_le : κ ≤ lam
  /-- The ultrafilter is closed under intersections of fewer than $\kappa$ of its members. -/
  complete : CardinalInterFilter U.toFilter (Cardinal.lift.{u + 1} κ)
  /-- The inclusion cone above every member of $P_\kappa(\lambda)$ is in the ultrafilter. -/
  cone_mem : ∀ x : powersetCardLT κ lam, {y : powersetCardLT κ lam | x.val ⊆ y.val} ∈ U

/-- **Normal fine ultrafilter on $P_\kappa(\lambda)$.** For cardinals $\kappa\leq\lambda$, a
fine ultrafilter $U$ on $P_\kappa(\lambda)$ is normal if whenever $X\in U$ and $f:X\to\lambda$
satisfies $f(x)\in x$ for all $x\in X$, some fiber of $f$ is in $U$. Equivalently, $f$ is
constant on a subset of $X$ that belongs to $U$. Fineness includes $\kappa$-completeness.
See Philipp Schlicht, *Lecture notes - Advanced topics in mathematical logic*, Definitions 1.1.4
and 1.1.5 (p. 2), specialized to ultrafilters. -/
structure IsNormalFineUltrafilter (U : Ultrafilter (powersetCardLT κ lam)) : Prop where
  /-- The ultrafilter is fine, including completeness. -/
  fine : IsFineUltrafilter U
  /-- A regressive function on a member of the ultrafilter has a fiber in the ultrafilter. -/
  fiber_mem : ∀ (X : Set (powersetCardLT κ lam)), X ∈ U →
    ∀ f : X → Set.Iio lam.ord, (∀ x, f x ∈ x.val.val) →
      ∃ i, {x | ∃ hx : x ∈ X, f ⟨x, hx⟩ = i} ∈ U

/-- **Diagonal intersections characterize normality.** An ultrafilter $U$ on
$P_\kappa(\lambda)$ is normal fine if and only if it is fine and, for every sequence
$(X_i)_{i<\lambda}$ of members of $U$, the diagonal intersection
$\{x\in P_\kappa(\lambda):\forall i\in x,\ x\in X_i\}$ belongs to $U$.
See Philipp Schlicht, *Lecture notes - Advanced topics in mathematical logic*, Lemma 1.1.8
(pp. 2–3), for the equivalence of the regressive function and diagonal intersection conditions. -/
theorem isNormalFineUltrafilter_iff_diagonal :
    IsNormalFineUltrafilter U ↔ IsFineUltrafilter U ∧
      ∀ X : Set.Iio lam.ord → Set (powersetCardLT κ lam), (∀ i, X i ∈ U) →
        {x | ∀ i ∈ x.val, x ∈ X i} ∈ U := by
  classical
  constructor
  · intro h
    refine ⟨h.fine, fun X hX ↦ ?_⟩
    by_contra hD
    let D : Set (powersetCardLT κ lam) := {x | ¬ ∀ i ∈ x.val, x ∈ X i}
    have hDU : D ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hD
    have hbad (x : D) : ∃ i ∈ x.val.val, x.val ∉ X i := by
      simpa only [D, mem_ofPred_eq, not_forall, exists_prop] using x.property
    choose f hf hfx using hbad
    obtain ⟨i, hi⟩ := h.fiber_mem D hDU f hf
    have hEmpty : {x | ∃ hx : x ∈ D, f ⟨x, hx⟩ = i} ∩ X i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨⟨hx, he⟩, hxXi⟩
      exact hfx ⟨x, hx⟩ (he.symm ▸ hxXi)
    exact U.empty_notMem (hEmpty ▸ inter_mem hi (hX i))
  · rintro ⟨hFine, hDiag⟩
    refine ⟨hFine, fun X hX f hf ↦ ?_⟩
    by_contra! hn
    let F (i : Set.Iio lam.ord) : Set (powersetCardLT κ lam) := {x | ∃ hx : x ∈ X, f ⟨x, hx⟩ = i}
    have hMem (i) : (F i)ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr (hn i)
    obtain ⟨x, hxX, hxD⟩ := U.nonempty_of_mem (inter_mem hX (hDiag (fun i ↦ (F i)ᶜ) hMem))
    exact hxD (f ⟨x, hxX⟩) (hf ⟨x, hxX⟩) ⟨hxX, rfl⟩

end MetaMathlibExt

end
