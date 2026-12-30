/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Valuation.ValuationRing

/-! # Division in a prime ideal of a valuation domain -/

namespace PrimeDivision

variable {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]

/-- **Elements outside a prime of a valuation domain divide that prime.** Let $V$ be a valuation
domain with fraction field $K$, and let $P$ be a prime ideal of $V$. For $s \notin P$ and
$x \in P$, there is a $y \in P$ with $sy = x$ whose image in $K$ is $x/s$.

The ideal calculation is derived here. The reference is background for the localization
formula for complete integral closure.

Source: [R. Gilmer, *On complete integral closure and Archimedean valuation domains*
(p. 378, first paragraph)][gilmer1996complete] (not read; unverified). -/
public lemma fraction {K : Type*} [Field K] [Algebra V K] [IsFractionRing V K]
    (P : Ideal V) (hp : P.IsPrime) {s x : V} (hs : s ∉ P) (hx : x ∈ P) :
    ∃ y ∈ P, s * y = x ∧ algebraMap V K y = algebraMap V K x / algebraMap V K s := by
  have hs₀ : s ≠ 0 := fun h => hs (h.symm ▸ P.zero_mem)
  have hsK : algebraMap V K s ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp hs₀
  obtain ⟨y, rfl⟩ := (ValuationRing.dvd_total s x).resolve_right fun h => hs (P.mem_of_dvd h hx)
  refine ⟨y, (hp.mem_or_mem hx).resolve_left hs, rfl, (eq_div_iff hsK).mpr ?_⟩
  rw [map_mul, mul_comm]

/-- **Multiplication outside a prime of a valuation domain.** For a prime ideal $P$ of a
valuation domain $V$ and $s \in V \setminus P$, the image $\{su : u \in P\}$ equals $P$.

Source: derived here from the fraction statement. -/
public lemma image_mul_eq (P : Ideal V) (hp : P.IsPrime) {s : V} (hs : s ∉ P) :
    (fun u => s * u) '' (P : Set V) = (P : Set V) := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ hu => P.mul_mem_left s hu) ?_
  intro x hx
  obtain ⟨y, hy, hxy, -⟩ := fraction (K := FractionRing V) P hp hs hx
  exact ⟨y, hy, hxy⟩

end PrimeDivision
