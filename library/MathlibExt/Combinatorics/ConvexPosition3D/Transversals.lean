/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ConvexPosition3D.SimultaneousCuts
import Mathlib.Analysis.Convex.Radon
import Mathlib.Data.Fintype.BigOperators

/-!
# General-position transversals of large convex groups

Prescribing every dichotomy of every $d+1$ groups ensures affine independence even when the
selected points range over the entire convex hulls of the retained groups.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set
open scoped InnerProductSpace

private theorem independent_of_separators {E I : Type*} [AddCommGroup E] [Module ℝ E]
    (q : I → E) (h : ∀ S : Set I, ∃ (f : E →ᵃ[ℝ] ℝ) (b : ℝ),
      (∀ i ∈ S, f (q i) < b) ∧ ∀ i ∉ S, b < f (q i)) : AffineIndependent ℝ q := by
  by_contra hn
  obtain ⟨S, z, hlo, hhi⟩ := Convex.radon_partition hn
  obtain ⟨f, b, hS, hC⟩ := h S
  have hz : f z < b := convexHull_min (by rintro _ ⟨i, hi, rfl⟩; exact hS i hi)
    ((convex_Iio (𝕜 := ℝ) b).affine_preimage f) hlo
  exact hz.asymm (convexHull_min (by rintro _ ⟨i, hi, rfl⟩; exact hC i hi)
    ((convex_Ioi (𝕜 := ℝ) b).affine_preimage f) hhi)

/-- **Large groups with independent convex-hull transversals.** In $\mathbb R^d$, $d>0$, let
finitely many indexed groups each consist of $N$ points in general position within the group.
Let $m\ge d$ and let $r$ count the ways of selecting $d+1$ distinct ordered group indices and
labeling each lower or upper. If $N\ge(2(d+1))^r m$, one can retain $m$ indices in each group
so that any choice of one point from each of $d+1$ distinct retained convex hulls is affinely
independent. -/
public theorem exists_independent_transversals {I : Type*} [Fintype I] {d N : ℕ} (hd : 0 < d)
    (p : I → Fin N → EuclideanSpace ℝ (Fin d)) (gp : ∀ i, IsGeneralPosition ℝ d (p i))
    (m : ℕ) (hm : d ≤ m)
    (hN : (2 * (d + 1)) ^ Fintype.card ((Fin (d + 1) ↪ I) × (Fin (d + 1) → Bool)) * m ≤ N) :
    ∃ e : I → Fin m ↪ Fin N, ∀ s : Fin (d + 1) ↪ I, ∀ q : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      (∀ i, q i ∈ convexHull ℝ (range (p (s i) ∘ e (s i)))) → AffineIndependent ℝ q := by
  classical
  obtain ⟨e, he⟩ := exists_simultaneous_cuts hd p gp Prod.fst Prod.snd Finset.univ m hm
    (by simpa using hN)
  refine ⟨e, fun s q hq ↦ independent_of_separators q ?_⟩
  intro S
  let mark (i : Fin (d + 1)) : Bool := decide (i ∈ S)
  obtain ⟨v, _, b, h⟩ := he (s, mark) (Finset.mem_univ _)
  let f := ((innerₛₗ ℝ) v).toAffineMap
  refine ⟨f, b, ?_, ?_⟩
  · intro i hi
    refine convexHull_min ?_ ((convex_Iio (𝕜 := ℝ) b).affine_preimage f) (hq i)
    rintro _ ⟨a, rfl⟩
    exact (by simpa [mark, hi] using h i a : ⟪v, p (s i) (e (s i) a)⟫_ℝ < b)
  · intro i hi
    refine convexHull_min ?_ ((convex_Ioi (𝕜 := ℝ) b).affine_preimage f) (hq i)
    rintro _ ⟨a, rfl⟩
    exact (by simpa [mark, hi] using h i a : b < ⟪v, p (s i) (e (s i) a)⟫_ℝ)

end MathlibExt.Combinatorics.ConvexPosition3D
