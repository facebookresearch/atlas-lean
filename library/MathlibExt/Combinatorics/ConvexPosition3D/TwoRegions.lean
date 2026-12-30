/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import MathlibExt.Combinatorics.ConvexPosition3D.ProjectedAntichain
import MathlibExt.Combinatorics.ConvexPosition3D.WedgeSeparation

/-!
# Extracting a secant-free subset for one of two protecting regions

With a strict margin on either side of each defining plane, a secant through the middle group
cannot meet both protecting regions. Applying the two-order bound gives the square-root gain.

## References

* [C. Pohoata and D. Zakharov, *Convex polytopes from fewer points* (arXiv:2208.04878v1,
  §3, the coloring after Proposition 3.1)][pohoataZakharov2025convex].
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set
open scoped Affine

/-- **Two protecting regions give a large secant-free subset.** Let $f,g,h$ be real affine
functionals. On the convex sets $P,Q$ their signs are respectively $(-,+,+)$ and $(-,-,-)$.
On the injectively indexed finite points $u_i$ the signs are $(+,-,+)$. If there are more
than $k^2$ points, some set of more than $k$ indices has every secant missing $P$, or every
secant missing $Q$. All sign inequalities are strict. -/
public theorem exists_large_secant_free_of_three_separators {E A : Type*} [Fintype A]
    [AddCommGroup E] [Module ℝ E] (f g h : E →ᵃ[ℝ] ℝ) {P Q : Set E} (hP : Convex ℝ P)
    (hQ : Convex ℝ Q) (sp : ∀ z ∈ P, f z < 0 ∧ 0 < g z ∧ 0 < h z)
    (sq : ∀ z ∈ Q, f z < 0 ∧ g z < 0 ∧ h z < 0) (u : A → E) (hu : Function.Injective u)
    (su : ∀ a, 0 < f (u a) ∧ g (u a) < 0 ∧ 0 < h (u a)) (k : ℕ) (hk : k ^ 2 < Fintype.card A) :
    ∃ S : Finset A, k < S.card ∧ ∃ K ∈ ({P, Q} : Set (Set E)), (S : Set A).Pairwise fun x y ↦
      Disjoint (line[ℝ, u x, u y] : Set E) K := by
  classical
  let K (i : Bool) := if i then P else Q
  obtain ⟨i, S, hs, hfree⟩ := exists_large_secant_free_projection (fun _ : Bool ↦ u) (fun _ ↦ hu)
    K (fun i ↦ by cases i <;> simp [K, hP, hQ]) (fun _ ↦ f) (fun _ ↦ 0)
    (fun i z hz ↦ by cases i <;> first | exact (sp z hz).1 | exact (sq z hz).1)
    (fun _ x ↦ (su x).1.le) k (by simpa using hk) (by
      intro x y _
      by_cases hp : Disjoint (line[ℝ, u x, u y] : Set E) P
      · exact ⟨true, hp⟩
      refine ⟨false, ?_⟩
      change Disjoint _ Q
      by_contra hq
      obtain ⟨z, hzl, hzp⟩ := Set.not_disjoint_iff.mp hp
      obtain ⟨w, hwl, hwq⟩ := Set.not_disjoint_iff.mp hq
      have hn := not_collinear_of_three_separators f g h (sp z hzp) (sq w hwq)
        (S := {u x}) (fun a ha ↦ mem_singleton_iff.mp ha ▸ su x)
        (subset_convexHull ℝ _ (mem_singleton (u x)))
      exact hn (collinear_triple_of_mem_affineSpan_pair hzl hwl (left_mem_affineSpan_pair ..)))
  exact ⟨S, hs, K i, by cases i <;> simp [K], hfree⟩

end MathlibExt.Combinatorics.ConvexPosition3D
