/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ConvexPosition3D.CupsCaps

/-!
# Enumerating a monochromatic turn path

The first $n+2$ values enumerate the vertices in traversal order, with every consecutive pair
and triple satisfying the respective path relation.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

/-- **Enumeration of a turn path.** A path of $n$ turns ending at $x,y$ admits an enumeration
$u_0,\ldots,u_{n+1}$, all in its vertex set, with $u_n=x$, $u_{n+1}=y$. Its successive pairs
and triples satisfy the given relations; values beyond this prefix are unspecified. -/
public theorem TurnPath.exists_enumeration {A : Type*} {S : Set A} {D : A → A → Prop}
    {T : A → A → A → Prop} {n : ℕ} {x y : A} (h : TurnPath S D T n x y) :
    ∃ u : ℕ → A, u n = x ∧ u (n + 1) = y ∧ (∀ i ≤ n + 1, u i ∈ S) ∧
      (∀ i ≤ n, D (u i) (u (i + 1))) ∧ ∀ i < n, T (u i) (u (i + 1)) (u (i + 2)) := by
  induction h with
  | @pair x y hx hy hxy =>
    refine ⟨fun i ↦ if i = 0 then x else y, by simp, by simp, ?_, ?_, by simp⟩
    · intro i _
      by_cases hi : i = 0 <;> simp [hi, hx, hy]
    · simpa using hxy
  | @extend n x y z path hz hyz ht ih =>
    obtain ⟨u, hn, hn1, hm, hp, hc⟩ := ih
    let w (i : ℕ) := if i ≤ n + 1 then u i else z
    have hw {i : ℕ} (hi : i ≤ n + 1) : w i = u i := ite_eq_left hi
    have hlast : w (n + 2) = z := by simp [w]
    refine ⟨w, (hw le_rfl).trans hn1, hlast, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hi' : i ≤ n + 1
      · exact hw hi' ▸ hm i hi'
      · have he : i = n + 2 := by omega
        simpa [he, hlast] using hz
    · intro i hi
      by_cases hj : i ≤ n
      · simpa only [hw (by omega : i ≤ n + 1), hw (by omega : i + 1 ≤ n + 1)] using hp i hj
      · have he : i = n + 1 := by omega
        simpa only [he, hw le_rfl, hn1, hlast] using hyz
    · intro i hi
      by_cases hj : i < n
      · simpa only [hw (by omega : i ≤ n + 1), hw (by omega : i + 1 ≤ n + 1),
          hw (by omega : i + 2 ≤ n + 1)] using hc i hj
      · have he : i = n := by omega
        simpa only [he, hw (by omega : n ≤ n + 1), hw le_rfl, hn, hn1, hlast] using ht

end MathlibExt.Combinatorics.ConvexPosition3D
