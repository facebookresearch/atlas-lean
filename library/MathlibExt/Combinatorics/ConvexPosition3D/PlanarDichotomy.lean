/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Basic.Real.Basic
import MathlibExt.Combinatorics.ConvexPosition3D.ProtectedCup
import MathlibExt.Combinatorics.ConvexPosition3D.QuadrantLine
import MathlibExt.Combinatorics.ConvexPosition3D.TurnEnumeration
import Mathlib.Tactic.Linarith

/-!
# A planar cap facing a quadrant or an unprotected convex set

Increasing edge slopes expose the interior vertices toward the quadrant. Reversing the order
and negating both coordinates treats the other turn color. Discarding the endpoints avoids any
extra condition on their supporting lines.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set
open scoped Affine

private noncomputable def rise {A : Type*} (x y : A → ℝ) (i j : A) : ℝ := (y j - y i) / (x j - x i)

private theorem rise_symm {A : Type*} (x y : A → ℝ) (i j : A) : rise x y j i = rise x y i j := by
  simp only [rise, ← neg_sub (y j) (y i), ← neg_sub (x j) (x i), neg_div_neg_eq]

private theorem extract_path {A E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : A → E) (X Y : E →ᵃ[ℝ] ℝ) (P : Set E) {D : A → A → Prop} {T : A → A → A → Prop}
    (hx : ∀ i j, D i j → X (v i) < X (v j))
    (ht : ∀ i j k, D i j → D j k → T i j k →
      rise (X ∘ v) (Y ∘ v) i j < rise (X ∘ v) (Y ∘ v) j k)
    (hp : ∀ i j, D i j → ∀ z ∈ P,
      Y (v i) - rise (X ∘ v) (Y ∘ v) i j * X (v i) < Y z - rise (X ∘ v) (Y ∘ v) i j * X z)
    {n : ℕ} {a b : A} (h : TurnPath univ D T n a b) :
    ∃ S : Finset E, (S : Set E) ⊆ range v ∧ S.card = n ∧
      ∀ z ∈ S, z ∉ convexHull ℝ (P ∪ ((S : Set E) \ {z})) := by
  obtain ⟨w, _, _, _, hD, hT⟩ := h.exists_enumeration
  let s (j : ℕ) := rise (X ∘ v) (Y ∘ v) (w j) (w (j + 1))
  obtain ⟨S, hsize, hmem, hcap⟩ := protected_interior_of_cup (v ∘ w) X Y P s
    (fun j hj ↦ hx _ _ (hD j hj))
    (fun j hj ↦ ht _ _ _ (hD j hj.le) (hD _ hj) (hT j hj))
    (fun j hj ↦ (div_mul_cancel₀ _ (sub_ne_zero.mpr (hx _ _ (hD j hj)).ne')).symm)
    (fun j hj ↦ hp _ _ (hD j hj))
  refine ⟨S, ?_, hsize, hcap⟩
  intro z hz
  obtain ⟨j, _, rfl⟩ := hmem _ hz
  exact mem_range_self _

/-- **Protected cap or convex subset from a planar projection.** Let $N$ points in a real
vector space have projected coordinates $(x_i,y_i)$ under two affine functionals, with
$x_0<\cdots<x_{N-1}$ and distinct adjacent secant slopes in every increasing triple. Suppose
every line through two projected points misses the closed positive quadrant, which contains
the projection of $P$. If $N>\binom{a+b}{a}$, the original points contain either $a$ points
none in the convex hull of $P$ and the other selected points, or $b$ points in convex position.
-/
public theorem protected_or_convex_of_quadrant_projection {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} (v : Fin N → E) (X Y : E →ᵃ[ℝ] ℝ) (P : Set E) (hP : ∀ z ∈ P, 0 ≤ X z ∧ 0 ≤ Y z)
    (hx : StrictMono (X ∘ v)) (hGP : ∀ i j k, i < j → j < k →
      (Y (v j) - Y (v i)) / (X (v j) - X (v i)) ≠ (Y (v k) - Y (v j)) / (X (v k) - X (v j)))
    (hline : ∀ i j, i < j → Disjoint
      (line[ℝ, (X (v i), Y (v i)), (X (v j), Y (v j))] : Set (ℝ × ℝ)) (Ici 0 ×ˢ Ici 0))
    (a b : ℕ) (hN : (a + b).choose a < N) :
    (∃ S : Finset E, (S : Set E) ⊆ range v ∧ S.card = a ∧
      ∀ z ∈ S, z ∉ convexHull ℝ (P ∪ ((S : Set E) \ {z}))) ∨
    ∃ S : Finset E, (S : Set E) ⊆ range v ∧ S.card = b ∧ ConvexIndependent ℝ ((↑) : S → E) := by
  classical
  let s := rise (X ∘ v) (Y ∘ v)
  let T (i j k : Fin N) := s i j < s j k
  rcases exists_monochromatic_turn_path T a b Finset.univ (by simpa using hN) with
    ⟨i, j, hred⟩ | ⟨i, j, hblue⟩
  · apply Or.inl
    apply extract_path v X Y P (D := (· < ·)) (T := T) (fun _ _ h ↦ hx h) (fun _ _ _ _ _ h ↦ h)
      _ (by simpa using hred : TurnPath univ (· < ·) T a i j)
    intro i j hij z hz
    obtain ⟨hs, hb⟩ := slope_intercept_of_misses_quadrant (hx hij) (hline i j hij)
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg hs (hP z hz).1
    exact hb.trans_le (sub_nonneg.mpr (hnonpos.trans (hP z hz).2))
  · apply Or.inr
    have hrev (i j) : rise ((-X) ∘ v) ((-Y) ∘ v) i j = s j i := by
      change (-Y (v j) - -Y (v i)) / (-X (v j) - -X (v i)) = _
      rw [neg_sub_neg, neg_sub_neg]
      rfl
    obtain ⟨S, hS, hcard, hcap⟩ := extract_path v (-X) (-Y) ∅ (D := (· > ·))
      (T := fun i j k ↦ ¬ T k j i) (fun _ _ h ↦ neg_lt_neg (hx h)) (by
        intro i j k hij hjk hn
        rw [hrev, hrev]
        exact lt_of_le_of_ne (not_lt.mp hn) (Ne.symm (hGP k j i hjk hij)))
      (by simp) (by simpa using hblue : TurnPath univ (· > ·) (fun i j k ↦ ¬ T k j i) b i j)
    exact ⟨S, hS, hcard, convexIndependent_set_iff_notMem_convexHull_sdiff.mpr
      (by simpa using hcap)⟩

end MathlibExt.Combinatorics.ConvexPosition3D
