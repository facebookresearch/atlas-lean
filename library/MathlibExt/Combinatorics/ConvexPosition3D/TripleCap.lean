/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ConvexPosition3D.SignedWedge
import MathlibExt.Combinatorics.ConvexPosition3D.GenericCoordinates
import MathlibExt.Combinatorics.ConvexPosition3D.TwoRegions
import Mathlib.Tactic.FinCases

/-!
# Two alternative protecting sets for a middle group

Generic perturbation preserves all finite strict signs. Shifting the planes inward gives two
closed wedges to which the secant-free selection and cap dichotomy both apply.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set
open scoped Affine
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Form" => Space →ᵃ[ℝ] ℝ

private theorem margin (g : Fin 3 → Form) (s : Finset Space) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ s, ∀ i, g i z ≠ 0 → δ ≤ |g i z| := by
  classical
  let V := (s.biUnion fun z ↦ Finset.univ.image fun i ↦ |g i z|).filter (0 < ·)
  let W := insert 1 V
  have h : W.Nonempty := Finset.insert_nonempty _ _
  refine ⟨W.min' h, ?_, ?_⟩
  · rcases Finset.mem_insert.mp (W.min'_mem h) with he | hm
    · rw [he]; norm_num
    · exact (Finset.mem_filter.mp hm).2
  · intro z hz i hn
    apply W.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,
        abs_pos.mpr hn⟩)

private theorem two_corners {A : Type*} [Fintype A] (u : A → Space) (hu : Function.Injective u)
    (G : Fin 3 → Form) (hi : ∀ i, Function.Injective (G i ∘ u))
    (hg : ∀ i j, i ≠ j → RegularPair u (G i) (G j)) (P Q : Finset Space)
    (hP : ∀ z ∈ P, G 0 z < 0 ∧ 0 < G 1 z ∧ 0 < G 2 z)
    (hQ : ∀ z ∈ Q, G 0 z < 0 ∧ G 1 z < 0 ∧ G 2 z < 0)
    (hc : ∀ x, 0 < G 0 (u x) ∧ G 1 (u x) < 0 ∧ 0 < G 2 (u x)) (a n : ℕ)
    (hsize : ((a + n).choose a ^ 3) ^ 2 < Fintype.card A) :
    HasCap (range u) P a ∨ HasCap (range u) Q a ∨ HasConvex (range u) n := by
  classical
  obtain ⟨δ, hδ, hm⟩ := margin G (P ∪ Q)
  let s : Fin 3 → ℝ := ![-1,1,1]
  let p : Fin 3 → Fin 3 := ![0,2,1]
  let W := signedWedge G id s δ
  let V := signedWedge G p (fun _ ↦ -1) δ
  have sw {z} (hz : z ∈ W) : G 0 z < 0 ∧ 0 < G 1 z ∧ 0 < G 2 z := by
    have h0 : δ ≤ -1 * G 0 z := hz 0
    have h1 : δ ≤ 1 * G 1 z := hz 1
    have h2 : δ ≤ 1 * G 2 z := hz 2
    exact ⟨by linarith, by linarith, by linarith⟩
  have sv {z} (hz : z ∈ V) : G 0 z < 0 ∧ G 1 z < 0 ∧ G 2 z < 0 := by
    have h0 : δ ≤ -1 * G 0 z := hz 0
    have h1 : δ ≤ -1 * G 1 z := hz 2
    have h2 : δ ≤ -1 * G 2 z := hz 1
    exact ⟨by linarith, by linarith, by linarith⟩
  have hpw : (P : Set Space) ⊆ W := by
    intro z hz i
    obtain ⟨h0, h1, h2⟩ := hP z hz
    have h := hm z (Finset.mem_union_left Q hz)
    fin_cases i
    · simpa [s, abs_of_neg h0] using h 0 h0.ne
    · simpa [s, abs_of_pos h1] using h 1 h1.ne'
    · simpa [s, abs_of_pos h2] using h 2 h2.ne'
  have hqv : (Q : Set Space) ⊆ V := by
    intro z hz i
    obtain ⟨h0, h1, h2⟩ := hQ z hz
    have h := hm z (Finset.mem_union_right P hz)
    fin_cases i
    · simpa [p, abs_of_neg h0] using h 0 h0.ne
    · simpa [p, abs_of_neg h2] using h 2 h2.ne
    · simpa [p, abs_of_neg h1] using h 1 h1.ne
  obtain ⟨S, hS, K, hK, hf⟩ := exists_large_secant_free_of_three_separators (G 0) (G 1) (G 2)
    (convex_signedWedge G id s δ) (convex_signedWedge G p (fun _ ↦ -1) δ)
    (fun _ ↦ sw) (fun _ ↦ sv) u hu hc _ hsize
  rcases mem_insert_iff.mp hK with rfl | hK
  · have hneg (x) : s 0 * G 0 (u x) ≤ 0 ∧ s 1 * G 1 (u x) ≤ 0 := by
      simpa [s] using And.intro (hc x).1.le (hc x).2.1.le
    rcases signed_wedge_dichotomy u G hi hg id Function.injective_id s
      (by intro i; fin_cases i <;> norm_num [s]) hδ hneg S hf a n hS with h | h
    · exact Or.inl (h.mono Subset.rfl hpw)
    · exact Or.inr (Or.inr h)
  · obtain rfl := mem_singleton_iff.mp hK
    have hinj : Function.Injective p := by intro i j; fin_cases i <;> fin_cases j <;> decide
    have hneg (x) : -1 * G (p 0) (u x) ≤ 0 ∧ -1 * G (p 1) (u x) ≤ 0 := by
      simpa [p] using And.intro (hc x).1.le (hc x).2.2.le
    rcases signed_wedge_dichotomy u G hi hg p hinj (fun _ ↦ -1) (by simp) hδ hneg S hf a n hS
      with h | h
    · exact Or.inr (Or.inl (h.mono Subset.rfl hqv))
    · exact Or.inr (Or.inr h)

/-- **Two alternatives for a protected cap.** On finite point sets $P,Q$ suppose three affine
functionals have strict signs $(-,+,+)$ and $(-,-,-)$ respectively. On a finite injective
family in general position in three-space let the signs be $(+,-,+)$. If this family has more
than $\binom{a+n}{a}^6$ members, it contains an $a$-point cap protected by $P$ or by $Q$, or
$n$ points in convex position. -/
public theorem protected_cap_alternative {A : Type*} [Fintype A] (u : A → Space)
    (hu : Function.Injective u) (gp : IsGeneralPosition ℝ 3 u) (F : Fin 3 → Form)
    (P Q : Finset Space)
    (sp : ∀ z ∈ P, F 0 z < 0 ∧ 0 < F 1 z ∧ 0 < F 2 z)
    (sq : ∀ z ∈ Q, F 0 z < 0 ∧ F 1 z < 0 ∧ F 2 z < 0)
    (su : ∀ x, 0 < F 0 (u x) ∧ F 1 (u x) < 0 ∧ 0 < F 2 (u x)) (a n : ℕ)
    (hsize : ((a + n).choose a ^ 3) ^ 2 < Fintype.card A) :
    HasCap (range u) P a ∨ HasCap (range u) Q a ∨ HasConvex (range u) n := by
  classical
  let V := (P ∪ Q) ∪ Finset.univ.image u
  obtain ⟨G, hs, hi, hg⟩ := exists_generic_coordinates u hu gp F V
  apply two_corners u hu G hi hg P Q _ _ _ a n hsize
  · intro z hz
    have h (i) := hs i z (Finset.mem_union_left _ (Finset.mem_union_left Q hz))
    exact ⟨(h 0).2 (sp z hz).1, (h 1).1 (sp z hz).2.1, (h 2).1 (sp z hz).2.2⟩
  · intro z hz
    have h (i) := hs i z (Finset.mem_union_left _ (Finset.mem_union_right P hz))
    exact ⟨(h 0).2 (sq z hz).1, (h 1).2 (sq z hz).2.1, (h 2).2 (sq z hz).2.2⟩
  · intro x
    have h (i) := hs i _ (Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ x)))
    exact ⟨(h 0).1 (su x).1, (h 1).2 (su x).2.1, (h 2).1 (su x).2.2⟩

end MathlibExt.Combinatorics.ConvexPosition3D
