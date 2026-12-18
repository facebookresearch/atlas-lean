/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.AffineOrderEquivalence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Tests of affine functionals and weak order preservation

## Main results

The examples use `Domains.Economics.AffineOrderEquivalence.affineOrderEquivalence`
to recover positive and zero slopes on the unbounded real line, handle a constant first utility,
identify equal utility fibers in the real plane, reject a negative slope, and allow a function
whose affinity holds only on the specified interval.

## References

Source: T. Sarver, "Anticipating regret: why fewer options may be better",
Econometrica 76(2) (2008), 263–305, https://doi.org/10.1111/j.1468-0262.2008.00834.x,
Appendix C.1, Lemma 14 (p. 295). The source cites Ghirardato, Maccheroni and
Marinacci (2004), Corollary B.3, for the proof.
-/

namespace DomainsTest.Economics.AffineOrderEquivalence

open Domains.Economics.AffineOrderEquivalence

example : ∃ α β : ℝ, 0 ≤ α ∧ (∀ x : ℝ, 3 * x - 2 = α * x + β) ∧
    α = 3 ∧ β = -2 := by
  have h := (affineOrderEquivalence Set.univ convex_univ Set.univ_nonempty
    (fun x : ℝ => x) (fun x => 3 * x - 2)
    (by intros; rfl) (by intros; simp only [smul_eq_mul]; ring)).mpr
    (by intro x _ y _ hxy; linarith)
  obtain ⟨α, β, hα, hrep⟩ := h
  have h0 := hrep 0 (Set.mem_univ _)
  have h1 := hrep 1 (Set.mem_univ _)
  refine ⟨α, β, hα, fun x => hrep x (Set.mem_univ _), ?_, ?_⟩ <;>
    linarith only [h0, h1]

example : ∃ α β : ℝ, 0 ≤ α ∧ (∀ x : ℝ, -5 = α * x + β) ∧
    α = 0 ∧ β = -5 := by
  have h := (affineOrderEquivalence Set.univ convex_univ Set.univ_nonempty
    (fun x : ℝ => x) (fun _ => -5)
    (by intros; rfl) (by intros; ring)).mpr
    (by intros; exact le_rfl)
  obtain ⟨α, β, hα, hrep⟩ := h
  have h0 := hrep 0 (Set.mem_univ _)
  have h1 := hrep 1 (Set.mem_univ _)
  refine ⟨α, β, hα, fun x => hrep x (Set.mem_univ _), ?_, ?_⟩ <;>
    linarith only [h0, h1]

example : ∃ α β : ℝ, 0 ≤ α ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1,
    (fun _ : ℝ => 2) x = α * (fun _ : ℝ => 7) x + β := by
  apply (affineOrderEquivalence (Set.Icc (0 : ℝ) 1) (convex_Icc _ _)
    ⟨0, by constructor <;> norm_num⟩ (fun _ => 7) (fun _ => 2)
    (by intros; ring) (by intros; ring)).mpr
  intros
  exact le_rfl

example (v : ℝ × ℝ → ℝ)
    (hv : ∀ x ∈ Set.univ, ∀ y ∈ Set.univ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      v (t • x + (1 - t) • y) = t * v x + (1 - t) * v y)
    (ho : ∀ x y : ℝ × ℝ, y.1 ≤ x.1 → v y ≤ v x) :
    v (2, 3) = v (2, -7) := by
  obtain ⟨α, β, _, hrep⟩ :=
    (affineOrderEquivalence Set.univ convex_univ Set.univ_nonempty
      (fun x : ℝ × ℝ => x.1) v (by intros; rfl) hv).mpr
      (fun x _ y _ hxy => ho x y hxy)
  rw [hrep _ (Set.mem_univ _), hrep _ (Set.mem_univ _)]

example : ¬ ∃ α β : ℝ, 0 ≤ α ∧ ∀ x ∈ (Set.univ : Set ℝ),
    -x = α * x + β := by
  intro h
  have ho := (affineOrderEquivalence Set.univ convex_univ Set.univ_nonempty
    (fun x : ℝ => x) (fun x => -x)
    (by intros; rfl) (by intros; simp only [smul_eq_mul]; ring)).mp h
  have hbad := ho 1 (Set.mem_univ _) 0 (Set.mem_univ _) (by norm_num)
  norm_num at hbad

example : ∃ α β : ℝ, 0 ≤ α ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1,
    (if x ∈ Set.Icc (0 : ℝ) 1 then 3 * x - 2 else x * x) = α * x + β := by
  let s := Set.Icc (0 : ℝ) 1
  have hs : Convex ℝ s := convex_Icc _ _
  apply (affineOrderEquivalence s hs ⟨0, by constructor <;> norm_num⟩
    (fun x : ℝ => x) (fun x => if x ∈ s then 3 * x - 2 else x * x)
    (by intros; rfl) ?_).mpr
  · intro x hx y hy hxy
    simp only [ite_eq_left hx, ite_eq_left hy]
    linarith
  · intro x hx y hy t ht0 ht1
    have hm : t • x + (1 - t) • y ∈ s :=
      (convex_iff_add_mem.mp hs) hx hy ht0 (sub_nonneg.mpr ht1) (by ring)
    change (if t • x + (1 - t) • y ∈ s then 3 * (t • x + (1 - t) • y) - 2
      else (t • x + (1 - t) • y) * (t • x + (1 - t) • y)) =
      t * (if x ∈ s then 3 * x - 2 else x * x) +
        (1 - t) * (if y ∈ s then 3 * y - 2 else y * y)
    rw [ite_eq_left hm, ite_eq_left hx, ite_eq_left hy]
    simp only [smul_eq_mul]
    ring

end DomainsTest.Economics.AffineOrderEquivalence
