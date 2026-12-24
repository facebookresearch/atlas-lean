/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Recognizing a norm metric from one dilation

For a translation-invariant pseudometric on a real vector space, it suffices to check growth
from below at one fixed dilation greater than one, together with boundedness along each
unit parameter segment. Subadditivity and subdivision then force exact homogeneity for all
real scalars. The bound on a segment may depend on its direction; no compatible vector
space topology is assumed.
-/

public section

open Set

namespace NormMetricDilation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem nat_upper (p : AddGroupSeminorm E) (x : E) (n : ℕ) :
    p ((n : ℝ) • x) ≤ n * p x := by
  simpa [Nat.cast_smul_eq_nsmul ℝ, nsmul_eq_mul] using
    Finset.le_sum_of_subadditive (p : E → ℝ) (map_zero p).le (map_add_le_add p)
      (Finset.range n) (fun _ ↦ x)

private theorem pos_upper (p : AddGroupSeminorm E) {a : ℝ} (ha : 1 < a)
    (hg : ∀ y, a * p y ≤ p (a • y)) (x : E) {M : ℝ}
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, p (s • x) ≤ M) {t : ℝ} (ht : 0 ≤ t) : p (t • x) ≤ t * p x := by
  have hpow (n : ℕ) (y : E) : a ^ n * p y ≤ p ((a ^ n) • y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (hg _)
  by_contra! hh
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / (p (t • x) - t * p x)) ha
  have hbig := (div_lt_iff₀ (sub_pos.mpr hh)).mp hn
  let s := a ^ n * t
  let k := ⌊s⌋₊
  have hs : 0 ≤ s := mul_nonneg (pow_nonneg (by linarith) _) ht
  have hk : (k : ℝ) ≤ s := Nat.floor_le hs
  have hrem : s - k ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hk, by linarith [Nat.lt_floor_add_one s]⟩
  have hsplit : s • x = (k : ℝ) • x + (s - k) • x := by rw [← add_smul]; ring_nf
  have hu : p (s • x) ≤ s * p x + M := by
    rw [hsplit]; exact (map_add_le_add p _ _).trans (add_le_add
      ((nat_upper p x k).trans (mul_le_mul_of_nonneg_right hk (apply_nonneg p x))) (hb _ hrem))
  have hlo := hpow n (t • x); rw [← mul_smul] at hlo
  change p ((a ^ n * t) • x) ≤ (a ^ n * t) * p x + M at hu
  linarith only [hlo, hu, hbig]

/-- **Recognizing real seminorms from expansion at one scale.**
Let $p$ be a seminorm of the additive group of a real vector space $E$, and fix $a>1$.
There is a unique real seminorm on $E$ agreeing pointwise with $p$ if and only if
$p(ax)\ge a p(x)$ for all $x$ and $p(tx)$ is bounded above for $0\le t\le1$ for each fixed $x$.
The bound may depend on $x$.

Source: proved here. -/
theorem seminorm_iff (p : AddGroupSeminorm E) {a : ℝ} (ha : 1 < a) :
    (∃! q : Seminorm ℝ E, ∀ x, q x = p x) ↔ (∀ x, a * p x ≤ p (a • x)) ∧
      ∀ x, ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, p (t • x) ≤ M := by
  constructor
  · rintro ⟨q, h, -⟩; simp_rw [← h, map_smul_eq_mul]
    refine ⟨fun x => by rw [Real.norm_of_nonneg (by linarith : 0 ≤ a)], fun x => ⟨q x, ?_⟩⟩
    intro t ht; rw [Real.norm_of_nonneg ht.1]; exact mul_le_of_le_one_left (apply_nonneg _ _) ht.2
  · rintro ⟨hg, hb⟩
    have hle (t : ℝ) (x : E) : p (t • x) ≤ ‖t‖ * p x := by
      obtain ⟨M, hm⟩ := hb x; by_cases ht : 0 ≤ t
      · rw [Real.norm_of_nonneg ht]; exact pos_upper p ha hg x hm ht
      · have H := pos_upper p ha hg x hm (t := -t) (by linarith)
        simpa [Real.norm_eq_abs, abs_of_neg (lt_of_not_ge ht)] using H
    let q := Seminorm.ofSMulLE (p : E → ℝ) (map_zero p) (map_add_le_add p) hle
    refine ⟨q, fun _ => rfl, fun q' hq' => Seminorm.ext fun x => ?_⟩
    exact hq' x

variable [PseudoMetricSpace E]

private def radial (h : ∀ x y v : E, dist (x + v) (y + v) = dist x y) : AddGroupSeminorm E := by
  let : Norm E := ⟨fun x ↦ dist x 0⟩
  let := SeminormedAddCommGroup.ofAddDist (E := E) (fun x ↦ dist_comm x 0)
    (fun x y z ↦ by simpa only [add_comm z] using (h x y z).ge)
  exact normAddGroupSeminorm E

/-- **When a translation-invariant pseudometric is induced by a real seminorm.**
Let $d$ be a translation-invariant pseudometric on a real vector space $E$ and fix $a>1$.
There is a unique real seminorm $q$ with $d(x,y)=q(x-y)$ for every $x,y$ if and only if
$d(ax,0)\ge a d(x,0)$ for every $x$ and each segment $\{tx:0\le t\le1\}$ has bounded
distance from zero. No continuity of scalar multiplication for $d$ is assumed.

Source: proved here. -/
theorem pseudometric_iff (h : ∀ x y v : E, dist (x + v) (y + v) = dist x y) {a : ℝ} (ha : 1 < a) :
    (∃! q : Seminorm ℝ E, ∀ x y, dist x y = q (x - y)) ↔
      (∀ x : E, a * dist x 0 ≤ dist (a • x) 0) ∧
      ∀ x : E, ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, dist (t • x) 0 ≤ M := by
  refine Iff.trans ?_ (seminorm_iff (radial h) ha)
  apply existsUnique_congr; intro q; constructor
  · intro H x; change q x = dist x 0; simpa only [sub_zero] using (H x 0).symm
  · intro H x y; rw [H]; change dist x y = dist (x - y) 0
    simpa [sub_eq_add_neg] using (h x y (-y)).symm

end NormMetricDilation
