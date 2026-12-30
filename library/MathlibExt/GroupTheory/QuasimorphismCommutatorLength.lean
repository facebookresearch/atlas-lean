/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.QuasimorphismDefect
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic

/-!
# Quasimorphisms bound commutator length from below

If a quasimorphism is unbounded on the positive powers of an element, then those powers are not
all products of a bounded number of commutators.
-/

namespace MathlibExt.GroupTheory.QuasimorphismDefectWanted

open scoped ENNReal

public theorem isQuasimorphism_iff {G : Type*} [Group G] {φ : G → ℝ} :
    IsQuasimorphism φ ↔ ∃ C : ℝ, ∀ g h, |φ (g * h) - φ g - φ h| ≤ C := by
  constructor
  · intro hφ
    refine ⟨(quasimorphismDefect φ).toReal, fun g h => ?_⟩
    exact (ENNReal.ofReal_le_iff_le_toReal (ne_of_lt hφ)).1
      (le_iSup₂ (f := fun g h => ENNReal.ofReal |φ (g * h) - φ g - φ h|) g h)
  · rintro ⟨C, hC⟩
    exact (iSup₂_le fun g h => ENNReal.ofReal_le_ofReal (hC g h)).trans_lt ENNReal.ofReal_lt_top

/-- **Unbounded commutator length from a quasimorphism.** Let $\varphi$ be a quasimorphism on a
group $G$, that is a function $\varphi \colon G \to \mathbb{R}$ for which
$|\varphi(gh) - \varphi(g) - \varphi(h)|$ is bounded. Let $f \in G$. If the numbers $\varphi(f^m)$,
for natural numbers $m$, are not bounded above, then for every natural number $k$ there is a natural
number $m$ such that $f^m$ is not a product of at most $k$ commutators $xyx^{-1}y^{-1}$ of elements
of $G$. -/
public theorem IsQuasimorphism.exists_pow_not_prod_commutators {G : Type*} [Group G] {φ : G → ℝ}
    (hφ : IsQuasimorphism φ) {f : G} (hf : ∀ R : ℝ, ∃ m : ℕ, R < φ (f ^ m)) (k : ℕ) :
    ∃ m : ℕ, ∀ l : List (G × G), l.length ≤ k →
      (l.map fun q => q.1 * q.2 * q.1⁻¹ * q.2⁻¹).prod ≠ f ^ m := by
  obtain ⟨C, hφ⟩ := isQuasimorphism_iff.1 hφ
  have h1 : |φ 1| ≤ C := by
    have := hφ 1 1
    rw [mul_one, show φ 1 - φ 1 - φ 1 = -φ 1 by ring, abs_neg] at this
    exact this
  have hC : 0 ≤ C := (abs_nonneg _).trans h1
  have hinv : ∀ g, |φ g + φ g⁻¹| ≤ 2 * C := by
    intro g
    have h2 := abs_le.1 (hφ g g⁻¹)
    rw [mul_inv_cancel] at h2
    have h3 := abs_le.1 h1
    rw [abs_le]
    constructor <;> linarith
  have hcomm : ∀ a b, |φ (a * b * a⁻¹ * b⁻¹)| ≤ 7 * C := by
    intro a b
    have h2 := abs_le.1 (hφ (a * b * a⁻¹) b⁻¹)
    have h3 := abs_le.1 (hφ (a * b) a⁻¹)
    have h4 := abs_le.1 (hφ a b)
    have h5 := abs_le.1 (hinv a)
    have h6 := abs_le.1 (hinv b)
    rw [abs_le]
    constructor <;> linarith
  have hprod : ∀ l : List (G × G),
      |φ (l.map fun q => q.1 * q.2 * q.1⁻¹ * q.2⁻¹).prod| ≤ l.length * (8 * C) + C := by
    intro l
    induction l with
    | nil => simpa using h1
    | cons q l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons]
      have h2 := abs_le.1 (hφ (q.1 * q.2 * q.1⁻¹ * q.2⁻¹)
        (l.map fun q => q.1 * q.2 * q.1⁻¹ * q.2⁻¹).prod)
      have h3 := abs_le.1 (hcomm q.1 q.2)
      have h4 := abs_le.1 ih
      push_cast
      rw [abs_le]
      constructor <;> linarith
  obtain ⟨m, hm⟩ := hf (k * (8 * C) + C)
  refine ⟨m, fun l hl he => ?_⟩
  have h2 := abs_le.1 (hprod l)
  rw [he] at h2
  have h3 : (l.length : ℝ) * (8 * C) ≤ k * (8 * C) := by
    gcongr
  linarith

end MathlibExt.GroupTheory.QuasimorphismDefectWanted
