/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.QuasimorphismDefect
public import Mathlib.Algebra.Group.Action.Defs
import MathlibExt.GroupTheory.ProjectionComplex.Reconstruction
import MathlibExt.GroupTheory.QuasimorphismCommutatorLength
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic

/-!
# Quasimorphisms from signed projection systems

A signed projection system for an action of a group on an index set assigns to each index a coarse
line and to each other index a real coordinate on that line. The coordinate differences satisfy the
projection axioms of `ProjectionComplex.ProjectionAxioms`, and the group preserves them, with their
signs, up to a constant. If an element of the group translates along one of the lines, then some
quasimorphism of the group is unbounded on its powers.
-/

namespace ProjectionComplex

open MathlibExt.GroupTheory.QuasimorphismDefectWanted
open scoped ENNReal NNReal

@[expose] public section

/-- **Signed projection system.** Let a group $G$ act on a set $I$, let $x_0 \in I$ and let
$\theta \ge 0$ be a real number. A signed projection system is a family of real numbers $p_y(x)$ for
$x, y \in I$, where $p_y(x)$ is seen as the coordinate of the projection of $x$ to a line indexed by
$y$, with the following properties.

* For $g \in G$ and $x, z \ne y$, the differences $p_{gy}(gx) - p_{gy}(gz)$ and $p_y(x) - p_y(z)$
  differ by at most $\theta$.
* For pairwise distinct $x$, $y$ and $z$, if $|p_y(x) - p_y(z)| > \theta$, then
  $|p_x(y) - p_x(z)| \le \theta$.
* For all $x$ and $z$, only finitely many $y$ different from both satisfy
  $|p_y(x) - p_y(z)| > \theta$.
* For $g \in G$, the function $p_{gx_0}$ is constant. -/
structure SignedProjectionSystem (G : Type*) {I : Type*} [Group G] [MulAction G I]
    (p : I → I → ℝ) (θ : ℝ) (x₀ : I) : Prop where
  nonneg : 0 ≤ θ
  coarse_smul : ∀ (g : G) y x z, x ≠ y → z ≠ y →
    |(p (g • y) (g • x) - p (g • y) (g • z)) - (p y x - p y z)| ≤ θ
  behrstock : ∀ y x z, x ≠ y → z ≠ y → x ≠ z →
    θ < |p y x - p y z| → |p x y - p x z| ≤ θ
  finite : ∀ x z, {y | y ≠ x ∧ y ≠ z ∧ θ < |p y x - p y z|}.Finite
  base : ∀ (g : G) x z, p (g • x₀) x = p (g • x₀) z

end

namespace SignedProjectionSystem

variable {G : Type*} {I : Type*} [Group G] [MulAction G I] {p : I → I → ℝ} {θ : ℝ} {x₀ : I}

/-- Exact invariant projection distances on a signed projection system: they satisfy the strong
projection axioms and agree with the coordinate differences up to a constant. -/
private theorem exists_strong_distance (h : SignedProjectionSystem G p θ x₀) :
    ∃ (D : I → I → I → ℝ) (t : ℝ), 0 ≤ t ∧ θ ≤ t ∧
      (∀ y x z, x ≠ y → z ≠ y → D y x z = D y z x) ∧
      (∀ y x z w, x ≠ y → z ≠ y → w ≠ y → D y x w ≤ D y x z + D y z w) ∧
      (∀ y x z, x ≠ y → z ≠ y → x ≠ z → t < D y x z → ∀ w, w ≠ z → D z x w = D z y w) ∧
      (∀ y x, x ≠ y → D y x x ≤ t) ∧
      (∀ x z, {y | y ≠ x ∧ y ≠ z ∧ t < D y x z}.Finite) ∧
      (∀ y x z, x ≠ y → z ≠ y → abs (D y x z - |p y x - p y z|) ≤ t) ∧
      (∀ (g : G) y x z, x ≠ y → z ≠ y → D (g • y) (g • x) (g • z) = D y x z) := by
  classical
  have hθ := h.nonneg
  -- the invariant coarse distance
  let q : I → I → I → ℝ≥0∞ := fun y x z =>
    ⨆ g : G, ENNReal.ofReal |p (g • y) (g • x) - p (g • y) (g • z)|
  have hqle : ∀ y x z, x ≠ y → z ≠ y →
      q y x z ≤ ENNReal.ofReal (|p y x - p y z| + θ) := by
    intro y x z hx hz
    refine iSup_le fun g => ENNReal.ofReal_le_ofReal ?_
    have h1 := h.coarse_smul g y x z hx hz
    have h2 := abs_sub_abs_le_abs_sub (p (g • y) (g • x) - p (g • y) (g • z)) (p y x - p y z)
    linarith
  have hleq : ∀ y x z, ENNReal.ofReal |p y x - p y z| ≤ q y x z := by
    intro y x z
    have := le_iSup (fun g : G => ENNReal.ofReal |p (g • y) (g • x) - p (g • y) (g • z)|) 1
    simpa using this
  let θ' : ℝ≥0 := ⟨2 * θ, by positivity⟩
  have hθ' : (θ' : ℝ≥0∞) = ENNReal.ofReal (2 * θ) := by
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (by positivity)]
    rfl
  have hbig : ∀ y x z, x ≠ y → z ≠ y → (θ' : ℝ≥0∞) < q y x z → θ < |p y x - p y z| := by
    intro y x z hx hz hlt
    by_contra hcon
    push Not at hcon
    refine absurd hlt (not_lt.2 ((hqle y x z hx hz).trans ?_))
    rw [hθ']
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hax : ProjectionAxioms q (θ' : ℝ≥0∞) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro y x _
      simp [q]
    · intro y x z hx hz hxz hlt
      have h1 := h.behrstock y x z hx hz hxz (hbig y x z hx hz hlt)
      refine (hqle x y z hx.symm hxz.symm).trans ?_
      rw [hθ']
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · intro x z
      refine (h.finite x z).subset ?_
      rintro y ⟨h1, h2, h3⟩
      exact ⟨h1, h2, hbig y x z h1.symm h2.symm h3⟩
    · intro y x z _ _
      simp only [q]
      congr 1
      funext g
      rw [abs_sub_comm]
    · intro y x z w _ _ _
      refine iSup_le fun g => ?_
      refine le_trans ?_ (add_le_add
        (le_iSup (fun g : G => ENNReal.ofReal |p (g • y) (g • x) - p (g • y) (g • z)|) g)
        (le_iSup (fun g : G => ENNReal.ofReal |p (g • y) (g • z) - p (g • y) (g • w)|) g))
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
  obtain ⟨d, hs, hb, he, -, -⟩ :=
    exists_strongProjectionDistances_of_projectionAxioms.{_, 0, 0} (fun _ : I => PUnit) θ' q hax
  have hfin : ∀ y x z, x ≠ y → z ≠ y → d y x z ≠ ∞ := by
    intro y x z hx hz
    refine ne_top_of_le_ne_top ?_ ((hb y x z hx hz).2)
    refine ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hqle y x z hx hz), ?_⟩
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top
  have hθr : ((θ' : ℝ≥0∞)).toReal = 2 * θ := by
    rw [hθ', ENNReal.toReal_ofReal (by positivity)]
  have h11 : (11 * (θ' : ℝ≥0∞)) = ENNReal.ofReal (22 * θ) := by
    rw [hθ', show (11 : ℝ≥0∞) = ENNReal.ofReal 11 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hlt : ∀ y x z, x ≠ y → z ≠ y → 22 * θ < (d y x z).toReal →
      11 * (θ' : ℝ≥0∞) < d y x z := by
    intro y x z hx hz hh
    rw [h11]
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (hfin y x z hx hz)).2 hh
  refine ⟨fun y x z => (d y x z).toReal, 22 * θ, by positivity, by linarith, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro y x z hx hz
    simp only
    rw [hs.symmetry y x z hx hz]
  · intro y x z w hx hz hw
    rw [← ENNReal.toReal_add (hfin y x z hx hz) (hfin y z w hz hw)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin y x z hx hz, hfin y z w hz hw⟩)
      (hs.triangle y x z w hx hz hw)
  · intro y x z hx hz hxz hh w hw
    simp only
    rw [hs.strong y x z hx hz hxz (hlt y x z hx hz hh) w hw]
  · intro y x hx
    have := hs.diagonal y x hx
    rw [h11] at this
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
  · intro x z
    refine (hs.finite x z).subset ?_
    rintro y ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hlt y x z h1.symm h2.symm h3⟩
  · intro y x z hx hz
    obtain ⟨h1, h2⟩ := hb y x z hx hz
    have hq : q y x z ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hqle y x z hx hz)
    have e2 : (2 * (θ' : ℝ≥0∞)).toReal = 4 * θ := by
      rw [ENNReal.toReal_mul, hθr]
      norm_num
      ring
    have hne : (2 * (θ' : ℝ≥0∞)) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top
    have h3 : (d y x z).toReal ≤ (q y x z).toReal + 4 * θ := by
      rw [← e2, ← ENNReal.toReal_add hq hne]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hq, hne⟩) h2
    have h4 : (q y x z).toReal ≤ (d y x z).toReal + 4 * θ := by
      rw [← e2, ← ENNReal.toReal_add (hfin y x z hx hz) hne]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin y x z hx hz, hne⟩)
        (tsub_le_iff_right.1 h1)
    have h5 : (q y x z).toReal ≤ |p y x - p y z| + θ :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hqle y x z hx hz)
    have h6 : |p y x - p y z| ≤ (q y x z).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hq).1 (hleq y x z)
    rw [abs_le]
    constructor <;> linarith
  · intro g y x z hx hz
    simp only
    have hinv : ∀ y x z, x ≠ y → z ≠ y → q (g • y) (g • x) (g • z) = q y x z := by
      intro y x z _ _
      simp only [q, smul_smul]
      exact (Equiv.mulRight g).iSup_congr fun _ => rfl
    exact congrArg ENNReal.toReal (he (MulAction.toPerm g) hinv y x z)

/-- The signed contribution of the line `y` to the pair `(x, z)`: the exact distance `D y x z`,
with the sign of the coordinate difference, when it exceeds `K`, and zero otherwise. -/
private noncomputable def term (p : I → I → ℝ) (D : I → I → I → ℝ) (K : ℝ) (y x z : I) : ℝ :=
  open Classical in
  if y ≠ x ∧ y ≠ z ∧ K < D y x z then (if p y x < p y z then D y x z else -D y x z) else 0

/-- Exceptional lines: the exact distance to neither endpoint of a large pair is recovered through
the third point. For fixed endpoints there is at most one of them on each side. -/
private theorem subsingleton_bad {D : I → I → I → ℝ} {t K : ℝ} (hK : 2 * t ≤ K)
    (hsym : ∀ y x z, x ≠ y → z ≠ y → D y x z = D y z x)
    (htri : ∀ y x z w, x ≠ y → z ≠ y → w ≠ y → D y x w ≤ D y x z + D y z w)
    (hstr : ∀ y x z, x ≠ y → z ≠ y → x ≠ z → t < D y x z → ∀ w, w ≠ z → D z x w = D z y w)
    (hdiag : ∀ y x, x ≠ y → D y x x ≤ t) {x z w : I} :
    {y | y ≠ x ∧ y ≠ z ∧ y ≠ w ∧ K < D y x z ∧ t < D y x w ∧
      ¬ (D y x w = D y x z ∧ D y w z ≤ t)}.Subsingleton := by
  -- the first of two lines in the order from `x` to `z` is never exceptional
  have key : ∀ y₁ y₂, y₁ ≠ y₂ → y₁ ≠ x → y₁ ≠ z → y₁ ≠ w → y₂ ≠ x → y₂ ≠ z → y₂ ≠ w →
      t < D y₂ x z → t < D y₂ x w → t < D y₁ x y₂ → D y₁ x w = D y₁ x z ∧ D y₁ w z ≤ t := by
    intro y₁ y₂ h12 h1x h1z h1w h2x h2z h2w hz hw h1
    have a1 := hstr y₁ x y₂ h1x.symm h12.symm h2x.symm h1
    have a2 : t < D y₂ w y₁ := by
      rw [hsym y₂ w y₁ h2w.symm h12, ← a1 w h2w.symm]
      exact hw
    have a3 : t < D y₂ z y₁ := by
      rw [hsym y₂ z y₁ h2z.symm h12, ← a1 z h2z.symm]
      exact hz
    have b2 := hstr y₂ w y₁ h2w.symm h12 h1w.symm a2
    have b3 := hstr y₂ z y₁ h2z.symm h12 h1z.symm a3
    constructor
    · rw [hsym y₁ x w h1x.symm h1w.symm, hsym y₁ x z h1x.symm h1z.symm, b2 x h1x.symm,
        b3 x h1x.symm]
    · rw [b2 z h1z.symm, ← b3 z h1z.symm]
      exact hdiag y₁ z h1z.symm
  rintro y₁ ⟨h1x, h1z, h1w, h1K, h1t, h1⟩ y₂ ⟨h2x, h2z, h2w, h2K, h2t, h2⟩
  by_contra h12
  have ht0 : 0 ≤ t ∨ t < 0 := le_or_gt 0 t
  have hz2 : t < D y₂ x z := by
    rcases ht0 with h | h
    · linarith
    · have := hdiag y₂ x h2x.symm
      have h3 := htri y₂ x x x h2x.symm h2x.symm h2x.symm
      linarith
  have hz1 : t < D y₁ x z := by
    rcases ht0 with h | h
    · linarith
    · have := hdiag y₁ x h1x.symm
      have h3 := htri y₁ x x x h1x.symm h1x.symm h1x.symm
      linarith
  by_cases hA : t < D y₁ x y₂
  · exact h1 (key y₁ y₂ h12 h1x h1z h1w h2x h2z h2w hz2 h2t hA)
  · push Not at hA
    -- then `y₂` separates `x` from `y₁`
    have h3 := htri y₁ x y₂ z h1x.symm (Ne.symm h12) h1z.symm
    have h4 : t < D y₁ z y₂ := by
      rw [hsym y₁ z y₂ h1z.symm (Ne.symm h12)]
      linarith
    have a1 := hstr y₁ z y₂ h1z.symm (Ne.symm h12) h2z.symm h4
    have h5 : t < D y₂ x y₁ := by
      rw [hsym y₂ x y₁ h2x.symm h12, ← a1 x h2x.symm, hsym y₂ z x h2z.symm h2x.symm]
      exact hz2
    exact h2 (key y₂ y₁ (Ne.symm h12) h2x h2z h2w h1x h1z h1w hz1 h1t h5)

/-- The signed contribution of a line differs from the coordinate difference by at most `K + t`. -/
private theorem abs_term_sub_le {D : I → I → I → ℝ} {t K : ℝ} (ht : 0 ≤ t) (hK : 4 * t < K)
    (hcl : ∀ y x z, x ≠ y → z ≠ y → abs (D y x z - |p y x - p y z|) ≤ t)
    {y x z : I} (hx : y ≠ x) (hz : y ≠ z) :
    |term p D K y x z - (p y z - p y x)| ≤ K + t := by
  have h1 := abs_le.1 (hcl y x z hx.symm hz.symm)
  unfold term
  split_ifs with h h'
  · rw [abs_of_neg (by linarith)] at h1
    rw [abs_le]
    constructor <;> linarith
  · push Not at h'
    rw [abs_of_nonneg (by linarith)] at h1
    rw [abs_le]
    constructor <;> linarith
  · have h2 : D y x z ≤ K := by
      by_contra hcon
      exact h ⟨hx, hz, not_le.1 hcon⟩
    have h3 : |p y x - p y z| ≤ K + t := by linarith
    rw [zero_sub, abs_neg, abs_sub_comm]
    exact h3

private theorem term_antisymm {D : I → I → I → ℝ} {t K : ℝ} (ht : 0 ≤ t) (hK : 4 * t < K)
    (hsym : ∀ y x z, x ≠ y → z ≠ y → D y x z = D y z x)
    (hcl : ∀ y x z, x ≠ y → z ≠ y → abs (D y x z - |p y x - p y z|) ≤ t)
    (y x z : I) : term p D K y z x = -term p D K y x z := by
  unfold term
  by_cases hx : y = x
  · simp [hx]
  by_cases hz : y = z
  · simp [hz]
  rw [hsym y z x (Ne.symm hz) (Ne.symm hx)]
  by_cases hD : K < D y x z
  · have h1 := abs_le.1 (hcl y x z (Ne.symm hx) (Ne.symm hz))
    have h2 : p y x - p y z ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at h1
      linarith
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · simp [hx, hz, hD, show p y x < p y z by linarith, show ¬ p y z < p y x by linarith]
    · simp [hx, hz, hD, show ¬ p y x < p y z by linarith, show p y z < p y x by linarith]
  · simp [hD]

/-- Two large signed contributions of the same line agree when the exact distances agree and the
remaining distance is small. -/
private theorem term_eq_of_small {D : I → I → I → ℝ} {t K : ℝ} (ht : 0 ≤ t) (hK : 4 * t < K)
    (hcl : ∀ y x z, x ≠ y → z ≠ y → abs (D y x z - |p y x - p y z|) ≤ t)
    {y x z w : I} (hx : y ≠ x) (hz : y ≠ z) (hw : y ≠ w) (hD : K < D y x z)
    (h1 : D y x w = D y x z) (h2 : D y w z ≤ t) :
    term p D K y x z - term p D K y x w - term p D K y w z = 0 := by
  have h3 : term p D K y w z = 0 := by
    simp [term, show ¬ K < D y w z by linarith]
  have c1 := abs_le.1 (hcl y x z hx.symm hz.symm)
  have c2 := abs_le.1 (hcl y w z hw.symm hz.symm)
  have h4 : |p y w - p y z| ≤ 2 * t := by linarith
  have h5 := abs_le.1 h4
  rw [h3, sub_zero, sub_eq_zero]
  unfold term
  rw [h1]
  simp only [ne_eq, hx, not_false_eq_true, hz, hD, and_self, ↓reduceIte, hw]
  by_cases h6 : p y x < p y z
  · rw [abs_of_neg (by linarith)] at c1
    simp [h6, show p y x < p y w by linarith]
  · rw [abs_of_nonneg (by linarith)] at c1
    simp [h6, show ¬ p y x < p y w by linarith]

/-- The signed count is additive along triangles, up to a constant and up to the contributions of
the vertices themselves. -/
private theorem abs_finsum_term_le {D : I → I → I → ℝ} {t K : ℝ} (ht : 0 ≤ t) (hK : 4 * t < K)
    (hsym : ∀ y x z, x ≠ y → z ≠ y → D y x z = D y z x)
    (htri : ∀ y x z w, x ≠ y → z ≠ y → w ≠ y → D y x w ≤ D y x z + D y z w)
    (hstr : ∀ y x z, x ≠ y → z ≠ y → x ≠ z → t < D y x z → ∀ w, w ≠ z → D z x w = D z y w)
    (hdiag : ∀ y x, x ≠ y → D y x x ≤ t)
    (hfin : ∀ x z, {y | y ≠ x ∧ y ≠ z ∧ t < D y x z}.Finite)
    (hcl : ∀ y x z, x ≠ y → z ≠ y → abs (D y x z - |p y x - p y z|) ≤ t)
    {x z w : I} (hxz : x ≠ z) (hxw : x ≠ w) (hzw : z ≠ w) :
    |(∑ᶠ y, term p D K y x z) - (∑ᶠ y, term p D K y x w) - (∑ᶠ y, term p D K y w z) -
      (term p D K w x z - term p D K x w z - term p D K z x w)| ≤ 18 * (K + t) := by
  classical
  have hKt : 2 * t ≤ K := by linarith
  -- the exceptional lines
  let B : I → I → I → Set I := fun x z w =>
    {y | y ≠ x ∧ y ≠ z ∧ y ≠ w ∧ K < D y x z ∧ t < D y x w ∧ ¬ (D y x w = D y x z ∧ D y w z ≤ t)}
  have hB : ∀ x z w, (B x z w).Subsingleton := fun x z w =>
    subsingleton_bad hKt hsym htri hstr hdiag
  have hsupp : ∀ x z, (Function.support fun y => term p D K y x z) ⊆
      {y | y ≠ x ∧ y ≠ z ∧ t < D y x z} := by
    intro x z y hy
    rw [Function.mem_support] at hy
    unfold term at hy
    by_contra hcon
    refine hy (ite_eq_right ?_)
    rintro ⟨h1, h2, h3⟩
    exact hcon ⟨h1, h2, by linarith⟩
  let S : Finset I := (hfin x z).toFinset ∪ (hfin x w).toFinset ∪ (hfin w z).toFinset ∪ {x, z, w}
  have hS1 : (∑ᶠ y, term p D K y x z) = ∑ y ∈ S, term p D K y x z :=
    finsum_eq_sum_of_support_subset _ ((hsupp x z).trans
      (by rintro y ⟨a, b, c⟩; simp [S, -ne_eq]; tauto))
  have hS2 : (∑ᶠ y, term p D K y x w) = ∑ y ∈ S, term p D K y x w :=
    finsum_eq_sum_of_support_subset _ ((hsupp x w).trans
      (by rintro y ⟨a, b, c⟩; simp [S, -ne_eq]; tauto))
  have hS3 : (∑ᶠ y, term p D K y w z) = ∑ y ∈ S, term p D K y w z :=
    finsum_eq_sum_of_support_subset _ ((hsupp w z).trans
      (by rintro y ⟨a, b, c⟩; simp [S, -ne_eq]; tauto))
  let F : I → ℝ := fun y => term p D K y x z - term p D K y x w - term p D K y w z -
    ((if y = w then term p D K w x z else 0) - (if y = x then term p D K x w z else 0) -
      (if y = z then term p D K z x w else 0))
  have hF : (∑ᶠ y, term p D K y x z) - (∑ᶠ y, term p D K y x w) - (∑ᶠ y, term p D K y w z) -
      (term p D K w x z - term p D K x w z - term p D K z x w) = ∑ y ∈ S, F y := by
    rw [hS1, hS2, hS3]
    simp only [F, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp [S]
  have hdeg1 : ∀ x z, term p D K x x z = 0 := by simp [term]
  have hdeg2 : ∀ x z, term p D K z x z = 0 := by simp [term]
  have hFzero : ∀ y, y = x ∨ y = z ∨ y = w → F y = 0 := by
    rintro y (rfl | rfl | rfl)
    · simp [F, hdeg1, hxz, hxw]
    · simp [F, hdeg2, hxz.symm, hzw]
    · simp [F, hdeg1, hdeg2, hxw.symm, hzw.symm]
  have hFval : ∀ y, y ≠ x → y ≠ z → y ≠ w →
      F y = term p D K y x z - term p D K y x w - term p D K y w z := by
    intro y h1 h2 h3
    simp [F, h1, h2, h3]
  let T : Set I := B x z w ∪ B z x w ∪ B x w z ∪ B w x z ∪ B w z x ∪ B z w x
  have hFT : ∀ y, F y ≠ 0 → y ∈ T := by
    intro y hy
    by_contra hT
    have hyx : y ≠ x := fun h => hy (hFzero y (Or.inl h))
    have hyz : y ≠ z := fun h => hy (hFzero y (Or.inr (Or.inl h)))
    have hyw : y ≠ w := fun h => hy (hFzero y (Or.inr (Or.inr h)))
    rw [hFval y hyx hyz hyw] at hy
    simp only [T, Set.mem_union, not_or] at hT
    obtain ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := hT
    have hBm : ∀ x z w, y ∉ B x z w → y ≠ x → y ≠ z → y ≠ w → K < D y x z → t < D y x w →
        D y x w = D y x z ∧ D y w z ≤ t := fun x z w h h1 h2 h3 h4 h5 =>
      by_contra fun h6 => h ⟨h1, h2, h3, h4, h5, h6⟩
    replace b1 := hBm _ _ _ b1
    replace b2 := hBm _ _ _ b2
    replace b3 := hBm _ _ _ b3
    replace b4 := hBm _ _ _ b4
    replace b5 := hBm _ _ _ b5
    replace b6 := hBm _ _ _ b6
    have sxz := hsym y x z hyx.symm hyz.symm
    have sxw := hsym y x w hyx.symm hyw.symm
    have swz := hsym y w z hyw.symm hyz.symm
    have t1 := htri y x w z hyx.symm hyw.symm hyz.symm
    have t2 := htri y x z w hyx.symm hyz.symm hyw.symm
    have t3 := htri y w x z hyw.symm hyx.symm hyz.symm
    have anti := term_antisymm (p := p) ht hK hsym hcl y
    by_cases k1 : K < D y x z
    · by_cases k2 : t < D y x w
      · obtain ⟨e1, e2⟩ := b1 hyx hyz hyw k1 k2
        exact hy (term_eq_of_small ht hK hcl hyx hyz hyw k1 e1 e2)
      · have k3 : t < D y z w := by linarith
        obtain ⟨e1, e2⟩ := b2 hyz hyx hyw (by linarith) k3
        have := term_eq_of_small (p := p) ht hK hcl hyz hyx hyw (by linarith) e1 e2
        rw [anti x z, anti w z, anti x w] at this
        exact hy (by linarith)
    · by_cases k2 : K < D y x w
      · by_cases k3 : t < D y x z
        · obtain ⟨e1, -⟩ := b3 hyx hyw hyz k2 k3
          exact k1 (by linarith)
        · have k4 : t < D y w z := by linarith
          obtain ⟨e1, e2⟩ := b4 hyw hyx hyz (by linarith) k4
          have := term_eq_of_small (p := p) ht hK hcl hyw hyx hyz (by linarith) e1 e2
          rw [anti x w, anti x z] at this
          exact hy (by linarith)
      · by_cases k3 : K < D y w z
        · by_cases k4 : t < D y w x
          · obtain ⟨e1, -⟩ := b5 hyw hyz hyx k3 k4
            exact k2 (by linarith)
          · have k5 : t < D y z x := by linarith
            obtain ⟨e1, -⟩ := b6 hyz hyw hyx (by linarith) k5
            exact k1 (by linarith)
        · exact hy (by simp [term, k1, k2, k3])
  have hFle : ∀ y, |F y| ≤ 3 * (K + t) := by
    intro y
    by_cases hy : y = x ∨ y = z ∨ y = w
    · rw [hFzero y hy, abs_zero]
      linarith
    · push Not at hy
      obtain ⟨hyx, hyz, hyw⟩ := hy
      rw [hFval y hyx hyz hyw]
      have a1 := abs_le.1 (abs_term_sub_le (p := p) ht hK hcl hyx hyz)
      have a2 := abs_le.1 (abs_term_sub_le (p := p) ht hK hcl hyx hyw)
      have a3 := abs_le.1 (abs_term_sub_le (p := p) ht hK hcl hyw hyz)
      rw [abs_le]
      constructor <;> linarith
  have hTcard : T.encard ≤ 6 := by
    have hone : ∀ x z w, (B x z w).encard ≤ 1 := fun x z w =>
      Set.encard_le_one_iff_subsingleton.2 (hB x z w)
    calc T.encard ≤ (B x z w).encard + (B z x w).encard + (B x w z).encard + (B w x z).encard +
          (B w z x).encard + (B z w x).encard := by
          refine (Set.encard_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (Set.encard_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (Set.encard_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (Set.encard_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact Set.encard_union_le _ _
      _ ≤ 1 + 1 + 1 + 1 + 1 + 1 := by gcongr <;> exact hone _ _ _
      _ = 6 := by norm_num
  have hTfin : T.Finite := Set.finite_of_encard_le_coe (k := 6) (by exact_mod_cast hTcard)
  have hcard : (S.filter fun y => y ∈ T).card ≤ 6 := by
    have h1 : ((S.filter fun y => y ∈ T : Finset I) : Set I).encard ≤ T.encard :=
      Set.encard_le_encard (by intro y hy; simpa using (Finset.mem_filter.1 hy).2)
    rw [Set.encard_coe_eq_coe_finsetCard] at h1
    exact_mod_cast h1.trans hTcard
  rw [hF]
  calc |∑ y ∈ S, F y| = |∑ y ∈ S.filter fun y => y ∈ T, F y| := by
        rw [Finset.sum_filter_of_ne]
        intro y _ hy
        exact hFT y hy
    _ ≤ ∑ y ∈ S.filter fun y => y ∈ T, |F y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (S.filter fun y => y ∈ T).card • (3 * (K + t)) :=
        Finset.sum_le_card_nsmul _ _ _ fun y _ => hFle y
    _ ≤ 18 * (K + t) := by
        rw [nsmul_eq_mul]
        have : ((S.filter fun y => y ∈ T).card : ℝ) ≤ 6 := by exact_mod_cast hcard
        nlinarith

private theorem term_smul {D : I → I → I → ℝ} {t K : ℝ} (h : SignedProjectionSystem G p θ x₀)
    (hθt : θ ≤ t) (hK : 4 * t < K)
    (hcl : ∀ y x z, x ≠ y → z ≠ y → abs (D y x z - |p y x - p y z|) ≤ t)
    (hinv : ∀ (g : G) y x z, x ≠ y → z ≠ y → D (g • y) (g • x) (g • z) = D y x z)
    (g : G) (y x z : I) : term p D K (g • y) (g • x) (g • z) = term p D K y x z := by
  have hθ := h.nonneg
  unfold term
  by_cases hx : y = x
  · simp [hx]
  by_cases hz : y = z
  · simp [hz]
  have hgx : g • y ≠ g • x := fun e => hx (smul_left_cancel g e)
  have hgz : g • y ≠ g • z := fun e => hz (smul_left_cancel g e)
  rw [hinv g y x z (Ne.symm hx) (Ne.symm hz)]
  by_cases hD : K < D y x z
  · have h1 := abs_le.1 (hcl y x z (Ne.symm hx) (Ne.symm hz))
    have h2 := abs_le.1 (h.coarse_smul g y x z (Ne.symm hx) (Ne.symm hz))
    simp only [ne_eq, hgx, not_false_eq_true, hgz, hD, and_self, ↓reduceIte, hx, hz]
    by_cases h3 : p y x < p y z
    · rw [abs_of_neg (by linarith)] at h1
      simp [h3, show p (g • y) (g • x) < p (g • y) (g • z) by linarith]
    · rw [abs_of_nonneg (by linarith)] at h1
      simp [h3, show ¬ p (g • y) (g • x) < p (g • y) (g • z) by linarith]
  · simp [hD]

/-- **A quasimorphism from a signed projection system.** Let $p$ be a signed projection system for
an action of a group $G$ on a set $I$, with base index $x_0$ and constant $\theta$. Let $f \in G$
fix an index $y_0$ outside the orbit of $x_0$, and suppose that there are real numbers $c$ and $B$
with $|p_{y_0}(f^m x_0) - p_{y_0}(x_0) - mc| \le B$ for every natural number $m$. Then there are a
quasimorphism $\varphi$ on $G$, that is a function $\varphi \colon G \to \mathbb{R}$ for which
$|\varphi(gh) - \varphi(g) - \varphi(h)|$ is bounded, and a real number $C$ such that
$\varphi(f^m) \ge mc - C$ for every natural number $m$. -/
public theorem exists_isQuasimorphism (h : SignedProjectionSystem G p θ x₀) {f : G} {y₀ : I}
    (hy₀ : ∀ g : G, g • x₀ ≠ y₀) (hf : f • y₀ = y₀) {c B : ℝ}
    (hshift : ∀ m : ℕ, |p y₀ (f ^ m • x₀) - p y₀ x₀ - m * c| ≤ B) :
    ∃ (φ : G → ℝ) (C : ℝ), IsQuasimorphism φ ∧ ∀ m : ℕ, m * c - C ≤ φ (f ^ m) := by
  classical
  obtain ⟨D, t, ht, hθt, hsym, htri, hstr, hdiag, hfin, hcl, hinv⟩ := h.exists_strong_distance
  set K : ℝ := 4 * t + 1 with hKdef
  have hK : 4 * t < K := by linarith
  let H : I → I → ℝ := fun x z => ∑ᶠ y, term p D K y x z
  have hHinv : ∀ (g : G) x z, H (g • x) (g • z) = H x z := by
    intro g x z
    calc H (g • x) (g • z) = ∑ᶠ y, term p D K (g • y) (g • x) (g • z) :=
          (finsum_comp_equiv (MulAction.toPerm g)
            (f := fun y => term p D K y (g • x) (g • z))).symm
      _ = H x z := finsum_congr fun y => term_smul h hθt hK hcl hinv g y x z
  have hHself : ∀ x, H x x = 0 := by
    intro x
    refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    have := term_antisymm (p := p) ht hK hsym hcl y x x
    linarith
  have hHanti : ∀ x z, H z x = -H x z := by
    intro x z
    simp only [H]
    rw [← finsum_neg_distrib]
    exact finsum_congr fun y => term_antisymm ht hK hsym hcl y x z
  -- lines indexed by the orbit of the base index do not contribute
  have hbase : ∀ (g : G) x z, term p D K (g • x₀) x z = 0 := by
    intro g x z
    by_cases hx : g • x₀ = x
    · simp [term, hx]
    by_cases hz : g • x₀ = z
    · simp [term, hz]
    have h1 := abs_le.1 (hcl (g • x₀) x z (Ne.symm hx) (Ne.symm hz))
    rw [h.base g x z, sub_self, abs_zero] at h1
    simp [term, show ¬ K < D (g • x₀) x z by linarith]
  -- additivity along triangles
  have hTri : ∀ x z w, x ≠ w → z ≠ w →
      |H x z - H x w - H w z - (term p D K w x z - term p D K x w z - term p D K z x w)|
        ≤ 18 * (K + t) := by
    intro x z w hxw hzw
    by_cases hxz : x = z
    · subst hxz
      have h1 := term_antisymm (p := p) ht hK hsym hcl w x x
      have h2 := hHanti x w
      have h3 : term p D K x w x = 0 := by simp [term]
      have h4 : term p D K x x w = 0 := by simp [term]
      rw [hHself, h2, h3, h4, show term p D K w x x = 0 by linarith]
      simp only [zero_sub, sub_self, abs_zero]
      linarith
    · exact abs_finsum_term_le ht hK hsym htri hstr hdiag hfin hcl hxz hxw hzw
  let φ : G → ℝ := fun g => H x₀ (g • x₀)
  have hφ : ∀ g₁ g₂, |φ (g₁ * g₂) - φ g₁ - φ g₂| ≤ 18 * (K + t) := by
    intro g₁ g₂
    have e2 : φ g₂ = H (g₁ • x₀) ((g₁ * g₂) • x₀) := by
      rw [mul_smul]
      exact (hHinv g₁ x₀ (g₂ • x₀)).symm
    rw [e2]
    by_cases h1 : x₀ = g₁ • x₀
    · have : φ g₁ = 0 := by
        simp only [φ]
        rw [← h1]
        exact hHself x₀
      rw [this, ← h1]
      simp only [φ, sub_zero, sub_self, abs_zero]
      linarith
    by_cases h2 : (g₁ * g₂) • x₀ = g₁ • x₀
    · simp only [φ, h2, hHself, sub_self, abs_zero]
      linarith
    have h3 := hTri x₀ ((g₁ * g₂) • x₀) (g₁ • x₀) h1 h2
    have b1 := hbase 1 (g₁ • x₀) ((g₁ * g₂) • x₀)
    rw [one_smul] at b1
    rw [hbase, hbase, b1] at h3
    simpa using h3
  refine ⟨φ, 18 * (K + t) + (K + t) + B, isQuasimorphism_iff.2 ⟨_, hφ⟩, fun m => ?_⟩
  · have h0 : x₀ ≠ y₀ := by simpa using hy₀ 1
    have h1 := abs_le.1 (hTri x₀ (f ^ m • x₀) y₀ h0 (hy₀ _))
    have b1 := hbase 1 y₀ (f ^ m • x₀)
    rw [one_smul] at b1
    rw [hbase, b1] at h1
    have hfm : ∀ m : ℕ, f ^ m • y₀ = y₀ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, mul_smul, hf, ih]
    have h2 : H y₀ (f ^ m • x₀) = -H x₀ y₀ := by
      rw [← hHanti x₀ y₀, ← hHinv (f ^ m) y₀ x₀, hfm m]
    have h3 := abs_le.1 (abs_term_sub_le (p := p) ht hK hcl h0.symm (hy₀ (f ^ m)).symm)
    have h4 := abs_le.1 (hshift m)
    rw [h2] at h1
    change _ ≤ H x₀ (f ^ m • x₀)
    linarith

end SignedProjectionSystem

end ProjectionComplex
