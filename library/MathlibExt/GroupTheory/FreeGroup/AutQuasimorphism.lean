/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.QuasimorphismDefect
public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.FreeGroup.Basic
import MathlibExt.GroupTheory.FreeGroup.ChiralWord
import MathlibExt.GroupTheory.ProjectionComplex.Quasimorphism
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic

/-!
# A quasimorphism on the automorphism group of a free group

The automorphism group of a free group of finite rank at least two has a quasimorphism which is
unbounded on the powers of some inner automorphism.
-/

namespace FreeGroup

open ProjectionComplex MathlibExt.GroupTheory.QuasimorphismDefectWanted

variable {α : Type*}

section System

variable (w : FreeGroup α) (i₀ : α)

/-- The index set: the orbit of `w`, whose elements index lines, and the orbit of a free
generator, whose elements index points. -/
private abbrev Idx : Type _ :=
  MulAction.orbit (MulAut (FreeGroup α)) w ⊕ MulAction.orbit (MulAut (FreeGroup α)) (of i₀)

variable {w i₀}

/-- The underlying element of an index. -/
private def elt : Idx w i₀ → FreeGroup α := Sum.elim (·.1) (·.1)

private theorem elt_smul (g : MulAut (FreeGroup α)) (x : Idx w i₀) : elt (g • x) = g (elt x) := by
  rcases x with x | x <;> rfl

/-- An automorphism sending `w` to a given element of its orbit. -/
private noncomputable def sec (y : MulAction.orbit (MulAut (FreeGroup α)) w) :
    MulAut (FreeGroup α) := y.2.choose

private theorem sec_apply (y : MulAction.orbit (MulAut (FreeGroup α)) w) : sec y w = y.1 :=
  y.2.choose_spec

private theorem not_commute_map {x y : FreeGroup α} (g : MulAut (FreeGroup α))
    (h : ¬ Commute x y) : ¬ Commute (g x) (g y) := by
  intro h'
  apply h
  have := h'.map g⁻¹
  simpa using this

private theorem not_commute_elt (hw : ∀ h : MulAut (FreeGroup α), h w ≠ w⁻¹)
    {y : MulAction.orbit (MulAut (FreeGroup α)) w} {x : Idx w i₀} (hxy : x ≠ Sum.inl y) :
    ¬ Commute (elt x) y.1 := by
  intro hc
  rcases x with x | x
  · apply hxy
    congr 1
    have h1 : Commute w (((sec y)⁻¹ * sec x) w) := by
      have := (hc.map (sec y)⁻¹).symm
      have e : (sec y)⁻¹ y.1 = w := by rw [← sec_apply y]; simp
      rw [e] at this
      rw [MulAut.mul_apply, sec_apply]
      exact this
    have h2 := map_eq_self_of_commute hw h1
    rw [MulAut.mul_apply, sec_apply] at h2
    have h3 := congrArg (sec y) h2
    rw [sec_apply, MulAut.apply_inv_self] at h3
    exact Subtype.ext h3
  · obtain ⟨g, hg⟩ := x.2
    have hg' : g (of i₀) = x.1 := hg
    refine not_commute_of_chiral hw (g⁻¹ * sec y) i₀ ?_
    have := (hc.map g⁻¹).symm
    have e : g⁻¹ (elt (Sum.inr x : Idx w i₀)) = of i₀ := by
      change g⁻¹ x.1 = _
      rw [← hg']
      simp
    rw [e] at this
    rw [MulAut.mul_apply, sec_apply]
    exact this

private theorem inv_sec_apply (y : MulAction.orbit (MulAut (FreeGroup α)) w) :
    (sec y)⁻¹ y.1 = w := by
  rw [← sec_apply y]
  simp

private theorem not_commute_pull (hw : ∀ h : MulAut (FreeGroup α), h w ≠ w⁻¹)
    {y : MulAction.orbit (MulAut (FreeGroup α)) w} {x : Idx w i₀} (hxy : x ≠ Sum.inl y) :
    ¬ Commute ((sec y)⁻¹ (elt x)) w := by
  have := not_commute_map (sec y)⁻¹ (not_commute_elt hw hxy)
  rwa [inv_sec_apply] at this

private theorem not_commute_inv {x y : FreeGroup α} (h : ¬ Commute x y) : ¬ Commute x⁻¹ y :=
  fun h' => h (Commute.inv_left_iff.1 h')

variable [DecidableEq α]

/-- The coordinate of the end of `x` along the line indexed by `y`. -/
private noncomputable def coord : Idx w i₀ → Idx w i₀ → ℝ
  | Sum.inl y, x => (axisCoord w ((sec y)⁻¹ (elt x)) : ℝ) / (2 * norm w)
  | Sum.inr _, _ => 0

variable [Fintype α]

/-- Bounded relative twisting for automorphisms. -/
private theorem transfer (hfill : IsFilling w) (hpos : cyclicLength w = norm w)
    (γ : MulAut (FreeGroup α)) {a b : FreeGroup α} (ha : ¬ Commute a w) (hb : ¬ Commute b w) :
    |((axisCoord (γ w) (γ a) : ℝ) - axisCoord (γ w) (γ b)) / (2 * cyclicLength (γ w)) -
      ((axisCoord w a : ℝ) - axisCoord w b) / (2 * norm w)| ≤ 2 * (norm w + 2) :=
  abs_axisCoord_map_sub_le hfill hpos (φ := γ.toMonoidHom) γ.injective ha hb

/-- The two ends of an index project close to each other on every other line. -/
private theorem spread (hfill : IsFilling w) (hpos : cyclicLength w = norm w)
    (hw : ∀ h : MulAut (FreeGroup α), h w ≠ w⁻¹)
    {y : MulAction.orbit (MulAut (FreeGroup α)) w} {x : Idx w i₀} (hxy : x ≠ Sum.inl y) :
    |((axisCoord w ((sec y)⁻¹ (elt x)) : ℝ) - axisCoord w ((sec y)⁻¹ (elt x))⁻¹) / (2 * norm w)| ≤
      3 * norm w + 5 := by
  have hw1 : w ≠ 1 := by
    rintro rfl
    exact hw 1 (by simp)
  have hL : 1 ≤ (norm w : ℤ) := by rw [← hpos]; exact one_le_cyclicLength hw1
  have hc := not_commute_pull hw hxy
  -- an automorphism moving the index `x` to `w` or to the free generator
  obtain ⟨δ, r, hδ, hr⟩ : ∃ (δ : MulAut (FreeGroup α)) (r : FreeGroup α),
      δ (elt x) = r ∧ cyclicLength r ≤ norm w := by
    rcases x with x | x
    · exact ⟨(sec x)⁻¹, w, inv_sec_apply x, hpos.le⟩
    · obtain ⟨g, hg⟩ := x.2
      have hg' : g (of i₀) = x.1 := hg
      refine ⟨g⁻¹, of i₀, ?_, ?_⟩
      · change g⁻¹ x.1 = _
        rw [← hg']
        simp
      · rw [cyclicLength_of_mem_positiveWords (of_mem_positiveWords i₀), norm_of]
        exact_mod_cast hL
  have h1 := transfer hfill hpos (δ * sec y) hc (not_commute_inv hc)
  have e1 : (δ * sec y) ((sec y)⁻¹ (elt x)) = r := by
    rw [MulAut.mul_apply, ← hδ]
    simp
  rw [_root_.map_inv, e1] at h1
  have hne : ¬ Commute ((δ * sec y) w) r := by
    have := not_commute_map (δ * sec y) hc
    rw [e1] at this
    exact fun h => this h.symm
  set u := (δ * sec y) w with hu
  have hu1 : 1 ≤ cyclicLength u := by
    refine one_le_cyclicLength fun h => hne ?_
    rw [h]
    exact Commute.one_left r
  have h2 := abs_axisCoord_sub_axisCoord_inv_le hne
  have h2' : |((axisCoord u r : ℝ) - axisCoord u r⁻¹) / (2 * cyclicLength u)| ≤ 1 + norm w := by
    have hu1' : (1 : ℝ) ≤ cyclicLength u := by exact_mod_cast hu1
    have hr' : (cyclicLength r : ℝ) ≤ norm w := by exact_mod_cast hr
    have h3 : |(axisCoord u r : ℝ) - axisCoord u r⁻¹| ≤ 2 * (cyclicLength u + cyclicLength r) := by
      exact_mod_cast h2
    have hL' : (0 : ℝ) ≤ norm w := by positivity
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * cyclicLength u), div_le_iff₀ (by linarith)]
    nlinarith
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2'
  rw [abs_le]
  constructor <;> linarith

omit [Fintype α] in
private theorem finite_ball [Finite α] (N : ℕ) : {x : FreeGroup α | norm x ≤ N}.Finite := by
  refine Set.Finite.of_finite_image (f := toWord) ?_ toWord_injective.injOn
  refine (List.finite_length_le (α × Bool) N).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hx

/-- The axes of the images of `w` form a signed projection system. -/
private theorem isSystem (hfill : IsFilling w) (hpos : cyclicLength w = norm w)
    (hw : ∀ h : MulAut (FreeGroup α), h w ≠ w⁻¹) :
    SignedProjectionSystem (MulAut (FreeGroup α)) (coord (w := w) (i₀ := i₀))
      (12 * norm w + 24) (Sum.inr ⟨of i₀, MulAction.mem_orbit_self _⟩) := by
  have hw1 : w ≠ 1 := by
    rintro rfl
    exact hw 1 (by simp)
  have hL : (1 : ℝ) ≤ norm w := by
    have : 1 ≤ (norm w : ℤ) := by rw [← hpos]; exact one_le_cyclicLength hw1
    exact_mod_cast this
  have hcyc1 : ∀ y : MulAction.orbit (MulAut (FreeGroup α)) w, (1 : ℝ) ≤ cyclicLength y.1 := by
    intro y
    have h1 : y.1 ≠ 1 := by
      rw [← sec_apply y]
      exact fun h => hw1 ((sec y).injective (h.trans (_root_.map_one _).symm))
    exact_mod_cast one_le_cyclicLength h1
  -- pulling back by the chosen automorphisms
  have hpull : ∀ (y : MulAction.orbit (MulAut (FreeGroup α)) w) (x : FreeGroup α),
      sec y ((sec y)⁻¹ x) = x := fun y x => MulAut.apply_inv_self _ _ _
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · -- coarse invariance
    rintro g (y | y) x z hx hz
    · set e := (sec (g • y))⁻¹ * g * sec y with he
      have hew : e w = w := by
        rw [he, MulAut.mul_apply, MulAut.mul_apply, sec_apply]
        exact inv_sec_apply (g • y)
      have hel : ∀ x : Idx w i₀, (sec (g • y))⁻¹ (elt (g • x)) = e ((sec y)⁻¹ (elt x)) := by
        intro x
        rw [he, MulAut.mul_apply, MulAut.mul_apply, hpull, elt_smul]
      have h1 := transfer hfill hpos e (not_commute_pull hw hx) (not_commute_pull hw hz)
      rw [hew, hpos] at h1
      change |((axisCoord w ((sec (g • y))⁻¹ (elt (g • x))) : ℝ) / (2 * norm w) -
        (axisCoord w ((sec (g • y))⁻¹ (elt (g • z))) : ℝ) / (2 * norm w)) -
        ((axisCoord w ((sec y)⁻¹ (elt x)) : ℝ) / (2 * norm w) -
          (axisCoord w ((sec y)⁻¹ (elt z)) : ℝ) / (2 * norm w))| ≤ _
      rw [hel, hel, ← sub_div, ← sub_div]
      push_cast at h1
      refine h1.trans ?_
      linarith
    · change |((0 : ℝ) - 0) - (0 - 0)| ≤ _
      simp only [sub_self, abs_zero]
      positivity
  · -- the Behrstock inequality
    rintro (y | y) (x | x) z hx hz hxz hlt
    · -- work in the tree of `x`
      set k := (sec x)⁻¹ with hk
      have hyx : (Sum.inl y : Idx w i₀) ≠ Sum.inl x := hx.symm
      have c1 := not_commute_pull hw hx
      have c2 := not_commute_pull hw hz
      have c3 := not_commute_pull hw hyx
      have c4 := not_commute_pull hw hxz.symm
      have h1 := transfer hfill hpos (k * sec y) c1 c2
      have e0 : (k * sec y) w = k y.1 := by rw [MulAut.mul_apply, sec_apply]
      have e1 : (k * sec y) ((sec y)⁻¹ (elt (Sum.inl x : Idx w i₀))) = w := by
        rw [MulAut.mul_apply, hpull, hk]
        exact inv_sec_apply x
      have e2 : (k * sec y) ((sec y)⁻¹ (elt z)) = k (elt z) := by
        rw [MulAut.mul_apply, hpull]
      rw [e0, e1, e2] at h1
      change ¬ Commute (k y.1) w at c3
      change ¬ Commute (k (elt z)) w at c4
      have c5 : ¬ Commute (k y.1) (k (elt z)) := fun h =>
        not_commute_map k (not_commute_elt hw hz) h.symm
      change _ < |(axisCoord w ((sec y)⁻¹ (elt (Sum.inl x : Idx w i₀))) : ℝ) / (2 * norm w) -
        (axisCoord w ((sec y)⁻¹ (elt z)) : ℝ) / (2 * norm w)| at hlt
      rw [← sub_div] at hlt
      have hu1 : (1 : ℝ) ≤ cyclicLength (k y.1) := by
        have : k y.1 ≠ 1 := fun h => c3 (by rw [h]; exact Commute.one_left w)
        exact_mod_cast one_le_cyclicLength this
      have h2 := abs_axisCoord_sub_axisCoord_inv_le c3
      have h3 : |axisCoord (k y.1) w - axisCoord (k y.1) w⁻¹| <
          |axisCoord (k y.1) w - axisCoord (k y.1) (k (elt z))| := by
        have h4 : (10 * norm w + 20 : ℝ) <
            |((axisCoord (k y.1) w : ℝ) - axisCoord (k y.1) (k (elt z))) /
                (2 * cyclicLength (k y.1))| := by
          have := abs_sub_abs_le_abs_sub
            (((axisCoord w ((sec y)⁻¹ (elt (Sum.inl x : Idx w i₀))) : ℝ) -
              axisCoord w ((sec y)⁻¹ (elt z))) / (2 * norm w))
            (((axisCoord (k y.1) w : ℝ) - axisCoord (k y.1) (k (elt z))) /
              (2 * cyclicLength (k y.1)))
          rw [abs_sub_comm] at h1
          linarith
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * cyclicLength (k y.1)),
          lt_div_iff₀ (by linarith)] at h4
        have h5 : |(axisCoord (k y.1) w : ℝ) - axisCoord (k y.1) w⁻¹| ≤
            2 * (cyclicLength (k y.1) + norm w) := by
          rw [hpos] at h2
          exact_mod_cast h2
        have h6 : |(axisCoord (k y.1) w : ℝ) - axisCoord (k y.1) w⁻¹| <
            |(axisCoord (k y.1) w : ℝ) - axisCoord (k y.1) (k (elt z))| := by
          nlinarith
        exact_mod_cast h6
      have h7 := axisCoord_eq_or_eq c3 c5 (fun h => c4 h.symm) h3
      have h8 := spread hfill hpos hw hyx
      change |(axisCoord w (k y.1) : ℝ) / (2 * norm w) -
        (axisCoord w (k (elt z)) : ℝ) / (2 * norm w)| ≤ _
      change |((axisCoord w (k y.1) : ℝ) - axisCoord w (k y.1)⁻¹) / (2 * norm w)| ≤ _ at h8
      rcases h7 with h7 | h7
      · rw [h7, sub_self, abs_zero]
        positivity
      · rw [h7, ← sub_div]
        linarith
    · change |(0 : ℝ) - 0| ≤ _
      simp only [sub_self, abs_zero]
      positivity
    · change _ < |(0 : ℝ) - 0| at hlt
      simp only [sub_self, abs_zero] at hlt
      linarith
    · change _ < |(0 : ℝ) - 0| at hlt
      simp only [sub_self, abs_zero] at hlt
      linarith
  · -- finiteness
    intro x z
    have hfin := finite_ball (α := α) (norm (elt x) + norm (elt z))
    refine ((hfin.preimage (f := fun y : MulAction.orbit (MulAut (FreeGroup α)) w => y.1)
      Subtype.val_injective.injOn).image (Sum.inl : _ → Idx w i₀)).subset ?_
    rintro (y | y) ⟨hx, hz, hlt⟩
    · refine ⟨y, ?_, rfl⟩
      have hy1 := hcyc1 y
      have c1 := not_commute_pull hw hx.symm
      have c2 := not_commute_pull hw hz.symm
      have h1 := transfer hfill hpos (sec y) c1 c2
      rw [hpull, hpull, sec_apply] at h1
      change _ < |(axisCoord w ((sec y)⁻¹ (elt x)) : ℝ) / (2 * norm w) -
        (axisCoord w ((sec y)⁻¹ (elt z)) : ℝ) / (2 * norm w)| at hlt
      rw [← sub_div] at hlt
      have hK : ∀ x : Idx w i₀, x ≠ Sum.inl y →
          |axisCoord y.1 (elt x) - axisCoord y.1 (elt x)⁻¹| ≤ 2 * cyclicLength y.1 *
              (5 * norm w + 9) := by
        intro x hx
        have d1 := not_commute_pull hw hx
        have h2 := transfer hfill hpos (sec y) d1 (not_commute_inv d1)
        rw [_root_.map_inv, hpull, sec_apply] at h2
        have h3 := spread hfill hpos hw hx
        have h4 : |((axisCoord y.1 (elt x) : ℝ) - axisCoord y.1 (elt x)⁻¹) /
            (2 * cyclicLength y.1)| ≤
            5 * norm w + 9 := by
          have q1 := abs_le.1 h2
          have q2 := abs_le.1 h3
          rw [abs_le]
          constructor <;> linarith
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * cyclicLength y.1),
          div_le_iff₀ (by linarith)] at h4
        have h5 : |(axisCoord y.1 (elt x) : ℝ) - axisCoord y.1 (elt x)⁻¹| ≤
            2 * cyclicLength y.1 * (5 * norm w + 9) := by linarith
        exact_mod_cast h5
      have h6 : 2 * (2 * cyclicLength y.1 * (5 * norm w + 9)) + 4 * cyclicLength y.1 ≤
          |axisCoord y.1 (elt x) - axisCoord y.1 (elt z)| := by
        have h4 : (10 * norm w + 20 : ℝ) ≤
            |((axisCoord y.1 (elt x) : ℝ) - axisCoord y.1 (elt z)) / (2 * cyclicLength y.1)| := by
          have := abs_sub_abs_le_abs_sub
            (((axisCoord w ((sec y)⁻¹ (elt x)) : ℝ) - axisCoord w ((sec y)⁻¹ (elt z))) /
              (2 * norm w))
            (((axisCoord y.1 (elt x) : ℝ) - axisCoord y.1 (elt z)) / (2 * cyclicLength y.1))
          rw [abs_sub_comm] at h1
          linarith
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * cyclicLength y.1),
          le_div_iff₀ (by linarith)] at h4
        have h5 : (2 * (2 * cyclicLength y.1 * (5 * norm w + 9)) + 4 * cyclicLength y.1 : ℝ) ≤
            |(axisCoord y.1 (elt x) : ℝ) - axisCoord y.1 (elt z)| := by linarith
        exact_mod_cast h5
      have h7 := norm_le_of_far (fun h => not_commute_elt hw hx.symm h.symm)
        (fun h => not_commute_elt hw hz.symm h.symm) (hK x hx.symm) (hK z hz.symm) h6
      change norm y.1 ≤ norm (elt x) + norm (elt z)
      exact_mod_cast h7
    · change _ < |(0 : ℝ) - 0| at hlt
      simp only [sub_self, abs_zero] at hlt
      linarith
  · intro g x z
    rfl

end System

/-- **A quasimorphism on the automorphism group of a free group.** Let $F$ be the free group on a
finite set with at least two elements, and let $G = \operatorname{Aut}(F)$. There are an element
$w \in F$, a quasimorphism $\varphi$ on $G$, that is a function $\varphi \colon G \to \mathbb{R}$
for which $|\varphi(gh) - \varphi(g) - \varphi(h)|$ is bounded, and a real number $C$ such that
$\varphi(\iota^m) \ge m - C$ for every natural number $m$, where $\iota \in G$ is the inner
automorphism $x \mapsto wxw^{-1}$. -/
public theorem exists_isQuasimorphism_mulAut (α : Type*) [Finite α] [Nontrivial α] :
    ∃ (w : FreeGroup α) (φ : MulAut (FreeGroup α) → ℝ) (C : ℝ),
      IsQuasimorphism φ ∧ ∀ m : ℕ, m - C ≤ φ (MulAut.conj w ^ m) := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨w, hwpos, hfill, hw⟩ := exists_chiral_isFilling (α := α)
  have hpos := cyclicLength_of_mem_positiveWords hwpos
  obtain ⟨i₀⟩ : Nonempty α := inferInstance
  have hw1 : w ≠ 1 := by
    rintro rfl
    exact hw 1 (by simp)
  have hL : (0 : ℝ) < norm w := by
    have : 1 ≤ (norm w : ℤ) := by rw [← hpos]; exact one_le_cyclicLength hw1
    exact_mod_cast this
  have hsys := isSystem (i₀ := i₀) hfill hpos hw
  let y₀ : MulAction.orbit (MulAut (FreeGroup α)) w := ⟨w, MulAction.mem_orbit_self _⟩
  let x₀ : Idx w i₀ := Sum.inr ⟨of i₀, MulAction.mem_orbit_self _⟩
  have hshift : ∀ m : ℕ, |coord (Sum.inl y₀) (MulAut.conj w ^ m • x₀) -
      coord (Sum.inl y₀) x₀ - m * (1 : ℝ)| ≤ 0 := by
    intro m
    have hc : ¬ Commute ((sec y₀)⁻¹ (of i₀)) w :=
      not_commute_pull (x := x₀) hw (by simp [x₀])
    have hsw : (sec y₀)⁻¹ w = w := inv_sec_apply y₀
    have e1 : (sec y₀)⁻¹ (elt (MulAut.conj w ^ m • x₀)) =
        w ^ m * (sec y₀)⁻¹ (of i₀) * (w ^ m)⁻¹ := by
      rw [elt_smul, ← _root_.map_pow, MulAut.conj_apply]
      change (sec y₀)⁻¹ (w ^ m * of i₀ * (w ^ m)⁻¹) = _
      rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, _root_.map_pow, hsw]
    have e2 := axisCoord_pow_conj hc m
    change |(axisCoord w ((sec y₀)⁻¹ (elt (MulAut.conj w ^ m • x₀))) : ℝ) / (2 * norm w) -
      (axisCoord w ((sec y₀)⁻¹ (of i₀)) : ℝ) / (2 * norm w) - m * (1 : ℝ)| ≤ 0
    rw [e1, e2, hpos]
    push_cast
    have : ((axisCoord w ((sec y₀)⁻¹ (of i₀)) : ℝ) + 2 * m * norm w) / (2 * norm w) -
        (axisCoord w ((sec y₀)⁻¹ (of i₀)) : ℝ) / (2 * norm w) - m * (1 : ℝ) = 0 := by
      field_simp
      ring
    rw [this, abs_zero]
  obtain ⟨φ, C, h1, h2⟩ := hsys.exists_isQuasimorphism (f := MulAut.conj w) (y₀ := Sum.inl y₀)
    (fun g h => by simp at h) (by
      change (Sum.inl (MulAut.conj w • y₀) : Idx w i₀) = _
      congr 1
      refine Subtype.ext ?_
      change w * w * w⁻¹ = w
      group) hshift
  exact ⟨w, φ, C, h1, fun m => by simpa using h2 m⟩

end FreeGroup
