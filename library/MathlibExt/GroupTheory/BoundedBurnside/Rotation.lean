/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Tactic
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Rotation families on strong projection systems
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BoundedBurnside

-- Projection and rotation axioms at a base index `x₀`.
structure Rot {Γ J : Type*} [Group Γ] [MulAction Γ J] (d : J → J → J → ℝ) (θ T : ℝ)
    (R : J → Subgroup Γ) (x₀ : J) : Prop where
  θ_nonneg : 0 ≤ θ
  symm : ∀ y a b, a ≠ y → b ≠ y → d y a b = d y b a
  tri : ∀ y a b c, a ≠ y → b ≠ y → c ≠ y → d y a c ≤ d y a b + d y b c
  strong : ∀ y a b, a ≠ y → b ≠ y → a ≠ b → θ < d y a b → ∀ w, w ≠ b → d b a w = d b y w
  diag : ∀ y a, a ≠ y → d y a a ≤ θ
  fin : ∀ a b, {y | y ≠ a ∧ y ≠ b ∧ θ < d y a b}.Finite
  equiv : ∀ (g : Γ) y a b, d (g • y) (g • a) (g • b) = d y a b
  conj : ∀ (g : Γ) y r, r ∈ R y → g * r * g⁻¹ ∈ R (g • y)
  fix : ∀ y r, r ∈ R y → r • y = y
  base : ∀ y r, r ∈ R y → r ≠ 1 → ∀ g : Γ, g • y ≠ x₀
  rot : ∀ y r, r ∈ R y → r ≠ 1 → ∀ a, a ≠ y → T ≤ d y a (r • a)
  big : 20 * θ < T

namespace Rot

variable {Γ J : Type*} [Group Γ] [MulAction Γ J] {d : J → J → J → ℝ} {θ T : ℝ}
  {R : J → Subgroup Γ} {x₀ : J}

-- Equality of the distance profiles at `y`.
def Same (d : J → J → J → ℝ) (y a b : J) : Prop := ∀ w, w ≠ y → d y a w = d y b w

-- Separating indices at threshold `2 * θ`.
def sep (d : J → J → J → ℝ) (θ : ℝ) (x₀ y : J) : Set J :=
  {z | z ≠ x₀ ∧ z ≠ y ∧ 2 * θ < d z x₀ y}

-- Number of separating indices.
noncomputable def lev (d : J → J → J → ℝ) (θ : ℝ) (x₀ y : J) : ℕ := (sep d θ x₀ y).ncard

-- An index outside the orbit of the base point.
def Free (Γ : Type*) {J : Type*} [Group Γ] [MulAction Γ J] (x₀ y : J) : Prop :=
  ∀ g : Γ, g • y ≠ x₀

theorem Free.smul {y : J} (h : Free Γ x₀ y) (g : Γ) : Free Γ x₀ (g • y) := fun g' => by
  rw [← mul_smul]; exact h _

theorem Free.ne {y : J} (h : Free Γ x₀ y) (g : Γ) : g • x₀ ≠ y := fun e => by
  apply h g⁻¹
  rw [← e, inv_smul_smul]

theorem Free.ne' {y : J} (h : Free Γ x₀ y) : x₀ ≠ y := by simpa using h.ne 1

theorem sep_finite (H : Rot d θ T R x₀) (y : J) : (sep d θ x₀ y).Finite :=
  (H.fin x₀ y).subset fun z hz => ⟨hz.1, hz.2.1, by have := H.θ_nonneg; linarith [hz.2.2]⟩

theorem lev_lt (H : Rot d θ T R x₀) {y y' : J} (hy : y ≠ x₀) (hy' : y' ≠ x₀) (hne : y ≠ y')
    (h : 2 * θ < d y x₀ y') : lev d θ x₀ y < lev d θ x₀ y' := by
  have hθ := H.θ_nonneg
  have hmem : y ∈ sep d θ x₀ y' := ⟨hy, hne, h⟩
  have hsub : sep d θ x₀ y ⊆ sep d θ x₀ y' := by
    rintro z ⟨hz1, hz2, hz3⟩
    have h1 := H.strong z x₀ y hz1.symm hz2.symm hy.symm (by linarith) z hz2
    have h2 := H.diag y z hz2
    have hzy' : z ≠ y' := by
      rintro rfl
      linarith
    have h3 := H.tri y x₀ z y' hy.symm hz2 hne.symm
    have h4 := H.symm y z y' hz2 hne.symm
    have h5 := H.strong y y' z hne.symm hz2 hzy'.symm (by linarith) x₀ hz1.symm
    have h6 := H.symm z x₀ y' hz1.symm hzy'.symm
    have h7 := H.symm z x₀ y hz1.symm hz2.symm
    exact ⟨hz1, hzy', by linarith⟩
  exact Set.ncard_lt_ncard ⟨hsub, fun h' => (h' hmem).2.1 rfl⟩ (H.sep_finite y')

theorem le_of_lev_le (H : Rot d θ T R x₀) {y y' : J} (hy : y ≠ x₀) (hy' : y' ≠ x₀)
    (hne : y ≠ y') (h : lev d θ x₀ y' ≤ lev d θ x₀ y) : d y x₀ y' ≤ 2 * θ := by
  by_contra hc
  push Not at hc
  exact absurd (H.lev_lt hy hy' hne hc) (by omega)

theorem same_of_lev (H : Rot d θ T R x₀) {y y' : J} (hy : y ≠ x₀) (hy' : y' ≠ x₀)
    (h : lev d θ x₀ y' + 2 ≤ lev d θ x₀ y) : Same d y x₀ y' := by
  have hθ := H.θ_nonneg
  have hne : y ≠ y' := by rintro rfl; omega
  by_cases hs : y' ∈ sep d θ x₀ y
  · exact H.strong y' x₀ y hs.1.symm hs.2.1.symm hy.symm (by linarith [hs.2.2])
  -- two indices separating `y` but not `y'`
  have hcard : 1 < (sep d θ x₀ y \ sep d θ x₀ y').ncard := by
    have := Set.le_ncard_sdiff (sep d θ x₀ y') (sep d θ x₀ y) (H.sep_finite y')
    unfold lev at h
    omega
  obtain ⟨z₁, h₁, z₂, h₂, h₁₂⟩ := (Set.one_lt_ncard ((H.sep_finite y).sdiff)).1 hcard
  have key : ∀ z₁ z₂ : J, z₁ ∈ sep d θ x₀ y \ sep d θ x₀ y' → z₂ ∈ sep d θ x₀ y \ sep d θ x₀ y' →
      z₁ ≠ z₂ → 2 * θ < d z₁ x₀ z₂ → Same d y x₀ y' := by
    rintro z₁ z₂ ⟨⟨a1, a2, a3⟩, a4⟩ ⟨⟨b1, b2, b3⟩, b4⟩ h12 hlt
    have a5 : z₁ ≠ y' := fun e => hs (e ▸ ⟨a1, a2, a3⟩)
    have b5 : z₂ ≠ y' := fun e => hs (e ▸ ⟨b1, b2, b3⟩)
    have c1 : d z₂ x₀ y' ≤ θ := by
      by_contra hc
      push Not at hc
      rw [H.strong z₁ x₀ z₂ a1.symm h12.symm b1.symm (by linarith) y' b5.symm] at hc
      rw [H.symm z₂ z₁ y' h12 b5.symm] at hc
      have := H.strong z₂ y' z₁ b5.symm h12 a5.symm hc x₀ a1.symm
      have e1 := H.symm z₁ x₀ y' a1.symm a5.symm
      have e2 := H.symm z₁ x₀ z₂ a1.symm h12.symm
      exact a4 ⟨a1, a5, by linarith⟩
    have c2 := H.tri z₂ x₀ y' y b1.symm b5.symm b2.symm
    intro w hw
    rw [H.strong z₂ x₀ y b1.symm b2.symm hy.symm (by linarith) w hw,
      H.strong z₂ y' y b5.symm b2.symm hne.symm (by linarith) w hw]
  by_cases h3 : θ < d z₁ y z₂
  · refine key z₂ z₁ h₂ h₁ h₁₂.symm ?_
    have := H.strong z₁ y z₂ h₁.1.2.1.symm h₁₂.symm h₂.1.2.1.symm h3 x₀ h₂.1.1.symm
    have e1 := H.symm z₂ x₀ y h₂.1.1.symm h₂.1.2.1.symm
    have e2 := H.symm z₂ x₀ z₁ h₂.1.1.symm h₁₂
    linarith [h₂.1.2.2]
  · push Not at h3
    refine key z₁ z₂ h₁ h₂ h₁₂ ?_
    have t := H.tri z₁ x₀ z₂ y h₁.1.1.symm h₁₂.symm h₁.1.2.1.symm
    have e0 := H.symm z₁ y z₂ h₁.1.2.1.symm h₁₂.symm
    have e1 := H.strong z₁ x₀ z₂ h₁.1.1.symm h₁₂.symm h₂.1.1.symm (by linarith [h₁.1.2.2]) y
      h₂.1.2.1.symm
    have e2 := H.symm z₂ z₁ y h₁₂ h₂.1.2.1.symm
    have e3 := H.strong z₂ y z₁ h₂.1.2.1.symm h₁₂ h₁.1.2.1.symm (by linarith [h₂.1.2.2]) x₀
      h₁.1.1.symm
    have e4 := H.symm z₁ x₀ y h₁.1.1.symm h₁.1.2.1.symm
    have e5 := H.symm z₁ x₀ z₂ h₁.1.1.symm h₁₂.symm
    linarith [h₁.1.2.2]

theorem Same.smul (H : Rot d θ T R x₀) {y a b : J} (h : Same d y a b) (g : Γ) :
    Same d (g • y) (g • a) (g • b) := fun w hw => by
  have hw' : g⁻¹ • w ≠ y := fun e => hw (by rw [← e, smul_inv_smul])
  have h1 := H.equiv g y a (g⁻¹ • w)
  have h2 := H.equiv g y b (g⁻¹ • w)
  rw [smul_inv_smul] at h1 h2
  rw [h1, h2, h _ hw']

theorem Same.trans {y a b c : J} (h : Same d y a b) (h' : Same d y b c) : Same d y a c :=
  fun w hw => (h w hw).trans (h' w hw)

theorem Same.symm {y a b : J} (h : Same d y a b) : Same d y b a := fun w hw => (h w hw).symm

-- Subgroup generated by rotations at levels below `t`.
def lower (d : J → J → J → ℝ) (θ : ℝ) (R : J → Subgroup Γ) (x₀ : J) (t : ℕ) : Subgroup Γ :=
  Subgroup.closure {r | ∃ y, lev d θ x₀ y < t ∧ r ∈ R y}

-- Lower bound on the levels attained by an orbit.
def High (d : J → J → J → ℝ) (θ : ℝ) (R : J → Subgroup Γ) (x₀ : J) (t s : ℕ) (y : J) : Prop :=
  ∀ b ∈ lower d θ R x₀ t, s ≤ lev d θ x₀ (b • y)

omit [MulAction Γ J] in
theorem lower_mono {s t : ℕ} (h : s ≤ t) : lower d θ R x₀ s ≤ lower d θ R x₀ t :=
  Subgroup.closure_mono fun _ ⟨y, hy, hr⟩ => ⟨y, by omega, hr⟩

omit [MulAction Γ J] in
theorem mem_lower {t : ℕ} {y : J} (hy : lev d θ x₀ y < t) {r : Γ} (hr : r ∈ R y) :
    r ∈ lower d θ R x₀ t := Subgroup.subset_closure ⟨y, hy, hr⟩

theorem High.smul {t s : ℕ} {y : J} (h : High d θ R x₀ t s y) {a : Γ}
    (ha : a ∈ lower d θ R x₀ t) : High d θ R x₀ t s (a • y) := fun b hb => by
  rw [← mul_smul]
  exact h _ (mul_mem hb ha)

theorem High.self {t s : ℕ} {y : J} (h : High d θ R x₀ t s y) : s ≤ lev d θ x₀ y := by
  simpa using h 1 (one_mem _)

theorem High.mono {t t' s : ℕ} {y : J} (h : High d θ R x₀ t s y) (ht : t' ≤ t) :
    High d θ R x₀ t' s y := fun b hb => h b (lower_mono ht hb)

theorem same_lower (H : Rot d θ T R x₀) {t : ℕ} {a : Γ} (ha : a ∈ lower d θ R x₀ t) :
    ∀ {y : J}, Free Γ x₀ y → High d θ R x₀ t (t + 1) y → Same d y (a • x₀) x₀ := by
  induction ha using Subgroup.closure_induction with
  | mem r hr =>
    obtain ⟨y₁, hy₁, hr⟩ := hr
    intro y hy hh
    by_cases h1 : r = 1
    · rw [h1, one_smul]
      exact fun _ _ => rfl
    have hf : Free Γ x₀ y₁ := H.base y₁ r hr h1
    have hrl := mem_lower (d := d) (θ := θ) (x₀ := x₀) hy₁ hr
    have s1 := H.same_of_lev hy.ne'.symm hf.ne'.symm (y := y) (y' := y₁) (by
      have := hh.self; omega)
    have s2 := H.same_of_lev (hy.smul r⁻¹).ne'.symm hf.ne'.symm (y := r⁻¹ • y) (y' := y₁) (by
      have := hh _ (inv_mem hrl); omega)
    have s3 := s2.smul H r
    rw [smul_inv_smul, H.fix y₁ r hr] at s3
    exact s3.trans s1.symm
  | one => intro y _ _; rw [one_smul]; exact fun _ _ => rfl
  | mul a b ha hb iha ihb =>
    intro y hy hh
    have s1 := (ihb (hy.smul a⁻¹) (hh.smul (inv_mem ha))).smul H a
    rw [smul_inv_smul, ← mul_smul] at s1
    exact s1.trans (iha hy hh)
  | inv a ha iha =>
    intro y hy hh
    have s1 := (iha (hy.smul a) (hh.smul ha)).smul H a⁻¹
    rw [inv_smul_smul, inv_smul_smul] at s1
    exact s1.symm

-- Words with `p` rotations of level at most `t`, separated by elements of `lower t`.
inductive Word (d : J → J → J → ℝ) (θ : ℝ) (R : J → Subgroup Γ) (x₀ : J) (t : ℕ) : ℕ → Γ → Prop
  | nil {a : Γ} (ha : a ∈ lower d θ R x₀ t) : Word d θ R x₀ t 0 a
  | cons {p : ℕ} {b r a : Γ} {y : J} (hb : b ∈ lower d θ R x₀ t) (hy : lev d θ x₀ y < t + 1)
      (hr : r ∈ R y) (ha : Word d θ R x₀ t p a) : Word d θ R x₀ t (p + 1) (b * r * a)

omit [MulAction Γ J] in
theorem Word.mul_left {t p : ℕ} {a c : Γ} (h : Word d θ R x₀ t p a)
    (hc : c ∈ lower d θ R x₀ t) : Word d θ R x₀ t p (c * a) := by
  cases h with
  | nil ha => exact .nil (mul_mem hc ha)
  | cons hb hy hr ha =>
    rw [← mul_assoc, ← mul_assoc]
    exact .cons (mul_mem hc hb) hy hr ha

omit [MulAction Γ J] in
theorem exists_word {t : ℕ} {a : Γ} (ha : a ∈ lower d θ R x₀ (t + 1)) :
    ∃ p, Word d θ R x₀ t p a := by
  induction ha using Subgroup.closure_induction_left with
  | one => exact ⟨0, .nil (one_mem _)⟩
  | mul_left r hr a _ ih =>
    obtain ⟨y, hy, hr⟩ := hr
    obtain ⟨p, hp⟩ := ih
    have := Word.cons (one_mem _) hy hr hp
    rw [one_mul] at this
    exact ⟨_, this⟩
  | inv_mul_cancel r hr a _ ih =>
    obtain ⟨y, hy, hr⟩ := hr
    obtain ⟨p, hp⟩ := ih
    have := Word.cons (one_mem _) hy (inv_mem hr) hp
    rw [one_mul] at this
    exact ⟨_, this⟩

-- Minimal word length relative to `lower t`.
def Minimal (d : J → J → J → ℝ) (θ : ℝ) (R : J → Subgroup Γ) (x₀ : J) (t p : ℕ) (a : Γ) : Prop :=
  Word d θ R x₀ t p a ∧ ∀ q < p, ¬ Word d θ R x₀ t q a

omit [MulAction Γ J] in
theorem exists_minimal {t : ℕ} {a : Γ} (ha : a ∈ lower d θ R x₀ (t + 1)) :
    ∃ p, Minimal d θ R x₀ t p a := by
  classical
  exact ⟨Nat.find (exists_word ha), Nat.find_spec (exists_word ha), fun q hq =>
    Nat.find_min (exists_word ha) hq⟩

-- First rotation in a minimal word.
theorem Minimal.exists_cons (H : Rot d θ T R x₀) {t p : ℕ} {a : Γ}
    (h : Minimal d θ R x₀ t (p + 1) a) : ∃ (b r a' : Γ) (y : J), a = b * r * a' ∧
      b ∈ lower d θ R x₀ t ∧ r ∈ R y ∧ r ≠ 1 ∧ lev d θ x₀ y = t ∧ High d θ R x₀ t t y ∧
      Minimal d θ R x₀ t p a' ∧ ∀ (q : ℕ) (b' r' a'' : Γ) (y' : J), p = q + 1 →
        a' = b' * r' * a'' → b' ∈ lower d θ R x₀ t → r' ∈ R y' → Word d θ R x₀ t q a'' →
          b' • y' ≠ y := by
  obtain ⟨hw, hmin⟩ := h
  cases hw with
  | @cons _ b r a' y hb hy hr ha' =>
    have hhigh : High d θ R x₀ t t y := by
      intro c hc
      by_contra hlt
      push Not at hlt
      have h1 := mem_lower (d := d) (θ := θ) (x₀ := x₀) hlt (H.conj c y r hr)
      have h2 : r ∈ lower d θ R x₀ t := by
        have := mul_mem (mul_mem (inv_mem hc) h1) hc
        simpa [mul_assoc] using this
      exact hmin p (by omega) (ha'.mul_left (mul_mem hb h2))
    refine ⟨b, r, a', y, rfl, hb, hr, ?_, ?_, hhigh, ⟨ha', ?_⟩, ?_⟩
    · rintro rfl
      rw [mul_one] at hmin
      exact hmin p (by omega) (ha'.mul_left hb)
    · have := hhigh.self; omega
    · intro q hq hw
      exact hmin (q + 1) (by omega) (.cons hb hy hr hw)
    · rintro q b' r' a'' y' rfl rfl hb' hr' hw rfl
      have h1 : r * (b' * r' * b'⁻¹) ∈ R (b' • y') := mul_mem hr (H.conj b' y' r' hr')
      have h2 : b * r * (b' * r' * a'') = b * (r * (b' * r' * b'⁻¹)) * (b' * a'') := by group
      rw [h2] at hmin
      exact hmin (q + 1) (by omega) (.cons hb hy h1 (hw.mul_left hb'))

-- Exclusion of an index as a first rotation.
def NotFirst (d : J → J → J → ℝ) (θ : ℝ) (R : J → Subgroup Γ) (x₀ : J) (t p : ℕ) (a : Γ)
    (y : J) : Prop := ∀ (q : ℕ) (b' r' a'' : Γ) (y' : J), p = q + 1 → a = b' * r' * a'' →
  b' ∈ lower d θ R x₀ t → r' ∈ R y' → Word d θ R x₀ t q a'' → b' • y' ≠ y

-- Projection bound for the orbit of `lower t`.
def Near (d : J → J → J → ℝ) (θ : ℝ) (R : J → Subgroup Γ) (x₀ : J) (t : ℕ) : Prop :=
  ∀ a ∈ lower d θ R x₀ t, ∀ y, Free Γ x₀ y → High d θ R x₀ t t y → d y x₀ (a • x₀) ≤ 4 * θ

theorem angle_aux (H : Rot d θ T R x₀) {t : ℕ} (hN : Near d θ R x₀ t) {b r a' : Γ} {y : J}
    (hb : b ∈ lower d θ R x₀ t) (hr : r ∈ R y) (hr1 : r ≠ 1) (hh : High d θ R x₀ t t y)
    (ha : d y x₀ (a' • x₀) ≤ 6 * θ) :
    d y x₀ (r • x₀) - 10 * θ ≤ d (b • y) x₀ ((b * r * a') • x₀) := by
  have hf : Free Γ x₀ y := H.base y r hr hr1
  have e0 := H.equiv b y (b⁻¹ • x₀) ((r * a') • x₀)
  rw [smul_inv_smul, ← mul_smul, ← mul_assoc] at e0
  have e1 := H.equiv r y x₀ (a' • x₀)
  rw [H.fix y r hr, ← mul_smul] at e1
  have h1 := hN b⁻¹ (inv_mem hb) y hf hh
  have h2 := H.rot y r hr hr1 x₀ hf.ne'
  have t1 := H.tri y x₀ (b⁻¹ • x₀) (r • x₀) hf.ne' (hf.ne _) (hf.ne _)
  have t2 := H.tri y (b⁻¹ • x₀) ((r * a') • x₀) (r • x₀) (hf.ne _) (hf.ne _) (hf.ne _)
  have e2 := H.symm y ((r * a') • x₀) (r • x₀) (hf.ne _) (hf.ne _)
  linarith

theorem rest_le (H : Rot d θ T R x₀) {t : ℕ} (hN : Near d θ R x₀ t) :
    ∀ (p : ℕ) (a : Γ), Minimal d θ R x₀ t p a → ∀ y, Free Γ x₀ y → lev d θ x₀ y = t →
      High d θ R x₀ t t y → NotFirst d θ R x₀ t p a y → d y x₀ (a • x₀) ≤ 6 * θ
  | 0, a, ha, y, hf, _, hh, _ => by
    have hθ := H.θ_nonneg
    cases ha.1 with
    | nil ha => linarith [hN a ha y hf hh]
  | p + 1, a, ha, y, hf, hly, hh, hnf => by
    have hθ := H.θ_nonneg
    have hT := H.big
    obtain ⟨b, r, a', y₁, rfl, hb, hr, hr1, hl₁, hh₁, hm, hnf₁⟩ := ha.exists_cons H
    have hf₁ : Free Γ x₀ y₁ := H.base y₁ r hr hr1
    have hZ : b • y₁ ≠ y := hnf p b r a' y₁ rfl rfl hb hr hm.1
    have hang := H.angle_aux hN hb hr hr1 hh₁ (rest_le H hN p a' hm y₁ hf₁ hl₁ hh₁ hnf₁)
    have hang' := H.rot y₁ r hr hr1 x₀ hf₁.ne'
    set z := (b * r * a') • x₀ with hz
    have hfZ := hf₁.smul b
    have h1 := H.le_of_lev_le hfZ.ne'.symm hf.ne'.symm hZ (by have := hh₁ b hb; omega)
    have t1 := H.tri (b • y₁) x₀ y z hfZ.ne' hZ.symm (hfZ.ne _)
    have e1 := H.symm (b • y₁) y z hZ.symm (hfZ.ne _)
    have s1 := H.strong (b • y₁) z y (hfZ.ne _) hZ.symm (hf.ne _) (by linarith) x₀ hf.ne'
    have e2 := H.symm y x₀ z hf.ne' (hf.ne _)
    have e3 := H.symm y x₀ (b • y₁) hf.ne' hZ
    have t2 := H.tri y x₀ (b • x₀) (b • y₁) hf.ne' (hf.ne _) hZ
    have h2 := hN b hb y hf hh
    have h3 := H.le_of_lev_le (hf.smul b⁻¹).ne'.symm hf₁.ne'.symm
      (fun e => hZ (inv_smul_eq_iff.mp e).symm) (by have := hh _ (inv_mem hb); omega)
    have e4 := H.equiv b (b⁻¹ • y) x₀ y₁
    rw [smul_inv_smul] at e4
    linarith

theorem exists_first (H : Rot d θ T R x₀) {t : ℕ} (hN : Near d θ R x₀ t) {p : ℕ} {a : Γ}
    (h : Minimal d θ R x₀ t (p + 1) a) : ∃ (b r a' : Γ) (y : J), a = b * r * a' ∧
      b ∈ lower d θ R x₀ t ∧ r ∈ R y ∧ r ≠ 1 ∧ lev d θ x₀ y = t ∧ High d θ R x₀ t t y ∧
      Minimal d θ R x₀ t p a' ∧ NotFirst d θ R x₀ t p a' y ∧
      T - 10 * θ ≤ d (b • y) x₀ (a • x₀) ∧
      d y x₀ (r • x₀) - 10 * θ ≤ d (b • y) x₀ (a • x₀) := by
  obtain ⟨b, r, a', y₁, rfl, hb, hr, hr1, hl₁, hh₁, hm, hnf₁⟩ := h.exists_cons H
  have hf₁ : Free Γ x₀ y₁ := H.base y₁ r hr hr1
  have h1 := H.angle_aux hN hb hr hr1 hh₁ (H.rest_le hN p a' hm y₁ hf₁ hl₁ hh₁ hnf₁)
  exact ⟨b, r, a', y₁, rfl, hb, hr, hr1, hl₁, hh₁, hm, hnf₁,
    by linarith [H.rot y₁ r hr hr1 x₀ hf₁.ne'], h1⟩

theorem first_le (H : Rot d θ T R x₀) {t : ℕ} {b : Γ} {y Y : J} (hb : b ∈ lower d θ R x₀ t)
    (hf : Free Γ x₀ y) (hF : Free Γ x₀ Y) (hl : lev d θ x₀ y = t)
    (hH : High d θ R x₀ (t + 1) (t + 1) Y) : Y ≠ b • y ∧ d Y x₀ (b • y) ≤ 2 * θ := by
  have h1 := hH _ (inv_mem (lower_mono (Nat.le_succ t) hb))
  have hne : b⁻¹ • Y ≠ y := by rintro rfl; omega
  have hne' : Y ≠ b • y := fun e => hne (by rw [e, inv_smul_smul])
  have h3 := H.le_of_lev_le (hF.smul b⁻¹).ne'.symm hf.ne'.symm hne (by omega)
  have e4 := H.equiv b (b⁻¹ • Y) x₀ y
  rw [smul_inv_smul] at e4
  have s := H.same_lower hb hF (hH.mono (Nat.le_succ t)) (b • y) hne'.symm
  exact ⟨hne', by linarith⟩

theorem crossing_le (H : Rot d θ T R x₀) {t : ℕ} (hN : Near d θ R x₀ t) :
    ∀ (p : ℕ) (a : Γ), Minimal d θ R x₀ t p a → ∀ y, Free Γ x₀ y → lev d θ x₀ y = t →
      NotFirst d θ R x₀ t p a y → ∀ Y, Free Γ x₀ Y → High d θ R x₀ (t + 1) (t + 1) Y →
        d Y y (a • x₀) ≤ 4 * θ
  | 0, a, ha, y, hf, hly, _, Y, hF, hH => by
    have hθ := H.θ_nonneg
    obtain ⟨hne, h1⟩ := H.first_le (one_mem _) hf hF hly hH
    rw [one_smul] at hne h1
    cases ha.1 with
    | nil ha =>
      have s := H.same_lower ha hF (hH.mono (Nat.le_succ t)) y hne.symm
      have e := H.symm Y y (a • x₀) hne.symm (hF.ne _)
      linarith
  | p + 1, a, ha, y, hf, hly, hnf, Y, hF, hH => by
    have hθ := H.θ_nonneg
    have hT := H.big
    obtain ⟨b, r, a', y₁, rfl, hb, hr, hr1, hl₁, hh₁, hm, hnf₁, hang, -⟩ := H.exists_first hN ha
    have hf₁ : Free Γ x₀ y₁ := H.base y₁ r hr hr1
    have hZ : b • y₁ ≠ y := hnf p b r a' y₁ rfl rfl hb hr hm.1
    set z := (b * r * a') • x₀ with hz
    have hfZ := hf₁.smul b
    obtain ⟨hYZ, h1⟩ := H.first_le hb hf₁ hF hl₁ hH
    obtain ⟨hYy, h2⟩ := H.first_le (one_mem _) hf hF hly hH
    rw [one_smul] at hYy h2
    have h3 := H.le_of_lev_le hfZ.ne'.symm hf.ne'.symm hZ (by have := hh₁ b hb; omega)
    have t1 := H.tri (b • y₁) x₀ y z hfZ.ne' hZ.symm (hfZ.ne _)
    have t2 := H.tri (b • y₁) y Y z hZ.symm hYZ (hfZ.ne _)
    by_cases hc : θ < d (b • y₁) z Y
    · have s := H.strong (b • y₁) z Y (hfZ.ne _) hYZ (hF.ne _) hc y hYy.symm
      have e1 := H.symm Y y z hYy.symm (hF.ne _)
      have e2 := H.symm Y (b • y₁) x₀ hYZ.symm hF.ne'
      have t3 := H.tri Y (b • y₁) x₀ y hYZ.symm hF.ne' hYy.symm
      linarith
    · push Not at hc
      have e0 := H.symm (b • y₁) Y z hYZ (hfZ.ne _)
      have s := H.strong (b • y₁) y Y hZ.symm hYZ hYy.symm (by linarith) z (hF.ne _)
      have hbr : b * r ∈ lower d θ R x₀ (t + 1) :=
        mul_mem (lower_mono (Nat.le_succ t) hb) (mem_lower (by omega) hr)
      have h4 := crossing_le H hN p a' hm y₁ hf₁ hl₁ hnf₁ _ (hF.smul (b * r)⁻¹)
        (hH.smul (inv_mem hbr))
      have e1 := H.equiv (b * r) ((b * r)⁻¹ • Y) y₁ (a' • x₀)
      rw [smul_inv_smul, mul_smul, H.fix y₁ r hr, ← mul_smul] at e1
      linarith

theorem near (H : Rot d θ T R x₀) : ∀ t : ℕ, Near d θ R x₀ t
  | 0 => fun a ha y hf _ => by
    have hθ := H.θ_nonneg
    have : a = 1 := by
      have h0 : lower d θ R x₀ 0 = ⊥ := by
        rw [lower, Subgroup.closure_eq_bot_iff]
        rintro r ⟨y, hy, -⟩
        omega
      rw [h0] at ha
      exact Subgroup.mem_bot.1 ha
    rw [this, one_smul]
    linarith [H.diag y x₀ hf.ne']
  | t + 1 => fun a ha Y hF hH => by
    have hθ := H.θ_nonneg
    have hT := H.big
    have hN := near H t
    obtain ⟨p, hp⟩ := exists_minimal ha
    rcases p with _ | p
    · cases hp.1 with
      | nil ha =>
        have s := H.same_lower ha hF (hH.mono (Nat.le_succ t)) x₀ hF.ne'
        have e := H.symm Y x₀ (a • x₀) hF.ne' (hF.ne _)
        linarith [H.diag Y x₀ hF.ne']
    · obtain ⟨b, r, a', y₁, rfl, hb, hr, hr1, hl₁, hh₁, hm, hnf₁, hang, -⟩ := H.exists_first hN hp
      have hf₁ : Free Γ x₀ y₁ := H.base y₁ r hr hr1
      set z := (b * r * a') • x₀ with hz
      have hfZ := hf₁.smul b
      obtain ⟨hYZ, h1⟩ := H.first_le hb hf₁ hF hl₁ hH
      have t2 := H.tri (b • y₁) x₀ Y z hfZ.ne' hYZ (hfZ.ne _)
      by_cases hc : θ < d (b • y₁) z Y
      · have s := H.strong (b • y₁) z Y (hfZ.ne _) hYZ (hF.ne _) hc x₀ hF.ne'
        have e1 := H.symm Y x₀ z hF.ne' (hF.ne _)
        have e2 := H.symm Y (b • y₁) x₀ hYZ.symm hF.ne'
        linarith
      · push Not at hc
        have e0 := H.symm (b • y₁) Y z hYZ (hfZ.ne _)
        have s := H.strong (b • y₁) x₀ Y hfZ.ne' hYZ hF.ne' (by linarith) z (hF.ne _)
        have hbr : b * r ∈ lower d θ R x₀ (t + 1) :=
          mul_mem (lower_mono (Nat.le_succ t) hb) (mem_lower (by omega) hr)
        have h4 := H.crossing_le hN p a' hm y₁ hf₁ hl₁ hnf₁ _ (hF.smul (b * r)⁻¹)
          (hH.smul (inv_mem hbr))
        have e1 := H.equiv (b * r) ((b * r)⁻¹ • Y) y₁ (a' • x₀)
        rw [smul_inv_smul, mul_smul, H.fix y₁ r hr, ← mul_smul] at e1
        linarith

-- Greendlinger induction for an abstract rotation family.
theorem induction (H : Rot d θ T R x₀) {P : Γ → Prop} (h1 : P 1)
    (hstep : ∀ k y r, r ∈ R y → r ≠ 1 → Free Γ x₀ y →
      d y x₀ (r • x₀) - 18 * θ ≤ d y x₀ (k • x₀) → P (r * k) → P k)
    {k : Γ} (hk : k ∈ Subgroup.closure {r | ∃ y, r ∈ R y}) : P k := by
  have key : ∀ t : ℕ, ∀ a ∈ lower d θ R x₀ t, P a := by
    intro t
    induction t with
    | zero =>
      intro a ha
      have h0 : lower d θ R x₀ 0 = ⊥ := by
        rw [lower, Subgroup.closure_eq_bot_iff]
        rintro r ⟨y, hy, -⟩
        omega
      rw [h0] at ha
      rwa [Subgroup.mem_bot.1 ha]
    | succ t ih =>
      have hw : ∀ p a, Word d θ R x₀ t p a → P a := by
        intro p
        induction p using Nat.strong_induction_on with
        | _ p ihp =>
          intro a ha
          classical
          have hE : ∃ q, Word d θ R x₀ t q a := ⟨p, ha⟩
          have hm : ∃ q, Minimal d θ R x₀ t q a ∧ q ≤ p :=
            ⟨Nat.find hE, ⟨Nat.find_spec hE, fun q hq => Nat.find_min hE hq⟩,
              Nat.find_min' hE ha⟩
          obtain ⟨q, hq, hqp⟩ := hm
          rcases q with _ | q
          · cases hq.1 with
            | nil ha => exact ih a ha
          · obtain ⟨b, r, a', y₁, rfl, hb, hr, hr1, -, hh₁, hm, -, -, hang⟩ :=
              H.exists_first (H.near t) hq
            have hf₁ : Free Γ x₀ y₁ := H.base y₁ r hr hr1
            have hang' : d (b • y₁) x₀ ((b * r⁻¹ * b⁻¹) • x₀) - 18 * θ ≤
                d (b • y₁) x₀ ((b * r * a') • x₀) := by
              have e0 := H.equiv b y₁ (b⁻¹ • x₀) (r⁻¹ • b⁻¹ • x₀)
              rw [smul_inv_smul, ← mul_smul, ← mul_smul] at e0
              have e1 := H.equiv r y₁ (b⁻¹ • x₀) (r⁻¹ • b⁻¹ • x₀)
              rw [smul_inv_smul, H.fix y₁ r hr] at e1
              have e2 := H.equiv r y₁ (b⁻¹ • x₀) x₀
              rw [H.fix y₁ r hr] at e2
              have h1 := H.near t b⁻¹ (inv_mem hb) y₁ hf₁ hh₁
              have n0 := hf₁.ne'
              have n1 := hf₁.ne b⁻¹
              have n2 := hf₁.ne r
              have n3 : r • b⁻¹ • x₀ ≠ y₁ := by rw [← mul_smul]; exact hf₁.ne _
              have t1 := H.tri y₁ (r • b⁻¹ • x₀) (r • x₀) (b⁻¹ • x₀) n3 n2 n1
              have t2 := H.tri y₁ (r • x₀) x₀ (b⁻¹ • x₀) n2 n0 n1
              have e3 := H.symm y₁ (r • x₀) x₀ n2 n0
              have e4 := H.symm y₁ (b⁻¹ • x₀) x₀ n1 n0
              linarith
            refine hstep _ (b • y₁) (b * r⁻¹ * b⁻¹) (H.conj b y₁ _ (inv_mem hr)) ?_
              (Free.smul hf₁ b) hang' ?_
            · intro h
              apply hr1
              have h2 := congrArg (fun z => b⁻¹ * z * b) h
              simpa [mul_assoc] using h2
            have e : b * r⁻¹ * b⁻¹ * (b * r * a') = b * a' := by group
            rw [e]
            exact ihp q (by omega) _ (hm.1.mul_left hb)
      intro a ha
      obtain ⟨p, hp⟩ := exists_word ha
      exact hw p a hp
  have hex : ∃ t, k ∈ lower d θ R x₀ t := by
    induction hk using Subgroup.closure_induction with
    | mem r hr =>
      obtain ⟨y, hr⟩ := hr
      exact ⟨lev d θ x₀ y + 1, mem_lower (Nat.lt_succ_self _) hr⟩
    | one => exact ⟨0, one_mem _⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨s, hs⟩ := iha
      obtain ⟨t, ht⟩ := ihb
      exact ⟨max s t, mul_mem (lower_mono (le_max_left s t) hs) (lower_mono (le_max_right s t) ht)⟩
    | inv a _ iha =>
      obtain ⟨s, hs⟩ := iha
      exact ⟨s, inv_mem hs⟩
  obtain ⟨t, ht⟩ := hex
  exact key t k ht

end Rot

end MathlibExt.GroupTheory.BoundedBurnside
