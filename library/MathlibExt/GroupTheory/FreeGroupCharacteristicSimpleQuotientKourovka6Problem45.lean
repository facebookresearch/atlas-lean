/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.FreeGroup.Orbit
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.GroupTheory.ProjectionComplex.Reconstruction

/-!
# Infinite simple characteristic quotients of free groups

For each finite rank at least two there is a characteristic subgroup of the free group whose
quotient is infinite and simple.
-/

/-! ## Stabilizers of spinning families -/

section

open ProjectionComplex
open scoped ENNReal

namespace Spin

section

variable {I G : Type*} [Group G] [MulAction G I]

private structure Setup (d : I → I → I → ℝ≥0∞) (t R : ℝ≥0∞) (M : I → Subgroup G) : Prop where
  ax : StrongProjectionAxioms d t
  ht : t ≠ ⊤
  inv : ∀ (g : G) y x z, d (g • y) (g • x) (g • z) = d y x z
  stab : ∀ y, ∀ h ∈ M y, h • y = y
  conj : ∀ (g : G) y, ∀ h ∈ M y, g * h * g⁻¹ ∈ M (g • y)
  spin : ∀ y, ∀ h ∈ M y, h ≠ 1 → ∀ x, x ≠ y → R ≤ d y x (h • x)
  hR : 10 * t < R

/-- `y` separates `z` from `W`. -/
private def Sep (d : I → I → I → ℝ≥0∞) (t : ℝ≥0∞) (W : Set I) (z y : I) : Prop :=
  y ∉ W ∧ y ≠ z ∧ ∀ x ∈ W, t < d y x z

private def Front (d : I → I → I → ℝ≥0∞) (t : ℝ≥0∞) (W : Set I) : Set I :=
  {z | z ∉ W ∧ ∀ y, ¬ Sep d t W z y}

private def KK (M : I → Subgroup G) (W : Set I) : Subgroup G := ⨆ y ∈ W, M y

variable {d : I → I → I → ℝ≥0∞} {t R : ℝ≥0∞} {M : I → Subgroup G}

omit [MulAction G I] in
private theorem mem_KK {W : Set I} {y : I} (hy : y ∈ W) {h : G} (hh : h ∈ M y) : h ∈ KK M W :=
  (le_iSup₂ (f := fun y (_ : y ∈ W) => M y) y hy) hh

omit [MulAction G I] in
private theorem KK_induction {W : Set I} {p : G → Prop} (one : p 1)
    (mul : ∀ y ∈ W, ∀ s ∈ M y, ∀ k, p k → p (s * k)) : ∀ k ∈ KK M W, p k := by
  intro k hk
  have : KK M W = Subgroup.closure (⋃ y ∈ W, (M y : Set G)) := by
    simp only [KK, Subgroup.closure_iUnion, Subgroup.closure_eq]
  rw [this] at hk
  refine Subgroup.closure_induction_left (p := fun k _ => p k) one ?_ ?_ hk
  · intro x hx y _ hy
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hx
    exact mul z hz x hxz y hy
  · intro x hx y _ hy
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hx
    exact mul z hz _ ((M z).inv_mem hxz) y hy

omit [MulAction G I] in
private theorem KK_mono {W W' : Set I} (h : W ⊆ W') : KK M W ≤ KK M W' :=
  iSup₂_le fun _ hy _ hh => mem_KK (h hy) hh

namespace Setup

variable (S : Setup d t R M)
include S

private theorem inv' (g : G) (y x z : I) : d y (g • x) (g • z) = d (g⁻¹ • y) x z := by
  rw [← S.inv g (g⁻¹ • y) x z, smul_inv_smul]

private theorem same {y x z : I} (h1 : x ≠ y) (h2 : z ≠ y) (h : t < d y x z) {w : I} (hw : w ≠ z) :
    d z x w = d z y w := by
  have hxz : x ≠ z := by
    rintro rfl
    exact absurd h (not_lt.2 (S.ax.diagonal y x h1))
  exact S.ax.strong y x z h1 h2 hxz h w hw

private theorem sep_same {W : Set I} {z y : I} (h : Sep d t W z y) {x w : I} (hx : x ∈ W)
    (hw : w ≠ z) : d z x w = d z y w :=
  S.same (fun e => h.1 (by rwa [← e])) (Ne.symm h.2.1) (h.2.2 x hx) hw

private theorem front_near {W : Set I} {z v x : I} (hz : z ∉ W) (hz' : z ∉ Front d t W)
    (hv : v ∈ Front d t W) (hx : x ∈ W) : d z x v ≤ t := by
  have hvz : v ≠ z := fun e => hz' (e ▸ hv)
  have : ∃ y, Sep d t W z y := by
    by_contra h
    exact hz' ⟨hz, not_exists.1 h⟩
  obtain ⟨y, hy⟩ := this
  by_contra h
  rw [not_le] at h
  refine hv.2 z ⟨hz, hvz.symm, fun x' hx' => ?_⟩
  rwa [S.sep_same hy hx' hvz, ← S.sep_same hy hx hvz]

private theorem small_out {W : Set I} (hW : W.Nonempty) {z a b : I} (hz : z ∉ W ∪ Front d t W)
    (ha : a ∈ W ∪ Front d t W) (hb : b ∈ W ∪ Front d t W) : d z a b ≤ 2 * t := by
  have hz1 : z ∉ W := fun h => hz (Or.inl h)
  have hz2 : z ∉ Front d t W := fun h => hz (Or.inr h)
  have hne : ∀ {c}, c ∈ W ∪ Front d t W → c ≠ z := fun hc e => hz (e ▸ hc)
  have : ∃ y, Sep d t W z y := by
    by_contra h
    exact hz2 ⟨hz1, not_exists.1 h⟩
  obtain ⟨y, hy⟩ := this
  obtain ⟨x, hx⟩ := hW
  have key : ∀ {c}, c ∈ W ∪ Front d t W → d z x c ≤ t := by
    intro c hc
    rcases hc with hc | hc
    · rw [S.sep_same hy hx (hne (Or.inl hc)), ← S.sep_same hy hc (hne (Or.inl hc))]
      exact S.ax.diagonal z c (hne (Or.inl hc))
    · exact S.front_near hz1 hz2 hc hx
  calc d z a b ≤ d z a x + d z x b := S.ax.triangle z a x b (hne ha) (hne (Or.inl hx)) (hne hb)
    _ ≤ t + t := by
      rw [S.ax.symmetry z a x (hne ha) (hne (Or.inl hx))]
      exact add_le_add (key ha) (key hb)
    _ = 2 * t := (two_mul t).symm

end Setup

private structure Windmill (d : I → I → I → ℝ≥0∞) (t : ℝ≥0∞) (M : I → Subgroup G) (u : I)
    (W : Set I) : Prop where
  base : u ∈ W
  smul : ∀ k ∈ KK M W, ∀ x ∈ W, k • x ∈ W
  small : ∀ z ∉ W, ∀ x ∈ W, ∀ x' ∈ W, d z x x' ≤ 2 * t
  stab : ∀ k ∈ KK M W, k • u = u → k ∈ M u

/-- Reduced products: head vertex, group element, end point. -/
private inductive Ch (d : I → I → I → ℝ≥0∞) (t : ℝ≥0∞) (M : I → Subgroup G) (W : Set I) :
    I → G → I → Prop
  | single {y : I} {s : G} {a : I} : y ∈ Front d t W → s ∈ M y → s ≠ 1 → a ∈ W ∪ Front d t W →
      a ≠ y → Ch d t M W y s a
  | cons {y y' : I} {s g : G} {a : I} : Ch d t M W y' g a → y ∈ Front d t W → y ≠ y' →
      s ∈ M y → s ≠ 1 → Ch d t M W y (s * g) a

/-- The next windmill. -/
private def next (d : I → I → I → ℝ≥0∞) (t : ℝ≥0∞) (M : I → Subgroup G) (W : Set I) : Set I :=
  {p | ∃ k ∈ KK M (W ∪ Front d t W), ∃ a ∈ W ∪ Front d t W, p = k • a}

omit [MulAction G I] in
private theorem Ch.head {W : Set I} {y : I} {g : G} {a : I} (h : Ch d t M W y g a) :
    y ∈ Front d t W := by
  cases h <;> assumption

omit [MulAction G I] in
private theorem Ch.end_mem {W : Set I} {y : I} {g : G} {a : I} (h : Ch d t M W y g a) :
    a ∈ W ∪ Front d t W := by
  induction h with
  | single _ _ _ h _ => exact h
  | cons _ _ _ _ _ ih => exact ih

omit [MulAction G I] in
private theorem Ch.mem {W : Set I} {y : I} {g : G} {a : I} (h : Ch d t M W y g a) :
    g ∈ KK M (W ∪ Front d t W) := by
  induction h with
  | single hy hs _ _ _ => exact mem_KK (Or.inr hy) hs
  | cons _ hy _ hs _ ih => exact mul_mem (mem_KK (Or.inr hy) hs) ih

namespace Setup

variable (S : Setup d t R M) {u : I} {W : Set I}
include S

private theorem front_dist (hW : Windmill d t M u W) {v y x : I} (hv : v ∈ Front d t W) (hy : y ∉ W)
    (hyv : y ≠ v) (hx : x ∈ W) : d y x v ≤ 3 * t := by
  have : ∃ x' ∈ W, d y x' v ≤ t := by
    by_contra h
    push Not at h
    exact hv.2 y ⟨hy, hyv, h⟩
  obtain ⟨x', hx', h⟩ := this
  have hne : ∀ {c}, c ∈ W → c ≠ y := fun hc e => hy (e ▸ hc)
  calc d y x v ≤ d y x x' + d y x' v := S.ax.triangle y x x' v (hne hx) (hne hx') hyv.symm
    _ ≤ 2 * t + t := add_le_add (hW.small y hy x hx x' hx') h
    _ = 3 * t := by ring

private theorem front_pair (hW : Windmill d t M u W) {y a b : I} (hy : y ∈ Front d t W)
    (ha : a ∈ W ∪ Front d t W) (hb : b ∈ W ∪ Front d t W) (hay : a ≠ y) (hby : b ≠ y) :
    d y a b ≤ 6 * t := by
  have huy : u ≠ y := fun e => hy.1 (e ▸ hW.base)
  have key : ∀ {c}, c ∈ W ∪ Front d t W → c ≠ y → d y u c ≤ 3 * t := by
    intro c hc hcy
    rcases hc with hc | hc
    · exact (hW.small y hy.1 u hW.base c hc).trans (by gcongr; norm_num)
    · exact S.front_dist hW hc hy.1 hcy.symm hW.base
  calc d y a b ≤ d y a u + d y u b := S.ax.triangle y a u b hay huy hby
    _ ≤ 3 * t + 3 * t := by
      rw [S.ax.symmetry y a u hay huy]
      exact add_le_add (key ha hay) (key hb hby)
    _ = 6 * t := by ring

private theorem large_of {x : ℝ≥0∞} (h : R ≤ x + 7 * t) : 2 * t < x := by
  by_contra hx
  rw [not_lt] at hx
  have h1 : R ≤ 10 * t := h.trans <| (add_le_add hx le_rfl).trans <| by
    rw [← add_mul]
    gcongr
    norm_num
  exact absurd S.hR (not_lt.2 h1)

omit [Group G] [MulAction G I] S in
private theorem t_le_two : t ≤ 2 * t := by
  rw [two_mul]
  exact le_self_add

/-- The angle at the head of a reduced product is large. -/
private theorem angle (hW : Windmill d t M u W) {y : I} {g : G} {a : I} (h : Ch d t M W y g a) :
    g • a ≠ y ∧ ∀ x ∈ W ∪ Front d t W, x ≠ y → R ≤ d y x (g • a) + 7 * t := by
  induction h with
  | @single y s a hy hs hs1 ha hay =>
    have hsa : s • a ≠ y := fun e => hay (smul_left_cancel s (e.trans (S.stab y s hs).symm))
    refine ⟨hsa, fun x hx hxy => ?_⟩
    calc R ≤ d y a (s • a) := S.spin y s hs hs1 a hay
      _ ≤ d y a x + d y x (s • a) := S.ax.triangle y a x _ hay hxy hsa
      _ ≤ 7 * t + d y x (s • a) := by
        gcongr
        exact (S.front_pair hW hy ha hx hay hxy).trans (by gcongr; norm_num)
      _ = _ := add_comm _ _
  | @cons y y' s g a hc hy hyy' hs hs1 ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h1 : t < d y' y (g • a) :=
      (t_le_two).trans_lt (S.large_of (ih2 y (Or.inr hy) hyy'))
    have h2 : g • a ≠ y := by
      intro e
      rw [e] at h1
      exact absurd h1 (not_lt.2 (S.ax.diagonal y' y hyy'))
    have h3 : (s * g) • a ≠ y := by
      rw [mul_smul]
      exact fun e => h2 (smul_left_cancel s (e.trans (S.stab y s hs).symm))
    refine ⟨h3, fun x hx hxy => ?_⟩
    have hy'y : y' ≠ y := hyy'.symm
    have hsy' : s • y' ≠ y := fun e => hy'y (smul_left_cancel s (e.trans (S.stab y s hs).symm))
    have h4 : d y (g • a) y' ≤ t := by
      rw [S.same ih1 hyy' (by rwa [S.ax.symmetry y' _ _ ih1 hyy']) hy'y]
      exact S.ax.diagonal y y' hy'y
    have h5 : d y (s • y') ((s * g) • a) ≤ t := by
      rw [mul_smul]
      conv_lhs => rw [← S.stab y s hs]
      rw [S.inv, S.ax.symmetry y _ _ hy'y h2]
      exact h4
    calc R ≤ d y y' (s • y') := S.spin y s hs hs1 y' hy'y
      _ ≤ d y y' x + d y x (s • y') := S.ax.triangle y _ x _ hy'y hxy hsy'
      _ ≤ d y y' x + (d y x ((s * g) • a) + d y ((s * g) • a) (s • y')) := by
        gcongr
        exact S.ax.triangle y _ _ _ hxy h3 hsy'
      _ ≤ 6 * t + (d y x ((s * g) • a) + t) := by
        gcongr
        · exact S.front_pair hW hy (Or.inr hc.head) hx hy'y hxy
        · rwa [S.ax.symmetry y _ _ h3 hsy']
      _ = _ := by ring

private theorem smul_front (hW : Windmill d t M u W) {c : G} (hc : c ∈ KK M W) {z : I}
    (hz : z ∈ Front d t W) : c • z ∈ Front d t W := by
  have hinv := (KK M W).inv_mem hc
  refine ⟨fun h => hz.1 (by simpa using hW.smul _ hinv _ h), fun y hy => ?_⟩
  refine hz.2 (c⁻¹ • y) ⟨fun h => hy.1 (by simpa using hW.smul _ hc _ h),
    fun h => hy.2.1 (by rw [← h, smul_inv_smul]), fun x hx => ?_⟩
  have := hy.2.2 (c • x) (hW.smul c hc x hx)
  rwa [S.inv'] at this

private theorem smul_union (hW : Windmill d t M u W) {c : G} (hc : c ∈ KK M W) {z : I}
    (hz : z ∈ W ∪ Front d t W) : c • z ∈ W ∪ Front d t W :=
  hz.imp (hW.smul c hc z) (S.smul_front hW hc)

private theorem ch_conj (hW : Windmill d t M u W) {c : G} (hc : c ∈ KK M W) {y : I} {g : G} {a : I}
    (h : Ch d t M W y g a) : Ch d t M W (c • y) (c * g * c⁻¹) (c • a) := by
  induction h with
  | single hy hs hs1 ha hay =>
    exact .single (S.smul_front hW hc hy) (S.conj c _ _ hs)
      (fun e => hs1 (conj_eq_one_iff.1 e)) (S.smul_union hW hc ha)
      (fun e => hay (smul_left_cancel c e))
  | @cons y y' s g a _ hy hyy' hs hs1 ih =>
    have : c * (s * g) * c⁻¹ = (c * s * c⁻¹) * (c * g * c⁻¹) := by group
    rw [this]
    exact .cons ih (S.smul_front hW hc hy) (fun e => hyy' (smul_left_cancel c e))
      (S.conj c _ _ hs) (fun e => hs1 (conj_eq_one_iff.1 e))

omit [MulAction G I] S in
/-- Multiplying a reduced product on the left by an element of a front group. -/
private theorem ch_mul {y y' : I} {s g : G} {a : I} (h : Ch d t M W y' g a) (hy : y ∈ Front d t W)
    (hs : s ∈ M y) : (s * g = 1 ∧ a ≠ y) ∨ ∃ y'', Ch d t M W y'' (s * g) a := by
  by_cases hs1 : s = 1
  · exact Or.inr ⟨y', by simpa [hs1] using h⟩
  by_cases hyy' : y = y'
  · subst hyy'
    cases h with
    | single _ hs' hs1' ha hay =>
      by_cases h1 : s * g = 1
      · exact Or.inl ⟨h1, hay⟩
      · exact Or.inr ⟨y, .single hy (mul_mem hs hs') h1 ha hay⟩
    | @cons _ y₂ s' g' _ hc _ hne hs' hs1' =>
      by_cases h1 : s * s' = 1
      · exact Or.inr ⟨y₂, by rwa [← mul_assoc, h1, one_mul]⟩
      · exact Or.inr ⟨y, by rw [← mul_assoc]; exact .cons hc hy hne (mul_mem hs hs') h1⟩
  · exact Or.inr ⟨y, .cons h hy hyy' hs hs1⟩

private theorem group_form (hW : Windmill d t M u W) :
    ∀ k ∈ KK M (W ∪ Front d t W), k ∈ KK M W ∨ ∃ y g k₀, k = g * k₀ ∧ k₀ ∈ KK M W ∧
      Ch d t M W y g (k₀ • u) := by
  apply KK_induction
  · exact Or.inl (one_mem _)
  · intro y hy s hs k hk
    rcases hy with hy | hy
    · have hsK := mem_KK (M := M) hy hs
      rcases hk with hk | ⟨y', g, k₀, rfl, hk₀, hc⟩
      · exact Or.inl (mul_mem hsK hk)
      · refine Or.inr ⟨s • y', s * g * s⁻¹, s * k₀, by group, mul_mem hsK hk₀, ?_⟩
        rw [mul_smul]
        exact S.ch_conj hW hsK hc
    · rcases hk with hk | ⟨y', g, k₀, rfl, hk₀, hc⟩
      · by_cases hs1 : s = 1
        · exact Or.inl (by simpa [hs1] using hk)
        · have := hW.smul k hk u hW.base
          exact Or.inr ⟨y, s, k, rfl, hk, .single hy hs hs1 (Or.inl this)
            (fun e => hy.1 (e ▸ this))⟩
      · rcases ch_mul hc hy hs with ⟨h1, _⟩ | ⟨y'', h⟩
        · exact Or.inl (by rwa [← mul_assoc, h1, one_mul])
        · exact Or.inr ⟨y'', s * g, k₀, by rw [mul_assoc], hk₀, h⟩

private theorem point_form (hW : Windmill d t M u W) {b : I} (hb : b ∈ W ∪ Front d t W) :
    ∀ k ∈ KK M (W ∪ Front d t W), k • b ∈ W ∪ Front d t W ∨ ∃ y g a, k • b = g • a ∧
      Ch d t M W y g a := by
  apply KK_induction
  · exact Or.inl (by simpa using hb)
  · intro y hy s hs k hk
    rw [mul_smul]
    rcases hy with hy | hy
    · have hsK := mem_KK (M := M) hy hs
      rcases hk with hk | ⟨y', g, a, hk, hc⟩
      · exact Or.inl (S.smul_union hW hsK hk)
      · refine Or.inr ⟨s • y', s * g * s⁻¹, s • a, ?_, S.ch_conj hW hsK hc⟩
        simp [hk, mul_smul]
    · rcases hk with hk | ⟨y', g, a, hk, hc⟩
      · by_cases hs1 : s = 1
        · exact Or.inl (by simpa [hs1] using hk)
        by_cases hky : k • b = y
        · exact Or.inl (by rwa [hky, S.stab y s hs, ← hky])
        · exact Or.inr ⟨y, s, k • b, rfl, .single hy hs hs1 hk hky⟩
      · rw [hk, ← mul_smul]
        rcases ch_mul hc hy hs with ⟨h1, _⟩ | ⟨y'', h⟩
        · exact Or.inl (by rw [h1, one_smul]; exact hc.end_mem)
        · exact Or.inr ⟨y'', s * g, a, rfl, h⟩

/-- Seen from outside the next windmill, reduced products move the end point little. -/
private theorem small_ch (hW : Windmill d t M u W) {y : I} {g : G} {a : I} (h : Ch d t M W y g a) :
    ∀ z ∉ next d t M W, ∀ x ∈ W ∪ Front d t W, d z x (g • a) ≤ 2 * t := by
  have hout : ∀ {z}, z ∉ next d t M W → ∀ {k}, k ∈ KK M (W ∪ Front d t W) →
      k • z ∉ next d t M W := by
    rintro z hz k hk ⟨k', hk', a, ha, e⟩
    exact hz ⟨k⁻¹ * k', mul_mem (inv_mem hk) hk', a, ha, by rw [mul_smul, ← e, inv_smul_smul]⟩
  have hout' : ∀ {z}, z ∉ next d t M W → z ∉ W ∪ Front d t W := fun hz h =>
    hz ⟨1, one_mem _, _, h, (one_smul _ _).symm⟩
  have step : ∀ {y : I} {s g : G} {a : I}, Ch d t M W y (s * g) a → s ∈ M y →
      (∀ z ∉ next d t M W, d z y (g • a) ≤ 2 * t) →
      ∀ z ∉ next d t M W, ∀ x ∈ W ∪ Front d t W, d z x ((s * g) • a) ≤ 2 * t := by
    intro y s g a hc hs H z hz x hx
    have hy := hc.head
    have hyz : y ≠ z := fun e => hout' hz (e ▸ Or.inr hy)
    have hxz : x ≠ z := fun e => hout' hz (e ▸ hx)
    have hpz : (s * g) • a ≠ z := fun e => hz ⟨s * g, hc.mem, a, hc.end_mem, e.symm⟩
    have hy' : d z y ((s * g) • a) ≤ 2 * t := by
      rw [mul_smul]
      conv_lhs => rw [← S.stab y s hs]
      rw [S.inv']
      exact H _ (hout hz (inv_mem (mem_KK (Or.inr hy) hs)))
    by_cases hxy : x = y
    · rwa [hxy]
    obtain ⟨h1, h2⟩ := S.angle hW hc
    have h3 := S.large_of (h2 x hx hxy)
    have h4 := h3.trans_le (S.ax.triangle y x z _ hxy hyz.symm h1)
    by_cases h5 : t < d y x z
    · rwa [S.same hxy hyz.symm h5 hpz]
    · have h6 : t < d y z ((s * g) • a) := by
        by_contra h6
        rw [not_lt] at h5 h6
        exact absurd h4 (not_lt.2 ((add_le_add h5 h6).trans (two_mul t).ge))
      rw [S.ax.symmetry y _ _ hyz.symm h1] at h6
      rw [S.ax.symmetry z _ _ hxz hpz, S.same h1 hyz.symm h6 hxz]
      exact S.small_out ⟨u, hW.base⟩ (hout' hz) (Or.inr hy) hx
  induction h with
  | @single y s a hy hs hs1 ha hay =>
    have hc : Ch d t M W y (s * 1) a := by
      rw [mul_one]
      exact .single hy hs hs1 ha hay
    have := step hc hs (fun z hz => by
      rw [one_smul]
      exact S.small_out ⟨u, hW.base⟩ (hout' hz) (Or.inr hy) ha)
    simpa using this
  | cons hc hy hyy' hs hs1 ih =>
    exact step (.cons hc hy hyy' hs hs1) hs (fun z hz => ih z hz _ (Or.inr hy))

private theorem KK_next : KK M (next d t M W) = KK M (W ∪ Front d t W) := by
  apply le_antisymm
  · refine iSup₂_le ?_
    rintro _ ⟨k, hk, a, ha, rfl⟩ h hh
    have := S.conj k⁻¹ _ h hh
    rw [inv_smul_smul, inv_inv] at this
    have h2 := mul_mem (mul_mem hk (mem_KK ha this)) (inv_mem hk)
    simpa [mul_assoc] using h2
  · exact KK_mono fun a ha => ⟨1, one_mem _, a, ha, (one_smul _ _).symm⟩

private theorem windmill_next (hW : Windmill d t M u W) : Windmill d t M u (next d t M W) where
  base := ⟨1, one_mem _, u, Or.inl hW.base, (one_smul _ _).symm⟩
  smul := by
    rw [S.KK_next]
    rintro k hk _ ⟨k', hk', a, ha, rfl⟩
    exact ⟨k * k', mul_mem hk hk', a, ha, (mul_smul _ _ _).symm⟩
  small := by
    rintro z hz _ ⟨k, hk, a, ha, rfl⟩ _ ⟨k', hk', b, hb, rfl⟩
    have hz' : k⁻¹ • z ∉ next d t M W := by
      rintro ⟨k₂, hk₂, c, hc, e⟩
      exact hz ⟨k * k₂, mul_mem hk hk₂, c, hc, by rw [mul_smul, ← e, smul_inv_smul]⟩
    have : k' • b = k • ((k⁻¹ * k') • b) := by rw [← mul_smul, mul_inv_cancel_left]
    rw [this, S.inv']
    rcases S.point_form hW hb _ (mul_mem (inv_mem hk) hk') with h | ⟨y, g, c, e, hc⟩
    · exact S.small_out ⟨u, hW.base⟩
        (fun h => hz' ⟨1, one_mem _, _, h, (one_smul _ _).symm⟩) ha h
    · rw [e]
      exact S.small_ch hW hc _ hz' a ha
  stab := by
    rw [S.KK_next]
    intro k hk hku
    rcases S.group_form hW k hk with h | ⟨y, g, k₀, rfl, hk₀, hc⟩
    · exact hW.stab k h hku
    · exfalso
      have huy : u ≠ y := fun e => hc.head.1 (e ▸ hW.base)
      have h1 := S.large_of ((S.angle hW hc).2 u (Or.inl hW.base) huy)
      rw [← mul_smul, hku] at h1
      exact absurd h1 (not_lt.2 ((S.ax.diagonal y u huy).trans t_le_two))

/-- A point outside the next windmill is separated from `W` by a front vertex. -/
private theorem exists_front_sep {z : I} (hW : W.Nonempty) (hz : z ∉ W) (hz' : z ∉ Front d t W) :
    ∃ y ∈ Front d t W, Sep d t W z y := by
  obtain ⟨u, hu⟩ := hW
  have hfin : ∀ {z}, z ∉ W → {y | Sep d t W z y}.Finite := fun {z} _ =>
    (S.ax.finite u z).subset fun y hy => ⟨fun e => hy.1 (e ▸ hu), hy.2.1, hy.2.2 u hu⟩
  generalize hn : {y | Sep d t W z y}.ncard = n
  induction n using Nat.strong_induction_on generalizing z with
  | _ n ih =>
    have : ∃ y, Sep d t W z y := by
      by_contra h
      exact hz' ⟨hz, not_exists.1 h⟩
    obtain ⟨y, hy⟩ := this
    by_cases hyF : y ∈ Front d t W
    · exact ⟨y, hyF, hy⟩
    have hsub : ∀ y₂, Sep d t W y y₂ → Sep d t W z y₂ := by
      intro y₂ h₂
      have h3 : t < d y y₂ z := by
        rw [← S.sep_same h₂ hu hy.2.1.symm]
        exact hy.2.2 u hu
      have hne : y₂ ≠ z := by
        rintro rfl
        exact absurd h3 (not_lt.2 (S.ax.diagonal y y₂ h₂.2.1))
      have huy₂ : ∀ {x}, x ∈ W → x ≠ y₂ := fun hx e => h₂.1 (e ▸ hx)
      refine ⟨h₂.1, hne, fun x hx => ?_⟩
      rw [S.ax.symmetry y _ _ h₂.2.1 hy.2.1.symm] at h3
      rw [S.ax.symmetry y₂ _ _ (huy₂ hx) hne.symm,
        S.same hy.2.1.symm h₂.2.1 h3 (huy₂ hx),
        S.ax.symmetry y₂ _ _ h₂.2.1.symm (huy₂ hx)]
      exact h₂.2.2 x hx
    have hlt : {y' | Sep d t W y y'}.ncard < n := by
      rw [← hn]
      refine Set.ncard_lt_ncard ⟨hsub, fun h => ?_⟩ (hfin hz)
      exact (h (show y ∈ {y | Sep d t W z y} from hy)).2.1 rfl
    obtain ⟨y', h1, h2⟩ := ih _ hlt hy.1 hyF rfl
    exact ⟨y', h1, hsub y' h2⟩

private theorem windmill_start (u : I) : Windmill d t M u {u} := by
  have hK : KK M {u} = M u := by simp [KK]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [hK]
    rintro k hk _ rfl
    exact S.stab _ k hk
  · rintro z hz _ rfl _ rfl
    exact (S.ax.diagonal z _ (fun e => hz e.symm)).trans t_le_two
  · rw [hK]
    exact fun k hk _ => hk

private theorem windmill_iterate (u : I) (n : ℕ) : Windmill d t M u ((next d t M)^[n] {u}) := by
  induction n with
  | zero => exact S.windmill_start u
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact S.windmill_next ih

omit S in
private theorem subset_next : W ⊆ next d t M W :=
  fun a ha => ⟨1, one_mem _, a, Or.inl ha, (one_smul _ _).symm⟩

private theorem exhaust (u z : I) : ∃ n, z ∈ (next d t M)^[n] {u} := by
  by_contra h
  push Not at h
  let A : ℕ → Set I := fun n => {y | Sep d t ((next d t M)^[n] {u}) z y}
  have hfin : ∀ n, (A n).Finite := fun n =>
    (S.ax.finite u z).subset fun y hy =>
      ⟨fun e => hy.1 (e ▸ (S.windmill_iterate u n).base), hy.2.1,
        hy.2.2 u (S.windmill_iterate u n).base⟩
  have hdec : ∀ n, (A (n + 1)).ncard < (A n).ncard := by
    intro n
    have hW := S.windmill_iterate u n
    have hz := h n
    have hz1 := h (n + 1)
    rw [Function.iterate_succ_apply'] at hz1
    obtain ⟨y, hyF, hy⟩ := S.exists_front_sep ⟨u, hW.base⟩ hz
      (fun hF => hz1 ⟨1, one_mem _, z, Or.inr hF, (one_smul _ _).symm⟩)
    refine Set.ncard_lt_ncard ⟨?_, fun hsub => ?_⟩ (hfin n)
    · intro y' hy'
      change Sep d t ((next d t M)^[n + 1] {u}) z y' at hy'
      rw [Function.iterate_succ_apply'] at hy'
      exact ⟨fun h => hy'.1 (subset_next h), hy'.2.1, fun x hx => hy'.2.2 x (subset_next hx)⟩
    · have : y ∈ A (n + 1) := hsub hy
      change Sep d t ((next d t M)^[n + 1] {u}) z y at this
      rw [Function.iterate_succ_apply'] at this
      exact this.1 ⟨1, one_mem _, y, Or.inr hyF, (one_smul _ _).symm⟩
  have : ∀ n, (A n).ncard + n ≤ (A 0).ncard := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := hdec n; omega
  have := this ((A 0).ncard + 1)
  omega

/-- Spinning families: an element of the group generated by a strongly spinning family that fixes
an index lies in the group of that index. -/
private theorem stabilizer (u : I) : ∀ k ∈ ⨆ y, M y, k • u = u → k ∈ M u := by
  have hmono : Monotone fun n => (next d t M)^[n] {u} := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']
    exact subset_next
  have key : ∀ k ∈ KK M (Set.univ : Set I), ∃ n, k ∈ KK M ((next d t M)^[n] {u}) := by
    apply KK_induction
    · exact ⟨0, one_mem _⟩
    · rintro y - s hs k ⟨n, hn⟩
      obtain ⟨m, hm⟩ := S.exhaust u y
      exact ⟨max m n, mul_mem (mem_KK (hmono (le_max_left m n) hm) hs)
        (KK_mono (hmono (le_max_right m n)) hn)⟩
  intro k hk hku
  obtain ⟨n, hn⟩ := key k (by simpa [KK] using hk)
  exact (S.windmill_iterate u n).stab k hn hku

end Setup

end

end Spin

end

/-! ## Directions at infinity and a cut-vertex bound -/

section

open Filter

namespace FreeGroup.Ends

section

variable {α : Type*} [DecidableEq α]

/-- The inverse letter. -/
private def bar (x : α × Bool) : α × Bool := (x.1, !x.2)

omit [DecidableEq α] in
@[simp] private theorem bar_bar (x : α × Bool) : bar (bar x) = x := by simp [bar]

omit [DecidableEq α] in
private theorem bar_ne (x : α × Bool) : bar x ≠ x := by
  intro h
  have := congrArg Prod.snd h
  simp [bar] at this

/-- The group element of a letter. -/
private def ltr (x : α × Bool) : FreeGroup α := mk [x]

omit [DecidableEq α] in
@[simp] private theorem ltr_bar (x : α × Bool) : ltr (bar x) = (ltr x)⁻¹ := by
  simp [ltr, bar, invRev]

private theorem ltr_mem (x : α × Bool) : ltr x ∈ startsWith x := by
  simp [ltr, startsWith]

private theorem startsWith_unique {g : FreeGroup α} {x y : α × Bool} (hx : g ∈ startsWith x)
    (hy : g ∈ startsWith y) : x = y := by
  simp only [startsWith, Set.mem_ofPred_eq] at hx hy
  rw [hx] at hy
  exact Option.some.inj hy

private theorem exists_startsWith {g : FreeGroup α} (hg : g ≠ 1) : ∃ x, g ∈ startsWith x := by
  have : g.toWord ≠ [] := fun h => hg (toWord_eq_nil_iff.1 h)
  obtain ⟨x, l, h⟩ := List.exists_cons_of_ne_nil this
  exact ⟨x, by simp [startsWith, h]⟩

/-- No cancellation between words with different first letters. -/
private theorem toWord_inv_mul {g a : FreeGroup α} {x y : α × Bool} (hg : g ∈ startsWith x)
    (ha : a ∈ startsWith y) (hxy : x ≠ y) : (g⁻¹ * a).toWord = g⁻¹.toWord ++ a.toWord := by
  rw [toWord_mul]
  apply IsReduced.reduce_eq
  simp only [startsWith, Set.mem_ofPred_eq] at hg ha
  obtain ⟨l, hl⟩ : ∃ l, g.toWord = x :: l := by
    cases h : g.toWord with
    | nil => simp [h] at hg
    | cons a l =>
      simp only [h, List.length_cons, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le,
        getElem?_pos, List.getElem_cons_zero, Option.some.injEq] at hg
      exact ⟨l, by rw [hg]⟩
  obtain ⟨m, hm⟩ : ∃ m, a.toWord = y :: m := by
    cases h : a.toWord with
    | nil => simp [h] at ha
    | cons a l =>
      simp only [h, List.length_cons, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le,
        getElem?_pos, List.getElem_cons_zero, Option.some.injEq] at ha
      exact ⟨l, by rw [ha]⟩
  have h1 : IsReduced g⁻¹.toWord := isReduced_toWord
  have h2 : IsReduced a.toWord := isReduced_toWord
  rw [IsReduced] at h1 h2 ⊢
  refine List.isChain_append.2 ⟨h1, h2, ?_⟩
  intro p hp q hq hpq
  rw [toWord_inv, hl] at hp
  rw [hm] at hq
  simp only [invRev, List.map_cons, List.reverse_cons, List.getLast?_append,
    List.getLast?_singleton, List.getLast?_reverse, List.head?_map, Option.some_or,
    Option.mem_def, Option.some.injEq, List.head?_cons] at hp hq
  subst hp hq
  by_contra h
  exact hxy (Prod.ext hpq (by simpa using h))

private theorem norm_inv_mul {g a : FreeGroup α} {x y : α × Bool} (hg : g ∈ startsWith x)
    (ha : a ∈ startsWith y) (hxy : x ≠ y) : (g⁻¹ * a).norm = g.norm + a.norm := by
  rw [norm, toWord_inv_mul hg ha hxy, List.length_append]
  change g⁻¹.norm + a.norm = _
  rw [norm_inv_eq]

private theorem startsWith_mul {g b : FreeGroup α} {x : α × Bool} (hg : g ∈ startsWith x)
    (hb : b.norm < g.norm) : g * b ∈ startsWith x := by
  have h1 : g * b ≠ 1 := by
    intro h
    rw [mul_eq_one_iff_eq_inv.1 h, norm_inv_eq] at hb
    exact lt_irrefl _ hb
  obtain ⟨y, hy⟩ := exists_startsWith h1
  by_cases hxy : x = y
  · rwa [hxy]
  · have := norm_inv_mul hg hy hxy
    rw [inv_mul_cancel_left] at this
    omega

private theorem startsWith_mul_ltr {g : FreeGroup α} {x y : α × Bool} (hg : g ∈ startsWith x)
    (h : (g * ltr y).norm = g.norm + 1) : g * ltr y ∈ startsWith x := by
  have h1 : g * ltr y ≠ 1 := by
    intro e
    rw [e, norm_one] at h
    omega
  obtain ⟨z, hz⟩ := exists_startsWith h1
  by_cases hxz : x = z
  · rwa [hxz]
  · have h2 := norm_inv_mul hg hz hxz
    have h3 : (ltr y).norm = 1 := by simp [ltr, norm]
    rw [inv_mul_cancel_left, h3] at h2
    exact absurd (norm_eq_zero.1 (by omega : g.norm = 0)) (startsWith.ne_one _ hg)

private theorem startsWith_inv_mul {g a : FreeGroup α} {x y b : α × Bool} (hg : g ∈ startsWith x)
    (ha : a ∈ startsWith y) (hxy : x ≠ y) (hb : g⁻¹ ∈ startsWith b) : g⁻¹ * a ∈ startsWith b := by
  simp only [startsWith, Set.mem_ofPred_eq] at hb ⊢
  rw [toWord_inv_mul hg ha hxy]
  cases h : g⁻¹.toWord with
  | nil => simp [h] at hb
  | cons c l => simpa [h] using hb

private theorem ltr_mul_mem {x : α × Bool} {g : FreeGroup α} (h : g ∉ startsWith (bar x)) :
    ltr x * g ∈ startsWith x := startsWith_mk_mul g h

private theorem norm_ltr_mul {x : α × Bool} {g : FreeGroup α} (h : g ∉ startsWith (bar x)) :
    (ltr x * g).norm = g.norm + 1 := by
  by_cases hg : g = 1
  · simp [hg, ltr, norm]
  obtain ⟨y, hy⟩ := exists_startsWith hg
  have h1 := norm_inv_mul (ltr_mem (bar x)) hy (fun e => h (e ▸ hy))
  simp only [ltr_bar, inv_inv, norm_inv_eq] at h1
  rw [h1, add_comm]
  simp [ltr, norm]

private theorem toWord_eq_cons {g : FreeGroup α} {x : α × Bool} (h : g ∈ startsWith x) :
    g.toWord = x :: (ltr (bar x) * g).toWord := by
  simp only [startsWith, Set.mem_ofPred_eq] at h
  cases hw : g.toWord with
  | nil => simp [hw] at h
  | cons a l =>
    simp only [hw, List.length_cons, Nat.zero_lt_succ, getElem?_pos, List.getElem_cons_zero,
      Option.some.injEq] at h
    subst h
    have hr : IsReduced (a :: l) := hw ▸ isReduced_toWord
    rw [ltr, toWord_mul, hw, toWord_mk, reduce_singleton]
    have h10 : reduce ([bar a] ++ a :: l) = reduce l := by
      apply reduce.Step.eq
      have := Red.Step.not_rev (L₁ := []) (L₂ := l) (x := a.1) (b := a.2)
      simpa [bar] using this
    rw [h10, (hr.infix ⟨[a], [], by simp⟩ : IsReduced l).reduce_eq]

private theorem tail_notMem {g : FreeGroup α} {x : α × Bool} (h : g ∈ startsWith x) :
    ltr (bar x) * g ∉ startsWith (bar x) := by
  intro h1
  have h2 := toWord_eq_cons h
  rw [toWord_eq_cons h1] at h2
  have hr : IsReduced g.toWord := isReduced_toWord
  rw [h2] at hr
  have := (List.isChain_cons_cons.1 hr).1 rfl
  simp [bar] at this

private theorem norm_tail {g : FreeGroup α} {x : α × Bool} (h : g ∈ startsWith x) :
    g.norm = (ltr (bar x) * g).norm + 1 := by
  rw [norm, toWord_eq_cons h, List.length_cons, norm]

private theorem norm_pow_ge {h : FreeGroup α} (hh : h ≠ 1) (k : ℕ) : k ≤ (h ^ k).norm := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  rw [norm, toWord_pow, reduceCyclically.reduce_flatten_replicate isReduced_toWord,
    ite_eq_right hk.ne']
  have h1 : 1 ≤ (reduceCyclically h.toWord).length := by
    by_contra h0
    have h2 : reduceCyclically h.toWord = [] := by
      apply List.eq_nil_of_length_eq_zero
      omega
    have h3 := reduceCyclically.conj_conjugator_reduceCyclically h.toWord
    rw [h2, List.append_nil] at h3
    apply hh
    rw [← mk_toWord (x := h), ← h3, ← mul_mk, ← inv_mk, mul_inv_cancel]
  simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul]
  nlinarith

/-- `x` is the direction in which `h, h ^ 2, h ^ 3, ...` leaves the vertex `v`. -/
private def Dir (v h : FreeGroup α) (x : α × Bool) : Prop :=
  ∀ᶠ k : ℕ in atTop, v⁻¹ * h ^ k ∈ startsWith x

private theorem eventually_norm (v : FreeGroup α) {h : FreeGroup α} (hh : h ≠ 1) (B : ℕ) :
    ∀ᶠ k : ℕ in atTop, B < (v⁻¹ * h ^ k).norm := by
  filter_upwards [eventually_gt_atTop (v.norm + B)] with k hk
  have h1 := norm_mul_le v (v⁻¹ * h ^ k)
  rw [mul_inv_cancel_left] at h1
  have h2 := norm_pow_ge hh k
  omega

private theorem exists_dir (v : FreeGroup α) {h : FreeGroup α} (hh : h ≠ 1) : ∃ x, Dir v h x := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (eventually_norm v hh h.norm)
  have h1 : v⁻¹ * h ^ K ≠ 1 := by
    intro e
    have := hK K le_rfl
    rw [e, norm_one] at this
    omega
  obtain ⟨x, hx⟩ := exists_startsWith h1
  refine ⟨x, eventually_atTop.2 ⟨K, fun k hk => ?_⟩⟩
  induction k, hk using Nat.le_induction with
  | base => exact hx
  | succ k hk ih =>
    rw [pow_succ, ← mul_assoc]
    exact startsWith_mul ih (hK k hk)

private theorem Dir.unique {v h : FreeGroup α} {x y : α × Bool} (hx : Dir v h x) (hy : Dir v h y) :
    x = y := by
  obtain ⟨k, h1, h2⟩ := (hx.and hy).exists
  exact startsWith_unique h1 h2

/-- The ends beyond the edge at `v` with label `x`. -/
private def cyl (v : FreeGroup α) (x : α × Bool) : Set (FreeGroup α) := {h | h ≠ 1 ∧ Dir v h x}

/-- The ends on the near side of the edge at `v` with label `x`. -/
private def cocyl (v : FreeGroup α) (x : α × Bool) : Set (FreeGroup α) := {h | h ≠ 1 ∧ ¬ Dir v h x}

private theorem Dir.conj {v h : FreeGroup α} (hh : h ≠ 1) {x : α × Bool} (g : FreeGroup α)
    (hx : Dir v h x) : Dir (g * v) (g * h * g⁻¹) x := by
  filter_upwards [hx, eventually_norm v hh g⁻¹.norm] with k hk hk'
  rw [conj_pow, mul_inv_rev]
  have : v⁻¹ * g⁻¹ * (g * h ^ k * g⁻¹) = v⁻¹ * h ^ k * g⁻¹ := by group
  rw [this]
  exact startsWith_mul hk hk'

private theorem dir_conj_iff {v h : FreeGroup α} (hh : h ≠ 1) {x : α × Bool} (g : FreeGroup α) :
    Dir (g * v) (g * h * g⁻¹) x ↔ Dir v h x := by
  refine ⟨fun h1 => ?_, Dir.conj hh g⟩
  have h2 : g * h * g⁻¹ ≠ 1 := fun e => hh (conj_eq_one_iff.1 e)
  have := Dir.conj h2 g⁻¹ h1
  simpa [mul_assoc] using this

private theorem dir_back {v h : FreeGroup α} (hh : h ≠ 1) {x : α × Bool} :
    Dir (v * ltr x) h (bar x) ↔ ¬ Dir v h x := by
  constructor
  · intro h1 h2
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    have h3 : (v * ltr x)⁻¹ * h ^ k = ltr (bar x) * (v⁻¹ * h ^ k) := by simp [mul_assoc]
    rw [h3] at hk1
    exact tail_notMem hk2 hk1
  · intro h1
    obtain ⟨y, hy⟩ := exists_dir v hh
    have hxy : y ≠ x := fun e => h1 (e ▸ hy)
    filter_upwards [hy] with k hk
    have h3 : (v * ltr x)⁻¹ * h ^ k = ltr (bar x) * (v⁻¹ * h ^ k) := by simp [mul_assoc]
    rw [h3]
    apply ltr_mul_mem
    rw [bar_bar]
    exact fun h => hxy (startsWith_unique hk h)

/-- Ends that leave `v` in a direction other than towards `v'` are seen from `v'` towards `v`. -/
private theorem dir_of_ne {v v' h : FreeGroup α} {a b c : α × Bool} (ha : v⁻¹ * v' ∈ startsWith a)
    (hb : v'⁻¹ * v ∈ startsWith b) (hc : Dir v h c) (hac : a ≠ c) : Dir v' h b := by
  filter_upwards [hc] with k hk
  have h1 : v'⁻¹ * h ^ k = (v⁻¹ * v')⁻¹ * (v⁻¹ * h ^ k) := by group
  rw [h1]
  apply startsWith_inv_mul ha hk hac
  have : (v⁻¹ * v')⁻¹ = v'⁻¹ * v := by group
  rwa [this]

/-- Two half-spaces of the tree are nested. -/
private theorem cyl_nested (v v' : FreeGroup α) (x x' : α × Bool) :
    cyl v x ∩ cyl v' x' = ∅ ∨ cyl v x ∩ cocyl v' x' = ∅ ∨ cocyl v x ∩ cyl v' x' = ∅ ∨
      cocyl v x ∩ cocyl v' x' = ∅ := by
  by_cases hv : v = v'
  · subst hv
    by_cases hx : x = x'
    · subst hx
      right; left
      ext h
      simp only [cyl, cocyl, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
      tauto
    · left
      ext h
      simp only [cyl, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h1 => hx (h1.1.2.unique h1.2.2)
  have h1 : v⁻¹ * v' ≠ 1 := fun e => hv (inv_mul_eq_one.1 e)
  have h2 : v'⁻¹ * v ≠ 1 := fun e => hv (inv_mul_eq_one.1 e).symm
  obtain ⟨a, ha⟩ := exists_startsWith h1
  obtain ⟨b, hb⟩ := exists_startsWith h2
  by_cases hx : x = a <;> by_cases hx' : x' = b
  · right; right; right
    ext h
    simp only [cocyl, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hh, h3⟩, -, h4⟩
    obtain ⟨c, hc⟩ := exists_dir v hh
    exact h4 (hx' ▸ dir_of_ne ha hb hc (fun e => h3 (hx ▸ e ▸ hc)))
  · right; right; left
    ext h
    simp only [cyl, cocyl, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨hh, h3⟩, -, h4⟩
    exact h3 (hx ▸ dir_of_ne hb ha h4 (Ne.symm hx'))
  · right; left
    ext h
    simp only [cyl, cocyl, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨hh, h3⟩, -, h4⟩
    exact h4 (hx' ▸ dir_of_ne ha hb h3 (Ne.symm hx))
  · left
    ext h
    simp only [cyl, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hh, h3⟩, -, h4⟩
    exact hx' ((h4).unique (dir_of_ne ha hb h3 (Ne.symm hx)))

/-- `S` cuts both sides of the edge at `v` with label `x`. -/
private def Cross (S : Set (FreeGroup α)) (v : FreeGroup α) (x : α × Bool) : Prop :=
  (cyl v x ∩ S).Nonempty ∧ (cyl v x \ S).Nonempty ∧ (cocyl v x ∩ S).Nonempty ∧
    (cocyl v x \ S).Nonempty

/-- Conjugates of `S` are nested with `S`. -/
private def Nested (S : Set (FreeGroup α)) : Prop :=
  ∀ g : FreeGroup α, (∀ h ≠ 1, h ∈ S → g * h * g⁻¹ ∉ S) ∨ (∀ h ≠ 1, h ∈ S → g * h * g⁻¹ ∈ S) ∨
    (∀ h ≠ 1, h ∉ S → g * h * g⁻¹ ∉ S) ∨ (∀ h ≠ 1, h ∉ S → g * h * g⁻¹ ∈ S)

/-- Far from the base point `S` is a union of half-spaces. -/
private def Tame (S : Set (FreeGroup α)) : Prop :=
  ∃ N, ∀ v : FreeGroup α, N ≤ v.norm → ∀ x, (v * ltr x).norm = v.norm + 1 → ¬ Cross S v x

private theorem norm_mul_ltr (v : FreeGroup α) (x : α × Bool) :
    (v * ltr x).norm = v.norm + 1 ∨ v.norm = (v * ltr x).norm + 1 := by
  have h1 : (v * ltr x).norm = (ltr (bar x) * v⁻¹).norm := by
    rw [← norm_inv_eq, mul_inv_rev, ltr_bar]
  by_cases h : v⁻¹ ∈ startsWith (bar (bar x))
  · right
    rw [bar_bar] at h
    rw [h1, ← norm_tail h, norm_inv_eq]
  · left
    rw [h1, norm_ltr_mul h, norm_inv_eq]

private theorem inv_start {v : FreeGroup α} {x : α × Bool} (h : (v * ltr x).norm = v.norm + 1) :
    (v * ltr x)⁻¹ ∈ startsWith (bar x) := by
  rw [mul_inv_rev, ← ltr_bar]
  apply ltr_mul_mem
  intro h3
  have h4 := norm_tail h3
  have h5 : ltr (bar (bar (bar x))) * v⁻¹ = (v * ltr x)⁻¹ := by simp
  rw [h5, norm_inv_eq, norm_inv_eq] at h4
  omega

omit [DecidableEq α] in
private theorem not_mem_inter {s t : Set (FreeGroup α)} (h : s ∩ t = ∅)
    {a : FreeGroup α} (hs : a ∈ s) (ht : a ∈ t) : False :=
  Set.eq_empty_iff_forall_notMem.1 h a ⟨hs, ht⟩

private theorem cyl_back (v : FreeGroup α) (x : α × Bool) : cyl (v * ltr x) (bar x) =
    cocyl v x := by
  ext h
  simp only [cyl, cocyl, Set.mem_ofPred_eq]
  exact and_congr_right fun hh => dir_back hh

private theorem cocyl_back (v : FreeGroup α) (x : α × Bool) : cocyl (v * ltr x) (bar x) =
    cyl v x := by
  ext h
  simp only [cyl, cocyl, Set.mem_ofPred_eq]
  exact and_congr_right fun hh => by rw [dir_back hh, not_not]

private theorem cross_back {S : Set (FreeGroup α)} {v : FreeGroup α} {x : α × Bool} :
    Cross S (v * ltr x) (bar x) ↔ Cross S v x := by
  simp only [Cross, cyl_back, cocyl_back]
  tauto

private theorem conj_mem_cyl {v h : FreeGroup α} {x : α × Bool} (g : FreeGroup α) :
    g * h * g⁻¹ ∈ cyl (g * v) x ↔ h ∈ cyl v x := by
  simp only [cyl, Set.mem_ofPred_eq, ne_eq, conj_eq_one_iff]
  exact and_congr_right fun hh => dir_conj_iff hh g

private theorem conj_mem_cocyl {v h : FreeGroup α} {x : α × Bool} (g : FreeGroup α) :
    g * h * g⁻¹ ∈ cocyl (g * v) x ↔ h ∈ cocyl v x := by
  simp only [cocyl, Set.mem_ofPred_eq, ne_eq, conj_eq_one_iff]
  exact and_congr_right fun hh => by rw [dir_conj_iff hh g]

/-- Whitehead's cut vertex: if `S` is tame and nested and cuts some edge, then two distinct
directions are never cut at the same vertex. -/
private theorem exists_cut {S : Set (FreeGroup α)} (hT : Tame S) (hN : Nested S)
    (hC : ∃ v x, Cross S v x) :
    ∃ d₁ d₂ : α × Bool, d₁ ≠ d₂ ∧ ∀ w, Cross S w d₁ → Cross S w d₂ → False := by
  obtain ⟨N, hN'⟩ := hT
  -- an outermost cut edge
  obtain ⟨v, x, hvx, hCr, hmax⟩ : ∃ v x, (v * ltr x).norm = v.norm + 1 ∧ Cross S v x ∧
      ∀ v' x', (v' * ltr x').norm = v'.norm + 1 → Cross S v' x' → v'.norm ≤ v.norm := by
    let P : ℕ → Prop := fun m => ∃ v x, v.norm = m ∧ (v * ltr x).norm = v.norm + 1 ∧ Cross S v x
    have h0 : ∃ m, P m := by
      obtain ⟨v, x, h⟩ := hC
      rcases norm_mul_ltr v x with h1 | h1
      · exact ⟨_, v, x, rfl, h1, h⟩
      · refine ⟨_, v * ltr x, bar x, rfl, ?_, cross_back.2 h⟩
        rw [ltr_bar, mul_inv_cancel_right]
        exact h1
    have hb : ∀ m, P m → m ≤ N := by
      rintro m ⟨v, x, rfl, h1, h2⟩
      by_contra h
      exact hN' v (by omega) x h1 h2
    classical
    obtain ⟨m, hm⟩ := h0
    obtain ⟨v, x, h1, h2, h3⟩ := Nat.findGreatest_spec (P := P) (hb _ hm) hm
    refine ⟨v, x, h2, h3, fun v' x' h4 h5 => ?_⟩
    rw [h1]
    exact Nat.le_findGreatest (P := P) (hb _ ⟨v', x', rfl, h4, h5⟩) ⟨v', x', rfl, h4, h5⟩
  -- the directions at its far end are pure
  have hpure : ∀ y, y ≠ bar x → (∀ h ∈ cyl (v * ltr x) y, h ∈ S) ∨
      (∀ h ∈ cyl (v * ltr x) y, h ∉ S) := by
    intro y hy
    have h1 : ((v * ltr x) * ltr y).norm = (v * ltr x).norm + 1 := by
      rcases norm_mul_ltr (v * ltr x) y with h | h
      · exact h
      · exfalso
        have h4 := norm_inv_mul (inv_start hvx) (ltr_mem y) (Ne.symm hy)
        rw [inv_inv, norm_inv_eq] at h4
        omega
    have h2 : ¬ Cross S (v * ltr x) y := fun h => by
      have := hmax _ _ h1 h
      omega
    by_contra h3
    push Not at h3
    obtain ⟨⟨p, hp, hpS⟩, q, hq, hqS⟩ := h3
    have h4 : cocyl v x ⊆ cocyl (v * ltr x) y := by
      intro h hh
      exact ⟨hh.1, fun h5 => hy (h5.unique ((dir_back hh.1).2 hh.2))⟩
    exact h2 ⟨⟨q, hq, hqS⟩, ⟨p, hp, hpS⟩, hCr.2.2.1.mono (Set.inter_subset_inter_left _ h4),
      hCr.2.2.2.mono (Set.sdiff_subset_sdiff_left h4)⟩
  have hdir : ∀ h ∈ cyl v x, ∃ y, y ≠ bar x ∧ h ∈ cyl (v * ltr x) y := by
    intro h hh
    obtain ⟨y, hy⟩ := exists_dir (v * ltr x) hh.1
    exact ⟨y, fun e => (dir_back hh.1).1 (e ▸ hy) hh.2, hh.1, hy⟩
  obtain ⟨p, hp, hpS⟩ := hCr.1
  obtain ⟨q, hq, hqS⟩ := hCr.2.1
  obtain ⟨d₁, hd₁, hp'⟩ := hdir p hp
  obtain ⟨d₂, hd₂, hq'⟩ := hdir q hq
  have hS₁ : ∀ h ∈ cyl (v * ltr x) d₁, h ∈ S := (hpure d₁ hd₁).resolve_right fun h => h p hp' hpS
  have hS₂ : ∀ h ∈ cyl (v * ltr x) d₂, h ∉ S := (hpure d₂ hd₂).resolve_left fun h => hqS (h q hq')
  refine ⟨d₁, d₂, ?_, fun w h1 h2 => ?_⟩
  · rintro rfl
    exact hS₂ p hp' hpS
  obtain ⟨g, hg⟩ : ∃ g, v * ltr x = g * w := ⟨v * ltr x * w⁻¹, by group⟩
  rw [hg] at hS₁ hS₂
  obtain ⟨⟨a, ha, haS⟩, ⟨b, hb, hbS⟩, -⟩ := h1
  obtain ⟨⟨c, hc, hcS⟩, ⟨e, he, heS⟩, -⟩ := h2
  have ha' := hS₁ _ ((conj_mem_cyl g).2 ha)
  have hb' := hS₁ _ ((conj_mem_cyl g).2 hb)
  have hc' := hS₂ _ ((conj_mem_cyl g).2 hc)
  have he' := hS₂ _ ((conj_mem_cyl g).2 he)
  rcases hN g with h | h | h | h
  · exact h a ha.1 haS ha'
  · exact hc' (h c hc.1 hcS)
  · exact h b hb.1 hbS hb'
  · exact he' (h e he.1 heS)

/-- The image under an automorphism of a half-space. -/
private def img (ψ : FreeGroup α ≃* FreeGroup α) (v : FreeGroup α) (x : α × Bool) :
    Set (FreeGroup α) := {h | ψ.symm h ∈ cyl v x}

private theorem img_nested (ψ : FreeGroup α ≃* FreeGroup α) (v : FreeGroup α) (x : α × Bool) :
    Nested (img ψ v x) := by
  intro g
  have h1 : ∀ h, g * h * g⁻¹ ∈ img ψ v x ↔ ψ.symm h ∈ cyl ((ψ.symm g)⁻¹ * v) x := by
    intro h
    rw [← conj_mem_cyl (ψ.symm g) (h := ψ.symm h), mul_inv_cancel_left]
    simp [img]
  have h0 : ∀ h : FreeGroup α, h ≠ 1 → ψ.symm h ≠ 1 := fun h hh e => hh (by simpa using e)
  have h2 : ∀ h ≠ 1, ∀ v, ψ.symm h ∉ cyl v x → ψ.symm h ∈ cocyl v x :=
    fun h hh v h3 => ⟨h0 h hh, fun h4 => h3 ⟨h0 h hh, h4⟩⟩
  simp only [h1]
  rcases cyl_nested v ((ψ.symm g)⁻¹ * v) x x with h | h | h | h
  · exact Or.inl fun k _ hk hk' => not_mem_inter h hk hk'
  · refine Or.inr (Or.inl fun k hk hk' => ?_)
    by_contra h3
    exact not_mem_inter h hk' (h2 k hk _ h3)
  · exact Or.inr (Or.inr (Or.inl fun k hk hk' h3 =>
      not_mem_inter h (h2 k hk _ hk') h3))
  · refine Or.inr (Or.inr (Or.inr fun k hk hk' => ?_))
    by_contra h3
    exact not_mem_inter h (h2 k hk _ hk') (h2 k hk _ h3)

private theorem norm_map_le (f : FreeGroup α →* FreeGroup α)
    {C : ℕ} (hC : ∀ y, (f (ltr y)).norm ≤ C) (g : FreeGroup α) : (f g).norm ≤ C * g.norm := by
  have key : ∀ L : List (α × Bool), (f (mk L)).norm ≤ C * L.length := by
    intro L
    induction L with
    | nil => simp [← one_eq_mk]
    | cons a L ih =>
      have : (mk (a :: L) : FreeGroup α) = ltr a * mk L := by simp [ltr]
      rw [this, _root_.map_mul, List.length_cons, mul_add, mul_one, add_comm]
      exact (norm_mul_le _ _).trans (add_le_add (hC a) ih)
  have := key g.toWord
  rwa [mk_toWord] at this

private theorem exists_last {w : FreeGroup α} (hw : w ≠ 1) :
    ∃ w' y, w = w' * ltr y ∧ w.norm = w'.norm + 1 := by
  obtain ⟨c, hc⟩ := exists_startsWith (inv_ne_one.2 hw)
  refine ⟨(ltr (bar c) * w⁻¹)⁻¹, bar c, by simp, ?_⟩
  rw [norm_inv_eq, ← norm_tail hc, norm_inv_eq]

private theorem img_pure [Finite α] (ψ : FreeGroup α ≃* FreeGroup α) (v₀ : FreeGroup α)
    (x₀ : α × Bool) : ∃ N, ∀ v : FreeGroup α, N ≤ v.norm → ∀ x, (v * ltr x).norm = v.norm + 1 →
      (∀ h ∈ cyl v x, h ∈ img ψ v₀ x₀) ∨ ∀ h ∈ cyl v x, h ∉ img ψ v₀ x₀ := by
  have := Fintype.ofFinite (α × Bool)
  have hbd : ∀ f : FreeGroup α →* FreeGroup α, ∃ C, ∀ y, (f (ltr y)).norm ≤ C := fun f =>
    ⟨Finset.univ.sup fun y => (f (ltr y)).norm,
      fun y => Finset.le_sup (f := fun y => (f (ltr y)).norm) (Finset.mem_univ y)⟩
  obtain ⟨B, hB⟩ := hbd ψ.symm.toMonoidHom
  obtain ⟨C, hC⟩ := hbd ψ.toMonoidHom
  let col : FreeGroup α → Prop := fun g => v₀⁻¹ * ψ.symm g ∈ startsWith x₀
  have hfar : ∀ g, (ψ v₀).norm + C * B < g.norm → B < (v₀⁻¹ * ψ.symm g).norm := by
    intro g hg
    by_contra h
    rw [not_lt] at h
    have h1 : g = ψ v₀ * ψ (v₀⁻¹ * ψ.symm g) := by simp
    have h2 := norm_mul_le (ψ v₀) (ψ (v₀⁻¹ * ψ.symm g))
    rw [← h1] at h2
    have h3 := norm_map_le ψ.toMonoidHom hC (v₀⁻¹ * ψ.symm g)
    have h4 : C * (v₀⁻¹ * ψ.symm g).norm ≤ C * B := Nat.mul_le_mul_left C h
    have h5 : (ψ (v₀⁻¹ * ψ.symm g)).norm ≤ C * (v₀⁻¹ * ψ.symm g).norm := h3
    omega
  have hstep : ∀ g y, (ψ v₀).norm + C * B < g.norm → (col (g * ltr y) ↔ col g) := by
    intro g y hg
    have h1 := hfar g hg
    have h2 : v₀⁻¹ * ψ.symm (g * ltr y) = v₀⁻¹ * ψ.symm g * ψ.symm (ltr y) := by
      rw [_root_.map_mul, mul_assoc]
    have h3 : (ψ.symm (ltr y)).norm < (v₀⁻¹ * ψ.symm g).norm := lt_of_le_of_lt (hB y) h1
    have h4 : v₀⁻¹ * ψ.symm g ≠ 1 := by
      intro e
      rw [e, norm_one] at h1
      omega
    obtain ⟨z, hz⟩ := exists_startsWith h4
    have h5 := startsWith_mul hz h3
    rw [← h2] at h5
    constructor
    · intro h
      change _ ∈ startsWith x₀
      rw [startsWith_unique h h5]
      exact hz
    · intro h
      change _ ∈ startsWith x₀
      rw [startsWith_unique h hz]
      exact h5
  refine ⟨(ψ v₀).norm + C * B, fun v hv x hvx => ?_⟩
  have hu := inv_start hvx
  have hconst : ∀ m, ∀ w : FreeGroup α, w.norm = m → w ∉ startsWith (bar x) →
      (col (v * ltr x * w) ↔ col (v * ltr x)) := by
    intro m
    induction m with
    | zero =>
      intro w hw _
      rw [norm_eq_zero.1 hw, mul_one]
    | succ m ih =>
      intro w hw hwx
      have hw1 : w ≠ 1 := by
        rintro rfl
        simp at hw
      obtain ⟨w', y, rfl, hw'⟩ := exists_last hw1
      have hw'x : w' ∉ startsWith (bar x) := by
        intro h
        by_cases hm : m = 0
        · have : w' = 1 := norm_eq_zero.1 (by omega)
          rw [this] at h
          exact startsWith.ne_one _ h rfl
        · apply hwx
          exact startsWith_mul_ltr h hw'
      rw [← mul_assoc, hstep, ih w' (by omega) hw'x]
      by_cases hw'1 : w' = 1
      · rw [hw'1, mul_one]
        omega
      · obtain ⟨z, hz⟩ := exists_startsWith hw'1
        have := norm_inv_mul hu hz (fun e => hw'x (e ▸ hz))
        rw [inv_inv, norm_inv_eq] at this
        omega
  have hmem : ∀ h ∈ cyl v x, (h ∈ img ψ v₀ x₀ ↔ col (v * ltr x)) := by
    intro h hh
    have h1 : ∀ᶠ k : ℕ in atTop, (col (h ^ k) ↔ col (v * ltr x)) := by
      filter_upwards [hh.2] with k hk
      have h2 := hconst _ _ rfl (tail_notMem hk)
      have h3 : v * ltr x * (ltr (bar x) * (v⁻¹ * h ^ k)) = h ^ k := by simp [mul_assoc]
      rwa [h3] at h2
    have h0 : ψ.symm h ≠ 1 := fun e => hh.1 (by simpa using e)
    have h4 : h ∈ img ψ v₀ x₀ ↔ ∀ᶠ k : ℕ in atTop, col (h ^ k) := by
      simp only [img, cyl, Set.mem_ofPred_eq, Dir, col, _root_.map_pow]
      exact and_iff_right h0
    rw [h4]
    constructor
    · intro h5
      obtain ⟨k, h6, h7⟩ := (h1.and h5).exists
      exact h6.1 h7
    · intro h5
      filter_upwards [h1] with k hk
      exact hk.2 h5
  by_cases hc : col (v * ltr x)
  · exact Or.inl fun h hh => (hmem h hh).2 hc
  · exact Or.inr fun h hh h1 => hc ((hmem h hh).1 h1)

private theorem img_tame [Finite α] (ψ : FreeGroup α ≃* FreeGroup α) (v₀ : FreeGroup α)
    (x₀ : α × Bool) : Tame (img ψ v₀ x₀) := by
  obtain ⟨N, hN⟩ := img_pure ψ v₀ x₀
  refine ⟨N, fun v hv x hvx hCr => ?_⟩
  obtain ⟨⟨p, hp, hpS⟩, ⟨q, hq, hqS⟩, -⟩ := hCr
  rcases hN v hv x hvx with h | h
  · exact hqS (h q hq)
  · exact h p hp hpS

/-- For every free basis, some pair of directions is never cut twice at one vertex. -/
private theorem exists_cut_img [Finite α] (ψ : FreeGroup α ≃* FreeGroup α) (v₀ : FreeGroup α)
    (x₀ : α × Bool) (hC : ∃ v x, Cross (img ψ v₀ x₀) v x) :
    ∃ d₁ d₂ : α × Bool, d₁ ≠ d₂ ∧
      ∀ w, Cross (img ψ v₀ x₀) w d₁ → Cross (img ψ v₀ x₀) w d₂ → False :=
  exists_cut (img_tame ψ v₀ x₀) (img_nested ψ v₀ x₀) hC

end

end FreeGroup.Ends

end

/-! ## Blocking words -/

section

open Filter

namespace FreeGroup.Ends

section

variable {α : Type*} [DecidableEq α]

/-! ### A word that contains all reduced two-letter words -/

omit [DecidableEq α] in
private theorem exists_ne_two {i₀ i₁ : α} (h : i₀ ≠ i₁) (x y : α × Bool) :
    ∃ c : α × Bool, c ≠ x ∧ c ≠ y := by
  classical
  by_cases h1 : (i₀, true) ≠ x ∧ (i₀, true) ≠ y
  · exact ⟨_, h1⟩
  by_cases h2 : (i₀, false) ≠ x ∧ (i₀, false) ≠ y
  · exact ⟨_, h2⟩
  refine ⟨(i₁, true), ?_, ?_⟩ <;>
  · rintro rfl
    simp only [ne_eq, Prod.mk.injEq, Bool.false_eq_true, and_false, not_false_eq_true, h,
      and_true, true_and, not_not] at h1 h2
    subst h1
    simp at h2

omit [DecidableEq α] in
private theorem isReduced_cons_cons' {a b : α × Bool} {L : List (α × Bool)} :
    IsReduced (a :: b :: L) ↔ b ≠ bar a ∧ IsReduced (b :: L) := by
  rw [IsReduced, IsReduced, List.isChain_cons_cons]
  refine and_congr_left fun _ => ⟨fun h e => ?_, fun h e => ?_⟩
  · subst e
    simp [bar] at h
  · by_contra h'
    refine h (Prod.ext e.symm ?_)
    simp only [bar]
    revert h'
    cases a.2 <;> cases b.2 <;> simp

omit [DecidableEq α] in
private theorem exists_word_pairs {i₀ i₁ : α} (h : i₀ ≠ i₁) (t : α × Bool)
    (Q : List ((α × Bool) × (α × Bool))) : ∀ s : α × Bool, ∃ L : List (α × Bool),
      IsReduced (s :: L) ∧ (s :: L).getLast? = some t ∧
      ∀ p ∈ Q, p.2 ≠ bar p.1 → [p.1, p.2] <:+: (s :: L) := by
  classical
  induction Q with
  | nil =>
    intro s
    obtain ⟨c, h1, h2⟩ := exists_ne_two h (bar s) (bar t)
    refine ⟨[c, t], ?_, by simp, by simp⟩
    rw [isReduced_cons_cons', isReduced_cons_cons']
    exact ⟨h1, fun e => h2 (by rw [e, bar_bar]), by simp [IsReduced]⟩
  | cons p Q ih =>
    intro s
    by_cases hp : p.2 = bar p.1
    · obtain ⟨L, h1, h2, h3⟩ := ih s
      refine ⟨L, h1, h2, fun q hq hq' => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact absurd hp hq'
      · exact h3 q hq hq'
    · obtain ⟨c, h1, h2⟩ := exists_ne_two h (bar s) (bar p.1)
      obtain ⟨L, h3, h4, h5⟩ := ih p.2
      refine ⟨c :: p.1 :: p.2 :: L, ?_, ?_, fun q hq hq' => ?_⟩
      · rw [isReduced_cons_cons', isReduced_cons_cons', isReduced_cons_cons']
        exact ⟨h1, fun e => h2 (by rw [e, bar_bar]), hp, h3⟩
      · rw [← h4]
        simp [List.getLast?_cons_cons]
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨[s, c], L, by simp⟩
        · exact (h5 q hq hq').trans ⟨[s, c, p.1], [], by simp⟩

/-! ### Annuli along a reduced word -/

/-- If `y` does not reverse `x`, the ends beyond the second edge of the path `x, y` starting
at `v` are also beyond its first edge. -/
private theorem cyl_next_subset {v : FreeGroup α} {x y : α × Bool} (h : y ≠ bar x) :
    cyl (v * ltr x) y ⊆ cyl v x := by
  intro k hk
  refine ⟨hk.1, ?_⟩
  by_contra h1
  exact h (hk.2.unique ((dir_back hk.1).2 h1))

private theorem cocyl_next_subset {v : FreeGroup α} {x y : α × Bool} (h : y ≠ bar x) :
    cocyl v x ⊆ cocyl (v * ltr x) y :=
  fun _ hk => ⟨hk.1, fun h1 => hk.2 (cyl_next_subset h ⟨hk.1, h1⟩).2⟩

/-- For a reduced path `a, L, b` starting at `v`, the last forward half-space is contained
in the first. -/
private theorem cyl_path (v : FreeGroup α) (a : α × Bool) (L : List (α × Bool)) (b : α × Bool)
    (h : IsReduced (a :: (L ++ [b]))) : cyl (v * ltr a * mk L) b ⊆ cyl v a := by
  induction L generalizing v a with
  | nil =>
    simp only [List.nil_append] at h
    have := (isReduced_cons_cons'.1 h).1
    rw [← one_eq_mk, mul_one]
    exact cyl_next_subset this
  | cons c L ih =>
    simp only [List.cons_append] at h
    obtain ⟨h1, h2⟩ := isReduced_cons_cons'.1 h
    have h3 : v * ltr a * mk (c :: L) = v * ltr a * ltr c * mk L := by
      simp [ltr, mul_assoc]
    rw [h3]
    exact (ih (v * ltr a) c h2).trans (cyl_next_subset h1)

/-- A set that meets both sides of both ends of a reduced path cuts all its edges, so the word of
the path cannot contain all reduced two-letter words. -/
private theorem blocking [Finite α] {L : List (α × Bool)} {a b : α × Bool} {L' : List (α × Bool)}
    (hL : L = a :: (L' ++ [b])) (hr : IsReduced L)
    (hp : ∀ x y : α × Bool, y ≠ bar x → [x, y] <:+: L)
    (ψ : FreeGroup α ≃* FreeGroup α) (v₀ : FreeGroup α) (x₀ : α × Bool)
    (h1 : (cocyl 1 a ∩ img ψ v₀ x₀).Nonempty) (h2 : (cocyl 1 a \ img ψ v₀ x₀).Nonempty)
    (h3 : (cyl (ltr a * mk L') b ∩ img ψ v₀ x₀).Nonempty)
    (h4 : (cyl (ltr a * mk L') b \ img ψ v₀ x₀).Nonempty) : False := by
  -- every edge of the path is cut
  have hcut : ∀ L₁ x L₂, L = L₁ ++ x :: L₂ → Cross (img ψ v₀ x₀) (mk L₁) x := by
    intro L₁ x L₂ h
    have hA : cyl (mk L₁) x ⊆ cyl 1 a := by
      cases L₁ with
      | nil =>
        rw [hL] at h
        simp only [List.nil_append, List.cons.injEq] at h
        rw [← one_eq_mk, h.1]
      | cons c L₁ =>
        rw [hL] at h
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        have h5 : IsReduced (a :: (L₁ ++ [x])) := by
          rw [hL, h] at hr
          exact hr.infix ⟨[], L₂, by simp⟩
        have h6 := cyl_path 1 a L₁ x h5
        have h7 : (mk (a :: L₁) : FreeGroup α) = 1 * ltr a * mk L₁ := by simp [ltr]
        rwa [h7]
    have hB : cyl (ltr a * mk L') b ⊆ cyl (mk L₁) x := by
      rcases List.eq_nil_or_concat L₂ with rfl | ⟨L₃, c, hc⟩
      · have h5 : L₁ ++ [x] = (a :: L') ++ [b] := by rw [← h, hL]; simp
        obtain ⟨h6, h7⟩ := List.append_inj' h5 rfl
        have h8 : (mk L₁ : FreeGroup α) = ltr a * mk L' := by rw [h6]; simp [ltr]
        rw [h8, (List.cons.inj h7).1]
      · rw [List.concat_eq_append] at hc
        subst hc
        have h5 : (L₁ ++ x :: L₃) ++ [c] = (a :: L') ++ [b] := by
          have := h.symm.trans hL
          simpa using this
        obtain ⟨h6, h7⟩ := List.append_inj' h5 rfl
        have hcb : c = b := (List.cons.inj h7).1
        subst hcb
        have h8 : IsReduced (x :: (L₃ ++ [c])) := by
          rw [h] at hr
          exact hr.infix ⟨L₁, [], by simp⟩
        have h9 := cyl_path (mk L₁) x L₃ c h8
        have h10 : ltr a * mk L' = mk L₁ * ltr x * mk L₃ := by
          have : (mk (a :: L') : FreeGroup α) = mk (L₁ ++ x :: L₃) := by rw [h6]
          simp only [ltr, mul_mk] at this ⊢
          simpa using this
        rwa [h10]
    have hA' : cocyl 1 a ⊆ cocyl (mk L₁) x := fun k hk =>
      ⟨hk.1, fun h5 => hk.2 (hA ⟨hk.1, h5⟩).2⟩
    exact ⟨h3.mono (Set.inter_subset_inter_left _ hB),
      h4.mono (Set.sdiff_subset_sdiff_left hB), h1.mono (Set.inter_subset_inter_left _ hA'),
      h2.mono (Set.sdiff_subset_sdiff_left hA')⟩
  obtain ⟨d₁, d₂, hd, hno⟩ := exists_cut_img ψ v₀ x₀ ⟨_, _, hcut [] a (L' ++ [b]) (by simp [hL])⟩
  obtain ⟨s, t, hst⟩ := hp (bar d₁) d₂ (by simpa using hd.symm)
  have e1 := hcut s (bar d₁) (d₂ :: t) (by rw [← hst]; simp)
  have e2 := hcut (s ++ [bar d₁]) d₂ t (by rw [← hst]; simp)
  have e3 : (mk (s ++ [bar d₁]) : FreeGroup α) = mk s * ltr (bar d₁) := by simp [ltr]
  rw [e3] at e2
  have e4 := cross_back.2 e1
  rw [bar_bar] at e4
  exact hno _ e4 e2

end

end FreeGroup.Ends

end

/-! ## Counting translated annuli -/

section

namespace FreeGroup.Ends

section

variable {α : Type*} [DecidableEq α]

/-- A reduced word containing all reduced two-letter words, with its first and last letters. -/
private structure BWord (α : Type*) [DecidableEq α] where
  a : α × Bool
  mid : List (α × Bool)
  b : α × Bool
  red : IsReduced (a :: (mid ++ [b]))
  pairs : ∀ x y : α × Bool, y ≠ bar x → [x, y] <:+: a :: (mid ++ [b])

namespace BWord

variable (w : BWord α)

/-- The group element of the word. -/
private def elt : FreeGroup α := FreeGroup.mk (w.a :: (w.mid ++ [w.b]))

/-- The two sides of the annulus of the automorphism `ω`. -/
private def side (ω : MulAut (FreeGroup α)) : Bool → Set (FreeGroup α)
  | true => {h | ω⁻¹ h ∈ cyl (ltr w.a * FreeGroup.mk w.mid) w.b}
  | false => {h | ω⁻¹ h ∈ cocyl 1 w.a}

/-- Oriented annuli. -/
private abbrev An (α : Type*) := MulAut (FreeGroup α) × Bool

/-- The side behind an oriented annulus. -/
private def Bm (x : An α) : Set (FreeGroup α) := w.side x.1 (!x.2)

/-- The side beyond an oriented annulus. -/
private def Bp (x : An α) : Set (FreeGroup α) := w.side x.1 x.2

private theorem mem_side_mul (ψ ω : MulAut (FreeGroup α)) (ε : Bool) (h : FreeGroup α) :
    ψ h ∈ w.side (ψ * ω) ε ↔ h ∈ w.side ω ε := by
  cases ε <;> simp [side, mul_inv_rev, MulAut.mul_apply]

private theorem side_ne_one {ω : MulAut (FreeGroup α)} {ε : Bool} {h : FreeGroup α}
    (hh : h ∈ w.side ω ε) : h ≠ 1 := by
  rintro rfl
  cases ε <;> simp [side, cyl, cocyl] at hh

private theorem cyl_nonempty (v : FreeGroup α) (x : α × Bool) : (cyl v x).Nonempty := by
  have h1 : ltr x ≠ 1 := startsWith.ne_one _ (ltr_mem x)
  refine ⟨v * ltr x * v⁻¹, ?_⟩
  have := (conj_mem_cyl (v := 1) (h := ltr x) (x := x) v).2 ⟨h1, ?_⟩
  · simpa using this
  · rw [Dir, Filter.eventually_atTop]
    refine ⟨1, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [inv_one, one_mul]
    induction k with
    | zero => simpa using ltr_mem x
    | succ k ih =>
      have h2 := ih (by omega)
      rw [pow_succ' (ltr x) (k + 1)]
      apply ltr_mul_mem
      exact fun h3 => bar_ne x (startsWith_unique h3 h2)

private theorem side_disjoint {ω : MulAut (FreeGroup α)} {h : FreeGroup α} (h1 : h ∈ w.side ω true)
    (h2 : h ∈ w.side ω false) : False := by
  have h3 := cyl_path 1 w.a w.mid w.b w.red
  rw [one_mul] at h3
  exact h2.2 (h3 h1).2

private theorem Bm_Bp_disjoint {x : An α} {h : FreeGroup α} (h1 : h ∈ w.Bm x) (h2 : h ∈ w.Bp x) :
    False := by
  obtain ⟨ω, ε⟩ := x
  cases ε
  · exact w.side_disjoint h1 h2
  · exact w.side_disjoint h2 h1

private theorem side_nonempty (ω : MulAut (FreeGroup α)) (ε : Bool) : (w.side ω ε).Nonempty := by
  cases ε
  · obtain ⟨h, hh⟩ := cyl_nonempty (ltr w.a) (bar w.a)
    rw [← one_mul (ltr w.a), cyl_back] at hh
    exact ⟨ω h, by simpa [side] using hh⟩
  · obtain ⟨h, hh⟩ := cyl_nonempty (ltr w.a * FreeGroup.mk w.mid) w.b
    exact ⟨ω h, by simpa [side] using hh⟩

/-- A half-space of a tree never cuts both sides of an annulus. -/
private theorem block_side [Finite α] (ω ψ : MulAut (FreeGroup α)) (v : FreeGroup α) (x : α × Bool)
    (h : ∀ ε, (w.side ω ε ∩ img ψ v x).Nonempty ∧ (w.side ω ε \ img ψ v x).Nonempty) : False := by
  have hm : ∀ k, k ∈ img (ω⁻¹ * ψ) v x ↔ ω k ∈ img ψ v x := by
    intro k
    simp only [img, Set.mem_ofPred_eq]
    have : (ω⁻¹ * ψ).symm k = ψ.symm (ω k) := by
      change (ω⁻¹ * ψ)⁻¹ k = ψ⁻¹ (ω k)
      rw [mul_inv_rev, inv_inv, MulAut.mul_apply]
    rw [this]
  obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := h false
  obtain ⟨⟨r, hr, hr'⟩, s, hs, hs'⟩ := h true
  refine blocking (L := w.a :: (w.mid ++ [w.b])) rfl w.red w.pairs (ω⁻¹ * ψ) v x
    ⟨ω⁻¹ p, hp, (hm _).2 ?_⟩ ⟨ω⁻¹ q, hq, fun h => hq' ?_⟩ ⟨ω⁻¹ r, hr, (hm _).2 ?_⟩
    ⟨ω⁻¹ s, hs, fun h => hs' ?_⟩
  · simpa using hp'
  · simpa using (hm _).1 h
  · simpa using hr'
  · simpa using (hm _).1 h

private theorem block [Finite α] (x : An α) (ψ : MulAut (FreeGroup α)) (v : FreeGroup α)
    (y : α × Bool) (h1 : (w.Bm x ∩ img ψ v y).Nonempty) (h2 : (w.Bm x \ img ψ v y).Nonempty)
    (h3 : (w.Bp x ∩ img ψ v y).Nonempty) (h4 : (w.Bp x \ img ψ v y).Nonempty) : False := by
  obtain ⟨ω, ε⟩ := x
  refine w.block_side ω ψ v y fun δ => ?_
  cases ε <;> cases δ
  · exact ⟨h3, h4⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h3, h4⟩

/-- Annuli do not cross. -/
private theorem noCross [Finite α] (x y : An α) (h1 : (w.Bm x ∩ w.Bm y).Nonempty)
    (h2 : (w.Bm x ∩ w.Bp y).Nonempty) (h3 : (w.Bp x ∩ w.Bm y).Nonempty)
    (h4 : (w.Bp x ∩ w.Bp y).Nonempty) : False := by
  obtain ⟨ψ, ε⟩ := y
  have hA : w.side ψ true ⊆ img ψ 1 w.a := by
    intro k hk
    have h3 := cyl_path 1 w.a w.mid w.b w.red
    rw [one_mul] at h3
    exact h3 hk
  have hB : ∀ k ∈ w.side ψ false, k ∉ img ψ 1 w.a := fun k hk h => hk.2 h.2
  cases ε
  · refine w.block x ψ 1 w.a (h1.mono (Set.inter_subset_inter_right _ hA)) ?_
      (h3.mono (Set.inter_subset_inter_right _ hA)) ?_
    · obtain ⟨k, hk, hk'⟩ := h2
      exact ⟨k, hk, hB k hk'⟩
    · obtain ⟨k, hk, hk'⟩ := h4
      exact ⟨k, hk, hB k hk'⟩
  · refine w.block x ψ 1 w.a (h2.mono (Set.inter_subset_inter_right _ hA)) ?_
      (h4.mono (Set.inter_subset_inter_right _ hA)) ?_
    · obtain ⟨k, hk, hk'⟩ := h1
      exact ⟨k, hk, hB k hk'⟩
    · obtain ⟨k, hk, hk'⟩ := h3
      exact ⟨k, hk, hB k hk'⟩

/-! ### The vertex at which an annulus is seen from the standard tree -/

/-- No direction at `p` meets both sides of `x`, and two directions meet the side behind. -/
private def Sync (x : An α) (p : FreeGroup α) : Prop :=
  (∀ y, (cyl p y ∩ w.Bm x).Nonempty → (cyl p y ∩ w.Bp x).Nonempty → False) ∧
    ∃ y y', y ≠ y' ∧ (cyl p y ∩ w.Bm x).Nonempty ∧ (cyl p y' ∩ w.Bm x).Nonempty

private theorem Bp_nonempty (x : An α) : (w.Bp x).Nonempty := w.side_nonempty _ _

private theorem Bm_nonempty (x : An α) : (w.Bm x).Nonempty := w.side_nonempty _ _

private theorem sync_unique {x : An α} {p p' : FreeGroup α} (h : w.Sync x p) (h' : w.Sync x p') :
    p = p' := by
  by_contra hne
  obtain ⟨c, hc⟩ := exists_startsWith (fun e => hne (inv_mul_eq_one.1 e) : p⁻¹ * p' ≠ 1)
  obtain ⟨c', hc'⟩ := exists_startsWith (fun e => hne (inv_mul_eq_one.1 e).symm : p'⁻¹ * p ≠ 1)
  -- the direction from `p'` to `p` meets the side behind
  have key : ∀ {q q' : FreeGroup α} {c c' : α × Bool}, q⁻¹ * q' ∈ startsWith c →
      q'⁻¹ * q ∈ startsWith c' → w.Sync x q → (cyl q' c' ∩ w.Bm x).Nonempty := by
    intro q q' c c' hc hc' hq
    obtain ⟨-, y, y', hy, h1, h2⟩ := hq
    by_cases hcy : c = y
    · obtain ⟨k, hk, hk'⟩ := h2
      exact ⟨k, ⟨hk.1, dir_of_ne hc hc' hk.2 (fun e => hy (hcy.symm.trans e))⟩, hk'⟩
    · obtain ⟨k, hk, hk'⟩ := h1
      exact ⟨k, ⟨hk.1, dir_of_ne hc hc' hk.2 hcy⟩, hk'⟩
  have h1 := key hc hc' h
  have h2 := key hc' hc h'
  obtain ⟨k, hk⟩ := w.Bp_nonempty x
  have hk1 : k ≠ 1 := w.side_ne_one hk
  obtain ⟨y, hy⟩ := exists_dir p' hk1
  by_cases hcy : c' = y
  · exact h'.1 _ h1 ⟨k, ⟨hk1, hcy ▸ hy⟩, hk⟩
  · exact h.1 _ h2 ⟨k, ⟨hk1, dir_of_ne hc' hc hy hcy⟩, hk⟩

/-- Translation of an oriented annulus by a group element. -/
private def tr (g : FreeGroup α) (x : An α) : An α := (MulAut.conj g * x.1, x.2)

private theorem mem_Bm_tr (g : FreeGroup α) (x : An α) (h : FreeGroup α) :
    g * h * g⁻¹ ∈ w.Bm (tr g x) ↔ h ∈ w.Bm x :=
  w.mem_side_mul (MulAut.conj g) x.1 _ h

private theorem mem_Bp_tr (g : FreeGroup α) (x : An α) (h : FreeGroup α) :
    g * h * g⁻¹ ∈ w.Bp (tr g x) ↔ h ∈ w.Bp x :=
  w.mem_side_mul (MulAut.conj g) x.1 _ h

private theorem sync_tr {x : An α} {p : FreeGroup α} (g : FreeGroup α) (h : w.Sync (tr g x) p) :
    w.Sync x (g⁻¹ * p) := by
  have h1 : ∀ y k, g * k * g⁻¹ ∈ cyl p y ↔ k ∈ cyl (g⁻¹ * p) y := by
    intro y k
    have := conj_mem_cyl (v := g⁻¹ * p) (h := k) (x := y) g
    rwa [mul_inv_cancel_left] at this
  have h2 : ∀ k : FreeGroup α, g * (g⁻¹ * k * g) * g⁻¹ = k := fun k => by group
  have h3 : ∀ {y}, (cyl p y ∩ w.Bm (tr g x)).Nonempty → (cyl (g⁻¹ * p) y ∩ w.Bm x).Nonempty := by
    rintro y ⟨k, hk, hk'⟩
    refine ⟨g⁻¹ * k * g, (h1 _ _).1 ?_, (w.mem_Bm_tr g x _).1 ?_⟩ <;> rwa [h2]
  refine ⟨fun y => ?_, ?_⟩
  · rintro ⟨k, hk, hk'⟩ ⟨l, hl, hl'⟩
    exact h.1 y ⟨_, (h1 _ _).2 hk, (w.mem_Bm_tr g x _).2 hk'⟩
      ⟨_, (h1 _ _).2 hl, (w.mem_Bp_tr g x _).2 hl'⟩
  · obtain ⟨y, y', hy, h4, h5⟩ := h.2
    exact ⟨y, y', hy, h3 h4, h3 h5⟩

private theorem sync_step [Finite α] (x : An α) (v : FreeGroup α) (c d : α × Bool)
    (h1 : (cocyl v c ∩ w.Bm x).Nonempty) (h2 : (cyl v c ∩ w.Bm x).Nonempty)
    (h3 : ¬ (cyl (v * ltr c) d ∩ w.Bm x).Nonempty)
    (h4 : (cyl (v * ltr c) d ∩ w.Bp x).Nonempty) : w.Sync x (v * ltr c) := by
  obtain ⟨k₁, hk₁, hk₁'⟩ := h1
  obtain ⟨k₂, hk₂, hk₂'⟩ := h2
  obtain ⟨η, hη, hη'⟩ := h4
  rw [← cyl_back] at hk₁
  obtain ⟨y₂, hy₂⟩ := exists_dir (v * ltr c) hk₂.1
  have hy₂' : y₂ ≠ bar c := fun e => (dir_back hk₂.1).1 (e ▸ hy₂) hk₂.2
  refine ⟨fun y => ?_, bar c, y₂, hy₂'.symm, ⟨k₁, hk₁, hk₁'⟩, k₂, ⟨hk₂.1, hy₂⟩, hk₂'⟩
  rintro ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩
  have himg : img (1 : MulAut (FreeGroup α)) (v * ltr c) y = cyl (v * ltr c) y := rfl
  have hyd : d ≠ y := fun e => h3 ⟨p, e ▸ hp, hp'⟩
  refine w.block x 1 (v * ltr c) y ⟨p, hp', himg ▸ hp⟩ ?_ ⟨q, hq', himg ▸ hq⟩
    ⟨η, hη', fun h => hyd (hη.2.unique (himg ▸ h).2)⟩
  by_cases h5 : bar c = y
  · exact ⟨k₂, hk₂', fun h => hy₂' (hy₂.unique ((himg ▸ h).2 : Dir _ _ y) |>.trans h5.symm)⟩
  · exact ⟨k₁, hk₁', fun h => h5 (hk₁.2.unique (himg ▸ h).2)⟩

/-- An annulus located between the first and the last edge of a reduced path is seen from a vertex
of the path. -/
private theorem exists_sync [Finite α] (x : An α) (v : FreeGroup α) (c : α × Bool)
    (L : List (α × Bool)) (hred : IsReduced (c :: L)) (h1 : (cocyl v c ∩ w.Bm x).Nonempty)
    (h2 : (cyl v c ∩ w.Bm x).Nonempty) (e : α × Bool) (L₀ : List (α × Bool)) (hL : L = L₀ ++ [e])
    (h3 : ¬ (cyl (v * ltr c * FreeGroup.mk L₀) e ∩ w.Bm x).Nonempty)
    (h4 : (cyl (v * ltr c * FreeGroup.mk L₀) e ∩ w.Bp x).Nonempty) :
    ∃ i ≤ L₀.length, w.Sync x (v * ltr c * FreeGroup.mk (L₀.take i)) := by
  subst hL
  induction L₀ generalizing v c with
  | nil =>
    refine ⟨0, le_rfl, ?_⟩
    simp only [List.take_nil, ← one_eq_mk, mul_one] at h3 h4 ⊢
    exact w.sync_step x v c e h1 h2 h3 h4
  | cons d L₀ ih =>
    simp only [List.cons_append] at hred
    obtain ⟨hdc, hred'⟩ := isReduced_cons_cons'.1 hred
    have hmk : ∀ L : List (α × Bool),
        v * ltr c * FreeGroup.mk (d :: L) = v * ltr c * ltr d * FreeGroup.mk L := by
      intro L
      simp [ltr, mul_assoc]
    by_cases h5 : (cyl (v * ltr c) d ∩ w.Bm x).Nonempty
    · rw [hmk] at h3 h4
      obtain ⟨i, hi, h6⟩ := ih (v * ltr c) d
        (h1.mono (Set.inter_subset_inter_left _ (cocyl_next_subset hdc))) h5 h3 h4 hred'
      refine ⟨i + 1, by simpa using hi, ?_⟩
      rwa [List.take_succ_cons, hmk]
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [List.take_zero, ← one_eq_mk, mul_one]
      refine w.sync_step x v c d h1 h2 h5 (h4.mono (Set.inter_subset_inter_left _ ?_))
      rw [hmk]
      exact cyl_path (v * ltr c) d L₀ e hred'

/-- At most `r` translates of an annulus lie between the first edge and the last edge of a reduced
path with `r + 1` edges. -/
private theorem count [Finite α] (x : An α) (v : FreeGroup α) (c : α × Bool) (L₀ : List (α × Bool))
    (e : α × Bool) (hred : IsReduced (c :: (L₀ ++ [e]))) (T : Finset (FreeGroup α))
    (hT : ∀ g ∈ T, (cocyl v c ∩ w.Bm (tr g x)).Nonempty ∧ (cyl v c ∩ w.Bm (tr g x)).Nonempty ∧
      ¬ (cyl (v * ltr c * FreeGroup.mk L₀) e ∩ w.Bm (tr g x)).Nonempty ∧
      (cyl (v * ltr c * FreeGroup.mk L₀) e ∩ w.Bp (tr g x)).Nonempty) :
    T.card ≤ L₀.length + 1 := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
  · simp
  have hs : ∀ g ∈ T, ∃ i ≤ L₀.length,
      w.Sync x (g⁻¹ * (v * ltr c * FreeGroup.mk (L₀.take i))) := by
    intro g hg
    obtain ⟨h1, h2, h3, h4⟩ := hT g hg
    obtain ⟨i, hi, h5⟩ := w.exists_sync (tr g x) v c _ hred h1 h2 e L₀ rfl h3 h4
    exact ⟨i, hi, w.sync_tr g h5⟩
  obtain ⟨i₀, -, h₀⟩ := hs g₀ hg₀
  set p := g₀⁻¹ * (v * ltr c * FreeGroup.mk (L₀.take i₀))
  have hsub : T ⊆ (Finset.range (L₀.length + 1)).image
      fun i => v * ltr c * FreeGroup.mk (L₀.take i) * p⁻¹ := by
    intro g hg
    obtain ⟨i, hi, h5⟩ := hs g hg
    refine Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), ?_⟩
    rw [w.sync_unique h₀ h5]
    group
  calc T.card ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.range (L₀.length + 1)).card := Finset.card_image_le
    _ = _ := Finset.card_range _

end BWord

end

end FreeGroup.Ends

end

/-! ## Steps and a generating alphabet -/

section

namespace FreeGroup.Ends

section

variable {α : Type*} [DecidableEq α]

/-- The exponent sum of the generator `i`. -/
private def expo (i : α) : FreeGroup α →* Multiplicative ℤ :=
  FreeGroup.lift fun j => if j = i then Multiplicative.ofAdd 1 else 1

namespace BWord

/-- A blocking word that starts and ends with the generator `i₁` and has exponent sum one in the
two generators `i₀` and `i₁`. -/
private theorem exists_bword [Finite α] {i₀ i₁ : α} (h : i₀ ≠ i₁) : ∃ w : BWord α,
    w.a = (i₁, true) ∧ w.b = (i₁, true) ∧ expo i₀ w.elt = Multiplicative.ofAdd 1 ∧
    expo i₁ w.elt = Multiplicative.ofAdd 1 := by
  have := Fintype.ofFinite (α × Bool)
  obtain ⟨P', h1, h2, h3⟩ := exists_word_pairs h (i₁, true)
    ((Finset.univ : Finset ((α × Bool) × (α × Bool))).toList) (i₀, true)
  set P : List (α × Bool) := (i₀, true) :: P' with hP
  have hPne : P ≠ [] := by simp [hP]
  have hred : IsReduced ((i₁, true) :: ((P ++ [(i₀, true), (i₁, false)] ++ invRev P) ++
      [(i₁, true)])) := by
    have hinv : IsReduced (invRev P) :=
      IsReduced.of_reduce_eq (by rw [reduce_invRev, IsReduced.reduce_eq h1])
    have h4 : (invRev P).head? = some (i₁, false) := by
      rw [invRev, List.head?_reverse, List.getLast?_map, h2]
      rfl
    have h5 : (invRev P).getLast? = some (i₀, false) := by
      rw [invRev, List.getLast?_reverse, List.head?_map, hP]
      rfl
    have e : (i₁, true) :: ((P ++ [(i₀, true), (i₁, false)] ++ invRev P) ++ [(i₁, true)]) =
        ([(i₁, true)] ++ P) ++ ([(i₀, true), (i₁, false)] ++ (invRev P ++ [(i₁, true)])) := by
      simp
    rw [e, IsReduced]
    refine List.isChain_append.2 ⟨List.isChain_append.2 ⟨by simp, h1, ?_⟩,
      List.isChain_append.2 ⟨by simp [h], List.isChain_append.2 ⟨hinv, by simp, ?_⟩, ?_⟩, ?_⟩
    · intro x hx y hy
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq, hP, List.head?_cons]
        at hx hy
      subst hx hy
      simp
    · intro x hx y hy
      rw [h5] at hx
      simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
      subst hx hy
      simp [h]
    · intro x hx y hy
      have hne : invRev P ≠ [] := by
        intro e
        rw [e] at h4
        simp at h4
      rw [List.head?_append_of_ne_nil _ hne, h4] at hy
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at hx hy
      subst hx hy
      simp
    · intro x hx y hy
      rw [List.getLast?_append_of_ne_nil _ hPne, h2] at hx
      simp only [Option.mem_def, Option.some.injEq, List.cons_append, List.nil_append,
        List.head?_cons] at hx hy
      subst hx hy
      simp
  refine ⟨⟨(i₁, true), P ++ [(i₀, true), (i₁, false)] ++ invRev P, (i₁, true), hred, ?_⟩,
    rfl, rfl, ?_, ?_⟩
  · intro x y hxy
    refine (h3 (x, y) (by simp) hxy).trans ⟨[(i₁, true)],
      [(i₀, true), (i₁, false)] ++ invRev P ++ [(i₁, true)], ?_⟩
    simp [hP]
  all_goals
    have e : (BWord.elt ⟨(i₁, true), P ++ [(i₀, true), (i₁, false)] ++ invRev P, (i₁, true), hred,
        by
          intro x y hxy
          refine (h3 (x, y) (by simp) hxy).trans ⟨[(i₁, true)],
            [(i₀, true), (i₁, false)] ++ invRev P ++ [(i₁, true)], ?_⟩
          simp [hP]⟩) =
        of i₁ * (FreeGroup.mk P * (of i₀ * (of i₁)⁻¹) * (FreeGroup.mk P)⁻¹) * of i₁ := by
      simp only [BWord.elt, inv_mk, of, mul_mk]
      simp [invRev]
    rw [e]
    simp only [_root_.map_mul, _root_.map_inv, expo, FreeGroup.lift_apply_of]
    have key : ∀ a b c : Multiplicative ℤ, a * (b * c * b⁻¹) = a * c := fun a b c => by
      rw [mul_comm b c, mul_inv_cancel_right]
    rw [key]
    simp [h, h.symm]

variable (w : BWord α)

/-- Strong nesting of oriented annuli. -/
private def Ll (x y : An α) : Prop := ∀ h : FreeGroup α, h ≠ 1 → h ∉ w.Bp x → h ∈ w.Bm y

/-- Reversal of an oriented annulus. -/
private def flip (x : An α) : An α := (x.1, !x.2)

@[simp] private theorem Bm_flip (x : An α) : w.Bm (flip x) = w.Bp x := by simp [Bm, Bp, flip]

@[simp] private theorem Bp_flip (x : An α) : w.Bp (flip x) = w.Bm x := by simp [Bm, Bp, flip]

private theorem ll_flip {x y : An α} : w.Ll (flip y) (flip x) ↔ w.Ll x y := by
  simp only [Ll, Bp_flip, Bm_flip]
  exact ⟨fun h k hk h1 => by_contra fun h2 => h1 (h k hk h2),
    fun h k hk h1 => by_contra fun h2 => h1 (h k hk h2)⟩

/-- Left multiplication of an oriented annulus by an automorphism. -/
private def act (ψ : MulAut (FreeGroup α)) (x : An α) : An α := (ψ * x.1, x.2)

private theorem mem_Bm_act (ψ : MulAut (FreeGroup α)) (x : An α) (h : FreeGroup α) :
    ψ h ∈ w.Bm (act ψ x) ↔ h ∈ w.Bm x := w.mem_side_mul ψ x.1 _ h

private theorem mem_Bp_act (ψ : MulAut (FreeGroup α)) (x : An α) (h : FreeGroup α) :
    ψ h ∈ w.Bp (act ψ x) ↔ h ∈ w.Bp x := w.mem_side_mul ψ x.1 _ h

private theorem ll_act (ψ : MulAut (FreeGroup α)) {x y : An α} :
    w.Ll (act ψ x) (act ψ y) ↔ w.Ll x y := by
  constructor
  · intro h k hk h1
    rw [← w.mem_Bm_act ψ]
    exact h _ (by simpa using hk) (by rwa [w.mem_Bp_act])
  · intro h k hk h1
    obtain ⟨k, rfl⟩ := ψ.surjective k
    rw [w.mem_Bm_act]
    exact h k (fun e => hk (by simp [e])) (by rwa [← w.mem_Bp_act ψ])

private theorem ll_trans {x y z : An α} (h1 : w.Ll x y) (h2 : w.Ll y z) : w.Ll x z :=
  fun k hk h => h2 k hk fun h3 => w.Bm_Bp_disjoint (h1 k hk h) h3

private theorem gap_nonempty [Nontrivial α] (x : An α) : ∃ h ≠ 1, h ∉ w.Bp x ∧ h ∉ w.Bm x := by
  -- a point branching off at the first interior vertex of the path
  obtain ⟨ω, ε⟩ := x
  suffices h : ∃ h ≠ 1, h ∉ cyl (ltr w.a * FreeGroup.mk w.mid) w.b ∧ h ∉ cocyl 1 w.a by
    obtain ⟨h, h1, h2, h3⟩ := h
    refine ⟨ω h, by simpa using h1, ?_⟩
    have h4 : ω h ∉ w.side ω true := by simpa [side] using h2
    have h5 : ω h ∉ w.side ω false := by simpa [side] using h3
    cases ε
    · exact ⟨h5, h4⟩
    · exact ⟨h4, h5⟩
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne α
  -- the second letter of the word
  obtain ⟨d, L, hd, hL⟩ : ∃ d L, w.mid ++ [w.b] = d :: L ∧
      cyl (ltr w.a * FreeGroup.mk w.mid) w.b ⊆ cyl (ltr w.a) d := by
    have hred := w.red
    cases hm : w.mid with
    | nil => exact ⟨w.b, [], by simp, by rw [← one_eq_mk, mul_one]⟩
    | cons d L =>
      refine ⟨d, L ++ [w.b], by simp, ?_⟩
      rw [hm, List.cons_append, isReduced_cons_cons'] at hred
      have := cyl_path (ltr w.a) d L w.b hred.2
      have e : ltr w.a * FreeGroup.mk (d :: L) = ltr w.a * ltr d * FreeGroup.mk L := by
        simp [ltr]
      rwa [e]
  obtain ⟨c, hc1, hc2⟩ := exists_ne_two hi (bar w.a) d
  obtain ⟨h, hh⟩ := cyl_nonempty (ltr w.a) c
  refine ⟨h, hh.1, fun h1 => hc2 (hh.2.unique (hL h1).2), fun h1 => ?_⟩
  have := cyl_next_subset (v := 1) (x := w.a) hc1
  rw [one_mul] at this
  exact h1.2 (this hh).2

private theorem ll_irrefl [Nontrivial α] (x : An α) : ¬ w.Ll x x := by
  intro h
  obtain ⟨k, hk, h1, h2⟩ := w.gap_nonempty x
  exact h2 (h k hk h1)

/-! ### One step along a line -/

private theorem mem_side_conj_false (g h : FreeGroup α) :
    h ∈ w.side (MulAut.conj g) false ↔ h ∈ cocyl g w.a := by
  have h1 := conj_mem_cocyl (v := 1) (h := g⁻¹ * h * g) (x := w.a) g
  have h2 : g * (g⁻¹ * h * g) * g⁻¹ = h := by group
  rw [h2, mul_one] at h1
  rw [h1]
  simp [side]

private theorem mem_side_conj_true (g h : FreeGroup α) :
    h ∈ w.side (MulAut.conj g) true ↔ h ∈ cyl (g * (ltr w.a * FreeGroup.mk w.mid)) w.b := by
  have h1 := conj_mem_cyl (v := ltr w.a * FreeGroup.mk w.mid) (h := g⁻¹ * h * g) (x := w.b) g
  have h2 : g * (g⁻¹ * h * g) * g⁻¹ = h := by group
  rw [h2] at h1
  rw [h1]
  simp [side]

private theorem elt_eq : w.elt = ltr w.a * FreeGroup.mk w.mid * ltr w.b := by
  simp [elt, ltr]

private theorem cyl_step {D : List (α × Bool)} {c : α × Bool} (hD : IsReduced (w.b :: (D ++ [c]))) :
    cyl (w.elt * FreeGroup.mk D) c ⊆ cyl (ltr w.a * FreeGroup.mk w.mid) w.b := by
  have := cyl_path (ltr w.a * FreeGroup.mk w.mid) w.b D c hD
  rwa [← elt_eq] at this

private theorem step_ll {D : List (α × Bool)} (hD : IsReduced (w.b :: (D ++ [w.a]))) :
    w.Ll (1, true) (MulAut.conj (w.elt * FreeGroup.mk D), true) := by
  intro h hh h1
  change h ∈ w.side _ false
  rw [mem_side_conj_false]
  refine ⟨hh, fun h2 => h1 ?_⟩
  have h3 := w.cyl_step hD ⟨hh, h2⟩
  simpa [Bp, side] using h3

private theorem cocyl_nonempty (v : FreeGroup α) (x : α × Bool) : (cocyl v x).Nonempty := by
  rw [← cyl_back]
  exact cyl_nonempty _ _

private theorem step_count [Finite α] [Nontrivial α] {D : List (α × Bool)}
    (hD : IsReduced (w.b :: (D ++ [w.a]))) (x : An α) (T : Finset (FreeGroup α))
    (hT : ∀ g ∈ T, w.Ll (1, true) (tr g x) ∧
      w.Ll (tr g x) (MulAut.conj (w.elt * FreeGroup.mk D), true)) :
    T.card ≤ w.mid.length + D.length + 2 := by
  have hred : IsReduced (w.a :: ((w.mid ++ w.b :: D) ++ [w.a])) := by
    have e : w.a :: ((w.mid ++ w.b :: D) ++ [w.a]) = (w.a :: w.mid) ++ [w.b] ++ (D ++ [w.a]) := by
      simp
    rw [e]
    exact IsReduced.append_overlap (by simpa using w.red) (by simpa using hD) (by simp)
  have hv : (1 : FreeGroup α) * ltr w.a * FreeGroup.mk (w.mid ++ w.b :: D) =
      w.elt * FreeGroup.mk D := by
    simp [elt, ltr]
  have := w.count x 1 w.a (w.mid ++ w.b :: D) w.a hred T ?_
  · simpa [add_assoc, add_comm, add_left_comm] using this
  intro g hg
  obtain ⟨h1, h2⟩ := hT g hg
  rw [hv]
  have h0 : ∀ k, k ∈ w.Bp ((1, true) : An α) ↔ k ∈ cyl (ltr w.a * FreeGroup.mk w.mid) w.b := by
    intro k
    simp [Bp, side]
  have h3 : ∀ k ∈ cyl (w.elt * FreeGroup.mk D) w.a, k ∈ w.Bp (tr g x) := by
    intro k hk
    by_contra h4
    have h5 : k ∈ w.side _ false := h2 k hk.1 h4
    rw [mem_side_conj_false] at h5
    exact h5.2 hk.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := cocyl_nonempty 1 w.a
    refine ⟨k, hk, h1 k hk.1 fun h4 => ?_⟩
    rw [h0] at h4
    have h5 := cyl_path 1 w.a w.mid w.b w.red
    rw [one_mul] at h5
    exact hk.2 (h5 h4).2
  · obtain ⟨k, hk, h4, h5⟩ := w.gap_nonempty ((1, true) : An α)
    refine ⟨k, ⟨hk, ?_⟩, h1 k hk h4⟩
    by_contra h6
    apply h5
    simp only [Bm, Bool.not_true, side, Set.mem_ofPred_eq, inv_one, MulAut.one_apply]
    exact ⟨hk, h6⟩
  · rintro ⟨k, hk, hk'⟩
    exact w.Bm_Bp_disjoint hk' (h3 k hk)
  · obtain ⟨k, hk⟩ := cyl_nonempty (w.elt * FreeGroup.mk D) w.a
    exact ⟨k, hk, h3 k hk⟩

omit [DecidableEq α] in
private theorem act_tr (ψ : MulAut (FreeGroup α)) (g : FreeGroup α) (x : An α) :
    act ψ (tr g x) = tr (ψ g) (act ψ x) := by
  refine Prod.ext ?_ rfl
  change ψ * (MulAut.conj g * x.1) = MulAut.conj (ψ g) * (ψ * x.1)
  ext k
  simp [MulAut.mul_apply]

/-- Counting translates in one step from any starting frame. -/
private theorem step_count_true [Finite α] [Nontrivial α] {D : List (α × Bool)}
    (hD : IsReduced (w.b :: (D ++ [w.a]))) (ω : MulAut (FreeGroup α)) (x : An α)
    (T : Finset (FreeGroup α))
    (hT : ∀ g ∈ T, w.Ll (ω, true) (tr g x) ∧
      w.Ll (tr g x) (ω * MulAut.conj (w.elt * FreeGroup.mk D), true)) :
    T.card ≤ w.mid.length + D.length + 2 := by
  classical
  have h1 := w.step_count hD (act ω⁻¹ x) (T.image fun g => ω⁻¹ g) ?_
  · rwa [Finset.card_image_of_injective _ ω⁻¹.injective] at h1
  intro g hg
  obtain ⟨g, hg', rfl⟩ := Finset.mem_image.1 hg
  obtain ⟨h2, h3⟩ := hT g hg'
  rw [← act_tr]
  constructor
  · have := (w.ll_act ω⁻¹).2 h2
    simpa [act] using this
  · have := (w.ll_act ω⁻¹).2 h3
    simpa [act] using this

omit [DecidableEq α] in
private theorem flip_tr (g : FreeGroup α) (x : An α) : flip (tr g x) = tr g (flip x) := rfl

/-! ### A generating set of blocking words -/

/-- Connecting words: the generators, and the square of `i₀`. -/
private def conn (i₀ : α) : Option α → List (α × Bool)
  | some i => [(i, true)]
  | none => [(i₀, true), (i₀, true)]

/-- The elements spelled by the word followed by a connecting word. -/
private def yy (i₀ : α) (j : Option α) : FreeGroup α := w.elt * FreeGroup.mk (conn i₀ j)

private theorem yy_some (i₀ i : α) : w.yy i₀ (some i) = w.elt * ltr (i, true) := rfl

private theorem yy_none (i₀ : α) : w.yy i₀ none = w.elt * ltr (i₀, true) * ltr (i₀, true) := by
  simp [yy, conn, ltr, mul_assoc]

omit [DecidableEq α] in
private theorem red_pos {x : α × Bool} {i : α} {L : List (α × Bool)} (hx : x.2 = true)
    (h : IsReduced ((i, true) :: L)) : IsReduced (x :: (i, true) :: L) := by
  rw [isReduced_cons_cons']
  exact ⟨fun e => by simpa [bar, hx] using congrArg Prod.snd e, h⟩

omit [DecidableEq α] in
private theorem conn_red (i₀ i₁ i₂ : α) (j : Option α) (L : List (α × Bool))
    (h : IsReduced ((i₂, true) :: L)) :
    IsReduced ((i₁, true) :: (conn i₀ j ++ (i₂, true) :: L)) := by
  cases j with
  | none => exact red_pos rfl (red_pos rfl (red_pos rfl h))
  | some i => exact red_pos rfl (red_pos rfl h)

section

variable {i₀ i₁ : α} (h01 : i₀ ≠ i₁) (ha : w.a = (i₁, true)) (hb : w.b = (i₁, true))
include h01 ha hb

omit h01 in
private theorem yy_red (j : Option α) : IsReduced (w.b :: (conn i₀ j ++ [w.a])) := by
  rw [ha, hb]
  exact conn_red _ _ _ _ _ (by simp [IsReduced])

omit h01 hb in
private theorem word_red (i : α) : IsReduced ((i, true) :: (w.a :: w.mid ++ [w.b])) := by
  have h := w.red
  rw [ha] at h ⊢
  exact red_pos rfl h

omit hb in
/-- Beyond `y j` followed by the word, the first directions determine `j`. -/
private theorem disjoint_fwd {j j' : Option α} (hj : j ≠ j') {h : FreeGroup α}
    (h1 : h ∈ w.side (MulAut.conj (w.yy i₀ j)) true)
    (h2 : h ∈ w.side (MulAut.conj (w.yy i₀ j')) true) : False := by
  have key : ∀ (v : FreeGroup α) (i : α),
      cyl (v * ltr (i, true) * (ltr w.a * FreeGroup.mk w.mid)) w.b ⊆ cyl v (i, true) := by
    intro v i
    have := cyl_path v (i, true) (w.a :: w.mid) w.b (w.word_red ha i)
    have e : ltr w.a * FreeGroup.mk w.mid = FreeGroup.mk (w.a :: w.mid) := by simp [ltr]
    rwa [e]
  have key2 : ∀ v : FreeGroup α,
      cyl (v * (ltr w.a * FreeGroup.mk w.mid)) w.b ⊆ cyl v w.a := by
    intro v
    have := cyl_path v w.a w.mid w.b w.red
    rwa [← mul_assoc]
  have one : ∀ {i : α} {j' : Option α}, some i ≠ j' →
      h ∈ w.side (MulAut.conj (w.yy i₀ (some i))) true →
      h ∈ w.side (MulAut.conj (w.yy i₀ j')) true → False := by
    intro i j' hj h1 h2
    rw [mem_side_conj_true, yy_some] at h1
    rw [mem_side_conj_true] at h2
    have h3 := key _ _ h1
    cases j' with
    | some i' =>
      rw [yy_some] at h2
      have h4 := (h3.2.unique (key _ _ h2).2)
      exact hj (by simpa using h4)
    | none =>
      rw [yy_none] at h2
      have h4 := key _ _ h2
      have h5 : h ∈ cyl w.elt (i₀, true) := by
        refine cyl_next_subset ?_ h4
        simp [bar]
      have h6 := h3.2.unique h5.2
      have h7 := key2 _ h1
      rw [h6] at h7
      have h8 := h7.2.unique h4.2
      rw [ha] at h8
      exact h01 (by simpa using h8.symm)
  cases j with
  | some i => exact one hj h1 h2
  | none =>
    cases j' with
    | none => exact hj rfl
    | some i => exact one (Ne.symm hj) h2 h1

omit hb ha in
private theorem exists_expo (h0 : expo i₀ w.elt = Multiplicative.ofAdd 1)
    (h1 : expo i₁ w.elt = Multiplicative.ofAdd 1) (j : Option α) :
    ∃ χ : FreeGroup α →* Multiplicative ℤ, χ (w.yy i₀ j) = Multiplicative.ofAdd 1 := by
  have hl : ∀ i k : α, expo i (ltr (k, true)) = if k = i then Multiplicative.ofAdd 1 else 1 := by
    intro i k
    change FreeGroup.lift _ (of k) = _
    simp
  by_cases hj : ∃ i, j = some i ∧ i ≠ i₀
  · obtain ⟨i, rfl, hi⟩ := hj
    refine ⟨expo i₀, ?_⟩
    rw [yy_some, _root_.map_mul, h0, hl, ite_eq_right hi, mul_one]
  · refine ⟨expo i₁, ?_⟩
    cases j with
    | none =>
      rw [yy_none, _root_.map_mul, _root_.map_mul, h1, hl, ite_eq_right h01, mul_one, mul_one]
    | some i =>
      have hi : i = i₀ := by
        by_contra hi
        exact hj ⟨i, rfl, hi⟩
      rw [yy_some, _root_.map_mul, h1, hl, hi, ite_eq_right h01, mul_one]

end

private theorem hom_ext_yy {G : Type*} [Group G] (i₀ : α) {f g : FreeGroup α →* G}
    (h : ∀ j, f (w.yy i₀ j) = g (w.yy i₀ j)) : f = g := by
  have h1 : f (ltr (i₀, true)) = g (ltr (i₀, true)) := by
    have e : ltr (i₀, true) = (w.yy i₀ (some i₀))⁻¹ * w.yy i₀ none := by
      rw [yy_some, yy_none]
      group
    rw [e, _root_.map_mul, _root_.map_mul, _root_.map_inv, _root_.map_inv, h, h]
  have h2 : f w.elt = g w.elt := by
    have e : w.elt = w.yy i₀ (some i₀) * (ltr (i₀, true))⁻¹ := by
      rw [yy_some]
      group
    rw [e, _root_.map_mul, _root_.map_mul, _root_.map_inv, _root_.map_inv, h, h1]
  ext i
  have e : of i = w.elt⁻¹ * w.yy i₀ (some i) := by
    rw [yy_some, inv_mul_cancel_left]
    rfl
  rw [e, _root_.map_mul, _root_.map_mul, _root_.map_inv, _root_.map_inv, h, h2]

end BWord

end

end FreeGroup.Ends

end

/-! ## Transitions between free bases -/

section

namespace FreeGroup.Ends

section

variable {α : Type*} [DecidableEq α]

/-- `τ` maps no complement of a direction at the base point into one direction. -/
private def Normal (τ : MulAut (FreeGroup α)) : Prop :=
  ∀ e' e'' : α × Bool, ∃ h ∈ cocyl 1 e'', τ h ∉ cyl 1 e'

/-- Every automorphism is normal after composition with an inner automorphism. -/
private theorem exists_normal [Finite α] [Nontrivial α] (τ : MulAut (FreeGroup α)) :
    ∃ c : FreeGroup α, Normal (MulAut.conj c * τ) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne α
  let V : FreeGroup α → α × Bool → Prop := fun c e' =>
    ∃ e'', ∀ h ∈ cocyl 1 e'', τ h ∈ cyl c e'
  have hV : ∀ c, ∃ e', V c e' := by
    intro c
    have := hcon c⁻¹
    simp only [Normal, not_forall, not_exists, not_and, not_not] at this
    obtain ⟨e', e'', h⟩ := this
    refine ⟨e', e'', fun k hk => ?_⟩
    have h1 := (conj_mem_cyl (v := 1) (x := e') c).2 (h k hk)
    simp only [MulAut.mul_apply, MulAut.conj_apply, inv_inv, mul_one] at h1
    have h2 : c * (c⁻¹ * τ k * c) * c⁻¹ = τ k := by group
    rwa [h2] at h1
  have hstep : ∀ k, ∃ c e', c.norm = k ∧ (c * ltr e').norm = c.norm + 1 ∧ V c e' := by
    intro k
    induction k with
    | zero =>
      obtain ⟨e', he'⟩ := hV 1
      exact ⟨1, e', norm_one, by simp [ltr, norm], he'⟩
    | succ k ih =>
      obtain ⟨c, e', hc, hce, e₁, he₁⟩ := ih
      obtain ⟨e'', e₂, he₂⟩ := hV (c * ltr e')
      refine ⟨c * ltr e', e'', by rw [hce, hc], ?_, e₂, he₂⟩
      have hne : e'' ≠ bar e' := by
        rintro rfl
        obtain ⟨x, hx1, hx2⟩ := exists_ne_two hi e₁ e₂
        obtain ⟨h, hh⟩ := BWord.cyl_nonempty 1 x
        have h1 := he₁ h ⟨hh.1, fun h3 => hx1 (hh.2.unique h3)⟩
        have h2 := he₂ h ⟨hh.1, fun h3 => hx2 (hh.2.unique h3)⟩
        rw [cyl_back] at h2
        exact h2.2 h1.2
      have h3 := norm_inv_mul (inv_start hce) (ltr_mem e'') hne.symm
      rw [inv_inv, norm_inv_eq] at h3
      rw [h3]
      simp [ltr, norm]
  have := Fintype.ofFinite (α × Bool)
  choose N hN using fun x : α × Bool => img_pure τ 1 x
  obtain ⟨c, e', hc, hce, e'', he''⟩ := hstep (Finset.univ.sup N)
  obtain ⟨x, hx, -⟩ := exists_ne_two hi e'' e''
  obtain ⟨x', hx', hxx'⟩ := exists_ne_two hi e'' x
  obtain ⟨h, hh⟩ := BWord.cyl_nonempty 1 x
  obtain ⟨h', hh'⟩ := BWord.cyl_nonempty 1 x'
  have h1 := he'' h ⟨hh.1, fun h3 => hx (hh.2.unique h3)⟩
  have h2 := he'' h' ⟨hh'.1, fun h3 => hx' (hh'.2.unique h3)⟩
  have himg : ∀ k, τ k ∈ img τ 1 x ↔ k ∈ cyl 1 x := by
    intro k
    simp [img]
  rcases hN x c (hc ▸ Finset.le_sup (Finset.mem_univ x)) e' hce with h3 | h3
  · exact hxx' (hh'.2.unique ((himg _).1 (h3 _ h2)).2)
  · exact h3 _ h1 ((himg _).2 hh)

/-- Some direction for `τ` misses some direction of the standard tree at the base point. -/
private theorem exists_apart [Finite α] [Nontrivial α] (τ : MulAut (FreeGroup α)) :
    ∃ x y : α × Bool, ∀ h ∈ cyl 1 x, τ h ∉ cyl 1 y := by
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne α
  let x₀ : α × Bool := (i₀, true)
  obtain ⟨x', hx', -⟩ := exists_ne_two hi x₀ x₀
  have himg : ∀ {x} k, τ k ∈ img τ 1 x ↔ k ∈ cyl 1 x := by
    intro x k
    simp [img]
  have hd : ∃ d, ¬ Cross (img τ 1 x₀) 1 d := by
    by_cases hC : ∃ v x, Cross (img τ 1 x₀) v x
    · obtain ⟨d₁, d₂, -, h⟩ := exists_cut_img τ 1 x₀ hC
      by_contra h1
      push Not at h1
      exact h 1 (h1 d₁) (h1 d₂)
    · exact ⟨x₀, fun h => hC ⟨_, _, h⟩⟩
  obtain ⟨d, hd⟩ := hd
  obtain ⟨d', hd', -⟩ := exists_ne_two hi d d
  have h0 : ∀ h ∈ cyl 1 x', τ h ∉ img τ 1 x₀ := fun h hh h1 =>
    hx' (hh.2.unique ((himg h).1 h1).2)
  have hco : ∀ k ∈ cyl (1 : FreeGroup α) d', k ∈ cocyl 1 d := fun k hk =>
    ⟨hk.1, fun h => hd' (hk.2.unique h)⟩
  by_contra hcon
  push Not at hcon
  refine hd ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨h, h1, h2⟩ := hcon x₀ d
    exact ⟨_, h2, (himg h).2 h1⟩
  · obtain ⟨h, h1, h2⟩ := hcon x' d
    exact ⟨_, h2, h0 h h1⟩
  · obtain ⟨h, h1, h2⟩ := hcon x₀ d'
    exact ⟨_, hco _ h2, (himg h).2 h1⟩
  · obtain ⟨h, h1, h2⟩ := hcon x' d'
    exact ⟨_, hco _ h2, h0 h h1⟩

namespace BWord

variable (w : BWord α)

/-- A chain of translates of `x` between two annuli has at most `C` members. -/
private def Fits (C : ℕ) (a b : An α) : Prop := ∀ (x : An α) (k : ℕ) (f : ℕ → FreeGroup α),
  (∀ i < k, w.Ll a (tr (f i) x) ∧ w.Ll (tr (f i) x) b) →
  (∀ i j, i < j → j < k → w.Ll (tr (f i) x) (tr (f j) x)) → k ≤ C

private theorem fits_act {C : ℕ} {a b : An α} (ψ : MulAut (FreeGroup α)) (h : w.Fits C a b) :
    w.Fits C (act ψ a) (act ψ b) := by
  intro x k f h1 h2
  have e : ∀ i, act ψ (tr (ψ⁻¹ (f i)) (act ψ⁻¹ x)) = tr (f i) x := by
    intro i
    rw [act_tr]
    simp [act]
  refine h (act ψ⁻¹ x) k (fun i => ψ⁻¹ (f i)) (fun i hi => ?_) fun i j hij hj => ?_
  · rw [← w.ll_act ψ, ← w.ll_act ψ (y := b), e]
    exact h1 i hi
  · rw [← w.ll_act ψ, e, e]
    exact h2 i j hij hj

private theorem fits_flip {C : ℕ} {a b : An α} (h : w.Fits C a b) : w.Fits C (flip b) (flip a) := by
  intro x k f h1 h2
  refine h (flip x) k (fun i => f (k - 1 - i)) (fun i hi => ?_) fun i j hij hj => ?_
  · obtain ⟨h3, h4⟩ := h1 (k - 1 - i) (by omega)
    rw [← flip_tr]
    exact ⟨w.ll_flip.1 (by simpa [flip] using h4), w.ll_flip.1 (by simpa [flip] using h3)⟩
  · rw [← flip_tr, ← flip_tr, w.ll_flip]
    exact h2 _ _ (by omega) (by omega)

private theorem chain_injOn [Nontrivial α] {x : An α} {k : ℕ} {f : ℕ → FreeGroup α}
    (h2 : ∀ i j, i < j → j < k → w.Ll (tr (f i) x) (tr (f j) x)) :
    Set.InjOn f {i | i < k} := by
  intro i hi j hj hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (hij ▸ h2 i j h hj) (w.ll_irrefl _)
  · exact h
  · exact absurd (hij ▸ h2 j i h hi) (w.ll_irrefl _)

private theorem fits_step [Finite α] [Nontrivial α] {D : List (α × Bool)}
    (hD : IsReduced (w.b :: (D ++ [w.a]))) (ω : MulAut (FreeGroup α)) :
    w.Fits (w.mid.length + D.length + 2) (ω, true)
      (ω * MulAut.conj (w.elt * FreeGroup.mk D), true) := by
  classical
  intro x k f h1 h2
  have h3 := w.step_count_true hD ω x ((Finset.range k).image f) ?_
  · rwa [Finset.card_image_of_injOn, Finset.card_range] at h3
    intro i hi j hj
    exact w.chain_injOn h2 (by simpa using hi) (by simpa using hj)
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
    exact h1 i (Finset.mem_range.1 hi)

/-! ### Junctions -/

section

variable {D₁ : List (α × Bool)} {e₁ x₀ : α × Bool} {D₂ : List (α × Bool)}
  (h₁ : IsReduced (w.b :: (D₁ ++ [e₁]))) {L₂ : List (α × Bool)} (h₂ : D₂ ++ [w.a] = x₀ :: L₂)
  (h₂' : IsReduced (D₂ ++ [w.a])) {τ : MulAut (FreeGroup α)}
  (hτ : ∀ h ∈ cyl 1 x₀, τ h ∉ cyl 1 (bar e₁))
include h₁ h₂ h₂' hτ

omit h₁ hτ in
private theorem cyl_D₂ : cyl (FreeGroup.mk D₂) w.a ⊆ cyl 1 x₀ := by
  cases D₂ with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h₂
    rw [← one_eq_mk, h₂.1]
  | cons c D =>
    simp only [List.cons_append, List.cons.injEq] at h₂
    have h := cyl_path 1 c D w.a (by simpa using h₂')
    have e : (1 : FreeGroup α) * ltr c * FreeGroup.mk D = FreeGroup.mk (c :: D) := by simp [ltr]
    rw [e] at h
    rwa [← h₂.1]

private theorem junction_ll : w.Ll (1, true)
    (MulAut.conj (w.elt * FreeGroup.mk (D₁ ++ [e₁])) * τ *
      MulAut.conj (FreeGroup.mk D₂), true) := by
  intro h hh h1
  set p := w.elt * FreeGroup.mk (D₁ ++ [e₁]) with hp
  by_contra h2
  -- `h = p * τ k * p⁻¹` with `k` beyond the second path
  obtain ⟨k, rfl⟩ := (MulAut.conj p * τ).surjective h
  have hk : k ≠ 1 := fun e => hh (by simp [e])
  have h3 : k ∈ cyl (FreeGroup.mk D₂) w.a := by
    refine ⟨hk, ?_⟩
    by_contra h4
    apply h2
    change _ ∈ w.side _ false
    rw [w.mem_side_mul, mem_side_conj_false]
    exact ⟨hk, h4⟩
  have h4 := hτ k (w.cyl_D₂ h₂ h₂' (x₀ := x₀) h3)
  apply h1
  -- the last edge of the first path
  have h5 : τ k ∈ cocyl 1 (bar e₁) := ⟨by simpa using hk, fun h => h4 ⟨by simpa using hk, h⟩⟩
  have h6 : p * τ k * p⁻¹ ∈ cyl (w.elt * FreeGroup.mk D₁) e₁ := by
    rw [← cyl_back, bar_bar, ← conj_mem_cyl p] at h5
    have e : p * (1 * ltr (bar e₁)) = w.elt * FreeGroup.mk D₁ := by
      rw [hp]
      simp only [ltr, ← mul_mk, bar]
      have : (FreeGroup.mk [e₁] : FreeGroup α) * FreeGroup.mk [(e₁.1, !e₁.2)] = 1 := by
        have := ltr_bar e₁
        rw [ltr, bar] at this
        rw [this, ltr, mul_inv_cancel]
      rw [one_mul, mul_assoc, mul_assoc, this, mul_one]
    rwa [e] at h5
  have h7 := w.cyl_step h₁ h6
  simpa [Bp, side, MulAut.mul_apply] using h7

private theorem junction_fits [Finite α] [Nontrivial α] (hN : Normal τ) :
    w.Fits (w.mid.length + D₁.length + D₂.length + 6) (1, true)
      (MulAut.conj (w.elt * FreeGroup.mk (D₁ ++ [e₁])) * τ * MulAut.conj (FreeGroup.mk D₂),
        true) := by
  classical
  set p := w.elt * FreeGroup.mk (D₁ ++ [e₁]) with hp
  -- move the end of the first path to the base point
  suffices H : w.Fits (w.mid.length + D₁.length + D₂.length + 6) (MulAut.conj p⁻¹, true)
      (τ * MulAut.conj (FreeGroup.mk D₂), true) by
    have := w.fits_act (MulAut.conj p) H
    simpa [act, mul_assoc] using this
  intro x k f hA hc
  set B : ℕ → An α := fun i => tr (f i) x with hB
  -- first path, from `p⁻¹`
  have hred : IsReduced (w.a :: ((w.mid ++ w.b :: D₁) ++ [e₁])) := by
    have e : w.a :: ((w.mid ++ w.b :: D₁) ++ [e₁]) = (w.a :: w.mid) ++ [w.b] ++ (D₁ ++ [e₁]) := by
      simp
    rw [e]
    exact IsReduced.append_overlap (by simpa using w.red) (by simpa using h₁) (by simp)
  have hend : p⁻¹ * ltr w.a * FreeGroup.mk (w.mid ++ w.b :: D₁) = ltr (bar e₁) := by
    have e : p = ltr w.a * FreeGroup.mk (w.mid ++ w.b :: D₁) * ltr e₁ := by
      simp [hp, elt, ltr]
    rw [e, ltr_bar]
    group
  have hlast : cyl (ltr (bar e₁)) e₁ = cocyl 1 (bar e₁) := by
    have := cyl_back 1 (bar e₁)
    rwa [bar_bar, one_mul] at this
  have hback : cocyl p⁻¹ w.a ⊆ cyl 1 (bar e₁) := by
    intro h hh
    refine ⟨hh.1, ?_⟩
    by_contra h1
    have h2 : h ∈ cyl (ltr (bar e₁)) e₁ := hlast ▸ ⟨hh.1, h1⟩
    rw [← hend] at h2
    exact hh.2 (cyl_path p⁻¹ w.a _ e₁ hred h2).2
  obtain ⟨k₀, hk₀⟩ := cocyl_nonempty p⁻¹ w.a
  have hk₀B : ∀ i < k, k₀ ∈ w.Bm (B i) := by
    intro i hi
    refine (hA i hi).1 k₀ hk₀.1 fun h1 => ?_
    have h2 : k₀ ∈ w.side (MulAut.conj p⁻¹) false := by
      rw [mem_side_conj_false]
      exact hk₀
    exact w.side_disjoint h1 h2
  obtain ⟨q₀, hq₀⟩ := cyl_nonempty (FreeGroup.mk D₂) w.a
  have hqB : ∀ i < k, ∀ q ∈ cyl (FreeGroup.mk D₂) w.a, τ q ∈ w.Bp (B i) := by
    intro i hi q hq
    by_contra h1
    have h2 := (hA i hi).2 (τ q) (by simpa using hq.1) h1
    change _ ∈ w.side _ false at h2
    rw [w.mem_side_mul, mem_side_conj_false] at h2
    exact h2.2 hq.2
  have hinj : Set.InjOn f {i | i < k} := w.chain_injOn hc
  -- first class: behind the end of the first path
  let I₁ := (Finset.range k).filter fun i => ¬ (cocyl 1 (bar e₁) ∩ w.Bm (B i)).Nonempty
  have hI₁ : I₁.card ≤ w.mid.length + D₁.length + 2 := by
    have h3 := w.count x p⁻¹ w.a (w.mid ++ w.b :: D₁) e₁ hred (I₁.image f) ?_
    · rw [Finset.card_image_of_injOn] at h3
      · simpa [add_assoc, add_comm, add_left_comm] using h3
      · intro i hi j hj
        exact hinj (by simpa [I₁] using (Finset.mem_filter.1 hi).1)
          (by simpa [I₁] using (Finset.mem_filter.1 hj).1)
    intro g hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨hik, hi'⟩ := Finset.mem_filter.1 hi
    rw [Finset.mem_range] at hik
    rw [hend, hlast]
    refine ⟨⟨k₀, hk₀, hk₀B i hik⟩, ?_, hi', ?_⟩
    · obtain ⟨g, hg1, hg2, hg3⟩ := w.gap_nonempty ((MulAut.conj p⁻¹, true) : An α)
      refine ⟨g, ⟨hg1, ?_⟩, (hA i hik).1 g hg1 hg2⟩
      by_contra h4
      apply hg3
      change _ ∈ w.side _ false
      rw [mem_side_conj_false]
      exact ⟨hg1, h4⟩
    · refine ⟨τ q₀, ⟨by simpa using hq₀.1, fun h => ?_⟩, hqB i hik q₀ hq₀⟩
      exact hτ q₀ (w.cyl_D₂ h₂ h₂' (x₀ := x₀) hq₀) ⟨by simpa using hq₀.1, h⟩
  -- second class: beyond the start of the second path
  have hact : ∀ i, act τ⁻¹ (B i) = tr (τ⁻¹ (f i)) (act τ⁻¹ x) := fun i => act_tr _ _ _
  have hBm' : ∀ i h, h ∈ w.Bm (act τ⁻¹ (B i)) ↔ τ h ∈ w.Bm (B i) := by
    intro i h
    have := w.mem_Bm_act τ⁻¹ (B i) (τ h)
    simpa using this
  have hBp' : ∀ i h, h ∈ w.Bp (act τ⁻¹ (B i)) ↔ τ h ∈ w.Bp (B i) := by
    intro i h
    have := w.mem_Bp_act τ⁻¹ (B i) (τ h)
    simpa using this
  have hk₀τ : τ⁻¹ k₀ ∈ cocyl 1 x₀ := by
    refine ⟨by simpa using hk₀.1, fun h => ?_⟩
    have := hτ (τ⁻¹ k₀) ⟨by simpa using hk₀.1, h⟩
    rw [MulAut.apply_inv_self] at this
    exact this (hback hk₀)
  let I₂ := (Finset.range k).filter fun i => (cyl 1 x₀ ∩ w.Bm (act τ⁻¹ (B i))).Nonempty
  have hI₂ : I₂.card ≤ D₂.length := by
    cases hD : D₂ with
    | nil =>
      have : I₂ = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun i hi => ?_
        rintro ⟨h, hh, hh'⟩
        rw [hBm'] at hh'
        refine w.Bm_Bp_disjoint hh' (hqB i (Finset.mem_range.1 hi) h ?_)
        rw [hD, ← one_eq_mk]
        rw [hD] at h₂
        simp only [List.nil_append, List.cons.injEq] at h₂
        rwa [h₂.1]
      rw [this]
      simp
    | cons c D =>
      have hcx : c = x₀ := by
        rw [hD] at h₂
        simpa using (List.cons.inj h₂).1
      subst hcx
      have h3 := w.count (act τ⁻¹ x) 1 c D w.a (by rw [hD] at h₂'; simpa using h₂')
        (I₂.image fun i => τ⁻¹ (f i)) ?_
      · rw [Finset.card_image_of_injOn] at h3
        · simpa using h3
        · intro i hi j hj hij
          exact hinj (by simpa [I₂] using (Finset.mem_filter.1 hi).1)
            (by simpa [I₂] using (Finset.mem_filter.1 hj).1) (τ⁻¹.injective hij)
      intro g hg
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨hik, hi'⟩ := Finset.mem_filter.1 hi
      rw [Finset.mem_range] at hik
      have e : (1 : FreeGroup α) * ltr c * FreeGroup.mk D = FreeGroup.mk D₂ := by
        rw [hD]
        simp [ltr]
      rw [← hact, e]
      refine ⟨⟨_, hk₀τ, (hBm' _ _).2 (by simpa using hk₀B i hik)⟩, hi', ?_,
        ⟨q₀, hq₀, (hBp' _ _).2 (hqB i hik _ hq₀)⟩⟩
      rintro ⟨h, hh, hh'⟩
      exact w.Bm_Bp_disjoint ((hBm' _ _).1 hh') (hqB i hik h hh)
  -- the remaining class
  have himg : ∀ d : α × Bool, img (1 : MulAut (FreeGroup α)) 1 d = cyl 1 d := fun _ => rfl
  have hone : ∀ (y : An α) (g : ℕ → FreeGroup α) (I : Finset ℕ), Set.InjOn g I →
      (∀ i ∈ I, w.Sync (tr (g i) y) 1) → I.card ≤ 1 := by
    intro y g I hg hs
    refine Finset.card_le_one.2 fun i hi j hj => hg hi hj ?_
    have := w.sync_unique (w.sync_tr _ (hs i hi)) (w.sync_tr _ (hs j hj))
    simpa using this
  let I₃ := (Finset.range k).filter fun i => (cocyl 1 (bar e₁) ∩ w.Bm (B i)).Nonempty ∧
    ¬ (cyl 1 x₀ ∩ w.Bm (act τ⁻¹ (B i))).Nonempty
  have hI₃ : ∀ i ∈ I₃, i < k := fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1
  have hα : ∀ i ∈ I₃, ¬ w.Sync (B i) 1 → ∃ e', ∀ q ∈ w.Bp (B i), q ∈ cyl 1 e' := by
    intro i hi hs
    obtain ⟨-, ⟨r, hr, hr'⟩, -⟩ := Finset.mem_filter.1 hi
    have hk := hk₀B i (hI₃ i hi)
    obtain ⟨y', hy'⟩ := exists_dir 1 hr.1
    have hy'' : bar e₁ ≠ y' := fun e => hr.2 (e ▸ hy')
    have h1 : ∃ d, (cyl 1 d ∩ w.Bm (B i)).Nonempty ∧ (cyl 1 d ∩ w.Bp (B i)).Nonempty := by
      by_contra h2
      exact hs ⟨fun d h3 h4 => h2 ⟨d, h3, h4⟩, bar e₁, y', hy'', ⟨k₀, hback hk₀, hk⟩,
        r, ⟨hr.1, hy'⟩, hr'⟩
    obtain ⟨d, ⟨a, ha, ha'⟩, b, hb, hb'⟩ := h1
    refine ⟨d, fun q hq => ?_⟩
    by_contra h2
    refine w.block (B i) 1 1 d ⟨a, ha', ha⟩ ?_ ⟨b, hb', hb⟩ ⟨q, hq, h2⟩
    by_cases h3 : bar e₁ = d
    · exact ⟨r, hr', fun h => hy'' (h3.trans (h.2.unique hy'))⟩
    · exact ⟨k₀, hk, fun h => h3 ((hback hk₀).2.unique h.2)⟩
  have hβ : ∀ i ∈ I₃, ¬ w.Sync (act τ⁻¹ (B i)) 1 →
      ∃ e'', ∀ q ∈ w.Bm (act τ⁻¹ (B i)), q ∈ cyl 1 e'' := by
    intro i hi hs
    obtain ⟨-, -, hno⟩ := Finset.mem_filter.1 hi
    by_contra hcon
    push Not at hcon
    apply hs
    have hq₀' : q₀ ∈ w.Bp (act τ⁻¹ (B i)) := (hBp' _ _).2 (hqB i (hI₃ i hi) _ hq₀)
    refine ⟨fun d => ?_, ?_⟩
    · rintro ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
      obtain ⟨q, hq, hq'⟩ := hcon d
      refine w.block (act τ⁻¹ (B i)) 1 1 d ⟨a, ha', ha⟩ ⟨q, hq, hq'⟩ ⟨b, hb', hb⟩
        ⟨q₀, hq₀', fun h => hno ⟨a, ?_, ha'⟩⟩
      rwa [(w.cyl_D₂ h₂ h₂' (x₀ := x₀) hq₀).2.unique h.2]
    · obtain ⟨q₁, hq₁⟩ := w.Bm_nonempty (act τ⁻¹ (B i))
      have h1 : q₁ ≠ 1 := w.side_ne_one hq₁
      obtain ⟨d₁, hd₁⟩ := exists_dir 1 h1
      obtain ⟨q₂, hq₂, hq₂'⟩ := hcon d₁
      have h2 : q₂ ≠ 1 := w.side_ne_one hq₂
      obtain ⟨d₂, hd₂⟩ := exists_dir 1 h2
      exact ⟨d₁, d₂, fun e => hq₂' ⟨h2, e ▸ hd₂⟩, ⟨q₁, ⟨h1, hd₁⟩, hq₁⟩, q₂, ⟨h2, hd₂⟩, hq₂⟩
  let J₁ := I₃.filter fun i => w.Sync (B i) 1
  let J₂ := I₃.filter fun i => w.Sync (act τ⁻¹ (B i)) 1
  let J₃ := I₃.filter fun i => ¬ w.Sync (B i) 1 ∧ ¬ w.Sync (act τ⁻¹ (B i)) 1
  have hJ₁ : J₁.card ≤ 1 := by
    refine hone x f J₁ (fun i hi j hj hij => ?_) fun i hi => (Finset.mem_filter.1 hi).2
    exact hinj (hI₃ i (Finset.mem_filter.1 hi).1) (hI₃ j (Finset.mem_filter.1 hj).1) hij
  have hJ₂ : J₂.card ≤ 1 := by
    refine hone (act τ⁻¹ x) (fun i => τ⁻¹ (f i)) J₂ (fun i hi j hj hij => ?_) fun i hi => ?_
    · exact hinj (hI₃ i (Finset.mem_filter.1 hi).1) (hI₃ j (Finset.mem_filter.1 hj).1)
        (τ⁻¹.injective hij)
    · rw [← hact]
      exact (Finset.mem_filter.1 hi).2
  have hJ₃ : J₃.card ≤ 1 := by
    have key : ∀ i ∈ J₃, ∀ j ∈ J₃, ¬ i < j := by
      intro i hi j hj hij
      obtain ⟨hi1, hi2, hi3⟩ := Finset.mem_filter.1 hi
      obtain ⟨hj1, hj2, hj3⟩ := Finset.mem_filter.1 hj
      obtain ⟨a, ha⟩ := hα i hi1 hi2
      obtain ⟨a', ha'⟩ := hα j hj1 hj2
      obtain ⟨b, hb⟩ := hβ i hi1 hi3
      obtain ⟨b', hb'⟩ := hβ j hj1 hj3
      have e1 : a = a' := (ha _ (hqB i (hI₃ i hi1) q₀ hq₀)).2.unique
        (ha' _ (hqB j (hI₃ j hj1) q₀ hq₀)).2
      obtain ⟨h, h1, h2⟩ := hN a b'
      have h3 : τ h ∉ w.Bp (B i) := fun h4 => h2 (ha _ h4)
      have h4 := hc i j hij (hI₃ j hj1) (τ h) (by simpa using h1.1) h3
      exact h1.2 (hb' h ((hBm' _ _).2 h4)).2
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    rcases lt_trichotomy i j with h | h | h
    · exact absurd h (key i hi j hj)
    · exact h
    · exact absurd h (key j hj i hi)
  have hcover : Finset.range k ⊆ I₁ ∪ I₂ ∪ (J₁ ∪ J₂ ∪ J₃) := by
    intro i hi
    by_cases h1 : (cocyl 1 (bar e₁) ∩ w.Bm (B i)).Nonempty
    · by_cases h2 : (cyl 1 x₀ ∩ w.Bm (act τ⁻¹ (B i))).Nonempty
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, h2⟩))
      · have h3 : i ∈ I₃ := Finset.mem_filter.2 ⟨hi, h1, h2⟩
        refine Finset.mem_union_right _ ?_
        by_cases h4 : w.Sync (B i) 1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h3, h4⟩))
        by_cases h5 : w.Sync (act τ⁻¹ (B i)) 1
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h3, h5⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h3, h4, h5⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hi, h1⟩))
  have h1 := Finset.card_le_card hcover
  have h2 := Finset.card_union_le (I₁ ∪ I₂) (J₁ ∪ J₂ ∪ J₃)
  have h3 := Finset.card_union_le I₁ I₂
  have h4 := Finset.card_union_le (J₁ ∪ J₂) J₃
  have h5 := Finset.card_union_le J₁ J₂
  rw [Finset.card_range] at h1
  omega

end

end BWord

end

end FreeGroup.Ends

end

/-! ## Weak order and common powers -/

section

namespace FreeGroup.Ends

section

variable {α : Type*} [DecidableEq α]

namespace BWord

variable (w : BWord α)

private def Le (x y : An α) : Prop := ∀ u, u ∈ w.Bm x → u ∉ w.Bp y

variable {w}

private theorem Ll.bm {x y : An α} (h : w.Ll x y) : w.Bm x ⊆ w.Bm y := fun u hu =>
  h u (w.side_ne_one hu) fun h1 => w.Bm_Bp_disjoint hu h1

private theorem Ll.bp {x y : An α} (h : w.Ll x y) : w.Bp y ⊆ w.Bp x := fun u hu => by
  by_contra h1
  exact w.Bm_Bp_disjoint (h u (w.side_ne_one hu) h1) hu

private theorem Le.mono {x y x' y' : An α} (h : w.Le x y) (h1 : w.Bm x' ⊆ w.Bm x)
    (h2 : w.Bp y' ⊆ w.Bp y) : w.Le x' y' := fun u hu hu' => h u (h1 hu) (h2 hu')

private theorem ll_le_ll {a b c d : An α} (h1 : w.Ll a b) (h2 : w.Le b c) (h3 : w.Ll c d) :
    w.Ll a d :=
  fun u hu h => h3 u hu (h2 u (h1 u hu h))

private theorem Ll.flip {x y : An α} (h : w.Ll x y) : w.Ll (flip y) (flip x) := w.ll_flip.2 h

omit [DecidableEq α] in
private theorem tr_tr (g h : FreeGroup α) (x : An α) : tr g (tr h x) = tr (g * h) x := by
  simp [tr, mul_assoc]

omit [DecidableEq α] in
@[simp] private theorem tr_one (x : An α) : tr 1 x = x := by simp [tr]

private theorem ll_tr (g : FreeGroup α) {x y : An α} : w.Ll (tr g x) (tr g y) ↔ w.Ll x y :=
  w.ll_act (MulAut.conj g)

omit [DecidableEq α] in
/-- Suppose each of two free group elements maps to `1` under some homomorphism to the additive
integers, possibly different for the two elements. If `h ^ a = h' ^ b` for natural exponents
with `b > 0`, then `h = h'`. -/
private theorem root_unique {h h' : FreeGroup α} {a b : ℕ} (hb : 0 < b) (hab : h ^ a = h' ^ b)
    (hχ : ∃ χ : FreeGroup α →* Multiplicative ℤ, χ h = Multiplicative.ofAdd 1)
    (hχ' : ∃ χ : FreeGroup α →* Multiplicative ℤ, χ h' = Multiplicative.ofAdd 1) : h = h' := by
  classical
  obtain ⟨χ, hχ⟩ := hχ
  obtain ⟨χ', hχ'⟩ := hχ'
  have hpow : ∀ (χ : FreeGroup α →* Multiplicative ℤ) (c : FreeGroup α) (n : ℤ),
      Multiplicative.toAdd (χ (c ^ n)) = n * Multiplicative.toAdd (χ c) := by
    intro χ c n
    rw [_root_.map_zpow, toAdd_zpow, smul_eq_mul]
  have hne : h' ^ b ≠ 1 := by
    intro e
    have h1 := hpow χ' h' b
    rw [zpow_natCast, e, hχ', _root_.map_one, toAdd_one, toAdd_ofAdd] at h1
    omega
  have h1 : Commute h (h' ^ b) := hab ▸ (Commute.refl h).pow_right a
  obtain ⟨c, n, m, rfl, rfl⟩ := IsFreeGroup.commute_iff_exists_zpow.1
    (IsFreeGroup.commute_trans h1 ((Commute.refl h').pow_left b) hne)
  have e1 := hpow χ c n
  have e2 := hpow χ' c m
  have e3 := congrArg (fun g => Multiplicative.toAdd (χ g)) hab
  simp only [← zpow_natCast, ← zpow_mul, hpow] at e3
  rw [hχ, toAdd_ofAdd] at e1
  rw [hχ', toAdd_ofAdd] at e2
  have hn := Int.eq_one_or_neg_one_of_mul_eq_one e1.symm
  have hm := Int.eq_one_or_neg_one_of_mul_eq_one e2.symm
  have ht : Multiplicative.toAdd (χ c) ≠ 0 := by
    intro e
    rw [e, mul_zero] at e1
    exact one_ne_zero e1
  have e4 := mul_right_cancel₀ ht e3
  rcases hn with rfl | rfl <;> rcases hm with rfl | rfl
  · rfl
  · omega
  · omega
  · rfl

end BWord

end

end FreeGroup.Ends

end

/-! ## Nested chains -/

section

namespace FreeGroup.Ends

section

variable {α : Type*} [DecidableEq α]

namespace BWord

variable {w : BWord α}

/-- Any two annuli are weakly ordered after flipping one of them. -/
private theorem le_four [Finite α] (x y : An α) :
    w.Le x y ∨ w.Le y x ∨ w.Le x (flip y) ∨ w.Le (flip x) y := by
  by_contra h
  simp only [not_or, Le, not_forall, not_not, Bm_flip, Bp_flip] at h
  obtain ⟨⟨u₁, h₁, h₁'⟩, ⟨u₂, h₂, h₂'⟩, ⟨u₃, h₃, h₃'⟩, ⟨u₄, h₄, h₄'⟩⟩ := h
  exact w.noCross x y ⟨u₃, h₃, h₃'⟩ ⟨u₁, h₁, h₁'⟩ ⟨u₂, h₂', h₂⟩ ⟨u₄, h₄, h₄'⟩

/-- A nested sequence of annuli. -/
private structure Chain (w : BWord α) where
  A : ℤ → An α
  nest : ∀ c, w.Ll (A c) (A (c + 1))

namespace Chain

variable (X : Chain w)

private theorem ll_lt {c d : ℤ} (h : c < d) : w.Ll (X.A c) (X.A d) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = c + 1 + n := ⟨(d - c - 1).toNat, by omega⟩
  clear h
  induction n with
  | zero => simpa using X.nest c
  | succ n ih =>
    have := w.ll_trans ih (X.nest (c + 1 + n))
    have e : c + 1 + (n : ℤ) + 1 = c + 1 + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rwa [e] at this

private theorem bm_mono {c d : ℤ} (h : c ≤ d) : w.Bm (X.A c) ⊆ w.Bm (X.A d) := by
  rcases h.eq_or_lt with rfl | h
  · exact subset_rfl
  · exact (X.ll_lt h).bm

private theorem bp_anti {c d : ℤ} (h : c ≤ d) : w.Bp (X.A d) ⊆ w.Bp (X.A c) := by
  rcases h.eq_or_lt with rfl | h
  · exact subset_rfl
  · exact (X.ll_lt h).bp

private theorem bp_sub_of_le {e : ℤ} {y : An α} (h : w.Le (X.A (e + 1)) y) :
    w.Bp y ⊆ w.Bp (X.A e) := by
  intro u hu
  by_contra h1
  exact h u (X.nest e u (w.side_ne_one hu) h1) hu

private theorem bm_sub_of_le {e : ℤ} {y : An α} (h : w.Le y (X.A e)) :
    w.Bm y ⊆ w.Bm (X.A (e + 1)) := by
  intro u hu
  refine X.nest e u (w.side_ne_one hu) fun h1 => h u hu h1

end Chain

end BWord

end

end FreeGroup.Ends

end

/-! ## Rigidity of overlapping runs -/

section

namespace FreeGroup.Ends

section

variable {α : Type*} [DecidableEq α]

namespace BWord

variable {w : BWord α}

omit [DecidableEq α] in
private theorem tr_zpow_cancel (h : FreeGroup α) (s : ℕ) (x : An α) :
    tr (h ^ (-(s : ℤ))) (tr (h ^ s) x) = x := by
  rw [tr_tr, zpow_neg, zpow_natCast, inv_mul_cancel, tr_one]

/-- Translates of one annulus by the powers of `hX`, sitting in windows of a block of period
`hY`, force a common power of `hX` and `hY` once there are more of them than the count bound. -/
private theorem common_power (A : ℤ → An α) (lo : ℤ) (hY : FreeGroup α) (L W K : ℕ)
    (shift : ∀ s : ℕ, s ≤ L → A (lo + s) = tr (hY ^ s) (A lo))
    (cnt : ∀ (x : An α) (T : Finset (FreeGroup α)), (∀ g ∈ T, w.Ll (A lo) (tr g x) ∧
      w.Ll (tr g x) (tr (hY ^ W) (A lo))) → T.card ≤ K)
    (x₀ : An α) (hX : FreeGroup α) (N : ℕ) (f : ℕ → ℕ) (hf : ∀ t ≤ N, f t + W ≤ L)
    (hz : ∀ t ≤ N, w.Ll (A (lo + f t)) (tr (hX ^ t) x₀) ∧
      w.Ll (tr (hX ^ t) x₀) (A (lo + (f t + W : ℕ))))
    (hN : K < N + 1) :
    ∃ t t', t < t' ∧ t' ≤ N ∧ hY ^ ((f t' : ℤ) - f t) = hX ^ ((t' : ℤ) - t) := by
  classical
  let g : ℕ → FreeGroup α := fun t => hY ^ (-(f t : ℤ)) * hX ^ t
  have hmem : ∀ t ≤ N, w.Ll (A lo) (tr (g t) x₀) ∧ w.Ll (tr (g t) x₀) (tr (hY ^ W) (A lo)) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hz t ht
    have e1 : tr (hY ^ (-(f t : ℤ))) (A (lo + f t)) = A lo := by
      rw [shift (f t) (by have := hf t ht; omega), tr_zpow_cancel]
    have e2 : tr (hY ^ (-(f t : ℤ))) (A (lo + (f t + W : ℕ))) = tr (hY ^ W) (A lo) := by
      rw [shift _ (hf t ht), tr_tr, ← zpow_natCast, ← zpow_add, ← zpow_natCast hY W]
      congr 2
      push_cast
      ring
    have e3 : tr (hY ^ (-(f t : ℤ))) (tr (hX ^ t) x₀) = tr (g t) x₀ := by rw [tr_tr]
    constructor
    · rw [← e1, ← e3, ll_tr]
      exact h1
    · rw [← e2, ← e3, ll_tr]
      exact h2
  have hcard := cnt x₀ ((Finset.range (N + 1)).image g) fun g' hg' => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hg'
    exact hmem t (by simpa [Nat.lt_succ_iff] using ht)
  have hni : ¬ Set.InjOn g (Finset.range (N + 1) : Set ℕ) := by
    intro hinj
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
    omega
  simp only [Set.InjOn, not_forall] at hni
  obtain ⟨t, ht, t', ht', hgg, hne⟩ := hni
  simp only [Finset.coe_range, Set.mem_Iio] at ht ht'
  have key : ∀ a b : ℕ, a ≤ N → b ≤ N → g a = g b →
      hY ^ ((f b : ℤ) - f a) = hX ^ ((b : ℤ) - a) := by
    intro a b _ _ hab
    have h1 : hY ^ (f b : ℤ) * g a = hY ^ (f b : ℤ) * g b := by rw [hab]
    simp only [g, ← mul_assoc, ← zpow_add] at h1
    rw [show (f b : ℤ) + -(f b : ℤ) = 0 by ring, zpow_zero, one_mul] at h1
    have h2 : hY ^ ((f b : ℤ) - f a) = hX ^ b * (hX ^ a)⁻¹ := by
      rw [← h1, mul_inv_cancel_right, sub_eq_add_neg]
    rw [h2, ← zpow_natCast hX b, ← zpow_natCast hX a, ← zpow_neg, ← zpow_add, sub_eq_add_neg]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨t, t', h, by omega, key t t' (by omega) (by omega) hgg⟩
  · exact ⟨t', t, h, by omega, key t' t (by omega) (by omega) hgg.symm⟩

/-- With the windows in increasing order, the two periods are equal. -/
private theorem equal_periods (A : ℤ → An α) (lo : ℤ) (hY : FreeGroup α) (L W K : ℕ)
    (shift : ∀ s : ℕ, s ≤ L → A (lo + s) = tr (hY ^ s) (A lo))
    (cnt : ∀ (x : An α) (T : Finset (FreeGroup α)), (∀ g ∈ T, w.Ll (A lo) (tr g x) ∧
      w.Ll (tr g x) (tr (hY ^ W) (A lo))) → T.card ≤ K)
    (x₀ : An α) (hX : FreeGroup α) (N : ℕ) (f : ℕ → ℕ) (hf : ∀ t ≤ N, f t + W ≤ L)
    (hz : ∀ t ≤ N, w.Ll (A (lo + f t)) (tr (hX ^ t) x₀) ∧
      w.Ll (tr (hX ^ t) x₀) (A (lo + (f t + W : ℕ))))
    (hN : K < N + 1) (hmono : ∀ t t', t ≤ t' → t' ≤ N → f t ≤ f t')
    (hχX : ∃ χ : FreeGroup α →* Multiplicative ℤ, χ hX = Multiplicative.ofAdd 1)
    (hχY : ∃ χ : FreeGroup α →* Multiplicative ℤ, χ hY = Multiplicative.ofAdd 1) :
    hY = hX := by
  obtain ⟨t, t', htt, ht', h⟩ := common_power A lo hY L W K shift cnt x₀ hX N f hf hz hN
  have hm := hmono t t' htt.le ht'
  have e1 : ((f t' : ℤ) - f t) = ((f t' - f t : ℕ) : ℤ) := by omega
  have e2 : ((t' : ℤ) - t) = ((t' - t : ℕ) : ℤ) := by omega
  rw [e1, e2, zpow_natCast, zpow_natCast] at h
  exact root_unique (by omega) h hχY hχX

end BWord

end

end FreeGroup.Ends

end

/-! ## Finite colourings of separators -/

section

namespace FreeGroup.Ends.BWord

section

variable {α : Type} [DecidableEq α] {w : BWord α}

/-- One side of `x` is contained in `S`. -/
private def Has (w : BWord α) (x : An α) (S : Set (FreeGroup α)) : Prop :=
  w.Bm x ⊆ S ∨ w.Bp x ⊆ S

private theorem cover_depth {h : FreeGroup α} (hh : h ≠ 1) (n : ℕ) :
    ∃ (v : FreeGroup α) (c : α × Bool), v.norm = n ∧ (v * ltr c).norm = n + 1 ∧ h ∈ cyl v c := by
  induction n with
  | zero =>
    obtain ⟨c, hc⟩ := exists_dir 1 hh
    exact ⟨1, c, norm_one, by simp [ltr, norm], hh, hc⟩
  | succ n ih =>
    obtain ⟨v, c, rfl, hv, hvc⟩ := ih
    obtain ⟨d, hd⟩ := exists_dir (v * ltr c) hh
    have hne : bar c ≠ d := fun e => (dir_back hh).1 (e ▸ hd) hvc.2
    have ht := norm_inv_mul (inv_start hv) (ltr_mem d) hne
    rw [inv_inv, norm_inv_eq, hv] at ht
    exact ⟨_, d, hv, by simpa [ltr, norm] using ht, hh, hd⟩

private theorem split_side [Nontrivial α] (w : BWord α) (g : MulAut (FreeGroup α)) (s : Bool) :
    ∃ p d, (w.side g s ∩ img g p d).Nonempty ∧ (w.side g s \ img g p d).Nonempty := by
  obtain ⟨v, c, he⟩ : ∃ v c, w.side g s = img g v c := by
    cases s with
    | true => exact ⟨ltr w.a * FreeGroup.mk w.mid, w.b, rfl⟩
    | false =>
      refine ⟨1 * ltr w.a, bar w.a, ?_⟩
      simp only [side, img, cyl_back]
      rfl
  obtain ⟨i, j, hij⟩ := exists_pair_ne α
  obtain ⟨d, hd, -⟩ := exists_ne_two hij (bar c) (bar c)
  obtain ⟨e, he', hed⟩ := exists_ne_two hij (bar c) d
  obtain ⟨u, hu⟩ := cyl_nonempty (v * ltr c) d
  obtain ⟨t, ht⟩ := cyl_nonempty (v * ltr c) e
  have hm : ∀ a b h, g h ∈ img g a b ↔ h ∈ cyl a b := by simp [img]
  rw [he]
  refine ⟨v * ltr c, d, ⟨g u, (hm _ _ _).2 (cyl_next_subset hd hu), (hm _ _ _).2 hu⟩,
    g t, (hm _ _ _).2 (cyl_next_subset he' ht), ?_⟩
  exact fun h => hed (ht.2.unique ((hm _ _ _).1 h).2)

private theorem depth_bound [Finite α] [Nontrivial α] (w : BWord α) (x : An α) :
    ∃ N, ∀ v : FreeGroup α, N ≤ v.norm → ∀ c, (v * ltr c).norm = v.norm + 1 →
      ¬w.Has x (cyl v c) := by
  have h : ∀ s, ∃ N, ∀ v : FreeGroup α, N ≤ v.norm → ∀ c, (v * ltr c).norm = v.norm + 1 →
      ¬w.side x.1 s ⊆ cyl v c := by
    intro s
    obtain ⟨p, d, ⟨u, hu, hu'⟩, t, ht, ht'⟩ := w.split_side x.1 s
    obtain ⟨N, hN⟩ := img_pure x.1 p d
    refine ⟨N, fun v hv c hc hsub => ?_⟩
    rcases hN v hv c hc with h1 | h1
    · exact ht' (h1 _ (hsub ht))
    · exact h1 _ (hsub hu) hu'
  obtain ⟨l, hl⟩ := h (!x.2)
  obtain ⟨r, hr⟩ := h x.2
  exact ⟨max l r, fun v hv c hc h1 => h1.elim (hl v (le_of_max_le_left hv) c hc)
    (hr v (le_of_max_le_right hv) c hc)⟩

/-- For two fixed annuli, the annuli separating a side of one from a side of the other
admit a finite colouring such that annuli of one colour are weakly ordered both ways. -/
private theorem finite_colours [Finite α] [Nontrivial α] (w : BWord α) (x z : An α) :
    ∃ (T : Set (Set (Set (FreeGroup α)))) (_ : T.Finite) (f : An α → Set (Set (FreeGroup α))),
      (∀ a, f a ∈ T) ∧ ∀ a b, w.Has x (w.Bm a) → w.Has z (w.Bp a) → f a = f b → w.Le b a := by
  obtain ⟨l, hl⟩ := w.depth_bound x
  obtain ⟨r, hr⟩ := w.depth_bound z
  let N := max l r
  let D := {v : FreeGroup α | v.norm = N}
  have hd : D.Finite := by
    refine ((List.finite_length_eq (α × Bool) N).image FreeGroup.mk).subset fun v hv => ?_
    exact ⟨v.toWord, hv, mk_toWord⟩
  let E := (fun p : FreeGroup α × (α × Bool) => cyl p.1 p.2) '' (D ×ˢ Set.univ)
  have he : E.Finite := (hd.prod (Set.finite_univ (α := α × Bool))).image _
  let f := fun a : An α => {S ∈ E | (w.Bm a ∩ S).Nonempty}
  refine ⟨𝒫 E, he.powerset, f, fun a _ h => h.1, ?_⟩
  intro a b hx hz hab u hub hua
  obtain ⟨v, c, hv, hvc, hu⟩ := cover_depth (w.side_ne_one hub) N
  have hm : cyl v c ∈ f b := ⟨⟨(v, c), ⟨hv, Set.mem_univ _⟩, rfl⟩, u, hub, hu⟩
  rw [← hab] at hm
  have h1 : ¬ w.Bm a ⊆ cyl v c := fun h => hl v (hv ▸ le_max_left l r) c (by omega)
    (hx.imp (fun e => e.trans h) (fun e => e.trans h))
  have h2 : ¬ w.Bp a ⊆ cyl v c := fun h => hr v (hv ▸ le_max_right l r) c (by omega)
    (hz.imp (fun e => e.trans h) (fun e => e.trans h))
  exact w.block a 1 v c hm.2 (Set.not_subset.1 h1) ⟨u, hua, hu⟩ (Set.not_subset.1 h2)

end

end FreeGroup.Ends.BWord

end

/-! ## Projections between axes -/

section

open ProjectionComplex
open scoped ENNReal NNReal

namespace FreeGroup.Ends.BWord

section

variable {α : Type} [DecidableEq α] {w : BWord α}

namespace Chain

/-- `X` has some side in `S`. -/
private def Hits (X : Chain w) (S : Set (FreeGroup α)) : Prop := ∃ j, w.Has (X.A j) S

/-- A change of coordinates between axes. -/
private def Moves (g : MulAut (FreeGroup α)) (X Y : Chain w) (c : ℤ) : Prop :=
  ∀ i, act g (X.A i) = Y.A (i + c)

/-- An axis with a long common stretch with another comes from the same index. -/
private def Separated {I : Type} (A : I → Chain w) (k : ℕ) : Prop :=
  ∀ {x y : I}, x ≠ y → ∀ i j, (A x).Hits (w.Bm ((A y).A i)) →
    (A x).Hits (w.Bp ((A y).A j)) → j ≤ i + k

/-- The first annulus of `Y` of which the back contains some side of `X`. -/
private def Gate (Y X : Chain w) (i : ℤ) : Prop :=
  ∀ j : ℤ, X.Hits (w.Bm (Y.A j)) ↔ i ≤ j

/-- The same axis with the opposite orientation. -/
private def rev (Y : Chain w) : Chain w where
  A i := flip (Y.A (-i))
  nest i := (Y.ll_lt (show -(i + 1) < -i by omega)).flip

private theorem Hits.mono {X : Chain w} {S T : Set (FreeGroup α)} (h : X.Hits S) (hst : S ⊆ T) :
    X.Hits T := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, hj.imp (fun e => e.trans hst) (fun e => e.trans hst)⟩

variable [Finite α]

private theorem side_or (Y : Chain w) (x : An α) (i : ℤ) :
    w.Has x (w.Bm (Y.A (i + 1))) ∨ w.Has x (w.Bp (Y.A (i - 1))) := by
  rcases le_four (w := w) x (Y.A i) with h | h | h | h
  · exact .inl (.inl (Y.bm_sub_of_le h))
  · exact .inr (.inr (Y.bp_sub_of_le (by simpa using h)))
  · refine .inr (.inl fun u hu => ?_)
    by_contra h1
    exact h u hu (by rw [Bp_flip]; exact Y.ll_lt (by omega) u (w.side_ne_one hu) h1)
  · exact .inl (.inr (by simpa using Y.bm_sub_of_le h))

variable [Nontrivial α]

private theorem eventually_behind (Y : Chain w) (x : An α) : ∃ i, w.Has x (w.Bm (Y.A i)) := by
  by_contra hn
  push Not at hn
  have h : ∀ i, w.Has x (w.Bp (Y.A i)) := fun i => by
    simpa using (Y.side_or x (i + 1)).resolve_left (hn _)
  obtain ⟨T, hT, f, hf, hc⟩ := w.finite_colours (Y.A 0) x
  have : Finite T := hT
  let F := fun i : ℕ => (⟨f (Y.A (2 * i)), hf _⟩ : T)
  have hs : ∀ i j : ℕ, i < j → F i ≠ F j := by
    intro i j hij he
    have h1 := hc (Y.A (2 * i)) (Y.A (2 * j)) (.inl (Y.bm_mono (by omega))) (h _)
      (congrArg Subtype.val he)
    exact w.ll_irrefl (Y.A (2 * i + 1)) (ll_le_ll (Y.ll_lt (by omega)) h1 (Y.ll_lt (by omega)))
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite F
  exact (lt_or_gt_of_ne hij).elim (fun t => hs i j t he) (fun t => hs j i t he.symm)

/-- Existence of a gate for two distinct indices. -/
private theorem exists_gate {I : Type} {A : I → Chain w} {k : ℕ} (h : Separated A k)
    {x y : I} (hxy : x ≠ y) : ∃ i, (A y).Gate (A x) i := by
  classical
  obtain ⟨i, hi⟩ := (A y).eventually_behind ((A x).A 0)
  obtain ⟨j, hj⟩ := (A y).rev.eventually_behind ((A x).A 0)
  have hp : (A x).Hits (w.Bp ((A y).A (-j))) := ⟨0, by simpa [rev] using hj⟩
  let b := -j - k
  have hb : ∀ a, (A x).Hits (w.Bm ((A y).A a)) → b ≤ a := by
    intro a ha
    have := h hxy a (-j) ha hp
    omega
  have het : ∃ n : ℕ, (A x).Hits (w.Bm ((A y).A (b + n))) := by
    refine ⟨(i - b).toNat, ?_⟩
    have := hb i ⟨0, hi⟩
    rw [show b + (i - b).toNat = i by omega]
    exact ⟨0, hi⟩
  refine ⟨b + Nat.find het, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · have := hb a ha
    have hm := Nat.find_min' het (m := (a - b).toNat) (by
      rw [show b + (a - b).toNat = a by omega]
      exact ha)
    omega
  · exact (Nat.find_spec het).mono ((A y).bm_mono ha)

private def Meets (w : BWord α) (x : An α) (S : Set (FreeGroup α)) : Prop :=
  (w.Bm x ∩ S).Nonempty ∧ (w.Bp x ∩ S).Nonempty

private def Tests (X : Chain w) (S : Set (FreeGroup α)) : Prop := ∀ i, Meets w (X.A i) S

private def Cuts (Y X Z : Chain w) : Prop :=
  ∃ a b, w.Ll a b ∧ Tests X (w.Bm a) ∧ Tests Z (w.Bp b) ∧
    ∀ S, Tests Y S → Meets w a S

omit [Nontrivial α] in
private theorem exclusive {Y X Z : Chain w} (h : Cuts Y X Z) (h' : Cuts X Y Z) : False := by
  obtain ⟨a, b, hab, hx, hz, ha⟩ := h
  obtain ⟨c, d, hcd, hy, hz', hc⟩ := h'
  obtain ⟨hac, hac'⟩ := ha _ hy
  obtain ⟨hca, hca'⟩ := hc _ hx
  have hb : w.Bp b ⊆ w.Bm d := by
    intro u hu
    refine hcd u (w.side_ne_one hu) fun h1 => ?_
    exact w.noCross a c hac (Set.inter_comm _ _ ▸ hca') hac' ⟨u, hab.bp hu, h1⟩
  obtain ⟨h1, h2⟩ := hz 0
  obtain ⟨h3, h4⟩ := hz' 0
  exact w.noCross (Z.A 0) d (h1.mono (Set.inter_subset_inter_right _ hb)) h3
    (h2.mono (Set.inter_subset_inter_right _ hb)) h4

omit [Finite α] [Nontrivial α] in
private theorem tests_back {Y X : Chain w} {i j : ℤ} (hij : i < j)
    (h : ¬X.Hits (w.Bp (Y.A i))) : Tests X (w.Bm (Y.A j)) := by
  intro r
  have hn : ¬w.Has (X.A r) (w.Bp (Y.A i)) := fun h1 => h ⟨r, h1⟩
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.1 (not_or.1 hn).1
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.1 (not_or.1 hn).2
  exact ⟨⟨a, ha, Y.ll_lt hij a (w.side_ne_one ha) ha'⟩,
    b, hb, Y.ll_lt hij b (w.side_ne_one hb) hb'⟩

omit [Finite α] [Nontrivial α] in
private theorem tests_front {Y X : Chain w} {i j : ℤ} (hij : i < j)
    (h : ¬X.Hits (w.Bm (Y.A j))) : Tests X (w.Bp (Y.A i)) := by
  intro r
  have hn : ¬w.Has (X.A r) (w.Bm (Y.A j)) := fun h1 => h ⟨r, h1⟩
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.1 (not_or.1 hn).1
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.1 (not_or.1 hn).2
  exact ⟨⟨a, ha, by_contra fun h1 => ha' (Y.ll_lt hij a (w.side_ne_one ha) h1)⟩,
    b, hb, by_contra fun h1 => hb' (Y.ll_lt hij b (w.side_ne_one hb) h1)⟩

section

variable {I : Type} {A : I → Chain w} {k : ℕ} {p : I → I → ℤ}

omit [Finite α] [Nontrivial α] in
private theorem cuts_of_far (h : Separated A k) (hp : ∀ y x, x ≠ y → (A y).Gate (A x) (p y x))
    {y x z : I} (hx : x ≠ y) (hz : z ≠ y) (he : 2 * k + 20 < (p y x - p y z).natAbs) :
    Cuts (A y) (A x) (A z) := by
  have key : ∀ u v, u ≠ y → v ≠ y → p y u + k + 4 < p y v →
      ∃ i j, i < j ∧ Tests (A u) (w.Bm ((A y).A i)) ∧ Tests (A v) (w.Bp ((A y).A j)) := by
    intro u v hu hv hlt
    refine ⟨p y u + k + 2, p y v - 2, by omega, tests_back (i := p y u + k + 1) (by omega) ?_,
      tests_front (j := p y v - 1) (by omega) ?_⟩
    · intro hh
      have := h hu _ _ ((hp y u hu _).2 le_rfl) hh
      omega
    · intro hh
      have := (hp y v hv _).1 hh
      omega
  by_cases ho : p y x + k + 4 < p y z
  · obtain ⟨i, j, hij, hi, hj⟩ := key x z hx hz ho
    exact ⟨_, _, (A y).ll_lt hij, hi, hj, fun _ ht => ht i⟩
  · obtain ⟨i, j, hij, hi, hj⟩ := key z x hz hx (by omega)
    refine ⟨_, _, ((A y).ll_lt hij).flip, by rwa [Bm_flip], by rwa [Bp_flip], fun _ ht => ?_⟩
    simpa only [Meets, Bm_flip, Bp_flip] using (ht j).symm

private theorem finite_forward (h : Separated A k) (hp : ∀ y x, x ≠ y → (A y).Gate (A x) (p y x))
    (x z : I) : {y | y ≠ x ∧ y ≠ z ∧ p y x + 2 * k + 20 < p y z}.Finite := by
  let S := {y | y ≠ x ∧ y ≠ z ∧ p y x + 2 * k + 20 < p y z}
  let l := fun y => p y x + k + 3
  let r := fun y => p y x + 2 * k + 10
  obtain ⟨T, hT, f, hf, hc⟩ := w.finite_colours ((A x).A 0) ((A z).A 0)
  let F := fun y => (f ((A y).A (l y)), f ((A y).A (r y)))
  have mid : ∀ y ∈ S, ∀ i, l y ≤ i → i ≤ r y →
      w.Has ((A x).A 0) (w.Bm ((A y).A i)) ∧ w.Has ((A z).A 0) (w.Bp ((A y).A i)) := by
    rintro y ⟨hx, hz, hg⟩ i hl hr
    dsimp only [l, r] at hl hr
    constructor
    · rcases (A y).side_or ((A x).A 0) (i - 1) with h1 | h1
      · simpa using h1
      have := h hx.symm _ _ ((hp y x hx.symm _).2 le_rfl) ⟨0, h1⟩
      omega
    · rcases (A y).side_or ((A z).A 0) (i + 1) with h1 | h1
      · have := (hp y z hz.symm _).1 ⟨0, h1⟩
        omega
      simpa using h1
  have hlr : ∀ y, l y + k + 2 < r y := by intro y; dsimp [l, r]; omega
  have hinj : Set.InjOn F S := by
    intro y hy b hb he
    by_contra hne
    obtain ⟨h1, h2⟩ := mid b hb (l b) le_rfl (by have := hlr b; omega)
    obtain ⟨h3, h4⟩ := mid y hy (r y) (by have := hlr y; omega) le_rfl
    have hm := hc _ ((A y).A (l y)) h1 h2 (congrArg Prod.fst he.symm)
    have ht := hc _ ((A b).A (r b)) h3 h4 (congrArg Prod.snd he)
    have hm' : (A y).Hits (w.Bm ((A b).A (l b + 1))) :=
      ⟨l y, .inl ((A b).bm_sub_of_le hm)⟩
    have ht' : (A y).Hits (w.Bp ((A b).A (r b - 1))) :=
      ⟨r y, .inr ((A b).bp_sub_of_le (by simpa using ht))⟩
    have := h hne _ _ hm' ht'
    have := hlr b
    omega
  have hm : Set.MapsTo F S (T ×ˢ T) := fun _ _ => ⟨hf _, hf _⟩
  exact Set.Finite.of_injOn hm hinj (hT.prod hT)

end

/-- A separated family of axes with an equivariant family of subgroups acting by long shifts. -/
private structure Spins {I : Type} [MulAction (MulAut (FreeGroup α)) I] (A : I → Chain w) (k : ℕ)
    (M : I → Subgroup (MulAut (FreeGroup α))) : Prop where
  sep : Separated A k
  moves : ∀ g : MulAut (FreeGroup α), ∀ y, ∃ c, Moves g (A y) (A (g • y)) c
  stab : ∀ y, ∀ g ∈ M y, g • y = y
  conj : ∀ (g : MulAut (FreeGroup α)) y, ∀ h ∈ M y, g * h * g⁻¹ ∈ M (g • y)
  shift : ∀ y, ∀ g ∈ M y, g ≠ 1 → ∃ c, Moves g (A y) (A y) c ∧ 120 * (2 * k + 20) ≤ c.natAbs

variable {I : Type} [MulAction (MulAut (FreeGroup α)) I] {A : I → Chain w}
  {k : ℕ} {M : I → Subgroup (MulAut (FreeGroup α))}

omit [Finite α] [Nontrivial α] in
private theorem has_act (g : MulAut (FreeGroup α)) (x y : An α) :
    w.Has (act g x) (w.Bm (act g y)) ↔ w.Has x (w.Bm y) := by
  have hi : ∀ S T : Set (FreeGroup α), S ⊆ T ↔ ∀ h, g h ∈ S → g h ∈ T := by
    intro S T
    refine ⟨fun h _ => @h _, fun h u hu => ?_⟩
    obtain ⟨v, rfl⟩ := g.surjective u
    exact h v hu
  unfold Has
  rw [hi, hi (w.Bp (act g x))]
  simp only [mem_Bm_act, mem_Bp_act, Set.subset_def]

omit [Finite α] [Nontrivial α] in
private theorem gate_move {X Y U V : Chain w} {c e i j : ℤ} {g : MulAut (FreeGroup α)}
    (hY : Moves g Y V c) (hX : Moves g X U e) (h : Y.Gate X i) (h' : V.Gate U j) :
    j = i + c := by
  have hm : ∀ t, U.Hits (w.Bm (V.A (t + c))) ↔ X.Hits (w.Bm (Y.A t)) := by
    intro t
    rw [← hY]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨s - e, (has_act g _ _).1 ?_⟩
      rwa [hX, sub_add_cancel]
    · rintro ⟨s, hs⟩
      exact ⟨s + e, by rw [← hX]; exact (has_act g _ _).2 hs⟩
  have h1 := (h' _).1 ((hm i).2 ((h _).2 le_rfl))
  have h2 := (h _).1 ((hm (j - c)).1 ((h' _).2 (by omega)))
  omega

/-- A spinning family on annulus axes satisfies the coarse projection axioms. -/
private theorem Spins.projections (h : Spins A k M) :
    ∃ (t : ℝ≥0) (d : I → I → I → ℝ≥0∞), 0 < t ∧ ProjectionAxioms d t ∧
      (∀ (g : MulAut (FreeGroup α)) y x z, x ≠ y → z ≠ y → d (g • y) (g • x) (g • z) = d y x z) ∧
      ∀ y, ∀ g ∈ M y, g ≠ 1 → ∀ x, x ≠ y → 120 * (t : ℝ≥0∞) ≤ d y x (g • x) := by
  classical
  have hex : ∀ y x, ∃ i, x ≠ y → (A y).Gate (A x) i := by
    intro y x
    by_cases he : x = y
    · exact ⟨0, fun hn => absurd he hn⟩
    obtain ⟨i, hi⟩ := exists_gate h.sep he
    exact ⟨i, fun _ => hi⟩
  choose p hp using hex
  let t := 2 * k + 20
  let d : I → I → I → ℝ≥0∞ := fun y x z => (p y x - p y z).natAbs
  have hin : ∀ (g : MulAut (FreeGroup α)) (x y : I), x ≠ y → g • x ≠ g • y :=
    fun g _ _ h1 he => h1 (MulAction.injective g he)
  refine ⟨t, d, by exact_mod_cast (by omega : 0 < t), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro y x _
    simp [d]
  · intro y x z hx hz hne hg
    dsimp [d] at hg
    have h1 : t < (p y x - p y z).natAbs := by exact_mod_cast hg
    dsimp [d]
    suffices h2 : (p x y - p x z).natAbs ≤ t by exact_mod_cast h2
    by_contra! h2
    exact exclusive (cuts_of_far h.sep hp hx hz h1) (cuts_of_far h.sep hp hx.symm hne.symm h2)
  · intro x z
    refine ((finite_forward h.sep hp x z).union (finite_forward h.sep hp z x)).subset ?_
    rintro y ⟨hyx, hyz, hg⟩
    dsimp [d] at hg
    have h1 : t < (p y x - p y z).natAbs := by exact_mod_cast hg
    by_cases he : p y x ≤ p y z
    · exact .inl ⟨hyx, hyz, by omega⟩
    · exact .inr ⟨hyz, hyx, by omega⟩
  · intro y x z _ _
    exact congrArg (Nat.cast : ℕ → ℝ≥0∞)
      (by omega : (p y x - p y z).natAbs = (p y z - p y x).natAbs)
  · intro y x z v _ _ _
    have ht : (p y x - p y v).natAbs ≤ (p y x - p y z).natAbs + (p y z - p y v).natAbs := by
      omega
    dsimp [d]
    exact_mod_cast ht
  · intro g y x z hx hz
    obtain ⟨c, hc⟩ := h.moves g y
    obtain ⟨e, he⟩ := h.moves g x
    obtain ⟨b, hb⟩ := h.moves g z
    dsimp [d]
    rw [gate_move hc he (hp _ _ hx) (hp _ _ (hin g _ _ hx)),
      gate_move hc hb (hp _ _ hz) (hp _ _ (hin g _ _ hz)), add_sub_add_right_eq_sub]
  · intro y g hg hg1 x hx
    obtain ⟨c, hc, hlt⟩ := h.shift y g hg hg1
    obtain ⟨e, he⟩ := h.moves g x
    have hn : g • x ≠ y := by simpa [h.stab y g hg] using hin g _ _ hx
    dsimp [d]
    rw [gate_move hc he (hp _ _ hx) (hp _ _ hn), show p y x - (p y x + c) = -c by omega,
      Int.natAbs_neg]
    exact_mod_cast hlt

/-- A vertex stabilizer in the subgroup generated by the spins is just its own spin group. -/
private theorem Spins.stabilizer (h : Spins A k M) (u : I) :
    ∀ g ∈ ⨆ y, M y, g • u = u → g ∈ M u := by
  obtain ⟨t, d, ht, hd, hinv, hs⟩ := h.projections
  obtain ⟨D, hD, hb, he, -⟩ := exists_strongProjectionDistances_of_projectionAxioms.{0, 0, 0}
    (fun _ => ℝ) t d hd
  let R : ℝ≥0∞ := 111 * (t : ℝ≥0∞)
  have hR : 10 * (11 * (t : ℝ≥0∞)) < R := by
    unfold R
    rw [← mul_assoc]
    norm_num
    exact ENNReal.mul_lt_mul_left (by exact_mod_cast ht.ne') ENNReal.coe_ne_top (by norm_num)
  refine Spin.Setup.stabilizer (d := D) (R := R) ⟨hD, by finiteness, ?_, h.stab, h.conj, ?_, hR⟩ u
  · intro g
    exact he (MulAction.toPerm g) (hinv g)
  · intro y g hg hg1 x hx
    have hxy : g • x ≠ y := fun h' => hx (MulAction.injective g (h'.trans (h.stab y g hg).symm))
    apply ENNReal.le_of_add_le_add_right (show 2 * (t : ℝ≥0∞) ≠ ⊤ by finiteness)
    refine le_trans ?_ (tsub_le_iff_right.mp (hb y x (g • x) hx hxy).1)
    refine le_trans ?_ (hs y g hg hg1 x hx)
    unfold R
    rw [← add_mul]
    exact mul_le_mul_left (by norm_num : (111 : ℝ≥0∞) + 2 ≤ 120) _

end Chain

end

end FreeGroup.Ends.BWord

end

/-! ## Tracking through blocks -/

section

namespace FreeGroup.Ends.BWord

section

variable {α : Type} [DecidableEq α] {w : BWord α} {C K : ℕ}

/-- An upper bound on the length of a run of translates even with weak endpoint inequalities. -/
private def Slot (w : BWord α) (C : ℕ) (a b : An α) : Prop :=
  ∃ a' b', w.Ll a' a ∧ w.Ll b b' ∧ w.Fits C a' b'

/-- A slot in reverse order. -/
private theorem Slot.flip {a b : An α} (h : w.Slot C a b) : w.Slot C (flip b) (flip a) := by
  obtain ⟨a', b', ha, hb, hf⟩ := h
  exact ⟨_, _, hb.flip, ha.flip, w.fits_flip hf⟩

/-- Transporting a slot by an automorphism. -/
private theorem Slot.move {a b : An α} (h : w.Slot C a b) (g : MulAut (FreeGroup α)) :
    w.Slot C (act g a) (act g b) := by
  obtain ⟨a', b', ha, hb, hf⟩ := h
  exact ⟨_, _, (w.ll_act g).2 ha, (w.ll_act g).2 hb, w.fits_act g hf⟩

/-- Induction starting from an arbitrary integer. -/
private theorem from_le {a b : ℤ} {p : ℤ → Prop} (h : a ≤ b) (ha : p a)
    (hs : ∀ i, a ≤ i → i < b → p i → p (i + 1)) : p b := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact hs _ (by omega) (by omega) (ih (by omega) fun i h1 h2 => hs i h1 (by omega))

/-- `major C` bounds how many steps of one line correspond to a step of another. -/
private def major (C : ℕ) : ℕ := 2 * C + 10

/-- Width of the windows used to compare periods. -/
private def width (C : ℕ) : ℕ := 2 * major C + 4

/-- End margin used to recognise a block by its period. -/
private def margin (C K : ℕ) : ℕ := major C * (width C + 4) + K + 10

/-- Lower bound on the length of every block. -/
private def sizeBound (C K : ℕ) : ℕ := 10 * (major C + 1) * (margin C K + 1)

/-- A fine chain marked at block boundaries. Within each block consecutive annuli differ by
translation by a fixed element. At a boundary the chain may change coordinates. -/
private structure Grid (w : BWord α) (C K : ℕ) where
  axis : Chain w
  lo : ℤ → ℤ
  h : ℤ → FreeGroup α
  long : ∀ b, lo b + sizeBound C K ≤ lo (b + 1)
  step : ∀ b i, lo b ≤ i → i + 1 < lo (b + 1) → axis.A (i + 1) = tr (h b) (axis.A i)
  slot : ∀ i, w.Slot C (axis.A i) (axis.A (i + 1))
  distinct : ∀ b, h b ≠ h (b + 1)
  root : ∀ b, ∃ χ : FreeGroup α →* Multiplicative ℤ, χ (h b) = Multiplicative.ofAdd 1

namespace Grid

variable (X : Grid w C K)

/-- The period counting estimate at a block start. -/
private def Counted : Prop := ∀ b (x : An α) (T : Finset (FreeGroup α)), (∀ g ∈ T,
    w.Ll (X.axis.A (X.lo b)) (tr g x) ∧
    w.Ll (tr g x) (tr (X.h b ^ width C) (X.axis.A (X.lo b)))) → T.card ≤ K

/-- One integer index per block. -/
private def coarse : Chain w where
  A i := X.axis.A (X.lo i)
  nest i := X.axis.ll_lt (by
    have := X.long i
    have : 0 < sizeBound C K := by unfold sizeBound; positivity
    omega)

private theorem sizes : 2 * C + 10 ≤ major C ∧ major C < margin C K ∧
    2 * (margin C K + 1) * major C + 2 * margin C K + 10 ≤ sizeBound C K := by
  have hm : 2 * C + 10 ≤ major C := le_rfl
  have hl : major C < margin C K := by unfold margin; nlinarith
  refine ⟨hm, hl, ?_⟩
  unfold sizeBound
  nlinarith

private theorem lo_lt (b : ℤ) : X.lo b < X.lo (b + 1) := by
  have := X.long b
  have : 0 < sizeBound C K := by unfold sizeBound; positivity
  omega

private theorem lo_gap {a b : ℤ} (h : a ≤ b) : X.lo a + (b - a) ≤ X.lo b := by
  refine from_le (p := fun t => X.lo a + (t - a) ≤ X.lo t) h (by omega) ?_
  intro i _ _ hi
  have := X.lo_lt i
  omega

private theorem mono : StrictMono X.lo := by
  intro a b h
  have := X.lo_gap h.le
  omega

/-- The block containing a given fine index. -/
private theorem locate (i : ℤ) : ∃ b, X.lo b ≤ i ∧ i < X.lo (b + 1) := by
  have hex : ∃ b, X.lo b ≤ i := by
    refine ⟨min (i - X.lo 0) 0, ?_⟩
    have := X.lo_gap (min_le_right (i - X.lo 0) 0)
    omega
  have hbd : ∃ a, ∀ b, X.lo b ≤ i → b ≤ a := by
    refine ⟨max (i - X.lo 0) 0, fun b hb => ?_⟩
    by_cases h : 0 ≤ b
    · have := X.lo_gap h
      omega
    omega
  obtain ⟨b, hb, hb'⟩ := Int.exists_greatest_of_bdd (P := fun b => X.lo b ≤ i) hbd hex
  exact ⟨b, hb, lt_of_not_ge fun hh => by have := hb' (b + 1) hh; omega⟩

private theorem shift {b i : ℤ} (s : ℕ) (h1 : X.lo b ≤ i) (h2 : i + s < X.lo (b + 1)) :
    X.axis.A (i + s) = tr (X.h b ^ s) (X.axis.A i) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_succ, ← add_assoc, X.step b _ (by omega) (by omega), ih (by omega),
      tr_tr, pow_succ']

private theorem few {a a' : An α} (hs : w.Slot C a a') {i j : ℤ}
    (h1 : w.Le a (X.axis.A i)) (h2 : w.Le (X.axis.A j) a') : j - i ≤ 2 * (C : ℤ) + 4 := by
  obtain ⟨u, v, hu, hv, hf⟩ := hs
  by_contra h
  have no : ∀ b s, i < s → s + C < j → X.lo b ≤ s → s + C < X.lo (b + 1) → False := by
    intro b s hsi hsj hsl hsr
    have hA : ∀ m : ℕ, m < C + 1 → X.axis.A (s + m) = tr (X.h b ^ m) (X.axis.A s) :=
      fun m hm => X.shift m hsl (by omega)
    have ht := hf (X.axis.A s) (C + 1) (fun m => X.h b ^ m) (by
      intro m hm
      rw [← hA m hm]
      exact ⟨ll_le_ll hu h1 (X.axis.ll_lt (by omega)), ll_le_ll (X.axis.ll_lt (by omega)) h2 hv⟩)
      (by
        intro m n hmn hn
        rw [← hA m (by omega), ← hA n hn]
        exact X.axis.ll_lt (by omega))
    omega
  obtain ⟨b, hb, hb'⟩ := X.locate (i + 1)
  by_cases hh : i + 1 + C < X.lo (b + 1)
  · exact no b (i + 1) (by omega) (by omega) hb hh
  have := X.long (b + 1)
  obtain ⟨h3, h4, h5⟩ := sizes (C := C) (K := K)
  exact no (b + 1) (X.lo (b + 1)) (by omega) (by omega) le_rfl (by omega)

/-- A monotone matching across the interval `[l,r]`. -/
private structure Track (Y : Grid w C K) (l r : ℤ) where
  f : ℤ → ℤ
  left : ∀ i, l ≤ i → i ≤ r → w.Le (X.axis.A (f i)) (Y.axis.A i)
  right : ∀ i, l ≤ i → i ≤ r → w.Le (Y.axis.A i) (X.axis.A (f i + 1))
  mono : ∀ i j, l ≤ i → i ≤ j → j ≤ r → f i ≤ f j

namespace Track

variable {X Y : Grid w C K} {l r : ℤ} (t : X.Track Y l r)

/-- Upper distortion of the matching. -/
private theorem upper {i j : ℤ} (hi : l ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    t.f j - t.f i ≤ (j - i) * major C := by
  refine from_le (p := fun a => t.f a - t.f i ≤ (a - i) * major C) hij (by simp) ?_
  intro a ha ha' ih
  have hs := X.few (Y.slot a) (t.right a (by omega) (by omega))
    (t.left (a + 1) (by omega) (by omega))
  rw [show a + 1 - i = a - i + 1 by omega, add_mul, one_mul]
  have : (major C : ℤ) = 2 * C + 10 := by simp [major]
  omega

/-- The matching cannot collapse a long interval to a point. -/
private theorem fiber {i j : ℤ} (hi : l ≤ i) (hij : i ≤ j) (hj : j ≤ r) (he : t.f i = t.f j) :
    j - i < major C := by
  have hr := t.right j (by omega) hj
  rw [← he] at hr
  have := Y.few (X.slot (t.f i)) (t.left i hi (by omega)) hr
  unfold major
  omega

/-- Lower distortion of the matching. -/
private theorem lower {i j : ℤ} (hi : l ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    j - i < (t.f j - t.f i + 1) * major C := by
  have hd : 0 < (major C : ℤ) := by unfold major; omega
  have key : ∀ n : ℕ, i + n * (major C : ℤ) ≤ j →
      t.f i + n ≤ t.f (i + n * (major C : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      intro hn
      have hm : 0 ≤ (n : ℤ) * (major C : ℤ) := by positivity
      have h1 := ih (by omega)
      have h2 := t.mono (i + n * (major C : ℤ)) (i + n * (major C : ℤ) + major C)
        (by omega) (by omega) (by omega)
      have h3 := t.fiber (i := i + (n : ℤ) * major C) (j := i + (n : ℤ) * major C + major C)
        (by omega) (by omega) (by omega)
      omega
  have hm := t.mono i j hi hij hj
  by_contra h
  let n := (t.f j - t.f i + 1).toNat
  have he : (n : ℤ) = t.f j - t.f i + 1 := by omega
  have hk : i + n * (major C : ℤ) ≤ j := by rw [he]; omega
  have hx : 0 ≤ (n : ℤ) * major C := by positivity
  have h1 := key n hk
  have h2 := t.mono (i + n * (major C : ℤ)) j (by omega) hk hj
  omega

end Track

variable [Finite α] [Nontrivial α]

/-- A chain passing through a segment can be tracked monotonically throughout it. -/
private theorem track (Y : Grid w C K) (l r p q : ℤ)
    (h1 : w.Bm (X.axis.A p) ⊆ w.Bm (Y.axis.A l))
    (h2 : w.Bp (X.axis.A q) ⊆ w.Bp (Y.axis.A r)) : Nonempty (X.Track Y l r) := by
  classical
  let P := fun i j => w.Le (X.axis.A j) (Y.axis.A i)
  have hmax : ∀ i, ∃ t, l ≤ i → i ≤ r → P i t ∧ ∀ j, P i j → j ≤ t := by
    intro i
    by_cases hi : l ≤ i ∧ i ≤ r
    · have hh : ∃ b, ∀ j, P i j → j ≤ b := by
        refine ⟨q + 1, fun j hj => ?_⟩
        by_contra h
        obtain ⟨u, hu, h3, h4⟩ := w.gap_nonempty (X.axis.A (q + 1))
        have hm := X.axis.ll_lt (show q + 1 < j by omega) u hu h3
        have hp : u ∈ w.Bp (X.axis.A q) := by_contra fun h5 => h4 (X.axis.nest q u hu h5)
        exact hj u hm (Y.axis.bp_anti hi.2 (h2 hp))
      obtain ⟨t, ht⟩ := Int.exists_greatest_of_bdd (P := P i) hh
        ⟨p, fun _ hu hu' => w.Bm_Bp_disjoint (Y.axis.bm_mono hi.1 (h1 hu)) hu'⟩
      exact ⟨t, fun _ _ => ht⟩
    · exact ⟨0, fun a b => (hi ⟨a, b⟩).elim⟩
  choose f hf using hmax
  refine ⟨f, fun i hi hi' => (hf i hi hi').1, ?_, ?_⟩
  · intro i hi hi'
    rcases le_four (w := w) (X.axis.A (f i + 1)) (Y.axis.A i) with h | h | h | h
    · have := (hf i hi hi').2 _ h
      omega
    · exact h
    · obtain ⟨u, hu⟩ := w.Bm_nonempty (X.axis.A (min p (f i + 1)))
      exact (h u (X.axis.bm_mono (min_le_right _ _) hu) (by
        rw [Bp_flip]; exact Y.axis.bm_mono hi (h1 (X.axis.bm_mono (min_le_left _ _) hu)))).elim
    · obtain ⟨u, hu⟩ := w.Bp_nonempty (X.axis.A (max q (f i + 1)))
      exact (h u (by rw [Bm_flip]; exact X.axis.bp_anti (le_max_right _ _) hu)
        (Y.axis.bp_anti hi' (h2 (X.axis.bp_anti (le_max_left _ _) hu)))).elim
  · intro i j hi hij hj
    exact (hf j (hi.trans hij) hj).2 _ (((hf i hi (hij.trans hj)).1 : w.Le _ _).mono subset_rfl
      (Y.axis.bp_anti hij))

end Grid

end

end FreeGroup.Ends.BWord

end

/-! ## Period and length recognition -/

section

namespace FreeGroup.Ends.BWord.Grid

section

variable {α : Type} [DecidableEq α] {w : BWord α} {C K : ℕ}
  {X Y : Grid w C K} {l r : ℤ}

/-- The indicated fine index lies within the block. -/
private def Within (X : Grid w C K) (b i : ℤ) : Prop := X.lo b ≤ i ∧ i < X.lo (b + 1)

/-- The part of a block remaining after removing a margin on both sides. -/
private def Core (X : Grid w C K) (b i : ℤ) : Prop :=
  X.lo b + margin C K ≤ i ∧ i + margin C K < X.lo (b + 1)

/-- The whole block occurs in the tracked interval. -/
private def Full (Y : Grid w C K) (l r a : ℤ) : Prop := l ≤ Y.lo a ∧ Y.lo (a + 1) ≤ r

namespace Track

variable (t : X.Track Y l r)

private theorem label (hc : X.Counted) {a b s : ℤ} (ha : Y.Full l r a)
    (hs : Y.lo a ≤ s) (hs' : s + K + 2 < Y.lo (a + 1))
    (hb : X.lo b < t.f s) (hb' : t.f (s + K) + width C < X.lo (b + 1)) :
    X.h b = Y.h a := by
  obtain ⟨hl, hr⟩ := ha
  let F := fun n : ℕ => (t.f (s + n) - 1 - X.lo b).toNat
  let L := (X.lo (b + 1) - X.lo b - 1).toNat
  have hF : ∀ n : ℕ, n ≤ K → X.lo b + F n = t.f (s + n) - 1 := by
    intro n hn
    have := t.mono s (s + n) (by omega) (by omega) (by omega)
    unfold F
    omega
  refine equal_periods (w := w) X.axis.A (X.lo b) (X.h b) L (width C) K
    (fun n hn => X.shift n le_rfl (by have := X.lo_lt b; omega)) (hc b)
    (Y.axis.A (s + 1)) (Y.h a) K F ?_ ?_ (by omega) ?_ (Y.root a) (X.root b)
  · intro n hn
    have := t.mono (s + n) (s + K) (by omega) (by omega) (by omega)
    have := hF n hn
    omega
  · intro n hn
    have he := hF n hn
    rw [← Y.shift n (b := a) (i := s + 1) (by omega) (by omega)]
    constructor
    · exact ll_le_ll (X.axis.ll_lt (show X.lo b + F n < t.f (s + n) by omega))
        (t.left (s + n) (by omega) (by omega)) (Y.axis.ll_lt (by omega))
    · have hu := t.upper (i := s + n) (j := s + n + 2) (by omega) (by omega) (by omega)
      rw [show s + n + 2 - (s + n) = 2 by omega] at hu
      exact ll_le_ll (Y.axis.ll_lt (show s + 1 + n < s + n + 2 by omega))
        (t.right (s + n + 2) (by omega) (by omega)) (X.axis.ll_lt (by unfold width; omega))
  · intro i j hij hj
    have := hF i (hij.trans hj)
    have := hF j hj
    have := t.mono (s + i) (s + j) (by omega) (by omega) (by omega)
    omega

/-- Each point in a block core is matched to a block with the same period. -/
private theorem core_label (hc : X.Counted) {a b i : ℤ} (ha : Y.Full l r a)
    (hi : Y.Core a i) (hb : X.Within b (t.f i)) : X.h b = Y.h a := by
  obtain ⟨hil, hir⟩ := hi
  obtain ⟨hbl, hbr⟩ := hb
  have hl := ha.1
  have hr := ha.2
  let m : ℤ := margin C K
  let d : ℤ := major C
  let W : ℤ := width C
  have hd : 10 ≤ d := by unfold d major; omega
  have hw : W = 2 * d + 4 := by unfold W width d; omega
  have hm : m = d * (W + 4) + K + 10 := by simp [m, d, W, margin]
  have hk : d + K + 3 ≤ m := by nlinarith
  have hlen : 2 * (m + 1) * d + 2 * m + 10 ≤ X.lo (b + 1) - X.lo b := by
    have h1 := (sizes (C := C) (K := K)).2.2
    have h2 : 2 * (m + 1) * d + 2 * m + 10 ≤ (sizeBound C K : ℤ) := by
      unfold m d; exact_mod_cast h1
    have := X.long b
    omega
  by_cases hmid : X.lo b + m * d < t.f i
  · have ht := t.upper (i := i - m) (j := i) (by omega) (by omega) (by omega)
    rw [show i - (i - m) = m by omega] at ht
    change _ ≤ m * d at ht
    have hu := t.lower (i := i - m + K) (j := i) (by omega) (by omega) (by omega)
    refine t.label hc ha (s := i - m) (by omega) (by omega) (by omega) ?_
    have h : t.f (i - m + K) + W ≤ t.f i := by
      by_contra! h
      have hh := Int.mul_le_mul_of_nonneg_right (show t.f i - t.f (i - m + K) + 1 ≤ W by omega)
        (show 0 ≤ d by omega)
      change i - (i - m + K) < _ * d at hu
      nlinarith
    omega
  · have ht := t.upper (i := i) (j := i + d + K) (by omega) (by omega) (by omega)
    refine t.label hc ha (s := i + d) (by omega) (by omega) ?_ ?_
    · have hne := t.fiber (i := i) (j := i + d) (by omega) (by omega) (by omega)
      have := t.mono i (i + d) (by omega) (by omega) (by omega)
      omega
    · have hh := Int.mul_le_mul_of_nonneg_right (show i + d + K - i ≤ m by omega)
        (show 0 ≤ d by omega)
      change _ ≤ _ * d at ht
      nlinarith

end Track

/-- First index in the core. -/
private def first (X : Grid w C K) (a : ℤ) := X.lo a + margin C K

/-- Last index in the core. -/
private def last (X : Grid w C K) (a : ℤ) := X.lo (a + 1) - margin C K - 1

private theorem first_last (X : Grid w C K) (a : ℤ) : X.first a ≤ X.last a := by
  have := X.long a
  have := (sizes (C := C) (K := K)).2.2
  unfold first last
  omega

/-- Fine length of a block, including the last step. -/
private def span (X : Grid w C K) (a : ℤ) := X.lo (a + 1) - X.lo a

/-- Coarse comparison of lengths. -/
private def comparable (C K : ℕ) (u v : ℤ) : Prop :=
  u ≤ (v + 2 * margin C K + 2) * major C + 2 * margin C K + 2 ∧
  v ≤ (u + 2 * margin C K + 2) * major C + 2 * margin C K + 2

namespace Track

variable (t : X.Track Y l r)

/-- A short interval cannot cross an entire block. -/
private theorem short {i j b : ℤ} (hi : l ≤ i) (hj : j ≤ r) (hij : i ≤ j)
    (hs : j - i ≤ 2 * margin C K + 1) (hb : X.Within b (t.f i)) :
    X.Within b (t.f j) ∨ X.Within (b + 1) (t.f j) := by
  have hu := t.upper hi hij hj
  have hm := t.mono i j hi hij hj
  have hl := X.long (b + 1)
  have h1 : (2 * ((margin C K : ℤ) + 1)) * major C + 2 * margin C K + 10 ≤ (sizeBound C K : ℤ) := by
    exact_mod_cast (sizes (C := C) (K := K)).2.2
  have h2 := Int.mul_le_mul_of_nonneg_right (show j - i ≤ 2 * ((margin C K : ℤ) + 1) by omega)
    (show 0 ≤ (major C : ℤ) by omega)
  unfold Within at *
  omega

/-- The target block of every core point is the same. -/
private theorem core_block (hc : X.Counted) {a b : ℤ} (ha : Y.Full l r a)
    (hb : X.Within b (t.f (Y.first a))) {i : ℤ} (hi : Y.Core a i) : X.Within b (t.f i) := by
  have hi1 : Y.first a ≤ i := hi.1
  obtain ⟨hl, hr⟩ := ha
  obtain ⟨hi2, hi3⟩ := hi
  have h0 : Y.lo a + margin C K = Y.first a := rfl
  refine from_le (p := fun j => X.Within b (t.f j)) hi1 hb ?_
  intro j hj hj' h
  rcases t.short (i := j) (j := j + 1) (by omega) (by omega) (by omega) (by omega) h with h1 | h1
  · exact h1
  · have e1 := t.core_label hc (a := a) ⟨hl, hr⟩ (by unfold Core; omega) h
    have e2 := t.core_label hc (a := a) ⟨hl, hr⟩ (by unfold Core; omega) h1
    exact (X.distinct b (e1.trans e2.symm)).elim

/-- Consecutive cores are matched to consecutive blocks. -/
private theorem next_block (hc : X.Counted) {a b : ℤ} (ha : Y.Full l r a) (ha' : Y.Full l r (a + 1))
    (hb : X.Within b (t.f (Y.first a))) : X.Within (b + 1) (t.f (Y.first (a + 1))) := by
  have h0 := Y.first_last a
  have h1 := Y.first_last (a + 1)
  have h2 : Y.Core a (Y.last a) := by unfold Core; unfold first last at *; omega
  have h3 : Y.Core (a + 1) (Y.first (a + 1)) := by unfold Core; unfold first last at *; omega
  have hl := ha.1
  have hr := ha'.2
  have hd : Y.first (a + 1) - Y.last a = 2 * margin C K + 1 := by unfold first last; omega
  have ht := t.core_block hc ha hb h2
  rcases t.short (i := Y.last a) (j := Y.first (a + 1)) (by unfold first last at *; omega)
    (by unfold first last at *; omega) (by omega) hd.le ht with h | h
  · have e1 := t.core_label hc ha h2 ht
    have e2 := t.core_label hc ha' h3 h
    exact (Y.distinct a (e1.symm.trans e2)).elim
  · exact h

/-- Blocks throughout a covered segment match in order. -/
private theorem blocks (hc : X.Counted) {u v : ℤ} (hl : l ≤ Y.lo u) (hr : Y.lo v ≤ r) :
    ∃ d, ∀ a, u ≤ a → a < v → X.Within (a + d) (t.f (Y.first a)) := by
  obtain ⟨b, hb⟩ := X.locate (t.f (Y.first u))
  refine ⟨b - u, fun a hu hv => ?_⟩
  refine from_le (p := fun j => X.Within (j + (b - u)) (t.f (Y.first j))) hu
    (by rwa [show u + (b - u) = b by omega]) ?_
  intro j hj hj' h
  rw [show j + 1 + (b - u) = j + (b - u) + 1 by omega]
  exact t.next_block hc ⟨hl.trans (Y.mono.monotone hj),
    (Y.mono.monotone (by omega)).trans hr⟩ ⟨hl.trans (Y.mono.monotone (by omega)),
    (Y.mono.monotone (by omega)).trans hr⟩ h

/-- Both spans are controlled away from the ends of the segment. -/
private theorem lengths (hc : X.Counted) {a b : ℤ} (ha : Y.Full l r a)
    (hprev : Y.Full l r (a - 1)) (hnext : Y.Full l r (a + 1))
    (hb : X.Within b (t.f (Y.first a))) (hp : X.Within (b - 1) (t.f (Y.first (a - 1))))
    (hn : X.Within (b + 1) (t.f (Y.first (a + 1)))) :
    comparable C K (X.span b) (Y.span a) := by
  have hfl := Y.first_last a
  have hfl' := Y.first_last (a - 1)
  have hfl'' := Y.first_last (a + 1)
  have hp' := t.core_block hc hprev hp (i := Y.last (a - 1)) (by
    unfold Core; unfold first last at *; omega)
  have hb' := t.core_block hc ha hb (i := Y.last a) (by unfold Core; unfold first last at *; omega)
  have hl := hprev.1
  have hr := hnext.2
  have h0 := ha.1
  have h1 := ha.2
  have haux : Y.lo (a - 1 + 1) = Y.lo a := by rw [sub_add_cancel]
  have hu := t.upper (i := Y.last (a - 1)) (j := Y.first (a + 1))
    (by unfold first last at *; omega) (by unfold first last at *; omega)
    (by unfold first last at *; omega)
  have hd := t.lower (i := Y.first a) (j := Y.last a)
    (by unfold first last at *; omega) hfl (by unfold first last at *; omega)
  unfold comparable span
  unfold Within at hb hb' hp' hn
  rw [sub_add_cancel] at hp'
  constructor
  · have e : Y.first (a + 1) - Y.last (a - 1) ≤ Y.lo (a + 1) - Y.lo a + 2 * margin C K + 2 := by
      unfold first last; rw [sub_add_cancel]; omega
    have := Int.mul_le_mul_of_nonneg_right e (show 0 ≤ (major C : ℤ) by omega)
    omega
  · have e : t.f (Y.last a) - t.f (Y.first a) + 1 ≤ X.lo (b + 1) - X.lo b + 2 * margin C K + 2 := by
      omega
    have := Int.mul_le_mul_of_nonneg_right e (show 0 ≤ (major C : ℤ) by omega)
    unfold first last at *
    omega

end Track

/-- On a segment of complete blocks the periods match under one shift. -/
private theorem match_segment [Finite α] [Nontrivial α] (hc : X.Counted) {p q u v : ℤ}
    (h1 : w.Bm (X.axis.A p) ⊆ w.Bm (Y.axis.A l))
    (h2 : w.Bp (X.axis.A q) ⊆ w.Bp (Y.axis.A r))
    (hl : l ≤ Y.lo u) (hr : Y.lo v ≤ r) :
    ∃ d : ℤ, ∀ a, u < a → a + 1 < v → X.h (a + d) = Y.h a ∧
      comparable C K (X.span (a + d)) (Y.span a) := by
  obtain ⟨t⟩ := X.track Y l r p q h1 h2
  obtain ⟨d, hd⟩ := t.blocks hc hl hr
  refine ⟨d, fun a ha ha' => ?_⟩
  have full : ∀ i, u ≤ i → i < v → Y.Full l r i := fun i hi hi' =>
    ⟨hl.trans (Y.mono.monotone hi), (Y.mono.monotone (by omega)).trans hr⟩
  have hb := hd a (by omega) (by omega)
  refine ⟨t.core_label hc (full a (by omega) (by omega)) ?_ hb,
    t.lengths hc (full a (by omega) (by omega)) (full (a - 1) (by omega) (by omega))
      (full (a + 1) (by omega) ha') hb ?_ ?_⟩
  · have := Y.first_last a
    unfold Core
    unfold first last at *
    omega
  · rw [show a + d - 1 = a - 1 + d by omega]
    exact hd _ (by omega) (by omega)
  · rw [show a + d + 1 = a + 1 + d by omega]
    exact hd _ (by omega) ha'

/-- Reverse the order of the chain, inverting each period. -/
private def rev (Y : Grid w C K) : Grid w C K where
  axis := Y.axis.rev
  lo b := 1 - Y.lo (-b + 1)
  h b := (Y.h (-b))⁻¹
  long b := by
    have := Y.long (-b)
    rw [show -(b + 1) + 1 = -b by omega]
    omega
  step b i hl hr := by
    have h0 : -(b + 1) + 1 = -b := by omega
    rw [h0] at hr
    have h := Y.step (-b) (-(i+1)) (by omega) (by omega)
    rw [show -(i + 1) + 1 = -i by omega] at h
    simp only [Chain.rev, h, flip_tr, tr_tr, inv_mul_cancel, tr_one]
  slot i := by
    have := (Y.slot (-(i + 1))).flip
    rw [show -(i + 1) + 1 = -i by omega] at this
    exact this
  distinct b := by
    simpa only [show -(b + 1) + 1 = -b by omega, ne_eq, inv_inj] using
      (Y.distinct (-(b + 1))).symm
  root b := by
    obtain ⟨χ, hχ⟩ := Y.root (-b)
    exact ⟨χ⁻¹, by simp [hχ]⟩

private theorem span_rev (Y : Grid w C K) (b : ℤ) : Y.rev.span b = Y.span (-b) := by
  unfold span rev
  dsimp only
  rw [show -(b + 1) + 1 = -b by omega]
  omega

/-- If the length codes agree only at congruent positions modulo `P`, a reversed match of two
adjacent blocks is impossible. -/
private theorem ordered [Finite α] [Nontrivial α] (hc : X.Counted) {P : ℤ} (hP : 2 < P)
    (hcode : ∀ b a, comparable C K (X.span b) (Y.span a) → P ∣ b - a)
    {i j : ℤ} (hij : i + 6 < j)
    (hl : X.coarse.Hits (w.Bm (Y.coarse.A i))) (hr : X.coarse.Hits (w.Bp (Y.coarse.A j))) :
    ∃ d : ℤ, ∀ a, i < a → a + 1 < j → X.h (a + d) = Y.h a ∧
      comparable C K (X.span (a + d)) (Y.span a) := by
  obtain ⟨p, hp⟩ := hl
  obtain ⟨q, hq⟩ := hr
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · obtain ⟨x, hx⟩ := w.Bm_nonempty (X.coarse.A (min p q))
    exact (w.Bm_Bp_disjoint (Y.coarse.bm_mono (show i ≤ j by omega)
      (hp (X.coarse.bm_mono (min_le_left _ _) hx)))
      (hq (X.coarse.bm_mono (min_le_right _ _) hx))).elim
  · exact match_segment hc (p := X.lo p) (q := X.lo q) (l := Y.lo i) (r := Y.lo j)
      hp hq le_rfl le_rfl
  · have h1 : w.Bm (X.axis.A (X.lo q)) ⊆ w.Bm (Y.rev.axis.A (-Y.lo j)) := by
      simpa only [coarse, rev, Chain.rev, neg_neg, Bm_flip] using hq
    have h2 : w.Bp (X.axis.A (X.lo p)) ⊆ w.Bp (Y.rev.axis.A (-Y.lo i)) := by
      simpa only [coarse, rev, Chain.rev, neg_neg, Bp_flip] using hp
    have h3 : -Y.lo j ≤ Y.rev.lo (1 - j) := by
      change -Y.lo j ≤ 1 - Y.lo (-(1 - j) + 1)
      rw [show -(1 - j) + 1 = j by omega]; omega
    have h4 : Y.rev.lo (-i) ≤ -Y.lo i := by
      change 1 - Y.lo (- -i + 1) ≤ -Y.lo i
      rw [neg_neg]; have := Y.lo_lt i; omega
    obtain ⟨d, hd⟩ := match_segment hc h1 h2 h3 h4
    have bad : ∀ a, 1 - j < a → a + 1 < -i → P ∣ a + d - -a := by
      intro a ha ha'
      exact hcode _ _ (by rw [← span_rev]; exact (hd a ha ha').2)
    have hdvd := dvd_sub (bad (3 - j) (by omega) (by omega)) (bad (2 - j) (by omega) (by omega))
    rw [show 3 - j + d - -(3 - j) - (2 - j + d - -(2 - j)) = 2 by omega] at hdvd
    exact (not_le.mpr hP (Int.le_of_dvd (by omega) hdvd)).elim
  · obtain ⟨x, hx⟩ := w.Bp_nonempty (X.coarse.A (max p q))
    exact (w.Bm_Bp_disjoint (Y.coarse.bm_mono (show i ≤ j by omega)
      (hp (X.coarse.bp_anti (le_max_left _ _) hx)))
      (hq (X.coarse.bp_anti (le_max_right _ _) hx))).elim

end

end FreeGroup.Ends.BWord.Grid

end

/-! ## Coordinate changes along a chain -/

section

namespace FreeGroup.Ends.BWord

section

variable {α : Type} [DecidableEq α] {w : BWord α} {C K : ℕ}

/-- Products starting at zero, for a doubly infinite sequence. -/
private theorem products {G : Type} [Group G] (s : ℤ → G) :
    ∃ f : ℤ → G, f 0 = 1 ∧ ∀ i, f (i + 1) = f i * s i := by
  let f : ℕ → G := Nat.rec 1 (fun i a => a * s i)
  let b : ℕ → G := Nat.rec 1 (fun i a => a * (s (Int.negSucc i))⁻¹)
  refine ⟨fun i => match i with | .ofNat n => f n | .negSucc n => b (n + 1), rfl, ?_⟩
  intro i
  cases i with
  | ofNat n => rfl
  | negSucc n =>
    have he : (Int.negSucc n + 1) = -(n : ℤ) := by omega
    rw [he]
    change (match -(n : ℤ) with | .ofNat j => f j | .negSucc j => b (j + 1)) =
      b n * (s (Int.negSucc n))⁻¹ * s (Int.negSucc n)
    rw [inv_mul_cancel_right]
    cases n <;> rfl

/-- A period shifts the partial products on the left. -/
private theorem products_periodic {G : Type} [Group G] {s f : ℤ → G} {P : ℤ} (hf : f 0 = 1)
    (hs : ∀ i, f (i + 1) = f i * s i) (hp : ∀ i, s (i + P) = s i) (k i : ℤ) :
    f (i + P * k) = f P ^ k * f i := by
  have step : ∀ t, f (t + P) = f P * f t := by
    intro t
    induction t using Int.induction_on with
    | zero => simp [hf]
    | succ n ih =>
      rw [show (n : ℤ) + 1 + P = n + P + 1 by omega, hs, hp, ih, hs, mul_assoc]
    | pred n ih =>
      apply mul_right_cancel (b := s (-(n : ℤ) - 1))
      rw [mul_assoc, ← hs, sub_add_cancel, ← hp (-(n : ℤ) - 1), ← hs,
        show -(n : ℤ) - 1 + P + 1 = -(n : ℤ) + P by omega, ih]
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [mul_add, mul_one, ← add_assoc, step, ih, zpow_add, zpow_one]
    rw [(Commute.self_zpow _ _).symm.eq, mul_assoc]
  | pred n ih =>
    rw [mul_sub, mul_one, ← add_sub_assoc, zpow_sub, zpow_one]
    have e := step (i + P * -(n : ℤ) - P)
    rw [sub_add_cancel, ih] at e
    rw [← inv_mul_eq_iff_eq_mul] at e
    rw [← e, ← mul_assoc, (Commute.self_zpow _ _).inv_left.eq]

/-- A permissible change of coordinates across a single slot. -/
private def Good (w : BWord α) (C : ℕ) (g : MulAut (FreeGroup α)) : Prop :=
  w.Ll (1, true) (g, true) ∧ w.Slot C (1, true) (g, true)

/-- Regular steps also have a root certificate and a bound on the number of translates in a
window of length `width C`. -/
private structure Regular (w : BWord α) (C K : ℕ) (x : FreeGroup α) : Prop where
  good : w.Good C (MulAut.conj x)
  root : ∃ χ : FreeGroup α →* Multiplicative ℤ, χ x = Multiplicative.ofAdd 1
  count : ∀ (a : An α) (T : Finset (FreeGroup α)), (∀ g ∈ T,
    w.Ll (1, true) (tr g a) ∧ w.Ll (tr g a) (MulAut.conj (x ^ width C), true)) → T.card ≤ K

/-- A sequence of blocks, each ending in one transition. -/
private structure Ribbon (w : BWord α) (C K : ℕ) where
  y : ℤ → FreeGroup α
  m : ℤ → ℕ
  J : ℤ → MulAut (FreeGroup α)
  length : ∀ b, sizeBound C K ≤ m b + 1
  reg : ∀ b, w.Regular C K (y b)
  good : ∀ b, w.Good C (J b)
  diff : ∀ b, y b ≠ J b (y (b + 1))

namespace Ribbon

variable (R : Ribbon w C K)

/-- Change of coordinates across a block. -/
private def delta (b : ℤ) := MulAut.conj (R.y b ^ R.m b) * R.J b

/-- Coordinate system of each block. -/
private noncomputable def frame : ℤ → MulAut (FreeGroup α) := (products R.delta).choose

private theorem frame_zero : R.frame 0 = 1 := (products R.delta).choose_spec.1

private theorem frame_step (b : ℤ) : R.frame (b + 1) = R.frame b * R.delta b :=
  (products R.delta).choose_spec.2 b

/-- Position of the first annulus of a block. -/
private noncomputable def lo (b : ℤ) : ℤ := Multiplicative.toAdd
  ((products (fun j => Multiplicative.ofAdd ((R.m j : ℤ) + 1))).choose b)

private theorem lo_step (b : ℤ) : R.lo (b + 1) = R.lo b + R.m b + 1 := by
  unfold lo
  rw [(products _).choose_spec.2 b, toAdd_mul, toAdd_ofAdd, add_assoc]

private theorem lo_gap {a b : ℤ} (h : a ≤ b) : R.lo a + (b - a) ≤ R.lo b := by
  refine from_le (p := fun t => R.lo a + (t - a) ≤ R.lo t) h (by omega) ?_
  intro i _ _ hi
  rw [R.lo_step]
  omega

private theorem locate (i : ℤ) : ∃ b, R.lo b ≤ i ∧ i < R.lo (b + 1) := by
  have h : ∀ b, R.lo b ≤ i → b ≤ max (i - R.lo 0) 0 := by
    intro b hb
    by_cases ht : 0 ≤ b
    · have := R.lo_gap ht
      omega
    omega
  have he : R.lo (min (i - R.lo 0) 0) ≤ i := by
    have := R.lo_gap (min_le_right (i - R.lo 0) 0)
    omega
  obtain ⟨b, hb, hb'⟩ := Int.exists_greatest_of_bdd (P := fun b => R.lo b ≤ i) ⟨_, h⟩ ⟨_, he⟩
  exact ⟨b, hb, lt_of_not_ge fun hh => by have := hb' (b + 1) hh; omega⟩

/-- Frame at a fine position. -/
private noncomputable def F (i : ℤ) :=
  let b := (R.locate i).choose
  R.frame b * MulAut.conj (R.y b ^ (i - R.lo b).toNat)

private theorem formula {b i : ℤ} (h1 : R.lo b ≤ i) (h2 : i < R.lo (b + 1)) :
    R.F i = R.frame b * MulAut.conj (R.y b ^ (i - R.lo b).toNat) := by
  let c := (R.locate i).choose
  obtain ⟨hl, hr⟩ : R.lo c ≤ i ∧ i < R.lo (c + 1) := (R.locate i).choose_spec
  have e : c = b := by
    rcases lt_trichotomy c b with h | h | h
    · have := R.lo_gap (show c + 1 ≤ b by omega)
      omega
    · exact h
    · have := R.lo_gap (show b + 1 ≤ c by omega)
      omega
  unfold F
  dsimp only
  rw [show (R.locate i).choose = b from e]

private theorem F_start (b : ℤ) : R.F (R.lo b) = R.frame b := by
  rw [R.formula le_rfl (by rw [R.lo_step]; omega)]
  simp

private theorem F_regular {b i : ℤ} (hl : R.lo b ≤ i) (hr : i + 1 < R.lo (b + 1)) :
    R.F (i + 1) = R.F i * MulAut.conj (R.y b) := by
  rw [R.formula (b := b) (by omega) hr, R.formula hl (by omega),
    show (i + 1 - R.lo b).toNat = (i - R.lo b).toNat + 1 by omega, pow_succ, _root_.map_mul,
    mul_assoc]

private theorem F_step (i : ℤ) : ∃ g, R.F (i + 1) = R.F i * g ∧ w.Good C g := by
  obtain ⟨b, hl, hr⟩ := R.locate i
  by_cases h : i + 1 < R.lo (b + 1)
  · exact ⟨_, R.F_regular hl h, (R.reg b).good⟩
  refine ⟨R.J b, ?_, R.good b⟩
  have hl' := R.lo_step b
  rw [show i + 1 = R.lo (b + 1) by omega, R.F_start, R.frame_step, R.formula hl hr,
    show (i - R.lo b).toNat = R.m b by omega, delta, mul_assoc]

private theorem lift_step (f : MulAut (FreeGroup α)) (i : ℤ) :
    w.Ll (f * R.F i, true) (f * R.F (i + 1), true) ∧
    w.Slot C (f * R.F i, true) (f * R.F (i + 1), true) := by
  obtain ⟨g, hg, h1, h2⟩ := R.F_step i
  rw [hg]
  simpa only [act, mul_one, mul_assoc] using
    And.intro ((w.ll_act (f * R.F i)).2 h1) (h2.move (f * R.F i))

omit [DecidableEq α] in
private theorem rot (g : MulAut (FreeGroup α)) (u : FreeGroup α) :
    MulAut.conj (g u) * g = g * MulAut.conj u := by
  ext z
  simp [MulAut.mul_apply]

/-- The grid of a ribbon viewed in initial coordinates `g`. -/
private noncomputable def grid (g : MulAut (FreeGroup α)) : Grid w C K where
  axis := ⟨fun i => (g * R.F i, true), fun i => (R.lift_step g i).1⟩
  lo := R.lo
  h b := (g * R.frame b) (R.y b)
  long b := by rw [R.lo_step]; have := R.length b; omega
  step b i hl hr := by
    dsimp only [tr]
    rw [R.F_regular hl hr, R.formula hl (by omega)]
    simp only [← mul_assoc]
    rw [mul_assoc (MulAut.conj _) g (R.frame b), rot]
    simp only [mul_assoc, ← _root_.map_mul, (Commute.self_pow (R.y b) (i - R.lo b).toNat).eq]
  slot i := (R.lift_step g i).2
  distinct b := by
    intro h
    apply R.diff b
    rw [R.frame_step, ← mul_assoc] at h
    have e : R.y b = R.delta b (R.y (b + 1)) := (g * R.frame b).injective h
    rw [delta, MulAut.mul_apply, MulAut.conj_apply] at e
    apply mul_left_cancel (a := R.y b ^ R.m b)
    rw [← (Commute.self_pow _ _).eq]
    exact (mul_inv_eq_iff_eq_mul.mp e.symm).symm
  root b := by
    obtain ⟨χ, hχ⟩ := (R.reg b).root
    refine ⟨χ.comp (g * R.frame b).symm.toMonoidHom, ?_⟩
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, hχ]

/-- At a coarse index, the annulus is specified by the coordinate frame alone. -/
private theorem grid_at (g : MulAut (FreeGroup α)) (b : ℤ) :
    (R.grid g).coarse.A b = (g * R.frame b, true) := by
  change (g * R.F (R.lo b), true) = _
  rw [R.F_start]

/-- The span is the number of regular steps plus one change of frame. -/
private theorem grid_span (g : MulAut (FreeGroup α)) (b : ℤ) :
    (R.grid g).span b = (R.m b : ℤ) + 1 := by
  change R.lo (b + 1) - R.lo b = _
  rw [R.lo_step]; omega

/-- Counting windows in a block is independent of the coordinates. -/
private theorem counted (g : MulAut (FreeGroup α)) : (R.grid g).Counted := by
  classical
  intro b a T hT
  let f := g * R.frame b
  have h0 : (R.grid g).axis.A ((R.grid g).lo b) = act f (1, true) := by
    rw [show (R.grid g).axis.A ((R.grid g).lo b) = (R.grid g).coarse.A b from rfl, R.grid_at]
    simp [act, f]
  have hcount := (R.reg b).count (act f⁻¹ a) (T.image (fun t => f⁻¹ t)) ?_
  · rwa [Finset.card_image_of_injective _ f⁻¹.injective] at hcount
  intro t ht
  obtain ⟨t, ht', rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨h1, h2⟩ := hT t ht'
  rw [h0] at h1 h2
  have h3 : act f (tr (f⁻¹ t) (act f⁻¹ a)) = tr t a := by rw [act_tr]; simp [act]
  rw [← w.ll_act f, ← w.ll_act f (x := tr _ _), h3]
  refine ⟨h1, ?_⟩
  have h4 : act f (MulAut.conj (R.y b ^ width C), true) =
      tr ((R.grid g).h b ^ width C) (act f (1, true)) := by
    change (f * MulAut.conj _, true) = (MulAut.conj (f (R.y b) ^ width C) * (f * 1), true)
    rw [mul_one, ← _root_.map_pow, rot]
  rwa [h4]

end Ribbon

end

end FreeGroup.Ends.BWord

end

/-! ## Orbits of periodic axes -/

section

namespace FreeGroup.Ends.BWord

section

variable {α : Type} [DecidableEq α] {w : BWord α} {C K : ℕ} {ι : Type}

/-- Periodic ribbons with lengths encoding both the ribbon and the index modulo a period.
Labels on each sufficiently long interval determine the initial frame. -/
private structure Pack (w : BWord α) (C K : ℕ) (ι : Type) where
  line : ι → Ribbon w C K
  k : ℕ
  period : ℤ
  bound : 6 ≤ k
  large : (120 : ℤ) * (2 * k + 20) ≤ period
  periodic : ∀ t b, (line t).delta (b + period) = (line t).delta b
  repeat_y : ∀ t b, (line t).y (b + period) = (line t).y b
  code : ∀ t u a b, Grid.comparable C K ((line t).m a + (1 : ℤ)) ((line u).m b + (1 : ℤ)) →
    t = u ∧ period ∣ a - b
  recognise : ∀ t (i j : ℤ), i + k < j → ∀ f g : MulAut (FreeGroup α),
    (∀ a : ℤ, i < a → a + 1 < j → ((line t).grid f).h a = ((line t).grid g).h a) → f = g

namespace Pack

variable (B : Pack w C K ι)

/-- The automorphism for a full period. -/
private noncomputable def rho (t : ι) := (B.line t).frame B.period

private theorem frame_add (t : ι) (a d : ℤ) :
    (B.line t).frame (a + B.period * d) = B.rho t ^ d * (B.line t).frame a :=
  products_periodic (B.line t).frame_zero (B.line t).frame_step (B.periodic t) d a

private theorem y_add (t : ι) (a d : ℤ) : (B.line t).y (a + B.period * d) = (B.line t).y a := by
  induction d using Int.induction_on with
  | zero => simp
  | succ n ih => rw [mul_add, mul_one, ← add_assoc, B.repeat_y, ih]
  | pred n ih =>
    rw [mul_sub, mul_one, ← add_sub_assoc, ← B.repeat_y t (_ - B.period), sub_add_cancel, ih]

/-- Translates of the periodic axes, indexed by a label and a left coset. -/
private structure Station where
  label : ι
  coset : MulAut (FreeGroup α) ⧸ Subgroup.zpowers (B.rho label)

private noncomputable instance instActionStation : MulAction (MulAut (FreeGroup α)) B.Station where
  smul g x := ⟨x.label, g • x.coset⟩
  one_smul x := by
    change Station.mk (B := B) x.label ((1 : MulAut (FreeGroup α)) • x.coset) = x
    rw [one_smul]
  mul_smul g h x := by
    change Station.mk (B := B) x.label ((g * h) • x.coset) =
      Station.mk (B := B) x.label (g • (h • x.coset))
    rw [mul_smul]

/-- Coordinate representative for a station. -/
private noncomputable def rep (x : B.Station) : MulAut (FreeGroup α) := Quotient.out x.coset

private theorem rep_eq (x : B.Station) : QuotientGroup.mk (B.rep x) = x.coset := Quotient.out_eq _

/-- The axis at a station. -/
private noncomputable def axes (x : B.Station) := ((B.line x.label).grid (B.rep x)).coarse

/-- Transfer between coset representatives. -/
private theorem transfer (g : MulAut (FreeGroup α)) (x : B.Station) :
    ∃ d : ℤ, g * B.rep x = B.rep (g • x) * B.rho x.label ^ d := by
  have h : QuotientGroup.mk (B.rep (g • x)) =
      (QuotientGroup.mk (g * B.rep x) :
        MulAut (FreeGroup α) ⧸ Subgroup.zpowers (B.rho x.label)) := by
    change QuotientGroup.mk (B.rep (g • x)) = g • (QuotientGroup.mk (B.rep x) :
      MulAut (FreeGroup α) ⧸ Subgroup.zpowers (B.rho x.label))
    rw [B.rep_eq x]
    exact B.rep_eq (g • x)
  obtain ⟨d, hd⟩ := Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 h)
  exact ⟨d, by rw [hd, mul_inv_cancel_left]⟩

private theorem moves (g : MulAut (FreeGroup α)) (x : B.Station) (d : ℤ)
    (h : g * B.rep x = B.rep (g • x) * B.rho x.label ^ d) :
    Chain.Moves g (B.axes x) (B.axes (g • x)) (B.period * d) := by
  intro i
  have he : (g • x).label = x.label := rfl
  simp only [axes, Ribbon.grid_at, he, act, B.frame_add, ← mul_assoc, h]

private theorem separated [Finite α] [Nontrivial α] : Chain.Separated B.axes B.k := by
  intro x y hxy i j hi hj
  by_contra! h
  have hp : 2 < B.period := by have := B.large; omega
  have hk := B.bound
  have code : ∀ b a, Grid.comparable C K (((B.line x.label).grid (B.rep x)).span b)
      (((B.line y.label).grid (B.rep y)).span a) → x.label = y.label ∧ B.period ∣ b - a := by
    intro b a hh
    rw [Ribbon.grid_span, Ribbon.grid_span] at hh
    exact B.code _ _ _ _ hh
  obtain ⟨d, hd⟩ := Grid.ordered ((B.line x.label).counted (B.rep x))
    (Y := (B.line y.label).grid (B.rep y)) hp (fun b a hb => (code b a hb).2)
    (i := i) (j := j) (by omega) hi hj
  obtain ⟨he, hdvd⟩ := code _ _ (hd (i + 1) (by omega) (by omega)).2
  rw [add_sub_cancel_left] at hdvd
  obtain ⟨q, rfl⟩ := hdvd
  have hr : B.rep x * B.rho x.label ^ q = B.rep y := by
    apply B.recognise x.label i j h
    intro a ha ha'
    have hl := (hd a ha ha').1
    change (B.rep x * (B.line x.label).frame (a + B.period * q))
      ((B.line x.label).y (a + B.period * q)) =
      (B.rep y * (B.line y.label).frame a) ((B.line y.label).y a) at hl
    rw [B.frame_add, B.y_add, ← mul_assoc, ← he] at hl
    exact hl
  apply hxy
  obtain ⟨t, X⟩ := x
  obtain ⟨u, Y⟩ := y
  change t = u at he
  subst u
  have heq : X = Y := by
    change (Station.mk (B := B) t X).coset = (Station.mk (B := B) t Y).coset
    rw [← B.rep_eq, ← B.rep_eq (Station.mk (B := B) t Y)]
    exact QuotientGroup.eq.2 (Subgroup.mem_zpowers_iff.2 ⟨q, by rw [← hr, inv_mul_cancel_left]⟩)
  rw [heq]

/-- Spins are the full stabilizers on active axes, trivial on the others. -/
private noncomputable def M (live : ι → Prop) (x : B.Station) :
    Subgroup (MulAut (FreeGroup α)) := by
  classical
  exact if live x.label then MulAction.stabilizer _ x else ⊥

/-- The origin of the orbit with this label. -/
private noncomputable def origin (t : ι) : B.Station := ⟨t, QuotientGroup.mk 1⟩

private theorem fixed (t : ι) : B.rho t • B.origin t = B.origin t := by
  change Station.mk (B := B) t (QuotientGroup.mk (B.rho t * 1)) =
      Station.mk (B := B) t (QuotientGroup.mk 1)
  congr 1
  exact (QuotientGroup.eq.2 (Subgroup.mem_zpowers_iff.2 ⟨1, by simp⟩)).symm

private theorem active {live : ι → Prop} {t : ι} (ht : live t) : B.rho t ∈ ⨆ x, B.M live x := by
  apply le_iSup (B.M live) (B.origin t)
  rw [M, ite_eq_left (show live (B.origin t).label from ht)]
  exact MulAction.mem_stabilizer_iff.2 (B.fixed t)

private theorem rho_ne [Nontrivial α] (t : ι) : B.rho t ≠ 1 := by
  have hp : 0 < B.period := by have := B.large; omega
  have h := ((B.line t).grid 1).coarse.ll_lt hp
  rw [Ribbon.grid_at, Ribbon.grid_at, Ribbon.frame_zero, one_mul, one_mul] at h
  intro e
  unfold rho at e
  rw [e] at h
  exact w.ll_irrefl _ h

/-- The orbit construction satisfies the hypotheses of the spinning lemma. -/
private theorem spins [Finite α] [Nontrivial α] (live : ι → Prop) :
    Chain.Spins B.axes B.k (B.M live) := by
  classical
  have hs : ∀ x, ∀ g ∈ B.M live x, g • x = x := by
    intro x g hg
    unfold M at hg
    split at hg
    · exact MulAction.mem_stabilizer_iff.1 hg
    · rw [Subgroup.mem_bot.1 hg, one_smul]
  refine ⟨B.separated, fun g x => ?_, hs, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := B.transfer g x
    exact ⟨_, B.moves g x d hd⟩
  · intro g x h hh
    have hx : (g • x).label = x.label := rfl
    by_cases hl : live x.label
    · rw [M, ite_eq_left (by rwa [hx]), MulAction.mem_stabilizer_iff, mul_smul, inv_smul_smul,
        mul_smul, hs x h hh]
    · rw [M, ite_eq_right hl, Subgroup.mem_bot] at hh
      rw [hh, mul_one, mul_inv_cancel]
      exact one_mem _
  · intro x g hg hn
    obtain ⟨d, hd⟩ := B.transfer g x
    have hm := B.moves g x d hd
    rw [hs x g hg] at hm hd
    refine ⟨_, hm, ?_⟩
    have hne : d ≠ 0 := by
      rintro rfl
      rw [zpow_zero, mul_one] at hd
      exact hn (mul_right_cancel (hd.trans (one_mul _).symm))
    rw [Int.natAbs_mul]
    have hP := B.large
    exact le_trans (by omega : 120 * (2 * B.k + 20) ≤ B.period.natAbs)
      (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 hne))

end Pack

end

end FreeGroup.Ends.BWord

end

/-! ## Uniform bounds on steps and transitions -/

section

namespace FreeGroup.Ends.BWord

section

variable {α : Type} [DecidableEq α] {w : BWord α}

/-- A word with specified first and last letters and two exponent-sum certificates. -/
private structure Alphabet (α : Type) [DecidableEq α] where
  w : BWord α
  i : α
  j : α
  ne : i ≠ j
  start : w.a = (j, true)
  finish : w.b = (j, true)
  exp_i : expo i w.elt = Multiplicative.ofAdd 1
  exp_j : expo j w.elt = Multiplicative.ofAdd 1

namespace Alphabet

variable (E : Alphabet α)

/-- Word of the fixed annulus. -/
private def W := E.w.a :: (E.w.mid ++ [E.w.b])

/-- Bound on a single slot with at most four connector letters. -/
private def cap := 3 * E.w.mid.length + 20

/-- Letter of the auxiliary alphabet. -/
private def letter (k : Option α) := E.w.yy E.i k

/-- Inserting the fixed word on the left preserves reducedness. -/
private theorem pad_left {D : List (α × Bool)} (h : IsReduced (E.w.b :: D)) :
    IsReduced (E.w.b :: (E.W ++ D)) := by
  have h1 : IsReduced ((E.w.b :: E.w.a :: E.w.mid) ++ [E.w.b]) := by
    have hh := E.w.word_red E.start E.j
    rw [← E.finish] at hh
    exact hh
  exact IsReduced.append_overlap h1 h (by simp)

/-- Inserting the fixed word on the right preserves reducedness. -/
private theorem pad_right {D : List (α × Bool)} (h : IsReduced (D ++ [E.w.a])) :
    IsReduced (D ++ E.W ++ [E.w.a]) := by
  have h1 : IsReduced ([E.w.a] ++ (E.w.mid ++ [E.w.b]) ++ [E.w.a]) := by
    refine IsReduced.append_overlap (L₁ := E.w.a :: E.w.mid) (L₂ := [E.w.b])
      (L₃ := [E.w.a]) E.w.red ?_ (by simp)
    simp [E.start, E.finish, IsReduced]
  simpa [W] using IsReduced.append_overlap (L₁ := D) (L₂ := [E.w.a])
    (L₃ := E.w.mid ++ [E.w.b] ++ [E.w.a]) h (by simpa using h1) (by simp)

/-- The fixed word by itself advances the standard annulus. -/
private theorem unit_ll : E.w.Ll (1, true) (MulAut.conj E.w.elt, true) := by
  simpa only [← one_eq_mk, mul_one] using
    E.w.step_ll (D := []) (by simp [E.start, E.finish, IsReduced])

/-- Padding a transition on both sides converts a translate count to a slot estimate. -/
private theorem slot_of_pad (g : MulAut (FreeGroup α)) {n : ℕ} (hn : n ≤ E.cap)
    (hf : E.w.Fits n (1, true) (MulAut.conj E.w.elt * g * MulAut.conj E.w.elt, true)) :
    E.w.Slot E.cap (1, true) (g, true) := by
  let p := MulAut.conj E.w.elt
  refine ⟨(p⁻¹, true), (g * p, true), ?_, ?_, ?_⟩
  · simpa [p, act] using (E.w.ll_act p⁻¹).2 E.unit_ll
  · simpa [p, act] using (E.w.ll_act g).2 E.unit_ll
  · have h : E.w.Fits n (p⁻¹, true) (g * p, true) := by
      simpa [act, p, ← mul_assoc] using E.w.fits_act p⁻¹ hf
    exact fun x k f h1 h2 => (h x k f h1 h2).trans hn

variable [Finite α] [Nontrivial α]

/-- Each short reduced positive connector gives a good step. -/
private theorem good_step {D : List (α × Bool)} (hd : D.length ≤ 4)
    (hr : IsReduced (E.w.b :: (D ++ [E.w.a]))) :
    E.w.Good E.cap (MulAut.conj (E.w.elt * FreeGroup.mk D)) := by
  refine ⟨E.w.step_ll hr, ?_⟩
  have he : IsReduced (E.w.b :: ((E.W ++ D ++ E.W) ++ [E.w.a])) := by
    have h := E.pad_right (D := E.w.b :: D) hr
    simpa only [List.append_assoc] using E.pad_left (D := D ++ E.W ++ [E.w.a]) h
  have hf := E.w.fits_step he 1
  refine E.slot_of_pad _ (n := E.w.mid.length + (E.W ++ D ++ E.W).length + 2) ?_ ?_
  · simp only [W, List.length_append, List.length_cons, List.length_nil, cap]
    omega
  · have e : FreeGroup.mk E.W = E.w.elt := rfl
    rw [one_mul, ← mul_mk, ← mul_mk, e] at hf
    simpa only [_root_.map_mul, mul_assoc] using hf

/-- Every automorphism can be put at a transition by multiplying by an inner automorphism. -/
private theorem good_outer (g : MulAut (FreeGroup α)) :
    ∃ u, E.w.Good E.cap (MulAut.conj u * g) := by
  obtain ⟨c, hc⟩ := exists_normal g
  let τ := MulAut.conj c * g
  obtain ⟨x, y, hxy⟩ := exists_apart τ
  obtain ⟨d, hd, hd'⟩ := exists_ne_two E.ne (bar E.w.b) y
  obtain ⟨e, he, he'⟩ := exists_ne_two E.ne (bar x) (bar E.w.a)
  have h1 : IsReduced (E.w.b :: ([d] ++ [bar y])) := by
    rw [List.singleton_append, isReduced_cons_cons', isReduced_cons_cons']
    exact ⟨hd, fun h => hd' (by simpa using congrArg bar h.symm), by simp [IsReduced]⟩
  have h2 : IsReduced ([x, e] ++ [E.w.a]) := by
    rw [List.cons_append, List.singleton_append, isReduced_cons_cons', isReduced_cons_cons']
    exact ⟨he, fun h => he' (by rw [h, bar_bar]), by simp [IsReduced]⟩
  have hτ : ∀ h ∈ cyl 1 x, τ h ∉ cyl 1 (bar (bar y)) := by simpa using hxy
  let u := E.w.elt * FreeGroup.mk ([d] ++ [bar y])
  let v := FreeGroup.mk [x, e]
  have hgood : E.w.Good E.cap (MulAut.conj u * τ * MulAut.conj v) := by
    refine ⟨E.w.junction_ll h1 (D₂ := [x, e]) rfl h2 hτ, ?_⟩
    have h3 : IsReduced (E.w.b :: ((E.W ++ [d]) ++ [bar y])) := by
      simpa only [List.append_assoc] using E.pad_left h1
    have h4 := E.pad_right h2
    have hf := E.w.junction_fits h3 (D₂ := [x, e] ++ E.W) rfl h4 hτ hc
    refine E.slot_of_pad _ (n := E.w.mid.length + (E.W ++ [d]).length +
      ([x, e] ++ E.W).length + 6) ?_ ?_
    · simp only [W, List.length_append, List.length_cons, List.length_nil, cap]
      omega
    · have ew : FreeGroup.mk E.W = E.w.elt := rfl
      have ev : FreeGroup.mk ([x, e] ++ E.W) = v * E.w.elt := mul_mk.symm
      rw [List.append_assoc, ← mul_mk, ew, ev] at hf
      simpa only [u, v, _root_.map_mul, mul_assoc] using hf
  refine ⟨u * c * g v, ?_⟩
  rw [_root_.map_mul, _root_.map_mul, mul_assoc, Ribbon.rot, ← mul_assoc]
  simpa only [τ, mul_assoc] using hgood

omit [Finite α] [Nontrivial α] in
/-- A positive power of an auxiliary letter is still a fixed word with a reduced connector. -/
private theorem power (k : Option α) (n : ℕ) (hn : 0 < n) :
    ∃ D, E.letter k ^ n = E.w.elt * FreeGroup.mk D ∧ IsReduced (E.w.b :: (D ++ [E.w.a])) := by
  have hd := E.w.yy_red (i₀ := E.i) E.start E.finish k
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact ⟨conn E.i k, by rw [pow_one]; rfl, hd⟩
    obtain ⟨D, he, hr⟩ := ih h
    refine ⟨conn E.i k ++ E.W ++ D, ?_, ?_⟩
    · rw [pow_succ', he, ← mul_mk, ← mul_mk]
      change E.w.elt * FreeGroup.mk (conn E.i k) * (E.w.elt * FreeGroup.mk D) =
        E.w.elt * (FreeGroup.mk (conn E.i k) * E.w.elt * FreeGroup.mk D)
      simp only [mul_assoc]
    · have h1 := E.pad_right (D := E.w.b :: conn E.i k) hd
      have h2 : IsReduced ((E.w.b :: conn E.i k) ++ E.W) := h1.infix ⟨[], [E.w.a], by simp⟩
      have h3 := IsReduced.append_overlap (L₁ := E.w.b :: conn E.i k) (L₂ := E.W)
        (L₃ := D ++ [E.w.a]) h2 (by
          simpa only [W, List.append_assoc, List.cons_append, List.singleton_append] using
            IsReduced.append_overlap (L₁ := E.w.a :: E.w.mid) (L₂ := [E.w.b])
              (L₃ := D ++ [E.w.a]) E.w.red hr (by simp)) (by simp [W])
      simpa only [List.cons_append, List.append_assoc] using h3

/-- All letters satisfy the same window count. -/
private theorem uniform : ∃ K, ∀ k, E.w.Regular E.cap K (E.letter k) := by
  classical
  let _ := Fintype.ofFinite (Option α)
  choose D hD using fun k => E.power k (width E.cap) (by unfold width; omega)
  let K := Finset.univ.sup fun k => E.w.mid.length + (D k).length + 2
  refine ⟨K, fun k => ⟨E.good_step (D := conn E.i k) ?_ (E.w.yy_red (i₀ := E.i) E.start E.finish k),
    E.w.exists_expo E.ne E.exp_i E.exp_j k, ?_⟩⟩
  · cases k <;> simp [conn]
  · intro a T hT
    rw [(hD k).1] at hT
    exact (E.w.step_count (hD k).2 a T hT).trans
      (Finset.le_sup (f := fun k => E.w.mid.length + (D k).length + 2) (Finset.mem_univ k))

omit [Finite α] [Nontrivial α] in
/-- The auxiliary letters are distinct. -/
private theorem injective : Function.Injective E.letter := by
  intro i j he
  by_contra h
  obtain ⟨u, hu⟩ := E.w.side_nonempty (MulAut.conj (E.letter i)) true
  exact E.w.disjoint_fwd E.ne E.start h hu (by rw [he] at hu; exact hu)

end Alphabet

end

end FreeGroup.Ends.BWord

end

/-! ## Spacing lengths and enumerating the alphabet -/

section

namespace FreeGroup.Ends.BWord

section

variable {α ι : Type} [DecidableEq α] {C K : ℕ}

private def lengths (C K : ℕ) : ℕ → ℕ
  | 0 => sizeBound C K
  | n + 1 => (n + 1).factorial * ((lengths C K n + 1 + 2 * margin C K + 2) * major C +
      2 * margin C K + 3)

private theorem lengths_gap (C K n : ℕ) :
    (lengths C K n + 1 + 2 * margin C K + 2) * major C + 2 * margin C K + 2 <
      lengths C K (n + 1) := by
  rw [lengths]
  exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)

private theorem lengths_mono (C K : ℕ) : StrictMono (lengths C K) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have h := lengths_gap C K n
  have hm : 0 < major C := by unfold major; omega
  have := Nat.le_mul_of_pos_right (lengths C K n + 1 + 2 * margin C K + 2) hm
  omega

private theorem code_eq {n m : ℕ} (h : Grid.comparable C K
    ((lengths C K n : ℤ) + 1) ((lengths C K m : ℤ) + 1)) : n = m := by
  have key : ∀ a b : ℕ, a < b → ((lengths C K a : ℤ) + 1 + 2 * margin C K + 2) * major C +
      2 * margin C K + 2 < (lengths C K b : ℤ) := by
    intro a b hab
    exact_mod_cast lt_of_lt_of_le (lengths_gap C K a) ((lengths_mono C K).monotone hab)
  obtain ⟨h1, h2⟩ := h
  rcases lt_trichotomy n m with hlt | he | hgt
  · have := key n m hlt
    omega
  · exact he
  · have := key m n hgt
    omega

/-- Lengths of blocks that identify their row and position and are divisible by a prescribed
positive number depending on the row. -/
private theorem spaced_lengths [Countable ι] (C K : ℕ) (P : ℤ) (e : ι → ℕ) (he : ∀ t, 0 < e t) :
    ∃ m : ι → ℤ → ℕ, (∀ t a, sizeBound C K ≤ m t a + 1) ∧ (∀ t a, e t ∣ m t a) ∧
      (∀ t a, m t (a + P) = m t a) ∧ ∀ t u a b,
        Grid.comparable C K ((m t a : ℤ) + 1) ((m u b : ℤ) + 1) → t = u ∧ P ∣ a - b := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (ι × ℤ)
  let c := fun t a => Nat.pair (f (t, a % P)) (e t)
  refine ⟨fun t a => lengths C K (c t a), fun t a => ?_, fun t a => ?_,
    fun t a => by simp only [c, Int.add_emod_right], fun t u a b h => ?_⟩
  · have := (lengths_mono C K).monotone (Nat.zero_le (c t a))
    rw [lengths] at this
    exact this.trans (Nat.le_succ _)
  · change e t ∣ lengths C K (c t a)
    have h1 : e t ≤ c t a := Nat.right_le_pair _ _
    have hd := Nat.dvd_factorial (he t) h1
    generalize c t a = n at hd ⊢
    cases n with
    | zero => rw [Nat.factorial_zero] at hd; exact hd.trans (one_dvd _)
    | succ n => rw [lengths]; exact hd.trans (dvd_mul_right _ _)
  · have h1 := hf (Nat.pair_eq_pair.1 (code_eq h)).1
    have h2 : a % P = b % P := congrArg Prod.snd h1
    exact ⟨congrArg Prod.fst h1, Int.dvd_of_emod_eq_zero
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h2)⟩

namespace Alphabet

variable (E : Alphabet α) [Fintype α] [Nontrivial α]

/-- Number of auxiliary letters. -/
private abbrev N (α : Type) [Fintype α] := Fintype.card (Option α)

omit [DecidableEq α] in
private theorem N_large : 3 ≤ N α := by
  have := Fintype.one_lt_card (α := α)
  rw [N, Fintype.card_option]
  omega

/-- The cyclic enumeration of auxiliary letters. -/
private noncomputable def seq (a : ℤ) : FreeGroup α :=
  E.letter ((Fintype.equivFin (Option α)).symm ⟨(a % N α).toNat, by
    have hn := N_large (α := α)
    change _ < N α
    have := Int.emod_lt_of_pos a (show (0 : ℤ) < N α by omega)
    omega⟩)

private theorem seq_eq {a b : ℤ} (h : a % N α = b % N α) : E.seq a = E.seq b := by
  unfold seq
  congr 2
  exact Fin.ext (congrArg Int.toNat h)

private theorem seq_ne (a : ℤ) : E.seq a ≠ E.seq (a + 1) := by
  intro he
  have e := (Fintype.equivFin (Option α)).symm.injective (E.injective he)
  have hh : (a % N α).toNat = ((a + 1) % N α).toNat := congrArg Fin.val e
  have hn := N_large (α := α)
  have h1 := Int.emod_nonneg a (show (N α : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_nonneg (a + 1) (show (N α : ℤ) ≠ 0 by omega)
  have h3 := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1
    (show (a + 1) % N α = a % N α by omega))
  rw [show a + 1 - a = 1 by omega] at h3
  have := Int.le_of_dvd (by omega) h3
  omega

/-- Each aligned cycle contains every auxiliary letter. -/
private theorem seq_cycle (b : ℤ) (hb : (N α : ℤ) ∣ b) (k : Option α) :
    ∃ a, b ≤ a ∧ a < b + N α ∧ E.seq a = E.letter k := by
  let z := Fintype.equivFin (Option α) k
  have hz : z.val < N α := z.isLt
  refine ⟨b + z.val, by omega, by omega, ?_⟩
  have he : (b + z.val) % N α = z.val := by
    have ht : (z.val : ℤ) % N α = z.val := Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.add_emod, Int.emod_eq_zero_of_dvd hb, zero_add, ht, ht]
  unfold seq
  apply congrArg E.letter
  apply (Fintype.equivFin _).injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext ((congrArg Int.toNat he).trans (Int.toNat_natCast _))

omit [Fintype α] in
/-- One may avoid two forbidden values. -/
private theorem third [Finite α] (x y : FreeGroup α) : ∃ t, E.letter t ≠ x ∧ E.letter t ≠ y := by
  let _ := Fintype.ofFinite α
  by_contra! h
  have h1 : Set.range E.letter ⊆ {x, y} := by
    rintro z ⟨k, rfl⟩
    by_cases hx : E.letter k = x
    · simp [hx]
    · simp [h k hx]
  have h2 := Set.ncard_le_ncard h1 (by simp)
  rw [Set.ncard_range_of_injective E.injective, Nat.card_eq_fintype_card] at h2
  have h3 : ({x, y} : Set (FreeGroup α)).ncard ≤ 2 := by
    by_cases hxy : x = y
    · simp [hxy]
    · exact (Set.ncard_pair hxy).le
  have h4 : 3 ≤ Fintype.card (Option α) := N_large
  omega

end Alphabet

end

end FreeGroup.Ends.BWord

end

/-! ## Assembling the periodic family -/

section

namespace FreeGroup.Ends.BWord.Alphabet

section

variable {α ι : Type} [DecidableEq α] [Fintype α] [Nontrivial α]
  (E : Alphabet α) {K : ℕ}

/-- Distance in blocks at which a cycle is guaranteed. -/
private def bound (α : Type) [Fintype α] := 4 * N α + 8

/-- Period a multiple of twice the alphabet size, with room for a long shift. -/
private def per (α : Type) [Fintype α] : ℤ := (2 * N α : ℤ) * (120 * (2 * bound α + 20))

omit [DecidableEq α] in
private theorem per_large : (120 : ℤ) * (2 * bound α + 20) ≤ per α := by
  have := N_large (α := α)
  unfold per
  exact le_mul_of_one_le_left (by positivity) (by omega)

omit [DecidableEq α] in
private theorem per_pos : 2 < per α := by have := per_large (α := α); omega

omit [DecidableEq α] [Nontrivial α] in
private theorem per_dvd : (N α : ℤ) ∣ per α := dvd_mul_of_dvd_left (dvd_mul_left _ _) _

private theorem seq_shift {a b : ℤ} (h : per α ∣ a - b) : E.seq a = E.seq b :=
  E.seq_eq (Int.emod_eq_emod_iff_emod_sub_eq_zero.2
    (Int.emod_eq_zero_of_dvd (dvd_trans per_dvd h)))

omit [DecidableEq α] in
private theorem cycle_position (i j : ℤ) (h : i + bound α < j) :
    ∃ s : ℤ, (N α : ℤ) ∣ s ∧ i < s ∧ s + N α + 1 < j ∧
      ∀ a, s ≤ a → a < s + N α → ¬per α ∣ a + 1 := by
  let L : ℤ := 2 * N α
  have hn := N_large (α := α)
  have hl : 0 < L := by unfold L; omega
  let s := i + L - i % L
  have hs : L ∣ s := by
    have ht := Int.emod_add_ediv_mul i L
    refine ⟨1 + i / L, ?_⟩
    rw [mul_add, mul_one, mul_comm L (i / L)]
    omega
  have h0 := Int.emod_nonneg i hl.ne'
  have h1 := Int.emod_lt_of_pos i hl
  refine ⟨s, dvd_trans (dvd_mul_left (N α : ℤ) 2) hs, by omega, ?_, ?_⟩
  · unfold bound at h
    dsimp only [s, L] at *
    omega
  · intro a ha ha' he
    have hp : L ∣ per α := dvd_mul_right _ _
    have ht := Int.le_of_dvd (show 0 < a + 1 - s by omega) (dvd_sub (dvd_trans hp he) hs)
    unfold L at ht
    omega

omit [Fintype α] [Nontrivial α] in
private theorem regular_step (R : Ribbon E.w E.cap K) (b : ℤ)
    (hb : R.J b = MulAut.conj (R.y b)) (g : MulAut (FreeGroup α)) :
    g * R.frame (b + 1) = MulAut.conj (((R.grid g).h b) ^ (R.m b + 1)) * (g * R.frame b) := by
  change _ = MulAut.conj (((g * R.frame b) (R.y b)) ^ _) * _
  rw [← _root_.map_pow, Ribbon.rot, R.frame_step, Ribbon.delta, hb, pow_succ, _root_.map_mul,
    mul_assoc]

/-- Matching labels recover the change of coordinates along an ordinary cycle. -/
private theorem recognise (R : Ribbon E.w E.cap K)
    (hR : ∀ a, ¬per α ∣ a + 1 → R.y a = E.seq a ∧ R.J a = MulAut.conj (R.y a))
    (i j : ℤ) (h : i + bound α < j) (f g : MulAut (FreeGroup α))
    (hh : ∀ a, i < a → a + 1 < j → (R.grid f).h a = (R.grid g).h a) : f = g := by
  obtain ⟨s, hs, hi, hj, ho⟩ := cycle_position (α := α) i j h
  have hf : ∀ a, s ≤ a → a < s + N α → ∃ u : MulAut (FreeGroup α),
      f * R.frame a = u * (f * R.frame s) ∧ g * R.frame a = u * (g * R.frame s) := by
    intro a ha ha'
    refine from_le (p := fun b => ∃ u : MulAut (FreeGroup α),
      f * R.frame b = u * (f * R.frame s) ∧ g * R.frame b = u * (g * R.frame s)) ha
      ⟨1, (one_mul _).symm, (one_mul _).symm⟩ ?_
    rintro b hb hb' ⟨u, hu, hu'⟩
    have he := (hR b (ho b hb (by omega))).2
    rw [E.regular_step R b he f, E.regular_step R b he g, hh b (by omega) (by omega), hu, hu']
    exact ⟨_, (mul_assoc _ _ _).symm, (mul_assoc _ _ _).symm⟩
  apply mul_right_cancel (b := R.frame s)
  apply MulEquiv.toMonoidHom_injective
  apply E.w.hom_ext_yy E.i
  intro k
  obtain ⟨a, ha, ha', he⟩ := E.seq_cycle s hs k
  obtain ⟨u, hu, hu'⟩ := hf a ha ha'
  have h0 := hh a (by omega) (by omega)
  change (f * R.frame a) (R.y a) = (g * R.frame a) (R.y a) at h0
  rw [hu, hu', (hR a (ho a ha ha')).1, he] at h0
  exact u.injective h0

/-- The slots at the end of the period are the specified ones; the earlier transitions are fixed
inner automorphisms, independent of the row. -/
private theorem assemble [Countable ι] (e : ι → ℕ) (he : ∀ t, 0 < e t)
    (σ : ι → MulAut (FreeGroup α)) (hs : ∀ t, E.w.Good E.cap (σ t)) :
    ∃ (K : ℕ) (B : Pack E.w E.cap K ι), (∀ t a, e t ∣ (B.line t).m a) ∧
      (∀ t, (B.line t).J (B.period - 1) = σ t) ∧
      ∀ t a, 0 ≤ a → a < B.period - 1 → (B.line t).J a = MulAut.conj (E.seq a) := by
  classical
  obtain ⟨K, hK⟩ := E.uniform
  obtain ⟨m, hlen, hdiv, hper, hcode⟩ := spaced_lengths E.cap K (per α) e he
  choose z hz using fun t => E.third (E.seq (-2)) (σ t (E.seq 0))
  let y := fun t (b : ℤ) => if per α ∣ b + 1 then E.letter (z t) else E.seq b
  let J := fun t (b : ℤ) => if per α ∣ b + 1 then σ t else MulAut.conj (E.seq b)
  have ht : ∀ b : ℤ, per α ∣ b + per α + 1 ↔ per α ∣ b + 1 := by
    intro b
    rw [add_right_comm, dvd_add_self_right]
  have hp : ∀ b : ℤ, E.seq (b + per α) = E.seq b := fun b => E.seq_shift (by
    rw [add_sub_cancel_left])
  have hn : ∀ b : ℤ, per α ∣ b + 1 → ¬per α ∣ b + 1 + 1 := by
    intro b hb h'
    have hd := dvd_sub h' hb
    rw [add_sub_cancel_left] at hd
    have := Int.le_of_dvd (by omega) hd
    have := per_pos (α := α)
    omega
  have hy : ∀ t b, y t b ≠ J t b (y t (b + 1)) := by
    intro t b
    by_cases h : per α ∣ b + 1
    · have heq : E.seq (b + 1) = E.seq 0 := E.seq_shift (by simpa using h)
      simp only [y, J, ite_eq_left h, ite_eq_right (hn b h), heq]
      exact (hz t).2
    have hne : E.seq b ≠ y t (b + 1) := by
      by_cases h' : per α ∣ b + 1 + 1
      · have heq : E.seq b = E.seq (-2) :=
          E.seq_shift (by rw [show b - -2 = b + 1 + 1 by omega]; exact h')
        rw [heq, show y t (b + 1) = E.letter (z t) by simp [y, h']]
        exact (hz t).1.symm
      · simpa [y, h'] using E.seq_ne b
    rw [show y t b = E.seq b by simp [y, h], show J t b = MulAut.conj (E.seq b) by simp [J, h]]
    intro heq
    exact hne ((MulAut.conj (E.seq b)).injective (by simpa using heq))
  let R : ι → Ribbon E.w E.cap K := fun t => {
    y := y t
    m := m t
    J := J t
    length := hlen t
    reg := fun b => by unfold y; split <;> exact hK _
    good := fun b => by
      unfold J
      split
      · exact hs t
      · exact (hK _).good
    diff := hy t }
  have hrep : ∀ t b, (R t).y (b + per α) = (R t).y b := by
    intro t b
    change y t (b + per α) = y t b
    simp only [y, ht, hp]
  let B : Pack E.w E.cap K ι := {
    line := R
    k := bound α
    period := per α
    bound := by unfold bound; omega
    large := per_large
    periodic := by
      intro t b
      have hj : J t (b + per α) = J t b := by simp only [J, ht, hp]
      simp only [Ribbon.delta, hrep]
      change MulAut.conj ((R t).y b ^ m t (b + per α)) * J t (b + per α) = _
      rw [hper, hj]
    repeat_y := hrep
    code := hcode
    recognise := fun t => E.recognise (R t) (fun a ha => by simp [R, y, J, ha]) }
  refine ⟨K, B, hdiv, fun t => ?_, fun t a ha ha' => ?_⟩
  · change J t (per α - 1) = _
    simp [J]
  · change J t a = _
    change a < per α - 1 at ha'
    exact ite_eq_right (fun h => by have := Int.le_of_dvd (by omega) h; omega)

end

end FreeGroup.Ends.BWord.Alphabet

end

/-! ## Prescribed outer classes and finite images -/

section

namespace FreeGroup.Ends.BWord.Alphabet

section

variable {α ι : Type} [DecidableEq α] [Fintype α] [Nontrivial α] (E : Alphabet α)

private def Agree (e : ι → ℕ) (q : ι → FreeGroup α) : Prop :=
  ∀ (H : Type) [Group H] (π : FreeGroup α →* H) (t u : ι),
    (∀ x, π x ^ e t = 1) → (∀ x, π x ^ e u = 1) → π (q t) = π (q u)

omit [Fintype α] [Nontrivial α] [DecidableEq α] in
private theorem times_power {e : ι → ℕ} {q : ι → FreeGroup α} (hq : Agree e q)
    (m : ι → ℕ) (y : ι → FreeGroup α) (hm : ∀ t, e t ∣ m t) :
    Agree e (fun t => q t * y t ^ m t) := by
  intro H _ π t u ht hu
  obtain ⟨a, ha⟩ := hm t
  obtain ⟨b, hb⟩ := hm u
  simp only [ha, hb, _root_.map_mul, _root_.map_pow, pow_mul, ht, hu, one_pow, mul_one]
  exact hq H π t u ht hu

omit [Fintype α] in
private theorem realised [Finite α] [Countable ι] (e : ι → ℕ) (he : ∀ t, 0 < e t)
    (σ : ι → MulAut (FreeGroup α)) (hs : ∀ t, E.w.Good E.cap (σ t)) :
    ∃ (K : ℕ) (B : Pack E.w E.cap K ι) (v : ι → FreeGroup α),
      (∀ t, B.rho t = MulAut.conj (v t) * σ t) ∧ Agree e v := by
  let _ := Fintype.ofFinite α
  obtain ⟨K, B, hd, hj, ho⟩ := E.assemble e he σ hs
  have step : ∀ i, 0 ≤ i → i ≤ B.period - 1 → ∃ q : ι → FreeGroup α,
      (∀ t, (B.line t).frame i = MulAut.conj (q t)) ∧ Agree e q := by
    intro i hi hi'
    refine from_le (p := fun j => ∃ q : ι → FreeGroup α,
        (∀ t, (B.line t).frame j = MulAut.conj (q t)) ∧ Agree e q)
      hi ⟨fun _ => 1, fun t => by rw [Ribbon.frame_zero, _root_.map_one],
        fun _ _ _ _ _ _ _ => rfl⟩ ?_
    rintro j hj0 hji ⟨q, hq, haq⟩
    have ht := times_power haq (fun t => (B.line t).m j) (fun t => (B.line t).y j) (fun t => hd t j)
    refine ⟨fun t => q t * (B.line t).y j ^ (B.line t).m j * E.seq j, fun t => ?_, ?_⟩
    · rw [Ribbon.frame_step, Ribbon.delta, hq, ho t j hj0 (by omega), _root_.map_mul,
        _root_.map_mul, mul_assoc]
    · intro H _ π t u h1 h2
      rw [_root_.map_mul, _root_.map_mul π (_ * _ ^ _) (E.seq j), ht H π t u h1 h2]
  have hp := B.large
  let j := B.period - 1
  obtain ⟨q, hq, haq⟩ := step j (by omega) le_rfl
  refine ⟨K, B, _, ?_, times_power haq (fun t => (B.line t).m j) (fun t => (B.line t).y j)
    (fun t => hd t j)⟩
  intro t
  change (B.line t).frame B.period = _
  have h := (B.line t).frame_step j
  rw [show j + 1 = B.period by omega, hq, Ribbon.delta, show (B.line t).J j = σ t from hj t] at h
  rw [h, _root_.map_mul, mul_assoc]

private abbrev Label (α : Type) := Option (MulAut (FreeGroup α) ⊕ (α × ℕ × Bool))

omit [Nontrivial α] [DecidableEq α] [Fintype α] in
private theorem labels_countable [Finite α] : Countable (Label α) := by
  classical
  have h1 : Function.Surjective (FreeGroup.mk : List (α × Bool) → FreeGroup α) :=
    fun x => ⟨x.toWord, mk_toWord⟩
  have : Countable (FreeGroup α) := h1.countable
  have h2 : Function.Injective (fun g : MulAut (FreeGroup α) => fun i => g (of i)) := by
    intro g h e
    apply MulEquiv.toMonoidHom_injective
    ext i
    exact congrFun e i
  have : Countable (MulAut (FreeGroup α)) := h2.countable
  unfold Label
  infer_instance

private def exponent : Label α → ℕ
  | some (.inr (_, n, _)) => n + 1
  | _ => 1

private def extra (i : α) (b : Bool) : FreeGroup α :=
  if b then E.w.elt * of i else E.w.elt

omit [Fintype α] in
private theorem good_extra [Finite α] (i : α) (b : Bool) :
    E.w.Good E.cap (MulAut.conj (E.extra i b)) := by
  cases b with
  | false =>
    simpa [extra, ← one_eq_mk] using E.good_step (D := []) (by simp)
      (by simp [E.finish, E.start, IsReduced])
  | true =>
    exact E.good_step (D := [(i, true)]) (by simp) (by simp [E.finish, E.start, IsReduced])

omit [Fintype α] in
/-- Spins containing a representative of each outer automorphism and excluding every nontrivial
finite image of the group of inner automorphisms. One nonidentity inner element is protected. -/
private theorem filling [Finite α] :
    ∃ (I : Type) (_ : MulAction (MulAut (FreeGroup α)) I)
      (A : I → Chain E.w) (k : ℕ) (M : I → Subgroup (MulAut (FreeGroup α))),
      Chain.Spins A k M ∧
      (∃ (y : I) (a : FreeGroup α), MulAut.conj a • y = y ∧ MulAut.conj a ∉ M y) ∧
      (∀ φ : MulAut (FreeGroup α), ∃ u, φ * (MulAut.conj u)⁻¹ ∈ ⨆ y, M y) ∧
      ∀ L : Subgroup (FreeGroup α), L.Normal →
        (⨆ y, M y).comap MulAut.conj ≤ L → L.FiniteIndex → L = ⊤ := by
  classical
  have := labels_countable (α := α)
  choose c hc using E.good_outer
  let σ : Label α → MulAut (FreeGroup α)
    | none => MulAut.conj (E.extra E.i false)
    | some (.inl g) => MulAut.conj (c g) * g
    | some (.inr (i, _, b)) => MulAut.conj (E.extra i b)
  have hσ : ∀ t, E.w.Good E.cap (σ t) := by
    rintro (_ | (g | ⟨i, n, b⟩))
    · exact E.good_extra _ _
    · exact hc g
    · exact E.good_extra _ _
  have he : ∀ t : Label α, 0 < exponent t := by
    rintro (_ | (g | ⟨i, n, b⟩)) <;> simp [exponent]
  obtain ⟨K, B, v, hv, ha⟩ := E.realised exponent he σ hσ
  let live := fun t : Label α => t ≠ none
  refine ⟨B.Station, inferInstance, B.axes, B.k, B.M live, B.spins live, ?_, ?_, ?_⟩
  · have h : B.rho none = MulAut.conj (v none * E.extra E.i false) := by
      rw [hv, _root_.map_mul]
    refine ⟨B.origin none, v none * E.extra E.i false, by rw [← h]; exact B.fixed none, ?_⟩
    rw [← h, Pack.M, ite_eq_right (show ¬live (B.origin none).label from fun h => h rfl),
      Subgroup.mem_bot]
    exact B.rho_ne none
  · intro φ
    let t : Label α := some (.inl φ)
    have hm := B.active (live := live) (show live t from by simp [live, t])
    let u := φ⁻¹ (v t * c φ)
    refine ⟨u⁻¹, ?_⟩
    have h : φ u = v t * c φ := by simp [u]
    rw [_root_.map_inv, inv_inv, ← Ribbon.rot, h, _root_.map_mul, mul_assoc]
    rw [hv] at hm
    exact hm
  · intro L hL hsub hfin
    let π := QuotientGroup.mk' L
    let n := Nat.card (FreeGroup α ⧸ L) - 1
    have hcard : n + 1 = Nat.card (FreeGroup α ⧸ L) := Nat.sub_add_cancel Nat.card_pos
    have hkill : ∀ i, π (of i) = 1 := by
      intro i
      let t : Bool → Label α := fun b => some (.inr (i, n, b))
      have hm : ∀ b, π (v (t b) * E.extra i b) = 1 := by
        intro b
        have ha' := B.active (live := live) (show live (t b) from by simp [live, t])
        rw [hv] at ha'
        apply (QuotientGroup.eq_one_iff _).2
        apply hsub
        rw [Subgroup.mem_comap, _root_.map_mul]
        exact ha'
      have hx : ∀ b x, π x ^ exponent (t b) = 1 := by
        intro b x
        change π x ^ (n + 1) = 1
        rw [hcard]
        exact pow_card_eq_one'
      have heq := ha _ π (t true) (t false) (hx true) (hx false)
      have h0 := hm false
      have h1 := hm true
      simp only [extra, Bool.false_eq_true, ite_false, _root_.map_mul] at h0
      simp only [extra, ite_true, _root_.map_mul, heq, ← mul_assoc, h0, one_mul] at h1
      exact h1
    have ht : π = 1 := by ext i; exact hkill i
    exact (Subgroup.eq_top_iff' L).2 fun x => (QuotientGroup.eq_one_iff x).1
      (show π x = 1 by rw [ht]; rfl)

end

end FreeGroup.Ends.BWord.Alphabet

end

/-! ## The characteristic quotient -/

namespace MathlibExt.GroupTheory.FreeGroupCharacteristicSimpleQuotientKourovka6Problem45Wanted

/-- Kourovka 6.45 (J. Wiegold): for every `n ≥ 2` the free group of rank `n` has a characteristic
subgroup `N` with `F ⧸ N` infinite and simple. -/
@[expose] public def freeGroupInfiniteSimpleCharacteristicQuotient : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ (N : Subgroup (FreeGroup (Fin n))) (_ : N.Normal), N.Characteristic ∧
    Infinite (FreeGroup (Fin n) ⧸ N) ∧ IsSimpleGroup (FreeGroup (Fin n) ⧸ N)

/-
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 6.45 (J. Wiegold). UnsolvedMath record
UM-00700388 (`KOU-6.45`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

-- A proper normal subgroup of a finitely generated group lies in a maximal one.
private theorem exists_maximal_normal {G : Type*} [Group G] [Group.FG G] (M₀ : Subgroup G)
    [hM₀ : M₀.Normal] (hne : M₀ ≠ ⊤) :
    ∃ K : Subgroup G, K.Normal ∧ M₀ ≤ K ∧ K ≠ ⊤ ∧
      ∀ L : Subgroup G, L.Normal → K ≤ L → L ≠ ⊤ → L = K := by
  classical
  obtain ⟨-, S, -, hS⟩ := (Group.fg_iff' (G := G)).1 inferInstance
  obtain ⟨K, hMK, hK⟩ := zorn_le_nonempty₀ {K : Subgroup G | K.Normal ∧ K ≠ ⊤} (by
    intro c hc hchain y hy
    refine ⟨sSup c, ⟨?_, ?_⟩, fun z hz => le_sSup hz⟩
    · refine ⟨fun g hg h => ?_⟩
      rw [Subgroup.mem_sSup_of_directedOn ⟨y, hy⟩ hchain.directedOn] at hg ⊢
      obtain ⟨L, hL, hgL⟩ := hg
      exact ⟨L, hL, (hc hL).1.conj_mem g hgL h⟩
    · intro htop
      have hmem : ∀ s ∈ S, ∃ L ∈ c, s ∈ L := fun s _ =>
        (Subgroup.mem_sSup_of_directedOn ⟨y, hy⟩ hchain.directedOn).1 (htop ▸ Subgroup.mem_top s)
      have hbound : ∀ T : Finset G, T ⊆ S → ∃ L ∈ c, ∀ s ∈ T, s ∈ L := by
        intro T
        induction T using Finset.induction_on with
        | empty => exact fun _ => ⟨y, hy, by simp⟩
        | insert a T _ ih =>
          intro hT
          obtain ⟨L₁, h₁, h₁'⟩ := ih ((Finset.subset_insert a T).trans hT)
          obtain ⟨L₂, h₂, h₂'⟩ := hmem a (hT (Finset.mem_insert_self a T))
          rcases hchain.total h₁ h₂ with h | h
          · refine ⟨L₂, h₂, fun s hs => ?_⟩
            rcases Finset.mem_insert.1 hs with rfl | hs
            · exact h₂'
            · exact h (h₁' s hs)
          · refine ⟨L₁, h₁, fun s hs => ?_⟩
            rcases Finset.mem_insert.1 hs with rfl | hs
            · exact h h₂'
            · exact h₁' s hs
      obtain ⟨L, hL, hSL⟩ := hbound S subset_rfl
      exact (hc hL).2 (top_le_iff.1 (hS ▸ (Subgroup.closure_le L).2 fun s hs => hSL s hs)))
    M₀ ⟨hM₀, hne⟩
  exact ⟨K, hK.prop.1, hMK, hK.prop.2, fun L hL hKL hLt => (hK.eq_of_le ⟨hL, hLt⟩ hKL).symm⟩

-- Reduction: a proper normal subgroup modulo which every automorphism is inner and which lies in
-- no proper normal subgroup of finite index yields the required characteristic subgroup.
private theorem exists_of_inner {n : ℕ} (M₀ : Subgroup (FreeGroup (Fin n))) [M₀.Normal]
    (hne : M₀ ≠ ⊤)
    (hin : ∀ φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n), ∃ u, ∀ g, φ g * (u * g * u⁻¹)⁻¹ ∈ M₀)
    (hfin : ∀ K : Subgroup (FreeGroup (Fin n)), K.Normal → M₀ ≤ K → K.FiniteIndex → K = ⊤) :
    ∃ (N : Subgroup (FreeGroup (Fin n))) (_ : N.Normal), N.Characteristic ∧
      Infinite (FreeGroup (Fin n) ⧸ N) ∧ IsSimpleGroup (FreeGroup (Fin n) ⧸ N) := by
  obtain ⟨K, hKn, hMK, hKt, hKmax⟩ := exists_maximal_normal M₀ hne
  refine ⟨K, hKn, ?_, ?_, ?_⟩
  · refine Subgroup.characteristic_iff_comap_eq.2 fun φ => ?_
    obtain ⟨u, hu⟩ := hin φ
    ext g
    have h : φ g ∈ K ↔ u * g * u⁻¹ ∈ K := by
      have h1 : φ g = (φ g * (u * g * u⁻¹)⁻¹) * (u * g * u⁻¹) := (inv_mul_cancel_right _ _).symm
      rw [h1]
      exact Subgroup.mul_mem_cancel_left K (hMK (hu g))
    change φ g ∈ K ↔ g ∈ K
    rw [h]
    exact ⟨fun hh => by simpa [mul_assoc] using hKn.conj_mem _ hh u⁻¹,
      fun hh => hKn.conj_mem _ hh u⟩
  · by_contra hinf
    rw [not_infinite_iff_finite] at hinf
    exact hKt (hfin K hKn hMK (Subgroup.finiteIndex_of_finite_quotient))
  · refine { exists_pair_ne := ?_, eq_bot_or_eq_top_of_normal := fun L hL => ?_ }
    · obtain ⟨g, hg⟩ := not_forall.1 fun h => hKt ((Subgroup.eq_top_iff' K).2 h)
      exact ⟨QuotientGroup.mk g, 1, fun h => hg ((QuotientGroup.eq_one_iff g).1 h)⟩
    · by_cases hLt : L.comap (QuotientGroup.mk' K) = ⊤
      · right
        rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) L, hLt,
          ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective K)]
      · left
        have := hKmax _ (hL.comap _) (by
          intro x hx
          simp [Subgroup.mem_comap, (QuotientGroup.eq_one_iff x).2 hx]) hLt
        rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) L, this]
        exact QuotientGroup.map_mk'_self K

open FreeGroup.Ends FreeGroup.Ends.BWord

private theorem exists_spins (n : ℕ) (hn : 2 ≤ n) :
    ∃ (w : BWord (Fin n)) (I : Type) (_ : MulAction (MulAut (FreeGroup (Fin n))) I)
      (A : I → Chain w) (k : ℕ) (M : I → Subgroup (MulAut (FreeGroup (Fin n)))),
      Chain.Spins A k M ∧
      (∃ (y : I) (a : FreeGroup (Fin n)), MulAut.conj a • y = y ∧ MulAut.conj a ∉ M y) ∧
      (∀ φ : MulAut (FreeGroup (Fin n)), ∃ u, φ * (MulAut.conj u)⁻¹ ∈ ⨆ y, M y) ∧
      ∀ K : Subgroup (FreeGroup (Fin n)), K.Normal →
        (⨆ y, M y).comap MulAut.conj ≤ K → K.FiniteIndex → K = ⊤ := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin n)
  obtain ⟨w, hs, hf, hi, hj⟩ := exists_bword hij
  exact ⟨w, (⟨w, i, j, hij, hs, hf, hi, hj⟩ : Alphabet (Fin n)).filling⟩

private theorem inner_of_cover {F : Type} [Group F] (N : Subgroup (MulAut F)) [N.Normal]
    (h : ∀ φ : MulAut F, ∃ u, φ * (MulAut.conj u)⁻¹ ∈ N) :
    ∀ φ : F ≃* F, ∃ u, ∀ g, φ g * (u * g * u⁻¹)⁻¹ ∈ N.comap MulAut.conj := by
  intro φ
  obtain ⟨u, hu⟩ := h φ
  let π := QuotientGroup.mk' N
  have he : π φ = π (MulAut.conj u) := by
    apply mul_inv_eq_one.mp
    rw [← map_inv, ← map_mul]
    exact (QuotientGroup.eq_one_iff _).2 hu
  have hc : ∀ (σ : MulAut F) g, MulAut.conj (σ g) = σ * MulAut.conj g * σ⁻¹ := by
    intro σ g
    ext x
    simp [MulAut.mul_apply]
  refine ⟨u, fun g => ?_⟩
  change MulAut.conj (φ g * ((MulAut.conj u) g)⁻¹) ∈ N
  apply (QuotientGroup.eq_one_iff _).1
  change π (MulAut.conj (φ g * ((MulAut.conj u) g)⁻¹)) = 1
  rw [map_mul, map_inv, hc, hc, map_mul, map_inv, map_mul, map_mul, map_mul, map_mul,
    map_inv, map_inv, he, mul_inv_cancel]

private theorem exists_inner (n : ℕ) (hn : 2 ≤ n) :
    ∃ (M₀ : Subgroup (FreeGroup (Fin n))) (_ : M₀.Normal), M₀ ≠ ⊤ ∧
      (∀ φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n), ∃ u, ∀ g, φ g * (u * g * u⁻¹)⁻¹ ∈ M₀) ∧
      ∀ K : Subgroup (FreeGroup (Fin n)), K.Normal → M₀ ≤ K → K.FiniteIndex → K = ⊤ := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨w, I, _, A, k, M, S, ⟨y, a, ha, ha'⟩, hc, hf⟩ := exists_spins n hn
  let N := ⨆ y, M y
  have : N.Normal := by
    refine ⟨fun b hb g => ?_⟩
    have hN : N ≤ N.comap (MulAut.conj g).toMonoidHom := by
      refine iSup_le fun i x hx => ?_
      exact (le_iSup M (g • i)) (S.conj g i x hx)
    exact hN hb
  refine ⟨N.comap MulAut.conj, inferInstance, ?_, inner_of_cover N hc, hf⟩
  intro he
  have hmem : a ∈ N.comap MulAut.conj := by rw [he]; exact Subgroup.mem_top _
  exact ha' (S.stabilizer y _ hmem ha)

/-- **Infinite simple characteristic quotients of free groups.**

For every $n \ge 2$, the free group $F_n$ of rank $n$ has a characteristic subgroup $N$ such
that $F_n/N$ is infinite and simple. This answers Problem 6.45 (J. Wiegold) of the Kourovka
Notebook affirmatively. The proof is formalized here.

Source: *Unsolved Problems in Group Theory: The Kourovka Notebook*, Problem 6.45. For the
resolution, see R. Coulon and F. Fournier-Facio, *Infinite simple characteristic quotients*,
arXiv:2312.11684, Theorem 1.1 (Corollary 4.2) (not read; unverified),
https://arxiv.org/abs/2312.11684. -/
public theorem freeGroupInfiniteSimpleCharacteristicQuotient_holds :
    freeGroupInfiniteSimpleCharacteristicQuotient := by
  intro n hn
  obtain ⟨M₀, _, hne, hin, hfin⟩ := exists_inner n hn
  exact exists_of_inner M₀ hne hin hfin

end MathlibExt.GroupTheory.FreeGroupCharacteristicSimpleQuotientKourovka6Problem45Wanted
