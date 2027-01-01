/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BoundedBurnside.Relators
public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.Scheme
import Mathlib.Tactic

/-!
# Stages of exponent `2 ^ k`

Groups with a left-invariant hyperbolic pseudometric used as the stages of the construction for
exponent `2 ^ k`. The class of a short loxodromic element `h` is the subgroup `elemOf h` of the
elements normalising a power of `h` up to sign.

Unlike an odd-exponent class, `elemOf h` can contain elements inverting a power of `h`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ]

/-- Conjugating a subgroup by one of its elements gives the subgroup. -/
theorem conjS_eq_of_mem {F : Subgroup Γ} {s : Γ} (hs : s ∈ F) : conjS s F = F :=
  Subgroup.conj_smul_eq_self_of_mem hs

/-- The elements fixing or inverting some positive power of `h` by conjugation. -/
def elemOf (h : Γ) : Subgroup Γ where
  carrier := {g | ∃ m : ℕ, 0 < m ∧ (g * h ^ m * g⁻¹ = h ^ m ∨ g * h ^ m * g⁻¹ = (h ^ m)⁻¹)}
  one_mem' := ⟨1, one_pos, Or.inl (by simp)⟩
  mul_mem' := by
    rintro a b ⟨m₁, hm₁, ha⟩ ⟨m₂, hm₂, hb⟩
    refine ⟨m₂ * m₁, Nat.mul_pos hm₂ hm₁, ?_⟩
    have hb' : b * h ^ (m₂ * m₁) * b⁻¹ = h ^ (m₂ * m₁) ∨
        b * h ^ (m₂ * m₁) * b⁻¹ = (h ^ (m₂ * m₁))⁻¹ := by
      rcases hb with hb | hb
      · left; rw [pow_mul, ← conj_pow, hb]
      · right; rw [pow_mul, ← conj_pow, hb, inv_pow]
    have ha' : ∀ s : ℤ, a * (h ^ m₁) ^ s * a⁻¹ = (h ^ m₁) ^ s ∨
        a * (h ^ m₁) ^ s * a⁻¹ = (h ^ m₁) ^ (-s) := by
      intro s
      rcases ha with ha | ha
      · left; rw [← conj_zpow, ha]
      · right; rw [← conj_zpow, ha, inv_zpow', zpow_neg]
    have e1 : h ^ (m₂ * m₁) = (h ^ m₁) ^ (m₂ : ℤ) := by
      rw [zpow_natCast, ← pow_mul, mul_comm]
    rcases hb' with hb' | hb'
    · rcases ha' m₂ with h1 | h1
      · left
        calc a * b * h ^ (m₂ * m₁) * (a * b)⁻¹ = a * (b * h ^ (m₂ * m₁) * b⁻¹) * a⁻¹ := by group
          _ = h ^ (m₂ * m₁) := by rw [hb', e1, h1]
      · right
        calc a * b * h ^ (m₂ * m₁) * (a * b)⁻¹ = a * (b * h ^ (m₂ * m₁) * b⁻¹) * a⁻¹ := by group
          _ = (h ^ (m₂ * m₁))⁻¹ := by rw [hb', e1, h1, zpow_neg]
    · rcases ha' (-(m₂ : ℤ)) with h1 | h1
      · right
        calc a * b * h ^ (m₂ * m₁) * (a * b)⁻¹ = a * (b * h ^ (m₂ * m₁) * b⁻¹) * a⁻¹ := by group
          _ = (h ^ (m₂ * m₁))⁻¹ := by rw [hb', e1, ← zpow_neg, h1]
      · left
        calc a * b * h ^ (m₂ * m₁) * (a * b)⁻¹ = a * (b * h ^ (m₂ * m₁) * b⁻¹) * a⁻¹ := by group
          _ = h ^ (m₂ * m₁) := by rw [hb', e1, ← zpow_neg, h1, neg_neg]
  inv_mem' := by
    rintro a ⟨m, hm, ha⟩
    refine ⟨m, hm, ?_⟩
    rw [inv_inv]
    rcases ha with ha | ha
    · left
      have k := congrArg (fun z => a⁻¹ * z * a) ha
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at k
      rw [mul_assoc]; exact k.symm
    · right
      have k := congrArg (fun z => a⁻¹ * z * a) ha
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at k
      have k2 := congrArg (·⁻¹) k
      simp only [inv_inv, mul_inv_rev] at k2
      exact k2.symm

/-- An element lies in its own `elemOf`. -/
theorem mem_elemOf_self (h : Γ) : h ∈ elemOf h := ⟨1, one_pos, Or.inl (by group)⟩

variable {d : Γ → Γ → ℝ}

/-- Being on an axis of `g` is unchanged by an element that fixes or inverts `g`. -/
theorem OnAx.normalize {δ s : ℝ} (H : LHyp d δ) {g p u : Γ} (h : OnAx d s g p)
    (hu : u * g * u⁻¹ = g ∨ u * g * u⁻¹ = g⁻¹) : OnAx d s g (u * p) := by
  have key : ∀ k : ℕ, d (u * p) (g ^ k * (u * p)) = d p (g ^ k * p) := by
    intro k
    rcases hu with hu | hu
    · have hc : g ^ k * u = u * g ^ k := by
        have := congrArg (· ^ k) hu
        simp only [conj_pow] at this
        calc g ^ k * u = (u * g ^ k * u⁻¹) * u := by rw [this]
          _ = u * g ^ k := by group
      rw [← mul_assoc, hc, mul_assoc, H.inv]
    · have hc : g ^ k * u = u * (g ^ k)⁻¹ := by
        have := congrArg (· ^ k) hu
        simp only [conj_pow, inv_pow] at this
        calc g ^ k * u = ((u * (g ^ k)⁻¹ * u⁻¹)⁻¹)⁻¹ * u := by
              rw [show (u * (g ^ k)⁻¹ * u⁻¹)⁻¹ = u * g ^ k * u⁻¹ by group, this, inv_inv]
          _ = u * (g ^ k)⁻¹ := by group
      rw [← mul_assoc, hc, mul_assoc, H.inv]
      have := H.inv (g ^ k) ((g ^ k)⁻¹ * p) p
      rw [mul_inv_cancel_left] at this
      rw [this, H.hyp.symm]
  have k1 := key 1
  rw [pow_one] at k1
  exact ⟨by rw [k1]; exact h.far, by rw [k1, key 2]; exact h.line⟩

namespace EStage

variable {n : ℕ} {L Δ τ : ℝ}

/-- In an `EStage` with `0 < n` and `0 < τ`, if `t h t⁻¹` commutes with `h`, then `t` fixes or
inverts some positive power of `h` by conjugation. -/
private theorem conj_mem_elemOf (hS : EStage n L Δ τ d) (hn : 0 < n) (hτ : 0 < τ) {h t : Γ}
    (ht : Commute (t * h * t⁻¹) h) : t ∈ elemOf h := by
  have H := hS.lhyp
  set h' := t * h * t⁻¹ with hh'
  obtain ⟨c, hc⟩ := Stage.exists_norm H h
  have hc' : Stage.Norm d h' c := hc.conj H t
  obtain ⟨a, ha⟩ := Stage.exists_norm H (h' * h)
  obtain ⟨b, hb⟩ := Stage.exists_norm H (h'⁻¹ * h)
  have ha0 := ha.nonneg H
  have hb0 := hb.nonneg H
  obtain ⟨f₁, -⟩ := Stage.norm_four H ht ha hb hc' hc
  have k1 : Commute (h' * h) (h'⁻¹ * h) :=
    ((Commute.refl h').inv_right.mul_right ht).mul_left
      ((ht.symm.inv_right).mul_right (Commute.refl h))
  have e1 : h' * h * (h'⁻¹ * h) = h ^ 2 := by
    rw [mul_assoc, ← mul_assoc h, ht.symm.inv_right.eq, pow_two]
    group
  have e2 : (h' * h)⁻¹ * (h'⁻¹ * h) = h'⁻¹ ^ 2 := by
    rw [mul_inv_rev, mul_assoc, ← mul_assoc h'⁻¹ h'⁻¹ h, ← pow_two,
      ((ht.inv_left).pow_left 2).eq, inv_mul_cancel_left]
  obtain ⟨f₂, -⟩ := Stage.norm_four H k1 (by rw [e1]; exact hc.sq)
    (by rw [e2]; exact (hc'.inv H).sq) ha hb
  rw [max_self] at f₁
  have hcase : a = 0 ∨ b = 0 := by
    rcases le_total (2 * a) (2 * b) with h3 | h3
    · rw [max_eq_right h3] at f₂
      left; linarith
    · rw [max_eq_left h3] at f₂
      right; linarith
  -- an element of stable norm `0` is `n`-torsion
  have tors : ∀ {g : Γ} {e : ℝ}, Stage.Norm d g e → e = 0 → g ^ n = 1 := by
    intro g e hg he
    rcases hS.lox g with h1 | h1
    · exact h1
    · exact absurd (he ▸ hg.ge h1) (not_le.2 hτ)
  refine ⟨n, hn, ?_⟩
  rcases hcase with h0 | h0
  · right
    have h1 := tors ha h0
    rw [ht.mul_pow, conj_pow] at h1
    exact eq_inv_of_mul_eq_one_left h1
  · left
    have h1 := tors hb h0
    rw [(ht.inv_left).mul_pow, inv_pow, conj_pow] at h1
    exact inv_mul_eq_one.1 h1

end EStage

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ : ℝ}

/-- The separation of the scales of a stage of exponent `n`. -/
structure EConst (n : ℕ) (L Δ τ : ℝ) : Prop where
  pos : 0 < n
  L_ge : 10000 ≤ L
  Δ_ge : 1000 * L ≤ Δ
  τ_pos : 0 < τ
  tube : ∃ I : ℕ, 104 * I ≤ L ∧ 11 * L < 2 ^ I * τ

/-- A class: `elemOf h` for an element `h` of displacement at most `L` somewhere whose `n`-th power
is nontrivial. -/
def IsEClass (d : Γ → Γ → ℝ) (n : ℕ) (L : ℝ) (E : Subgroup Γ) : Prop :=
  ∃ h p : Γ, d p (h * p) ≤ L ∧ h ^ n ≠ 1 ∧ E = elemOf h

/-- Canonical structure of a subgroup: a map to `D_∞` hitting the unit translation and a map to a
tame group, jointly injective. -/
def IsCanonical (n : ℕ) (E : Subgroup Γ) : Prop :=
  ∃ θ : E →* DihedralGroup 0, (∃ t, θ t = DihedralGroup.r 1) ∧
    ∃ (P : Type) (_ : Group P) (ψ : E →* P), IsTame n P ∧ ∀ f, θ f = 1 → ψ f = 1 → f = 1

namespace EStage

/-- In an `EStage`, `h ^ n ≠ 1` gives `τ * m ≤ d q (h ^ m * q)` for all points `q` and natural
`m`. -/
theorem lox_of_ne (hS : EStage n L Δ τ d) {h : Γ} (hh : h ^ n ≠ 1) (q : Γ) (m : ℕ) :
    τ * m ≤ d q (h ^ m * q) :=
  (hS.lox h).resolve_left hh q m

/-- A power of a loxodromic element of small displacement has an axis point nearby. -/
theorem exists_axis_pt (hS : EStage n L Δ τ d) (hC : EConst n L Δ τ) {h p : Γ} (hh : h ^ n ≠ 1)
    (hp : d p (h * p) ≤ 10 * L) :
    ∃ (i : ℕ) (p' : Γ), OnAx d 40 (h ^ i) p' ∧ d p p' ≤ 6 * L := by
  obtain ⟨I, hI1, hI2⟩ := hC.tube
  obtain ⟨i, p', h1, h2⟩ := exists_onAx hS.lhyp hS.geo (hS.lox_of_ne hh p) hp (I := I)
    (by linarith)
  exact ⟨_, p', h1, by linarith [hC.L_ge]⟩

end EStage

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ : ℝ}

/-- A full stage of exponent `n`: the parity-free conditions, the even overlap condition (an
element nearly fixing two far points together with a loxodromic one normalises a power of it up to
sign), the canonical structure of the classes, and two short elements lying in no common class. -/
structure EStageFull (n : ℕ) (L Δ τ : ℝ) (d : Γ → Γ → ℝ) : Prop extends EStage n L Δ τ d where
  overlapE : ∀ g h x y : Γ, d x (g * x) ≤ 10 * L → d y (g * y) ≤ 10 * L →
    d x (h * x) ≤ 10 * L → d y (h * y) ≤ 10 * L → Δ ≤ d x y → h ^ n ≠ 1 → g ∈ elemOf h
  canon : ∀ E : Subgroup Γ, IsEClass d n L E → IsCanonical n E
  nonelem : ∃ a b : Γ, d 1 a ≤ 1 ∧ d 1 b ≤ 1 ∧ ∀ E : Subgroup Γ, IsEClass d n L E → a ∉ E ∨ b ∉ E

namespace EStageFull

/-- The axis points of the positive powers of `w`. -/
def eax (d : Γ → Γ → ℝ) (w : Γ) : Set Γ := {p | ∃ j : ℕ, 0 < j ∧ OnAx d 40 (w ^ j) p}

/-- An element fixing or inverting `w` by conjugation maps `eax d w` into itself. -/
theorem eax_mul (hS : EStageFull n L Δ τ d) {w s p : Γ} (hp : p ∈ eax d w)
    (hs : s * w * s⁻¹ = w ∨ s * w * s⁻¹ = w⁻¹) : s * p ∈ eax d w := by
  obtain ⟨j, hj, h1⟩ := hp
  refine ⟨j, hj, OnAx.normalize hS.lhyp h1 ?_⟩
  rcases hs with hs | hs
  · left; rw [← conj_pow, hs]
  · right; rw [← conj_pow, hs, inv_pow]

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ : ℝ}

/-- `elemOf` of a positive power is contained in `elemOf`. -/
private theorem elemOf_pow_le (h : Γ) {k : ℕ} (hk : 0 < k) : elemOf (h ^ k) ≤ elemOf h := by
  rintro g ⟨m, hm, hg⟩
  refine ⟨k * m, Nat.mul_pos hk hm, ?_⟩
  rw [pow_mul]
  exact hg

/-- `elemOf` is contained in `elemOf` of a power. -/
private theorem le_elemOf_pow (h : Γ) (k : ℕ) : elemOf h ≤ elemOf (h ^ k) := by
  rintro g ⟨m, hm, hg⟩
  refine ⟨m, hm, ?_⟩
  rw [← pow_mul, mul_comm, pow_mul]
  rcases hg with hg | hg
  · left; rw [← conj_pow, hg]
  · right; rw [← conj_pow, hg, inv_pow]

/-- `elemOf` of a positive power is `elemOf`. -/
private theorem elemOf_pow (h : Γ) {k : ℕ} (hk : 0 < k) : elemOf (h ^ k) = elemOf h :=
  le_antisymm (elemOf_pow_le h hk) (le_elemOf_pow h k)

namespace EStage

/-- In an `EStage` with `0 < n` and `0 < τ`, if `t h t⁻¹` normalises a power of `h` up to sign, so
does `t`. -/
theorem mem_elemOf_of_conj (hS : EStage n L Δ τ d) (hn : 0 < n) (hτ : 0 < τ) {h t : Γ}
    (ht : t * h * t⁻¹ ∈ elemOf h) : t ∈ elemOf h := by
  obtain ⟨m, hm, hu⟩ := ht
  set u := t * h * t⁻¹
  have hc : Commute (u ^ 2) (h ^ m) := by
    rcases hu with hu | hu
    · have : u * h ^ m = h ^ m * u := by
        calc u * h ^ m = (u * h ^ m * u⁻¹) * u := by group
          _ = h ^ m * u := by rw [hu]
      exact (Commute.pow_left this 2)
    · have h1 : u * h ^ m = (h ^ m)⁻¹ * u := by
        calc u * h ^ m = (u * h ^ m * u⁻¹) * u := by group
          _ = (h ^ m)⁻¹ * u := by rw [hu]
      have h2' : u * (h ^ m)⁻¹ * u⁻¹ = h ^ m := by
        rw [show u * (h ^ m)⁻¹ * u⁻¹ = (u * h ^ m * u⁻¹)⁻¹ by group, hu, inv_inv]
      have h2 : u * (h ^ m)⁻¹ = h ^ m * u := by
        calc u * (h ^ m)⁻¹ = (u * (h ^ m)⁻¹ * u⁻¹) * u := by group
          _ = h ^ m * u := by rw [h2']
      change u ^ 2 * h ^ m = h ^ m * u ^ 2
      rw [pow_two, mul_assoc, h1, ← mul_assoc, h2, mul_assoc]
  set g := h ^ (2 * m)
  have hg : Commute (t * g * t⁻¹) g := by
    have e : t * g * t⁻¹ = (u ^ 2) ^ m := by
      simp only [g, u]
      rw [← pow_mul, conj_pow]
    rw [e]
    have : g = (h ^ m) ^ 2 := by simp only [g]; rw [← pow_mul, mul_comm]
    rw [this]
    exact (hc.pow_left m).pow_right 2
  have := hS.conj_mem_elemOf hn hτ hg
  exact elemOf_pow_le h (by omega) this

end EStage

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

variable {Γ : Type*} [Group Γ] {n : ℕ}

/-- `elemOf` of the inverse is `elemOf`. -/
theorem elemOf_inv (h : Γ) : elemOf h⁻¹ = elemOf h := by
  have key : ∀ x : Γ, elemOf x⁻¹ ≤ elemOf x := by
    intro x g ⟨m, hm, hg⟩
    refine ⟨m, hm, ?_⟩
    rw [inv_pow] at hg
    rcases hg with hg | hg
    · left
      calc g * x ^ m * g⁻¹ = (g * (x ^ m)⁻¹ * g⁻¹)⁻¹ := by group
        _ = x ^ m := by rw [hg, inv_inv]
    · right
      calc g * x ^ m * g⁻¹ = (g * (x ^ m)⁻¹ * g⁻¹)⁻¹ := by group
        _ = (x ^ m)⁻¹ := by rw [hg, inv_inv]
  exact le_antisymm (key h) (by simpa using key h⁻¹)

/-- In a canonical subgroup, elements with the same image in `D_∞` have the same `n`-th power. -/
theorem IsCanonical.pow_eq_of_theta {E : Subgroup Γ} {θ : E →* DihedralGroup 0} {P : Type*}
    [Group P] {ψ : E →* P} (hP : IsTame n P) (hψ : ∀ f, θ f = 1 → ψ f = 1 → f = 1) {x y : E}
    (h : θ x = θ y) : x ^ n = y ^ n := by
  have := hψ (x ^ n * (y ^ n)⁻¹) (by rw [map_mul, map_inv, map_pow, map_pow, h, mul_inv_cancel])
    (by rw [map_mul, map_inv, map_pow, map_pow, hP.pow_eq_one, hP.pow_eq_one, mul_inv_cancel])
  exact mul_inv_eq_one.1 this

/-- **Commensurability in a canonical subgroup.** For `0 < n`, two elements of infinite order of a
canonical subgroup have powers that are equal or inverse. -/
theorem IsCanonical.commensurable {E : Subgroup Γ} (hE : IsCanonical n E) {g h : Γ} (hg : g ∈ E)
    (hh : h ∈ E) (hgo : ∀ k : ℕ, 0 < k → g ^ k ≠ 1) (hho : ∀ k : ℕ, 0 < k → h ^ k ≠ 1)
    (hn : 0 < n) : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (g ^ a = h ^ b ∨ g ^ a = (h ^ b)⁻¹) := by
  obtain ⟨θ, -, P, _, ψ, hP, hψ⟩ := hE
  have rot : ∀ {x : Γ} (hx : x ∈ E), (∀ k : ℕ, 0 < k → x ^ k ≠ 1) →
      ∃ k : ℤ, k ≠ 0 ∧ θ ⟨x, hx⟩ = DihedralGroup.r (Int.cast k : ZMod 0) := by
    intro x hx hxo
    rcases hθ : θ ⟨x, hx⟩ with k | k
    · refine ⟨zint k, ?_, ?_⟩
      · intro hk0
        have hk : k = 0 := zint_injective (hk0.trans (map_zero zint).symm)
        rw [hk, DihedralGroup.r_zero] at hθ
        have := IsCanonical.pow_eq_of_theta hP hψ (hθ.trans (map_one θ).symm)
        rw [one_pow] at this
        exact hxo n hn (by simpa using congrArg Subtype.val this)
      · exact congrArg DihedralGroup.r (ZMod.intCast_zmod_cast k).symm
    · exfalso
      have h2 : θ (⟨x, hx⟩ ^ 2) = θ 1 := by
        rw [map_pow, hθ, pow_two, DihedralGroup.sr_mul_self, map_one]
      have := IsCanonical.pow_eq_of_theta hP hψ h2
      rw [one_pow, ← pow_mul] at this
      exact hxo (2 * n) (by omega) (by simpa using congrArg Subtype.val this)
  obtain ⟨k, hk0, hk⟩ := rot hg hgo
  obtain ⟨l, hl0, hl⟩ := rot hh hho
  have hθe : θ (⟨g, hg⟩ ^ l) = θ (⟨h, hh⟩ ^ k) := by
    rw [map_zpow, map_zpow, hk, hl]
    simp only [DihedralGroup.r_zpow]
    congr 1
    ring
  have he := IsCanonical.pow_eq_of_theta hP hψ hθe
  have he' : g ^ (l * n) = h ^ (k * n) := by
    have := congrArg Subtype.val he
    simp only [SubgroupClass.coe_pow, Subgroup.coe_zpow] at this
    rw [zpow_mul, zpow_mul]
    simpa [zpow_natCast] using this
  set A := l * (n : ℤ) with hA
  set B := k * (n : ℤ) with hB
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hA0 : A ≠ 0 := mul_ne_zero hl0 hn'
  have hB0 : B ≠ 0 := mul_ne_zero hk0 hn'
  have pos_or_neg : ∀ {C : ℤ}, C ≠ 0 → ∀ x : Γ,
      x ^ C = x ^ C.natAbs ∨ x ^ C = (x ^ C.natAbs)⁻¹ := by
    intro C hC x
    rcases Int.natAbs_eq C with e | e
    · left; conv_lhs => rw [e]
      exact zpow_natCast x _
    · right; conv_lhs => rw [e]
      rw [zpow_neg, zpow_natCast]
  refine ⟨A.natAbs, B.natAbs, Int.natAbs_pos.2 hA0, Int.natAbs_pos.2 hB0, ?_⟩
  rcases pos_or_neg hA0 g with ea | ea <;> rcases pos_or_neg hB0 h with eb | eb
  · left; rw [← ea, ← eb]; exact he'
  · right; rw [← ea, ← eb]; exact he'
  · right
    have : (g ^ A)⁻¹ = (h ^ B)⁻¹ := by rw [he']
    rw [ea, inv_inv, eb] at this
    exact this
  · left
    have : (g ^ A)⁻¹ = (h ^ B)⁻¹ := by rw [he']
    rw [ea, inv_inv, eb, inv_inv] at this
    exact this

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ : ℝ}

/-- Commensurable elements have the same `elemOf`. -/
theorem elemOf_eq_of_pow {g h : Γ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h1 : g ^ a = h ^ b ∨ g ^ a = (h ^ b)⁻¹) : elemOf g = elemOf h := by
  rw [← elemOf_pow g ha, ← elemOf_pow h hb]
  rcases h1 with e | e
  · rw [e]
  · rw [e, elemOf_inv]

namespace EStage

/-- A loxodromic element has infinite order. -/
theorem pow_ne_one_of_lox (hS : EStage n L Δ τ d) (hτ : 0 < τ) {h : Γ} (hh : h ^ n ≠ 1) :
    ∀ k : ℕ, 0 < k → h ^ k ≠ 1 := by
  intro k hk e
  have := hS.lox_of_ne hh 1 k
  rw [e, one_mul, hS.lhyp.hyp.self] at this
  have : (0 : ℝ) < τ * k := mul_pos hτ (by exact_mod_cast hk)
  linarith

end EStage

namespace EStageFull

/-- In a full stage with `EConst`, two loxodromic elements moving the same two `Δ`-far points by
at most `10 L` have the same `elemOf` if one has displacement at most `L` somewhere. -/
private theorem elemOf_eq_of_overlap (hS : EStageFull n L Δ τ d)
    (hC : EConst n L Δ τ) {h h' x y : Γ}
    (hp : ∃ p, d p (h * p) ≤ L) (hh : h ^ n ≠ 1) (hh' : h' ^ n ≠ 1)
    (h1 : d x (h * x) ≤ 10 * L) (h2 : d y (h * y) ≤ 10 * L) (h3 : d x (h' * x) ≤ 10 * L)
    (h4 : d y (h' * y) ≤ 10 * L) (hxy : Δ ≤ d x y) : elemOf h' = elemOf h := by
  have hm : h' ∈ elemOf h := hS.overlapE h' h x y h3 h4 h1 h2 hxy hh
  obtain ⟨p, hp⟩ := hp
  have hcan := hS.canon (elemOf h) ⟨h, p, hp, hh, rfl⟩
  obtain ⟨a, b, ha, hb, e⟩ := hcan.commensurable hm (mem_elemOf_self h)
    (hS.toEStage.pow_ne_one_of_lox hC.τ_pos hh') (hS.toEStage.pow_ne_one_of_lox hC.τ_pos hh)
    hC.pos
  exact elemOf_eq_of_pow ha hb e

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

variable {Γ : Type*} [Group Γ] {n : ℕ}

/-- **Canonical relators commute with the elements of infinite order.** For `0 < n`, in a
canonical subgroup, the `n`-th power of an element sent to the unit translation commutes with
every element of infinite order. -/
theorem IsCanonical.commute_pow {E : Subgroup Γ} {θ : E →* DihedralGroup 0} {P : Type*} [Group P]
    {ψ : E →* P} (hP : IsTame n P) (hψ : ∀ f, θ f = 1 → ψ f = 1 → f = 1) (hn : 0 < n) {t : E}
    (ht : θ t = DihedralGroup.r 1) {x : E} (hx : ∀ k : ℕ, 0 < k → x ^ k ≠ 1) :
    Commute x (t ^ n) := by
  rcases hθ : θ x with k | k
  · have := pow_central hP hψ ht hθ
    exact (mul_inv_eq_iff_eq_mul.1 this).trans rfl
  · exfalso
    have h2 : θ (x ^ 2) = θ 1 := by
      rw [map_pow, hθ, pow_two, DihedralGroup.sr_mul_self, map_one]
    have := IsCanonical.pow_eq_of_theta hP hψ h2
    rw [one_pow, ← pow_mul] at this
    exact hx (2 * n) (by omega) this

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ : ℝ}

namespace EStageFull

/-- An element commuting with `w` and of displacement at most `L` at `p` has displacement at most
`L + 50` at the axis points of `w`. -/
private theorem disp_le_on_eax (hS : EStageFull n L Δ τ d) {h w p q : Γ} (hp : d p (h * p) ≤ L)
    (hc : Commute h w) (hq : q ∈ eax d w) : d q (h * q) ≤ L + 50 := by
  obtain ⟨j, -, hq⟩ := hq
  have := hq.disp_le hS.lhyp (by norm_num) (hc.pow_right j) p
  linarith

/-- Elements of a subgroup move its axis points to axis points. -/
theorem ax_mul_of_mem (hS : EStageFull n L Δ τ d) {E : Subgroup Γ} {s p : Γ} (hs : s ∈ E)
    (hp : p ∈ ax d E) : s * p ∈ ax d E := by
  simpa only [conjS_eq_of_mem hs] using (mem_ax_conjS hS.lhyp (g := s)).mpr hp

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ : ℝ}

namespace EStageFull

/-- An element with a point on its axis has infinite order. -/
theorem pow_ne_one_of_onAx (hS : EStageFull n L Δ τ d) {g p : Γ} (h : OnAx d 40 g p) :
    ∀ k : ℕ, 0 < k → g ^ k ≠ 1 := by
  intro k hk e
  have := h.grow hS.lhyp k
  rw [e, one_mul, hS.lhyp.hyp.self] at this
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- In a full stage with `EConst`, if `w ^ n ≠ 1` and `w` commutes with all infinite-order
elements of `E`, then for each pair `p,q ∈ ax d E` and each `A` some power has both points on its
`OnAx d 164` axis and moves `p` by at least `A`. -/
theorem common_axis (hS : EStageFull n L Δ τ d) (hC : EConst n L Δ τ) {E : Subgroup Γ} {w p q : Γ}
    (hw : w ^ n ≠ 1) (hcw : ∀ g ∈ E, (∀ k : ℕ, 0 < k → g ^ k ≠ 1) → Commute w g)
    (hp : p ∈ ax d E) (hq : q ∈ ax d E) (A : ℝ) :
    ∃ j : ℕ, OnAx d 164 (w ^ j) p ∧ OnAx d 164 (w ^ j) q ∧ A ≤ d p (w ^ j * p) := by
  obtain ⟨g, hg, hp⟩ := hp
  obtain ⟨g', hg', hq⟩ := hq
  obtain ⟨j₁, hj₁⟩ := hp.pow_onAx hS.lhyp (hcw g hg (hS.pow_ne_one_of_onAx hp)) hC.τ_pos
    (hS.toEStage.lox_of_ne hw p) A
  obtain ⟨j₂, hj₂⟩ := hq.pow_onAx hS.lhyp (hcw g' hg' (hS.pow_ne_one_of_onAx hq)) hC.τ_pos
    (hS.toEStage.lox_of_ne hw q) A
  exact ⟨max j₁ j₂, (hj₁ _ (le_max_left _ _)).1, (hj₂ _ (le_max_right _ _)).1,
    (hj₁ _ (le_max_left _ _)).2⟩

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ : ℝ}

/-- An axis element of a subgroup: an element `w ∈ E` with `w ^ n ≠ 1` commuting with all its
elements of infinite order. -/
structure ClassAxis (n : ℕ) (E : Subgroup Γ) (w : Γ) : Prop where
  mem : w ∈ E
  lox : w ^ n ≠ 1
  comm : ∀ g ∈ E, (∀ k : ℕ, 0 < k → g ^ k ≠ 1) → Commute w g

/-- For `0 < n`, the canonical relator of a canonical subgroup is an axis element of it, and every
element of the subgroup fixes or inverts it by conjugation. -/
theorem IsCanonical.exists_classAxis_relator {E : Subgroup Γ} (hE : IsCanonical n E) (hn : 0 < n) :
    ∃ w, ClassAxis n E w ∧ ∀ e ∈ E, e * w * e⁻¹ = w ∨ e * w * e⁻¹ = w⁻¹ := by
  obtain ⟨θ, ⟨t, ht⟩, P, _, ψ, hP, hψ⟩ := hE
  refine ⟨(t ^ n : E), ⟨(t ^ n : E).2, ?_, ?_⟩, fun e he => ?_⟩
  · intro h1
    have h2 : (t ^ n) ^ n = (1 : E) := Subtype.ext (by simpa using h1)
    have h3 := congrArg θ h2
    rw [map_pow, map_pow, ht, ← pow_mul, map_one] at h3
    have hinf : orderOf (DihedralGroup.r 1 : DihedralGroup 0) = 0 := DihedralGroup.orderOf_r_one
    exact (orderOf_eq_zero_iff'.1 hinf (n * n) (Nat.mul_pos hn hn)) h3
  · intro g hg hgo
    have := IsCanonical.commute_pow hP hψ hn ht (x := ⟨g, hg⟩) (fun k hk e => hgo k hk (by
      simpa using congrArg Subtype.val e))
    exact (this.map E.subtype).symm
  · rcases hθe : θ ⟨e, he⟩ with k | k
    · left
      have := pow_central hP hψ ht hθe
      have h2 := congrArg Subtype.val this
      simpa using h2
    · right
      have := pow_inverted hP hψ ht hθe
      have h2 := congrArg Subtype.val this
      simpa using h2

/-- For `0 < n`, a canonical subgroup has an axis element: its canonical relator. -/
theorem IsCanonical.exists_classAxis {E : Subgroup Γ} (hE : IsCanonical n E) (hn : 0 < n) :
    ∃ w, ClassAxis n E w :=
  (hE.exists_classAxis_relator hn).imp fun _ hw => hw.1

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ : ℝ}

namespace EStageFull

/-- Every position along a segment is nearly reached by a point close to a geodesic. -/
theorem exists_pos (hS : EStageFull n L Δ τ d) (p q : Γ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ d p q) :
    ∃ m, d p m + d m q ≤ d p q + 1 ∧ |d p m - t| ≤ 1 ∧ |pos d p q m - t| ≤ 2 := by
  obtain ⟨m, h2, h3⟩ := hS.geo p q t h0 h1
  refine ⟨m, h3, h2, ?_⟩
  have t1 := hS.lhyp.hyp.tri p m q
  have e1 := hS.lhyp.hyp.symm m q
  rw [abs_le] at h2 ⊢
  unfold pos
  constructor <;> linarith

/-- Positions along a segment are nonnegative. -/
theorem pos_nonneg (hS : EStageFull n L Δ τ d) (p q y : Γ) : 0 ≤ pos d p q y := by
  have := hS.lhyp.hyp.tri q p y
  have e := hS.lhyp.hyp.symm p q
  unfold pos
  linarith

/-- Positions along a segment are at most its length. -/
theorem pos_le (hS : EStageFull n L Δ τ d) (p q y : Γ) : pos d p q y ≤ d p q := by
  have := hS.lhyp.hyp.tri p q y
  unfold pos
  linarith

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ : ℝ}

namespace EStageFull

/-- A point on an axis of a power of `w` with positive exponent lies in `eax d w`. -/
theorem mem_eax_of_onAx (hS : EStageFull n L Δ τ d) {w m : Γ} {k : ℕ} (h : OnAx d 40 (w ^ k) m) :
    m ∈ eax d w := by
  refine ⟨k, Nat.pos_of_ne_zero fun hk => ?_, h⟩
  have := h.far
  rw [hk, pow_zero, one_mul, hS.lhyp.hyp.self] at this
  linarith

/-- A loxodromic `w` commuting with a loxodromic element of small displacement has axis points. -/
theorem eax_nonempty (hS : EStageFull n L Δ τ d) (hC : EConst n L Δ τ) {h w p : Γ}
    (hp : d p (h * p) ≤ L) (hh : h ^ n ≠ 1) (hw : w ^ n ≠ 1) (hc : Commute h w) :
    (eax d w).Nonempty := by
  obtain ⟨i, p', h1, -⟩ := hS.toEStage.exists_axis_pt hC hh (p := p) (by linarith [hC.L_ge])
  obtain ⟨J, hJ⟩ := h1.pow_onAx hS.lhyp (hc.symm.pow_right i) hC.τ_pos
    (hS.toEStage.lox_of_ne hw p') 0
  obtain ⟨h2, -⟩ := hJ J le_rfl
  obtain ⟨j, m', h3, -⟩ := h2.quasiconvex hS.lhyp hS.geo (by norm_num) h2 le_rfl
    (by rw [hS.lhyp.hyp.self])
  rw [← pow_mul] at h3
  exact ⟨m', hS.mem_eax_of_onAx h3⟩

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

variable {Γ : Type*} [Group Γ] {n : ℕ}

/-- **`n`-th powers in a canonical subgroup, `n` even.** Every `n`-th power of an element of a
canonical subgroup is a power of the canonical relator `t ^ n`. This replaces the commutativity of
the classes in the description of the rotation subgroups. -/
theorem IsCanonical.pow_mem_zpowers {E : Subgroup Γ} {θ : E →* DihedralGroup 0} {P : Type*}
    [Group P] {ψ : E →* P} (hP : IsTame n P) (hψ : ∀ f, θ f = 1 → ψ f = 1 → f = 1)
    (hn : Even n) {t : E} (ht : θ t = DihedralGroup.r 1) (x : E) :
    x ^ n ∈ Subgroup.zpowers (t ^ n) := by
  rcases hθ : θ x with k | k
  · refine ⟨zint k, ?_⟩
    have h1 : θ x = θ (t ^ zint k) := by
      rw [hθ, map_zpow, ht, DihedralGroup.r_zpow, one_mul]
      exact congrArg DihedralGroup.r (ZMod.intCast_zmod_cast k).symm
    have := IsCanonical.pow_eq_of_theta hP hψ h1
    change (t ^ n) ^ zint k = x ^ n
    rw [this, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · refine ⟨0, ?_⟩
    obtain ⟨m, hm⟩ := hn
    have h1 : θ (x ^ n) = θ 1 := by
      rw [map_pow, hθ, hm, ← two_mul, pow_mul, pow_two, DihedralGroup.sr_mul_self, one_pow,
        map_one]
    have := hψ (x ^ n) (h1.trans (map_one θ)) (by rw [map_pow, hP.pow_eq_one])
    change (t ^ n) ^ (0 : ℤ) = x ^ n
    rw [zpow_zero, this]

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ : ℝ}

/-- The axis points of a class: axis points of the powers of its axis elements. -/
def cax (n : ℕ) (d : Γ → Γ → ℝ) (E : Subgroup Γ) : Set Γ :=
  {p | ∃ w, ClassAxis n E w ∧ p ∈ EStageFull.eax d w}

namespace EStageFull

/-- The axis points of a class are quasiconvex. -/
theorem cax_quasiconvex (hS : EStageFull n L Δ τ d) (hC : EConst n L Δ τ) {E : Subgroup Γ}
    {p q m : Γ} (hp : p ∈ cax n d E) (hq : q ∈ cax n d E) {e : ℝ} (he : 0 ≤ e)
    (hm : d p m + d m q ≤ d p q + e) : ∃ m' ∈ cax n d E, d m m' ≤ 349 + e := by
  obtain ⟨w, hw, a, -, hpa⟩ := hp
  obtain ⟨w', hw', b, -, hqb⟩ := hq
  have hc : Commute w' (w ^ a) := hw'.comm _ (E.pow_mem hw.mem a) (hS.pow_ne_one_of_onAx hpa)
  obtain ⟨j₁, hj₁⟩ := hpa.pow_onAx hS.lhyp hc hC.τ_pos (hS.toEStage.lox_of_ne hw'.lox p) 0
  obtain ⟨j₂, hj₂⟩ := hqb.pow_onAx hS.lhyp ((Commute.refl w').pow_right b) hC.τ_pos
    (hS.toEStage.lox_of_ne hw'.lox q) 0
  obtain ⟨hp', -⟩ := hj₁ (max j₁ j₂) (le_max_left _ _)
  obtain ⟨hq', -⟩ := hj₂ (max j₁ j₂) (le_max_right _ _)
  obtain ⟨i, m', h2, h3⟩ := hp'.quasiconvex hS.lhyp hS.geo (by norm_num) hq' he hm
  rw [← pow_mul] at h2
  exact ⟨m', ⟨w', hw', hS.mem_eax_of_onAx h2⟩, by linarith⟩

/-- An element of infinite order of a class with displacement at most `L` somewhere has displacement
at most `L + 50` at the axis points of the class. -/
theorem disp_le_on_cax (hS : EStageFull n L Δ τ d) {E : Subgroup Γ} {h p q : Γ} (hh : h ∈ E)
    (hinf : ∀ k : ℕ, 0 < k → h ^ k ≠ 1) (hp : d p (h * p) ≤ L) (hq : q ∈ cax n d E) :
    d q (h * q) ≤ L + 50 := by
  obtain ⟨w, hw, hqw⟩ := hq
  exact hS.disp_le_on_eax hp (hw.comm h hh hinf).symm hqw

/-- Two classes with axis points near two far points are equal. -/
theorem cclass_overlap (hS : EStageFull n L Δ τ d) (hC : EConst n L Δ τ) {E E' : Subgroup Γ}
    (hE : IsEClass d n L E) (hE' : IsEClass d n L E') {x y p q p' q' : Γ} (hp : p ∈ cax n d E)
    (hq : q ∈ cax n d E) (hp' : p' ∈ cax n d E') (hq' : q' ∈ cax n d E') (h1 : d x p ≤ L)
    (h2 : d y q ≤ L) (h3 : d x p' ≤ L) (h4 : d y q' ≤ L) (hxy : Δ ≤ d x y) : E = E' := by
  obtain ⟨h, p₀, hp₀, hh1, rfl⟩ := hE
  obtain ⟨h', p₀', hp₀', hh1', rfl⟩ := hE'
  have hL := hC.L_ge
  have H := hS.lhyp
  have key : ∀ {x p u : Γ}, d p (u * p) ≤ L + 50 → d x p ≤ L → d x (u * x) ≤ 10 * L := by
    intro x p u a b
    have t1 := H.hyp.tri x p (u * x)
    have t2 := H.hyp.tri p (u * p) (u * x)
    have e1 := H.inv u p x
    have e2 := H.hyp.symm p x
    linarith
  have hinf := hS.toEStage.pow_ne_one_of_lox hC.τ_pos hh1
  have hinf' := hS.toEStage.pow_ne_one_of_lox hC.τ_pos hh1'
  exact (hS.elemOf_eq_of_overlap hC ⟨p₀, hp₀⟩ hh1 hh1'
    (key (hS.disp_le_on_cax (mem_elemOf_self h) hinf hp₀ hp) h1)
    (key (hS.disp_le_on_cax (mem_elemOf_self h) hinf hp₀ hq) h2)
    (key (hS.disp_le_on_cax (mem_elemOf_self h') hinf' hp₀' hp') h3)
    (key (hS.disp_le_on_cax (mem_elemOf_self h') hinf' hp₀' hq') h4) hxy).symm

/-- In a full stage with `EConst`, a point of the segment from `p` to `q` (excess at most `1`)
between the projections of axis points `y, y'` lies within `357` of the axis if
`1 < tw d p q y y'`. -/
theorem cpass (hS : EStageFull n L Δ τ d) (hC : EConst n L Δ τ) {E : Subgroup Γ}
    {p q y y' m : Γ} (hy : y ∈ cax n d E) (hy' : y' ∈ cax n d E)
    (hm : d p m + d m q ≤ d p q + 1) (h1 : pos d p q y ≤ pos d p q m)
    (h2 : pos d p q m ≤ pos d p q y') (h3 : 1 < tw d p q y y') :
    ∃ m' ∈ cax n d E, d m m' ≤ 357 := by
  have := hS.lhyp.hyp.between hm h1 h2 (by unfold tw at h3; linarith)
  obtain ⟨m', h4, h5⟩ := hS.cax_quasiconvex hC hy hy' (m := m) (e := 8) (by norm_num)
    (by linarith)
  exact ⟨m', h4, by linarith⟩

/-- For `pos d p q y + 2 ≤ t ≤ pos d p q y' - 2` with `y,y'` on the class axis, some point of the
segment (excess at most `1`) has distance from `p` within `1` of `t` and lies within `357` of the
axis. -/
theorem cexists_pass (hS : EStageFull n L Δ τ d) (hC : EConst n L Δ τ) {E : Subgroup Γ}
    {p q y y' : Γ} (hy : y ∈ cax n d E) (hy' : y' ∈ cax n d E) {t : ℝ}
    (h1 : pos d p q y + 2 ≤ t) (h2 : t ≤ pos d p q y' - 2) :
    ∃ m m', d p m + d m q ≤ d p q + 1 ∧ |d p m - t| ≤ 1 ∧ m' ∈ cax n d E ∧ d m m' ≤ 357 := by
  obtain ⟨m, a1, a2, a3⟩ := hS.exists_pos p q t (by linarith [hS.pos_nonneg p q y])
    (by linarith [hS.pos_le p q y'])
  rw [abs_le] at a3
  obtain ⟨m', b1, b2⟩ := hS.cpass hC hy hy' a1 (by linarith) (by linarith)
    (by unfold tw; linarith)
  exact ⟨m, m', a1, a2, b1, b2⟩

/-- The projection of the axis of a class onto the axis of a different class is short. -/
theorem ctw_le_of_ne (hS : EStageFull n L Δ τ d) (hC : EConst n L Δ τ) {E E' : Subgroup Γ}
    (hE : IsEClass d n L E) (hE' : IsEClass d n L E') (hne : E ≠ E') {y y' z z' : Γ}
    (hy : y ∈ cax n d E) (hy' : y' ∈ cax n d E) (hz : z ∈ cax n d E') (hz' : z' ∈ cax n d E') :
    tw d z z' y y' ≤ 2 * Δ := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have H := hS.lhyp
  by_contra hc
  push Not at hc
  unfold tw at hc
  obtain ⟨m, m', a1, a2, a3, a4⟩ := hS.cexists_pass hC hy hy' (p := z) (q := z')
    (t := pos d z z' y + 2) le_rfl (by linarith)
  obtain ⟨r, r', b1, b2, b3, b4⟩ := hS.cexists_pass hC hy hy' (p := z) (q := z')
    (t := pos d z z' y' - 2) (by linarith) le_rfl
  obtain ⟨m'', c1, c2⟩ := hS.cax_quasiconvex hC hz hz' (e := 1) (by norm_num) a1
  obtain ⟨r'', d1, d2⟩ := hS.cax_quasiconvex hC hz hz' (e := 1) (by norm_num) b1
  rw [abs_le] at a2 b2
  have t1 := H.hyp.tri z m r
  exact hne (hS.cclass_overlap hC hE hE' a3 b3 c1 d1 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith))

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ : ℝ}

namespace EStageFull

/-- The Behrstock inequality for the axes of distinct classes. -/
theorem cbehrstock (hS : EStageFull n L Δ τ d) (hC : EConst n L Δ τ) {E E' : Subgroup Γ}
    (hE : IsEClass d n L E) (hE' : IsEClass d n L E') (hne : E ≠ E') {y y' v x x' z q : Γ}
    (hy : y ∈ cax n d E) (hy' : y' ∈ cax n d E) (hv : v ∈ cax n d E) (hx : x ∈ cax n d E')
    (hx' : x' ∈ cax n d E') (hz : z ∈ cax n d E') (h : 3 * Δ < tw d z q y y') :
    tw d v q x x' ≤ 3 * Δ := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have H := hS.lhyp
  by_contra hc
  push Not at hc
  obtain ⟨m₀, y₀, a1, a2, a3, a4⟩ := hS.cexists_pass hC hy hy' (p := z) (q := q)
    (t := pos d z q y + 2) le_rfl (by unfold tw at h; linarith)
  obtain ⟨m₁, y₁, b1, b2, b3, b4⟩ := hS.cexists_pass hC hy hy' (p := z) (q := q)
    (t := pos d z q y' - 2) (by unfold tw at h; linarith) le_rfl
  have h1 := hS.ctw_le_of_ne hC hE' hE (Ne.symm hne) hx hx' hv b3
  rw [tw_add v y₁ q] at hc
  have h2 : Δ < tw d y₁ q x x' := by linarith
  obtain ⟨m₂, x₀, c1, c2, c3, c4⟩ := hS.cexists_pass hC hx hx' (p := y₁) (q := q)
    (t := pos d y₁ q x' - 2) (by unfold tw at h2; linarith) le_rfl
  have h3 := hS.ctw_le_of_ne hC hE hE' hne a3 b3 hz c3
  unfold tw pos at h3
  rw [abs_le] at a2 b2 c2
  unfold tw at h h2
  have p1 := hS.pos_nonneg y₁ q x
  have t1 := H.hyp.tri m₀ m₁ q
  have t2 := H.hyp.tri z m₀ q
  have t3 := H.hyp.tri z m₁ q
  have t4 := H.hyp.tri m₀ m₂ q
  have t5 := H.hyp.tri y₁ m₁ q
  have t6 := H.hyp.tri z m₀ m₁
  have t7 := H.hyp.tri m₀ y₀ m₂
  have t8 := H.hyp.tri y₀ x₀ m₂
  have t9 := H.hyp.tri y₁ m₂ x₀
  have t10 := H.hyp.tri z y₁ m₁
  have t11 := H.hyp.tri z m₀ y₀
  have e1 := H.hyp.symm x₀ m₂
  have e2 := H.hyp.symm y₁ m₁
  have e3 := H.hyp.symm x₀ y₀
  have e4 := H.hyp.symm x₀ y₁
  linarith

/-- Finitely many classes have a large projection on a given segment. -/
theorem cfinite_axes (hS : EStageFull n L Δ τ d) (hC : EConst n L Δ τ) (p q : Γ) :
    {E : Subgroup Γ | IsEClass d n L E ∧
      ∃ y ∈ cax n d E, ∃ y' ∈ cax n d E, 2 * Δ < tw d p q y y'}.Finite := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have H := hS.lhyp
  choose! m hm using fun t : ℝ => fun h : 0 ≤ t ∧ t ≤ d p q => hS.exists_pos p q t h.1 h.2
  set N := ⌈d p q⌉₊ + 1 with hN
  have hfin : (⋃ i ∈ Finset.range N, ⋃ j ∈ Finset.range N, {E : Subgroup Γ | IsEClass d n L E ∧
      Δ ≤ d (m i) (m j) ∧ (∃ a ∈ cax n d E, d (m i) a ≤ L) ∧
        ∃ a ∈ cax n d E, d (m j) a ≤ L}).Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun i _ =>
      Set.Finite.biUnion (Finset.finite_toSet _) fun j _ => Set.Subsingleton.finite ?_
    rintro E ⟨hE, h1, ⟨a, ha, ha'⟩, b, hb, hb'⟩ E' ⟨hE', -, ⟨a₂, ha₂, ha₂'⟩, b₂, hb₂, hb₂'⟩
    exact hS.cclass_overlap hC hE hE' ha hb ha₂ hb₂ ha' hb' ha₂' hb₂' h1
  refine hfin.subset ?_
  rintro E ⟨hE, y, hy, y', hy', h⟩
  have h0 := hS.pos_nonneg p q y
  have h1 := hS.pos_le p q y'
  unfold tw at h
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ⌈pos d p q y + 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌊pos d p q y' - 2⌋₊ := ⟨_, rfl⟩
  have i1 : pos d p q y + 2 ≤ i := by rw [hi]; exact Nat.le_ceil _
  have i2 : (i : ℝ) < pos d p q y + 2 + 1 := by rw [hi]; exact Nat.ceil_lt_add_one (by linarith)
  have j1 : (j : ℝ) ≤ pos d p q y' - 2 := by rw [hj]; exact Nat.floor_le (by linarith)
  have j2 : pos d p q y' - 2 < j + 1 := by rw [hj]; exact Nat.lt_floor_add_one _
  have hNr : d p q ≤ N - 1 := by
    rw [hN]; push_cast; linarith [Nat.le_ceil (d p q)]
  have hiN : i < N := by
    have : (i : ℝ) < N := by linarith
    exact_mod_cast this
  have hjN : j < N := by
    have : (j : ℝ) < N := by linarith
    exact_mod_cast this
  obtain ⟨a1, a2, a3⟩ := hm i ⟨by linarith, by linarith⟩
  obtain ⟨b1, b2, b3⟩ := hm j ⟨by linarith, by linarith⟩
  rw [abs_le] at a2 a3 b2 b3
  obtain ⟨a, c1, c2⟩ := hS.cpass hC hy hy' a1 (by linarith) (by linarith)
    (by unfold tw; linarith)
  obtain ⟨b, d1, d2⟩ := hS.cpass hC hy hy' b1 (by linarith) (by linarith)
    (by unfold tw; linarith)
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
  refine ⟨i, hiN, j, hjN, hE, ?_, ⟨a, c1, by linarith⟩, b, d1, by linarith⟩
  have t := H.hyp.tri p (m i) (m j)
  linarith

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent
