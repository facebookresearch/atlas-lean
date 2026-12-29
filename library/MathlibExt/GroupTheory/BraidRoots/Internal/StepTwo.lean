/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.StepOne

/-!
# Finding an essential fixed element from two invariant subgroups

Let a braid preserve two finitely generated subgroups of the free group, each containing an
essential element. Suppose the first contains the boundary product and the intersection consists
only of powers of that product. Then a positive power of the braid times an integer power of the
full twist fixes an essential element (`step_two`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted renaming invLetter → bar

attribute [local instance] LinearOrder.toCircularOrder

open FreeGroup hiding map_one map_mul map_inv
open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)

variable {n : ℕ}

/-- A nonidentity element that preserves the germ at a cut is essential. -/
private theorem StG.ess {L : Set (Fr n)} {X : ℕ → List (Ltr n)} (hL : Cut L) (h : Germ L X)
    {c₀ : Fr n}
    (hst₀ : StG L c₀) (hc₀ : c₀ ≠ 1) : Ess c₀ := by
  rintro ⟨k, hk'⟩
  change bd n ^ k = c₀ at hk'
  obtain ⟨t, ht⟩ := hst₀.shifts h
  have aux : ∀ (d : Fr n) (t : ℤ), 0 < t → (∃ k : ℤ, bd n ^ k = d) → Shifts X d t → False := by
    rintro d t htpos ⟨k, rfl⟩ ⟨J, hJ⟩
    have hit : ∀ m : ℕ, ∃ i : ℕ, (i : ℤ) = J + m * t ∧
        FreeGroup.mk (X i) = bd n ^ (k * m) * FreeGroup.mk (X J) := by
      intro m
      induction m with
      | zero => exact ⟨J, by simp, by simp⟩
      | succ m ih =>
        obtain ⟨i, hi, e₁⟩ := ih
        have hm : (0 : ℤ) ≤ m * t := mul_nonneg (Int.natCast_nonneg _) htpos.le
        obtain ⟨i', hi', e₂⟩ := hJ i (by omega)
        refine ⟨i', by push_cast; linarith, ?_⟩
        rw [← e₂, e₁, ← mul_assoc, ← zpow_add]
        congr 2
        push_cast; ring
    choose g hg hg' using hit
    have hinj : Function.Injective g := by
      intro m m' hmm
      have h₁ := hg m
      have h₂ := hg m'
      rw [hmm, h₂] at h₁
      have : (m' : ℤ) * t = m * t := by linarith
      have := mul_right_cancel₀ htpos.ne' this
      omega
    refine h.no_translates hL (Set.infinite_range_of_injective hinj) (FreeGroup.mk (X J)) ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨_, hg' m⟩
  rcases lt_trichotomy t 0 with h' | rfl | h'
  · exact aux c₀⁻¹ (-t) (by omega) ⟨-k, by rw [zpow_neg, hk']⟩ ht.inv
  · exact hc₀ ht.eq_one
  · exact aux c₀ t h' ⟨k, hk'⟩ ht

/-- If `S` generates `A` and `P` differs at `b` and `b * a` for `a, b ∈ A`, then it differs at some
`b' ∈ A` and `b' * t` for some `t ∈ S`. -/
private theorem exists_step {G : Type*} [Group G] {S : Set G} {A : Subgroup G}
    (hS : Subgroup.closure S = A)
    (P : G → Prop) {a b : G} (hb : b ∈ A) (ha : a ∈ A) (h : ¬ (P b ↔ P (b * a))) :
    ∃ b' ∈ A, ∃ t ∈ S, ¬ (P b' ↔ P (b' * t)) := by
  by_contra hn
  push Not at hn
  have hle : ∀ x ∈ Subgroup.closure S, x ∈ A := fun x hx => hS ▸ hx
  have key : ∀ a ∈ Subgroup.closure S, ∀ b ∈ A, (P b ↔ P (b * a)) := by
    intro a ha
    induction ha using Subgroup.closure_induction with
    | mem x hx => intro b hb; exact hn b hb x hx
    | one => intro b _; rw [mul_one]
    | mul x y hx hy h₁ h₂ =>
      intro b hb
      rw [h₁ b hb, h₂ (b * x) (A.mul_mem hb (hle x hx)), mul_assoc]
    | inv x hx h₁ =>
      intro b hb
      rw [h₁ (b * x⁻¹) (A.mul_mem hb (A.inv_mem (hle x hx))), inv_mul_cancel_right]
  exact h (key a (hS ▸ ha) b hb)

/-- Two pairs that separate each other cross. -/
private theorem crosses_of_sep {α : Type*} [LinearOrder α] {h h' b c : α} (hh : h ≠ h') (h₁ : b ≠ h)
    (h₂ : b ≠ h') (h₃ : c ≠ h) (h₄ : c ≠ h') (hs : ¬ ((h < b ↔ h' < b) ↔ (h < c ↔ h' < c))) :
    crosses h h' b c := by
  simp only [crosses_iff_sbtw, sbtw_iff]
  rcases lt_or_gt_of_ne hh with a₀ | a₀ <;> rcases lt_or_gt_of_ne h₁ with a₁ | a₁ <;>
    rcases lt_or_gt_of_ne h₂ with a₂ | a₂ <;> rcases lt_or_gt_of_ne h₃ with a₃ | a₃ <;>
    rcases lt_or_gt_of_ne h₄ with a₄ | a₄ <;>
    first
      | (exfalso; order)
      | simp [a₀, a₁, a₂, a₃, a₄, not_lt_of_gt a₀, not_lt_of_gt a₁, not_lt_of_gt a₂,
        not_lt_of_gt a₃,
          not_lt_of_gt a₄] at hs ⊢

/-- The positions of a pair of step `s` in `S` relative to a pair of step `t` that it crosses. -/
private def posS (S : Set (Fr n)) (t : Fr n) : Set (Fr n) := {g | ∃ s ∈ S, crosses 1 t g (g * s)}

private theorem posS_finite {S : Set (Fr n)} (hS : S.Finite) (t : Fr n) : (posS S t).Finite := by
  have : posS S t = ⋃ s ∈ S, {g | crosses 1 t g (g * s)} := by
    ext g; simp [posS]
  rw [this]
  exact hS.biUnion fun s _ => finite_crossing t s

/-- If `S` generates `A` and an element of `A` separates `h, h * t` outside `A`, then `h * g ∈ A`
for some `g ∈ posS S t`. -/
private theorem close_of_sep {S : Set (Fr n)} {A : Subgroup (Fr n)} (hS : Subgroup.closure S = A)
    {h t : Fr n}
    (h₁ : h ∉ A) (h₂ : h * t ∉ A) {a : Fr n} (ha : a ∈ A) (hs : ¬ (a < h ↔ a < h * t)) :
    ∃ g ∈ posS S t, h * g ∈ A := by
  have hne : ∀ b ∈ A, b ≠ h ∧ b ≠ h * t := fun b hb =>
    ⟨fun e => h₁ (e ▸ hb), fun e => h₂ (e ▸ hb)⟩
  have hht : h ≠ h * t := by
    intro e; apply hs; rw [← e]
  have h1 : ∀ x : Fr n, ¬ x < 1 := fun x => not_lt.mpr (one_le' x)
  have hstep : ¬ ((fun z => (h < z ↔ h * t < z)) 1 ↔ (fun z => (h < z ↔ h * t < z)) (1 * a)) := by
    simp only [h1, one_mul, true_iff]
    obtain ⟨e₁, e₂⟩ := hne a ha
    intro hh
    apply hs
    constructor
    · intro h'
      by_contra h''
      have := hh.mpr (lt_of_le_of_ne (not_lt.mp h'') e₂.symm)
      exact lt_asymm h' this
    · intro h'
      by_contra h''
      have := hh.mp (lt_of_le_of_ne (not_lt.mp h'') e₁.symm)
      exact lt_asymm h' this
  obtain ⟨b, hb, s, hs', hbs⟩ := exists_step hS (fun z => (h < z ↔ h * t < z)) A.one_mem ha hstep
  have hsA : b * s ∈ A := A.mul_mem hb (hS ▸ Subgroup.subset_closure hs')
  have hc := crosses_of_sep hht (hne b hb).1 (hne b hb).2 (hne _ hsA).1 (hne _ hsA).2 hbs
  refine ⟨h⁻¹ * b, ⟨s, hs', ?_⟩, by rwa [mul_inv_cancel_left]⟩
  rw [← crosses_mul h]
  simpa [mul_assoc] using hc

/-- The elements `e` and `h` lie in the same gap of the subgroup `A`. -/
private def Gap (A : Subgroup (Fr n)) (e h : Fr n) : Prop :=
  e ∉ A ∧ h ∉ A ∧ ∀ a ∈ A, ∀ a' ∈ A, (sbtw a h a' ↔ sbtw a e a')

private theorem Gap.refl {A : Subgroup (Fr n)} {e : Fr n} (h : e ∉ A) : Gap A e e :=
  ⟨h, h, fun _ _ _ _ => Iff.rfl⟩

private theorem Gap.symm {A : Subgroup (Fr n)} {e h : Fr n} (H : Gap A e h) : Gap A h e :=
  ⟨H.2.1, H.1, fun a ha a' ha' => (H.2.2 a ha a' ha').symm⟩

private theorem Gap.trans {A : Subgroup (Fr n)} {e h g : Fr n} (H : Gap A e h) (H' : Gap A h g) :
    Gap A e g :=
  ⟨H.1, H'.2.1, fun a ha a' ha' => (H'.2.2 a ha a' ha').trans (H.2.2 a ha a' ha')⟩

private theorem Gap.mul {A : Subgroup (Fr n)} {e h : Fr n} (H : Gap A e h) {c : Fr n} (hc : c ∈ A) :
    Gap A (c * e) (c * h) := by
  refine ⟨fun h' => H.1 ((A.mul_mem_cancel_left hc).mp h'),
    fun h' => H.2.1 ((A.mul_mem_cancel_left hc).mp h'), fun a ha a' ha' => ?_⟩
  have h₀ := H.2.2 _ (A.mul_mem (A.inv_mem hc) ha) _ (A.mul_mem (A.inv_mem hc) ha')
  have h₁ := cyc_mul_iff c (a := c⁻¹ * a) (b := h) (c := c⁻¹ * a')
  have h₂ := cyc_mul_iff c (a := c⁻¹ * a) (b := e) (c := c⁻¹ * a')
  simp only [mul_inv_cancel_left] at h₁ h₂
  rw [h₁, h₂]
  exact h₀

private theorem gap_iff {A : Subgroup (Fr n)} {e h : Fr n} (he : e ∉ A) (hh : h ∉ A) :
    Gap A e h ↔ ∀ a ∈ A, (a < h ↔ a < e) := by
  have ne : ∀ {x : Fr n}, x ∉ A → ∀ a ∈ A, a ≠ x := fun hx a ha e => hx (e ▸ ha)
  constructor
  · intro H a ha
    by_cases ha1 : a = 1
    · subst ha1
      exact iff_of_true (lt_of_le_of_ne (one_le' h) (ne hh _ ha))
        (lt_of_le_of_ne (one_le' e) (ne he _ ha))
    · have h₁ := H.2.2 a ha 1 A.one_mem
      rw [← cyc_one ha1, ← cyc_one ha1]
      exact ⟨fun h => sbtw_cyclic_right (h₁.mp (sbtw_cyclic_left h)),
        fun h => sbtw_cyclic_right (h₁.mpr (sbtw_cyclic_left h))⟩
  · intro H
    refine ⟨he, hh, fun a ha a' ha' => ?_⟩
    have h₁ := H a ha
    have h₂ := H a' ha'
    have flip : ∀ {x b : Fr n}, b ≠ x → (x < b ↔ ¬ b < x) := by
      intro x b hbx
      rw [not_lt]; exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hbx.symm⟩
    simp only [sbtw_iff]
    rw [flip (ne hh a' ha'), flip (ne he a' ha'), h₁, h₂]

/-- The lower set below `e` given by the elements of `A`. -/
private def lowA (A : Subgroup (Fr n)) (e : Fr n) : Set (Fr n) := {h | ∃ a ∈ A, h ≤ a ∧ a < e}

private theorem lowA_lower {A : Subgroup (Fr n)} {e : Fr n} :
    ∀ a b, a ≤ b → b ∈ lowA A e → a ∈ lowA A e := by
  rintro a b hab ⟨c, hc, h₁, h₂⟩
  exact ⟨c, hc, hab.trans h₁, h₂⟩

/-- Elements of the gap are not in the lower set. -/
private theorem Gap.not_low {A : Subgroup (Fr n)} {e h : Fr n} (H : Gap A e h) : h ∉ lowA A e := by
  rintro ⟨a, ha, h₁, h₂⟩
  exact not_lt.mpr h₁ (((gap_iff H.1 H.2.1).mp H a ha).mpr h₂)

/-- Elements above the lower set and below an element of the gap are in the gap. -/
private theorem gap_of_le {A : Subgroup (Fr n)} {e h r : Fr n} (H : Gap A e r) (h₁ : h ∉ lowA A e)
    (h₂ : h ≤ r) : Gap A e h := by
  have hl := (gap_iff H.1 H.2.1).mp H
  have hh : h ∉ A := by
    intro hA
    by_cases h' : h < e
    · exact h₁ ⟨h, hA, le_rfl, h'⟩
    · have := mt (hl h hA).mp h'
      have : h = r := le_antisymm h₂ (not_lt.mp this)
      exact H.2.1 (this ▸ hA)
  rw [gap_iff H.1 hh]
  intro a ha
  constructor
  · intro h'; exact (hl a ha).mp (h'.trans_le h₂)
  · intro h'
    by_contra h''
    exact h₁ ⟨a, ha, not_lt.mp h'', h'⟩

/-- An element of `A` that maps the gap to itself preserves the germ at its lower end. -/
private theorem stg_of_gap {A : Subgroup (Fr n)} {e c : Fr n} (hc : c ∈ A) (H : Gap A e (c * e)) :
    StG (lowA A e) c := by
  have key : ∀ c : Fr n, c ∈ A → Gap A e (c * e) → ∀ P : Fr n → Prop, Ev (lowA A e) P →
      Ev (lowA A e) fun a => P (c * a) := by
    rintro c hc H P ⟨r, hr, hP⟩
    -- a point of the gap below `r`
    obtain ⟨r₀, hr₀, hr₀'⟩ : ∃ r₀, Gap A e r₀ ∧ r₀ ≤ r := by
      refine ⟨min r e, ?_, min_le_left _ _⟩
      refine gap_of_le (Gap.refl H.1) ?_ (min_le_right _ _)
      rcases min_choice r e with h' | h' <;> rw [h']
      · exact hr
      · exact (Gap.refl H.1).not_low
    have hg : ∀ x, Gap A e x → Gap A e (c * x) := fun x hx => H.trans (hx.mul hc)
    have hg' : Gap A e (c⁻¹ * r₀) := by
      have h₁ := H.mul (A.inv_mem hc)
      rw [inv_mul_cancel_left] at h₁
      exact h₁.symm.trans (hr₀.mul (A.inv_mem hc))
    refine ⟨c⁻¹ * r₀, hg'.not_low, fun s hs hsr => ?_⟩
    have hs' := gap_of_le hg' hs hsr
    refine hP _ (hg s hs').not_low (le_trans ?_ hr₀')
    rcases eq_or_lt_of_le hsr with h' | h'
    · rw [h', mul_inv_cancel_left]
    · -- the order is preserved inside the gap
      have hs1 : s ≠ 1 := fun h => hs'.2.1 (h ▸ A.one_mem)
      have h₂ := cyc_mul c ((cyc_one hs1).mpr h')
      rw [mul_one, mul_inv_cancel_left] at h₂
      have h₃ := (gap_iff H.1 (hg s hs').2.1).mp (hg s hs') c hc
      have h₄ := (gap_iff H.1 hr₀.2.1).mp hr₀ c hc
      rcases h₂ with h₂ | h₂ | h₂
      · exact h₂.2.le
      · exact h₂.1.le
      · exact absurd (h₄.mpr (h₃.mp h₂.2)) (lt_asymm h₂.1)
  refine ⟨key c hc H, key c⁻¹ (A.inv_mem hc) ?_⟩
  have h₁ := H.mul (A.inv_mem hc)
  rw [inv_mul_cancel_left] at h₁
  exact h₁.symm

/-- If `P` holds and fails in the cone of `u`, some edge from a word of length at least `u.length`
goes from `P` to its negation. -/
private theorem cone_exit {P : Fr n → Prop} {u : List (Ltr n)} {f a : Fr n} (hf : pre u f)
    (ha : pre u a)
    (h₁ : P f) (h₂ : ¬ P a) : ∃ (h : Fr n) (c : Ltr n), P h ∧ ¬ P (h * el c) ∧
    u.length ≤ h.norm := by
  have key : ∀ v : List (Ltr n), IsReduced (u ++ v) →
      (P (FreeGroup.mk (u ++ v)) → ¬ P (FreeGroup.mk u) →
        ∃ (h : Fr n) (c : Ltr n), P h ∧ ¬ P (h * el c) ∧ u.length ≤ h.norm) ∧
      (P (FreeGroup.mk u) → ¬ P (FreeGroup.mk (u ++ v)) →
        ∃ (h : Fr n) (c : Ltr n), P h ∧ ¬ P (h * el c) ∧ u.length ≤ h.norm) := by
    intro v
    induction v using List.reverseRecOn with
    | nil => intro _; rw [List.append_nil]; exact ⟨fun h h' => absurd h h', fun h h' => absurd h h'⟩
    | append_singleton v c ih =>
      intro hr
      have hr' : IsReduced (u ++ v) := hr.infix ⟨[], [c], by simp⟩
      have e₁ : FreeGroup.mk (u ++ (v ++ [c])) = FreeGroup.mk (u ++ v) * el c := by
        rw [← List.append_assoc, ← FreeGroup.mul_mk]
      have n₁ : u.length ≤ (FreeGroup.mk (u ++ v)).norm := by
        rw [norm_def', toWord_mk_red hr']; simp
      have n₂ : u.length ≤ (FreeGroup.mk (u ++ (v ++ [c]))).norm := by
        rw [norm_def', toWord_mk_red hr]; simp
      obtain ⟨ih₁, ih₂⟩ := ih hr'
      constructor
      · intro h h'
        by_cases hP : P (FreeGroup.mk (u ++ v))
        · exact ih₁ hP h'
        · refine ⟨_, bar c, h, ?_, n₂⟩
          rw [e₁, ← el_inv, mul_inv_cancel_right]; exact hP
      · intro h h'
        by_cases hP : P (FreeGroup.mk (u ++ v))
        · exact ⟨_, c, hP, by rw [← e₁]; exact h', n₁⟩
        · exact ih₂ h hP
  obtain ⟨v, hv⟩ := hf
  obtain ⟨w, hw⟩ := ha
  have e₁ : f = FreeGroup.mk (u ++ v) := by rw [hv, mk_toWord]
  have e₂ : a = FreeGroup.mk (u ++ w) := by rw [hw, mk_toWord]
  rw [e₁] at h₁
  rw [e₂] at h₂
  by_cases hP : P (FreeGroup.mk u)
  · exact (key w (hw ▸ isReduced_toWord)).2 hP h₂
  · exact (key v (hv ▸ isReduced_toWord)).1 h₁ hP

/-- If `x, y, z` and `x, z, w` are cyclically ordered, so are `y, z, w`. -/
private theorem cyc_trans' {α : Type*} [LinearOrder α] {x y z w : α} (h : sbtw x y z)
    (h' : sbtw x z w) :
    sbtw y z w :=
  sbtw_cyclic_right (sbtw_trans_right (sbtw_cyclic_left h') (sbtw_cyclic_right h))

/-- If `A` contains the boundary product `D` and `x ∉ A`, then `x` and `x * D` share a gap of `A`.
-/
private theorem gap_bd {A : Subgroup (Fr n)} (hD : bd n ∈ A) {x : Fr n} (hx : x ∉ A) :
    Gap A x (x * bd n) := by
  have hx' : x * bd n ∉ A := fun h => hx ((A.mul_mem_cancel_right hD).mp h)
  have hn : 0 < n := by
    by_contra h0
    have h0' : n = 0 := by omega
    subst h0'
    exact hx (by rw [Subsingleton.elim x 1]; exact A.one_mem)
  have hD1 : bd n ≠ 1 := bd_ne_one hn
  refine ⟨hx, hx', ?_⟩
  -- no element of `A` lies between
  have hn : ∀ a ∈ A, sbtw x (x * bd n) a := by
    intro a ha
    have h₁ : x⁻¹ * a ≠ 1 := by
      intro h
      rw [inv_mul_eq_one] at h
      exact hx (h ▸ ha)
    have h₂ : bd n ≠ x⁻¹ * a := by
      intro h
      apply hx'
      rw [h, mul_inv_cancel_left]; exact ha
    have h₃ : sbtw 1 (bd n) (x⁻¹ * a) := (cyc_one hD1).mpr (lt_of_le_of_ne (bd_le h₁) h₂)
    have h₄ := cyc_mul x h₃
    rwa [mul_one, mul_inv_cancel_left] at h₄
  intro a ha a' ha'
  have h₁ := hn a ha
  have h₂ := hn a' ha'
  constructor
  · intro h
    by_contra h'
    have hne := cyc_ne h
    have h₃ : sbtw a a' x :=
      (cyc_total (cyc_ne h₁).2.2.symm (cyc_ne h₂).2.2 hne.2.2).resolve_left h'
    exact sbtw_asymm (sbtw_cyclic_right h) (cyc_trans' h₁ (sbtw_cyclic_right h₃))
  · intro h
    exact sbtw_cyclic_right (cyc_trans' h₂ (sbtw_cyclic_left h))

private theorem gap_bd_zpow {A : Subgroup (Fr n)} (hD : bd n ∈ A) {x : Fr n} (hx : x ∉ A) (k : ℤ) :
    Gap A x (x * bd n ^ k) := by
  have hk : ∀ k : ℤ, x * bd n ^ k ∉ A := fun k h =>
    hx ((A.mul_mem_cancel_right (A.zpow_mem hD k)).mp h)
  induction k with
  | zero => rw [zpow_zero, mul_one]; exact Gap.refl hx
  | succ k ih =>
    have := gap_bd hD (hk k)
    rw [mul_assoc, ← zpow_add_one] at this
    exact ih.trans this
  | pred k ih =>
    have := gap_bd hD (hk (-(k : ℤ) - 1))
    rw [mul_assoc, ← zpow_add_one, sub_add_cancel] at this
    exact ih.trans this.symm

/-- If `A₁, A₂` are finitely generated and their intersection lies in the boundary subgroup,
finitely many elements and their boundary translates meet every gap of `A₁` containing an element
of `A₂`. -/
private theorem finite_gaps {A₁ A₂ : Subgroup (Fr n)} {S₁ S₂ : Set (Fr n)} (hf₁ : S₁.Finite)
    (hf₂ : S₂.Finite)
    (hS₁ : Subgroup.closure S₁ = A₁) (hS₂ : Subgroup.closure S₂ = A₂)
    (hint : ∀ x, x ∈ A₁ → x ∈ A₂ → x ∈ Subgroup.zpowers (bd n)) :
    ∃ E : Set (Fr n), E.Finite ∧ ∀ e, e ∈ A₂ → e ∉ A₁ → ∃ e' ∈ E,
    ∃ k : ℤ, Gap A₁ e (bd n ^ k * e') := by
  classical
  let β (g : Fr n) : Fr n := if h : ∃ b, b ∈ A₂ ∧ b * g ∈ A₁ then h.choose else 1
  have hβ : ∀ g b, b ∈ A₂ → b * g ∈ A₁ → ∃ k : ℤ, b = bd n ^ k * β g := by
    intro g b hb hbg
    have h : ∃ b, b ∈ A₂ ∧ b * g ∈ A₁ := ⟨b, hb, hbg⟩
    have e : β g = h.choose := dite_eq_left h
    obtain ⟨h₁, h₂⟩ := h.choose_spec
    rw [← e] at h₁ h₂
    have h₃ : b * (β g)⁻¹ ∈ Subgroup.zpowers (bd n) := by
      apply hint
      · have := A₁.mul_mem hbg (A₁.inv_mem h₂)
        rwa [mul_inv_rev, mul_assoc, mul_inv_cancel_left] at this
      · exact A₂.mul_mem hb (A₂.inv_mem h₁)
    obtain ⟨k, hk⟩ := h₃
    change bd n ^ k = _ at hk
    exact ⟨k, by rw [hk, inv_mul_cancel_right]⟩
  let E : Set (Fr n) := (S₂ ∪ (·⁻¹) '' S₂) ∪ ⋃ t ∈ S₂,
    (β '' posS S₁ t ∪ (fun g => β g * t) '' posS S₁ t)
  refine ⟨E, ?_, ?_⟩
  · refine (hf₂.union (hf₂.image _)).union (hf₂.biUnion fun t _ => ?_)
    exact ((posS_finite hf₁ t).image _).union ((posS_finite hf₁ t).image _)
  intro e he he'
  have h1 : ¬ Gap A₁ e 1 := fun h => h.2.1 A₁.one_mem
  obtain ⟨b, hb, t, ht, hbt⟩ := exists_step hS₂ (Gap A₁ e) A₂.one_mem he
    (by rw [one_mul]; intro h; exact h1 (h.mpr (Gap.refl he')))
  have ht2 : t ∈ A₂ := hS₂ ▸ Subgroup.subset_closure ht
  -- the element of the pair outside the gap is in `A₁`, or the pair is close to `A₁`
  have close : b ∉ A₁ → b * t ∉ A₁ → ∃ g ∈ posS S₁ t, b * g ∈ A₁ := by
    intro h₁ h₂
    have : ∃ a ∈ A₁, ¬ (a < b ↔ a < b * t) := by
      by_contra hn
      push Not at hn
      apply hbt
      rw [gap_iff he' h₁, gap_iff he' h₂]
      constructor
      · intro h a ha; rw [← hn a ha]; exact h a ha
      · intro h a ha; rw [hn a ha]; exact h a ha
    obtain ⟨a, ha, hs⟩ := this
    exact close_of_sep hS₁ h₁ h₂ ha hs
  have zp : ∀ x, x ∈ A₁ → x ∈ A₂ → ∃ k : ℤ, x = bd n ^ k := by
    intro x h₁ h₂
    obtain ⟨k, hk⟩ := hint x h₁ h₂
    exact ⟨k, hk.symm⟩
  by_cases hP : Gap A₁ e b
  · have hP' : ¬ Gap A₁ e (b * t) := fun h => hbt (iff_of_true hP h)
    by_cases hbt1 : b * t ∈ A₁
    · obtain ⟨k, hk⟩ := zp _ hbt1 (A₂.mul_mem hb ht2)
      refine ⟨t⁻¹, Or.inl (Or.inr ⟨t, ht, rfl⟩), k, ?_⟩
      rwa [← hk, mul_inv_cancel_right]
    · obtain ⟨g, hg, hbg⟩ := close hP.2.1 hbt1
      obtain ⟨k, hk⟩ := hβ g b hb hbg
      refine ⟨β g, Or.inr ?_, k, by rwa [← hk]⟩
      exact Set.mem_biUnion ht (Or.inl ⟨g, hg, rfl⟩)
  · have hP' : Gap A₁ e (b * t) := by
      by_contra h; exact hbt (iff_of_false hP h)
    by_cases hb1 : b ∈ A₁
    · obtain ⟨k, hk⟩ := zp _ hb1 hb
      exact ⟨t, Or.inl (Or.inl ht), k, by rwa [← hk]⟩
    · obtain ⟨g, hg, hbg⟩ := close hb1 hP'.2.1
      obtain ⟨k, hk⟩ := hβ g b hb hbg
      refine ⟨β g * t, Or.inr ?_, k, by rwa [← mul_assoc, ← hk]⟩
      exact Set.mem_biUnion ht (Or.inr ⟨g, hg, rfl⟩)

/-- If `c` preserves two finitely generated subgroups each containing an essential element, the
first contains the boundary product and their intersection lies in its cyclic subgroup, then
`c ^ i * ftw n ^ m` fixes an essential element for some `0 < i` and integer `m`. -/
theorem step_two {A₁ A₂ : Subgroup (Fr n)} {S₁ S₂ : Set (Fr n)} (hf₁ : S₁.Finite) (hf₂ : S₂.Finite)
    (hS₁ : Subgroup.closure S₁ = A₁) (hS₂ : Subgroup.closure S₂ = A₂) (hD₁ : bd n ∈ A₁)
    (hint : ∀ x, x ∈ A₁ → x ∈ A₂ → x ∈ Subgroup.zpowers (bd n)) (he₁ : ∃ x ∈ A₁, Ess x)
    (he₂ : ∃ x ∈ A₂, Ess x) {c : BraidGroup n} (hc₁ : ∀ x, act n c x ∈ A₁ ↔ x ∈ A₁)
    (hc₂ : ∀ x, act n c x ∈ A₂ ↔ x ∈ A₂) : ∃ (i : ℕ) (m : ℤ), 0 < i ∧ ¬ Fx (c ^ i * ftw n ^ m) := by
  obtain ⟨E, hE, hgap⟩ := finite_gaps hf₁ hf₂ hS₁ hS₂ hint
  obtain ⟨e₀, he₀, he₀'⟩ := he₂
  have pw₁ : ∀ i : ℕ, ∀ x, act n (c ^ i) x ∈ A₁ ↔ x ∈ A₁ := by
    intro i
    induction i with
    | zero => intro x; rw [pow_zero, act_one]
    | succ i ih => intro x; rw [pow_succ, act_mul, ih, hc₁]
  have pw₂ : ∀ i : ℕ, ∀ x, act n (c ^ i) x ∈ A₂ ↔ x ∈ A₂ := by
    intro i
    induction i with
    | zero => intro x; rw [pow_zero, act_one]
    | succ i ih => intro x; rw [pow_succ, act_mul, ih, hc₂]
  have he₀₁ : e₀ ∉ A₁ := fun h => he₀' (hint _ h he₀)
  have H : ∀ i : ℕ, ∃ e' : E, ∃ k : ℤ, Gap A₁ (act n (c ^ i) e₀) (bd n ^ k * e') := by
    intro i
    obtain ⟨e', h₁, k, h₂⟩ :=
      hgap (act n (c ^ i) e₀) ((pw₂ i _).mpr he₀) (fun h => he₀₁ ((pw₁ i _).mp h))
    exact ⟨⟨e', h₁⟩, k, h₂⟩
  choose e' k hk using H
  have : Finite E := hE
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite e'
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm hij.symm (by omega)
  refine ⟨j - i, k i - k j, by omega, fun hF => ?_⟩
  set N := c ^ (j - i) * ftw n ^ (k i - k j) with hN
  set e := act n (c ^ i) e₀ with he
  have he1 : e ∉ A₁ := (hk i).1
  have hND : ∀ x, act n N x ∈ A₁ ↔ x ∈ A₁ := by
    intro x
    rw [hN, act_mul, pw₁, act_ftw_zpow, A₁.mul_mem_cancel_right (A₁.inv_mem (A₁.zpow_mem hD₁ _)),
      A₁.mul_mem_cancel_left (A₁.zpow_mem hD₁ _)]
  -- the gap of `e` is invariant
  have hNe : Gap A₁ e (act n N e) := by
    have e₁ : act n N e = bd n ^ (k i - k j) * act n (c ^ j) e₀ * bd n ^ (-(k i - k j)) := by
      rw [hN, act_mul, act_ftw_zpow, map_mul, map_mul, map_inv, map_zpow, act_bd, he, ← act_mul,
        ← pow_add, show j - i + i = j by omega, zpow_neg]
    have h₁ := (hk j).mul (A₁.zpow_mem hD₁ (k i - k j))
    rw [← mul_assoc, ← zpow_add, sub_add_cancel, ← hij] at h₁
    have h₂ := gap_bd_zpow hD₁ h₁.1 (-(k i - k j))
    rw [← e₁] at h₂
    exact ((hk i).trans h₁.symm).trans h₂
  have hlin := (gap_iff he1 hNe.2.1).mp hNe
  have hNinv : ∀ a ∈ A₁, act n N⁻¹ a ∈ A₁ := by
    intro a ha; rw [← hND, act_act_inv]; exact ha
  have hkeep : Kp N (lowA A₁ e) := by
    intro h
    constructor
    · rintro ⟨a, ha, h₁, h₂⟩
      refine ⟨act n N⁻¹ a, hNinv a ha, ?_, ?_⟩
      · rw [← not_lt, ← act_lt (b := N), act_act_inv, not_lt]; exact h₁
      · rw [← act_lt (b := N), act_act_inv]; exact (hlin a ha).mpr h₂
    · rintro ⟨a, ha, h₁, h₂⟩
      refine ⟨act n N a, (hND a).mpr ha, ?_, ?_⟩
      · rw [← not_lt, act_lt, not_lt]; exact h₁
      · exact (hlin _ ((hND a).mpr ha)).mp (act_lt.mpr h₂)
  have hess : ∀ x, x ∉ A₁ → Ess x := by
    rintro x hx ⟨k, rfl⟩
    exact hx (A₁.zpow_mem hD₁ k)
  -- the lower set is a cut
  obtain ⟨a₀, ha₀, ha₀'⟩ := he₁
  obtain ⟨K, hK⟩ := twist_far ha₀' (hess e he1) (hess e he1)
  have hlow : act n (ftw n ^ (K : ℤ)) a₀ ∈ lowA A₁ e := by
    refine ⟨_, ?_, le_rfl, (hK K le_rfl).1⟩
    rw [act_ftw_zpow, A₁.mul_mem_cancel_right (A₁.inv_mem (A₁.zpow_mem hD₁ _)),
      A₁.mul_mem_cancel_left (A₁.zpow_mem hD₁ _)]
    exact ha₀
  have hL : Cut (lowA A₁ e) :=
    hF.cut lowA_lower hkeep (act_ess.mpr ha₀') (hess e he1) hlow (Gap.refl he1).not_low
  obtain ⟨X, hX⟩ := hL.exists_germ
  -- deep in each cone along the germ there is an edge that leaves the gap
  have hexit : ∀ j : ℕ, ∃ (h : Fr n) (c : Ltr n), Gap A₁ e h ∧ ¬ Gap A₁ e (h * el c) ∧
    j ≤ h.norm := by
    intro j
    obtain ⟨b, hb, hb'⟩ := hX.two_sided hL (act_mono N) hkeep hF j
    obtain ⟨a, ha, hba, hae⟩ := hb
    obtain ⟨r, hr, hr'⟩ := (hX j).2
    have hm : min r e ∉ lowA A₁ e := by
      rcases min_choice r e with h' | h' <;> rw [h']
      · exact hr
      · exact (Gap.refl he1).not_low
    have hf₁ := hr' _ hm (min_le_left _ _)
    have hf₂ := gap_of_le (Gap.refl he1) hm (min_le_right _ _)
    have haL : a ∈ lowA A₁ e := ⟨a, ha, le_rfl, hae⟩
    have hpa : pre (X j) a := pre_convex hb' hf₁ hba (hL.lt_of haL hm).le
    obtain ⟨h, c, h₁, h₂, h₃⟩ := cone_exit (P := Gap A₁ e) hf₁ hpa hf₂ (fun h => h.2.1 ha)
    exact ⟨h, c, h₁, h₂, (hX j).1 ▸ h₃⟩
  choose h y hh hh' hhn using hexit
  -- these edges are close to `A₁`, so two of them differ by an element of `A₁`
  let Y : Set (Fr n) := ⋃ c : Ltr n, ({el c} ∪ posS S₁ (el c))
  have hY : Y.Finite :=
    Set.finite_iUnion fun c => (Set.finite_singleton _).union (posS_finite hf₁ _)
  have hclose : ∀ j, ∃ g : Y, h j * g ∈ A₁ := by
    intro j
    by_cases h₁ : h j * el (y j) ∈ A₁
    · exact ⟨⟨el (y j), Set.mem_iUnion.mpr ⟨y j, Or.inl rfl⟩⟩, h₁⟩
    · have : ∃ a ∈ A₁, ¬ (a < h j ↔ a < h j * el (y j)) := by
        by_contra hn
        push Not at hn
        apply hh' j
        rw [gap_iff he1 h₁]
        intro a ha
        rw [← hn a ha]
        exact (gap_iff he1 (hh j).2.1).mp (hh j) a ha
      obtain ⟨a, ha, hs⟩ := this
      obtain ⟨g, hg, hg'⟩ := close_of_sep hS₁ (hh j).2.1 h₁ ha hs
      exact ⟨⟨g, Set.mem_iUnion.mpr ⟨y j, Or.inr hg⟩⟩, hg'⟩
  choose g hg using hclose
  have : Finite Y := hY
  obtain ⟨g₀, hg₀⟩ := Finite.exists_infinite_fiber g
  have hinf : (g ⁻¹' {g₀}).Infinite := Set.infinite_coe_iff.mp hg₀
  obtain ⟨j₁, hj₁⟩ := hinf.nonempty
  obtain ⟨j₂, hj₂, hlt₂⟩ := hinf.exists_gt (h j₁).norm
  have hj₁' : g j₁ = g₀ := hj₁
  have hj₂' : g j₂ = g₀ := hj₂
  set d := h j₂ * (h j₁)⁻¹ with hd
  have hdA : d ∈ A₁ := by
    have h₁ := A₁.mul_mem (hg j₂) (A₁.inv_mem (hg j₁))
    rw [hj₁', hj₂', mul_inv_rev, mul_assoc, mul_inv_cancel_left] at h₁
    exact h₁
  have hd1 : d ≠ 1 := by
    intro h'
    rw [hd, mul_inv_eq_one] at h'
    have := hhn j₂
    rw [h'] at this
    omega
  have hdg : Gap A₁ e (d * e) := by
    have h₁ := (hh j₁).mul hdA
    rw [hd, inv_mul_cancel_right, ← hd] at h₁
    exact (hh j₂).trans h₁.symm
  obtain ⟨c₀, hc₀, hst₀, hfc⟩ := (stg_of_gap hdA hdg).exists_fixed hX (act_mono N) hkeep hd1
  exact hF _ hfc (hst₀.ess hL hX hc₀)

end MathlibExt.GroupTheory.BraidRoots.Internal
