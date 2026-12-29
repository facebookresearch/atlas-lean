/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.Stab
public import MathlibExt.GroupTheory.BraidRoots.Internal.FullTwist

/-!
# A dichotomy for braids with equal positive powers

Suppose there is an essential element and `a ^ p = b ^ p` for `p > 0`. Then `a` and `b` agree on
some essential element, or a positive power of their common power times an integer power of the
full twist fixes an essential element (`step_one`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

attribute [local instance] LinearOrder.toCircularOrder

open FreeGroup hiding map_one map_mul map_inv
open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)

variable {n : ℕ}

/-- The braid fixes only powers of the boundary product. -/
def Fx (b : BraidGroup n) : Prop := ∀ a, act n b a = a → ¬ Ess a

/-- The braid preserves the set. -/
def Kp (b : BraidGroup n) (L : Set (Fr n)) : Prop := Keeps L (act n b)

private theorem act_symm (b : BraidGroup n) : (act n b).symm = act n b⁻¹ := by
  rw [map_inv]; rfl

/-- The action of a product of braids. -/
theorem act_mul (a b : BraidGroup n) (x : Fr n) : act n (a * b) x = act n a (act n b x) := by
  rw [map_mul]; rfl

/-- The trivial braid acts trivially. -/
theorem act_one (x : Fr n) : act n 1 x = x := by rw [map_one]; rfl

/-- The inverse braid undoes the action. -/
theorem act_inv_act (b : BraidGroup n) (x : Fr n) : act n b⁻¹ (act n b x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

/-- A braid undoes the action of its inverse. -/
theorem act_act_inv (b : BraidGroup n) (x : Fr n) : act n b (act n b⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

/-- The action preserves and reflects the order. -/
theorem act_lt {b : BraidGroup n} {x y : Fr n} : act n b x < act n b y ↔ x < y :=
  (act_mono b).lt_iff_lt

/-- The action preserves essential elements. -/
theorem act_ess {b : BraidGroup n} {x : Fr n} : Ess (act n b x) ↔ Ess x := by
  have h : ∀ (b : BraidGroup n) (x : Fr n), Ess (act n b x) → Ess x := by
    rintro b x h ⟨k, rfl⟩
    apply h
    change act n b (bd n ^ k) ∈ _
    rw [map_zpow, act_bd]
    exact Subgroup.zpow_mem_zpowers _ _
  refine ⟨h b x, fun hx => h b⁻¹ _ ?_⟩
  rwa [act_inv_act]

/-- The inverse of a braid that preserves the set preserves it. -/
private theorem Kp.inv {b : BraidGroup n} {L : Set (Fr n)} (h : Kp b L) : Kp b⁻¹ L := by
  intro a; rw [← h, act_act_inv]

/-- Products of braids that preserve the set preserve it. -/
private theorem Kp.mul {a b : BraidGroup n} {L : Set (Fr n)} (h : Kp a L) (h' : Kp b L) :
    Kp (a * b) L := by
  intro x; rw [act_mul, h, h']

private theorem Fx.sign (b : BraidGroup n) (h : Fx b) {L : Set (Fr n)} (hL : Cut L) (hk : Kp b L) :
    ((∃ l, l ∈ L ∧ ∀ a, a ∈ L → l ≤ a → a < act n b a) ∧ Ev L fun a => act n b a < a) ∨
    ((∃ l, l ∈ L ∧ ∀ a, a ∈ L → l ≤ a → act n b a < a) ∧ Ev L fun a => a < act n b a) :=
  sign_change hL (act_mono b) hk (act_bc b) (by rw [act_symm]; exact act_bc _) h

/-- Under `Fx b`, the action of `b` moves every essential element. -/
private theorem Fx.ne {b : BraidGroup n} (h : Fx b) {x : Fr n} (hx : Ess x) : act n b x ≠ x :=
  fun e => h x e hx

/-- If `b` fixes nothing essential, an invariant lower set between essential elements is a cut. -/
theorem Fx.cut {b : BraidGroup n} (h : Fx b) {L : Set (Fr n)} (hl : ∀ a b, a ≤ b → b ∈ L → a ∈ L)
    (hk : Kp b L) {x y : Fr n} (hx : Ess x) (hy : Ess y) (hxL : x ∈ L) (hyL : y ∉ L) : Cut L := by
  refine ⟨hl, fun r hr => ?_, ⟨x, hxL, hx⟩, ⟨y, hyL, hy⟩⟩
  by_contra hn
  push Not at hn
  have h₁ : r ≤ act n b r := hn _ (by rwa [hk])
  have h₂ : r ≤ act n b⁻¹ r := hn _ (by rwa [hk.inv])
  have h₃ : act n b r ≤ r := by
    rw [← not_lt, ← act_lt (b := b⁻¹), act_inv_act, not_lt]; exact h₂
  have hry : r ≤ y := hn y hyL
  have hxr : x < r := by
    by_contra h'
    exact hr (hl _ _ (not_lt.mp h') hxL)
  refine h.ne ?_ (le_antisymm h₃ h₁)
  rcases lt_or_eq_of_le hry with h' | rfl
  · exact between_ess hx hy hxr h'
  · exact hy

/-- If `b` fixes nothing essential and moves two ordered essential elements towards each other,
some invariant cut separates them. -/
private theorem Fx.exists_cut {b : BraidGroup n} (h : Fx b) {x y : Fr n} (hx : Ess x) (hy : Ess y)
    (hxy : x < y) (h₁ : x < act n b x) (h₂ : act n b y < y) :
    ∃ L : Set (Fr n), Cut L ∧ Kp b L ∧ x ∈ L ∧ y ∉ L := by
  let L : Set (Fr n) := {z | ∃ w, w < act n b w ∧ w ≤ y ∧ z ≤ w}
  have hl : ∀ a b, a ≤ b → b ∈ L → a ∈ L := by
    rintro a c hac ⟨w, h₃, h₄, h₅⟩
    exact ⟨w, h₃, h₄, hac.trans h₅⟩
  have hk : Kp b L := by
    intro z
    constructor
    · rintro ⟨w, h₃, h₄, h₅⟩
      refine ⟨w, h₃, h₄, ?_⟩
      have h₆ : act n b⁻¹ w < w := by rw [← act_lt (b := b), act_act_inv]; exact h₃
      have h₇ : z ≤ act n b⁻¹ w := by
        rw [← not_lt, ← act_lt (b := b), act_act_inv, not_lt]; exact h₅
      exact h₇.trans h₆.le
    · rintro ⟨w, h₃, h₄, h₅⟩
      refine ⟨act n b w, act_lt.mpr h₃, ?_, ?_⟩
      · have : act n b w ≤ act n b y := by rw [← not_lt, act_lt, not_lt]; exact h₄
        exact this.trans h₂.le
      · rw [← not_lt, act_lt, not_lt]; exact h₅
  have hxL : x ∈ L := ⟨x, h₁, hxy.le, le_rfl⟩
  have hyL : y ∉ L := by
    rintro ⟨w, h₃, h₄, h₅⟩
    have : w = y := le_antisymm h₄ h₅
    subst this
    exact lt_asymm h₂ h₃
  exact ⟨L, h.cut hl hk hx hy hxL hyL, hk, hxL, hyL⟩

/-- If `Fx b` holds, then `b⁻¹` also fixes no essential element. -/
private theorem Fx.inv {b : BraidGroup n} (h : Fx b) : Fx b⁻¹ := by
  intro a ha
  apply h
  conv_lhs => rw [← ha]
  exact act_act_inv _ _

/-- If `b` fixes nothing essential, an invariant cut separates any two essential elements it moves
in opposite directions. -/
private theorem Fx.exists_cut' {b : BraidGroup n} (h : Fx b) {x y : Fr n} (hx : Ess x) (hy : Ess y)
    (hxy : x < y) (hs : ¬ (x < act n b x ↔ y < act n b y)) :
    ∃ L : Set (Fr n), Cut L ∧ Kp b L ∧ x ∈ L ∧ y ∉ L := by
  have hx' := h.ne hx
  have hy' := h.ne hy
  by_cases h₁ : x < act n b x
  · have h₂ : act n b y < y := by
      rcases lt_or_gt_of_ne hy' with h₂ | h₂
      · exact h₂
      · exact absurd (iff_of_true h₁ h₂) hs
    exact h.exists_cut hx hy hxy h₁ h₂
  · have h₂ : y < act n b y := by
      by_contra h₂; exact hs (iff_of_false h₁ h₂)
    have h₁' : act n b x < x := lt_of_le_of_ne (not_lt.mp h₁) hx'
    obtain ⟨L, h₃, h₄, h₅⟩ := h.inv.exists_cut hx hy hxy
      (by rw [← act_lt (b := b), act_act_inv]; exact h₁')
      (by rw [← act_lt (b := b), act_act_inv]; exact h₂)
    refine ⟨L, h₃, ?_, h₅⟩
    have := h₄.inv
    rwa [inv_inv] at this

private theorem ev_exists_below {L : Set (Fr n)} {P : Fr n → Prop} (h : Ev L P) {y : Fr n}
    (hy : y ∉ L) :
    ∃ s, s ∉ L ∧ s ≤ y ∧ P s := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨min r y, ?_, min_le_right _ _, h _ ?_ (min_le_left _ _)⟩ <;>
    rcases min_choice r y with e | e <;> rw [e] <;> assumption

/-- If `b` fixes nothing essential, each of its invariant cuts is isolated from the others. -/
private theorem Fx.isolated {b : BraidGroup n} (h : Fx b) {L : Set (Fr n)} (hL : Cut L)
    (hk : Kp b L) :
    ∃ l g, l ∈ L ∧ g ∉ L ∧ ∀ L' : Set (Fr n), Cut L' → Kp b L' → l ∈ L' → g ∉ L' → L' = L := by
  -- the direction of motion is constant on each side
  have key : ∃ l g, l ∈ L ∧ g ∉ L ∧ (∀ a c, a ∈ L → c ∈ L → l ≤ a → l ≤ c →
      (a < act n b a ↔ c < act n b c)) ∧ (∀ a c, a ∉ L → c ∉ L → a ≤ g → c ≤ g →
      (a < act n b a ↔ c < act n b c)) := by
    rcases h.sign b hL hk with ⟨⟨l, hl, h₁⟩, g, hg, h₂⟩ | ⟨⟨l, hl, h₁⟩, g, hg, h₂⟩
    · refine ⟨l, g, hl, hg, fun a c ha hc h₃ h₄ => iff_of_true (h₁ a ha h₃) (h₁ c hc h₄),
        fun a c ha hc h₃ h₄ => iff_of_false (lt_asymm (h₂ a ha h₃)) (lt_asymm (h₂ c hc h₄))⟩
    · refine ⟨l, g, hl, hg, fun a c ha hc h₃ h₄ => iff_of_false (lt_asymm (h₁ a ha h₃))
        (lt_asymm (h₁ c hc h₄)), fun a c ha hc h₃ h₄ => iff_of_true (h₂ a ha h₃) (h₂ c hc h₄)⟩
  obtain ⟨l, g, hl, hg, hc₁, hc₂⟩ := key
  refine ⟨l, g, hl, hg, fun L' hL' hk' hl' hg' => ?_⟩
  -- an element between two different invariant cuts gives a contradiction
  have flip : ∀ (M : Set (Fr n)), Cut M → Kp b M → ∀ l' g', l' ∈ M → g' ∉ M →
      ∃ a c, a ∈ M ∧ l' ≤ a ∧ c ∉ M ∧ c ≤ g' ∧ ¬ (a < act n b a ↔ c < act n b c) := by
    intro M hM hkM l' g' hl' hg'
    rcases h.sign b hM hkM with ⟨⟨u, hu, h₁⟩, h₂⟩ | ⟨⟨u, hu, h₁⟩, h₂⟩
    · obtain ⟨c, hc, hcg, h₃⟩ := ev_exists_below h₂ hg'
      have hm : max u l' ∈ M := by rcases max_choice u l' with e | e <;> rw [e] <;> assumption
      refine ⟨max u l', c, hm, le_max_right _ _, hc, hcg, ?_⟩
      intro e
      exact lt_asymm h₃ (e.mp (h₁ _ hm (le_max_left _ _)))
    · obtain ⟨c, hc, hcg, h₃⟩ := ev_exists_below h₂ hg'
      have hm : max u l' ∈ M := by rcases max_choice u l' with e | e <;> rw [e] <;> assumption
      refine ⟨max u l', c, hm, le_max_right _ _, hc, hcg, ?_⟩
      intro e
      exact lt_asymm (h₁ _ hm (le_max_left _ _)) (e.mpr h₃)
  apply Set.eq_of_subset_of_subset
  · intro z hz
    by_contra hzL
    -- `L` is strictly smaller than `L'`; look at the cut `L'` from inside the region above `L`
    have hzl : l < z := hL.lt_of hl hzL
    obtain ⟨a, c, ha, hza, hc, hcg, hne⟩ := flip L' hL' hk' z g hz hg'
    have haL : a ∉ L := fun h' => hzL (hL.lower _ _ hza h')
    have hcL : c ∉ L := fun h' => hc (hL'.lower _ _ (hL.lt_of h' hzL).le hz)
    exact hne (hc₂ a c haL hcL ((hL'.lt_of ha hg').le) hcg)
  · intro z hz
    by_contra hzL
    obtain ⟨a, c, ha, hla, hc, hcz, hne⟩ := flip L' hL' hk' l z hl' hzL
    have hcL : c ∈ L := hL.lower _ _ hcz hz
    have haL : a ∈ L := hL.lower _ _ (hL'.lt_of ha hc).le hcL
    exact hne (hc₁ a c haL hcL hla (hla.trans (hL'.lt_of ha hc).le))

/-- If `b` fixes nothing essential, any sequence of its invariant cuts separating two fixed
essential bounds repeats a cut. -/
private theorem Fx.not_injective {b : BraidGroup n} (h : Fx b) {M : ℕ → Set (Fr n)}
    (hM : ∀ i, Cut (M i))
    (hk : ∀ i, Kp b (M i)) {x y : Fr n} (hx : Ess x) (hy : Ess y) (hxM : ∀ i, x ∈ M i)
    (hyM : ∀ i, y ∉ M i) : ¬ Function.Injective M := by
  intro hinj
  let T : Set (Fr n) := {z | {i | z ∈ M i}.Infinite}
  have hTl : ∀ a b, a ≤ b → b ∈ T → a ∈ T := by
    intro a c hac hc
    exact Set.Infinite.mono (fun i hi => (hM i).lower _ _ hac hi) hc
  have hTk : Kp b T := by
    intro z
    change Set.Infinite _ ↔ Set.Infinite _
    have : {i | act n b z ∈ M i} = {i | z ∈ M i} := by
      ext i; exact hk i z
    rw [this]
  have hxT : x ∈ T := by
    change Set.Infinite _
    have : {i | x ∈ M i} = Set.univ := by ext i; simp [hxM i]
    rw [this]; exact Set.infinite_univ
  have hyT : y ∉ T := by
    intro hh
    have : {i | y ∈ M i} = ∅ := by ext i; simp [hyM i]
    change Set.Infinite _ at hh
    rw [this] at hh
    exact hh Set.finite_empty
  have hT := h.cut hTl hTk hx hy hxT hyT
  obtain ⟨l, g, hl, hg, hiso⟩ := h.isolated hT hTk
  have hg' : {i | g ∈ M i}.Finite := Set.not_infinite.mp hg
  have : ({i | l ∈ M i} \ {i | g ∈ M i}).Infinite := Set.Infinite.sdiff hl hg'
  obtain ⟨i, hi, hi'⟩ := this.nonempty
  obtain ⟨j, ⟨hj, hj'⟩, hij⟩ := this.exists_gt i
  apply hij.ne'
  apply hinj
  rw [hiso _ (hM j) (hk j) hj hj', hiso _ (hM i) (hk i) hi hi']

/-- The image of a set under a braid. -/
private def mv (g : BraidGroup n) (L : Set (Fr n)) : Set (Fr n) := {z | act n g⁻¹ z ∈ L}

private theorem mv_mul (g h : BraidGroup n) (L : Set (Fr n)) : mv (g * h) L = mv g (mv h L) := by
  ext z; simp only [mv, Set.mem_ofPred_eq, mul_inv_rev, act_mul]

private theorem mv_eq_iff {g : BraidGroup n} {L : Set (Fr n)} : mv g L = L ↔ Kp g L := by
  constructor
  · intro h a
    conv_rhs => rw [← act_inv_act g a]
    exact (Set.ext_iff.mp h (act n g a)).symm
  · intro h
    ext z
    exact h.inv z

private theorem mv_cut {g : BraidGroup n} {L : Set (Fr n)} (hL : Cut L) : Cut (mv g L) := by
  refine ⟨fun a b hab hb => ?_, fun r hr => ?_, ?_, ?_⟩
  · refine hL.lower _ _ ?_ hb
    rw [← not_lt, act_lt, not_lt]; exact hab
  · obtain ⟨s, hs, hlt⟩ := hL.nomin _ hr
    refine ⟨act n g s, by change act n g⁻¹ (act n g s) ∉ L; rwa [act_inv_act], ?_⟩
    rw [← act_lt (b := g⁻¹), act_inv_act]; exact hlt
  · obtain ⟨l, hl, hl'⟩ := hL.low
    exact ⟨act n g l, by change act n g⁻¹ (act n g l) ∈ L; rwa [act_inv_act], act_ess.mpr hl'⟩
  · obtain ⟨l, hl, hl'⟩ := hL.high
    exact ⟨act n g l, by change act n g⁻¹ (act n g l) ∉ L; rwa [act_inv_act], act_ess.mpr hl'⟩

/-- Two braids whose actions commute. -/
private def AC (b g : BraidGroup n) : Prop := Commute (act n b) (act n g)

private theorem AC.apply {b g : BraidGroup n} (h : AC b g) (x : Fr n) :
    act n b (act n g x) = act n g (act n b x) := DFunLike.congr_fun h.eq x

/-- Commuting actions are symmetric. -/
private theorem AC.symm {b g : BraidGroup n} (h : AC b g) : AC g b := Commute.symm h

/-- If the actions of `b` and `g` commute, so do those of `b` and `g⁻¹`. -/
private theorem AC.inv_right {b g : BraidGroup n} (h : AC b g) : AC b g⁻¹ := by
  unfold AC; rw [map_inv]; exact Commute.inv_right h

/-- If the action of `b` commutes with those of `g` and `g'`, it commutes with that of `g * g'`. -/
private theorem AC.mul_right {b g g' : BraidGroup n} (h : AC b g) (h' : AC b g') :
    AC b (g * g') := by
  unfold AC; rw [map_mul]; exact Commute.mul_right h h'

/-- If two actions commute, the first commutes with every natural power of the second. -/
private theorem AC.pow_right {b g : BraidGroup n} (h : AC b g) (k : ℕ) : AC b (g ^ k) := by
  unfold AC; rw [map_pow]; exact Commute.pow_right h k

/-- If two actions commute, the first commutes with every integer power of the second. -/
private theorem AC.zpow_right {b g : BraidGroup n} (h : AC b g) (k : ℤ) : AC b (g ^ k) := by
  unfold AC; rw [map_zpow]; exact Commute.zpow_right h k

/-- The full twist commutes with every braid in the action. -/
private theorem ac_ftw (b : BraidGroup n) : AC b (ftw n) := by
  unfold AC
  ext x : 1
  change act n b (act n (ftw n) x) = act n (ftw n) (act n b x)
  rw [act_ftw, MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv, act_bd]

private theorem mv_kp {b g : BraidGroup n} (h : AC b g) {L : Set (Fr n)} (hk : Kp b L) :
    Kp b (mv g L) := by
  intro z
  change act n g⁻¹ (act n b z) ∈ L ↔ act n g⁻¹ z ∈ L
  rw [← h.inv_right.apply, hk]

/-- Right multiplication by a nonnegative power of the boundary cannot decrease an essential
element. -/
private theorem lt_mul_bd {a : Fr n} (ha : Ess a) (k : ℕ) : a ≤ a * bd n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    have ha' : Ess (a * bd n ^ k) := by
      intro h
      exact ha ((Subgroup.mul_mem_cancel_right _
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) k)).mp h)
    set z := a * bd n ^ k with hz
    rw [pow_succ, ← mul_assoc, ← hz]
    have hzb : z * bd n ≠ 1 := by
      intro h
      apply ha'
      rw [eq_inv_of_mul_eq_one_left h]
      exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
    have hz1 : z⁻¹ ≠ 1 := inv_ne_one.mpr ha'.ne_one
    have h₁ : sbtw 1 (bd n) z⁻¹ := by
      rw [cyc_one (bd_ne_one ha.pos)]
      refine lt_of_le_of_ne (bd_le hz1) ?_
      intro h
      apply hzb
      rw [h, mul_inv_cancel]
    rw [← cyc_mul_iff z, mul_one, mul_inv_cancel] at h₁
    exact ((cyc_one ha'.ne_one).mp (sbtw_cyclic_right h₁)).le

/-- On an essential element, sufficiently large positive powers of the full twist act below a given
essential lower bound, and the opposite powers act above a given essential upper bound. -/
theorem twist_far {a l g : Fr n} (ha : Ess a) (hl : Ess l) (hg : Ess g) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    act n (ftw n ^ (k : ℤ)) a < l ∧ g < act n (ftw n ^ (-(k : ℤ))) a := by
  have hinj : Function.Injective fun k : ℤ => bd n ^ k :=
    IsMulTorsionFree.zpow_right_injective (bd_ne_one ha.pos)
  have hess : ∀ k : ℤ, Ess (act n (ftw n ^ k) a) := fun k => act_ess.mpr ha
  have hne : ∀ k : ℤ, bd n ^ k * a ≠ 1 := fun k => ((ess_mul k).mpr ha).ne_one
  have f₁ : {k : ℕ | 0 < k ∧ l < bd n ^ (k : ℤ) * a}.Finite := by
    refine ((finite_crossing l a).preimage
      ((hinj.comp Nat.cast_injective).injOn (s := _))).subset ?_
    rintro k ⟨h₀, h₁⟩
    refine crosses_iff_sbtw.mpr
      (Or.inl ⟨(cyc_one ?_).mpr (bd_pow_lt hl k), (cyc_one hl.ne_one).mpr h₁⟩)
    intro e
    have := hinj (e.trans (zpow_zero _).symm)
    simp at this; omega
  have f₂ : {k : ℕ | bd n ^ (-(k : ℤ) - 1) * a < g}.Finite := by
    have hinj' : Function.Injective fun k : ℕ => bd n ^ (-(k : ℤ) - 1) := by
      intro i j hij
      have := hinj hij
      omega
    refine ((finite_crossing g a).preimage (hinj'.injOn (s := _))).subset ?_
    intro k h₁
    exact crosses_iff_sbtw.mpr
      (Or.inr ⟨(cyc_one (hne _)).mpr h₁, (cyc_one hg.ne_one).mpr (lt_bd_pow hg k)⟩)
  obtain ⟨A, hA⟩ := f₁.bddAbove
  obtain ⟨B, hB⟩ := f₂.bddAbove
  refine ⟨A + B + 2, fun k hk => ⟨?_, ?_⟩⟩
  · have h₁ : ¬ l < bd n ^ (k : ℤ) * a := by
      intro h
      have := hA ⟨by omega, h⟩
      omega
    refine lt_of_le_of_ne ?_ ?_
    · refine le_trans ?_ (not_lt.mp h₁)
      have := lt_mul_bd (hess k) k
      rw [act_ftw_zpow, ← zpow_natCast, inv_mul_cancel_right] at this
      rwa [act_ftw_zpow]
    · intro h
      -- compare with the next translate
      have h₂ : ¬ l < bd n ^ (k : ℤ) * a := h₁
      have h₃ := lt_mul_bd (hess k) k
      rw [act_ftw_zpow, ← zpow_natCast, inv_mul_cancel_right] at h₃
      have h₄ : bd n ^ (k : ℤ) * a = l := le_antisymm (not_lt.mp h₂) (by
        rw [act_ftw_zpow] at h; rw [← h] at *; exact h₃)
      rw [act_ftw_zpow, h₄] at h
      have h₅ : bd n ^ (k : ℤ) = 1 := by
        have := mul_eq_left.mp h
        rwa [inv_eq_one] at this
      have := hinj (h₅.trans (zpow_zero _).symm)
      simp at this; omega
  · have h₁ : ¬ bd n ^ (-((k - 1 : ℕ) : ℤ) - 1) * a < g := by
      intro h
      have := hB h
      omega
    have e : -((k - 1 : ℕ) : ℤ) - 1 = -(k : ℤ) := by omega
    rw [e] at h₁
    have h₃ := lt_mul_bd ((ess_mul (-(k : ℤ))).mpr ha) k
    have e₂ : bd n ^ (-(k : ℤ)) * a * bd n ^ k = act n (ftw n ^ (-(k : ℤ))) a := by
      rw [act_ftw_zpow, zpow_neg, inv_inv, zpow_natCast]
    rw [e₂] at h₃
    refine lt_of_le_of_ne ((not_lt.mp h₁).trans h₃) ?_
    intro h
    have h₄ : bd n ^ (-(k : ℤ)) * a = g := le_antisymm (h ▸ h₃) (not_lt.mp h₁)
    rw [← e₂, h₄] at h
    have h₅ := (mul_eq_left.mp h.symm)
    rw [← zpow_natCast] at h₅
    have := hinj (h₅.trans (zpow_zero _).symm)
    simp at this; omega

/-- Given an essential `y`, some integer power of the full twist moves the cut to one containing
the image of `y` under the full twist but not `y`. -/
private theorem normalize_cut {L : Set (Fr n)} (hL : Cut L) {y : Fr n} (hy : Ess y) :
    ∃ m : ℤ, act n (ftw n) y ∈ mv (ftw n ^ m) L ∧ y ∉ mv (ftw n ^ m) L := by
  classical
  obtain ⟨l, hl, hl'⟩ := hL.low
  obtain ⟨g, hg, hg'⟩ := hL.high
  obtain ⟨K, hK⟩ := twist_far hy hl' hg'
  -- the first power that brings `y` below the cut
  have hex : ∃ j : ℕ, act n (ftw n ^ (-(K : ℤ) + j)) y ∈ L := by
    refine ⟨2 * K, ?_⟩
    have := (hK K le_rfl).1
    rw [show -(K : ℤ) + ((2 * K : ℕ) : ℤ) = K by push_cast; ring]
    exact hL.lower _ _ this.le hl
  have hj := Nat.find_spec hex
  set j := Nat.find hex with hjdef
  have hj0 : j ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, add_zero] at hj
    exact hg (hL.lower _ _ (hK K le_rfl).2.le hj)
  have hj1 : act n (ftw n ^ (-(K : ℤ) + (j - 1 : ℕ))) y ∉ L := Nat.find_min hex (by omega)
  refine ⟨-(-(K : ℤ) + (j - 1 : ℕ)), ?_, ?_⟩
  · change act n _ (act n _ y) ∈ L
    rw [← act_mul, zpow_neg, inv_inv, ← zpow_add_one]
    rwa [show -(K : ℤ) + ((j - 1 : ℕ) : ℤ) + 1 = -(K : ℤ) + (j : ℤ) by omega]
  · change act n _ y ∉ L
    rwa [zpow_neg, inv_inv]

/-- If `b` fixes nothing essential and its action commutes with that of `c`, then for each
`b`-invariant cut a positive power of `c` times an integer power of the full twist preserves it. -/
private theorem Fx.exists_power {b c : BraidGroup n} (h : Fx b) (hbc : AC b c) {L : Set (Fr n)}
    (hL : Cut L) (hk : Kp b L) : ∃ (i : ℕ) (m : ℤ), 0 < i ∧ Kp (c ^ i * ftw n ^ m) L := by
  obtain ⟨y, hy, hy'⟩ := hL.high
  have hcut : ∀ i : ℕ, Cut (mv (c ^ i) L) := fun i => mv_cut hL
  choose m hm hm' using fun i : ℕ => normalize_cut (hcut i) hy'
  have hn := h.not_injective (M := fun i => mv (ftw n ^ m i) (mv (c ^ i) L))
    (fun i => mv_cut (hcut i))
    (fun i => mv_kp ((ac_ftw b).zpow_right _) (mv_kp (hbc.pow_right i) hk))
    (act_ess.mpr hy') hy' hm hm'
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i, j, hij, hne⟩ := hn
  simp only [← mv_mul] at hij
  -- reorder so that the first exponent is the smaller one
  have key : ∀ i j : ℕ, i < j → mv (ftw n ^ m i * c ^ i) L = mv (ftw n ^ m j * c ^ j) L →
      ∃ (i : ℕ) (m : ℤ), 0 < i ∧ Kp (c ^ i * ftw n ^ m) L := by
    intro i j hlt e
    refine ⟨j - i, m j - m i, by omega, ?_⟩
    rw [← mv_eq_iff]
    have e₁ : mv ((ftw n ^ m i * c ^ i)⁻¹ * (ftw n ^ m j * c ^ j)) L = L := by
      rw [mv_mul, ← e, ← mv_mul, inv_mul_cancel, mv_eq_iff]
      intro a; rw [act_one]
    rw [mv_eq_iff] at e₁ ⊢
    unfold Kp at e₁ ⊢
    convert e₁ using 1
    have hc : Commute (act n (ftw n)) (act n c) := (ac_ftw c).symm
    have e₂ : c ^ j = c ^ i * c ^ (j - i) := by rw [← pow_add]; congr 1; omega
    rw [e₂]
    simp only [map_mul, map_inv, map_pow, map_zpow, mul_inv_rev]
    have hc₁ : Commute (act n (ftw n) ^ m i) (act n c ^ i) := (hc.zpow_left _).pow_right _
    have hc₂ : Commute (act n (ftw n) ^ m j) (act n c ^ i) := (hc.zpow_left _).pow_right _
    have hc₃ : Commute (act n (ftw n) ^ (m j - m i)) (act n c ^ (j - i)) :=
      (hc.zpow_left _).pow_right _
    rw [← hc₃.eq, zpow_sub]
    have hc₄ : (act n c ^ i)⁻¹ * (act n (ftw n) ^ m i)⁻¹ =
      (act n (ftw n) ^ m i)⁻¹ * (act n c ^ i)⁻¹ := by
      rw [← mul_inv_rev, ← mul_inv_rev, hc₁.eq]
    rw [hc₄]
    have hc₅ : (act n c ^ i)⁻¹ * (act n (ftw n) ^ m j * (act n c ^ i * act n c ^ (j - i))) =
        act n (ftw n) ^ m j * act n c ^ (j - i) := by
      rw [← mul_assoc _ (act n c ^ i), hc₂.eq, mul_assoc, inv_mul_cancel_left]
    rw [mul_assoc (act n (ftw n) ^ m i)⁻¹, hc₅]
    have hc₆ : Commute (act n (ftw n) ^ m j) (act n (ftw n) ^ m i)⁻¹ :=
      ((Commute.refl _).zpow_left _).zpow_right _ |>.inv_right
    rw [← mul_assoc, hc₆.eq]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key _ _ hlt hij
  · exact key _ _ hlt hij.symm

private theorem mv_mono {g : BraidGroup n} {L M : Set (Fr n)} (h : L ⊆ M) : mv g L ⊆ mv g M :=
  fun _ hz => h hz

private theorem Cut.total {L M : Set (Fr n)} (hL : Cut L) (hM : Cut M) : L ⊆ M ∨ M ⊆ L := by
  by_contra h
  push Not at h
  obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := (⟨Set.not_subset.mp h.1, Set.not_subset.mp h.2⟩ :
    (∃ a ∈ L, a ∉ M) ∧ ∃ a ∈ M, a ∉ L)
  exact lt_asymm (hL.lt_of hx hy') (hM.lt_of hy hx')

/-- If `b` fixes nothing essential and its action commutes with that of `g`, and `g` preserves some
cut, then `g` preserves every `b`-invariant cut. -/
private theorem Fx.common_cuts {b g : BraidGroup n} (h : Fx b) (hbg : AC b g) {L : Set (Fr n)}
    (hL : Cut L)
    (hk' : Kp g L) {M : Set (Fr n)} (hM : Cut M) (hkM : Kp b M) : Kp g M := by
  obtain ⟨x₀, hx₀, hx₀'⟩ := hL.low
  obtain ⟨y₀, hy₀, hy₀'⟩ := hL.high
  obtain ⟨l, hl, hl'⟩ := hM.low
  obtain ⟨u, hu, hu'⟩ := hM.high
  obtain ⟨K, hK⟩ := twist_far hy₀' hl' hu'
  obtain ⟨K', hK'⟩ := twist_far hx₀' hl' hu'
  have s₁ : mv (ftw n ^ (K : ℤ)) L ⊆ M := by
    intro z hz
    refine hM.lower _ _ ?_ hl
    have h₁ := hL.lt_of hz hy₀
    rw [← act_lt (b := ftw n ^ (K : ℤ)), act_act_inv] at h₁
    exact (h₁.trans (hK K le_rfl).1).le
  have s₂ : M ⊆ mv (ftw n ^ (-(K' : ℤ))) L := by
    intro z hz
    refine hL.lower _ x₀ ?_ hx₀
    rw [← not_lt, ← act_lt (b := ftw n ^ (-(K' : ℤ))), act_act_inv, not_lt]
    exact ((hM.lt_of hz hu).trans (hK' K' le_rfl).2).le
  have inv : ∀ (i : ℕ) (k : ℤ), mv (g ^ i) (mv (ftw n ^ k) L) = mv (ftw n ^ k) L := by
    intro i k
    rw [mv_eq_iff]
    have : Kp g (mv (ftw n ^ k) L) := mv_kp ((ac_ftw g).zpow_right k) hk'
    induction i with
    | zero => rw [pow_zero]; intro a; rw [act_one]
    | succ i ih => rw [pow_succ]; exact ih.mul this
  have hn := h.not_injective (M := fun i => mv (g ^ i) M) (fun i => mv_cut hM)
    (fun i => mv_kp (hbg.pow_right i) hkM) (x := act n (ftw n ^ (K : ℤ)) x₀)
    (y := act n (ftw n ^ (-(K' : ℤ))) y₀) (act_ess.mpr hx₀') (act_ess.mpr hy₀')
    (fun i => mv_mono s₁ (by rw [inv]; change act n _ (act n _ x₀) ∈ L; rwa [act_inv_act]))
    (fun i hi => by
      have := mv_mono (g := g ^ i) s₂ hi
      rw [inv] at this
      change act n _ (act n _ y₀) ∈ L at this
      rw [act_inv_act] at this
      exact hy₀ this)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i, j, hij, hne⟩ := hn
  have key : ∀ i j : ℕ, i < j → mv (g ^ i) M = mv (g ^ j) M → Kp g M := by
    intro i j hlt e
    obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    have e₁ : mv (g ^ (d + 1)) M = M := by
      have := congrArg (mv (g ^ i)⁻¹) e
      rw [← mv_mul, ← mv_mul, inv_mul_cancel, pow_add, inv_mul_cancel_left] at this
      rw [← this, mv_eq_iff]
      intro a; rw [act_one]
    rw [← mv_eq_iff]
    rcases Cut.total hM (mv_cut (g := g) hM) with hs | hs
    · have mono : ∀ k : ℕ, mv g M ⊆ mv (g ^ (k + 1)) M := by
        intro k
        induction k with
        | zero => rw [zero_add, pow_one]
        | succ k ih =>
          refine ih.trans ?_
          rw [pow_succ (n := k + 1), mv_mul]
          exact mv_mono hs
      exact Set.Subset.antisymm ((mono d).trans e₁.subset) hs
    · have mono : ∀ k : ℕ, mv (g ^ (k + 1)) M ⊆ mv g M := by
        intro k
        induction k with
        | zero => rw [zero_add, pow_one]
        | succ k ih =>
          refine Set.Subset.trans ?_ ih
          rw [pow_succ (n := k + 1), mv_mul]
          exact mv_mono hs
      exact Set.Subset.antisymm hs (e₁.symm.subset.trans (mono d))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key _ _ hlt hij
  · exact key _ _ hlt hij.symm

/-- If two braids act by commuting automorphisms, fix no essential element and preserve a common
cut, whether the two actions move an essential element in the same direction is independent of the
choice of that element. -/
private theorem same_sign {b g : BraidGroup n} (hb : Fx b) (hg : Fx g) (hbg : AC b g)
    {L : Set (Fr n)}
    (hL : Cut L) (hk : Kp b L) (hk' : Kp g L) {x y : Fr n} (hx : Ess x) (hy : Ess y) :
    (x < act n b x ↔ x < act n g x) ↔ (y < act n b y ↔ y < act n g y) := by
  let s (z : Fr n) : Prop := z < act n b z ↔ z < act n g z
  suffices H : ∀ x y : Fr n, Ess x → Ess y → x < y → (s x ↔ s y) by
    rcases lt_trichotomy x y with h | rfl | h
    · exact H x y hx hy h
    · exact Iff.rfl
    · exact (H y x hy hx h).symm
  intro x y hx hy hxy
  by_contra hs
  let M : Set (Fr n) := {z | ∃ w, Ess w ∧ (s w ↔ s x) ∧ w ≤ y ∧ z ≤ w}
  have hMl : ∀ a b, a ≤ b → b ∈ M → a ∈ M := by
    rintro a c hac ⟨w, h₁, h₂, h₃, h₄⟩
    exact ⟨w, h₁, h₂, h₃, hac.trans h₄⟩
  have hxM : x ∈ M := ⟨x, hx, Iff.rfl, hxy.le, le_rfl⟩
  have hyM : y ∉ M := by
    rintro ⟨w, h₁, h₂, h₃, h₄⟩
    have : w = y := le_antisymm h₃ h₄
    subst this
    exact hs h₂.symm
  -- elements just above `M`
  have above : ∀ r, r ∉ M → r ≤ y → Ess r ∧ ¬ (s r ↔ s x) := by
    intro r hr hry
    have hxr : x < r := by
      by_contra h'; exact hr (hMl _ _ (not_lt.mp h') hxM)
    have hre : Ess r := by
      rcases lt_or_eq_of_le hry with h' | rfl
      · exact between_ess hx hy hxr h'
      · exact hy
    exact ⟨hre, fun h' => hr ⟨r, hre, h', hry, le_rfl⟩⟩
  by_cases hkM : Kp b M
  · have hM := hb.cut hMl hkM hx hy hxM hyM
    have hkM' := hb.common_cuts hbg hL hk' hM hkM
    -- both signs flip at `M`
    have flip : ∀ {c : BraidGroup n}, Fx c → Kp c M → ∃ l, l ∈ M ∧ ∃ r, r ∉ M ∧
        ∀ w z, w ∈ M → l ≤ w → z ∉ M → z ≤ r → (w < act n c w ↔ ¬ z < act n c z) := by
      intro c hc hcM
      rcases hc.sign c hM hcM with ⟨⟨l, hl, h₁⟩, r, hr, h₂⟩ | ⟨⟨l, hl, h₁⟩, r, hr, h₂⟩
      · exact ⟨l, hl, r, hr, fun w z hw hlw hz hzr =>
          iff_of_true (h₁ w hw hlw) (lt_asymm (h₂ z hz hzr))⟩
      · exact ⟨l, hl, r, hr, fun w z hw hlw hz hzr =>
          iff_of_false (lt_asymm (h₁ w hw hlw)) (not_not.mpr (h₂ z hz hzr))⟩
    obtain ⟨l, hl, r, hr, h₁⟩ := flip hb hkM
    obtain ⟨l', hl', r', hr', h₂⟩ := flip hg hkM'
    have hm : max l l' ∈ M := by rcases max_choice l l' with e | e <;> rw [e] <;> assumption
    obtain ⟨w, hw, hw', hwy, hlw⟩ := hm
    have hwM : w ∈ M := ⟨w, hw, hw', hwy, le_rfl⟩
    have hrm : min (min r r') y ∉ M := by
      rcases min_choice (min r r') y with e | e <;> rw [e]
      · rcases min_choice r r' with e | e <;> rw [e] <;> assumption
      · exact hyM
    obtain ⟨_, h₃⟩ := above _ hrm (min_le_right _ _)
    apply h₃
    rw [← hw']
    have h₄ := h₁ w _ hwM ((le_max_left _ _).trans hlw) hrm
      ((min_le_left _ _).trans (min_le_left _ _))
    have h₅ := h₂ w _ hwM ((le_max_right _ _).trans hlw) hrm
      ((min_le_left _ _).trans (min_le_right _ _))
    change (_ ↔ _) ↔ (_ ↔ _)
    rw [h₄, h₅, not_iff_not]
  · -- no invariant cut separates two points on the two sides of `M`
    have hsep : ∃ l r, l ∈ M ∧ r ∉ M ∧ ∀ L' : Set (Fr n), Kp b L' → (l ∈ L' ↔ r ∈ L') := by
      unfold Kp Keeps at hkM
      push Not at hkM
      obtain ⟨z, h | h⟩ := hkM
      · exact ⟨_, _, h.1, h.2, fun L' hL' => hL' z⟩
      · exact ⟨_, _, h.2, h.1, fun L' hL' => (hL' z).symm⟩
    obtain ⟨l, r, ⟨w, hw, hw', hwy, hlw⟩, hr, hsep⟩ := hsep
    have hrm : min r y ∉ M := by rcases min_choice r y with e | e <;> rw [e] <;> assumption
    obtain ⟨hre, h₃⟩ := above _ hrm (min_le_right _ _)
    have hwr : w < min r y := by
      by_contra h'
      exact hrm ⟨w, hw, hw', hwy, not_lt.mp h'⟩
    have hdiff : ¬ (w < act n b w ↔ min r y < act n b (min r y)) ∨
        ¬ (w < act n g w ↔ min r y < act n g (min r y)) := by
      by_contra h'
      push Not at h'
      apply h₃
      rw [← hw']
      change (_ ↔ _) ↔ (_ ↔ _)
      rw [h'.1, h'.2]
    have fin : ∀ L' : Set (Fr n), Cut L' → Kp b L' → w ∈ L' → min r y ∉ L' → False := by
      intro L' hL' hk₁ hw₁ hr₁
      have h₁ : l ∈ L' := hL'.lower _ _ hlw hw₁
      exact hr₁ (hL'.lower _ _ (min_le_left _ _) ((hsep L' hk₁).mp h₁))
    rcases hdiff with hd | hd
    · obtain ⟨L', h₁, h₂, h₄, h₅⟩ := hb.exists_cut' hw hre hwr hd
      exact fin L' h₁ h₂ h₄ h₅
    · obtain ⟨L', h₁, h₂, h₄, h₅⟩ := hg.exists_cut' hw hre hwr hd
      exact fin L' h₁ (hg.common_cuts hbg.symm hL hk h₁ h₂) h₄ h₅

/-- If `a ^ p = b ^ p` with `0 < p` and an essential element exists, the actions agree on some
essential element or `(a ^ p) ^ i * ftw n ^ m` fixes one for some `0 < i` and integer `m`. -/
theorem step_one {a b : BraidGroup n} {p : ℕ} (hp : 0 < p) (h : a ^ p = b ^ p) {e : Fr n}
    (he : Ess e) : (∃ x, Ess x ∧ act n a x = act n b x) ∨
      ∃ (i : ℕ) (m : ℤ), 0 < i ∧ ¬ Fx ((a ^ p) ^ i * ftw n ^ m) := by
  by_cases hκ : Fx (a * b⁻¹)
  swap
  · left
    unfold Fx at hκ
    push Not at hκ
    obtain ⟨z, hz, hz'⟩ := hκ
    refine ⟨act n b⁻¹ z, act_ess.mpr hz', ?_⟩
    rw [act_act_inv, ← act_mul, hz]
  right
  -- the motions along the orbit of `e` cannot all go the same way
  have tel : ∀ j : ℕ, act n (a ^ (j + 1) * (b ^ (j + 1))⁻¹) e =
      act n (a ^ j) (act n (a * b⁻¹) (act n (b ^ j)⁻¹ e)) := by
    intro j
    simp only [← act_mul]
    congr 2
    rw [pow_succ, pow_succ']
    group
  have hsigns : ¬ (∀ j : ℕ, act n (b ^ j)⁻¹ e < act n (a * b⁻¹) (act n (b ^ j)⁻¹ e)) ∧
      ¬ (∀ j : ℕ, act n (a * b⁻¹) (act n (b ^ j)⁻¹ e) < act n (b ^ j)⁻¹ e) := by
    have hend : act n (a ^ p * (b ^ p)⁻¹) e = e := by rw [h, mul_inv_cancel, act_one]
    constructor
    · intro H
      have : ∀ j : ℕ, e < act n (a ^ (j + 1) * (b ^ (j + 1))⁻¹) e := by
        intro j
        induction j with
        | zero =>
          have := H 0
          rw [tel, pow_zero, pow_zero, act_one]
          simpa [act_one] using this
        | succ j ih =>
          refine ih.trans ?_
          rw [tel (j + 1), act_mul (a ^ (j + 1))]
          exact act_lt.mpr (H (j + 1))
      have h' := this (p - 1)
      rw [show p - 1 + 1 = p by omega, hend] at h'
      exact lt_irrefl _ h'
    · intro H
      have : ∀ j : ℕ, act n (a ^ (j + 1) * (b ^ (j + 1))⁻¹) e < e := by
        intro j
        induction j with
        | zero =>
          have := H 0
          rw [tel, pow_zero, pow_zero, act_one]
          simpa [act_one] using this
        | succ j ih =>
          refine lt_trans ?_ ih
          rw [tel (j + 1), act_mul (a ^ (j + 1))]
          exact act_lt.mpr (H (j + 1))
      have h' := this (p - 1)
      rw [show p - 1 + 1 = p by omega, hend] at h'
      exact lt_irrefl _ h'
  obtain ⟨h₁, h₂⟩ := hsigns
  push Not at h₁ h₂
  obtain ⟨j₁, h₁⟩ := h₁
  obtain ⟨j₂, h₂⟩ := h₂
  have ess : ∀ j : ℕ, Ess (act n (b ^ j)⁻¹ e) := fun j => act_ess.mpr he
  have h₁' := lt_of_le_of_ne h₁ (hκ.ne (ess j₁))
  have h₂' := lt_of_le_of_ne h₂ (hκ.ne (ess j₂)).symm
  have hcut : ∃ L : Set (Fr n), Cut L ∧ Kp (a * b⁻¹) L := by
    have hs : ¬ (act n (b ^ j₁)⁻¹ e < act n (a * b⁻¹) (act n (b ^ j₁)⁻¹ e) ↔
        act n (b ^ j₂)⁻¹ e < act n (a * b⁻¹) (act n (b ^ j₂)⁻¹ e)) := by
      intro hh; exact lt_asymm h₁' (hh.mpr h₂')
    rcases lt_trichotomy (act n (b ^ j₁)⁻¹ e) (act n (b ^ j₂)⁻¹ e) with hl | he' | hl
    · obtain ⟨L, h₃, h₄, _⟩ := hκ.exists_cut' (ess _) (ess _) hl hs
      exact ⟨L, h₃, h₄⟩
    · exact absurd (by rw [he']) hs
    · obtain ⟨L, h₃, h₄, _⟩ := hκ.exists_cut' (ess _) (ess _) hl (fun hh => hs hh.symm)
      exact ⟨L, h₃, h₄⟩
  obtain ⟨L, hL, hk⟩ := hcut
  have ca : AC a (a ^ p) := by unfold AC; rw [map_pow]; exact Commute.self_pow _ _
  have cb : AC b (a ^ p) := by rw [h]; unfold AC; rw [map_pow]; exact Commute.self_pow _ _
  have cκ : AC (a * b⁻¹) (a ^ p) := (ca.symm.mul_right cb.symm.inv_right).symm
  obtain ⟨i, m, hi, hN⟩ := hκ.exists_power cκ hL hk
  refine ⟨i, m, hi, fun hF => ?_⟩
  have cN : AC b ((a ^ p) ^ i * ftw n ^ m) :=
    (cb.pow_right i).mul_right ((ac_ftw b).zpow_right m)
  have cκN : AC (a * b⁻¹) ((a ^ p) ^ i * ftw n ^ m) :=
    (cκ.pow_right i).mul_right ((ac_ftw _).zpow_right m)
  -- the sign of `N` is constant along the orbit, hence so is the sign of `a b⁻¹`
  have sN : ∀ j : ℕ, (act n (b ^ j)⁻¹ e < act n ((a ^ p) ^ i * ftw n ^ m) (act n (b ^ j)⁻¹ e) ↔
      e < act n ((a ^ p) ^ i * ftw n ^ m) e) := by
    intro j
    rw [((cN.symm.pow_right j).inv_right).apply, act_lt]
  have s₁ := same_sign hκ hF cκN hL hk hN (ess j₁) (ess j₂)
  rw [sN, sN] at s₁
  have h₃ : ¬ act n (b ^ j₁)⁻¹ e < act n (a * b⁻¹) (act n (b ^ j₁)⁻¹ e) := lt_asymm h₁'
  tauto

end MathlibExt.GroupTheory.BraidRoots.Internal
