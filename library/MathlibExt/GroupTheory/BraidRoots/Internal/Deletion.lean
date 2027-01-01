/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.Blocks

/-!
# Deleting strands of a braid

The main result is `del`: deleting strands of a braid gives a braid, and the actions of both on the
free groups correspond.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroup hiding map_one map_mul map_inv
open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)

variable {n r : ℕ}

/-- The numbers `j 0 < ⋯ < j (r - 1)` are strands of a braid on `n` strands. -/
structure Lab (n r : ℕ) (j : ℕ → ℕ) : Prop where
  /-- Each of the first `r` selected indices is below `n`. -/
  lt : ∀ i < r, j i < n
  /-- The selection is strictly increasing on indices below `r`. -/
  mono : ∀ i i', i < i' → i' < r → j i < j i'

/-- A strand is kept only once. -/
theorem Lab.inj {j : ℕ → ℕ} (h : Lab n r j) {i i' : ℕ} (hi : i < r) (hi' : i' < r)
    (e : j i = j i') :
    i = i' := by
  rcases lt_trichotomy i i' with h₁ | h₁ | h₁
  · have := h.mono _ _ h₁ hi'; omega
  · exact h₁
  · have := h.mono _ _ h₁ hi; omega

open Classical in
/-- Send each selected generator to a generator at a chosen matching index below `r` and all others
to `1`. -/
noncomputable def kil (n r : ℕ) (j : ℕ → ℕ) : Fr n →* Fr r :=
  FreeGroup.lift fun k => if h : ∃ i, i < r ∧ j i = k.val then gx r h.choose else 1

/-- For a valid increasing selection `j`, deletion sends generator `j i` to `i` for `i < r`. -/
theorem kil_gx {j : ℕ → ℕ} (h : Lab n r j) {i : ℕ} (hi : i < r) :
    kil n r j (gx n (j i)) = gx r i := by
  rw [gx_of (h.lt i hi), kil, FreeGroup.lift_apply_of]
  have hex : ∃ i', i' < r ∧ j i' = j i := ⟨i, hi, rfl⟩
  rw [dite_eq_left hex, h.inj hex.choose_spec.1 hi hex.choose_spec.2]

/-- Deleting strands sends the other generators to the trivial element. -/
theorem kil_gx_one {j : ℕ → ℕ} {t : ℕ} (h : ∀ i < r, j i ≠ t) : kil n r j (gx n t) = 1 := by
  by_cases ht : t < n
  · rw [gx_of ht, kil, FreeGroup.lift_apply_of, dite_eq_right]
    rintro ⟨i, hi, e⟩
    exact h i hi e
  · rw [gx, dite_eq_right ht, map_one]

private theorem kil_cases {j : ℕ → ℕ} (h : Lab n r j) (t : ℕ) :
    (∃ i < r, j i = t ∧ kil n r j (gx n t) = gx r i) ∨
      ((∀ i < r, j i ≠ t) ∧ kil n r j (gx n t) = 1) := by
  by_cases hex : ∃ i < r, j i = t
  · obtain ⟨i, hi, rfl⟩ := hex
    exact Or.inl ⟨i, hi, rfl, kil_gx h hi⟩
  · push Not at hex
    exact Or.inr ⟨hex, kil_gx_one hex⟩

/-- For a valid selection `j`, any `j'` agreeing on the first `r` entries gives the same deletion.
-/
theorem kil_congr {j j' : ℕ → ℕ} (h : Lab n r j) (e : ∀ i < r, j i = j' i) :
    kil n r j = kil n r j' := by
  have h' : Lab n r j' := ⟨fun i hi => e i hi ▸ h.lt i hi, fun i i' h₁ h₂ => by
    rw [← e i (by omega), ← e i' h₂]; exact h.mono i i' h₁ h₂⟩
  apply hom_ext_gx
  intro t _
  rcases kil_cases h t with ⟨i, hi, h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₂, ← h₁, e i hi, kil_gx h' hi]
  · rw [h₂, kil_gx_one]
    intro i hi
    rw [← e i hi]; exact h₁ i hi

/-- For a valid increasing selection `j`, the deletion homomorphism is surjective. -/
theorem kil_surjective {j : ℕ → ℕ} (h : Lab n r j) : Function.Surjective (kil n r j) := by
  intro y
  refine ⟨(FreeGroup.lift fun k : Fin r => gx n (j k.val)) y, ?_⟩
  have : (kil n r j).comp (FreeGroup.lift fun k : Fin r => gx n (j k.val)) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro k
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, kil_gx h k.isLt, ← of_eq_gx]
    rfl
  exact DFunLike.congr_fun this y

/-! ### Deleting strands from a braid -/

/-- Suppose `k + 1 < n` and a valid selection keeps `k` at index `i < r` but omits `k + 1`.
Replacing `k` by `k + 1` gives a valid selection. Precomposing either deletion map with the action
of `sg n k` gives the other map. -/
private theorem del_move {k i : ℕ} (hk : k < n - 1) {j : ℕ → ℕ} (hj : Lab n r j) (hi : i < r)
    (hik : j i = k)
    (hno : ∀ i' < r, j i' ≠ k + 1) : Lab n r (Function.update j i (k + 1)) ∧
      (∀ x, kil n r j (act n (sg n k) x) = kil n r (Function.update j i (k + 1)) x) ∧
      ∀ x, kil n r (Function.update j i (k + 1)) (act n (sg n k) x) = kil n r j x := by
  set j' := Function.update j i (k + 1) with hj'
  have e₁ : j' i = k + 1 := Function.update_self _ _ _
  have e₂ : ∀ i', i' ≠ i → j' i' = j i' := fun i' h => Function.update_of_ne h _ _
  have hL : Lab n r j' := by
    constructor
    · intro i' hi'
      by_cases h : i' = i
      · rw [h, e₁]; omega
      · rw [e₂ i' h]; exact hj.lt i' hi'
    · intro a b hab hb
      have h₀ := hj.mono a b hab hb
      by_cases ha : a = i
      · rw [ha, e₁, e₂ b (by omega)]
        have := hno b hb
        rw [ha, hik] at h₀; omega
      · by_cases hb' : b = i
        · rw [hb', e₁, e₂ a ha]
          rw [hb', hik] at h₀; omega
        · rw [e₂ a ha, e₂ b hb']; exact h₀
  have k₁ : kil n r j (gx n k) = gx r i := by rw [← hik]; exact kil_gx hj hi
  have k₂ : kil n r j (gx n (k + 1)) = 1 := kil_gx_one hno
  have k₃ : kil n r j' (gx n (k + 1)) = gx r i := by rw [← e₁]; exact kil_gx hL hi
  have k₄ : kil n r j' (gx n k) = 1 := by
    apply kil_gx_one
    intro i' hi' h
    by_cases h' : i' = i
    · rw [h', e₁] at h; omega
    · rw [e₂ i' h', ← hik] at h; exact h' (hj.inj hi' hi h)
  have k₅ : ∀ t, t ≠ k → t ≠ k + 1 → kil n r j' (gx n t) = kil n r j (gx n t) := by
    intro t h₁ h₂
    rcases kil_cases hj t with ⟨i', hi', h₃, h₄⟩ | ⟨h₃, h₄⟩
    · have hne : i' ≠ i := fun h => h₁ (by rw [← h₃, h, hik])
      rw [h₄, ← h₃, ← e₂ i' hne, kil_gx hL hi']
    · rw [h₄, kil_gx_one]
      intro i' hi' h
      by_cases h' : i' = i
      · rw [h', e₁] at h; exact h₂ h.symm
      · rw [e₂ i' h'] at h; exact h₃ i' hi' h
  refine ⟨hL, ?_, ?_⟩
  · intro x
    have : (kil n r j).comp (act n (sg n k)).toMonoidHom = kil n r j' := by
      apply hom_ext_gx
      intro t _
      change kil n r j (act n (sg n k) (gx n t)) = _
      rw [act_sg_gx hk]
      split_ifs with h₁ h₂
      · rw [map_mul, map_mul, map_inv, k₁, k₂, h₁, k₄]; group
      · rw [k₁, h₂, k₃]
      · exact (k₅ t h₁ h₂).symm
    exact DFunLike.congr_fun this x
  · intro x
    have : (kil n r j').comp (act n (sg n k)).toMonoidHom = kil n r j := by
      apply hom_ext_gx
      intro t _
      change kil n r j' (act n (sg n k) (gx n t)) = _
      rw [act_sg_gx hk]
      split_ifs with h₁ h₂
      · rw [map_mul, map_mul, map_inv, k₄, k₃, h₁, k₁]; group
      · rw [k₄, h₂, k₂]
      · exact k₅ t h₁ h₂
    exact DFunLike.congr_fun this x

private theorem del_gen {k : ℕ} (hk : k < n - 1) {j : ℕ → ℕ} (hj : Lab n r j) :
    ∃ (j' : ℕ → ℕ) (b' b'' : BraidGroup r), Lab n r j' ∧
      (∀ x, kil n r j (act n (sg n k) x) = act r b' (kil n r j' x)) ∧
      ∀ x, kil n r j' (act n (sg n k) x) = act r b'' (kil n r j x) := by
  by_cases h₁ : ∃ i < r, j i = k
  · obtain ⟨i, hi, hik⟩ := h₁
    by_cases h₂ : ∃ i < r, j i = k + 1
    · -- both strands are kept
      obtain ⟨i₁, hi₁, hik₁⟩ := h₂
      have hii : i₁ = i + 1 := by
        rcases lt_trichotomy i₁ (i + 1) with h | h | h
        · rcases Nat.lt_or_ge i₁ i with h' | h'
          · have := hj.mono _ _ h' hi; omega
          · have : i₁ = i := by omega
            rw [this] at hik₁; omega
        · exact h
        · have a₁ := hj.mono i (i + 1) (by omega) (by omega)
          have a₂ := hj.mono (i + 1) i₁ h hi₁
          omega
      subst hii
      have k₁ : kil n r j (gx n k) = gx r i := by rw [← hik]; exact kil_gx hj hi
      have k₂ : kil n r j (gx n (k + 1)) = gx r (i + 1) := by rw [← hik₁]; exact kil_gx hj hi₁
      have key : ∀ x, kil n r j (act n (sg n k) x) = act r (sg r i) (kil n r j x) := by
        intro x
        have : (kil n r j).comp (act n (sg n k)).toMonoidHom =
            (act r (sg r i)).toMonoidHom.comp (kil n r j) := by
          apply hom_ext_gx
          intro t _
          change kil n r j (act n (sg n k) (gx n t)) = act r (sg r i) (kil n r j (gx n t))
          rw [act_sg_gx hk]
          split_ifs with h₁ h₂
          · rw [map_mul, map_mul, map_inv, k₁, k₂, h₁, k₁, act_sg_gx (by omega), ite_eq_left rfl]
          · rw [k₁, h₂, k₂, act_sg_gx (by omega), ite_eq_right (by omega), ite_eq_left rfl]
          · rcases kil_cases hj t with ⟨i', hi', h₃, h₄⟩ | ⟨_, h₄⟩
            · rw [h₄, act_sg_gx (by omega), ite_eq_right, ite_eq_right]
              · intro h; rw [h, hik₁] at h₃; exact h₂ h₃.symm
              · intro h; rw [h, hik] at h₃; exact h₁ h₃.symm
            · rw [h₄, map_one]
        exact DFunLike.congr_fun this x
      exact ⟨j, sg r i, sg r i, hj, key, key⟩
    · push Not at h₂
      obtain ⟨a₁, a₂, a₃⟩ := del_move hk hj hi hik h₂
      exact ⟨_, 1, 1, a₁, fun x => by rw [a₂, act_one], fun x => by rw [a₃, act_one]⟩
  · push Not at h₁
    by_cases h₂ : ∃ i < r, j i = k + 1
    · obtain ⟨i, hi, hik⟩ := h₂
      -- the same move in the other direction
      set j₀ := Function.update j i k with hj₀
      have e₁ : j₀ i = k := Function.update_self _ _ _
      have e₂ : ∀ i', i' ≠ i → j₀ i' = j i' := fun i' h => Function.update_of_ne h _ _
      have hL : Lab n r j₀ := by
        constructor
        · intro i' hi'
          by_cases h : i' = i
          · rw [h, e₁]; omega
          · rw [e₂ i' h]; exact hj.lt i' hi'
        · intro a b hab hb
          have h₀ := hj.mono a b hab hb
          by_cases ha : a = i
          · rw [ha, e₁, e₂ b (by omega)]
            rw [ha, hik] at h₀; omega
          · by_cases hb' : b = i
            · rw [hb', e₁, e₂ a ha]
              have := h₁ a (by omega)
              rw [hb', hik] at h₀; omega
            · rw [e₂ a ha, e₂ b hb']; exact h₀
      have hno : ∀ i' < r, j₀ i' ≠ k + 1 := by
        intro i' hi' h
        by_cases h' : i' = i
        · rw [h', e₁] at h; omega
        · rw [e₂ i' h', ← hik] at h; exact h' (hj.inj hi' hi h)
      obtain ⟨_, a₂, a₃⟩ := del_move hk hL hi e₁ hno
      have e₃ : Function.update j₀ i (k + 1) = j := by
        rw [hj₀, Function.update_idem, ← hik, Function.update_eq_self]
      rw [e₃] at a₂ a₃
      exact ⟨j₀, 1, 1, hL, fun x => by rw [a₃, act_one], fun x => by rw [a₂, act_one]⟩
    · push Not at h₂
      have key : ∀ x, kil n r j (act n (sg n k) x) = act r 1 (kil n r j x) := by
        intro x
        have : (kil n r j).comp (act n (sg n k)).toMonoidHom = kil n r j := by
          apply hom_ext_gx
          intro t _
          change kil n r j (act n (sg n k) (gx n t)) = _
          rw [act_sg_gx hk]
          split_ifs with h₃ h₄
          · rw [map_mul, map_mul, map_inv, h₃, kil_gx_one h₁, kil_gx_one h₂]; group
          · rw [h₄, kil_gx_one h₁, kil_gx_one h₂]
          · rfl
        rw [act_one]
        exact DFunLike.congr_fun this x
      exact ⟨j, 1, 1, hj, key, key⟩

/-- For an increasing selection `j` of `r` output strands, a braid `b'` on `r` strands and an
increasing input selection `j'` intertwine deletion with the action of `b`. -/
theorem del (b : BraidGroup n) : ∀ j, Lab n r j → ∃ (j' : ℕ → ℕ) (b' : BraidGroup r), Lab n r j' ∧
    ∀ x, kil n r j (act n b x) = act r b' (kil n r j' x) := by
  induction b using braid_induction with
  | h1 => exact fun j hj => ⟨j, 1, hj, fun x => by rw [act_one, act_one]⟩
  | hg k hk b ih =>
    intro j hj
    obtain ⟨j₁, b₁, _, h₁, h₂, _⟩ := del_gen hk hj
    obtain ⟨j₂, b₂, h₃, h₄⟩ := ih j₁ h₁
    exact ⟨j₂, b₁ * b₂, h₃, fun x => by rw [act_mul, act_mul, h₂, h₄]⟩
  | hi k hk b ih =>
    intro j hj
    obtain ⟨j₁, _, b₁, h₁, _, h₂⟩ := del_gen hk hj
    obtain ⟨j₂, b₂, h₃, h₄⟩ := ih j₁ h₁
    refine ⟨j₂, b₁⁻¹ * b₂, h₃, fun x => ?_⟩
    have h₅ := h₂ (act n (sg n k)⁻¹ (act n b x))
    rw [act_act_inv, h₄] at h₅
    rw [act_mul, act_mul, h₅, act_inv_act]

/-! ### Counting the kept strands -/

/-- The number of kept strands before the strand `a`. -/
def cnt (r : ℕ) (j : ℕ → ℕ) (a : ℕ) : ℕ := ((Finset.range r).filter fun i => j i < a).card

private theorem cnt_le (r : ℕ) (j : ℕ → ℕ) (a : ℕ) : cnt r j a ≤ r :=
  (Finset.card_filter_le _ _).trans (Finset.card_range r).le

/-- The count is `c` if exactly the first `c` kept strands come before `a`. -/
theorem cnt_eq {j : ℕ → ℕ} {a c : ℕ} (hc : c ≤ r) (h : ∀ i < r, (j i < a ↔ i < c)) :
    cnt r j a = c := by
  have : (Finset.range r).filter (fun i => j i < a) = Finset.range c := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h₁, h₂⟩; exact (h i h₁).mp h₂
    · intro h₁; exact ⟨by omega, (h i (by omega)).mpr h₁⟩
  rw [cnt, this, Finset.card_range]

private theorem kil_pp {j : ℕ → ℕ} (h : Lab n r j) (a : ℕ) :
    kil n r j (pp n a) = pp r (cnt r j a) := by
  have lt_iff : ∀ {i i'}, i < r → i' < r → (j i < j i' ↔ i < i') := by
    intro i i' hi hi'
    constructor
    · intro h₁
      by_contra h₂
      rcases Nat.lt_or_ge i' i with h₃ | h₃
      · have := h.mono _ _ h₃ hi; omega
      · rw [show i = i' by omega] at h₁; omega
    · intro h₁; exact h.mono _ _ h₁ hi'
  induction a with
  | zero => rw [cnt_eq (Nat.zero_le _) (fun i _ => by omega), pp, map_one, pp]
  | succ a ih =>
    rw [pp, map_mul, ih]
    rcases kil_cases h a with ⟨i, hi, h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have e₁ : cnt r j a = i := cnt_eq hi.le fun i' hi' => by rw [← h₁]; exact lt_iff hi' hi
      have e₂ : cnt r j (a + 1) = i + 1 := cnt_eq hi fun i' hi' => by
        have h₃ := lt_iff hi' hi
        have h₄ := lt_iff hi hi'
        rw [h₁] at h₃ h₄
        constructor
        · intro h₅
          by_contra h₆
          have := h₄.mpr (by omega); omega
        · intro h₅
          rcases Nat.lt_or_ge i' i with h₆ | h₆
          · have := h₃.mpr h₆; omega
          · rw [show i' = i by omega, h₁]; omega
      rw [h₂, e₁, e₂, pp]
    · have : cnt r j (a + 1) = cnt r j a := by
        unfold cnt
        congr 1
        apply Finset.filter_congr
        intro i hi
        have := h₁ i (Finset.mem_range.mp hi)
        omega
      rw [h₂, this, mul_one]

/-- For a valid increasing selection, deletion turns a block product into the quotient of the
partial products at the counts before and after the block. -/
theorem kil_blk {j : ℕ → ℕ} (h : Lab n r j) (l p : ℕ) :
    pp r (cnt r j l) * kil n r j (blk n l p) = pp r (cnt r j (l + p)) := by
  rw [← kil_pp h, ← kil_pp h, ← map_mul, pp_blk]

private theorem pp_injective {a b : ℕ} (ha : a ≤ r) (hb : b ≤ r) (h : pp r a = pp r b) : a = b := by
  let f : Fr r →* Multiplicative ℤ := FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  have hf : ∀ a ≤ r, f (pp r a) = Multiplicative.ofAdd (a : ℤ) := by
    intro a
    induction a with
    | zero => intro _; rw [pp, map_one]; rfl
    | succ a ih =>
      intro ha
      rw [pp, map_mul, ih (by omega), gx_of (show a < r by omega)]
      simp only [f, FreeGroup.lift_apply_of, ← ofAdd_add]
      push_cast; rfl
  have := congrArg f h
  rw [hf a ha, hf b hb] at this
  have := Multiplicative.ofAdd.injective this
  omega

/-- For a valid increasing selection, if the product over a block becomes trivial, the block
contains no kept strand. -/
theorem no_kept {j : ℕ → ℕ} (h : Lab n r j) {l p : ℕ} (he : kil n r j (blk n l p) = 1) {i : ℕ}
    (hi : i < r) : ¬ (l ≤ j i ∧ j i < l + p) := by
  rintro ⟨h₁, h₂⟩
  have h₃ := kil_blk h l p
  rw [he, mul_one] at h₃
  have h₄ := pp_injective (cnt_le _ _ _) (cnt_le _ _ _) h₃
  have h₅ : (Finset.range r).filter (fun i => j i < l) ⊂
    (Finset.range r).filter (fun i => j i < l + p) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hi, h₂⟩
      · simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro i'
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
  have := Finset.card_lt_card h₅
  unfold cnt at h₄
  omega

/-- A strictly increasing sequence that fills an interval is the interval. -/
theorem smono_eq {j : ℕ → ℕ} {a : ℕ} (hm : ∀ i i', i < i' → i' < r → j i < j i')
    (hb : ∀ i < r, a ≤ j i ∧ j i < a + r) : ∀ i < r, j i = a + i := by
  have h₁ : ∀ d i, i + d < r → j i + d ≤ j (i + d) := by
    intro d
    induction d with
    | zero => intro i _; rw [Nat.add_zero, Nat.add_zero]
    | succ d ih =>
      intro i hi
      have := ih i (by omega)
      have := hm (i + d) (i + (d + 1)) (by omega) hi
      omega
  intro i hi
  have h₂ := h₁ i 0 (by omega)
  have h₃ := h₁ (r - 1 - i) i (by omega)
  rw [Nat.zero_add] at h₂
  rw [show i + (r - 1 - i) = r - 1 by omega] at h₃
  have h₄ := hb 0 (by omega)
  have h₅ := hb (r - 1) (by omega)
  omega

end MathlibExt.GroupTheory.BraidRoots.Internal
