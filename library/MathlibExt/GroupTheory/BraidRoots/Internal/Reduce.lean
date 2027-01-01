/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.StepOne

/-!
# Braids that fix an essential element fix a partial product, up to conjugacy

The main result is `exists_std`: braids with a common essential fixed element fix, after one common
conjugation, the product of the first `k` generators for some `k` with `0 < k < n`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted renaming invLetter → bar

open FreeGroup hiding map_one map_mul map_inv
open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)
open CoxeterMatrix.ArtinGroup.Internal (ascending)

variable {n : ℕ}

/-- The elements fixed by all braids in a set. -/
def Fixd (T : Set (BraidGroup n)) : Subgroup (Fr n) where
  carrier := {x | ∀ t ∈ T, act n t x = x}
  one_mem' := fun t _ => map_one _
  mul_mem' := fun ha hb t ht => by rw [map_mul, ha t ht, hb t ht]
  inv_mem' := fun ha t ht => by rw [map_inv, ha t ht]

private theorem mem_fixd {T : Set (BraidGroup n)} {x : Fr n} :
    x ∈ Fixd T ↔ ∀ t ∈ T, act n t x = x := Iff.rfl

/-- The boundary product is fixed by all braids. -/
theorem bd_mem (T : Set (BraidGroup n)) : bd n ∈ Fixd T := fun t _ => act_bd t

/-- The conjugate `g T g⁻¹` of a set of braids. -/
def cj (g : BraidGroup n) (T : Set (BraidGroup n)) : Set (BraidGroup n) := {t | g⁻¹ * t * g ∈ T}

/-- Conjugating the braids moves their common fixed subgroup. -/
theorem mem_fixd_cj {g : BraidGroup n} {T : Set (BraidGroup n)} {x : Fr n} :
    x ∈ Fixd (cj g T) ↔ act n g⁻¹ x ∈ Fixd T := by
  constructor
  · intro h t ht
    have := h (g * t * g⁻¹) (by change _ ∈ T; group; exact ht)
    rw [act_mul, act_mul] at this
    rw [← act_inv_act g (act n t _), this]
  · intro h t ht
    have := h _ ht
    rw [act_mul, act_mul, act_act_inv] at this
    rw [← act_act_inv g (act n t x), this, act_act_inv]

/-- Conjugating a set of braids twice. -/
theorem cj_cj (g h : BraidGroup n) (T : Set (BraidGroup n)) : cj g (cj h T) = cj (g * h) T := by
  ext t; simp only [cj, Set.mem_ofPred_eq, mul_inv_rev, mul_assoc]

/-- If `w = u * v` is fixed, `u, v ≠ 1` and `hc w` lies strictly between `hc u⁻¹` and `hc v`, then
`u` is fixed too. -/
private theorem fixd_prefix {T : Set (BraidGroup n)} {w u v : Fr n} (hw : w ∈ Fixd T)
    (he : w = u * v)
    (hu : u ≠ 1) (hv : v ≠ 1)
    (h : (hc u⁻¹ < hc w ∧ hc w < hc v) ∨ (hc v < hc w ∧ hc w < hc u⁻¹)) : u ∈ Fixd T :=
  fun t ht => fixes_crossing (act_mono t) (hw t ht) (local_crossing he hu hv h)

/-- The braid `σ_0 ⋯ σ_{m-1}`. -/
private def asc (n m : ℕ) : BraidGroup n := ascending n m

private theorem asc_zero (n : ℕ) : asc n 0 = 1 := rfl

private theorem asc_succ (n m : ℕ) : asc n (m + 1) = asc n m * sg n m := rfl

private theorem act_asc {m : ℕ} (hm : m ≤ n - 1) :
    act n (asc n m) (gx n m) = gx n 0 ∧
    (∀ j < m, act n (asc n m) (gx n j) = gx n 0 * gx n (j + 1) * (gx n 0)⁻¹) ∧
    ∀ j, m < j → act n (asc n m) (gx n j) = gx n j := by
  induction m with
  | zero => exact ⟨by simp [asc_zero], by omega, fun j _ => by simp [asc_zero]⟩
  | succ m ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (by omega)
    have hm' : m < n - 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [asc_succ, act_mul, act_sg_gx hm', ite_eq_right (by omega), ite_eq_left rfl, h₁]
    · intro j hj
      rw [asc_succ, act_mul, act_sg_gx hm']
      by_cases hjm : j = m
      · subst hjm
        rw [ite_eq_left rfl, map_mul, map_mul, map_inv, h₁, h₃ _ (by omega)]
      · rw [ite_eq_right hjm, ite_eq_right (by omega), h₂ j (by omega)]
    · intro j hj
      rw [asc_succ, act_mul, act_sg_gx hm', ite_eq_right (by omega), ite_eq_right (by omega),
        h₃ j (by omega)]

/-- Renumbering the generators cyclically: `x_{j+1} ↦ x_j` and `x_0 ↦ x_{n-1}`. -/
private def rotHom (n : ℕ) : Fr n →* Fr n :=
  FreeGroup.lift fun k => if k.val = 0 then gx n (n - 1) else gx n (k.val - 1)

private theorem rotHom_gx {j : ℕ} (hj : j < n) :
    rotHom n (gx n j) = if j = 0 then gx n (n - 1) else gx n (j - 1) := by
  rw [gx_of hj]; simp [rotHom]

private theorem gx_norm (j : ℕ) : (gx n j).norm ≤ 1 := by
  rw [gx]; split_ifs
  · rw [norm_of]
  · rw [norm_one]; omega

/-- If every generator maps to an element of length at most one, the homomorphism does not increase
length. -/
private theorem norm_hom_le {m : ℕ} (f : Fr n →* Fr m) (h : ∀ k, (f (of k)).norm ≤ 1) (x : Fr n) :
    (f x).norm ≤ x.norm := by
  suffices H : ∀ l : List (Ltr n), (f (FreeGroup.mk l)).norm ≤ l.length by
    have := H x.toWord
    rwa [mk_toWord] at this
  intro l
  induction l with
  | nil => rw [← FreeGroup.one_eq_mk, map_one, norm_one]; omega
  | cons c l ih =>
    rw [← el_mul_mk, map_mul, List.length_cons]
    have h₁ : (f (el c)).norm ≤ 1 := by
      obtain ⟨k, e⟩ := c
      cases e with
      | true => rw [el_true]; exact h k
      | false => rw [el_false, map_inv, norm_inv_eq]; exact h k
    have := norm_mul_le (f (el c)) (f (FreeGroup.mk l))
    omega

private theorem rotHom_norm (x : Fr n) : (rotHom n x).norm ≤ x.norm := by
  apply norm_hom_le
  intro k
  rw [of_eq_gx, rotHom_gx k.isLt]
  split_ifs <;> exact gx_norm _

/-- The braid `σ_0 ⋯ σ_{n-2}` undoes the cyclic renumbering, up to conjugation by `x_0`. -/
private theorem act_asc_rot (x : Fr n) :
    act n (asc n (n - 1)) (rotHom n x) = gx n 0 * x * (gx n 0)⁻¹ := by
  obtain ⟨h₁, h₂, h₃⟩ := act_asc (n := n) (m := n - 1) le_rfl
  have : (act n (asc n (n - 1))).toMonoidHom.comp (rotHom n) =
      (MulAut.conj (gx n 0)).toMonoidHom := by
    apply FreeGroup.ext_hom
    intro k
    change act n (asc n (n - 1)) (rotHom n (of k)) = gx n 0 * of k * (gx n 0)⁻¹
    rw [of_eq_gx, rotHom_gx k.isLt]
    have := k.isLt
    by_cases hk : k.val = 0
    · rw [ite_eq_left hk, h₁, hk]; group
    · rw [ite_eq_right hk, h₂ _ (by omega), show k.val - 1 + 1 = k.val by omega]
  exact DFunLike.congr_fun this x

private theorem rotHom_pp {k : ℕ} (hk : k < n) : rotHom n ((gx n 0)⁻¹ * pp n (k + 1)) = pp n k := by
  induction k with
  | zero => simp [pp]
  | succ k ih =>
    rw [pp, ← mul_assoc, map_mul, ih (by omega), rotHom_gx hk, ite_eq_right (by omega), pp]
    rfl

/-- A conjugate of `T` fixes an essential `a p_k⁻¹` with `k ≤ n` and `a` of length at most `N`. -/
private def Rep (T : Set (BraidGroup n)) (N : ℕ) : Prop :=
  ∃ (g : BraidGroup n) (k : ℕ) (a : Fr n), k ≤ n ∧ a.norm ≤ N ∧ a * (pp n k)⁻¹ ∈ Fixd (cj g T) ∧
    Ess (a * (pp n k)⁻¹)

/-- A proper partial product fixed by a conjugate of `T`. -/
def Std (T : Set (BraidGroup n)) : Prop :=
  ∃ (g : BraidGroup n) (k : ℕ), 0 < k ∧ k < n ∧ pp n k ∈ Fixd (cj g T)

private theorem Rep.of_cj {T : Set (BraidGroup n)} {g : BraidGroup n} {N : ℕ} (h : Rep (cj g T) N) :
    Rep T N := by
  obtain ⟨g', k, a, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨g' * g, k, a, h₁, h₂, by rwa [cj_cj] at h₃, h₄⟩

private theorem Std.of_cj {T : Set (BraidGroup n)} {g : BraidGroup n} (h : Std (cj g T)) :
    Std T := by
  obtain ⟨g', k, h₁, h₂, h₃⟩ := h
  exact ⟨g' * g, k, h₁, h₂, by rwa [cj_cj] at h₃⟩

private theorem ess_mul_bd {x : Fr n} (k : ℤ) : Ess (x * bd n ^ k) ↔ Ess x := by
  unfold Ess
  rw [Subgroup.mul_mem_cancel_right _ (Subgroup.zpow_mem_zpowers _ k)]

/-- For `0 < n`, `k ≤ n` and `a` of length at most `N`, an essential fixed element `x_0 a p_k⁻¹`
gives `Rep T N`. -/
private theorem rotate {T : Set (BraidGroup n)} {a : Fr n} {k N : ℕ} (hk : k ≤ n) (hn : 0 < n)
    (hw : gx n 0 * a * (pp n k)⁻¹ ∈ Fixd T) (he : Ess (gx n 0 * a * (pp n k)⁻¹))
    (ha : a.norm ≤ N) : Rep T N := by
  -- conjugating by `x_0` moves the fixed elements to a conjugate of `T`
  have conj : ∀ y : Fr n, gx n 0 * y * (gx n 0)⁻¹ ∈ Fixd T →
      rotHom n y ∈ Fixd (cj (asc n (n - 1))⁻¹ T) := by
    intro y hy
    rw [mem_fixd_cj, inv_inv, act_asc_rot]
    exact hy
  have ess : ∀ y : Fr n, Ess (gx n 0 * y * (gx n 0)⁻¹) → Ess (rotHom n y) := by
    intro y hy
    rw [← act_asc_rot, act_ess] at hy
    exact hy
  cases k with
  | zero =>
    rw [pp, inv_one, mul_one] at hw he
    have e : gx n 0 * a = gx n 0 * (a * gx n 0) * (gx n 0)⁻¹ := by group
    rw [e] at hw he
    have h₁ := conj _ hw
    have h₂ := ess _ he
    have e₂ : rotHom n (a * gx n 0) = rotHom n a * (pp n (n - 1))⁻¹ * bd n := by
      rw [map_mul, rotHom_gx hn, ite_eq_left rfl, mul_assoc]
      congr 1
      have h₃ : pp n (n - 1 + 1) = pp n (n - 1) * gx n (n - 1) := rfl
      have h₄ : bd n = pp n (n - 1 + 1) := by rw [show n - 1 + 1 = n by omega]
      rw [h₄, h₃, inv_mul_cancel_left]
    rw [e₂] at h₁ h₂
    refine ⟨(asc n (n - 1))⁻¹, n - 1, rotHom n a, by omega, (rotHom_norm a).trans ha, ?_, ?_⟩
    · exact (Subgroup.mul_mem_cancel_right _ (bd_mem _)).mp h₁
    · have := (ess_mul_bd (x := rotHom n a * (pp n (n - 1))⁻¹) 1)
      rw [zpow_one] at this
      exact this.mp h₂
  | succ k =>
    have e : gx n 0 * a * (pp n (k + 1))⁻¹ =
        gx n 0 * (a * ((gx n 0)⁻¹ * pp n (k + 1))⁻¹) * (gx n 0)⁻¹ := by group
    rw [e] at hw he
    have h₁ := conj _ hw
    have h₂ := ess _ he
    rw [map_mul, map_inv, rotHom_pp (by omega)] at h₁ h₂
    exact ⟨_, k, rotHom n a, by omega, (rotHom_norm a).trans ha, h₁, h₂⟩

/-- Consecutive letters of a word that does not cross its first letter `x_i`. -/
private def Ncr (i : ℕ) (c d : Ltr n) : Prop :=
  (c.1.val < i → d.1.val < i ∨ (d.1.val = i ∧ d.2 = true)) ∧
    (d.1.val < i → c.1.val < i ∨ (c.1.val = i ∧ c.2 = false))

/-- The first letter of the word has index below `i`. -/
private def LowHd (i : ℕ) (l : List (Ltr n)) : Prop := ∃ c t, l = c :: t ∧ c.1.val < i

private theorem lowHd_cons {i : ℕ} {c : Ltr n} {l : List (Ltr n)} :
    LowHd i (c :: l) ↔ c.1.val < i := by
  constructor
  · rintro ⟨d, t, h, h'⟩
    rw [List.cons.injEq] at h
    rw [h.1]; exact h'
  · intro h; exact ⟨c, l, rfl, h⟩

private theorem el_norm (c : Ltr n) : (el c : Fr n).norm ≤ 1 := norm_mk_le

/-- The images of letters under `σ_0 ⋯ σ_{i-1}` for `i ≤ n - 1`. -/
private theorem asc_el {i : ℕ} (hi : i ≤ n - 1) (c : Ltr n) :
    (c.1.val < i → ∃ d : Ltr n, act n (asc n i) (el c) = gx n 0 * el d * (gx n 0)⁻¹) ∧
    (c.1.val = i → c.2 = true → act n (asc n i) (el c) = gx n 0) ∧
    (c.1.val = i → c.2 = false → act n (asc n i) (el c) = (gx n 0)⁻¹) ∧
    (i < c.1.val → act n (asc n i) (el c) = el c) := by
  obtain ⟨h₁, h₂, h₃⟩ := act_asc (n := n) hi
  obtain ⟨k, e⟩ := c
  refine ⟨fun h => ?_, fun h he => ?_, fun h he => ?_, fun h => ?_⟩
  · have hk : k.val + 1 < n := by simp only at h; omega
    refine ⟨(⟨k.val + 1, hk⟩, e), ?_⟩
    cases e with
    | true => rw [el_true, el_true, of_eq_gx, h₂ _ h, gx_of hk]
    | false =>
      rw [el_false, el_false, map_inv, of_eq_gx, h₂ _ h, gx_of hk]; group
  · simp only at h he
    rw [he, el_true, of_eq_gx, h, h₁]
  · simp only at h he
    rw [he, el_false, map_inv, of_eq_gx, h, h₁]
  · cases e with
    | true => rw [el_true, of_eq_gx, h₃ _ h]
    | false => rw [el_false, map_inv, of_eq_gx, h₃ _ h]

/-- For `i ≤ n - 1`, let `A` denote the action of `asc n i` on words. Let `l` be an `Ncr i` chain
with no last letter of index below `i`. Without `LowHd i l`, the length of `A(l)` is at most
`l.length`; with it, the length of `x_0⁻¹ A(l)` is strictly less than `l.length`. If `l` starts with
positive `x_i`, the length of the image of its tail is at most the length of the tail. -/
private theorem asc_len₁ {i : ℕ} (hi : i ≤ n - 1) (l : List (Ltr n)) (hc : l.IsChain (Ncr i))
    (hl : ∀ c, l.getLast? = some c → ¬ c.1.val < i) :
    (¬ LowHd i l → (act n (asc n i) (FreeGroup.mk l)).norm ≤ l.length) ∧
    (LowHd i l → ((gx n 0)⁻¹ * act n (asc n i) (FreeGroup.mk l)).norm + 1 ≤ l.length) ∧
    (∀ e t, l = e :: t → e.1.val = i → e.2 = true →
      (act n (asc n i) (FreeGroup.mk t)).norm ≤ t.length) := by
  induction l with
  | nil =>
    refine ⟨fun _ => by rw [← FreeGroup.one_eq_mk, map_one, norm_one]; omega, ?_, ?_⟩
    · rintro ⟨c, t, h, _⟩
      exact absurd h (by simp)
    · intro e t h; exact absurd h (by simp)
  | cons c l ih =>
    have hc' : l.IsChain (Ncr i) := hc.tail
    have hl' : ∀ d, l.getLast? = some d → ¬ d.1.val < i := by
      intro d hd
      apply hl
      cases l with
      | nil => simp at hd
      | cons e t => rw [List.getLast?_cons_cons]; exact hd
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih hc' hl'
    have hrel : ∀ d t, l = d :: t → Ncr i c d := by
      rintro d t rfl
      exact (List.isChain_cons_cons.mp hc).1
    have hlow' : ¬ c.1.val < i → ¬ (c.1.val = i ∧ c.2 = false) → ¬ LowHd i l := by
      rintro h₁ h₂ ⟨d, t, h, h'⟩
      exact ((hrel d t h).2 h').elim h₁ h₂
    obtain ⟨a₁, a₂, a₃, a₄⟩ := asc_el hi c
    refine ⟨?_, ?_, ?_⟩
    · rw [← el_mul_mk, map_mul, lowHd_cons, List.length_cons]
      intro hlow
      by_cases hci : c.1.val = i
      · cases he : c.2 with
        | true =>
          rw [a₂ hci he]
          have := norm_mul_le (gx n 0) (act n (asc n i) (FreeGroup.mk l))
          have := gx_norm (n := n) 0
          have := ih₁ (hlow' hlow (by rw [he]; simp))
          omega
        | false =>
          rw [a₃ hci he]
          by_cases hn : LowHd i l
          · have := ih₂ hn; omega
          · have := norm_mul_le (gx n 0)⁻¹ (act n (asc n i) (FreeGroup.mk l))
            rw [norm_inv_eq] at this
            have := gx_norm (n := n) 0
            have := ih₁ hn
            omega
      · rw [a₄ (by omega)]
        have := norm_mul_le (el c) (act n (asc n i) (FreeGroup.mk l))
        have := el_norm c
        have := ih₁ (hlow' hlow (fun h => hci h.1))
        omega
    · rw [← el_mul_mk, map_mul, lowHd_cons, List.length_cons]
      intro hlow
      obtain ⟨d, hd⟩ := a₁ hlow
      rw [hd]
      cases l with
      | nil => exact absurd hlow (hl c (by simp))
      | cons e t =>
        have hr := (hrel e t rfl).1 hlow
        have e₁ : (gx n 0)⁻¹ *
          (gx n 0 * el d * (gx n 0)⁻¹ * act n (asc n i) (FreeGroup.mk (e :: t))) =
            el d * ((gx n 0)⁻¹ * act n (asc n i) (FreeGroup.mk (e :: t))) := by group
        rw [e₁]
        have h₁ := norm_mul_le (el d) ((gx n 0)⁻¹ * act n (asc n i) (FreeGroup.mk (e :: t)))
        have h₂ := el_norm d
        by_cases he : e.1.val < i
        · have := ih₂ (lowHd_cons.mpr he)
          omega
        · obtain ⟨he₁, he₂⟩ := hr.resolve_left he
          have h₃ : act n (asc n i) (el e) = gx n 0 := (asc_el hi e).2.1 he₁ he₂
          have h₄ : (gx n 0)⁻¹ * act n (asc n i) (FreeGroup.mk (e :: t)) =
              act n (asc n i) (FreeGroup.mk t) := by
            rw [← el_mul_mk, map_mul, h₃, inv_mul_cancel_left]
          rw [h₄] at h₁ ⊢
          have := ih₃ e t rfl he₁ he₂
          simp only [List.length_cons]
          omega
    · intro e t h he₁ he₂
      rw [List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ih₁ (hlow' (by omega) (by rw [he₂]; simp))

/-- For `i ≤ n - 1`, let `A` denote the action of `asc n i` on words. Let `l` be a nonempty `Ncr i`
chain ending below `i` or in `x_i⁻¹`. Without `LowHd i l`, the length of `A(l) x_0` is at most
`l.length`; with it, the length of `x_0⁻¹ A(l) x_0` is at most `l.length`. If `l` starts with
positive `x_i` and has tail `t`, the length of `A(t) x_0` is at most `t.length`. -/
private theorem asc_len₂ {i : ℕ} (hi : i ≤ n - 1) (l : List (Ltr n)) (hc : l.IsChain (Ncr i))
    (hl : ∀ c, l.getLast? = some c → c.1.val < i ∨ (c.1.val = i ∧ c.2 = false)) (h0 : l ≠ []) :
    (¬ LowHd i l → (act n (asc n i) (FreeGroup.mk l) * gx n 0).norm ≤ l.length) ∧
    (LowHd i l → ((gx n 0)⁻¹ * act n (asc n i) (FreeGroup.mk l) * gx n 0).norm ≤ l.length) ∧
    (∀ e t, l = e :: t → e.1.val = i → e.2 = true →
      (act n (asc n i) (FreeGroup.mk t) * gx n 0).norm ≤ t.length) := by
  induction l with
  | nil => exact absurd rfl h0
  | cons c l ih =>
    obtain ⟨a₁, a₂, a₃, a₄⟩ := asc_el hi c
    rcases List.eq_nil_or_concat' l with rfl | ⟨_, _, hne⟩
    · -- a single letter
      have hlc := hl c (by simp)
      have e₀ : FreeGroup.mk [c] = (el c : Fr n) := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [lowHd_cons, e₀]
        intro hlow
        obtain ⟨h₁, h₂⟩ := hlc.resolve_left hlow
        rw [a₃ h₁ h₂, inv_mul_cancel, norm_one]; omega
      · rw [lowHd_cons, e₀]
        intro hlow
        obtain ⟨d, hd⟩ := a₁ hlow
        rw [hd]
        have : (gx n 0)⁻¹ * (gx n 0 * el d * (gx n 0)⁻¹) * gx n 0 = el d := by group
        rw [this]
        exact el_norm d
      · intro e t h he₁ he₂
        rw [List.cons.injEq] at h
        obtain ⟨rfl, _⟩ := h
        rcases hlc with h | h
        · omega
        · rw [he₂] at h; simp at h
    have hne' : l ≠ [] := by rw [hne]; simp
    have hc' : l.IsChain (Ncr i) := hc.tail
    have hl' : ∀ d, l.getLast? = some d → d.1.val < i ∨ (d.1.val = i ∧ d.2 = false) := by
      intro d hd
      apply hl
      cases l with
      | nil => simp at hd
      | cons e t => rw [List.getLast?_cons_cons]; exact hd
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih hc' hl' hne'
    have hrel : ∀ d t, l = d :: t → Ncr i c d := by
      rintro d t rfl
      exact (List.isChain_cons_cons.mp hc).1
    have hlow' : ¬ c.1.val < i → ¬ (c.1.val = i ∧ c.2 = false) → ¬ LowHd i l := by
      rintro h₁ h₂ ⟨d, t, h, h'⟩
      exact ((hrel d t h).2 h').elim h₁ h₂
    refine ⟨?_, ?_, ?_⟩
    · rw [← el_mul_mk, map_mul, lowHd_cons, List.length_cons, mul_assoc]
      intro hlow
      by_cases hci : c.1.val = i
      · cases he : c.2 with
        | true =>
          rw [a₂ hci he]
          have := norm_mul_le (gx n 0) (act n (asc n i) (FreeGroup.mk l) * gx n 0)
          have := gx_norm (n := n) 0
          have := ih₁ (hlow' hlow (by rw [he]; simp))
          omega
        | false =>
          rw [a₃ hci he]
          by_cases hn : LowHd i l
          · have := ih₂ hn; rw [mul_assoc] at this; omega
          · have := norm_mul_le (gx n 0)⁻¹ (act n (asc n i) (FreeGroup.mk l) * gx n 0)
            rw [norm_inv_eq] at this
            have := gx_norm (n := n) 0
            have := ih₁ hn
            omega
      · rw [a₄ (by omega)]
        have := norm_mul_le (el c) (act n (asc n i) (FreeGroup.mk l) * gx n 0)
        have := el_norm c
        have := ih₁ (hlow' hlow (fun h => hci h.1))
        omega
    · rw [← el_mul_mk, map_mul, lowHd_cons, List.length_cons]
      intro hlow
      obtain ⟨d, hd⟩ := a₁ hlow
      rw [hd]
      cases l with
      | nil => exact absurd rfl hne'
      | cons e t =>
        have hr := (hrel e t rfl).1 hlow
        have e₁ : (gx n 0)⁻¹ *
          (gx n 0 * el d * (gx n 0)⁻¹ * act n (asc n i) (FreeGroup.mk (e :: t))) *
            gx n 0 = el d * ((gx n 0)⁻¹ * act n (asc n i) (FreeGroup.mk (e :: t)) * gx n 0) := by
          group
        rw [e₁]
        have h₁ := norm_mul_le (el d) ((gx n 0)⁻¹ * act n (asc n i) (FreeGroup.mk (e :: t)) *
          gx n 0)
        have h₂ := el_norm d
        by_cases he : e.1.val < i
        · have := ih₂ (lowHd_cons.mpr he)
          omega
        · obtain ⟨he₁, he₂⟩ := hr.resolve_left he
          have h₃ : act n (asc n i) (el e) = gx n 0 := (asc_el hi e).2.1 he₁ he₂
          have h₄ : (gx n 0)⁻¹ * act n (asc n i) (FreeGroup.mk (e :: t)) =
              act n (asc n i) (FreeGroup.mk t) := by
            rw [← el_mul_mk, map_mul, h₃, inv_mul_cancel_left]
          rw [h₄] at h₁ ⊢
          have := ih₃ e t rfl he₁ he₂
          simp only [List.length_cons]
          omega
    · intro e t h he₁ he₂
      rw [List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ih₁ (hlow' (by omega) (by rw [he₂]; simp))

/-- The word of a product without cancellation. -/
private theorem word_mul_of_ne {x y : Fr n} (h : hc x⁻¹ ≠ hc y) :
    (x * y).toWord = x.toWord ++ y.toWord := by
  obtain ⟨s, p, t, h₁, h₂, h₃⟩ := mul_word x y
  have hp : p = [] := by
    cases p with
    | nil => rfl
    | cons c p =>
      exfalso; apply h
      rw [hc, hc, toWord_inv, h₁, h₂, invRev_append, invRev_invRev]
      rfl
  subst hp
  rw [h₃, h₁, h₂]
  simp

private theorem hc_mul_of_ne {x y : Fr n} (h : hc x⁻¹ ≠ hc y) (hx : x ≠ 1) : hc (x * y) = hc x := by
  rw [hc, hc, word_mul_of_ne h]
  cases hw : x.toWord with
  | nil => exact absurd (toWord_eq_nil_iff.mp hw) hx
  | cons c l => rfl

private theorem hc_inv_snoc {x : Fr n} {l : List (Ltr n)} {d : Ltr n} (h : x.toWord = l ++ [d]) :
    hc x⁻¹ = cd (bar d) := by
  rw [hc, toWord_inv, h]
  have : invRev (l ++ [d]) = bar d :: invRev l := by simp [invRev, bar]
  rw [this]; rfl

private theorem hc_pp_inv {k : ℕ} (hk : k ≤ n) : hc (pp n k)⁻¹ = 2 * k := by
  induction k with
  | zero => rw [pp, inv_one, hc_one]
  | succ k ih =>
    have e : (pp n (k + 1))⁻¹ = el ((⟨k, by omega⟩ : Fin n), false) * (pp n k)⁻¹ := by
      rw [pp, mul_inv_rev, el_false, gx_of (show k < n by omega)]
    rw [e, hc_el_mul]
    · simp [cd]; omega
    · rw [ih (by omega)]; simp [cd, bar]

/-- With two strands or more, the letters are essential. -/
theorem gx_ess (hn : 1 < n) {j : ℕ} (hj : j < n) (s : Bool) :
    Ess (el ((⟨j, hj⟩ : Fin n), s) : Fr n) := by
  rintro ⟨m, hm⟩
  change bd n ^ m = _ at hm
  -- read off the exponent of another generator
  obtain ⟨i, hi, hij⟩ : ∃ i, i < n ∧ i ≠ j := by
    by_cases h : j = 0
    · exact ⟨1, hn, by omega⟩
    · exact ⟨0, by omega, fun h' => h h'.symm⟩
  let f : Fr n →* Multiplicative ℤ :=
    FreeGroup.lift fun k => if k.val = i then Multiplicative.ofAdd 1 else 1
  have hf : ∀ k, f (gx n k) = if k = i then Multiplicative.ofAdd 1 else 1 := by
    intro k
    by_cases hk : k < n
    · rw [gx_of hk]; simp [f]
    · rw [gx, dite_eq_right hk, map_one, ite_eq_right (by omega)]
  have hpp : ∀ k, f (pp n k) = if i < k then Multiplicative.ofAdd 1 else 1 := by
    intro k
    induction k with
    | zero => simp [pp]
    | succ k ih =>
      rw [pp, map_mul, ih, hf]
      by_cases h₁ : i < k
      · rw [ite_eq_left h₁, ite_eq_right (by omega), ite_eq_left (by omega), mul_one]
      · by_cases h₂ : k = i
        · rw [ite_eq_right h₁, ite_eq_left h₂, ite_eq_left (by omega), one_mul]
        · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right (by omega), one_mul]
  have h₁ := congrArg f hm
  have h₂ : f (el ((⟨j, hj⟩ : Fin n), s)) = 1 := by
    have h₃ : f (of (⟨j, hj⟩ : Fin n)) = 1 := by
      have := hf j
      rwa [gx_of hj, ite_eq_right (Ne.symm hij)] at this
    cases s with
    | true => rw [el_true]; exact h₃
    | false => rw [el_false, map_inv, h₃, inv_one]
  rw [map_zpow, hpp, ite_eq_left hi, h₂] at h₁
  have h₄ : m = 0 := by
    have := congrArg Multiplicative.toAdd h₁
    simpa using this
  rw [h₄, zpow_zero] at hm
  have := congrArg hc hm
  rw [hc_one] at this
  have h₅ : hc (el ((⟨j, hj⟩ : Fin n), s) : Fr n) = cd ((⟨j, hj⟩ : Fin n), s) := by
    have := hc_el_mul (c := ((⟨j, hj⟩ : Fin n), s)) (b := (1 : Fr n))
      (by rw [hc_one]; have := cd_pos (bar ((⟨j, hj⟩ : Fin n), s)); omega)
    rwa [mul_one] at this
  rw [h₅] at this
  have := cd_pos ((⟨j, hj⟩ : Fin n), s)
  omega

private theorem hc_mono {a b : Fr n} (h : a ≤ b) : hc a ≤ hc b := by
  by_contra h'
  exact not_lt.mpr h (lt_of_hc_lt (not_le.mp h'))

private theorem hc_el (c : Ltr n) : hc (el c : Fr n) = cd c := by
  have := hc_el_mul (c := c) (b := (1 : Fr n)) (by rw [hc_one]; have := cd_pos (bar c); omega)
  rwa [mul_one] at this

/-- An element whose first letter is `x_i` with `0 < i` is essential. -/
private theorem ess_of_hc {x : Fr n} {i : ℕ} (hi : 0 < i) (hin : i < n) (h : hc x = 2 * i + 1) :
    Ess x := by
  rintro ⟨m, rfl⟩
  change hc (bd n ^ m) = _ at h
  rcases lt_or_ge m 0 with hm | hm
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) - 1 := ⟨(-m - 1).toNat, by omega⟩
    have h₁ := hc_mono (lt_bd_pow (gx_ess (by omega) (show n - 1 < n by omega) false) k).le
    rw [hc_el, h] at h₁
    simp only [cd, Bool.false_eq_true, ite_false] at h₁
    omega
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
    have h₁ := hc_mono (bd_pow_lt (gx_ess (by omega) (show 0 < n by omega) true) k).le
    rw [hc_el, h] at h₁
    simp only [cd, ite_true] at h₁
    omega

private theorem isChain_of_split {α : Type*} {R : α → α → Prop} {l : List α}
    (h : ∀ l₁ a b l₂, l = l₁ ++ a :: b :: l₂ → R a b) : l.IsChain R := by
  induction l with
  | nil => exact List.isChain_nil
  | cons c l ih =>
    cases l with
    | nil => exact List.isChain_singleton c
    | cons d l =>
      rw [List.isChain_cons_cons]
      refine ⟨h [] c d l rfl, ih fun l₁ a b l₂ e => h (c :: l₁) a b l₂ (by rw [e]; rfl)⟩

private theorem act_asc_pp {i k : ℕ} (hi : i ≤ n - 1) (hk : i < k) :
    act n (asc n i) (pp n k) = pp n k := by
  induction i with
  | zero => rw [asc_zero, act_one]
  | succ i ih => rw [asc_succ, act_mul, act_sg_pp (by omega) (by omega), ih (by omega) (by omega)]

private theorem act_asc_pp' {i k : ℕ} (hi : i ≤ n - 1) (hk : k ≤ i) :
    act n (asc n i) (pp n k) = pp n (k + 1) * (gx n 0)⁻¹ := by
  obtain ⟨_, h₂, _⟩ := act_asc (n := n) hi
  induction k with
  | zero => rw [pp, map_one, pp, pp, one_mul, mul_inv_cancel]
  | succ k ih =>
    rw [pp, map_mul, ih (by omega), h₂ k (by omega), show pp n (k + 1 + 1) =
      pp n (k + 1) * gx n (k + 1) from rfl]
    group

/-- Conjugation by the trivial braid changes nothing. -/
theorem cj_one (T : Set (BraidGroup n)) : cj 1 T = T := by
  ext t; simp [cj]

/-- If `k ≤ n`, `a p_k⁻¹` is essential and fixed, and `a` starts with a positive letter, then
`Std T` holds or `Rep T` holds with bound the length of the tail of `a`. -/
private theorem pos_case {T : Set (BraidGroup n)} {a : Fr n} {k : ℕ} (hk : k ≤ n)
    (hw : a * (pp n k)⁻¹ ∈ Fixd T) (he : Ess (a * (pp n k)⁻¹)) {c : Ltr n} {t : List (Ltr n)}
    (ha : a.toWord = c :: t) (hc2 : c.2 = true) : Std T ∨ Rep T t.length := by
  have hn := he.pos
  -- we may assume `k < n`
  suffices H : ∀ k < n, a * (pp n k)⁻¹ ∈ Fixd T → Ess (a * (pp n k)⁻¹) → Std T ∨ Rep T t.length by
    rcases lt_or_eq_of_le hk with h | h
    · exact H k h hw he
    · rw [h] at hw he
      refine H 0 hn ?_ ?_
      · rw [pp, inv_one, mul_one]
        have := (Fixd T).mul_mem hw (bd_mem T)
        rwa [inv_mul_cancel_right] at this
      · have := (ess_mul_bd (x := a * (pp n n)⁻¹) 1).mpr he
        rw [zpow_one, inv_mul_cancel_right] at this
        rwa [pp, inv_one, mul_one]
  clear hk hw he k
  intro k hk hw he
  have hred : IsReduced (c :: t) := ha ▸ isReduced_toWord
  have hat : a = el c * FreeGroup.mk t := by rw [el_mul_mk, ← ha, mk_toWord]
  set i := c.1.val with hi
  have hin : i < n := c.1.isLt
  have hcc : c = (⟨i, hin⟩, true) := Prod.ext rfl hc2
  have hcd : cd c = 2 * i + 1 := by simp [cd, hc2, hi]
  have hel : el c = gx n i := by rw [hcc, el_true, gx_of hin]
  -- the last letter
  obtain ⟨l, d, hld⟩ : ∃ l d, c :: t = l ++ [d] :=
    ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil c t)).symm⟩
  by_cases hlast : 0 < k ∧ d.1.val + 1 = k ∧ d.2 = true
  · -- the last letter is absorbed
    obtain ⟨h₁, h₂, h₃⟩ := hlast
    right
    refine ⟨1, k - 1, FreeGroup.mk l, by omega, ?_, ?_, ?_⟩
    · refine norm_mk_le.trans ?_
      have := congrArg List.length hld
      simp at this; omega
    all_goals
      have e : a * (pp n k)⁻¹ = FreeGroup.mk l * (pp n (k - 1))⁻¹ := by
        have e₁ : a = FreeGroup.mk l * gx n (k - 1) := by
          rw [← mk_toWord (x := a), ha, hld, ← FreeGroup.mul_mk]
          congr 1
          have : d = (⟨k - 1, by omega⟩, true) := Prod.ext (Fin.ext (by simp only; omega)) h₃
          rw [this, gx_of (show k - 1 < n by omega)]; rfl
        have e₂ : pp n k = pp n (k - 1) * gx n (k - 1) := by
          conv_lhs => rw [show k = k - 1 + 1 by omega]
          rfl
        rw [e₁, e₂]; group
      rw [← e]
    · rwa [cj_one]
    · exact he
  have hbd : ∀ u : Fr n, ∀ s, u.toWord = s ++ [d] → hc u⁻¹ ≠ hc (pp n k)⁻¹ := by
    intro u s hu h
    rw [hc_inv_snoc hu, hc_pp_inv hk.le] at h
    apply hlast
    have := cd_pos (bar d)
    refine ⟨by omega, ?_⟩
    obtain ⟨j, s⟩ := d
    cases s <;> simp [cd, bar] at h ⊢ <;> omega
  have hhw : hc (a * (pp n k)⁻¹) = 2 * i + 1 := by
    have ha1 : a ≠ 1 := by intro h; rw [h, toWord_one] at ha; exact absurd ha (by simp)
    rw [hc_mul_of_ne (hbd a l (by rw [ha, hld])) ha1, hc, ha]
    exact hcd
  by_cases hi0 : i = 0
  · -- turn the base point
    right
    have e : a = gx n 0 * FreeGroup.mk t := by rw [hat, hel, hi0]
    rw [e] at hw he
    exact rotate hk.le hn hw he norm_mk_le
  -- the consecutive letters do not cross the first one, else there is a shorter fixed element
  by_cases hch : (c :: t).IsChain (Ncr i)
  swap
  · right
    have : ∃ l₁ d₁ e₁ l₂, c :: t = l₁ ++ d₁ :: e₁ :: l₂ ∧ ¬ Ncr i d₁ e₁ := by
      by_contra hn'
      push Not at hn'
      exact hch (isChain_of_split hn')
    obtain ⟨l₁, d₁, e₁, l₂, hsp, hcr⟩ := this
    have hsp' : c :: t = (l₁ ++ [d₁]) ++ (e₁ :: l₂) := by rw [hsp]; simp
    have ru : IsReduced (l₁ ++ [d₁]) := hred.infix ⟨[], e₁ :: l₂, by rw [hsp']; simp⟩
    have rv : IsReduced (e₁ :: l₂) := hred.infix ⟨l₁ ++ [d₁], [], by rw [hsp']; simp⟩
    set u := FreeGroup.mk (l₁ ++ [d₁]) with hu
    set v := FreeGroup.mk (e₁ :: l₂) with hv
    have hau : a = u * v := by rw [hu, hv, FreeGroup.mul_mk, ← hsp', ← ha, mk_toWord]
    have hvw : v.toWord = e₁ :: l₂ := toWord_mk_red rv
    have huw : u.toWord = l₁ ++ [d₁] := toWord_mk_red ru
    have hv1 : v ≠ 1 := by intro h; rw [h, toWord_one] at hvw; exact absurd hvw (by simp)
    have hu1 : u ≠ 1 := by intro h; rw [h, toWord_one] at huw; exact absurd huw (by simp)
    obtain ⟨s, hs⟩ : ∃ s, v.toWord = s ++ [d] := by
      have h₁ : (e₁ :: l₂).getLast? = some d := by
        have := congrArg List.getLast? (hsp'.symm.trans hld)
        rw [List.getLast?_append_cons, List.getLast?_append_cons] at this
        simpa using this
      obtain ⟨s, hs⟩ := List.getLast?_eq_some_iff.mp h₁
      exact ⟨s, by rw [hvw, hs]⟩
    have hvv : hc (v * (pp n k)⁻¹) = cd e₁ := by
      rw [hc_mul_of_ne (hbd v s hs) hv1, hc, hvw]; rfl
    have hfix : u ∈ Fixd T := by
      refine fixd_prefix (v := v * (pp n k)⁻¹) hw (by rw [hau, mul_assoc]) hu1 ?_ ?_
      · intro h; rw [h, hc_one] at hvv; have := cd_pos e₁; omega
      · rw [hhw, hvv, hc_inv_snoc huw]
        unfold Ncr at hcr
        have hd₁ : cd (bar d₁) = 2 * d₁.1.val + (if d₁.2 then 2 else 1) := by
          obtain ⟨j, s⟩ := d₁; cases s <;> simp [cd, bar]
        have he₁ : cd e₁ = 2 * e₁.1.val + (if e₁.2 then 1 else 2) := rfl
        rw [hd₁, he₁]
        cases h₁ : d₁.2 <;> cases h₂ : e₁.2 <;> simp only [h₁, h₂, Bool.false_eq_true, and_true,
          and_false, or_false, ite_true, ite_false] at hcr ⊢ <;> omega
    have hhu : hc u = 2 * i + 1 := by
      have := hhw
      rw [hau, mul_assoc, hc_mul_of_ne _ hu1] at this
      · exact this
      · rw [hvv, hc_inv_snoc huw]
        have := (red_cons_ne (hred.infix (L₁ := d₁ :: e₁ :: l₂) ⟨l₁, [], by rw [hsp]; simp⟩)).2
        exact fun h => this h.symm
    refine ⟨1, 0, u, by omega, ?_, ?_, ?_⟩
    · refine norm_mk_le.trans ?_
      have := congrArg List.length hsp
      simp at this ⊢; omega
    · rw [cj_one, pp, inv_one, mul_one]; exact hfix
    · rw [pp, inv_one, mul_one]; exact ess_of_hc (by omega) hin hhu
  -- the end of the word
  have hi1 : i ≤ n - 1 := by omega
  have hd₁ : cd (bar d) = 2 * d.1.val + (if d.2 then 2 else 1) := by
    obtain ⟨j, s⟩ := d; cases s <;> simp [cd, bar]
  have hgl : ∀ x, (c :: t).getLast? = some x → x = d := by
    intro x hx; rw [hld] at hx; simpa using hx.symm
  have hstd : 0 < k → ((hc a⁻¹ < 2 * i + 1 ∧ 2 * i + 1 < 2 * k) ∨ (2 * k < 2 * i + 1 ∧
      2 * i + 1 < hc a⁻¹)) → Std T := by
    intro hk0 h
    have ha1 : a ≠ 1 := by intro h; rw [h, toWord_one] at ha; exact absurd ha (by simp)
    have hp1 : (pp n k)⁻¹ ≠ 1 := by
      intro h; have := hc_pp_inv hk.le; rw [h, hc_one] at this; omega
    have hfix : a ∈ Fixd T := by
      refine fixd_prefix hw rfl ha1 hp1 ?_
      rw [hhw, hc_pp_inv hk.le]; exact h
    refine ⟨1, k, hk0, hk, ?_⟩
    rw [cj_one]
    have := (Fixd T).mul_mem ((Fixd T).inv_mem hw) hfix
    rwa [mul_inv_rev, inv_inv, inv_mul_cancel_right] at this
  have hainv : hc a⁻¹ = cd (bar d) := hc_inv_snoc (by rw [ha, hld])
  -- transport by the braid `σ_0 ⋯ σ_{i-1}`
  have hΦ : ∀ z y : Fr n, act n (asc n i) (a * (pp n k)⁻¹) = gx n 0 * z * y⁻¹ → ∀ k', y = pp n k' →
      k' ≤ n → z.norm ≤ t.length → Rep T t.length := by
    intro z y h k' hy hk' hz
    subst hy
    apply Rep.of_cj (g := asc n i)
    refine rotate hk' hn ?_ ?_ hz
    · rw [← h, mem_fixd_cj, act_inv_act]; exact hw
    · rw [← h, act_ess]; exact he
  have hΦa : act n (asc n i) a = gx n 0 * act n (asc n i) (FreeGroup.mk t) := by
    rw [hat, map_mul, hel, (act_asc hi1).1]
  by_cases hki : i < k
  · by_cases hdl : d.1.val < i
    · left
      refine hstd (by omega) (Or.inl ?_)
      rw [hainv, hd₁]
      split_ifs <;> omega
    · right
      have := (asc_len₁ hi1 (c :: t) hch
        (fun x hx => by rw [hgl x hx]; exact hdl)).2.2 c t rfl rfl hc2
      refine hΦ _ (pp n k) ?_ k rfl hk.le this
      rw [map_mul, map_inv, hΦa, act_asc_pp hi1 hki]
  · by_cases hdl : d.1.val < i ∨ (d.1.val = i ∧ d.2 = false)
    · right
      have := (asc_len₂ hi1 (c :: t) hch (fun x hx => by rw [hgl x hx]; exact hdl)
        (by simp)).2.2 c t rfl rfl hc2
      refine hΦ _ (pp n (k + 1)) ?_ (k + 1) rfl (by omega) this
      rw [map_mul, map_inv, hΦa, act_asc_pp' hi1 (by omega)]
      group
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · right
        have := (asc_len₁ hi1 (c :: t) hch
          (fun x hx h => hdl (Or.inl (by rwa [hgl x hx] at h)))).2.2
          c t rfl rfl hc2
        refine hΦ _ (pp n 0) ?_ 0 rfl (by omega) this
        rw [map_mul, map_inv, hΦa, pp, map_one]
      · left
        refine hstd hk0 (Or.inr ⟨by omega, ?_⟩)
        rw [hainv, hd₁]
        push Not at hdl
        cases hd2 : d.2 with
        | true => simp only [ite_true]; omega
        | false =>
          have := hdl.2
          rw [hd2] at this
          simp only [Bool.false_eq_true, ite_false]
          have : d.1.val ≠ i := fun h => this h rfl
          omega

/-- The mirror letter. -/
private def mirL (c : Ltr n) : Ltr n := (c.1.rev, !c.2)

private theorem mirL_mirL (c : Ltr n) : mirL (mirL c) = c := by
  obtain ⟨k, e⟩ := c; simp [mirL]

private theorem mirL_bar (c : Ltr n) : mirL (bar c) = bar (mirL c) := by
  obtain ⟨k, e⟩ := c; simp [mirL, bar]

/-- The mirror endomorphism `x_j ↦ x_{n-1-j}⁻¹`. -/
private def mirHom (n : ℕ) : Fr n →* Fr n := FreeGroup.lift fun k => el (mirL (k, true))

private theorem mirHom_el (c : Ltr n) : mirHom n (el c) = el (mirL c) := by
  obtain ⟨k, e⟩ := c
  cases e with
  | true => rw [el_true]; simp [mirHom]
  | false =>
    rw [el_false, map_inv, show (k, false) = bar (k, true) from rfl, mirL_bar, ← el_inv]
    simp [mirHom]

private theorem mirHom_gx {j : ℕ} (hj : j < n) : mirHom n (gx n j) = (gx n (n - 1 - j))⁻¹ := by
  rw [gx_of hj, ← el_true, mirHom_el, gx_of (show n - 1 - j < n by omega), ← el_false]
  congr 1
  refine Prod.ext (Fin.ext ?_) rfl
  simp [mirL, Fin.val_rev]; omega

private theorem mirHom_mirHom (x : Fr n) : mirHom n (mirHom n x) = x := by
  have : (mirHom n).comp (mirHom n) = MonoidHom.id (Fr n) := by
    apply FreeGroup.ext_hom
    intro k
    rw [MonoidHom.comp_apply, ← el_true, mirHom_el, mirHom_el, mirL_mirL]; rfl
  exact DFunLike.congr_fun this x

private theorem mirHom_word (a : Fr n) : (mirHom n a).toWord = a.toWord.map mirL := by
  suffices H : ∀ l : List (Ltr n), IsReduced l → (mirHom n (FreeGroup.mk l)).toWord = l.map mirL by
    have := H a.toWord isReduced_toWord
    rwa [mk_toWord] at this
  intro l
  induction l with
  | nil => intro _; rw [← FreeGroup.one_eq_mk, map_one, toWord_one]; rfl
  | cons c l ih =>
    intro hl
    have h := red_cons_ne hl
    rw [← el_mul_mk, map_mul, mirHom_el, toWord_el_mul, ih h.1, List.map_cons]
    rw [hc, ih h.1]
    cases l with
    | nil => have := cd_pos (bar (mirL c)); simp only [List.map_nil, hd]; omega
    | cons d l =>
      simp only [List.map_cons, hd]
      intro h'
      apply h.2
      simp only [hd]
      congr 1
      have h₁ := cd_inj h'
      rw [← mirL_bar] at h₁
      rw [← mirL_mirL d, h₁, mirL_mirL]

/-- The mirror endomorphism of the braid group, `σ_k ↦ σ_{n-2-k}⁻¹`. -/
private def mir (n : ℕ) : BraidGroup n →* BraidGroup n :=
  braidLift (fun i => (sg n (n - 2 - i.val))⁻¹)
    (by
      intro i j h
      have hj := j.isLt
      have e : n - 2 - i.val = n - 2 - j.val + 1 := by omega
      have := sg_braid n (n - 2 - j.val) (by omega)
      rw [e, ← mul_inv_rev, ← mul_inv_rev, ← mul_inv_rev, ← mul_inv_rev, ← mul_assoc, ← mul_assoc,
        this])
    (by
      intro i j h
      have hj := j.isLt
      rw [← mul_inv_rev, ← mul_inv_rev, sg_far n (n - 2 - j.val) (n - 2 - i.val) (by omega)])

private theorem act_mir (b : BraidGroup n) (x : Fr n) :
    act n (mir n b) (mirHom n x) = mirHom n (act n b x) := by
  -- the statement for a generator
  have gen : ∀ k, k < n - 1 → ∀ x : Fr n,
      act n (sg n (n - 2 - k)) (mirHom n (act n (sg n k) x)) = mirHom n x := by
    intro k hk x
    have hk' : n - 2 - k < n - 1 := by omega
    have : ((act n (sg n (n - 2 - k))).toMonoidHom.comp (mirHom n)).comp
        (act n (sg n k)).toMonoidHom = mirHom n := by
      apply FreeGroup.ext_hom
      intro j
      change act n (sg n (n - 2 - k)) (mirHom n (act n (sg n k) (of j))) = mirHom n (of j)
      have hj := j.isLt
      rw [of_eq_gx, act_sg_gx hk]
      by_cases h₁ : j.val = k
      · have e₁ := mirHom_gx (n := n) (j := k) (by omega)
        have e₂ := mirHom_gx (n := n) (j := k + 1) (by omega)
        rw [ite_eq_left h₁, h₁]
        simp only [map_mul, map_inv, e₁, e₂, inv_inv]
        rw [act_sg_gx hk', act_sg_gx hk', ite_eq_right (by omega), ite_eq_left (by omega),
          ite_eq_left (by omega), show n - 2 - k + 1 = n - 1 - k by omega]
        group
      · by_cases h₂ : j.val = k + 1
        · rw [ite_eq_right h₁, ite_eq_left h₂, h₂, mirHom_gx (by omega), mirHom_gx (by omega),
          map_inv,
            act_sg_gx hk', ite_eq_right (by omega), ite_eq_left (by omega),
            show n - 2 - k = n - 1 - (k + 1) by omega]
        · rw [ite_eq_right h₁, ite_eq_right h₂, mirHom_gx hj, map_inv, act_sg_gx hk',
            ite_eq_right (by omega), ite_eq_right (by omega)]
    exact DFunLike.congr_fun this x
  induction b using braid_induction generalizing x with
  | h1 => rw [map_one, act_one, act_one]
  | hg k hk b ih =>
    have e : mir n (sg n k) = (sg n (n - 2 - k))⁻¹ := braidLift_sg _ _ _ hk
    rw [map_mul, act_mul, ih, act_mul, e, ← gen k hk (act n b x), act_inv_act]
  | hi k hk b ih =>
    have e : mir n (sg n k) = (sg n (n - 2 - k))⁻¹ := braidLift_sg _ _ _ hk
    rw [map_mul, act_mul, ih, act_mul, map_inv, e, inv_inv]
    have := gen k hk (act n (sg n k)⁻¹ (act n b x))
    rw [act_act_inv] at this
    exact this

private theorem mirHom_pp {k : ℕ} (hk : k ≤ n) : mirHom n (pp n k) = (bd n)⁻¹ * pp n (n - k) := by
  induction k with
  | zero => rw [pp, map_one, Nat.sub_zero, inv_mul_cancel]
  | succ k ih =>
    have e : pp n (n - k) = pp n (n - (k + 1)) * gx n (n - 1 - k) := by
      conv_lhs => rw [show n - k = n - (k + 1) + 1 by omega]
      rw [pp, show n - (k + 1) = n - 1 - k by omega]
    rw [pp, map_mul, ih (by omega), mirHom_gx (by omega), e]
    group

private theorem mem_fixd_mir {T : Set (BraidGroup n)} {x : Fr n} :
    x ∈ Fixd (mir n '' T) ↔ mirHom n x ∈ Fixd T := by
  constructor
  · intro h t ht
    have := h _ ⟨t, ht, rfl⟩
    rw [← mirHom_mirHom x, act_mir] at this
    have := congrArg (mirHom n) this
    rwa [mirHom_mirHom, mirHom_mirHom] at this
  · rintro h _ ⟨t, ht, rfl⟩
    have := h t ht
    rw [← mirHom_mirHom x, act_mir, this]

private theorem mir_ess {x : Fr n} : Ess (mirHom n x) ↔ Ess x := by
  have h : ∀ x : Fr n, Ess (mirHom n x) → Ess x := by
    rintro x h ⟨k, rfl⟩
    apply h
    change mirHom n (bd n ^ k) ∈ _
    rw [map_zpow, mirHom_pp le_rfl, Nat.sub_self, pp, mul_one, inv_zpow]
    exact Subgroup.inv_mem _ (Subgroup.zpow_mem_zpowers _ _)
  exact ⟨h x, fun hx => h _ (by rwa [mirHom_mirHom])⟩

/-- If `k ≤ n` and `a p_k⁻¹` is essential and fixed by the conjugate by `g` of the mirrored set,
then `mirHom n a` times `p_{n-k}⁻¹` is essential and fixed by the conjugate by `mir n g` of `T`. -/
private theorem mir_form {T : Set (BraidGroup n)} {g : BraidGroup n} {a : Fr n} {k : ℕ} (hk : k ≤ n)
    (hw : a * (pp n k)⁻¹ ∈ Fixd (cj g (mir n '' T))) (he : Ess (a * (pp n k)⁻¹)) :
    mirHom n a * (pp n (n - k))⁻¹ ∈ Fixd (cj (mir n g) T) ∧
      Ess (mirHom n a * (pp n (n - k))⁻¹) := by
  have e : mirHom n (a * (pp n k)⁻¹) = mirHom n a * (pp n (n - k))⁻¹ * bd n := by
    rw [map_mul, map_inv, mirHom_pp hk]; group
  rw [mem_fixd_cj, mem_fixd_mir, ← act_mir, map_inv, ← mem_fixd_cj, e] at hw
  rw [← mir_ess, e] at he
  refine ⟨(Subgroup.mul_mem_cancel_right _ (bd_mem _)).mp hw, ?_⟩
  have := ess_mul_bd (x := mirHom n a * (pp n (n - k))⁻¹) 1
  rw [zpow_one] at this
  exact this.mp he

private theorem mirHom_norm (a : Fr n) : (mirHom n a).norm = a.norm := by
  rw [norm_def', norm_def', mirHom_word, List.length_map]

private theorem Rep.of_mir {T : Set (BraidGroup n)} {N : ℕ} (h : Rep (mir n '' T) N) : Rep T N := by
  obtain ⟨g, k, a, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨h₅, h₆⟩ := mir_form h₁ h₃ h₄
  exact ⟨mir n g, n - k, mirHom n a, by omega, by rwa [mirHom_norm], h₅, h₆⟩

private theorem Std.of_mir {T : Set (BraidGroup n)} (h : Std (mir n '' T)) : Std T := by
  obtain ⟨g, k, h₁, h₂, h₃⟩ := h
  refine ⟨mir n g, n - k, by omega, by omega, ?_⟩
  rw [mem_fixd_cj, mem_fixd_mir, ← act_mir, map_inv, ← mem_fixd_cj, mirHom_pp h₂.le] at h₃
  exact (Subgroup.mul_mem_cancel_left _ (Subgroup.inv_mem _ (bd_mem _))).mp h₃

private theorem image_mir_mir (T : Set (BraidGroup n)) {x : Fr n} :
    x ∈ Fixd (mir n '' (mir n '' T)) ↔ x ∈ Fixd T := by
  rw [mem_fixd_mir, mem_fixd_mir, mirHom_mirHom]

/-- Braids with a common essential fixed element fix a partial product, after a conjugation. -/
theorem exists_std {T : Set (BraidGroup n)} (h : ∃ w, w ∈ Fixd T ∧ Ess w) : Std T := by
  classical
  have hex : ∃ N, Rep T N := by
    obtain ⟨w, hw, hw'⟩ := h
    refine ⟨w.norm, 1, 0, w, by omega, le_rfl, ?_, ?_⟩
    · rw [cj_one, pp, inv_one, mul_one]; exact hw
    · rw [pp, inv_one, mul_one]; exact hw'
  obtain ⟨g, k, a, hk, ha, hw, he⟩ := Nat.find_spec hex
  set N := Nat.find hex with hN
  have hmin : ∀ M, Rep T M → N ≤ M := fun M hM => Nat.find_min' hex hM
  cases hwd : a.toWord with
  | nil =>
    have ha1 : a = 1 := toWord_eq_nil_iff.mp hwd
    subst ha1
    rw [one_mul] at hw he
    refine ⟨g, k, ?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | h'
      · exfalso; apply he; rw [pp, inv_one]; exact Subgroup.one_mem _
      · exact h'
    · rcases lt_or_eq_of_le hk with h' | h'
      · exact h'
      · exfalso; apply he; rw [h']; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
    · have := (Fixd (cj g T)).inv_mem hw
      rwa [inv_inv] at this
  | cons c t =>
    have hlen : t.length + 1 ≤ N := by
      rw [norm_def', hwd] at ha; simpa using ha
    cases hc2 : c.2 with
    | true =>
      rcases pos_case hk hw he hwd hc2 with h' | h'
      · exact h'.of_cj
      · have := hmin _ h'.of_cj; omega
    | false =>
      -- pass to the mirror
      have hw' : a * (pp n k)⁻¹ ∈ Fixd (cj 1 (mir n '' (mir n '' (cj g T)))) := by
        rw [cj_one, image_mir_mir]; exact hw
      obtain ⟨h₁, h₂⟩ := mir_form hk hw' he
      rw [map_one, cj_one] at h₁
      rcases pos_case (by omega) h₁ h₂ (c := mirL c) (t := t.map mirL)
        (by rw [mirHom_word, hwd]; rfl) (by simp [mirL, hc2]) with h' | h'
      · exact h'.of_mir.of_cj
      · rw [List.length_map] at h'
        have := hmin _ h'.of_mir.of_cj; omega

end MathlibExt.GroupTheory.BraidRoots.Internal
