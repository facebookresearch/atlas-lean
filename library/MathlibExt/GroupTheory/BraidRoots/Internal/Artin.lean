/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.Action
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Artin's reduction of a system of conjugates of the generators

The main result is `artin_block`, after E. Artin: a braid that fixes the product of a block of
generators fixes, after multiplication by a braid on the strands of the block, each generator of the
block.
-/

public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted renaming invLetter → bar

open FreeGroup hiding map_one map_mul map_inv
open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)

variable {n : ℕ}

private theorem common_prefix {α : Type*} {a b p s t : List α} {c d : α} (h₁ : p <+: a ++ c :: s)
    (h₂ : p <+: b ++ d :: t) (hne : c ≠ d) (hn₁ : ¬ a ++ [c] <+: b) (hn₂ : ¬ b ++ [d] <+: a) :
    p.length ≤ a.length ∧ p.length ≤ b.length := by
  have ea : a ++ [c] <+: a ++ c :: s := ⟨s, by simp⟩
  have eb : b ++ [d] <+: b ++ d :: t := ⟨t, by simp⟩
  constructor
  · by_contra h
    have h₃ : a ++ [c] <+: p := List.prefix_of_prefix_length_le ea h₁ (by simp; omega)
    have h₄ : a ++ [c] <+: b ++ d :: t := h₃.trans h₂
    rcases lt_trichotomy a.length b.length with hl | hl | hl
    · exact hn₁ (List.prefix_of_prefix_length_le h₄ ⟨d :: t, rfl⟩ (by simp; omega))
    · have h₅ := (List.prefix_of_prefix_length_le h₄ eb (by simp; omega)).eq_of_length
        (by simp; omega)
      have := List.append_inj' h₅ rfl
      simp only [List.cons.injEq, and_true] at this
      exact hne this.2
    · have h₅ : a <+: b ++ d :: t := (List.prefix_append _ _).trans h₄
      exact hn₂ (List.prefix_of_prefix_length_le eb h₅ (by simp; omega))
  · by_contra h
    have h₃ : b ++ [d] <+: p := List.prefix_of_prefix_length_le eb h₂ (by simp; omega)
    have h₄ : b ++ [d] <+: a ++ c :: s := h₃.trans h₁
    rcases lt_trichotomy b.length a.length with hl | hl | hl
    · exact hn₂ (List.prefix_of_prefix_length_le h₄ ⟨c :: s, rfl⟩ (by simp; omega))
    · have h₅ := (List.prefix_of_prefix_length_le h₄ ea (by simp; omega)).eq_of_length
        (by simp; omega)
      have := List.append_inj' h₅ rfl
      simp only [List.cons.injEq, and_true] at this
      exact hne this.2.symm
    · have h₅ : b <+: a ++ c :: s := (List.prefix_append _ _).trans h₄
      exact hn₁ (List.prefix_of_prefix_length_le ea h₅ (by simp; omega))

/-- A word representing a conjugate of a generator, before reduction. -/
private def cw (u : List (Ltr n)) (z : Fin n) : List (Ltr n) := u ++ (z, true) :: invRev u

private theorem cw_length (u : List (Ltr n)) (z : Fin n) : (cw u z).length = 2 * u.length + 1 := by
  simp [cw]; omega

private theorem cw_mk (u : List (Ltr n)) (z : Fin n) :
    FreeGroup.mk (cw u z) = FreeGroup.mk u * of z * (FreeGroup.mk u)⁻¹ := by
  rw [cw, FreeGroup.inv_mk]
  change _ = FreeGroup.mk u * FreeGroup.mk [(z, true)] * _
  rw [FreeGroup.mul_mk, FreeGroup.mul_mk]
  simp

/-- Every conjugate of a generator has such a word. -/
private theorem conj_word (g : Fr n) (z : Fin n) :
    ∃ u : List (Ltr n), (g * of z * g⁻¹).toWord = cw u z := by
  suffices H : ∀ l : List (Ltr n), ∃ u : List (Ltr n),
      (FreeGroup.mk l * of z * (FreeGroup.mk l)⁻¹).toWord = cw u z by
    have := H g.toWord
    rwa [mk_toWord] at this
  intro l
  induction l with
  | nil =>
    refine ⟨[], ?_⟩
    rw [← FreeGroup.one_eq_mk, one_mul, inv_one, mul_one, toWord_of]
    simp [cw]
  | cons c l ih =>
    obtain ⟨u, hu⟩ := ih
    set y := FreeGroup.mk l * of z * (FreeGroup.mk l)⁻¹ with hy
    have e : FreeGroup.mk (c :: l) * of z * (FreeGroup.mk (c :: l))⁻¹ = el c * y * (el c)⁻¹ := by
      rw [← el_mul_mk, hy]; group
    rw [e]
    have hyr : IsReduced (cw u z) := hu ▸ isReduced_toWord
    have hym : y = FreeGroup.mk (cw u z) := by rw [← hu, mk_toWord]
    cases u with
    | nil =>
      by_cases hcz : c.1 = z
      · -- the letter commutes with the generator
        refine ⟨[], ?_⟩
        have : el c * y * (el c)⁻¹ = of z := by
          rw [hym, cw_mk]
          obtain ⟨k, s⟩ := c
          simp only at hcz
          subst hcz
          cases s with
          | true => rw [el_true, ← FreeGroup.one_eq_mk]; group
          | false => rw [el_false, ← FreeGroup.one_eq_mk]; group
        rw [this, toWord_of]; simp [cw]
      · refine ⟨[c], ?_⟩
        have : el c * y * (el c)⁻¹ = FreeGroup.mk (cw [c] z) := by
          rw [cw_mk, hym, cw_mk, ← FreeGroup.one_eq_mk]
          change el c * _ * _ = el c * _ * (el c)⁻¹
          group
        rw [this]
        apply toWord_mk_red
        rw [cw]
        simp only [List.singleton_append]
        refine red_cons (red_cons IsReduced.singleton ?_) ?_
        · intro h
          exact hcz (congrArg Prod.fst (cd_inj h))
        · intro h
          exact hcz (congrArg Prod.fst (cd_inj h)).symm
    | cons d u =>
      by_cases hcd : c = bar d
      · refine ⟨u, ?_⟩
        have : el c * y * (el c)⁻¹ = FreeGroup.mk (cw u z) := by
          rw [cw_mk, hym, cw_mk, ← el_mul_mk, hcd, ← el_inv]; group
        rw [this]
        apply toWord_mk_red
        refine hyr.infix ⟨[d], [bar d], ?_⟩
        simp [cw, invRev, bar]
      · refine ⟨c :: d :: u, ?_⟩
        have : el c * y * (el c)⁻¹ = FreeGroup.mk (cw (c :: d :: u) z) := by
          rw [cw_mk, hym, cw_mk, ← el_mul_mk c]; group
        rw [this]
        apply toWord_mk_red
        have e₁ : cw (c :: d :: u) z = c :: (cw (d :: u) z ++ [bar c]) := by
          simp [cw, invRev, bar]
        have h₁ : IsReduced (c :: cw (d :: u) z) := by
          apply red_cons hyr
          simp only [cw, List.cons_append, hd]
          intro h
          exact hcd (by rw [cd_inj h, bar_bar])
        have h₂ : IsReduced (cw (d :: u) z ++ [bar c]) := by
          have e₂ : cw (d :: u) z ++ [bar c] = cw (d :: u) z ++ [bar c] := rfl
          have h₃ : IsReduced ([bar d] ++ [bar c]) := by
            rw [List.singleton_append]
            apply red_cons IsReduced.singleton
            simp only [hd, bar_bar]
            intro h
            exact hcd (by rw [← cd_inj h, bar_bar])
          have e₃ : cw (d :: u) z = (d :: (u ++ (z, true) :: invRev u)) ++ [bar d] := by
            simp [cw, invRev, bar]
          rw [e₃] at hyr ⊢
          exact IsReduced.append_overlap hyr h₃ (by simp)
        rw [e₁]
        have h₄ : IsReduced (([c] ++ cw (d :: u) z) ++ [bar c]) :=
          IsReduced.append_overlap (by simpa using h₁) h₂ (by simp [cw])
        simpa using h₄

/-- For `k < n - 1`, the inverse generator sends `x_k` to `x_{k+1}` and `x_{k+1}` to
`x_{k+1}⁻¹ x_k x_{k+1}` and fixes all other free generators. -/
theorem act_sg_inv_gx {k : ℕ} (hk : k < n - 1) (j : ℕ) : act n (sg n k)⁻¹ (gx n j) =
    if j = k then gx n (k + 1) else if j = k + 1 then (gx n (k + 1))⁻¹ * gx n k * gx n (k + 1)
    else gx n j := by
  have h : ∀ x y : Fr n, act n (sg n k) y = x → act n (sg n k)⁻¹ x = y := by
    rintro x y rfl
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  by_cases h₁ : j = k
  · rw [ite_eq_left h₁, h₁]
    apply h
    rw [act_sg_gx hk, ite_eq_right (by omega), ite_eq_left rfl]
  · by_cases h₂ : j = k + 1
    · rw [ite_eq_right h₁, ite_eq_left h₂, h₂]
      apply h
      rw [map_mul, map_mul, map_inv, act_sg_gx hk, act_sg_gx hk, ite_eq_right (by omega),
        ite_eq_left rfl, ite_eq_left rfl]
      group
    · rw [ite_eq_right h₁, ite_eq_right h₂]
      apply h
      rw [act_sg_gx hk, ite_eq_right h₁, ite_eq_right h₂]

/-- A braid sends each generator to a conjugate of a generator. -/
private theorem act_gx_conj (b : BraidGroup n) {j : ℕ} (hj : j < n) :
    ∃ (g : Fr n) (z : Fin n), act n b (gx n j) = g * of z * g⁻¹ := by
  induction b using braid_induction with
  | h1 => exact ⟨1, ⟨j, hj⟩, by rw [map_one, gx_of hj]; simp⟩
  | hg k hk b ih =>
    obtain ⟨g, z, h⟩ := ih
    have : ∃ (g' : Fr n) (z' : Fin n), act n (sg n k) (of z) = g' * of z' * g'⁻¹ := by
      rw [of_eq_gx, act_sg_gx hk]
      split_ifs
      · exact ⟨gx n k, ⟨k + 1, by omega⟩, by rw [gx_of (show k + 1 < n by omega)]⟩
      · exact ⟨1, ⟨k, by omega⟩, by rw [gx_of (show k < n by omega)]; simp⟩
      · exact ⟨1, z, by rw [of_eq_gx]; simp⟩
    obtain ⟨g', z', h'⟩ := this
    refine ⟨act n (sg n k) g * g', z', ?_⟩
    rw [map_mul, MulAut.mul_apply, h, map_mul, map_mul, map_inv, h']
    group
  | hi k hk b ih =>
    obtain ⟨g, z, h⟩ := ih
    have : ∃ (g' : Fr n) (z' : Fin n), act n (sg n k)⁻¹ (of z) = g' * of z' * g'⁻¹ := by
      rw [of_eq_gx, act_sg_inv_gx hk]
      split_ifs
      · exact ⟨1, ⟨k + 1, by omega⟩, by rw [gx_of (show k + 1 < n by omega)]; simp⟩
      · exact ⟨(gx n (k + 1))⁻¹, ⟨k, by omega⟩, by rw [gx_of (show k < n by omega)]; simp⟩
      · exact ⟨1, z, by rw [of_eq_gx]; simp⟩
    obtain ⟨g', z', h'⟩ := this
    refine ⟨act n (sg n k)⁻¹ g * g', z', ?_⟩
    rw [map_mul, MulAut.mul_apply, h, map_mul, map_mul, h', map_inv (act n (sg n k)⁻¹) g]
    group

/-- The product `y_0 ⋯ y_{k-1}`. -/
private def prd (y : ℕ → Fr n) : ℕ → Fr n
  | 0 => 1
  | k + 1 => prd y k * y k

private theorem prd_congr {y y' : ℕ → Fr n} {k : ℕ} (h : ∀ i < k, y i = y' i) :
    prd y k = prd y' k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prd, prd, ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem map_prd (f : Fr n →* Fr n) (y : ℕ → Fr n) (k : ℕ) :
    f (prd y k) = prd (fun i => f (y i)) k := by
  induction k with
  | zero => exact map_one f
  | succ k ih => rw [prd, map_mul, ih]; rfl

/-- Suppose each `y i` for `i ≤ m` has reduced word `cw (u i) (z i)`. For each `i < m`, neither does
`u i` followed by the inverse of `z i` prefix `u (i + 1)`, nor does `u (i + 1)` followed by
`z (i + 1)` prefix `u i`. Then the reduced product ends in the last centre and its trailing word,
preceded by at least `m` letters, with equality only if every `u i` for `i ≤ m` is empty. -/
private theorem prd_word (y : ℕ → Fr n) (u : ℕ → List (Ltr n)) (z : ℕ → Fin n) (m : ℕ)
    (hy : ∀ i ≤ m, (y i).toWord = cw (u i) (z i))
    (h₁ : ∀ i < m, ¬ u i ++ [(z i, false)] <+: u (i + 1))
    (h₂ : ∀ i < m, ¬ u (i + 1) ++ [(z (i + 1), true)] <+: u i) :
    ∃ W : List (Ltr n), (prd y (m + 1)).toWord = W ++ (z m, true) :: invRev (u m) ∧ m ≤ W.length ∧
      (W.length = m → ∀ i ≤ m, u i = []) := by
  induction m with
  | zero =>
    refine ⟨u 0, ?_, Nat.zero_le _, ?_⟩
    · rw [prd, prd, one_mul, hy 0 le_rfl, cw]
    · intro h i hi
      have : i = 0 := by omega
      subst this
      exact List.eq_nil_of_length_eq_zero h
  | succ m ih =>
    obtain ⟨W, hW, hlen, heq⟩ := ih (fun i hi => hy i (by omega)) (fun i hi => h₁ i (by omega))
      (fun i hi => h₂ i (by omega))
    obtain ⟨s, p, t, e₁, e₂, e₃⟩ := mul_word (prd y (m + 1)) (y (m + 1))
    have hy' := hy (m + 1) le_rfl
    have p₁ : p <+: u m ++ (z m, false) :: invRev W := by
      have : invRev (prd y (m + 1)).toWord = p ++ invRev s := by
        rw [e₁, invRev_append, invRev_invRev]
      rw [hW, invRev_append] at this
      have e : invRev ((z m, true) :: invRev (u m)) = u m ++ [(z m, false)] := by
        have : (z m, true) :: invRev (u m) = [(z m, true)] ++ invRev (u m) := rfl
        rw [this, invRev_append, invRev_invRev]; rfl
      rw [e] at this
      exact ⟨invRev s, by rw [← this]; simp⟩
    have p₂ : p <+: u (m + 1) ++ (z (m + 1), true) :: invRev (u (m + 1)) := by
      rw [← cw, ← hy', e₂]; exact List.prefix_append _ _
    obtain ⟨l₁, l₂⟩ := common_prefix p₁ p₂ (by simp) (h₁ m (by omega)) (h₂ m (by omega))
    obtain ⟨a, ha⟩ : p <+: u m := List.prefix_of_prefix_length_le p₁ (List.prefix_append _ _) l₁
    obtain ⟨b, hb⟩ : p <+: u (m + 1) :=
      List.prefix_of_prefix_length_le p₂ (List.prefix_append _ _) l₂
    have hs : s = W ++ (z m, true) :: invRev a := by
      have : s ++ invRev p = (W ++ (z m, true) :: invRev a) ++ invRev p := by
        rw [← e₁, hW, ← ha, invRev_append]; simp
      exact List.append_cancel_right this
    have ht : t = b ++ (z (m + 1), true) :: invRev (u (m + 1)) := by
      have : p ++ t = p ++ (b ++ (z (m + 1), true) :: invRev (u (m + 1))) := by
        rw [← e₂, hy', cw, ← List.append_assoc, hb]
      exact List.append_cancel_left this
    refine ⟨W ++ (z m, true) :: invRev a ++ b, ?_, ?_, ?_⟩
    · rw [prd, e₃, hs, ht]; simp
    · simp; omega
    · intro h
      simp only [List.length_append, List.length_cons, invRev_length] at h
      have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hb0 : b = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h₃ := heq (by omega)
      intro i hi
      rcases Nat.lt_or_ge i (m + 1) with h' | h'
      · exact h₃ i (by omega)
      · have : i = m + 1 := by omega
        subst this
        have h₄ := h₃ m le_rfl
        rw [ha0, List.append_nil] at ha
        rw [hb0, List.append_nil] at hb
        rw [← hb, ha, h₄]

/-- A product of generators determines them. -/
private theorem prd_of_inj {f g : ℕ → Fin n} {m : ℕ} (h : prd (fun i => (of (f i) : Fr n)) m =
    prd (fun i => of (g i)) m) : ∀ i < m, f i = g i := by
  have hw : ∀ (f : ℕ → Fin n) m, (prd (fun i => (of (f i) : Fr n)) m).toWord =
      (List.range m).map fun i => (f i, true) := by
    intro f m
    have e : prd (fun i => (of (f i) : Fr n)) m =
      FreeGroup.mk ((List.range m).map fun i => (f i, true)) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [prd, ih, List.range_succ, List.map_append, ← FreeGroup.mul_mk]; rfl
    rw [e]
    apply toWord_mk_red
    have : ∀ l : List (Ltr n), (∀ c ∈ l, c.2 = true) → IsReduced l := by
      intro l
      induction l with
      | nil => intro _; exact IsReduced.nil
      | cons c l ih =>
        intro hl
        apply red_cons (ih fun d hd => hl d (List.mem_cons_of_mem _ hd))
        cases l with
        | nil => have := cd_pos (bar c); simp only [hd]; omega
        | cons d l =>
          have h₁ := hl c (by simp)
          have h₂ := hl d (by simp)
          intro h
          have := congrArg Prod.snd (cd_inj h)
          simp [bar, h₁, h₂] at this
    apply this
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    rfl
  intro i hi
  have e := congrArg FreeGroup.toWord h
  rw [hw, hw] at e
  have := congrArg (fun l => l[i]?) e
  simpa [hi] using this

/-- The product `x_l ⋯ x_{l+m-1}` of a block of generators. -/
def blk (n l m : ℕ) : Fr n := prd (fun i => gx n (l + i)) m

/-- A block product with one more generator. -/
theorem blk_succ (l p : ℕ) : blk n l (p + 1) = blk n l p * gx n (l + p) := by rfl

/-- The empty block product is trivial. -/
theorem blk_zero (l : ℕ) : blk n l 0 = 1 := by rfl

/-- A partial product extended by the next block of generators. -/
theorem pp_blk (l m : ℕ) : pp n l * blk n l m = pp n (l + m) := by
  induction m with
  | zero => rw [blk, prd, mul_one, Nat.add_zero]
  | succ m ih =>
    rw [blk, prd, ← mul_assoc]
    change pp n l * blk n l m * _ = _
    rw [ih, ← Nat.add_assoc, pp]

/-- For `l + m ≤ n`, a braid fixing the block product fixes its `m` generators after right
multiplication by a braid on that block. -/
theorem artin_block {l m : ℕ} (hlm : l + m ≤ n) (b : BraidGroup n)
    (hb : act n b (blk n l m) = blk n l m) :
    ∃ g ∈ Subgroup.closure {s | ∃ k, l ≤ k ∧ k + 1 < l + m ∧ s = sg n k},
      ∀ i < m, act n (b * g) (gx n (l + i)) = gx n (l + i) := by
  -- induction on the total length of the images
  suffices H : ∀ (N : ℕ) (b : BraidGroup n), act n b (blk n l m) = blk n l m →
      ∑ i ∈ Finset.range m, (act n b (gx n (l + i))).norm ≤ N →
      ∃ g ∈ Subgroup.closure {s | ∃ k, l ≤ k ∧ k + 1 < l + m ∧ s = sg n k},
        ∀ i < m, act n (b * g) (gx n (l + i)) = gx n (l + i) from H _ b hb le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro b hb hN
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, Subgroup.one_mem _, by omega⟩
  let y (i : ℕ) : Fr n := act n b (gx n (l + i))
  have hy : ∀ i, ∃ (u : List (Ltr n)) (z : Fin n), i < m → (y i).toWord = cw u z := by
    intro i
    by_cases hi : i < m
    · obtain ⟨g, z, h⟩ := act_gx_conj b (show l + i < n by omega)
      obtain ⟨u, hu⟩ := conj_word g z
      exact ⟨u, z, fun _ => by rw [← hu, ← h]⟩
    · exact ⟨[], ⟨0, by omega⟩, fun h => absurd h hi⟩
  choose u z hy using hy
  have hyc : ∀ i < m, y i = FreeGroup.mk (u i) * of (z i) * (FreeGroup.mk (u i))⁻¹ := by
    intro i hi
    rw [← cw_mk, ← hy i hi, mk_toWord]
  have hyn : ∀ i < m, (y i).norm = 2 * (u i).length + 1 := by
    intro i hi; rw [norm_def', hy i hi, cw_length]
  have hsum : ∀ (b' : BraidGroup n) (i : ℕ), i + 1 < m →
      (∀ j, j ≠ i → j ≠ i + 1 → act n b' (gx n (l + j)) = y j) →
      (act n b' (gx n (l + i))).norm + (act n b' (gx n (l + (i + 1)))).norm <
        (y i).norm + (y (i + 1)).norm →
      ∑ j ∈ Finset.range m, (act n b' (gx n (l + j))).norm <
        ∑ j ∈ Finset.range m, (y j).norm := by
    intro b' i hi hj hlt
    have hi₁ : i ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hi₂ : i + 1 ∈ (Finset.range m).erase i :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hi⟩
    rw [← Finset.add_sum_erase _ _ hi₁, ← Finset.add_sum_erase _ _ hi₂,
      ← Finset.add_sum_erase _ _ hi₁, ← Finset.add_sum_erase _ _ hi₂]
    have : ∑ j ∈ ((Finset.range m).erase i).erase (i + 1), (act n b' (gx n (l + j))).norm =
        ∑ j ∈ ((Finset.range m).erase i).erase (i + 1), (y j).norm := by
      apply Finset.sum_congr rfl
      intro j hj'
      simp only [Finset.mem_erase] at hj'
      rw [hj j hj'.2.1 hj'.1]
    rw [this]
    omega
  have hfix : ∀ k, l ≤ k → k + 1 < l + m → act n (sg n k) (blk n l m) = blk n l m := by
    intro k hk hk'
    have h₁ := act_sg_pp (n := n) (k := k) (by omega) (j := l) (by omega)
    have h₂ := act_sg_pp (n := n) (k := k) (by omega) (j := l + m) (by omega)
    rw [← pp_blk, map_mul, h₁] at h₂
    exact mul_left_cancel h₂
  by_cases hred : ∃ i, i + 1 < m ∧ (u i ++ [(z i, false)] <+: u (i + 1) ∨
      u (i + 1) ++ [(z (i + 1), true)] <+: u i)
  · obtain ⟨i, hi, hr⟩ := hred
    have hk : l + i < n - 1 := by omega
    have hmem : sg n (l + i) ∈
        Subgroup.closure {s | ∃ k, l ≤ k ∧ k + 1 < l + m ∧ s = sg n k} :=
      Subgroup.subset_closure ⟨l + i, by omega, by omega, rfl⟩
    rcases hr with ⟨r, hr⟩ | ⟨r, hr⟩
    · -- multiply by the generator
      have e₁ : act n (b * sg n (l + i)) (gx n (l + i)) = y i * y (i + 1) * (y i)⁻¹ := by
        rw [map_mul, MulAut.mul_apply, act_sg_gx hk, ite_eq_left rfl, map_mul, map_mul,
          map_inv]; rfl
      have e₂ : act n (b * sg n (l + i)) (gx n (l + (i + 1))) = y i := by
        rw [map_mul, MulAut.mul_apply, act_sg_gx hk, ite_eq_right (by omega),
          ite_eq_left (by omega)]
      have e₃ : ∀ j, j ≠ i → j ≠ i + 1 → act n (b * sg n (l + i)) (gx n (l + j)) = y j := by
        intro j h₁ h₂
        rw [map_mul, MulAut.mul_apply, act_sg_gx hk, ite_eq_right (by omega),
          ite_eq_right (by omega)]
      have hlt := hsum _ i hi e₃ (by
        rw [e₁, e₂]
        have e₀ : (FreeGroup.mk [(z i, false)] : Fr n) = (of (z i))⁻¹ := el_false _
        have : y i * y (i + 1) * (y i)⁻¹ = FreeGroup.mk (cw (u i ++ r) (z (i + 1))) := by
          rw [cw_mk, hyc i (by omega), hyc (i + 1) hi, ← hr, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
            ← FreeGroup.mul_mk, e₀]
          group
        have h₁ : (y i * y (i + 1) * (y i)⁻¹).norm ≤ 2 * (u i ++ r).length + 1 := by
          rw [this, ← cw_length _ (z (i + 1))]; exact norm_mk_le
        have h₂ := hyn (i + 1) hi
        rw [← hr] at h₂
        simp only [List.length_append, List.length_singleton] at h₁ h₂
        omega)
      obtain ⟨g, hg, hg'⟩ := IH _ (lt_of_lt_of_le hlt hN) (b * sg n (l + i))
        (by rw [map_mul, MulAut.mul_apply, hfix _ (by omega) (by omega), hb]) le_rfl
      exact ⟨sg n (l + i) * g, Subgroup.mul_mem _ hmem hg, by simpa only [mul_assoc] using hg'⟩
    · -- multiply by its inverse
      have e₁ : act n (b * (sg n (l + i))⁻¹) (gx n (l + i)) = y (i + 1) := by
        rw [map_mul, MulAut.mul_apply, act_sg_inv_gx hk, ite_eq_left rfl]; rfl
      have e₂ : act n (b * (sg n (l + i))⁻¹) (gx n (l + (i + 1))) =
        (y (i + 1))⁻¹ * y i * y (i + 1) := by
        rw [map_mul, MulAut.mul_apply, act_sg_inv_gx hk, ite_eq_right (by omega),
          ite_eq_left (by omega),
          map_mul, map_mul, map_inv (act n b)]; rfl
      have e₃ : ∀ j, j ≠ i → j ≠ i + 1 → act n (b * (sg n (l + i))⁻¹) (gx n (l + j)) = y j := by
        intro j h₁ h₂
        rw [map_mul, MulAut.mul_apply, act_sg_inv_gx hk, ite_eq_right (by omega),
          ite_eq_right (by omega)]
      have hlt := hsum _ i hi e₃ (by
        rw [e₁, e₂]
        have e₀ : (FreeGroup.mk [(z (i + 1), true)] : Fr n) = of (z (i + 1)) := el_true _
        have : (y (i + 1))⁻¹ * y i * y (i + 1) = FreeGroup.mk (cw (u (i + 1) ++ r) (z i)) := by
          rw [cw_mk, hyc i (by omega), hyc (i + 1) hi, ← hr, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
            ← FreeGroup.mul_mk, e₀]
          group
        have h₁ : ((y (i + 1))⁻¹ * y i * y (i + 1)).norm ≤ 2 * (u (i + 1) ++ r).length + 1 := by
          rw [this, ← cw_length _ (z i)]; exact norm_mk_le
        have h₂ := hyn i (by omega)
        rw [← hr] at h₂
        simp only [List.length_append, List.length_singleton] at h₁ h₂
        omega)
      have hfix' : act n (sg n (l + i))⁻¹ (blk n l m) = blk n l m := by
        rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, hfix _ (by omega) (by omega)]
      obtain ⟨g, hg, hg'⟩ := IH _ (lt_of_lt_of_le hlt hN) (b * (sg n (l + i))⁻¹)
        (by rw [map_mul, MulAut.mul_apply, hfix', hb]) le_rfl
      exact ⟨(sg n (l + i))⁻¹ * g, Subgroup.mul_mem _ (Subgroup.inv_mem _ hmem) hg,
        by simpa only [mul_assoc] using hg'⟩
  · -- nothing cancels, so the images are generators
    push Not at hred
    refine ⟨1, Subgroup.one_mem _, ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨W, hW, hlen, heq⟩ := prd_word y u z m' (fun i hi => hy i (by omega))
      (fun i hi => (hred i (by omega)).1) (fun i hi => (hred i (by omega)).2)
    have hprd : prd y (m' + 1) = blk n l (m' + 1) := by
      rw [← hb, blk]
      exact (map_prd (act n b).toMonoidHom _ _).symm
    have hnorm : ∀ k, (blk n l k).norm ≤ k := by
      intro k
      induction k with
      | zero => rw [blk, prd, norm_one]
      | succ k ih =>
        have h₁ := norm_mul_le (blk n l k) (gx n (l + k))
        have h₂ : (gx n (l + k)).norm ≤ 1 := by
          rw [gx]; split_ifs
          · rw [norm_of]
          · rw [norm_one]; omega
        change (blk n l k * gx n (l + k)).norm ≤ _
        omega
    have h₁ := hnorm (m' + 1)
    rw [← hprd, norm_def', hW, List.length_append, List.length_cons, invRev_length] at h₁
    have h₂ := heq (by omega)
    have h₃ : ∀ i < m' + 1, y i = of (z i) := by
      intro i hi
      rw [hyc i hi, h₂ i (by omega), ← FreeGroup.one_eq_mk]; group
    have h₄ : prd (fun i => (of (z i) : Fr n)) (m' + 1) =
        prd (fun i => of (if h : l + i < n then (⟨l + i, h⟩ : Fin n) else ⟨0, by omega⟩)) (m' +
          1) := by
      rw [← prd_congr h₃, hprd, blk]
      apply prd_congr
      intro i hi
      rw [gx_of (show l + i < n by omega), dite_eq_left (show l + i < n by omega)]
    intro i hi
    have h₅ := prd_of_inj h₄ i hi
    rw [dite_eq_left (show l + i < n by omega)] at h₅
    have h₆ : act n b (gx n (l + i)) = of (z i) := h₃ i hi
    rw [mul_one, h₆, h₅, gx_of (show l + i < n by omega)]

end MathlibExt.GroupTheory.BraidRoots.Internal
