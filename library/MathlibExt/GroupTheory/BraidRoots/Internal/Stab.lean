/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.Germ

/-!
# Elements that stabilize a cut

We study the elements of the free group that preserve the germ of a cut. Let an increasing
automorphism preserve a cut and fix no essential element, with bounded cancellation for it and its
inverse. Then near the cut it moves both sides towards the cut or both away (`sign_change`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted renaming invLetter → bar

open FreeGroup hiding map_one map_mul map_inv

variable {n : ℕ} {L : Set (Fr n)} {X : ℕ → List (Ltr n)}

/-- Left multiplication by `c` preserves the germ at the cut. -/
def StG (L : Set (Fr n)) (c : Fr n) : Prop :=
  (∀ P : Fr n → Prop, Ev L P → Ev L fun a => P (c * a)) ∧
    ∀ P : Fr n → Prop, Ev L P → Ev L fun a => P (c⁻¹ * a)

/-- Inverses of elements that preserve the germ preserve it. -/
private theorem StG.inv {c : Fr n} (h : StG L c) : StG L c⁻¹ := ⟨h.2, by rw [inv_inv]; exact h.1⟩

/-- Products of elements that preserve the germ preserve it. -/
private theorem StG.mul {c d : Fr n} (h : StG L c) (h' : StG L d) : StG L (c * d) := by
  constructor
  · intro P hP
    have := h'.1 _ (h.1 P hP)
    simpa only [mul_assoc] using this
  · intro P hP
    have := h.2 _ (h'.2 P hP)
    simpa only [mul_assoc, mul_inv_rev] using this

/-- An increasing automorphism preserving the cut sends each germ stabilizer to another. -/
private theorem StG.image {f : Fr n ≃* Fr n} (hf : StrictMono f) (hk : Keeps L f) {c : Fr n}
    (h : StG L c) :
    StG L (f c) := by
  constructor
  · intro P hP
    have := (h.1 _ (hP.comp hf hk)).comp (strictMono_symm hf) hk.symm
    simpa only [map_mul, MulEquiv.apply_symm_apply] using this
  · intro P hP
    have := (h.2 _ (hP.comp hf hk)).comp (strictMono_symm hf) hk.symm
    simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using this

/-- If `r` begins with `u` and `c` is shorter than `u`, left multiplication by `c` replaces that
prefix by the reduced word of `c * u` without changing the suffix. -/
private theorem word_mul_long {c u r : Fr n} {s : List (Ltr n)} (hc : c.norm < u.norm)
    (hr : r.toWord = u.toWord ++ s) : (c * r).toWord = (c * u).toWord ++ s := by
  obtain ⟨a, p, t, h₁, h₂, h₃⟩ := mul_word c u
  have ht : t ≠ [] := by
    rintro rfl
    rw [norm_def', norm_def', h₁, h₂] at hc
    simp at hc
  have r₁ : IsReduced (a ++ t) := h₃ ▸ isReduced_toWord
  have r₂ : IsReduced (t ++ s) := by
    have : IsReduced (p ++ t ++ s) := by rw [← h₂, ← hr]; exact isReduced_toWord
    exact this.infix ⟨p, [], by simp⟩
  have e : c * r = FreeGroup.mk (a ++ t ++ s) := by
    have e₁ : r = u * FreeGroup.mk s := by
      rw [← mk_toWord (x := r), hr, ← FreeGroup.mul_mk, mk_toWord]
    have e₂ : c * u = FreeGroup.mk (a ++ t) := by rw [← h₃, mk_toWord]
    rw [e₁, ← mul_assoc, e₂, FreeGroup.mul_mk]
  rw [e, toWord_mk_red (IsReduced.append_overlap r₁ r₂ ht), h₃]

/-- Left multiplication by `c` eventually shifts the germ by `t` places. -/
def Shifts (X : ℕ → List (Ltr n)) (c : Fr n) (t : ℤ) : Prop :=
  ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∃ i : ℕ, (i : ℤ) = j + t ∧
    c * FreeGroup.mk (X j) = FreeGroup.mk (X i)

/-- An element that preserves the germ shifts it by a fixed number of places. -/
theorem StG.shifts (h : Germ L X) {c : Fr n} (hc : StG L c) : ∃ t, Shifts X c t := by
  have key : ∀ j, c.norm < j → (c * FreeGroup.mk (X j)).toWord =
      X (c * FreeGroup.mk (X j)).norm := by
    intro j hj
    apply h.eq_of_ev
    refine (hc.2 _ (h j).2).mono ?_
    rintro a ⟨s, hs⟩
    have := word_mul_long (c := c) (u := FreeGroup.mk (X j)) (r := c⁻¹ * a) (s := s)
      (by rwa [h.norm]) (by rw [h.word, hs])
    rw [mul_inv_cancel_left] at this
    exact ⟨s, this.symm⟩
  refine ⟨(c * FreeGroup.mk (X (c.norm + 1))).norm - (c.norm + 1), c.norm + 1, fun j hj => ?_⟩
  refine ⟨(c * FreeGroup.mk (X j)).norm, ?_, by rw [← key j (by omega), mk_toWord]⟩
  induction j, hj using Nat.le_induction with
  | base => push_cast; ring
  | succ j hj ih =>
    obtain ⟨s, hs⟩ := h.prefix (Nat.le_succ j)
    have hl : s.length = 1 := by
      have := congrArg List.length hs
      rw [List.length_append, (h j).1, (h (j + 1)).1] at this; omega
    have := word_mul_long (c := c) (u := FreeGroup.mk (X j)) (r := FreeGroup.mk (X (j + 1)))
      (s := s) (by rw [h.norm]; omega) (by rw [h.word, h.word, hs])
    rw [norm_def', this, List.length_append, hl, ← norm_def']
    push_cast at ih ⊢
    omega

/-- Shifts of the germ add under multiplication. -/
private theorem Shifts.mul {c d : Fr n} {s t : ℤ} (hc : Shifts X c s) (hd : Shifts X d t) :
    Shifts X (c * d) (s + t) := by
  obtain ⟨J, hJ⟩ := hc
  obtain ⟨J', hJ'⟩ := hd
  refine ⟨max J' (J + t.natAbs), fun j hj => ?_⟩
  obtain ⟨i, hi, e⟩ := hJ' j (by omega)
  obtain ⟨k, hk, e'⟩ := hJ i (by omega)
  exact ⟨k, by omega, by rw [mul_assoc, e, e']⟩

/-- The inverse shifts the germ the other way. -/
theorem Shifts.inv {c : Fr n} {t : ℤ} (hc : Shifts X c t) : Shifts X c⁻¹ (-t) := by
  obtain ⟨J, hJ⟩ := hc
  refine ⟨J + t.natAbs, fun j hj => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = j - t := ⟨(j - t).toNat, by omega⟩
  obtain ⟨k, hk, e⟩ := hJ i (by omega)
  refine ⟨i, by omega, ?_⟩
  have : k = j := by omega
  subst this
  rw [← e, inv_mul_cancel_left]

/-- Powers multiply the shift. -/
private theorem Shifts.pow {c : Fr n} {t : ℤ} (hc : Shifts X c t) (m : ℕ) :
    Shifts X (c ^ m) (m * t) := by
  induction m with
  | zero => exact ⟨0, fun j _ => ⟨j, by simp, by simp⟩⟩
  | succ m ih =>
    rw [pow_succ]
    have := ih.mul hc
    have e : (m : ℤ) * t + t = ((m + 1 : ℕ) : ℤ) * t := by push_cast; ring
    rwa [e] at this

/-- Integer powers multiply the shift. -/
private theorem Shifts.zpow {c : Fr n} {t : ℤ} (hc : Shifts X c t) (q : ℤ) :
    Shifts X (c ^ q) (q * t) := by
  obtain ⟨m, rfl | rfl⟩ := q.eq_nat_or_neg
  · rw [zpow_natCast]; exact hc.pow m
  · rw [zpow_neg, zpow_natCast, neg_mul]; exact (hc.pow m).inv

/-- Only the trivial element shifts the germ by zero places. -/
theorem Shifts.eq_one {c : Fr n} (hc : Shifts X c 0) : c = 1 := by
  obtain ⟨J, hJ⟩ := hc
  obtain ⟨i, hi, e⟩ := hJ J le_rfl
  have : i = J := by omega
  subst this
  exact mul_eq_right.mp e

/-- Powers of elements that preserve the germ preserve it. -/
private theorem StG.pow {c : Fr n} (h : StG L c) (m : ℕ) : StG L (c ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact ⟨fun P hP => by simpa using hP, fun P hP => by simpa using hP⟩
  | succ m ih => rw [pow_succ]; exact ih.mul h

/-- Integer powers of elements that preserve the germ preserve it. -/
private theorem StG.zpow {c : Fr n} (h : StG L c) (q : ℤ) : StG L (c ^ q) := by
  obtain ⟨m, rfl | rfl⟩ := q.eq_nat_or_neg
  · rw [zpow_natCast]; exact h.pow m
  · rw [zpow_neg, zpow_natCast]; exact (h.pow m).inv

/-- If the germ stabilizer is nontrivial, any increasing automorphism preserving the cut fixes a
nontrivial element of the stabilizer. -/
theorem StG.exists_fixed (h : Germ L X) {f : Fr n ≃* Fr n} (hf : StrictMono f) (hk : Keeps L f)
    {c : Fr n} (hc : StG L c) (hc1 : c ≠ 1) : ∃ c₀, c₀ ≠ 1 ∧ StG L c₀ ∧ f c₀ = c₀ := by
  classical
  have hex : ∃ N : ℕ, ∃ (c : Fr n) (t : ℤ), StG L c ∧ c ≠ 1 ∧ Shifts X c t ∧ t.natAbs = N := by
    obtain ⟨t, ht⟩ := hc.shifts h
    exact ⟨_, c, t, hc, hc1, ht, rfl⟩
  obtain ⟨c₀, t₀, h₁, h₂, h₃, h₄⟩ := Nat.find_spec hex
  have ht₀ : t₀ ≠ 0 := by rintro rfl; exact h₂ h₃.eq_one
  -- every stabilizing element is a power of `c₀`
  have key : ∀ d : Fr n, StG L d → ∃ q : ℤ, d = c₀ ^ q := by
    intro d hd
    obtain ⟨t, ht⟩ := hd.shifts h
    refine ⟨t / t₀, ?_⟩
    have hs := ht.mul (h₃.zpow (-(t / t₀)))
    have e : t + -(t / t₀) * t₀ = t % t₀ := by
      have := Int.emod_add_mul_ediv t t₀
      linarith [mul_comm t₀ (t / t₀)]
    rw [e] at hs
    by_contra hne
    have hne' : d * c₀ ^ (-(t / t₀)) ≠ 1 := by
      intro e'
      apply hne
      rw [zpow_neg, mul_inv_eq_one] at e'
      exact e'
    have hmin := Nat.find_min' hex ⟨_, _, hd.mul (h₁.zpow _), hne', hs, rfl⟩
    have h₅ := Int.emod_nonneg t ht₀
    have h₆ := Int.emod_lt_abs t ht₀
    rw [Int.abs_eq_natAbs] at h₆
    rw [← h₄] at hmin
    omega
  obtain ⟨q, hq⟩ := key _ (h₁.image hf hk)
  obtain ⟨q', hq'⟩ := key _ (h₁.image (strictMono_symm hf) hk.symm)
  refine ⟨c₀, h₂, h₁, ?_⟩
  have e : c₀ ^ (q * q') = c₀ ^ (1 : ℤ) := by
    rw [zpow_mul, ← hq, ← map_zpow, ← hq', MulEquiv.apply_symm_apply, zpow_one]
  have e' := IsMulTorsionFree.zpow_right_injective h₂ e
  rcases Int.eq_one_or_neg_one_of_mul_eq_one e' with rfl | rfl
  · rw [hq, zpow_one]
  · refine fixed_of_pow hf (k := 2) (by omega) ?_
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hq, map_zpow, hq]
    simp

private theorem bk_snoc {n : ℕ} (β : ℕ) (l : List (Ltr n)) (c : Ltr n) :
    bk β (l ++ [c]) = cd (bar c) := by
  induction l generalizing β with
  | nil => rfl
  | cons d l ih => exact ih _

/-- For germ prefixes `X i, X j` ending in the same letter with cones disjoint from `L`, left
translation by `X j * (X i)⁻¹` pulls back properties holding just above the cut. -/
private theorem Germ.transfer (h : Germ L X) {i j : ℕ} {a b : List (Ltr n)} {c : Ltr n}
    (hi : X i = a ++ [c]) (hj : X j = b ++ [c]) (hdi : ∀ s, pre (X i) s → s ∉ L)
    (hdj : ∀ s, pre (X j) s → s ∉ L) (P : Fr n → Prop) (hP : Ev L P) :
    Ev L fun s => P (FreeGroup.mk (X j) * (FreeGroup.mk (X i))⁻¹ * s) := by
  -- the word of the image of an element of the first cone
  have key : ∀ (k l : ℕ) (a b : List (Ltr n)), X k = a ++ [c] → X l = b ++ [c] →
      ∀ (s : Fr n) (t : List (Ltr n)), s.toWord = X k ++ t →
        (FreeGroup.mk (X l) * (FreeGroup.mk (X k))⁻¹ * s).toWord = X l ++ t := by
    intro k l a b hk hl s t hs
    have e : s = FreeGroup.mk (X k) * FreeGroup.mk t := by
      rw [← mk_toWord (x := s), hs, ← FreeGroup.mul_mk]
    rw [e, mul_assoc, inv_mul_cancel_left, FreeGroup.mul_mk]
    apply toWord_mk_red
    rw [hl]
    apply IsReduced.append_overlap _ _ (by simp)
    · rw [← hl]; exact h.red l
    · have : IsReduced (a ++ [c] ++ t) := by rw [← hk, ← hs]; exact isReduced_toWord
      exact this.infix ⟨a, [], by simp⟩
  obtain ⟨r₀, hr₀, h₀⟩ := hP
  obtain ⟨r₁, hr₁, h₁⟩ := (h j).2
  obtain ⟨r₂, hr₂, h₂⟩ := (h i).2
  set r := min r₀ r₁ with hr
  have hrL : r ∉ L := by rcases min_choice r₀ r₁ with e | e <;> rw [hr, e] <;> assumption
  obtain ⟨t, ht⟩ := h₁ r hrL (min_le_right _ _)
  set s := FreeGroup.mk (X i) * (FreeGroup.mk (X j))⁻¹ * r with hs
  have hs' := key j i b a hj hi r t ht.symm
  rw [← hs] at hs'
  have hsL : s ∉ L := hdi s ⟨t, hs'.symm⟩
  refine ⟨min s r₂, by rcases min_choice s r₂ with e | e <;> rw [e] <;> assumption, ?_⟩
  intro x hx hle
  obtain ⟨y, hy⟩ := h₂ x hx (hle.trans (min_le_right _ _))
  have hx' := key i j a b hi hj x y hy.symm
  refine h₀ _ (hdj _ ⟨y, hx'.symm⟩) (le_trans ?_ (min_le_left r₀ r₁))
  rw [← hr]
  have hxs := hle.trans (min_le_left _ _)
  by_contra hlt
  apply not_lt.mpr hxs
  rw [not_le, lt_def, ← ht, hx', key_append_lt, hj, bk_snoc] at hlt
  rw [lt_def, hs', ← hy, key_append_lt, hi, bk_snoc]
  exact hlt

/-- If an increasing automorphism preserves a cut and fixes nothing essential, every cone of its
germ meets the cut from below. -/
theorem Germ.two_sided (hL : Cut L) (h : Germ L X) {f : Fr n ≃* Fr n} (hf : StrictMono f)
    (hk : Keeps L f) (hfix : ∀ a, f a = a → ¬ Ess a) (j : ℕ) : ∃ a, a ∈ L ∧ pre (X j) a := by
  by_contra hn
  push Not at hn
  have hdis : ∀ i, j ≤ i → ∀ s, pre (X i) s → s ∉ L :=
    fun i hi s hs hsL => hn s hsL ((h.prefix hi).trans hs)
  have hlast : ∀ i, ∃ (a : List (Ltr n)) (c : Ltr n), X (i + 1) = a ++ [c] := by
    intro i
    have : X (i + 1) ≠ [] := by
      intro e; have := (h (i + 1)).1; rw [e] at this; simp at this
    exact ⟨_, _, (List.dropLast_append_getLast this).symm⟩
  choose a c hac using hlast
  obtain ⟨i, i', hne, hcc⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => c (j + i))
  have h₁ := hac (j + i)
  have h₂ := hac (j + i')
  rw [show c (j + i') = c (j + i) from hcc.symm] at h₂
  set e := FreeGroup.mk (X (j + i' + 1)) * (FreeGroup.mk (X (j + i + 1)))⁻¹ with he
  have hst : StG L e := by
    constructor
    · intro P hP
      exact h.transfer h₁ h₂ (hdis _ (by omega)) (hdis _ (by omega)) P hP
    · intro P hP
      have := h.transfer h₂ h₁ (hdis _ (by omega)) (hdis _ (by omega)) P hP
      have e' : e⁻¹ = FreeGroup.mk (X (j + i + 1)) * (FreeGroup.mk (X (j + i' + 1)))⁻¹ := by
        rw [he]; group
      rwa [e']
  have he1 : e ≠ 1 := by
    intro h'
    rw [he, mul_inv_eq_one] at h'
    have := h.norm (j + i' + 1)
    rw [h', h.norm] at this
    omega
  obtain ⟨c₀, hc₀, hst₀, hfc⟩ := hst.exists_fixed h hf hk he1
  have := hfix _ hfc
  unfold Ess at this
  rw [not_not] at this
  obtain ⟨k, hk'⟩ := this
  change bd n ^ k = c₀ at hk'
  -- a nontrivial power of the boundary moves the germ, which is bounded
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

/-- An increasing automorphism preserving a cut and fixing nothing essential, with bounded
cancellation for it and its inverse, locally attracts both sides or repels both. -/
theorem sign_change (hL : Cut L) {f : Fr n ≃* Fr n} (hf : StrictMono f) (hk : Keeps L f)
    (hB : ∃ C, BC C f) (hB' : ∃ C, BC C f.symm) (hfix : ∀ a, f a = a → ¬ Ess a) :
    ((∃ l, l ∈ L ∧ ∀ a, a ∈ L → l ≤ a → a < f a) ∧ Ev L fun a => f a < a) ∨
    ((∃ l, l ∈ L ∧ ∀ a, a ∈ L → l ≤ a → f a < a) ∧ Ev L fun a => a < f a) := by
  obtain ⟨X, h⟩ := hL.exists_germ
  have below : ∀ {g : Fr n ≃* Fr n}, Attr X g → ∃ l, l ∈ L ∧ ∀ a, a ∈ L → l ≤ a → a < g a := by
    intro g hg
    obtain ⟨J, hJ⟩ := h.attr_below hL hg
    obtain ⟨l, hl, hl'⟩ := h.two_sided hL hf hk hfix J
    refine ⟨l, hl, fun a ha hla => hJ a ha ?_⟩
    obtain ⟨s, hs, hs'⟩ := (h J).2.exists
    exact pre_convex hl' hs' hla (hL.lt_of ha hs).le
  rcases h.dichotomy hL hf hk hB hB' hfix with hA | hA
  · exact Or.inl ⟨below hA, h.attr_above hL hA⟩
  · right
    constructor
    · obtain ⟨l, hl, hl'⟩ := below hA
      -- start higher so that `f` keeps the elements above `l`
      by_cases hfl : f l ≤ l
      · refine ⟨l, hl, fun a ha hla => ?_⟩
        by_contra hn
        have h₁ : l ≤ f a := hla.trans (not_lt.mp hn)
        have := hl' (f a) (by rwa [hk]) h₁
        rw [MulEquiv.symm_apply_apply] at this
        exact hn this
      · refine ⟨f l, by rwa [hk], fun a ha hla => ?_⟩
        have h₁ : l ≤ f.symm a := by
          by_contra hlt
          have := hf (not_le.mp hlt)
          rw [MulEquiv.apply_symm_apply] at this
          exact absurd hla (not_le.mpr this)
        have h₂ := hl' a ha ((not_le.mp hfl).le.trans hla)
        have := hf h₂
        rwa [MulEquiv.apply_symm_apply] at this
    · have h₁ := (h.attr_above hL hA).comp hf hk
      refine h₁.mono fun a ha => ?_
      rwa [MulEquiv.symm_apply_apply] at ha

end MathlibExt.GroupTheory.BraidRoots.Internal
