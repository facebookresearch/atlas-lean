/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.Boundary
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Set.Finite.Range

/-!
# Germs at a cut of the planar order

The elements just above a cut have longer and longer common prefixes, which form the germ of the
cut. Let an increasing automorphism preserve the cut and fix no essential element. If it and its
inverse have bounded cancellation, one of the two attracts along the germ (`Germ.dichotomy`). The
study of a surface automorphism through its action at infinity goes back to J. Nielsen.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroup hiding map_one map_mul map_inv
open FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted (exists_norm_le_mul_norm)

/-- A lower set whose complement has no least element, with an essential element in the set and
another in its complement. -/
structure Cut {n : ℕ} (L : Set (Fr n)) : Prop where
  /-- Every element below a member of `L` belongs to `L`. -/
  lower : ∀ a b, a ≤ b → b ∈ L → a ∈ L
  /-- Every element outside `L` has a smaller element outside `L`. -/
  nomin : ∀ r, r ∉ L → ∃ s, s ∉ L ∧ s < r
  /-- An essential element belongs to `L`. -/
  low : ∃ l, l ∈ L ∧ Ess l
  /-- An essential element lies outside `L`. -/
  high : ∃ g, g ∉ L ∧ Ess g

/-- A property holds just above the cut. -/
def Ev {n : ℕ} (L : Set (Fr n)) (P : Fr n → Prop) : Prop := ∃ r, r ∉ L ∧ ∀ s, s ∉ L → s ≤ r → P s

/-- A weaker property also holds just above the cut. -/
theorem Ev.mono {n : ℕ} {L : Set (Fr n)} {P Q : Fr n → Prop} (h : Ev L P) (hPQ : ∀ a, P a → Q a) :
    Ev L Q := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, hr, fun s hs hle => hPQ _ (h s hs hle)⟩

private theorem Ev.and {n : ℕ} {L : Set (Fr n)} {P Q : Fr n → Prop} (h : Ev L P) (h' : Ev L Q) :
    Ev L (fun a => P a ∧ Q a) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨r', hr', h'⟩ := h'
  rcases le_total r r' with hle | hle
  · exact ⟨r, hr, fun s hs hs' => ⟨h s hs hs', h' s hs (hs'.trans hle)⟩⟩
  · exact ⟨r', hr', fun s hs hs' => ⟨h s hs (hs'.trans hle), h' s hs hs'⟩⟩

/-- A property that holds just above the cut holds somewhere above it. -/
theorem Ev.exists {n : ℕ} {L : Set (Fr n)} {P : Fr n → Prop} (h : Ev L P) : ∃ s, s ∉ L ∧ P s := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, hr, h r hr le_rfl⟩

private theorem Cut.ev_lt {n : ℕ} {L : Set (Fr n)} (hL : Cut L) {r : Fr n} (hr : r ∉ L) :
    Ev L (fun a => a < r) := by
  obtain ⟨s, hs, hlt⟩ := hL.nomin r hr
  exact ⟨s, hs, fun a _ ha => lt_of_le_of_lt ha hlt⟩

/-- Elements of the cut lie below elements outside it. -/
theorem Cut.lt_of {n : ℕ} {L : Set (Fr n)} (hL : Cut L) {l r : Fr n} (hl : l ∈ L) (hr : r ∉ L) :
    l < r := by
  by_contra h
  exact hr (hL.lower _ _ (not_lt.mp h) hl)

private theorem rank_mono {n : ℕ} {v : List (Ltr n)} {s t : Fr n} {a b : List (Ltr n)}
    (hs : s.toWord = v ++ a) (ht : t.toWord = v ++ b) (h : s ≤ t) :
    rk n (bk 0 v) (hd a) ≤ rk n (bk 0 v) (hd b) := by
  have h₁ : ¬ key 0 t.toWord < key 0 s.toWord := not_lt.mpr h
  rw [hs, ht, key_append_lt] at h₁
  obtain ⟨a', ha⟩ := key_head (bk 0 v) a
  obtain ⟨b', hb⟩ := key_head (bk 0 v) b
  rw [ha, hb, List.cons_lt_cons_iff] at h₁
  by_contra h₂
  exact h₁ (Or.inl (not_le.mp h₂))

/-- The common prefix of the elements just above a cut can be extended by one letter. -/
private theorem Cut.step {n : ℕ} {L : Set (Fr n)} (hL : Cut L) {v : List (Ltr n)}
    (hv : Ev L (pre v)) :
    ∃ c, Ev L (pre (v ++ [c])) := by
  classical
  obtain ⟨r, hr, h⟩ := hv
  have hex : ∃ k, ∃ s a, s ∉ L ∧ s ≤ r ∧ s.toWord = v ++ a ∧ rk n (bk 0 v) (hd a) = k := by
    obtain ⟨a, ha⟩ := h r hr le_rfl
    exact ⟨_, r, a, hr, le_rfl, ha.symm, rfl⟩
  obtain ⟨s, a, hs, hsr, hsa, hk⟩ := Nat.find_spec hex
  have key : ∀ t, t ∉ L → t ≤ s → ∃ b, t.toWord = v ++ b ∧ hd b = hd a := by
    intro t ht hts
    obtain ⟨b, hb⟩ := h t ht (hts.trans hsr)
    refine ⟨b, hb.symm, ?_⟩
    have h₁ := rank_mono hb.symm hsa hts
    have h₂ := Nat.find_min' hex ⟨t, b, ht, hts.trans hsr, hb.symm, rfl⟩
    have h₃ : rk n (bk 0 v) (hd b) = rk n (bk 0 v) (hd a) := by omega
    exact rk_inj (bk_lt (by omega) v) (hd_lt _) (hd_lt _) h₃
  cases a with
  | nil =>
    exfalso
    obtain ⟨t, ht, hts⟩ := hL.nomin s hs
    obtain ⟨b, hb, hb'⟩ := key t ht hts.le
    cases b with
    | nil => exact hts.ne (toWord_injective (hb.trans hsa.symm))
    | cons c b => have := cd_pos c; simp only [hd] at hb'; omega
  | cons c a =>
    refine ⟨c, s, hs, ?_⟩
    intro t ht hts
    obtain ⟨b, hb, hb'⟩ := key t ht hts
    cases b with
    | nil => have := cd_pos c; simp only [hd] at hb'; omega
    | cons d b =>
      have : d = c := cd_inj hb'
      subst this
      exact ⟨b, by rw [hb]; simp⟩

/-- The germ of a cut: the words that begin all elements just above it. -/
def Germ {n : ℕ} (L : Set (Fr n)) (X : ℕ → List (Ltr n)) : Prop :=
  ∀ j, (X j).length = j ∧ Ev L (pre (X j))

/-- Every cut has a germ. -/
theorem Cut.exists_germ {n : ℕ} {L : Set (Fr n)} (hL : Cut L) : ∃ X, Germ L X := by
  have : ∀ j, ∃ v : List (Ltr n), v.length = j ∧ Ev L (pre v) := by
    intro j
    induction j with
    | zero =>
      obtain ⟨g, hg, _⟩ := hL.high
      exact ⟨[], rfl, g, hg, fun s _ _ => List.nil_prefix⟩
    | succ j ih =>
      obtain ⟨v, hv, h⟩ := ih
      obtain ⟨c, hc⟩ := hL.step h
      exact ⟨v ++ [c], by simp [hv], hc⟩
  choose X hX using this
  exact ⟨X, hX⟩

variable {n : ℕ} {L : Set (Fr n)} {X : ℕ → List (Ltr n)}

/-- The words of a germ are reduced. -/
theorem Germ.red (h : Germ L X) (j : ℕ) : IsReduced (X j) := by
  obtain ⟨s, _, t, ht⟩ := (h j).2.exists
  exact (ht ▸ isReduced_toWord : IsReduced (X j ++ t)).infix ⟨[], t, by simp⟩

/-- The words of a germ are the reduced words of their elements. -/
theorem Germ.word (h : Germ L X) (j : ℕ) : (FreeGroup.mk (X j)).toWord = X j :=
  toWord_mk_red (h.red j)

/-- A common prefix of the elements just above the cut belongs to the germ. -/
theorem Germ.eq_of_ev (h : Germ L X) {v : List (Ltr n)} (hv : Ev L (pre v)) : v = X v.length := by
  obtain ⟨s, _, h₁, h₂⟩ := (hv.and (h v.length).2).exists
  have := List.prefix_of_prefix_length_le h₁ h₂ (by rw [(h _).1])
  exact this.eq_of_length (h _).1.symm

/-- The words of a germ extend each other. -/
theorem Germ.prefix (h : Germ L X) {i j : ℕ} (hij : i ≤ j) : X i <+: X j := by
  obtain ⟨s, _, h₁, h₂⟩ := ((h i).2.and (h j).2).exists
  exact List.prefix_of_prefix_length_le h₁ h₂ (by rw [(h _).1, (h _).1]; exact hij)

/-- The `j`-th element of a germ has length `j`. -/
theorem Germ.norm (h : Germ L X) (j : ℕ) : (FreeGroup.mk (X j)).norm = j := by
  rw [norm_def', h.word, (h j).1]

/-- The map `f` preserves the cut. -/
def Keeps (L : Set (Fr n)) (f : Fr n ≃* Fr n) : Prop := ∀ a, f a ∈ L ↔ a ∈ L

/-- The inverse of a map that preserves the cut preserves it. -/
theorem Keeps.symm {f : Fr n ≃* Fr n} (h : Keeps L f) : Keeps L f.symm := by
  intro a; rw [← h, MulEquiv.apply_symm_apply]

/-- An increasing automorphism preserving the cut pulls back properties holding just above it. -/
theorem Ev.comp {f : Fr n ≃* Fr n} (hf : StrictMono f) (hk : Keeps L f) {P : Fr n → Prop}
    (h : Ev L P) :
    Ev L (fun a => P (f a)) := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨f.symm r, by rwa [← hk, MulEquiv.apply_symm_apply], fun s hs hle => ?_⟩
  refine h _ (by rwa [hk]) ?_
  rcases lt_or_eq_of_le hle with h' | rfl
  · have := hf h'; rw [MulEquiv.apply_symm_apply] at this; exact this.le
  · rw [MulEquiv.apply_symm_apply]

/-- If an increasing automorphism preserves the cut and has cancellation bound `C`, removing the
last `C` letters of the image of any germ prefix gives a germ prefix. -/
private theorem Germ.image (h : Germ L X) {f : Fr n ≃* Fr n} (hf : StrictMono f)
    (hk : Keeps L f) {C : ℕ}
    (hC : BC C f) (j : ℕ) :
    (f (FreeGroup.mk (X j))).toWord.take ((f (FreeGroup.mk (X j))).norm - C) =
      X ((f (FreeGroup.mk (X j))).norm - C) := by
  have h₁ : Ev L (fun a => pre ((f (FreeGroup.mk (X j))).toWord.take
      ((f (FreeGroup.mk (X j))).norm - C)) (f a)) :=
    (h j).2.mono fun a ha => hC.pre (by rwa [h.word])
  have h₂ := h₁.comp (strictMono_symm hf) hk.symm
  simp only [MulEquiv.apply_symm_apply] at h₂
  have := h.eq_of_ev h₂
  rwa [List.length_take, ← norm_def', min_eq_left (Nat.sub_le _ _)] at this

/-- Elements between two essential elements are essential. -/
theorem between_ess {l a g : Fr n} (hl : Ess l) (hg : Ess g) (h₁ : l < a) (h₂ : a < g) : Ess a := by
  rintro ⟨k, rfl⟩
  rcases lt_or_ge k 0 with hk | hk
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) - 1 := ⟨(-k - 1).toNat, by omega⟩
    exact absurd (lt_bd_pow hg m) (not_lt.mpr h₂.le)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
    exact absurd (bd_pow_lt hl m) (not_lt.mpr h₁.le)

private theorem not_pre_of_norm {v : List (Ltr n)} {a : Fr n} (h : a.norm < v.length) :
    ¬ pre v a := by
  intro h'
  have := h'.length_le
  rw [← norm_def'] at this
  omega

/-- If `L` is a cut and `X` is its germ, the elements represented by `X j` eventually lie strictly
between two fixed essential elements. -/
private theorem Germ.bounded (hL : Cut L) (h : Germ L X) : ∃ l g J, Ess l ∧ Ess g ∧ ∀ j, J ≤ j →
    l < FreeGroup.mk (X j) ∧ FreeGroup.mk (X j) < g := by
  obtain ⟨l, hl, hl'⟩ := hL.low
  obtain ⟨g, hg, hg'⟩ := hL.high
  refine ⟨l, g, max l.norm g.norm + 1, hl', hg', ?_⟩
  intro j hj
  obtain ⟨s, hs, h₁, h₂⟩ := ((h j).2.and (hL.ev_lt hg)).exists
  have hu : pre (X j) (FreeGroup.mk (X j)) := by rw [pre, h.word]
  have nl : ¬ pre (X j) l := not_pre_of_norm (by rw [(h j).1]; omega)
  have ng : ¬ pre (X j) g := not_pre_of_norm (by rw [(h j).1]; omega)
  exact ⟨(pre_side' h₁ hu nl).mp (hL.lt_of hl hs), (pre_side h₁ hu ng).mp h₂⟩

private theorem finite_ball (n B : ℕ) : {x : Fr n | x.norm ≤ B}.Finite := by
  have : {x : Fr n | x.norm ≤ B} ⊆ FreeGroup.mk '' {l : List (Ltr n) | l.length ≤ B} := by
    intro x hx
    exact ⟨x.toWord, hx, mk_toWord⟩
  exact ((List.finite_length_le _ B).image _).subset this

/-- If `L` is a cut and `X` is its germ, no element has infinitely many `X j` among its left
translates by integer powers of the boundary product. -/
theorem Germ.no_translates (hL : Cut L) (h : Germ L X) {I : Set ℕ} (hI : I.Infinite) (a : Fr n) :
    ¬ ∀ j ∈ I, ∃ k : ℤ, FreeGroup.mk (X j) = bd n ^ k * a := by
  intro H
  obtain ⟨l, g, J, hl, hg, hb⟩ := h.bounded hL
  have hI' : (I \ Set.Iio J).Infinite := hI.sdiff (Set.finite_Iio J)
  obtain ⟨j₀, hj₀, hj₀'⟩ := hI'.nonempty
  have ha : Ess a := by
    obtain ⟨k, hk⟩ := H j₀ hj₀
    have := hb j₀ (by simpa using hj₀')
    rw [← ess_mul k, ← hk]
    exact between_ess hl hg this.1 this.2
  choose! κ hκ using H
  have hinj : Set.InjOn κ (I \ Set.Iio J) := by
    intro i hi j hj hij
    have : FreeGroup.mk (X i) = FreeGroup.mk (X j) := by rw [hκ i hi.1, hκ j hj.1, hij]
    rw [← h.norm i, this, h.norm]
  refine (hI'.image hinj) ((finite_translates ha hl hg).subset ?_)
  rintro _ ⟨j, hj, rfl⟩
  have := hb j (by simpa using hj.2)
  rwa [hκ j hj.1] at this

/-- If an increasing automorphism preserves the cut, has bounded cancellation and fixes no
essential element, the absolute length change of germ prefixes tends to infinity. -/
private theorem Germ.drift (hL : Cut L) (h : Germ L X) {f : Fr n ≃* Fr n} (hf : StrictMono f)
    (hk : Keeps L f)
    {C : ℕ} (hC : BC C f) (hfix : ∀ a, f a = a → ¬ Ess a) (K : ℕ) : ∃ J, ∀ j, J ≤ j →
      j + K ≤ (f (FreeGroup.mk (X j))).norm ∨ (f (FreeGroup.mk (X j))).norm + K ≤ j := by
  by_contra hn
  push Not at hn
  let I : Set ℕ :=
    {j | (f (FreeGroup.mk (X j))).norm < j + K ∧ j < (f (FreeGroup.mk (X j))).norm + K}
  have hI : I.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨j, hj, h₁, h₂⟩ := hn (a + 1)
    exact ⟨j, ⟨h₁, h₂⟩, by omega⟩
  have hB : ∀ j ∈ I, ((FreeGroup.mk (X j))⁻¹ * f (FreeGroup.mk (X j))).norm ≤ K + 2 * C := by
    rintro j ⟨h₁, h₂⟩
    set i := (f (FreeGroup.mk (X j))).norm - C with hi
    have e₁ := h.image hf hk hC j
    rw [← hi] at e₁
    set e := FreeGroup.mk ((f (FreeGroup.mk (X j))).toWord.drop i) with he
    have e₂ : f (FreeGroup.mk (X j)) = FreeGroup.mk (X i) * e := by
      rw [he, FreeGroup.mul_mk, ← e₁, List.take_append_drop, mk_toWord]
    have e₃ : e.norm ≤ C := by
      refine norm_mk_le.trans ?_
      rw [List.length_drop, ← norm_def']; omega
    rw [e₂, ← mul_assoc]
    refine (norm_mul_le _ _).trans ?_
    suffices ((FreeGroup.mk (X j))⁻¹ * FreeGroup.mk (X i)).norm ≤ K + C by omega
    rcases le_total i j with hij | hij
    · obtain ⟨t, ht⟩ := h.prefix hij
      have hl : t.length = j - i := by
        have := congrArg List.length ht
        rw [List.length_append, (h i).1, (h j).1] at this; omega
      rw [← ht, ← FreeGroup.mul_mk, mul_inv_rev, inv_mul_cancel_right, norm_inv_eq]
      refine norm_mk_le.trans ?_
      omega
    · obtain ⟨t, ht⟩ := h.prefix hij
      have hl : t.length = i - j := by
        have := congrArg List.length ht
        rw [List.length_append, (h i).1, (h j).1] at this; omega
      rw [← ht, ← FreeGroup.mul_mk, inv_mul_cancel_left]
      refine norm_mk_le.trans ?_
      omega
  have : Infinite I := hI.to_subtype
  have : Finite {x : Fr n | x.norm ≤ K + 2 * C} := (finite_ball n _).to_subtype
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber
    (fun j : I => (⟨_, hB j j.2⟩ : {x : Fr n | x.norm ≤ K + 2 * C}))
  let I' : Set ℕ := {j | j ∈ I ∧ (FreeGroup.mk (X j))⁻¹ * f (FreeGroup.mk (X j)) = y.1}
  have hI' : I'.Infinite := by
    have : Set.Infinite (Subtype.val '' ((fun j : I => (⟨_, hB j j.2⟩ :
        {x : Fr n | x.norm ≤ K + 2 * C})) ⁻¹' {y})) :=
      Set.Infinite.image Subtype.val_injective.injOn (Set.infinite_coe_iff.mp hy)
    refine this.mono ?_
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j.2, congrArg Subtype.val hj⟩
  obtain ⟨j₀, hj₀⟩ := hI'.nonempty
  refine h.no_translates hL hI' (FreeGroup.mk (X j₀)) ?_
  intro j hj
  have hf' : f (FreeGroup.mk (X j) * (FreeGroup.mk (X j₀))⁻¹) =
      FreeGroup.mk (X j) * (FreeGroup.mk (X j₀))⁻¹ := by
    have e₁ : f (FreeGroup.mk (X j)) = FreeGroup.mk (X j) * y.1 := by
      rw [← hj.2, mul_inv_cancel_left]
    have e₂ : f (FreeGroup.mk (X j₀)) = FreeGroup.mk (X j₀) * y.1 := by
      rw [← hj₀.2, mul_inv_cancel_left]
    rw [map_mul, map_inv, e₁, e₂]; group
  have := hfix _ hf'
  unfold Ess at this
  rw [not_not] at this
  obtain ⟨k, hk'⟩ := this
  refine ⟨k, ?_⟩
  change bd n ^ k = _ at hk'
  rw [hk']; group

/-- The map `f` sends each cone along the germ into the next one, from some place on. -/
def Attr (X : ℕ → List (Ltr n)) (f : Fr n ≃* Fr n) : Prop :=
  ∃ J, ∀ j, J ≤ j → ∀ r, pre (X j) r → pre (X (j + 1)) (f r)

/-- If an increasing automorphism preserves a cut and fixes nothing essential, and both it and its
inverse have bounded cancellation, one attracts along the germ of that cut. -/
theorem Germ.dichotomy (hL : Cut L) (h : Germ L X) {f : Fr n ≃* Fr n} (hf : StrictMono f)
    (hk : Keeps L f) (hB : ∃ C, BC C f) (hB' : ∃ C, BC C f.symm)
    (hfix : ∀ a, f a = a → ¬ Ess a) : Attr X f ∨ Attr X f.symm := by
  obtain ⟨C, hC⟩ := hB
  obtain ⟨C', hC'⟩ := hB'
  -- it is enough that the germ is moved forward
  have fwd : ∀ {g : Fr n ≃* Fr n} {D : ℕ}, StrictMono g → Keeps L g → BC D g → ∀ J,
      (∀ j, J ≤ j → j + (D + 1) ≤ (g (FreeGroup.mk (X j))).norm) → Attr X g := by
    intro g D hg hkg hD J hJ
    refine ⟨J, fun j hj r hr => ?_⟩
    have h₁ := hD.pre (u := FreeGroup.mk (X j)) (r := r) (by rwa [h.word])
    rw [h.image hg hkg hD j] at h₁
    exact (h.prefix (by have := hJ j hj; omega)).trans h₁
  obtain ⟨M, hM⟩ := exists_norm_le_mul_norm f
  obtain ⟨M', hM'⟩ := exists_norm_le_mul_norm f.symm
  have hfix' : ∀ a, f.symm a = a → ¬ Ess a := fun a ha => hfix a (by
    conv_lhs => rw [← ha]
    exact MulEquiv.apply_symm_apply _ _)
  set K := M + M' + M' * C + C + C' + 2 with hKdef
  obtain ⟨J, hJ⟩ := h.drift hL hf hk hC hfix K
  obtain ⟨J', hJ'⟩ := h.drift hL (strictMono_symm hf) hk.symm hC' hfix' K
  -- consecutive members of the germ have close images
  have hstep : ∀ j, (f (FreeGroup.mk (X j))).norm ≤ (f (FreeGroup.mk (X (j + 1)))).norm + M := by
    intro j
    obtain ⟨t, ht⟩ := h.prefix (Nat.le_succ j)
    have hl : t.length = 1 := by
      have := congrArg List.length ht
      rw [List.length_append, (h j).1, (h (j + 1)).1] at this; omega
    have e : f (FreeGroup.mk (X j)) = f (FreeGroup.mk (X (j + 1))) * (f (FreeGroup.mk t))⁻¹ := by
      rw [← ht, ← FreeGroup.mul_mk, map_mul, mul_inv_cancel_right]
    rw [e]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_inv_eq]
    have h₁ := hM (FreeGroup.mk t)
    have h₂ : (FreeGroup.mk t : Fr n).norm ≤ 1 := by rw [← hl]; exact norm_mk_le
    have h₃ : M * (FreeGroup.mk t : Fr n).norm ≤ M * 1 := Nat.mul_le_mul_left _ h₂
    omega
  by_cases hcase : ∃ j, J ≤ j ∧ j + K ≤ (f (FreeGroup.mk (X j))).norm
  · left
    obtain ⟨j₀, hj₀, hfw⟩ := hcase
    refine fwd hf hk hC j₀ ?_
    intro j hj
    have : j + K ≤ (f (FreeGroup.mk (X j))).norm := by
      induction j, hj using Nat.le_induction with
      | base => exact hfw
      | succ j hj ih =>
        have h₁ := hstep j
        rcases hJ (j + 1) (by omega) with h₂ | h₂
        · exact h₂
        · omega
    omega
  · right
    push Not at hcase
    have hback : ∀ j, J ≤ j → (f (FreeGroup.mk (X j))).norm + K ≤ j := by
      intro j hj
      rcases hJ j hj with h₂ | h₂
      · have := hcase j hj; omega
      · exact h₂
    -- the inverse moves some member far forward, hence all later ones
    have hstep' : ∀ j, (f.symm (FreeGroup.mk (X j))).norm ≤
        (f.symm (FreeGroup.mk (X (j + 1)))).norm + M' := by
      intro j
      obtain ⟨t, ht⟩ := h.prefix (Nat.le_succ j)
      have hl : t.length = 1 := by
        have := congrArg List.length ht
        rw [List.length_append, (h j).1, (h (j + 1)).1] at this; omega
      have e : f.symm (FreeGroup.mk (X j)) =
          f.symm (FreeGroup.mk (X (j + 1))) * (f.symm (FreeGroup.mk t))⁻¹ := by
        rw [← ht, ← FreeGroup.mul_mk, map_mul, mul_inv_cancel_right]
      rw [e]
      refine (norm_mul_le _ _).trans ?_
      rw [norm_inv_eq]
      have h₁ := hM' (FreeGroup.mk t)
      have h₂ : (FreeGroup.mk t : Fr n).norm ≤ 1 := by rw [← hl]; exact norm_mk_le
      have h₃ : M' * (FreeGroup.mk t : Fr n).norm ≤ M' * 1 := Nat.mul_le_mul_left _ h₂
      omega
    -- some member is moved forward by the inverse
    have hex : ∃ i, J' ≤ i ∧ i + K ≤ (f.symm (FreeGroup.mk (X i))).norm := by
      set j := max J (M' * (J' + C) + 1) with hj
      set y := f (FreeGroup.mk (X j)) with hy
      have h₁ : j ≤ M' * y.norm := by
        have := hM' y
        rw [hy, MulEquiv.symm_apply_apply, h.norm] at this
        exact this
      have h₂ : J' + C ≤ y.norm := by
        by_contra hlt
        have : M' * y.norm ≤ M' * (J' + C) := Nat.mul_le_mul_left _ (by omega)
        omega
      have h₃ := hback j (by omega)
      have e₁ := h.image hf hk hC j
      rw [← hy] at e₁ h₃
      set i := y.norm - C with hi
      refine ⟨i, by omega, ?_⟩
      set e := FreeGroup.mk (y.toWord.drop i) with he
      have e₂ : y = FreeGroup.mk (X i) * e := by
        rw [he, FreeGroup.mul_mk, ← e₁, List.take_append_drop, mk_toWord]
      have e₃ : e.norm ≤ C := by
        refine norm_mk_le.trans ?_
        rw [List.length_drop, ← norm_def']; omega
      have e₄ : (FreeGroup.mk (X j) : Fr n) = f.symm (FreeGroup.mk (X i)) * f.symm e := by
        rw [← map_mul, ← e₂, hy, MulEquiv.symm_apply_apply]
      have h₄ : j ≤ (f.symm (FreeGroup.mk (X i))).norm + M' * C := by
        have h₅ := norm_mul_le (f.symm (FreeGroup.mk (X i))) (f.symm e)
        rw [← e₄, h.norm] at h₅
        have h₆ := hM' e
        have h₇ : M' * e.norm ≤ M' * C := Nat.mul_le_mul_left _ e₃
        omega
      rcases hJ' i (by omega) with h₅ | h₅
      · exact h₅
      · omega
    obtain ⟨i₀, hi₀, hfw⟩ := hex
    refine fwd (strictMono_symm hf) hk.symm hC' i₀ ?_
    intro i hi
    have : i + K ≤ (f.symm (FreeGroup.mk (X i))).norm := by
      induction i, hi using Nat.le_induction with
      | base => exact hfw
      | succ i hi ih =>
        have h₁ := hstep' i
        rcases hJ' (i + 1) (by omega) with h₂ | h₂
        · exact h₂
        · omega
    omega

/-- An attracting automorphism moves the elements just above the cut down. -/
theorem Germ.attr_above (hL : Cut L) (h : Germ L X) {f : Fr n ≃* Fr n} (hA : Attr X f) :
    Ev L (fun a => f a < a) := by
  obtain ⟨J, hJ⟩ := hA
  obtain ⟨r, hr, hr'⟩ := (h J).2
  refine ⟨r, hr, fun s hs hle => ?_⟩
  -- the last cone along the germ that contains `s`
  classical
  have hs₀ : pre (X J) s := hr' s hs hle
  have hex : ∃ j, ¬ pre (X j) s := ⟨s.norm + 1, not_pre_of_norm (by rw [(h _).1]; omega)⟩
  have hj := Nat.find_spec hex
  set j := Nat.find hex with hjdef
  have hJj : J < j := by
    by_contra hlt
    exact hj ((h.prefix (not_lt.mp hlt)).trans hs₀)
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hsi : pre (X i) s := by
    by_contra hn
    have := Nat.find_min' hex hn
    omega
  have h₁ := hJ i (by omega) s hsi
  rw [← hi] at h₁
  obtain ⟨t, ht, ht₁, ht₂⟩ := ((h j).2.and (hL.ev_lt hs)).exists
  exact (pre_side ht₁ h₁ hj).mp ht₂

/-- An attracting automorphism moves the elements below the cut and in a late cone up. -/
theorem Germ.attr_below (hL : Cut L) (h : Germ L X) {f : Fr n ≃* Fr n} (hA : Attr X f) :
    ∃ J, ∀ a, a ∈ L → pre (X J) a → a < f a := by
  obtain ⟨J, hJ⟩ := hA
  refine ⟨J, fun s hs hs₀ => ?_⟩
  classical
  have hex : ∃ j, ¬ pre (X j) s := ⟨s.norm + 1, not_pre_of_norm (by rw [(h _).1]; omega)⟩
  have hj := Nat.find_spec hex
  set j := Nat.find hex with hjdef
  have hJj : J < j := by
    by_contra hlt
    exact hj ((h.prefix (not_lt.mp hlt)).trans hs₀)
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hsi : pre (X i) s := by
    by_contra hn
    have := Nat.find_min' hex hn
    omega
  have h₁ := hJ i (by omega) s hsi
  rw [← hi] at h₁
  obtain ⟨t, ht, ht₁⟩ := (h j).2.exists
  exact (pre_side' ht₁ h₁ hj).mp (hL.lt_of hs ht)

end MathlibExt.GroupTheory.BraidRoots.Internal
