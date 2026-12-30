/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Finite.Lattice
public import MathlibExt.ModelTheory.Internal.RelativeComplement

/-! # Syllable values of specializations of reduced words over the coefficient group -/

@[expose] public section

namespace Palette.Internal
open Merz
variable {r : ℕ} {ι : Type}

/-- The syllable values of an element. -/
noncomputable def vals (x : F r) : Finset C := ((word x).map Sigma.snd).toFinset

private lemma size_eq_card (x : F r) : size x = (vals x).card := rfl

/-- Unless `Y = 1`, the first and last syllables of `Y` belong to different generators, and neither
their values nor the inverses of these lie in the palette `u`. -/
def Guarded (u : ι → C) (Y : F r) : Prop :=
  (∀ t ∈ (word Y).head?, t.2 ∉ Set.range u ∧ t.2⁻¹ ∉ Set.range u) ∧
    (∀ t ∈ (word Y).getLast?, t.2 ∉ Set.range u ∧ t.2⁻¹ ∉ Set.range u) ∧
      ∀ t ∈ (word Y).head?, ∀ t' ∈ (word Y).getLast?, t.1 ≠ t'.1

/-- Palette values together with the end values of `Y` and their inverses. -/
noncomputable def edgeVals [Finite ι] (u : ι → C) (Y : F r) : Finset C :=
  (Set.finite_range u).toFinset ∪ (((word Y).head?.toList ++ (word Y).getLast?.toList).map
    Sigma.snd).toFinset ∪ ((((word Y).head?.toList ++ (word Y).getLast?.toList).map
    Sigma.snd).toFinset.image Inv.inv)

/-- Products of at most three edge values. -/
noncomputable def joinVals [Finite ι] (u : ι → C) (Y : F r) : Finset C :=
  ((insert 1 (edgeVals u Y)) ×ˢ (insert 1 (edgeVals u Y)) ×ˢ (insert 1 (edgeVals u Y))).image
    fun q => q.1 * q.2.1 * q.2.2

/-- The exponent of a word in one indeterminate. -/
def expo (v : F 1) : ℤ := Multiplicative.toAdd (FreeGroup.lift (fun _ => Multiplicative.ofAdd 1) v)

private lemma word_pow_of_ends {Y : F r}
    (h : ∀ t ∈ (word Y).head?, ∀ t' ∈ (word Y).getLast?, t.1 ≠ t'.1) :
    ∀ n : ℕ, word (Y ^ n) = (List.replicate n (word Y)).flatten
  | 0 => by simp
  | n + 1 => by
    have ih := word_pow_of_ends h n
    have hv : Val (word Y ++ word (Y ^ n)) := by
      refine ⟨fun t ht => (List.mem_append.mp ht).elim ((val_word Y).1 _) ((val_word _).1 _), ?_⟩
      refine List.isChain_append.mpr ⟨(val_word Y).2, (val_word _).2, ?_⟩
      intro x hx y hy
      rw [ih] at hy
      cases n with
      | zero => simp at hy
      | succ n =>
        have hy' : y ∈ (word Y).head? := by
          rw [List.replicate_succ, List.flatten_cons] at hy
          rcases hw : word Y with _ | ⟨a, l⟩
          · rw [hw] at hx; simp at hx
          · rw [hw] at hy; simpa using hy
        exact fun e => h y hy' x hx e.symm
    have key : Y * Y ^ n = eval (word Y ++ word (Y ^ n)) := by
      rw [eval_append, eval_word, eval_word]
    rw [pow_succ', key, word_eval hv, ih, List.replicate_succ, List.flatten_cons]

/-- Joining two reduced words: concatenation, or one merged syllable. -/
private lemma word_mul_join (l k : Word r) (hl : Val l) (hk : Val k) (p q : Letter r)
    (l' k' : Word r)
    (hlp : l = l' ++ [p]) (hkq : k = q :: k') (h : p.1 = q.1 → p.2 * q.2 ≠ 1) :
    word (eval l * eval k) =
      if p.1 = q.1 then l' ++ ⟨p.1, p.2 * q.2⟩ :: k' else l ++ k := by
  subst hlp hkq
  split_ifs with he
  · obtain ⟨i, a⟩ := p
    obtain ⟨j, b⟩ := q
    obtain rfl : i = j := he
    have hab : a * b ≠ 1 := h rfl
    have hl' := val_left hl
    have hk' : Val k' := ⟨fun t ht => hk.1 _ (List.mem_cons_of_mem _ ht), hk.2.tail⟩
    have hv : Val (l' ++ ⟨i,a*b⟩ :: k') := by
      constructor
      · intro p' hp'
        simp only [List.mem_append, List.mem_cons] at hp'
        rcases hp' with h' | rfl | h'
        · exact hl'.1 _ h'
        · exact hab
        · exact hk'.1 _ h'
      · apply List.isChain_append.mpr
        refine ⟨hl'.2, List.isChain_cons.mpr ⟨(List.isChain_cons.mp hk.2).1, hk'.2⟩, ?_⟩
        intro t ht t' ht'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ht'
        subst t'
        exact (List.isChain_append.mp hl.2).2.2 _ ht ⟨i,a⟩ (by simp)
    have e : eval (l' ++ [⟨i,a⟩]) * eval (⟨i,b⟩ :: k') = eval (l' ++ ⟨i,a*b⟩ :: k') := by
      simp [eval, pr, atom, zpow_add, mul_assoc]
    rw [e, word_eval hv]
  · have hv : Val ((l' ++ [p]) ++ q :: k') := by
      constructor
      · intro t ht
        exact (List.mem_append.mp ht).elim (hl.1 _) (hk.1 _)
      · refine List.isChain_append.mpr ⟨hl.2, hk.2, ?_⟩
        simpa using he
    rw [← eval_append, word_eval hv]

lemma mem_range_of_covers {u : ι → C} {c : F r} (hc : Covers u c) :
    ∀ t ∈ word c, t.2 ∈ Set.range u := by
  obtain ⟨l, hl, rfl⟩ := hc
  intro t ht
  rw [word, syl_ev _ _ hl] at ht
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
  exact ⟨p.2, rfl⟩

private noncomputable def heads (Y : F r) : List (Letter r) :=
  (word Y).head?.toList ++ (word Y⁻¹).head?.toList

private lemma heads_guard [Finite ι] {u : ι → C} {Y : F r} (hY : Guarded u Y) :
    ∀ h ∈ heads Y, h.2 ∉ Set.range u ∧ h.2⁻¹ ∉ Set.range u ∧ h.2 ∈ edgeVals u Y := by
  intro h hh
  rcases List.mem_append.mp hh with h1 | h1
  · have hm : h ∈ (word Y).head? := by simpa using h1
    refine ⟨(hY.1 h hm).1, (hY.1 h hm).2, ?_⟩
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, by simp [Option.mem_toList.mpr hm], rfl⟩)
  · have hm : h ∈ (word Y⁻¹).head? := by simpa using h1
    rw [word_inv, rev, List.head?_map, List.head?_reverse] at hm
    obtain ⟨g, hg, rfl⟩ := Option.mem_map.mp hm
    refine ⟨by simpa [flip] using (hY.2.1 g hg).2, by simpa [flip] using (hY.2.1 g hg).1, ?_⟩
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g.2, ?_, by simp [flip]⟩)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, by simp [Option.mem_toList.mpr hg], rfl⟩)

private lemma range_sub_edge [Finite ι] {u : ι → C} {Y : F r} {x : C} (hx : x ∈ Set.range u) :
    x ∈ edgeVals u Y :=
  Finset.mem_union_left _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hx))

private lemma join_mem [Finite ι] {u : ι → C} {Y : F r} {x y z : C} (hx : x ∈ edgeVals u Y)
    (hy : y ∈ edgeVals u Y) (hz : z ∈ edgeVals u Y) : x * y * z ∈ joinVals u Y :=
  Finset.mem_image.mpr ⟨(x, y, z), by simp [hx, hy, hz], rfl⟩

private lemma join_mem₂ [Finite ι] {u : ι → C} {Y : F r} {x y : C} (hx : x ∈ edgeVals u Y)
    (hy : y ∈ edgeVals u Y) : x * y ∈ joinVals u Y :=
  Finset.mem_image.mpr ⟨(x, y, 1), by simp [hx, hy], by simp⟩

private lemma pow_ends {Z : F r} (h : ∀ t ∈ (word Z).head?, ∀ t' ∈ (word Z).getLast?, t.1 ≠ t'.1)
    {k : ℕ} (hk : 0 < k) : (∀ t ∈ word (Z ^ k), t ∈ word Z) ∧
      (word (Z ^ k)).head? = (word Z).head? ∧ (word (Z ^ k)).getLast? = (word Z).getLast? ∧
        (word Z).length ≤ (word (Z ^ k)).length := by
  rw [word_pow_of_ends h k]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨fun t ht => ?_, ?_, ?_, ?_⟩
  · obtain ⟨l, hl, htl⟩ := List.mem_flatten.mp ht
    rwa [List.eq_of_mem_replicate hl] at htl
  · rw [List.replicate_succ, List.flatten_cons]
    by_cases hw : word Z = []
    · simp [hw]
    · exact List.head?_append_of_ne_nil _ hw
  · rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    by_cases hw : word Z = []
    · simp [hw]
    · exact List.getLast?_append_of_ne_nil _ hw
  · rw [List.replicate_succ, List.flatten_cons, List.length_append]; omega

private lemma ne_nil_of_ne_one {Z : F r} (h : Z ≠ 1) : word Z ≠ [] := by
  intro e; apply h; rw [← eval_word Z, e]; rfl

private lemma pow_split {Z : F r} (hZ : Z ≠ 1)
    (h : ∀ t ∈ (word Z).head?, ∀ t' ∈ (word Z).getLast?, t.1 ≠ t'.1) {k : ℕ} (hk : 0 < k) :
    ∃ (l' : Word r) (f g : Letter r), word (Z ^ k) = l' ++ [f] ∧ l' ≠ [] ∧
      (word Z).getLast? = some f ∧ (word Z).head? = some g ∧ (word (Z ^ k)).head? = some g ∧
        ∀ t ∈ word (Z ^ k), t ∈ word Z := by
  obtain ⟨hmem, hhead, hlast, hlen⟩ := pow_ends h hk
  have hne := ne_nil_of_ne_one hZ
  obtain ⟨g, hg⟩ : ∃ g, (word Z).head? = some g := Option.isSome_iff_exists.mp
    (by cases hw : word Z with | nil => exact absurd hw hne | cons a l => simp)
  obtain ⟨f, hf⟩ : ∃ f, (word Z).getLast? = some f := Option.isSome_iff_exists.mp
    (by rw [List.getLast?_isSome]; exact hne)
  have hgf : g.1 ≠ f.1 := h g hg f hf
  have h2 : 2 ≤ (word Z).length := by
    rcases hw : word Z with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact absurd hw hne
    · rw [hw] at hg hf
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hg hf
      subst hg; subst hf; exact absurd rfl hgf
    · simp
  have hne' : word (Z ^ k) ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hgl : (word (Z ^ k)).getLast hne' = f := by
    have e := List.getLast?_eq_some_getLast hne'
    rw [hlast, hf] at e
    exact (Option.some.inj e).symm
  refine ⟨(word (Z ^ k)).dropLast, f, g, ?_, ?_, hf, hg, by rw [hhead, hg], hmem⟩
  · conv_lhs => rw [← List.dropLast_append_getLast hne']
    rw [hgl]
  · intro e
    have := congrArg List.length e
    rw [List.length_dropLast] at this
    simp only [List.length_nil] at this
    omega

/-- Exponent words commute. -/
private lemma C_comm (x y : C) : x * y = y * x := by
  rw [← ex_spec x, ← ex_spec y]; exact (Commute.zpow_zpow_self _ _ _).eq

private lemma lift_fin_one (Y : F r) (v : F 1) : FreeGroup.lift (fun _ => Y) v = Y ^ expo v := by
  induction v using FreeGroup.induction_on with
  | one => simp [expo]
  | of x => simp [expo]
  | inv_of x _ => simp [expo]
  | mul x y hx hy => rw [map_mul, hx, hy, ← zpow_add]; simp [expo]

private lemma expo_ne_zero {v : F 1} (hv : v ≠ 1) : expo v ≠ 0 := by
  intro e
  apply hv
  have h := lift_fin_one (FreeGroup.of (0 : Fin 1)) v
  rw [e, zpow_zero] at h
  rw [← h]
  have : (fun _ : Fin 1 => FreeGroup.of (0 : Fin 1)) = FreeGroup.of := by
    funext i; rw [Subsingleton.elim i 0]
  rw [this, FreeGroup.lift_of_eq_id]; rfl

private lemma power_props [Finite ι] {u : ι → C} {Y : F r} (hY : Guarded u Y) (hY1 : Y ≠ 1) {n : ℤ}
    (hn : n ≠ 0) : ∃ (l' : Word r) (f g : Letter r), word (Y ^ n) = l' ++ [f] ∧ l' ≠ [] ∧
      (∀ t ∈ word (Y ^ n), t ∈ word Y ∨ t ∈ word Y⁻¹) ∧ (word (Y ^ n)).head? = some g ∧
      g ∈ heads Y ∧ f.2⁻¹ ∉ Set.range u ∧ (∀ h ∈ heads Y, f.1 = h.1 → h.2 = f.2⁻¹) ∧
        f.2 ∈ edgeVals u Y := by
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · -- negative powers: copies of the inverse
    have hZ1 : Y⁻¹ ≠ 1 := inv_ne_one.mpr hY1
    have hends : ∀ t ∈ (word Y⁻¹).head?, ∀ t' ∈ (word Y⁻¹).getLast?, t.1 ≠ t'.1 := by
      intro t ht t' ht'
      rw [word_inv, rev, List.head?_map, List.head?_reverse] at ht
      rw [word_inv, rev, List.getLast?_map, List.getLast?_reverse] at ht'
      obtain ⟨s, hs, rfl⟩ := Option.mem_map.mp ht
      obtain ⟨s', hs', rfl⟩ := Option.mem_map.mp ht'
      exact fun e => hY.2.2 s' hs' s hs e.symm
    obtain ⟨l', f, g, he, hl', hf, hg, hg', hm⟩ := pow_split hZ1 hends (k := n.natAbs) (by omega)
    have hpow : Y ^ n = Y⁻¹ ^ n.natAbs := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, show -(n.natAbs : ℤ) = n by omega]
    rw [word_inv, rev, List.getLast?_map, List.getLast?_reverse] at hf
    obtain ⟨g₀, hg₀, rfl⟩ := Option.mem_map.mp hf
    refine ⟨l', flip g₀, g, by rw [hpow, he], hl', fun t ht => Or.inr (hm t (hpow ▸ ht)),
      by rw [hpow, hg'], ?_, ?_, ?_, ?_⟩
    · exact List.mem_append_right _ (by simp [hg])
    · simpa [flip] using (hY.1 g₀ hg₀).1
    · intro h hh e
      rcases List.mem_append.mp hh with h1 | h1
      · have hm' : h ∈ (word Y).head? := by simpa using h1
        rw [hg₀, Option.mem_def, Option.some.injEq] at hm'; subst hm'; simp [flip]
      · have hm' : h ∈ (word Y⁻¹).head? := by simpa using h1
        rw [word_inv, rev, List.head?_map, List.head?_reverse] at hm'
        obtain ⟨s, hs, rfl⟩ := Option.mem_map.mp hm'
        exact absurd e (fun e' => hY.2.2 g₀ hg₀ s hs (by simpa [flip] using e'))
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g₀.2, ?_, by simp [flip]⟩)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g₀, by
        simp only [List.mem_append, Option.mem_toList]; exact Or.inl hg₀, rfl⟩)
  · obtain ⟨l', f, g, he, hl', hf, hg, hg', hm⟩ := pow_split hY1 hY.2.2 (k := n.natAbs) (by omega)
    have hpow : Y ^ n = Y ^ n.natAbs := by
      rw [← zpow_natCast, show (n.natAbs : ℤ) = n by omega]
    refine ⟨l', f, g, by rw [hpow, he], hl', fun t ht => Or.inl (hm t (hpow ▸ ht)),
      by rw [hpow, hg'], List.mem_append_left _ (by simp [hg]), (hY.2.1 f hf).2, ?_, ?_⟩
    · intro h hh e
      rcases List.mem_append.mp hh with h1 | h1
      · have hm' : h ∈ (word Y).head? := by simpa using h1
        exact absurd e (fun e' => hY.2.2 h hm' f hf e'.symm)
      · have hm' : h ∈ (word Y⁻¹).head? := by simpa using h1
        rw [word_inv, rev, List.head?_map, List.head?_reverse, hf] at hm'
        simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hm'
        subst hm'; simp [flip]
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨f, by simp [hf], rfl⟩)

private noncomputable def specList (Y : F r) (l : List (Σ i, Diagram.Part r 1 i)) : F r :=
  Diagram.specialize (fun _ => Y) (pr (fun _ a => Monoid.CoprodI.of a) l)

private def FrontOK [Finite ι] (u : ι → C) (Y : F r) (p : Σ i, Diagram.Part r 1 i) (q : Letter r) :
    Prop :=
  (p.1 = true → q ∈ heads Y) ∧
    (p.1 = false → q.2 ∈ Set.range u ∨
      ∃ α ∈ Set.range u, α ≠ 1 ∧ ∃ h ∈ heads Y, q.1 = h.1 ∧ q.2 = α * h.2)

private lemma specList_cons (Y : F r) (p : Σ i, Diagram.Part r 1 i) (l) :
    specList Y (p :: l) =
      Diagram.specialize (fun _ => Y) (Monoid.CoprodI.of p.2) * specList Y l := by
  simp [specList, pr]

private lemma specList_word [Finite ι] {u : ι → C} {Y : F r} (hY : Guarded u Y) (hY1 : Y ≠ 1) :
    ∀ l : List (Σ i, Diagram.Part r 1 i), Merz.Val l →
      (∀ a : F r, (⟨false, a⟩ : Σ i, Diagram.Part r 1 i) ∈ l → Covers u a) →
      (∀ t ∈ word (specList Y l), (∃ a : F r, (⟨false, a⟩ : Σ i, Diagram.Part r 1 i) ∈ l ∧
          t ∈ word a) ∨ t ∈ word Y ∨ t ∈ word Y⁻¹ ∨ t.2 ∈ joinVals u Y) ∧
        ∀ p ∈ l.head?, ∀ q ∈ (word (specList Y l)).head?, FrontOK u Y p q
  | [], _, _ => by simp [specList, pr]
  | p :: l', hv, hc => by
    have hv' : Merz.Val l' := ⟨fun q hq => hv.1 q (List.mem_cons_of_mem _ hq), hv.2.tail⟩
    have hc' : ∀ a : F r, (⟨false, a⟩ : Σ i, Diagram.Part r 1 i) ∈ l' → Covers u a :=
      fun a ha => hc a (List.mem_cons_of_mem _ ha)
    obtain ⟨ihm, ihf⟩ := specList_word hY hY1 l' hv' hc'
    have hnext : ∀ p' ∈ l'.head?, p'.1 ≠ p.1 := by
      intro p' hp'
      cases l' with
      | nil => simp at hp'
      | cons p'' l'' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp'
        subst hp'
        exact fun e => (List.isChain_cons_cons.mp hv.2).1 e.symm
    have hp1 : p.2 ≠ 1 := hv.1 p (List.mem_cons_self ..)
    rw [specList_cons]
    obtain ⟨i, x⟩ := p
    have hR : word (specList Y l') = [] ∨ ∃ q₀ k', word (specList Y l') = q₀ :: k' := by
      cases word (specList Y l') with
      | nil => exact Or.inl rfl
      | cons q₀ k' => exact Or.inr ⟨q₀, k', rfl⟩
    have hl'ne : word (specList Y l') ≠ [] → ∃ p' l'', l' = p' :: l'' := by
      intro hne
      cases l' with
      | nil => exact absurd (by simp [specList, pr]) hne
      | cons p' l'' => exact ⟨p', l'', rfl⟩
    cases i with
    | false =>
      have hx : Diagram.specialize (fun _ => Y) (Monoid.CoprodI.of (i := false) x) = x :=
        Diagram.specialize_base _ x
      rw [hx]
      have hcx : Covers u x := hc x (List.mem_cons_self ..)
      have hxr := mem_range_of_covers hcx
      have hblock : ∀ t ∈ word x, (∃ a : F r, (⟨false, a⟩ : Σ i, Diagram.Part r 1 i) ∈
          ⟨false, x⟩ :: l' ∧ t ∈ word a) := fun t ht => ⟨x, List.mem_cons_self .., ht⟩
      rcases hR with hR | ⟨q₀, k', hR⟩
      · have h1 : specList Y l' = 1 := by rw [← eval_word (specList Y l'), hR]; rfl
        rw [h1, mul_one]
        refine ⟨fun t ht => Or.inl (hblock t ht), fun p hp q hq => ?_⟩
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
        subst hp
        exact ⟨fun e => absurd e (by simp), fun _ => Or.inl (hxr q (List.mem_of_mem_head? hq))⟩
      · obtain ⟨p', l'', rfl⟩ := hl'ne (by rw [hR]; simp)
        have hp' : p'.1 = true := by
          have := hnext p' rfl
          revert this; cases p'.1 <;> simp
        have hq₀ : q₀ ∈ heads Y := (ihf p' rfl q₀ (by rw [hR]; rfl)).1 hp'
        obtain ⟨hq₀u, hq₀u', hq₀e⟩ := heads_guard hY q₀ hq₀
        have hxne : word x ≠ [] := ne_nil_of_ne_one hp1
        obtain ⟨lx, px, hlx⟩ : ∃ lx px, word x = lx ++ [px] := by
          rcases List.eq_nil_or_concat (word x) with h | ⟨lx, px, h⟩
          · exact absurd h hxne
          · exact ⟨lx, px, by rw [h, List.concat_eq_append]⟩
        have hpx : px.2 ∈ Set.range u := hxr px (by rw [hlx]; simp)
        have hpx1 : px.2 ≠ 1 := (val_word x).1 px (by rw [hlx]; simp)
        have hpq : px.1 = q₀.1 → px.2 * q₀.2 ≠ 1 := fun _ e => hq₀u' (by
          rw [show q₀.2⁻¹ = px.2 from (eq_inv_of_mul_eq_one_left e).symm]; exact hpx)
        have hw := word_mul_join (word x) (word (specList Y (p' :: l''))) (val_word x)
          (val_word _) px q₀ lx k' hlx hR hpq
        rw [eval_word, eval_word] at hw
        by_cases he : px.1 = q₀.1
        · simp only [eq_true he, ↓reduceIte] at hw
          rw [hw]
          refine ⟨fun t ht => ?_, fun p hp q hq => ?_⟩
          · simp only [List.mem_append, List.mem_cons] at ht
            rcases ht with h | rfl | h
            · exact Or.inl (hblock t (by rw [hlx]; exact List.mem_append_left _ h))
            · exact Or.inr (Or.inr (Or.inr (join_mem₂ (range_sub_edge hpx) hq₀e)))
            · rcases ihm t (by rw [hR]; exact List.mem_cons_of_mem _ h) with h' | h' | h' | h'
              · obtain ⟨a, ha, hta⟩ := h'
                exact Or.inl ⟨a, List.mem_cons_of_mem _ ha, hta⟩
              · exact Or.inr (Or.inl h')
              · exact Or.inr (Or.inr (Or.inl h'))
              · exact Or.inr (Or.inr (Or.inr h'))
          · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
            subst hp
            refine ⟨fun e => absurd e (by simp), fun _ => ?_⟩
            rcases lx with _ | ⟨a, lx⟩
            · simp only [List.nil_append, List.head?_cons, Option.mem_def,
                Option.some.injEq] at hq
              subst hq
              exact Or.inr ⟨px.2, hpx, hpx1, q₀, hq₀, he, rfl⟩
            · simp only [List.cons_append, List.head?_cons, Option.mem_def,
                Option.some.injEq] at hq
              subst hq
              exact Or.inl (hxr _ (by rw [hlx]; simp))
        · simp only [eq_false he, ↓reduceIte] at hw
          rw [hw]
          refine ⟨fun t ht => ?_, fun p hp q hq => ?_⟩
          · rcases List.mem_append.mp ht with h | h
            · exact Or.inl (hblock t h)
            · rcases ihm t h with h' | h' | h' | h'
              · obtain ⟨a, ha, hta⟩ := h'
                exact Or.inl ⟨a, List.mem_cons_of_mem _ ha, hta⟩
              · exact Or.inr (Or.inl h')
              · exact Or.inr (Or.inr (Or.inl h'))
              · exact Or.inr (Or.inr (Or.inr h'))
          · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
            subst hp
            refine ⟨fun e => absurd e (by simp), fun _ => Or.inl (hxr q ?_)⟩
            rw [List.head?_append_of_ne_nil _ hxne] at hq
            exact List.mem_of_mem_head? hq
    | true =>
      have hn : expo x ≠ 0 := expo_ne_zero hp1
      have hx : Diagram.specialize (fun _ => Y) (Monoid.CoprodI.of (i := true) x) = Y ^ expo x := by
        rw [Diagram.specialize, Monoid.CoprodI.lift_of]
        exact lift_fin_one Y x
      rw [hx]
      obtain ⟨ly, f, g, hly, hlyne, hmy, hgy, hg, hfu, hfh, hfe⟩ := power_props hY hY1 hn
      have hcopy : ∀ t ∈ word (Y ^ expo x), t ∈ word Y ∨ t ∈ word Y⁻¹ := hmy
      rcases hR with hR | ⟨q₀, k', hR⟩
      · have h1 : specList Y l' = 1 := by rw [← eval_word (specList Y l'), hR]; rfl
        rw [h1, mul_one]
        refine ⟨fun t ht => Or.inr ((hcopy t ht).imp_right Or.inl), fun p hp q hq => ?_⟩
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
        subst hp
        rw [hgy] at hq
        simp only [Option.mem_def, Option.some.injEq] at hq
        subst hq
        exact ⟨fun _ => hg, fun e => absurd e (by simp)⟩
      · obtain ⟨p', l'', rfl⟩ := hl'ne (by rw [hR]; simp)
        have hp' : p'.1 = false := by
          have := hnext p' rfl
          revert this; cases p'.1 <;> simp
        have hq₀ := (ihf p' rfl q₀ (by rw [hR]; rfl)).2 hp'
        have hpq : f.1 = q₀.1 → f.2 * q₀.2 ≠ 1 := by
          intro e1 e2
          rcases hq₀ with hu | ⟨α, hα, hα1, h, hh, hq1, hq2⟩
          · exact hfu (by
              rw [show f.2⁻¹ = q₀.2 from (eq_inv_of_mul_eq_one_right e2).symm]; exact hu)
          · have hh2 := hfh h hh (e1.trans hq1)
            rw [hq2, hh2, C_comm α, ← mul_assoc, mul_inv_cancel, one_mul] at e2
            exact hα1 e2
        have hw := word_mul_join (word (Y ^ expo x)) (word (specList Y (p' :: l'')))
          (val_word _) (val_word _) f q₀ ly k' hly hR hpq
        rw [eval_word, eval_word] at hw
        have hfront : ∀ q ∈ (word (Y ^ expo x)).head?, ∀ p ∈ (⟨true, x⟩ ::
            (p' :: l'') : List (Σ i, Diagram.Part r 1 i)).head?, FrontOK u Y p q := by
          intro q hq p hp
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
          subst hp
          rw [hgy] at hq
          simp only [Option.mem_def, Option.some.injEq] at hq
          subst hq
          exact ⟨fun _ => hg, fun e => absurd e (by simp)⟩
        by_cases he : f.1 = q₀.1
        · simp only [eq_true he, ↓reduceIte] at hw
          rw [hw]
          refine ⟨fun t ht => ?_, fun p hp q hq => hfront q ?_ p hp⟩
          · simp only [List.mem_append, List.mem_cons] at ht
            rcases ht with h | rfl | h
            · exact Or.inr ((hcopy t (by rw [hly]; exact List.mem_append_left _ h)).imp_right
                Or.inl)
            · refine Or.inr (Or.inr (Or.inr ?_))
              rcases hq₀ with hu | ⟨α, hα, _, h, hh, _, hq2⟩
              · exact join_mem₂ hfe (range_sub_edge hu)
              · rw [hq2, ← mul_assoc]
                exact join_mem hfe (range_sub_edge hα) (heads_guard hY h hh).2.2
            · rcases ihm t (by rw [hR]; exact List.mem_cons_of_mem _ h) with h' | h' | h' | h'
              · obtain ⟨a, ha, hta⟩ := h'
                exact Or.inl ⟨a, List.mem_cons_of_mem _ ha, hta⟩
              · exact Or.inr (Or.inl h')
              · exact Or.inr (Or.inr (Or.inl h'))
              · exact Or.inr (Or.inr (Or.inr h'))
          · rw [hly, List.head?_append_of_ne_nil _ hlyne]
            rw [List.head?_append_of_ne_nil _ hlyne] at hq
            exact hq
        · simp only [eq_false he, ↓reduceIte] at hw
          rw [hw]
          refine ⟨fun t ht => ?_, fun p hp q hq => hfront q ?_ p hp⟩
          · rcases List.mem_append.mp ht with h | h
            · exact Or.inr ((hcopy t h).imp_right Or.inl)
            · rcases ihm t h with h' | h' | h' | h'
              · obtain ⟨a, ha, hta⟩ := h'
                exact Or.inl ⟨a, List.mem_cons_of_mem _ ha, hta⟩
              · exact Or.inr (Or.inl h')
              · exact Or.inr (Or.inr (Or.inl h'))
              · exact Or.inr (Or.inr (Or.inr h'))
          · have hne : word (Y ^ expo x) ≠ [] := by rw [hly]; simp
            rwa [List.head?_append_of_ne_nil _ hne] at hq

/-- Syllables of a guarded specialization: from a block, a copy of `Y` or `Y⁻¹`, or a join. -/
lemma word_specialize_mem [Finite ι] {u : ι → C} {Y : F r} (hY : Guarded u Y) (hY1 : Y ≠ 1)
    {w : Diagram.Formal r 1}
    (hw : Diagram.Over u w) : ∀ t ∈ word (Diagram.specialize (fun _ => Y) w),
      (∃ a : F r, (⟨false, a⟩ : Σ i, Diagram.Part r 1 i) ∈ Merz.syl w ∧ t ∈ word a) ∨
        t ∈ word Y ∨ t ∈ word Y⁻¹ ∨ t.2 ∈ joinVals u Y := by
  have h := (specList_word hY hY1 (Merz.syl w) (Merz.syl_val w) hw).1
  rwa [specList, Merz.pr_syl] at h

private lemma edge_sub_join [Finite ι] {u : ι → C} {Y : F r} {x : C} (hx : x ∈ edgeVals u Y) :
    x ∈ joinVals u Y :=
  Finset.mem_image.mpr ⟨(x, 1, 1), by simp [hx], by simp⟩

/-- Syllable maps respect a join whose merge they respect. -/
private lemma pr_join {H : Type} [Group H] (f : Fin r → C → H) (l k : Word r) (hl : Val l)
    (hk : Val k) (p q : Letter r) (l' k' : Word r) (hlp : l = l' ++ [p]) (hkq : k = q :: k')
    (h : p.1 = q.1 → p.2 * q.2 ≠ 1) (hm : p.1 = q.1 → f p.1 (p.2 * q.2) = f p.1 p.2 * f p.1 q.2) :
    pr f (word (eval l * eval k)) = pr f l * pr f k := by
  rw [word_mul_join l k hl hk p q l' k' hlp hkq h]
  by_cases he : p.1 = q.1
  · simp only [eq_true he, ↓reduceIte]
    rw [hlp, hkq]
    obtain ⟨i, a⟩ := p
    obtain ⟨j, b⟩ := q
    obtain rfl : i = j := he
    have hm' := hm rfl
    simp only [pr, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at ⊢
    rw [hm']; simp only [mul_assoc]
  · simp only [eq_false he, ↓reduceIte]
    rw [Merz.pr_append]

private lemma pr_flatten_replicate {H : Type} [Group H] (f : Fin r → C → H) (l : Word r) :
    ∀ k : ℕ, pr f (List.replicate k l).flatten = (pr f l) ^ k
  | 0 => by simp [pr]
  | k + 1 => by rw [List.replicate_succ, List.flatten_cons, Merz.pr_append,
      pr_flatten_replicate f l k, pow_succ']

/-- Syllable maps respecting inverses invert reversed words. -/
private lemma pr_rev {H : Type} [Group H] (f : Fin r → C → H)
    (hinv : ∀ i x, f i x⁻¹ = (f i x)⁻¹) : ∀ l : Word r, pr f (rev l) = (pr f l)⁻¹
  | [] => by simp [pr, rev]
  | p :: t => by
    rw [show rev (p :: t) = rev t ++ [flip p] by simp [rev], Merz.pr_append, pr_rev f hinv t]
    simp [pr, flip, hinv]

private lemma inv_ends {Y : F r}
    (h : ∀ t ∈ (word Y).head?, ∀ t' ∈ (word Y).getLast?, t.1 ≠ t'.1) :
    ∀ t ∈ (word Y⁻¹).head?, ∀ t' ∈ (word Y⁻¹).getLast?, t.1 ≠ t'.1 := by
  intro t ht t' ht'
  rw [word_inv, rev, List.head?_map, List.head?_reverse] at ht
  rw [word_inv, rev, List.getLast?_map, List.getLast?_reverse] at ht'
  obtain ⟨s, hs, rfl⟩ := Option.mem_map.mp ht
  obtain ⟨s', hs', rfl⟩ := Option.mem_map.mp ht'
  exact fun e => h s' hs' s hs e.symm

private lemma pr_word_zpow {H : Type} [Group H] (f : Fin r → C → H)
    (hinv : ∀ i x, f i x⁻¹ = (f i x)⁻¹)
    {Y : F r} (h : ∀ t ∈ (word Y).head?, ∀ t' ∈ (word Y).getLast?, t.1 ≠ t'.1) (n : ℤ) :
    pr f (word (Y ^ n)) = (pr f (word Y)) ^ n := by
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [zpow_natCast, zpow_natCast, word_pow_of_ends h k, pr_flatten_replicate]
  · have hk : Y ^ n = Y⁻¹ ^ n.natAbs := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, show -(n.natAbs : ℤ) = n by omega]
    rw [hk, word_pow_of_ends (inv_ends h) n.natAbs, pr_flatten_replicate, word_inv,
      pr_rev f hinv, inv_pow, ← zpow_natCast, ← zpow_neg, show -(n.natAbs : ℤ) = n by omega]

private noncomputable def factorVal {H : Type} [Group H] (f : Fin r → C → H) (Y : F r) :
    (Σ i, Diagram.Part r 1 i) → H
  | ⟨false, a⟩ => pr f (word a)
  | ⟨true, v⟩ => pr f (word Y) ^ expo v

private lemma pr_specList [Finite ι] {u : ι → C} {Y : F r} (hY : Guarded u Y) (hY1 : Y ≠ 1)
    {H : Type}
    [Group H] (f : Fin r → C → H) (hinv : ∀ i x, f i x⁻¹ = (f i x)⁻¹)
    (hmul : ∀ i x y, x ∈ joinVals u Y → y ∈ joinVals u Y → f i (x * y) = f i x * f i y) :
    ∀ l : List (Σ i, Diagram.Part r 1 i), Merz.Val l →
      (∀ a : F r, (⟨false, a⟩ : Σ i, Diagram.Part r 1 i) ∈ l → Covers u a) →
      pr f (word (specList Y l)) = (l.map (factorVal f Y)).prod
  | [], _, _ => by simp [specList, pr]
  | p :: l', hv, hc => by
    have hv' : Merz.Val l' := ⟨fun q hq => hv.1 q (List.mem_cons_of_mem _ hq), hv.2.tail⟩
    have hc' : ∀ a : F r, (⟨false, a⟩ : Σ i, Diagram.Part r 1 i) ∈ l' → Covers u a :=
      fun a ha => hc a (List.mem_cons_of_mem _ ha)
    have ih := pr_specList hY hY1 f hinv hmul l' hv' hc'
    have ihf := (specList_word hY hY1 l' hv' hc').2
    have hnext : ∀ p' ∈ l'.head?, p'.1 ≠ p.1 := by
      intro p' hp'
      cases l' with
      | nil => simp at hp'
      | cons p'' l'' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp'
        subst hp'
        exact fun e => (List.isChain_cons_cons.mp hv.2).1 e.symm
    have hp1 : p.2 ≠ 1 := hv.1 p (List.mem_cons_self ..)
    rw [specList_cons, List.map_cons, List.prod_cons, ← ih]
    have hl'ne : word (specList Y l') ≠ [] → ∃ p' l'', l' = p' :: l'' := by
      intro hne
      cases l' with
      | nil => exact absurd (by simp [specList, pr]) hne
      | cons p' l'' => exact ⟨p', l'', rfl⟩
    obtain ⟨i, x⟩ := p
    cases i with
    | false =>
      have hx : Diagram.specialize (fun _ => Y) (Monoid.CoprodI.of (i := false) x) = x :=
        Diagram.specialize_base _ x
      rw [hx]
      change _ = pr f (word x) * _
      have hcx : Covers u x := hc x (List.mem_cons_self ..)
      have hxr := mem_range_of_covers hcx
      rcases (show word (specList Y l') = [] ∨ ∃ q₀ k', word (specList Y l') = q₀ :: k' by
        cases word (specList Y l') with
        | nil => exact Or.inl rfl
        | cons q₀ k' => exact Or.inr ⟨q₀, k', rfl⟩) with hR | ⟨q₀, k', hR⟩
      · have h1 : specList Y l' = 1 := by rw [← eval_word (specList Y l'), hR]; rfl
        rw [h1, mul_one, word_one]; simp [pr]
      · obtain ⟨p', l'', rfl⟩ := hl'ne (by rw [hR]; simp)
        have hp' : p'.1 = true := by
          have := hnext p' rfl
          revert this; cases p'.1 <;> simp
        have hq₀ : q₀ ∈ heads Y := (ihf p' rfl q₀ (by rw [hR]; rfl)).1 hp'
        obtain ⟨_, hq₀u', hq₀e⟩ := heads_guard hY q₀ hq₀
        obtain ⟨lx, px, hlx⟩ : ∃ lx px, word x = lx ++ [px] := by
          rcases List.eq_nil_or_concat (word x) with h | ⟨lx, px, h⟩
          · exact absurd h (ne_nil_of_ne_one hp1)
          · exact ⟨lx, px, by rw [h, List.concat_eq_append]⟩
        have hpx : px.2 ∈ Set.range u := hxr px (by rw [hlx]; simp)
        have hpq : px.1 = q₀.1 → px.2 * q₀.2 ≠ 1 := fun _ e => hq₀u' (by
          rw [show q₀.2⁻¹ = px.2 from (eq_inv_of_mul_eq_one_left e).symm]; exact hpx)
        have := pr_join f (word x) (word (specList Y (p' :: l''))) (val_word x) (val_word _)
          px q₀ lx k' hlx hR hpq (fun _ => hmul _ _ _ (edge_sub_join (range_sub_edge hpx))
            (edge_sub_join hq₀e))
        rwa [eval_word, eval_word] at this
    | true =>
      have hn : expo x ≠ 0 := expo_ne_zero hp1
      have hx : Diagram.specialize (fun _ => Y) (Monoid.CoprodI.of (i := true) x) =
          Y ^ expo x := by
        rw [Diagram.specialize, Monoid.CoprodI.lift_of]
        exact lift_fin_one Y x
      rw [hx]
      change _ = pr f (word Y) ^ expo x * _
      rw [← pr_word_zpow f hinv hY.2.2]
      obtain ⟨ly, fl, g, hly, _, _, _, _, hfu, hfh, hfe⟩ := power_props hY hY1 hn
      rcases (show word (specList Y l') = [] ∨ ∃ q₀ k', word (specList Y l') = q₀ :: k' by
        cases word (specList Y l') with
        | nil => exact Or.inl rfl
        | cons q₀ k' => exact Or.inr ⟨q₀, k', rfl⟩) with hR | ⟨q₀, k', hR⟩
      · have h1 : specList Y l' = 1 := by rw [← eval_word (specList Y l'), hR]; rfl
        rw [h1, mul_one, word_one]; simp [pr]
      · obtain ⟨p', l'', rfl⟩ := hl'ne (by rw [hR]; simp)
        have hp' : p'.1 = false := by
          have := hnext p' rfl
          revert this; cases p'.1 <;> simp
        have hq₀ := (ihf p' rfl q₀ (by rw [hR]; rfl)).2 hp'
        have hpq : fl.1 = q₀.1 → fl.2 * q₀.2 ≠ 1 := by
          intro e1 e2
          rcases hq₀ with hu | ⟨α, hα, hα1, h, hh, hq1, hq2⟩
          · exact hfu (by
              rw [show fl.2⁻¹ = q₀.2 from (eq_inv_of_mul_eq_one_right e2).symm]; exact hu)
          · have hh2 := hfh h hh (e1.trans hq1)
            rw [hq2, hh2, C_comm α, ← mul_assoc, mul_inv_cancel, one_mul] at e2
            exact hα1 e2
        have hq₀j : q₀.2 ∈ joinVals u Y := by
          rcases hq₀ with hu | ⟨α, hα, _, h, hh, _, hq2⟩
          · exact edge_sub_join (range_sub_edge hu)
          · rw [hq2]; exact join_mem₂ (range_sub_edge hα) (heads_guard hY h hh).2.2
        have := pr_join f (word (Y ^ expo x)) (word (specList Y (p' :: l''))) (val_word _)
          (val_word _) fl q₀ ly k' hly hR hpq (fun _ => hmul _ _ _ (edge_sub_join hfe) hq₀j)
        rwa [eval_word, eval_word] at this

/-- For a guarded `Y ≠ 1`, a one-variable word `w` with blocks covered by `u` and syllable maps `f`
that respect inverses and products of join values, the image under `f` of the syllables of the
value of `w` at `Y` is the product, over the syllables of `w`, of the images of the blocks and of
the powers of the image of `Y`. -/
lemma pr_word_specialize [Finite ι] {u : ι → C} {Y : F r} (hY : Guarded u Y) (hY1 : Y ≠ 1)
    {w : Diagram.Formal r 1}
    (hw : Diagram.Over u w) {H : Type} [Group H] (f : Fin r → C → H)
    (hinv : ∀ i x, f i x⁻¹ = (f i x)⁻¹)
    (hmul : ∀ i x y, x ∈ joinVals u Y → y ∈ joinVals u Y → f i (x * y) = f i x * f i y) :
    pr f (word (Diagram.specialize (fun _ => Y) w)) =
      ((Merz.syl w).map fun s => match s with
        | ⟨false, a⟩ => pr f (word a)
        | ⟨true, v⟩ => pr f (word Y) ^ expo v).prod := by
  have h := pr_specList hY hY1 f hinv hmul (Merz.syl w) (Merz.syl_val w) hw
  rw [specList, Merz.pr_syl] at h
  rw [h]
  congr 1

/-- At most `(|ι| + 5) ^ 3` join values. -/
lemma card_joinVals [Fintype ι] (u : ι → C) (Y : F r) :
    (joinVals u Y).card ≤ (Fintype.card ι + 5) ^ 3 := by
  classical
  set L := (((word Y).head?.toList ++ (word Y).getLast?.toList).map Sigma.snd)
  have hL : L.toFinset.card ≤ 2 := by
    refine (List.toFinset_card_le _).trans ?_
    simp only [L, List.length_map, List.length_append]
    have h1 : (word Y).head?.toList.length ≤ 1 := by cases (word Y).head? <;> simp
    have h2 : (word Y).getLast?.toList.length ≤ 1 := by cases (word Y).getLast? <;> simp
    omega
  have hu : (Set.finite_range u).toFinset.card ≤ Fintype.card ι := by
    have hs : (Set.finite_range u).toFinset ⊆ Finset.univ.image u := by
      intro v hv
      rw [Set.Finite.mem_toFinset] at hv
      obtain ⟨i, rfl⟩ := hv
      exact Finset.mem_image_of_mem u (Finset.mem_univ i)
    exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))
  have hE : (edgeVals u Y).card ≤ Fintype.card ι + 4 := by
    have he : edgeVals u Y =
        (Set.finite_range u).toFinset ∪ L.toFinset ∪ L.toFinset.image Inv.inv := rfl
    rw [he]
    have h3 := Finset.card_union_le ((Set.finite_range u).toFinset ∪ L.toFinset)
      (L.toFinset.image Inv.inv)
    have h4 := Finset.card_union_le (Set.finite_range u).toFinset L.toFinset
    have h5 : (L.toFinset.image Inv.inv).card ≤ L.toFinset.card := Finset.card_image_le
    omega
  have hI : (insert 1 (edgeVals u Y)).card ≤ Fintype.card ι + 5 :=
    (Finset.card_insert_le _ _).trans (by omega)
  unfold joinVals
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_product, pow_three]
  exact Nat.mul_le_mul hI (Nat.mul_le_mul hI hI)

private lemma vals_specialize_of_mem (ι : Type) [Finite ι] : ∃ c : ℕ, ∀ (u : ι → C) (Y : F r)
    (w : Diagram.Formal r 1), Guarded u Y → Y ≠ 1 → Diagram.Over u w →
      ∃ J : Finset C, J.card ≤ c ∧ vals (Diagram.specialize (fun _ => Y) w) ⊆
        (Set.finite_range u).toFinset ∪ vals Y ∪ (vals Y).image Inv.inv ∪ J := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨(Fintype.card ι + 5) ^ 3, fun u Y w hY hY1 hw => ⟨joinVals u Y, card_joinVals u Y,
    ?_⟩⟩
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  rcases word_specialize_mem hY hY1 hw t ht with ⟨a, ha, hta⟩ | h | h | h
  · obtain ⟨l, hl, rfl⟩ := hw a ha
    rw [word, syl_ev _ _ hl] at hta
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hta
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
    exact (Set.Finite.mem_toFinset _).mpr ⟨p.2, rfl⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, h, rfl⟩))))
  · rw [word_inv, rev] at h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s.2, ?_, rfl⟩))
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, List.mem_reverse.mp hs, rfl⟩)
  · exact Finset.mem_union_right _ h

private lemma vals_specialize (ι : Type) [Finite ι] : ∃ c : ℕ, ∀ (u : ι → C) (Y : F r)
    (w : Diagram.Formal r 1), Guarded u Y → Y ≠ 1 → Diagram.Over u w →
      ∃ J : Finset C, J.card ≤ c ∧ vals (Diagram.specialize (fun _ => Y) w) ⊆
        (Set.finite_range u).toFinset ∪ vals Y ∪ (vals Y).image Inv.inv ∪ J :=
  vals_specialize_of_mem ι

/-- For a guarded `Y ≠ 1` and a one-variable word `w` with blocks covered by `u`, the value of `w`
at `Y` has width at most twice that of `Y` plus a bound depending only on the names. -/
lemma size_specialize_le (ι : Type) [Finite ι] : ∃ c : ℕ, ∀ (u : ι → C)
    (w : Diagram.Formal r 1) (Y : F r), Guarded u Y → Y ≠ 1 → Diagram.Over u w →
      size (Diagram.specialize (fun _ => Y) w) ≤ 2 * size Y + c := by
  classical
  obtain ⟨c, hc⟩ := vals_specialize (r := r) ι
  let _ := Fintype.ofFinite ι
  refine ⟨Fintype.card ι + c, fun u w Y hY hY1 hw => ?_⟩
  obtain ⟨J, hJ, h⟩ := hc u Y w hY hY1 hw
  rw [size_eq_card, size_eq_card]
  have hu : (Set.finite_range u).toFinset.card ≤ Fintype.card ι := by
    have hs : (Set.finite_range u).toFinset ⊆ Finset.univ.image u := by
      intro v hv
      rw [Set.Finite.mem_toFinset] at hv
      obtain ⟨i, rfl⟩ := hv
      exact Finset.mem_image_of_mem u (Finset.mem_univ i)
    exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))
  have hinv : ((vals Y).image Inv.inv).card ≤ (vals Y).card := Finset.card_image_le
  calc (vals (Diagram.specialize (fun _ => Y) w)).card
      ≤ ((Set.finite_range u).toFinset ∪ vals Y ∪ (vals Y).image Inv.inv ∪ J).card :=
        Finset.card_le_card h
    _ ≤ (Set.finite_range u).toFinset.card + (vals Y).card +
          ((vals Y).image Inv.inv).card + J.card := by
        refine (Finset.card_union_le _ _).trans ?_
        refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans ?_) _
        exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 2 * (vals Y).card + (Fintype.card ι + c) := by omega

end Palette.Internal
