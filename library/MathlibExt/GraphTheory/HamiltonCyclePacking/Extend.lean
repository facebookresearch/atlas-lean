/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.AddStar
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Basic

import MathlibExt.GraphTheory.HamiltonCyclePacking.Rounding
import Mathlib.Tactic

/-!
# Extending edge-disjoint linear forests to edge-disjoint Hamilton cycles
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

open Classical in
/-- Edge-disjoint linear forests `L c` on the vertex set `M`, with `p c` path components each,
that satisfy the numerical conditions for an extension by `g` further vertices. -/
structure PathState {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) (M : Finset V) (g : ℤ)
    (L : Fin r → SimpleGraph V) (p : Fin r → ℤ) : Prop where
  le : ∀ c, L c ≤ G
  supp : ∀ c x y, (L c).Adj x y → x ∈ M
  disj : ∀ c c' x y, (L c).Adj x y → (L c').Adj x y → c = c'
  deg_le : ∀ c x, dg (L c) x ≤ 2
  comp : ∀ c, ∀ x ∈ M, ∑ y ∈ M with (L c).Reachable x y, (2 - dg (L c) y) = 2
  vertex : ∀ x ∈ M, ∑ c, (2 - dg (L c) x) ≤ g
  sum : ∀ c, ∑ x ∈ M, (2 - dg (L c) x) = 2 * p c
  comps : ∀ c, p c ≤ g
  loops : 2 * ∑ c, (g - p c) ≤ g * (g - 1)

private theorem PathState.step {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    {M : Finset V} {g : ℤ} {L : Fin r → SimpleGraph V} {p : Fin r → ℤ} (h : PathState G r M g L p)
    (h2 : 2 ≤ g) {u : V} (hu : u ∉ M) (hG : ∀ x, x ≠ u → G.Adj x u) :
    ∃ L' p', PathState G r (insert u M) (g - 1) L' p' := by
  classical
  have hg0 : (0 : ℝ) < g := by have : (2 : ℝ) ≤ g := by exact_mod_cast h2
                               linarith
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast h2
  have hiso (c) : ∀ y, ¬ (L c).Adj u y := fun y hy => hu (h.supp c u y hy)
  -- the fractional assignment
  let w : M → Option (Fin r) → ℝ := fun x o => match o with
    | none => 1 - (∑ c, (2 - dg (L c) x : ℤ) : ℤ) / g
    | some c => (2 - dg (L c) x : ℤ) / g
  let lab : Option (Fin r) → M → V := fun o x => match o with
    | none => x
    | some c => ((L c).connectedComponentMk x).out
  have hterm (c x) : (0 : ℤ) ≤ 2 - dg (L c) x := by have := h.deg_le c x; omega
  have hSx (x : V) : (0 : ℤ) ≤ ∑ c, (2 - dg (L c) x) := sum_nonneg fun c _ => hterm c x
  have hw (x o) : 0 ≤ w x o := by
    rcases o with _ | c
    · simp only [w]
      rw [sub_nonneg, div_le_one hg0]
      exact_mod_cast h.vertex x x.2
    · exact div_nonneg (by exact_mod_cast hterm c x) hg0.le
  have hw1 (x) : ∑ o, w x o = 1 := by
    rw [Fintype.sum_option]
    simp only [w]
    rw [← sum_div, ← Int.cast_sum]
    ring
  have hwsum (c : Fin r) : ∑ x, w x (some c) = 2 * p c / g := by
    simp only [w]
    rw [← sum_div, ← Int.cast_sum, sum_coe_sort M (fun x => 2 - dg (L c) x), h.sum]
    push_cast; ring
  have hwnone : ∑ x, w x none = #M - 2 * (∑ c, p c : ℤ) / g := by
    simp only [w]
    rw [sum_sub_distrib, ← sum_div, ← Int.cast_sum,
      sum_coe_sort M (fun x => ∑ c, (2 - dg (L c) x)), sum_comm, sum_congr rfl fun c _ => h.sum c,
      ← mul_sum]
    simp
  have hout (c : Fin r) (x y : V) : ((L c).connectedComponentMk x).out =
      ((L c).connectedComponentMk y).out ↔ (L c).Reachable x y :=
    ⟨fun h' => SimpleGraph.ConnectedComponent.eq.mp
      ((Quot.out_eq ((L c).connectedComponentMk x)).symm.trans ((congrArg (Quot.mk _) h').trans
        (Quot.out_eq ((L c).connectedComponentMk y)))),
      fun h' => by rw [SimpleGraph.ConnectedComponent.eq.mpr h']⟩
  have hlab (o l) : ∑ x with lab o x = l, w x o ≤ 1 := by
    rcases o with _ | c
    · by_cases hl : l ∈ M
      · have : ({x | lab none x = l} : Finset M) = {⟨l, hl⟩} := by
          ext x; simp [lab, Subtype.ext_iff]
        rw [this, sum_singleton]
        simp only [w]
        have : (0 : ℝ) ≤ (∑ c, (2 - dg (L c) l : ℤ) : ℤ) / g :=
          div_nonneg (by exact_mod_cast hSx l) hg0.le
        linarith
      · have : ({x | lab none x = l} : Finset M) = ∅ := by
          ext x; simp only [lab, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          rintro rfl; exact hl x.2
        rw [this, sum_empty]; norm_num
    · by_cases hl : ∃ x₀ : M, lab (some c) x₀ = l
      · obtain ⟨x₀, rfl⟩ := hl
        have h3 : ∑ x with lab (some c) x = lab (some c) x₀, w x (some c) = 2 / g := by
          have h4 := h.comp c x₀ x₀.2
          rw [sum_filter, ← sum_coe_sort M] at h4
          have h5 : ∑ x ∈ univ.filter (fun x : M => (L c).Reachable (x : V) (x₀ : V)),
              (2 - dg (L c) (x : V)) = 2 := by
            refine (sum_filter _ _).trans ((sum_congr rfl fun x _ => ?_).trans h4)
            by_cases h5 : (L c).Reachable x x₀
            · simp [h5, h5.symm]
            · have h6 : ¬ (L c).Reachable x₀ x := fun h' => h5 h'.symm
              simp [h5, h6]
          simp only [w, lab, hout]
          rw [← sum_div, ← Int.cast_sum, h5]
          norm_num
        rw [h3, div_le_one hg0]; exact hg2
      · push Not at hl
        rw [filter_false_of_mem fun x _ => hl x, sum_empty]; norm_num
  obtain ⟨k, hk⟩ : ∃ k, g * (g - 1) = 2 * k := by
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self g
    exact ⟨k, by rw [hk]; ring⟩
  set S := ∑ c, (g - p c) with hS
  have hSp : ∑ c, p c = r * g - S := by
    rw [hS, sum_sub_distrib]; simp
  have hS0 : 0 ≤ S := sum_nonneg fun c _ => by have := h.comps c; omega
  let lo : Option (Fin r) → ℤ := fun o => match o with
    | none => g - 1 - 2 * r + #M - k + S
    | some c => 2 - (g - p c)
  let hi : Option (Fin r) → ℤ := fun o => match o with
    | none => g - 1 - 2 * r + #M
    | some _ => 2
  have hloops : 2 * S ≤ g * (g - 1) := h.loops
  obtain ⟨f, hf1, hf2, hf3⟩ := exists_rounding w hw hw1 lab hlab lo hi (by
      rintro (_ | c)
      · rw [hwnone, hSp]
        simp only [lo]
        push_cast
        have e1 : (2 * ((r : ℝ) * g - S) / g : ℝ) = 2 * r - 2 * S / g := by field_simp
        rw [e1]
        have e2 : (S : ℝ) - 2 * S / g ≤ k - (g - 1) := by
          have e3 : (S : ℝ) ≤ g * (g - 1) / 2 := by
            have : (2 * S : ℝ) ≤ g * (g - 1) := by exact_mod_cast hloops
            linarith
          have e4 : (k : ℝ) = g * (g - 1) / 2 := by
            have : (g * (g - 1) : ℝ) = 2 * k := by exact_mod_cast hk
            linarith
          have e5 : (S : ℝ) - 2 * S / g = S * ((g - 2) / g) := by field_simp
          have e6 : (0 : ℝ) ≤ (g - 2) / g := div_nonneg (by linarith) hg0.le
          rw [e5, e4]
          calc (S : ℝ) * ((g - 2) / g) ≤ g * (g - 1) / 2 * ((g - 2) / g) := by gcongr
            _ = _ := by field_simp
        linarith
      · rw [hwsum]
        simp only [lo]
        push_cast
        have e1 : (0 : ℝ) ≤ g - p c := by
          have : (p c : ℝ) ≤ g := by exact_mod_cast h.comps c
          linarith
        have e2 : (2 * p c / g : ℝ) = 2 - (g - p c) * (2 / g) := by field_simp; ring
        have e3 : (2 / g : ℝ) ≤ 1 := by rw [div_le_one hg0]; exact hg2
        rw [e2]
        nlinarith) (by
      rintro (_ | c)
      · rw [hwnone, hSp]
        simp only [hi]
        push_cast
        have e1 : (2 * ((r : ℝ) * g - S) / g : ℝ) = 2 * r - 2 * S / g := by field_simp
        have e2 : (2 * S / g : ℝ) ≤ g - 1 := by
          rw [div_le_iff₀ hg0]
          have : (2 * S : ℝ) ≤ g * (g - 1) := by exact_mod_cast hloops
          linarith
        rw [e1]; linarith
      · rw [hwsum]
        simp only [hi]
        push_cast
        rw [div_le_iff₀ hg0]
        have : (p c : ℝ) ≤ g := by exact_mod_cast h.comps c
        linarith)
  -- the new graphs
  let A : Fin r → Finset V := fun c => (univ.filter fun x : M => f x = some c).map
    (Function.Embedding.subtype _)
  have hA (c x) : x ∈ A c ↔ ∃ hx : x ∈ M, f ⟨x, hx⟩ = some c := by simp [A]
  have hAu (c) : u ∉ A c := fun hc => hu ((hA c u).mp hc).1
  have hAcard (c) : #(A c) = #{x | f x = some c} := card_map _
  have hAdeg (c x) (hx : x ∈ A c) : dg (L c) x ≤ 1 := by
    obtain ⟨hxM, hfx⟩ := (hA c x).mp hx
    have h3 := hf1 ⟨x, hxM⟩
    rw [hfx] at h3
    simp only [w] at h3
    have h4 := (div_pos_iff_of_pos_right hg0).mp h3
    have h5 : (0 : ℤ) < 2 - dg (L c) x := by exact_mod_cast h4
    omega
  have hAcomp (c a b) (ha : a ∈ A c) (hb : b ∈ A c) (hab : (L c).Reachable a b) : a = b := by
    obtain ⟨haM, hfa⟩ := (hA c a).mp ha
    obtain ⟨hbM, hfb⟩ := (hA c b).mp hb
    have h3 := card_le_one.mp (hf2 (some c) (lab (some c) ⟨a, haM⟩)) ⟨a, haM⟩ (by simp [hfa])
      ⟨b, hbM⟩ (by
        simp only [mem_filter, mem_univ, true_and, hfb, lab]
        exact (hout c b a).mpr hab.symm)
    exact congrArg Subtype.val h3
  have hAub (c) : (#(A c) : ℤ) ≤ 2 := by rw [hAcard]; exact (hf3 (some c)).2
  have hAlb (c) : 2 - (g - p c) ≤ (#(A c) : ℤ) := by rw [hAcard]; exact (hf3 (some c)).1
  have hAtot : ∑ c, (#(A c) : ℤ) = #M - #{x | f x = none} := by
    have h3 := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (by simp)
    rw [Fintype.sum_option] at h3
    simp only [card_univ, Fintype.card_coe] at h3
    simp only [hAcard]
    push_cast [h3]
    ring
  have hN := hf3 none
  simp only [lo, hi] at hN
  let L' : Fin r → SimpleGraph V := fun c => addStar (L c) u (A c)
  have dself (c) : dg (L' c) u = #(A c) := dg_addStar_self (hiso c) (hAu c)
  have dother (c x) (hx : x ≠ u) : dg (L' c) x = dg (L c) x + if x ∈ A c then 1 else 0 :=
    (dg_addStar_of_ne (hiso c) hx).trans (by congr)
  have hne (x) (hx : x ∈ M) : x ≠ u := fun h' => hu (h' ▸ hx)
  have hdLu (c) : dg (L c) u = 0 := by
    unfold dg
    rw [filter_false_of_mem fun y _ => hiso c y]; simp
  have hAM (c) : A c ⊆ M := fun x hx => ((hA c x).mp hx).1
  have hsumA (c) (s : Finset V) (hs : s ⊆ M) : ∑ x ∈ s, (2 - dg (L' c) x) =
      ∑ x ∈ s, (2 - dg (L c) x) - #(s ∩ A c) := by
    have : ∀ x ∈ s, (2 - dg (L' c) x) = (2 - dg (L c) x) - if x ∈ A c then 1 else 0 :=
      fun x hx => by rw [dother c x (hne x (hs hx))]; ring
    rw [sum_congr rfl this, sum_sub_distrib, sum_ite_mem, sum_const]
    simp
  refine ⟨L', fun c => p c + 1 - #(A c), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- le
    rintro c x y (hxy | ⟨rfl, -, hy⟩ | ⟨rfl, -, hx⟩)
    · exact h.le c hxy
    · exact (hG y hy).symm
    · exact hG x hx
  · -- supp
    rintro c x y (hxy | ⟨rfl, -, hy⟩ | ⟨rfl, hx, -⟩)
    · exact mem_insert_of_mem (h.supp c x y hxy)
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (hAM c hx)
  · -- disj
    have key : ∀ c c' x, x ∈ A c → x ∈ A c' → c = c' := by
      intro c c' x hx hx'
      obtain ⟨h3, h4⟩ := (hA c x).mp hx
      obtain ⟨h5, h6⟩ := (hA c' x).mp hx'
      exact Option.some_injective _ (h4.symm.trans h6)
    rintro c c' x y (hxy | ⟨rfl, hy, hy'⟩ | ⟨rfl, hx, hx'⟩) (hxy' | ⟨h1, h3, h4⟩ | ⟨h1, h3, h4⟩)
    · exact h.disj c c' x y hxy hxy'
    · exact absurd (h1 ▸ hxy) (hiso c y)
    · exact absurd (h1 ▸ hxy.symm) (hiso c x)
    · exact absurd hxy' (hiso c' y)
    · exact key _ _ _ hy h3
    · exact absurd h1 hy'
    · exact absurd hxy'.symm (hiso c' x)
    · exact absurd h1 hx'
    · exact key _ _ _ hx h3
  · -- deg_le
    intro c x
    by_cases hx : x = u
    · subst hx; rw [dself]; exact hAub c
    · rw [dother c x hx]
      split_ifs with h3
      · have := hAdeg c x h3; omega
      · have := h.deg_le c x; omega
  · -- comp
    intro c x hx
    -- the class of `u`
    have hclsu : ∀ x, (L' c).Reachable u x →
        ∑ y ∈ insert u M with (L' c).Reachable x y, (2 - dg (L' c) y) = 2 := by
      intro x hux
      have e1 : ({y ∈ insert u M | (L' c).Reachable x y} : Finset V) =
          insert u ((A c).biUnion fun a => {y ∈ M | (L c).Reachable a y}) := by
        ext y
        have : (L' c).Reachable x y ↔ (L' c).Reachable u y :=
          ⟨fun h' => hux.trans h', fun h' => hux.symm.trans h'⟩
        simp only [mem_filter, mem_insert, mem_biUnion, this]
        rw [reachable_addStar_self (hiso c) (hAu c)]
        constructor
        · rintro ⟨hy | hy, hy' | ⟨a, ha, h'⟩⟩
          · exact .inl hy
          · exact .inl hy
          · exact .inl hy'
          · exact .inr ⟨a, ha, hy, h'⟩
        · rintro (hy | ⟨a, ha, hy, h'⟩)
          · exact ⟨.inl hy, .inl hy⟩
          · exact ⟨.inr hy, .inr ⟨a, ha, h'⟩⟩
      rw [e1, sum_insert, sum_biUnion, dself]
      · have e2 : ∀ a ∈ A c, ∑ y ∈ M with (L c).Reachable a y, (2 - dg (L' c) y) = 1 := by
          intro a ha
          rw [hsumA c _ (filter_subset _ _), h.comp c a (hAM c ha)]
          have : ({y ∈ M | (L c).Reachable a y} ∩ A c : Finset V) = {a} := by
            ext y
            simp only [mem_inter, mem_filter, mem_singleton]
            constructor
            · rintro ⟨⟨-, h3⟩, h4⟩; exact (hAcomp c a y ha h4 h3).symm
            · rintro rfl; exact ⟨⟨hAM c ha, .rfl⟩, ha⟩
          rw [this]; simp
        rw [sum_congr rfl e2]; simp
      · intro a ha b hb hab
        rw [Function.onFun, disjoint_left]
        intro y hy hy'
        simp only [mem_filter] at hy hy'
        exact hab (hAcomp c a b ha hb (hy.2.trans hy'.2.symm))
      · simp only [mem_biUnion, mem_filter, not_exists, not_and]
        exact fun a _ h' => absurd h' hu
    by_cases hux : (L' c).Reachable u x
    · exact hclsu x hux
    · have hxu : x ≠ u := fun h' => hux (h' ▸ .rfl)
      have hxM : x ∈ M := (mem_insert.mp hx).resolve_left hxu
      have hxA : ∀ a ∈ A c, ¬ (L c).Reachable a x := fun a ha h' =>
        hux ((reachable_addStar_self (hiso c) (hAu c)).mpr (.inr ⟨a, ha, h'⟩))
      have e1 : ({y ∈ insert u M | (L' c).Reachable x y} : Finset V) =
          {y ∈ M | (L c).Reachable x y} := by
        ext y
        simp only [mem_filter, mem_insert]
        rw [reachable_addStar_of_not (hiso c) hxu hxA]
        constructor
        · rintro ⟨rfl | hy, h'⟩
          · exact absurd (eq_of_reachable_isolated (hiso c) h'.symm) hxu
          · exact ⟨hy, h'⟩
        · exact fun h' => ⟨.inr h'.1, h'.2⟩
      rw [e1, hsumA c _ (filter_subset _ _), h.comp c x hxM]
      have : ({y ∈ M | (L c).Reachable x y} ∩ A c : Finset V) = ∅ := by
        ext y
        simp only [mem_inter, mem_filter, notMem_empty, iff_false]
        rintro ⟨⟨-, h3⟩, h4⟩; exact hxA y h4 h3.symm
      rw [this]; simp
  · -- vertex
    intro x hx
    rcases mem_insert.mp hx with rfl | hxM
    · simp only [dself, sum_sub_distrib]
      rw [hAtot]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [hN.2]
    · have e1 : ∑ c, (2 - dg (L' c) x) =
          ∑ c, (2 - dg (L c) x) - ∑ c, (if x ∈ A c then 1 else 0 : ℤ) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun c _ => by rw [dother c x (hne x hxM)]; ring
      rw [e1]
      have h3 := h.vertex x hxM
      rcases hfx : f ⟨x, hxM⟩ with _ | c₀
      · have h4 := hf1 ⟨x, hxM⟩
        rw [hfx] at h4
        simp only [w] at h4
        rw [sub_pos, div_lt_one hg0] at h4
        have h5 : ∑ c, (2 - dg (L c) x) < g := by exact_mod_cast h4
        have h6 : (0 : ℤ) ≤ ∑ c, (if x ∈ A c then 1 else 0 : ℤ) :=
          sum_nonneg fun c _ => by split_ifs <;> simp
        linarith
      · have h6 : (1 : ℤ) ≤ ∑ c, (if x ∈ A c then 1 else 0 : ℤ) := by
          have h7 : (if x ∈ A c₀ then 1 else 0 : ℤ) = 1 := by
            rw [ite_eq_left ((hA c₀ x).mpr ⟨hxM, hfx⟩)]
          exact h7.symm.trans_le (single_le_sum (f := fun c => (if x ∈ A c then 1 else 0 : ℤ))
            (fun c _ => by split_ifs <;> simp) (mem_univ c₀))
        linarith
  · -- sum
    intro c
    rw [sum_insert hu, dself, hsumA c M subset_rfl, h.sum, inter_eq_right.mpr (hAM c)]
    ring
  · -- comps
    intro c
    have := hAlb c
    linarith
  · -- loops
    have e1 : ∑ c, (g - 1 - (p c + 1 - #(A c))) = S - 2 * r + ∑ c, (#(A c) : ℤ) := by
      have : ∀ c, g - 1 - (p c + 1 - #(A c)) = (g - p c) - 2 + #(A c) := fun c => by ring
      simp only [this, sum_add_distrib, sum_sub_distrib, hS]
      simp
      ring
    rw [e1, hAtot]
    have h3 := hN.1
    nlinarith

/- With one vertex left, joining it to the ends of the paths closes them to Hamilton cycles. -/
private theorem PathState.finish {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    {M : Finset V} {L : Fin r → SimpleGraph V} {p : Fin r → ℤ} (h : PathState G r M 1 L p)
    {u : V} (hu : u ∉ M) (hM : insert u M = univ) (hG : ∀ x, x ≠ u → G.Adj x u) :
    ∃ C : Fin r → SimpleGraph V, (∀ c, (C c).Connected ∧ ∀ v, dg (C c) v = 2) ∧ (∀ c, C c ≤ G) ∧
      ∀ c c' x y, (C c).Adj x y → (C c').Adj x y → c = c' := by
  classical
  have hiso (c) : ∀ y, ¬ (L c).Adj u y := fun y hy => hu (h.supp c u y hy)
  have hterm (c x) : (0 : ℤ) ≤ 2 - dg (L c) x := by have := h.deg_le c x; omega
  have hp (c) : p c = 1 := by
    have h1 := h.loops
    have h2 : (1 - p c) ≤ ∑ c, (1 - p c) :=
      single_le_sum (f := fun c => 1 - p c) (fun c _ => by have := h.comps c; omega) (mem_univ c)
    have h3 := h.comps c
    linarith
  let A : Fin r → Finset V := fun c => {x ∈ M | dg (L c) x ≤ 1}
  have hAM (c) : A c ⊆ M := filter_subset _ _
  have hAu (c) : u ∉ A c := fun hc => hu (hAM c hc)
  have hval (c x) (hx : x ∈ M) : 2 - dg (L c) x = if x ∈ A c then 1 else 0 := by
    have h1 := h.vertex x hx
    have h2 : 2 - dg (L c) x ≤ ∑ c, (2 - dg (L c) x) :=
      single_le_sum (f := fun c => 2 - dg (L c) x) (fun c _ => hterm c x) (mem_univ c)
    have h3 := hterm c x
    simp only [A, mem_filter, hx, true_and]
    split_ifs with h4 <;> omega
  have hAcard (c) : (#(A c) : ℤ) = 2 := by
    have h1 := h.sum c
    rw [hp, sum_congr rfl fun x hx => hval c x hx, sum_ite_mem, inter_eq_right.mpr (hAM c)] at h1
    simpa using h1
  have hne' (x) (hx : x ∈ M) : x ≠ u := fun h' => hu (h' ▸ hx)
  have hall (x) (hx : x ≠ u) : x ∈ M := by
    have : x ∈ insert u M := hM ▸ mem_univ x
    exact (mem_insert.mp this).resolve_left hx
  have dself (c) : dg (addStar (L c) u (A c)) u = #(A c) := dg_addStar_self (hiso c) (hAu c)
  have dother (c x) (hx : x ≠ u) :
      dg (addStar (L c) u (A c)) x = dg (L c) x + if x ∈ A c then 1 else 0 :=
    (dg_addStar_of_ne (hiso c) hx).trans (by congr)
  refine ⟨fun c => addStar (L c) u (A c), fun c => ⟨?_, fun v => ?_⟩, ?_, ?_⟩
  · -- connected
    have hreach : ∀ x ∈ M, ∀ y ∈ M, (L c).Reachable x y := by
      intro x hx y hy
      by_contra hxy
      have h1 := h.comp c x hx
      have h2 := h.comp c y hy
      have h3 := h.sum c
      rw [hp] at h3
      have hdis : Disjoint ({z ∈ M | (L c).Reachable x z} : Finset V)
          {z ∈ M | (L c).Reachable y z} := by
        rw [disjoint_left]
        intro z hz hz'
        exact hxy ((mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm)
      have h4 : ∑ z ∈ ({z ∈ M | (L c).Reachable x z} ∪ {z ∈ M | (L c).Reachable y z} : Finset V),
          (2 - dg (L c) z) ≤ ∑ z ∈ M, (2 - dg (L c) z) :=
        sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) (filter_subset _ _))
          fun z _ _ => hterm c z
      rw [sum_union hdis] at h4
      linarith
    obtain ⟨a, ha⟩ : (A c).Nonempty := by
      rw [← card_pos]; have := hAcard c; omega
    have hu' : ∀ x, (addStar (L c) u (A c)).Reachable u x := by
      intro x
      rw [reachable_addStar_self (hiso c) (hAu c)]
      by_cases hx : x = u
      · exact .inl hx
      · exact .inr ⟨a, ha, hreach a (hAM c ha) x (hall x hx)⟩
    have : Nonempty V := ⟨u⟩
    exact ⟨fun x y => (hu' x).symm.trans (hu' y)⟩
  · by_cases hv : v = u
    · subst hv; rw [dself, hAcard]
    · rw [dother c v hv]
      have := hval c v (hall v hv)
      split_ifs at this ⊢ <;> omega
  · rintro c x y (hxy | ⟨rfl, -, hy⟩ | ⟨rfl, -, hx⟩)
    · exact h.le c hxy
    · exact (hG y hy).symm
    · exact hG x hx
  · have key : ∀ c c' x, x ∈ A c → x ∈ A c' → c = c' := by
      intro c c' x hx hx'
      by_contra hcc
      have h1 := h.vertex x (hAM c hx)
      have h2 : ∑ i ∈ ({c, c'} : Finset (Fin r)), (2 - dg (L i) x) ≤ ∑ c, (2 - dg (L c) x) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hterm i x
      rw [sum_pair hcc, hval c x (hAM c hx), hval c' x (hAM c hx)] at h2
      simp only [hx, hx', ite_true] at h2
      linarith
    rintro c c' x y (hxy | ⟨rfl, hy, hy'⟩ | ⟨rfl, hx, hx'⟩) (hxy' | ⟨h1, h3, h4⟩ | ⟨h1, h3, h4⟩)
    · exact h.disj c c' x y hxy hxy'
    · exact absurd (h1 ▸ hxy) (hiso c y)
    · exact absurd (h1 ▸ hxy.symm) (hiso c x)
    · exact absurd hxy' (hiso c' y)
    · exact key _ _ _ hy h3
    · exact absurd h1 hy'
    · exact absurd hxy'.symm (hiso c' x)
    · exact absurd h1 hx'
    · exact key _ _ _ hx h3

/-- A path state on `M` with parameter `n - #M` gives a packing of size `r` if `#M < n` and every
vertex outside `M` is universal. -/
theorem PathState.hasHamPacking {n : ℕ} {G : SimpleGraph (Fin n)} {r : ℕ} {M : Finset (Fin n)}
    {L : Fin r → SimpleGraph (Fin n)} {p : Fin r → ℤ} (h : PathState G r M (n - #M) L p)
    (hlt : #M < n) (hG : ∀ u ∉ M, ∀ x, x ≠ u → G.Adj x u) :
    HasHamPacking G r := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, n = #M + 1 + k := ⟨n - #M - 1, by omega⟩
  induction k generalizing M L p with
  | zero =>
    obtain ⟨u, hu⟩ : ∃ u, u ∉ M := by
      by_contra hno
      push Not at hno
      have : M = univ := eq_univ_of_forall hno
      rw [this, card_univ, Fintype.card_fin] at hlt
      omega
    have h1 : PathState G r M 1 L p := by
      have : (n : ℤ) - #M = 1 := by omega
      rwa [this] at h
    have hM : insert u M = univ := by
      refine eq_univ_of_card _ ?_
      rw [card_insert_of_notMem hu, Fintype.card_fin]
      omega
    obtain ⟨C, hC, hCG, hdis⟩ := h1.finish hu hM (hG u hu)
    refine ⟨C, fun c => isHamiltonian_of_connected (hC c).1 fun v => ?_, hCG, fun c c' hcc => ?_⟩
    · have h2 := (hC c).2 v
      unfold dg at h2
      have h3 : (C c).neighborSet v = ({y | (C c).Adj v y} : Finset (Fin n)) := by
        ext y; simp
      rw [h3, Set.ncard_coe_finset]
      exact_mod_cast h2
    · rw [SimpleGraph.disjoint_left]
      exact fun x y hx hy => hcc (hdis c c' x y hx hy)
  | succ k ih =>
    obtain ⟨u, hu⟩ : ∃ u, u ∉ M := by
      by_contra hno
      push Not at hno
      have : M = univ := eq_univ_of_forall hno
      rw [this, card_univ, Fintype.card_fin] at hlt
      omega
    obtain ⟨L', p', h'⟩ := h.step (by omega) hu (hG u hu)
    have hc : #(insert u M) = #M + 1 := card_insert_of_notMem hu
    refine ih (M := insert u M) (L := L') (p := p') ?_ (by omega)
      (fun v hv => hG v fun h' => hv (mem_insert_of_mem h')) (by omega)
    have : (n : ℤ) - #(insert u M) = n - #M - 1 := by rw [hc]; push_cast; ring
    rw [this]
    exact h'

end MathlibExt.GraphTheory.HamiltonCyclePacking
