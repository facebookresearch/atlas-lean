/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PushoutI
import Mathlib.Order.Extension.Linear

/-!
# Right orders on amalgamated free products of ordered groups (Kourovka Notebook Problem 15.34)

Suppose that groups `G i`, each with a linear order invariant under multiplication on both sides,
share a subgroup `H` on which all these orders agree. We prove that the free product of the `G i`
with amalgamated subgroup `H` has a linear order that is invariant under right multiplication and
extends the order of every `G i`. This answers a question of V. V. Bludov.

The shared subgroup is given by an ordered group `H` and strictly increasing homomorphisms
`φ i : H →* G i`, and the amalgamated free product is `Monoid.PushoutI φ`. The family of factors may
be infinite.

## Main results

* `MathlibExt.GroupTheory.exists_linearOrder_pushoutI`: the amalgamated free product has a
  right-invariant linear order that extends the orders of all the factors.
* `amalgamOfOrderedGroupsRightOrderable_holds`: the amalgamated free product is right-orderable.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 15.34 (V. V. Bludov)
(not read; unverified).
UnsolvedMath record UM-00701122 (`KOU-15.34`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory

/-! ### Linear orders invariant under an ordered group -/

section Equivariant

variable {S Ω : Type*} [Group S] [LinearOrder S] [MulLeftMono S] [MulAction S Ω]

/-- Equivariant Szpilrajn theorem: let an ordered group `S` act on `Ω`, and let `r` be an
`S`-invariant partial order on `Ω` with `x ≤ s • x` for `1 ≤ s`. Then `r` extends to an
`S`-invariant linear order. -/
private theorem exists_isLinearOrder_smul (r : Ω → Ω → Prop) [hr : IsPartialOrder Ω r]
    (hsmul : ∀ (s : S) x y, r x y → r (s • x) (s • y)) (hone : ∀ (s : S) x, 1 ≤ s → r x (s • x)) :
    ∃ t : Ω → Ω → Prop, IsLinearOrder Ω t ∧ r ≤ t ∧ ∀ (s : S) x y, t x y → t (s • x) (s • y) := by
  let 𝒮 : Set (Ω → Ω → Prop) :=
    {t | IsPartialOrder Ω t ∧ ∀ (s : S) x y, t x y → t (s • x) (s • y)}
  have h𝒮 : ∀ c, c ⊆ 𝒮 → IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ 𝒮, ∀ z ∈ c, z ≤ ub := by
    intro c hc hchain u hu
    have hpair : ∀ {x y z w}, sSup c x y → sSup c z w → ∃ v ∈ c, v x y ∧ v z w := by
      intro x y z w hxy hzw
      rw [binary_relation_sSup_iff] at hxy hzw
      obtain ⟨v₁, hv₁, h₁⟩ := hxy
      obtain ⟨v₂, hv₂, h₂⟩ := hzw
      rcases hchain.total hv₁ hv₂ with h | h
      · exact ⟨v₂, hv₂, h _ _ h₁, h₂⟩
      · exact ⟨v₁, hv₁, h₁, h _ _ h₂⟩
    refine ⟨sSup c, ⟨{ refl := ?_, trans := ?_, antisymm := ?_ }, ?_⟩, fun z hz => le_sSup hz⟩
    · exact fun x => (binary_relation_sSup_iff _).2 ⟨u, hu, (hc hu).1.refl x⟩
    · intro x y z hxy hyz
      obtain ⟨v, hv, h₁, h₂⟩ := hpair hxy hyz
      exact (binary_relation_sSup_iff _).2 ⟨v, hv, (hc hv).1.trans _ _ _ h₁ h₂⟩
    · intro x y hxy hyx
      obtain ⟨v, hv, h₁, h₂⟩ := hpair hxy hyx
      exact (hc hv).1.antisymm _ _ h₁ h₂
    · intro s x y hxy
      obtain ⟨v, hv, h⟩ := (binary_relation_sSup_iff _).1 hxy
      exact (binary_relation_sSup_iff _).2 ⟨v, hv, (hc hv).2 s x y h⟩
  obtain ⟨t, hrt, ht⟩ := zorn_le_nonempty₀ 𝒮 h𝒮 r ⟨hr, hsmul⟩
  obtain ⟨htp, hts⟩ := ht.prop
  refine ⟨t, { refl := htp.refl, trans := htp.trans, antisymm := htp.antisymm, total := ?_ },
    hrt, hts⟩
  intro a b
  by_contra! hab
  -- If `a` and `b` are incomparable, all the relations `s • a ≤ s • b` can be added to `t`.
  let t' : Ω → Ω → Prop := fun x y => t x y ∨ ∃ s : S, t x (s • a) ∧ t (s • b) y
  have mono : ∀ (s s' : S) x, s ≤ s' → t (s • x) (s' • x) := fun s s' x h => by
    simpa [smul_smul] using hts s _ _ (hrt _ _ (hone (s⁻¹ * s') x (by simpa using h)))
  have key : ∀ s s' : S, t (s • b) (s' • a) → s < s' := by
    intro s s' h
    by_contra! hle
    exact hab.2 (by simpa using hts s⁻¹ _ _ (htp.trans _ _ _ h (mono s' s a hle)))
  have ht' : t' ∈ 𝒮 := by
    refine ⟨{ refl := fun x => Or.inl (htp.refl x), trans := ?_, antisymm := ?_ }, ?_⟩
    · rintro x y z (hxy | ⟨s, hxs, hsy⟩) (hyz | ⟨s', hys, hsz⟩)
      · exact Or.inl (htp.trans _ _ _ hxy hyz)
      · exact Or.inr ⟨s', htp.trans _ _ _ hxy hys, hsz⟩
      · exact Or.inr ⟨s, hxs, htp.trans _ _ _ hsy hyz⟩
      · have h := key s s' (htp.trans _ _ _ hsy hys)
        exact Or.inr ⟨s, hxs, htp.trans _ _ _ (mono s s' b h.le) hsz⟩
    · rintro x y (hxy | ⟨s, hxs, hsy⟩) (hyx | ⟨s', hys, hsx⟩)
      · exact htp.antisymm _ _ hxy hyx
      · exact absurd (key s' s' (htp.trans _ _ _ hsx (htp.trans _ _ _ hxy hys))) (lt_irrefl _)
      · exact absurd (key s s (htp.trans _ _ _ hsy (htp.trans _ _ _ hyx hxs))) (lt_irrefl _)
      · exact absurd (key s s' (htp.trans _ _ _ hsy hys))
          (key s' s (htp.trans _ _ _ hsx hxs)).not_gt
    · rintro s x y (hxy | ⟨s', hxs, hsy⟩)
      · exact Or.inl (hts s _ _ hxy)
      · exact Or.inr ⟨s * s', by simpa [mul_smul] using hts s _ _ hxs,
          by simpa [mul_smul] using hts s _ _ hsy⟩
  have hmax := ht.eq_of_le ht' fun _ _ => Or.inl
  exact hab.1 (hmax ▸ Or.inr ⟨1, by simpa using htp.refl a, by simpa using htp.refl b⟩)

variable [MulRightMono S]

/-- Let an ordered group `S` act freely on `Ω`, let `B ⊆ Ω` be `S`-invariant, and let `E` be an
antisymmetric `S`-invariant relation on `Ω` such that `E z w` implies `E z (s • w)` for `1 ≤ s`.
Suppose that `E z w` and `E w v` imply `E z v`, except possibly when `w ∈ B` and `z, v ∉ B`. Then
`E` extends to an `S`-invariant linear order on `Ω` with `z ≤ s • z` for `1 ≤ s`. -/
private theorem exists_isLinearOrder_smul_of_almost_trans (B : Set Ω) (E : Ω → Ω → Prop)
    (hfree : ∀ (s : S) (z : Ω), s • z = z → s = 1) (hB : ∀ (s : S), ∀ z ∈ B, s • z ∈ B)
    (hE : ∀ (s : S) z w, E z w → E (s • z) (s • w))
    (hup : ∀ (s : S) z w, 1 ≤ s → E z w → E z (s • w))
    (htrans : ∀ z w v, E z w → E w v → (w ∈ B → z ∈ B ∨ v ∈ B) → E z v)
    (hanti : ∀ z w, E z w → E w z → z = w) :
    ∃ t : Ω → Ω → Prop, IsLinearOrder Ω t ∧ (∀ (s : S) z w, t z w → t (s • z) (s • w)) ∧
      (∀ (s : S) z, 1 ≤ s → t z (s • z)) ∧ ∀ z w, E z w → t z w := by
  have hdown : ∀ (s : S) z w, 1 ≤ s → E (s • z) w → E z w := fun s z w hs h => by
    simpa using hE s⁻¹ _ _ (hup s _ _ hs h)
  -- `F` adds to `E` the comparisons through a point of `B`.
  let F : Ω → Ω → Prop := fun z w => E z w ∨ ∃ b ∈ B, E z b ∧ E b w
  have hFup : ∀ (s : S) z w, 1 ≤ s → F z w → F z (s • w) := by
    rintro s z w hs (h | ⟨b, hb, h, h'⟩)
    · exact Or.inl (hup s _ _ hs h)
    · exact Or.inr ⟨b, hb, h, hup s _ _ hs h'⟩
  have hFdown : ∀ (s : S) z w, 1 ≤ s → F (s • z) w → F z w := by
    rintro s z w hs (h | ⟨b, hb, h, h'⟩)
    · exact Or.inl (hdown s _ _ hs h)
    · exact Or.inr ⟨b, hb, hdown s _ _ hs h, h'⟩
  have hFtrans : ∀ z w v, F z w → F w v → F z v := by
    rintro z w v (h | ⟨b, hb, h₁, h₂⟩) (h' | ⟨b', hb', h₁', h₂'⟩)
    · by_cases hw : w ∈ B
      · exact Or.inr ⟨w, hw, h, h'⟩
      · exact Or.inl (htrans _ _ _ h h' (absurd · hw))
    · exact Or.inr ⟨b', hb', htrans _ _ _ h h₁' fun _ => Or.inr hb', h₂'⟩
    · exact Or.inr ⟨b, hb, h₁, htrans _ _ _ h₂ h' fun _ => Or.inl hb⟩
    · exact Or.inr ⟨b', hb', htrans _ _ _ h₁ (htrans _ _ _ h₂ h₁' fun _ => Or.inl hb)
        fun _ => Or.inr hb', h₂'⟩
  have hFanti : ∀ z w, F z w → F w z → z = w := by
    have aux : ∀ z w, E z w → (∃ b ∈ B, E w b ∧ E b z) → z = w := by
      rintro z w h ⟨b, hb, h₁, h₂⟩
      rw [hanti z b (htrans _ _ _ h h₁ fun _ => Or.inr hb) h₂,
        hanti w b h₁ (htrans _ _ _ h₂ h fun _ => Or.inl hb)]
    rintro z w (h | ⟨b, hb, h₁, h₂⟩) (h' | ⟨b', hb', h₁', h₂'⟩)
    · exact hanti _ _ h h'
    · exact aux _ _ h ⟨b', hb', h₁', h₂'⟩
    · exact (aux _ _ h' ⟨b, hb, h₁, h₂⟩).symm
    · obtain rfl : b = b' := hanti _ _ (htrans _ _ _ h₂ h₁' fun _ => Or.inl hb)
        (htrans _ _ _ h₂' h₁ fun _ => Or.inl hb')
      rw [hanti _ _ h₁ h₂', hanti _ _ h₁' h₂]
  let P : Ω → Ω → Prop := fun z w => F z w ∨ ∃ s : S, 1 ≤ s ∧ s • z = w
  have hP : IsPartialOrder Ω P := by
    refine { refl := fun z => Or.inr ⟨1, le_rfl, one_smul _ z⟩, trans := ?_, antisymm := ?_ }
    · rintro z w v (h | ⟨s, hs, rfl⟩) (h' | ⟨s', hs', rfl⟩)
      · exact Or.inl (hFtrans _ _ _ h h')
      · exact Or.inl (hFup _ _ _ hs' h)
      · exact Or.inl (hFdown _ _ _ hs h')
      · exact Or.inr ⟨s' * s, one_le_mul hs' hs, mul_smul _ _ _⟩
    · rintro z w (h | ⟨s, hs, rfl⟩) (h' | ⟨s', hs', h'⟩)
      · exact hFanti _ _ h h'
      · subst h'
        exact (hFanti _ _ (hFup s' _ _ hs' (hFdown s' _ _ hs' h)) h).symm
      · exact hFanti _ _ (hFup s _ _ hs (hFdown s _ _ hs h')) h'
      · have h₁ : s' * s = 1 := hfree _ z (by rw [mul_smul, h'])
        have h₂ : s' = 1 := le_antisymm (h₁ ▸ le_mul_of_one_le_right' hs) hs'
        rw [h₂, one_mul] at h₁
        rw [h₁, one_smul]
  obtain ⟨t, ht, hPt, hts⟩ := exists_isLinearOrder_smul (S := S) P (by
      rintro s z w ((h | ⟨b, hb, h, h'⟩) | ⟨s', hs', rfl⟩)
      · exact Or.inl (Or.inl (hE s _ _ h))
      · exact Or.inl (Or.inr ⟨s • b, hB s b hb, hE s _ _ h, hE s _ _ h'⟩)
      · exact Or.inr ⟨s * s' * s⁻¹, by simpa using hs', by simp [smul_smul]⟩)
    fun s z hs => Or.inr ⟨s, hs, rfl⟩
  exact ⟨t, ht, hts, fun s z hs => hPt _ _ (Or.inr ⟨s, hs, rfl⟩),
    fun z w h => hPt _ _ (Or.inl (Or.inl h))⟩

/-- Let an ordered group `S` act freely on `Ω`, let `X ⊆ Ω`, and let `r` be a linear order on `Ω`
that is `S`-invariant and satisfies `x ≤ s • x` for `1 ≤ s` as long as all points involved lie in
`X`. Suppose that for each `x ∈ X` either the whole orbit of `x` lies in `X`, or every `s` with
`s • x ∈ X` maps `X` into itself. Then some linear order on `Ω` that agrees with `r` on `X` has
these two properties on all of `Ω`. -/
private theorem exists_isLinearOrder_smul_of_partial (X : Set Ω) (r : Ω → Ω → Prop)
    [hr : IsLinearOrder Ω r] (hfree : ∀ (s : S) (x : Ω), s • x = x → s = 1)
    (hsmul : ∀ (s : S), ∀ x ∈ X, ∀ y ∈ X, s • x ∈ X → s • y ∈ X → r x y → r (s • x) (s • y))
    (hone : ∀ (s : S), ∀ x ∈ X, s • x ∈ X → 1 ≤ s → r x (s • x))
    (hX : ∀ x ∈ X, (∀ s : S, s • x ∈ X) ∨ ∀ s : S, s • x ∈ X → ∀ y ∈ X, s • y ∈ X) :
    ∃ t : Ω → Ω → Prop, IsLinearOrder Ω t ∧ (∀ (s : S) x y, t x y → t (s • x) (s • y)) ∧
      (∀ (s : S) x, 1 ≤ s → t x (s • x)) ∧ ∀ x ∈ X, ∀ y ∈ X, r x y → t x y := by
  have rtrans := hr.trans
  have move : ∀ (s s' : S) z w, s • z ∈ X → s • w ∈ X → s' • z ∈ X → s' • w ∈ X →
      r (s • z) (s • w) → r (s' • z) (s' • w) := by
    intro s s' z w h₁ h₂ h₃ h₄ h
    simpa [smul_smul] using hsmul (s' * s⁻¹) _ h₁ _ h₂ (by simpa [smul_smul] using h₃)
      (by simpa [smul_smul] using h₄) h
  have mono : ∀ (s s' : S) z, s • z ∈ X → s' • z ∈ X → s ≤ s' → r (s • z) (s' • z) := by
    intro s s' z h₁ h₂ h
    simpa [smul_smul] using hone (s' * s⁻¹) _ h₁ (by simpa [smul_smul] using h₂) (by simpa using h)
  let B : Set Ω := {b | ∀ s : S, s • b ∈ X}
  let E : Ω → Ω → Prop := fun z w =>
    ∃ s s' : S, s' ≤ s ∧ s • z ∈ X ∧ s' • w ∈ X ∧ r (s • z) (s' • w)
  have lower : ∀ z, ∀ b ∈ B, E z b → ∀ s : S, s • z ∈ X → r (s • z) (s • b) := by
    rintro z b hb ⟨u, u', hu, hz, -, h⟩ s hs
    exact move u s z b hz (hb u) hs (hb s) (rtrans _ _ _ h (mono _ _ b (hb u') (hb u) hu))
  have upper : ∀ z, ∀ b ∈ B, E b z → ∀ s : S, s • z ∈ X → r (s • b) (s • z) := by
    rintro z b hb ⟨u, u', hu, -, hz, h⟩ s hs
    exact move u' s b z (hb u') hz (hb s) hs (rtrans _ _ _ (mono _ _ b (hb u') (hb u) hu) h)
  -- Outside `B`, two elements `s`, `u` taking `w` into `X` differ by one that preserves `X`.
  have shift : ∀ z w, w ∉ B → ∀ s s' u : S, s' ≤ s → s • z ∈ X → s' • w ∈ X → u • w ∈ X →
      r (s • z) (s' • w) → ∃ v, u ≤ v ∧ v • z ∈ X ∧ r (v • z) (u • w) := by
    intro z w hw s s' u hs hz hw' hu h
    have hu' : (u * s'⁻¹) • s' • w ∈ X := by simpa [smul_smul] using hu
    rcases hX _ hw' with h' | h'
    · exact absurd (fun v => by simpa [smul_smul] using h' (v * s'⁻¹)) hw
    · refine ⟨u * s'⁻¹ * s, ?_, by simpa [mul_smul] using h' _ hu' _ hz, ?_⟩
      · calc u = u * s'⁻¹ * s' := by simp
          _ ≤ u * s'⁻¹ * s := by gcongr
      · simpa [mul_smul] using hsmul _ _ hz _ hw' (h' _ hu' _ hz) hu' h
  obtain ⟨t, ht, hts, htone, hEt⟩ := exists_isLinearOrder_smul_of_almost_trans (S := S) B E hfree
    (fun s b hb u => by simpa [smul_smul] using hb (u * s))
    (by
      rintro v z w ⟨s, s', hs, hz, hw, h⟩
      refine ⟨s * v⁻¹, s' * v⁻¹, by gcongr, ?_, ?_, ?_⟩ <;> simpa [smul_smul])
    (by
      rintro v z w hv ⟨s, s', hs, hz, hw, h⟩
      refine ⟨s, s' * v⁻¹, le_trans (by simpa using hv) hs, hz, ?_, ?_⟩ <;> simpa [smul_smul])
    (by
      intro z w v h h' hB
      by_cases hw : w ∈ B
      · obtain ⟨s, -, -, hz, -, -⟩ := id h
        obtain ⟨-, s', -, -, hv, -⟩ := id h'
        rcases hB hw with hB | hB
        · exact ⟨s', s', le_rfl, hB s', hv,
            rtrans _ _ _ (lower _ _ hw h s' (hB s')) (upper _ _ hw h' s' hv)⟩
        · exact ⟨s, s, le_rfl, hz, hB s,
            rtrans _ _ _ (lower _ _ hw h s hz) (upper _ _ hw h' s (hB s))⟩
      · obtain ⟨s, s', hs, hz, hw', h⟩ := h
        obtain ⟨u, u', hu, hw'', hv, h'⟩ := h'
        obtain ⟨v', hv', hz', h''⟩ := shift z w hw s s' u hs hz hw' hw'' h
        exact ⟨v', u', hu.trans hv', hz', hv, rtrans _ _ _ h'' h'⟩)
    (by
      intro z w h h'
      by_cases hw : w ∈ B
      · obtain ⟨s, -, -, hz, -, -⟩ := id h
        exact smul_left_cancel s (hr.antisymm _ _ (lower _ _ hw h s hz) (upper _ _ hw h' s hz))
      · obtain ⟨s, s', hs, hz, hw', h⟩ := h
        obtain ⟨u, u', hu, hw'', hz', h'⟩ := h'
        obtain ⟨v, hv, hz'', h''⟩ := shift z w hw s s' u hs hz hw' hw'' h
        have h₁ := mono u' v z hz' hz'' (hu.trans hv)
        have h₂ : u' • z = v • z := hr.antisymm _ _ h₁ (rtrans _ _ _ h'' h')
        have h₃ : v = u' := by
          simpa [inv_mul_eq_one, eq_comm] using hfree (v⁻¹ * u') z (by rw [mul_smul, h₂]; simp)
        have h₄ : u = u' := le_antisymm (hv.trans h₃.le) hu
        subst h₃ h₄
        exact smul_left_cancel u (hr.antisymm _ _ h'' h'))
  exact ⟨t, ht, hts, htone, fun x hx y hy h =>
    hEt _ _ ⟨1, 1, le_rfl, by simpa using hx, by simpa using hy, by simpa using h⟩⟩

/-- Let an ordered group `S` act freely on `Ω`, and let `Z i ⊆ Ω` be `S`-invariant sets that all
contain the `S`-invariant set `X` and meet pairwise in `X`. Let `t i` be `S`-invariant linear orders
on `Ω` with `x ≤ s • x` for `1 ≤ s` that agree with one another on `X`. Then some linear order on
`Ω` with the same two properties agrees with `t i` on `Z i` for every `i`. -/
private theorem exists_isLinearOrder_smul_glue {ι : Type*} (X : Set Ω) (Z : ι → Set Ω)
    (t : ι → Ω → Ω → Prop) [ht : ∀ i, IsLinearOrder Ω (t i)]
    (hfree : ∀ (s : S) (x : Ω), s • x = x → s = 1) (hXZ : ∀ i, X ⊆ Z i)
    (hZ : ∀ i j, i ≠ j → Z i ∩ Z j ⊆ X) (hXS : ∀ (s : S), ∀ x ∈ X, s • x ∈ X)
    (hZS : ∀ i (s : S), ∀ x ∈ Z i, s • x ∈ Z i)
    (htX : ∀ i j, ∀ x ∈ X, ∀ y ∈ X, t i x y → t j x y)
    (htS : ∀ i (s : S) x y, t i x y → t i (s • x) (s • y))
    (htone : ∀ i (s : S) x, 1 ≤ s → t i x (s • x)) :
    ∃ r : Ω → Ω → Prop, IsLinearOrder Ω r ∧ (∀ (s : S) x y, r x y → r (s • x) (s • y)) ∧
      (∀ (s : S) x, 1 ≤ s → r x (s • x)) ∧ ∀ i, ∀ x ∈ Z i, ∀ y ∈ Z i, t i x y → r x y := by
  obtain ⟨r, hr, hrS, hrone, hEr⟩ := exists_isLinearOrder_smul_of_almost_trans (S := S) X
    (fun z w => ∃ i, z ∈ Z i ∧ w ∈ Z i ∧ t i z w) hfree hXS
    (fun s z w ⟨i, hz, hw, h⟩ => ⟨i, hZS i s z hz, hZS i s w hw, htS i s z w h⟩)
    (fun s z w hs ⟨i, hz, hw, h⟩ =>
      ⟨i, hz, hZS i s w hw, (ht i).trans _ _ _ h (htone i s w hs)⟩)
    (by
      rintro z w v ⟨i, hz, hw, h⟩ ⟨j, hw', hv, h'⟩ hX
      by_cases hij : i = j
      · subst hij
        exact ⟨i, hz, hv, (ht i).trans _ _ _ h h'⟩
      · have hwX := hZ i j hij ⟨hw, hw'⟩
        rcases hX hwX with hX | hX
        · exact ⟨j, hXZ j hX, hv, (ht j).trans _ _ _ (htX i j _ hX _ hwX h) h'⟩
        · exact ⟨i, hz, hXZ i hX, (ht i).trans _ _ _ h (htX j i _ hwX _ hX h')⟩)
    (by
      rintro z w ⟨i, hz, hw, h⟩ ⟨j, hw', hz', h'⟩
      by_cases hij : i = j
      · subst hij
        exact (ht i).antisymm _ _ h h'
      · exact (ht i).antisymm _ _ h
          (htX j i _ (hZ i j hij ⟨hw, hw'⟩) _ (hZ i j hij ⟨hz, hz'⟩) h'))
  exact ⟨r, hr, hrS, hrone, fun i x hx y hy h => hEr _ _ ⟨i, hx, hy, h⟩⟩

end Equivariant

/-! ### Normal words in an amalgamated product -/

section NormalWord

open Monoid Monoid.PushoutI Monoid.PushoutI.NormalWord

variable {ι : Type*} {G : ι → Type*} {H : Type*} [∀ i, Group (G i)] [Group H]
  {φ : ∀ i, H →* G i} {d : Transversal φ} [DecidableEq ι]

section Length

variable [∀ i, DecidableEq (G i)] {i : ι}

private theorem apply_smul (h : H) (x : NormalWord d) : φ i h • x = h • x := by
  rw [← of_smul_eq_smul, of_apply_eq_base, base_smul_eq_smul]

private theorem length_smul_of_mem {g : G i} (hg : g ∈ (φ i).range) (x : NormalWord d) :
    (g • x).toList.length = x.toList.length := by
  obtain ⟨h, rfl⟩ := hg
  rw [apply_smul, base_smul_def']

private theorem length_smul_of_notMem {g : G i} (hg : g ∉ (φ i).range) {x : NormalWord d}
    (hx : x.fstIdx ≠ some i) : (g • x).toList.length = x.toList.length + 1 := by
  rw [← of_smul_eq_smul, ← cons_eq_smul g x hx hg]
  simp [cons, CoprodI.Word.cons]

/-- A normal word whose first letter is in `G i` is obtained from a normal word whose first letter
is not in `G i` by the action of an element of `G i` outside the amalgamated subgroup. -/
private theorem exists_smul_eq_of_fstIdx_eq {x : NormalWord d} (hx : x.fstIdx = some i) :
    ∃ (g : G i) (y : NormalWord d), g ∉ (φ i).range ∧ y.fstIdx ≠ some i ∧ g • y = x := by
  induction x using consRecOn with
  | empty => simp [CoprodI.Word.fstIdx] at hx
  | cons j g y hy _ hg _ _ =>
    obtain rfl : j = i := by simpa [CoprodI.Word.fstIdx, cons, CoprodI.Word.cons] using hx
    exact ⟨g, y, hg, hy, by rw [cons_eq_smul, of_smul_eq_smul]⟩
  | base h y _ ih =>
    obtain ⟨g, z, hg, hz, rfl⟩ := ih (by simpa [base_smul_def] using hx)
    have hh : φ i h ∈ (φ i).range := ⟨h, rfl⟩
    exact ⟨φ i h * g, z, by rwa [Subgroup.mul_mem_cancel_left _ hh], hz,
      by rw [mul_smul, apply_smul, base_smul_eq_smul]⟩

private theorem length_smul_le {x : NormalWord d} (hx : x.fstIdx = some i) (g : G i) :
    (g • x).toList.length ≤ x.toList.length := by
  obtain ⟨g', y, hg', hy, rfl⟩ := exists_smul_eq_of_fstIdx_eq hx
  rw [smul_smul, length_smul_of_notMem hg' hy]
  by_cases hg : g * g' ∈ (φ i).range
  · rw [length_smul_of_mem hg]
    exact Nat.le_succ _
  · rw [length_smul_of_notMem hg hy]

private theorem exists_length_smul_lt {x : NormalWord d} (hx : x.fstIdx = some i) :
    ∃ g : G i, (g • x).toList.length < x.toList.length := by
  obtain ⟨g, y, hg, hy, rfl⟩ := exists_smul_eq_of_fstIdx_eq hx
  exact ⟨g⁻¹, by rw [inv_smul_smul, length_smul_of_notMem hg hy]; exact Nat.lt_succ_self _⟩

end Length

variable [∀ i, LinearOrder (G i)]

/-- A linear order `r` on normal words is good for a set `X` of words if it is invariant under the
action of every `G i` and satisfies `x ≤ g • x` for `1 ≤ g`, as long as all words involved are in
`X`. -/
private structure IsGoodOn (r : NormalWord d → NormalWord d → Prop) (X : Set (NormalWord d)) :
    Prop where
  isLinearOrder : IsLinearOrder _ r
  smul : ∀ i (g : G i), ∀ x ∈ X, ∀ y ∈ X, g • x ∈ X → g • y ∈ X → r x y → r (g • x) (g • y)
  le_smul : ∀ i (g : G i), ∀ x ∈ X, g • x ∈ X → 1 ≤ g → r x (g • x)

variable [∀ i, MulLeftMono (G i)] [∀ i, MulRightMono (G i)] [LinearOrder H] [MulLeftMono H]
  [MulRightMono H]

/-- A linear order that is good for the words with fewer than `n` letters agrees on these words with
one that is good for the words with at most `n` letters. -/
private theorem IsGoodOn.exists_succ [Nonempty ι] (hφ : ∀ i, StrictMono (φ i))
    {r : NormalWord d → NormalWord d → Prop} {n : ℕ} (h : IsGoodOn r {x | x.toList.length < n}) :
    ∃ r', IsGoodOn r' {x : NormalWord d | x.toList.length < n + 1} ∧
      ∀ x y : NormalWord d, x.toList.length < n → y.toList.length < n → r x y → r' x y := by
  have hinj : ∀ i, Function.Injective (φ i) := fun i => (hφ i).injective
  have hfree : ∀ i (g : G i) (x : NormalWord d), g • x = x → g = 1 := fun i g x hgx =>
    of_injective hinj i (by simpa using congrArg NormalWord.prod hgx)
  have hfreeH : ∀ (h : H) (x : NormalWord d), h • x = x → h = 1 := fun h x hhx =>
    base_injective hinj (by simpa using congrArg NormalWord.prod hhx)
  obtain ⟨hr, hsmul, hone⟩ := h
  let X : Set (NormalWord d) := {x | x.toList.length < n}
  let Z : ι → Set (NormalWord d) := fun i => {x | ∃ g : G i, g • x ∈ X}
  have hZG : ∀ i (g : G i), ∀ x ∈ Z i, g • x ∈ Z i := by
    rintro i g x ⟨g', hg'⟩
    exact ⟨g' * g⁻¹, by simpa [smul_smul] using hg'⟩
  have hXZ : ∀ i, X ⊆ Z i := fun i x hx => ⟨1, by simpa using hx⟩
  -- Extend the order from `X` to `Z i`, compatibly with `G i`, for every `i`.
  choose t ht hts htone hrt using fun i =>
    exists_isLinearOrder_smul_of_partial (S := G i) X r (hfree i) (hsmul i) (hone i) (by
      intro x hx
      by_cases hxi : x.fstIdx = some i
      · exact Or.inl fun g => (length_smul_le hxi g).trans_lt hx
      by_cases hn : x.toList.length + 1 < n
      · refine Or.inl fun g => ?_
        by_cases hg : g ∈ (φ i).range
        · exact (length_smul_of_mem hg x).trans_lt hx
        · exact (length_smul_of_notMem hg hxi).trans_lt hn
      · refine Or.inr fun g hgx y hy => ?_
        have hg : g ∈ (φ i).range := by
          by_contra hg
          exact hn ((length_smul_of_notMem hg hxi).symm.trans_lt hgx)
        exact (length_smul_of_mem hg y).trans_lt hy)
  have htt : ∀ i j, ∀ x ∈ X, ∀ y ∈ X, t i x y → t j x y := by
    intro i j x hx y hy hxy
    rcases hr.total x y with h | h
    · exact hrt j x hx y hy h
    · exact (ht i).antisymm _ _ hxy (hrt i y hy x hx h) ▸ (ht j).refl x
  -- Glue these orders together, compatibly with `H`.
  obtain ⟨r', hr', hrs', hrone', htr'⟩ := exists_isLinearOrder_smul_glue (S := H) X Z t hfreeH hXZ
    (by
      rintro i j hij x ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩
      by_contra hx
      have aux : ∀ k (u : G k), u • x ∈ X → x.fstIdx = some k := by
        intro k u hu
        by_contra hxk
        apply hx
        by_cases hu' : u ∈ (φ k).range
        · exact (length_smul_of_mem hu' x).symm.trans_lt hu
        · exact (Nat.lt_succ_self _).trans ((length_smul_of_notMem hu' hxk).symm.trans_lt hu)
      exact hij (Option.some_injective _ ((aux i g hg).symm.trans (aux j g' hg'))))
    (fun h x hx => hx) (fun i h x hx => apply_smul (i := i) h x ▸ hZG i _ x hx) htt
    (fun i h x y hxy => by simpa only [apply_smul] using hts i (φ i h) x y hxy)
    (fun i h x hh => by
      simpa only [apply_smul] using htone i (φ i h) x (by simpa using (hφ i).monotone hh))
  have hrt' : ∀ i, ∀ x ∈ Z i, ∀ y ∈ Z i, r' x y → t i x y := by
    intro i x hx y hy hxy
    rcases (ht i).total x y with h | h
    · exact h
    · exact hr'.antisymm _ _ hxy (htr' i y hy x hx h) ▸ (ht i).refl x
  have hmem : ∀ i (g : G i) (x : NormalWord d), g ∉ (φ i).range → x.toList.length < n + 1 →
      (g • x).toList.length < n + 1 → x ∈ Z i := by
    intro i g x hg hx hgx
    by_cases hxi : x.fstIdx = some i
    · obtain ⟨g', hg'⟩ := exists_length_smul_lt hxi
      exact ⟨g', hg'.trans_le (Nat.lt_succ_iff.1 hx)⟩
    · rw [length_smul_of_notMem hg hxi] at hgx
      exact hXZ i (Nat.lt_of_succ_lt_succ hgx)
  refine ⟨r', ⟨hr', ?_, ?_⟩, ?_⟩
  · intro i g x hx y hy hgx hgy hxy
    by_cases hg : g ∈ (φ i).range
    · obtain ⟨h, rfl⟩ := hg
      simpa only [apply_smul] using hrs' h x y hxy
    · have hxZ := hmem i g x hg hx hgx
      have hyZ := hmem i g y hg hy hgy
      exact htr' i _ (hZG i g x hxZ) _ (hZG i g y hyZ) (hts i g x y (hrt' i x hxZ y hyZ hxy))
  · intro i g x hx hgx hg1
    by_cases hg : g ∈ (φ i).range
    · obtain ⟨h, rfl⟩ := hg
      rw [apply_smul]
      exact hrone' h x (by rwa [← (hφ i).le_iff_le, map_one])
    · have hxZ := hmem i g x hg hx hgx
      exact htr' i _ hxZ _ (hZG i g x hxZ) (htone i g x hg1)
  · intro x y hx hy hxy
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact htr' i x (hXZ i hx) y (hXZ i hy) (hrt i x hx y hy hxy)

/-- Some linear order on normal words is invariant under the action of every `G i` and satisfies
`x ≤ g • x` for all `1 ≤ g` in `G i`. -/
private theorem exists_isGoodOn_univ [Nonempty ι] (hφ : ∀ i, StrictMono (φ i)) :
    ∃ r : NormalWord d → NormalWord d → Prop, IsGoodOn r Set.univ := by
  have step := fun n (r : NormalWord d → NormalWord d → Prop) h =>
    IsGoodOn.exists_succ (n := n) (r := r) hφ h
  choose! next hnext hnext' using step
  obtain ⟨r₀, hr₀, -⟩ := @extend_partialOrder (NormalWord d) Eq
    { refl := fun _ => rfl, trans := fun _ _ _ => Eq.trans, antisymm := fun _ _ h _ => h }
  let f : ℕ → NormalWord d → NormalWord d → Prop := Nat.rec r₀ next
  have hf : ∀ n, IsGoodOn (f n) {x | x.toList.length < n} := by
    intro n
    induction n with
    | zero => exact ⟨hr₀, by simp, by simp⟩
    | succ n ih => exact hnext n _ ih
  have hle : ∀ {m n}, m ≤ n → ∀ {x y : NormalWord d}, x.toList.length < m → y.toList.length < m →
      f m x y → f n x y := by
    intro m n hmn x y hx hy h
    induction n, hmn using Nat.le_induction with
    | base => exact h
    | succ n hmn ih => exact hnext' n _ (hf n) x y (hx.trans_le hmn) (hy.trans_le hmn) ih
  refine ⟨fun x y => ∃ n, x.toList.length < n ∧ y.toList.length < n ∧ f n x y,
    { refl := ?_, trans := ?_, antisymm := ?_, total := ?_ }, ?_, ?_⟩
  · exact fun x => ⟨_, Nat.lt_succ_self _, Nat.lt_succ_self _,
      (hf (x.toList.length + 1)).isLinearOrder.refl x⟩
  · rintro x y z ⟨m, hx, hy, h⟩ ⟨n, hy', hz, h'⟩
    exact ⟨max m n, by omega, by omega, (hf _).isLinearOrder.trans _ _ _
      (hle (le_max_left _ _) hx hy h) (hle (le_max_right _ _) hy' hz h')⟩
  · rintro x y ⟨m, hx, hy, h⟩ ⟨n, hy', hx', h'⟩
    exact (hf (max m n)).isLinearOrder.antisymm _ _
      (hle (le_max_left _ _) hx hy h) (hle (le_max_right _ _) hy' hx' h')
  · intro x y
    let n := max x.toList.length y.toList.length + 1
    exact ((hf n).isLinearOrder.total x y).imp (fun h => ⟨n, by omega, by omega, h⟩)
      fun h => ⟨n, by omega, by omega, h⟩
  · rintro i g x - y - - - ⟨n, hx, hy, h⟩
    let m := max n (max (g • x).toList.length (g • y).toList.length + 1)
    have hnm : n ≤ m := le_max_left _ _
    have hgx : (g • x).toList.length < m := by omega
    have hgy : (g • y).toList.length < m := by omega
    exact ⟨m, hgx, hgy, (hf m).smul i g x (hx.trans_le hnm) y (hy.trans_le hnm) hgx hgy
      (hle hnm hx hy h)⟩
  · rintro i g x - - hg
    let n := max x.toList.length (g • x).toList.length + 1
    have hx : x.toList.length < n := by omega
    have hgx : (g • x).toList.length < n := by omega
    exact ⟨n, hx, hgx, (hf n).le_smul i g x hx hgx hg⟩

/-- Some linear order on normal words is invariant under the amalgamated product and satisfies
`x ≤ g • x` for all `1 ≤ g` in `G i`. -/
private theorem exists_isLinearOrder_normalWord (hφ : ∀ i, StrictMono (φ i)) :
    ∃ r : NormalWord d → NormalWord d → Prop, IsLinearOrder _ r ∧
      (∀ (p : PushoutI φ) x y, r x y → r (p • x) (p • y)) ∧
      ∀ i (g : G i) x, 1 ≤ g → r x (g • x) := by
  have extend : ∀ r : NormalWord d → NormalWord d → Prop,
      (∀ i (g : G i) x y, r x y → r (g • x) (g • y)) →
      (∀ (h : H) x y, r x y → r (h • x) (h • y)) →
      ∀ (p : PushoutI φ) x y, r x y → r (p • x) (p • y) := by
    intro r hG hH p
    induction p using PushoutI.induction_on with
    | of i g => simpa only [of_smul_eq_smul] using hG i g
    | base h => simpa only [base_smul_eq_smul] using hH h
    | mul p q hp hq => simpa only [mul_smul] using fun x y hxy => hp _ _ (hq _ _ hxy)
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · -- With no factors, a normal word is just an element of `H`.
    exact ⟨fun x y => x.head ≤ y.head,
      { refl := fun x => le_rfl
        trans := fun x y z => le_trans
        antisymm := fun x y h h' => NormalWord.ext (le_antisymm h h') (Subsingleton.elim _ _)
        total := fun x y => le_total _ _ },
      extend _ (fun i => hι.elim i) fun h x y hxy => mul_le_mul_right hxy h, fun i => hι.elim i⟩
  · have : Nonempty ι := ⟨i⟩
    obtain ⟨r, hr, hsmul, hone⟩ := exists_isGoodOn_univ (d := d) hφ
    have hG : ∀ i (g : G i) x y, r x y → r (g • x) (g • y) := fun i g x y =>
      hsmul i g x trivial y trivial trivial trivial
    have hH : ∀ (h : H) x y, r x y → r (h • x) (h • y) := fun h x y hxy => by
      simpa only [apply_smul] using hG i (φ i h) x y hxy
    exact ⟨r, hr, extend r hG hH, fun i g x => hone i g x trivial trivial⟩

end NormalWord

/-- **Right orders on amalgamated free products.** Let $(G_i)_{i \in I}$ be a family of groups, each
with a linear order invariant under multiplication on both sides, let $H$ be a group with such a
linear order, and let $\varphi_i \colon H \to G_i$ be strictly increasing group homomorphisms. Then
the free product $P$ of the $G_i$ with $H$ amalgamated along the maps $\varphi_i$ admits a linear
order such that $a \le b$ implies $ac \le bc$ for all $a, b, c \in P$ and such that the canonical
homomorphism $G_i \to P$ is strictly increasing for every $i$.

Source: V. V. Bludov and A. M. W. Glass, On free products of right ordered groups with amalgamated
subgroups, Math. Proc. Cambridge Philos. Soc. 146 (2009), 591-601, main theorem
(not read; unverified), for the right-orderability of $P$. -/
theorem exists_linearOrder_pushoutI {ι : Type*} {G : ι → Type*} {H : Type*} [∀ i, Group (G i)]
    [∀ i, LinearOrder (G i)] [∀ i, MulLeftMono (G i)] [∀ i, MulRightMono (G i)] [Group H]
    [LinearOrder H] [MulLeftMono H] [MulRightMono H] (φ : ∀ i, H →* G i)
    (hφ : ∀ i, StrictMono (φ i)) :
    ∃ _ : LinearOrder (Monoid.PushoutI φ), MulRightMono (Monoid.PushoutI φ) ∧
      ∀ i, StrictMono (Monoid.PushoutI.of (φ := φ) i) := by
  classical
  have hinj : ∀ i, Function.Injective (φ i) := fun i => (hφ i).injective
  obtain ⟨d⟩ := Monoid.PushoutI.NormalWord.transversal_nonempty φ hinj
  obtain ⟨r, hr, hsmul, hone⟩ := exists_isLinearOrder_normalWord (d := d) hφ
  -- Compare `a` and `b` through the normal words of `b⁻¹` and `a⁻¹`.
  let e : Monoid.PushoutI φ → Monoid.PushoutI.NormalWord d := fun a => a⁻¹ • .empty
  have he : Function.Injective e := fun a b hab =>
    inv_injective (Monoid.PushoutI.NormalWord.equiv.injective hab)
  let o : LinearOrder (Monoid.PushoutI φ) :=
    { le := fun a b => r (e b) (e a)
      le_refl := fun a => hr.refl _
      le_trans := fun a b c h h' => hr.trans _ _ _ h' h
      le_antisymm := fun a b h h' => he (hr.antisymm _ _ h' h)
      le_total := fun a b => hr.total _ _
      toDecidableLE := Classical.decRel _ }
  refine ⟨o, ⟨fun c a b hab => ?_⟩, fun i g g' hg => ?_⟩
  · change r ((b * c)⁻¹ • .empty) ((a * c)⁻¹ • .empty)
    simpa only [mul_inv_rev, mul_smul] using hsmul c⁻¹ _ _ hab
  · refine lt_of_le_of_ne ?_ ((Monoid.PushoutI.of_injective hinj i).ne hg.ne)
    change r ((Monoid.PushoutI.of i g')⁻¹ • .empty) ((Monoid.PushoutI.of i g)⁻¹ • .empty)
    have h := hone i (g⁻¹ * g') (g'⁻¹ • .empty) (by simpa using hg.le)
    rw [smul_smul, mul_inv_cancel_right] at h
    simpa only [← map_inv, Monoid.PushoutI.NormalWord.of_smul_eq_smul] using h

end MathlibExt.GroupTheory

namespace MathlibExt.GroupTheory.AmalgamatedOrderedGroupsRightOrderableKourovka15Problem34Wanted

/-- **Right-orderable group.** A group $G$ is right-orderable if it admits a linear order $\le$
that is invariant under right multiplication: $a \le b$ implies $ac \le bc$ for all
$a, b, c \in G$. -/
def IsRightOrderable (G : Type*) [Group G] : Prop :=
  ∃ r : LinearOrder G, letI := r; ∀ a b c : G, a ≤ b → a * c ≤ b * c

/-- **Kourovka Problem 15.34 (statement).** The statement that for every family $(G_i)_{i \in I}$
of groups, each with a linear order invariant under multiplication on both sides, every group $H$
with such a linear order, and all strictly increasing group homomorphisms
$\varphi_i \colon H \to G_i$, the free product of the $G_i$ with $H$ amalgamated along the maps
$\varphi_i$ is right-orderable.

The problem was posed by V. V. Bludov. -/
def amalgamOfOrderedGroupsRightOrderable : Prop :=
  ∀ (ι : Type) (G : ι → Type) [∀ i, Group (G i)] [∀ i, LinearOrder (G i)]
    [∀ i, MulLeftMono (G i)] [∀ i, MulRightMono (G i)] (H : Type) [Group H] [LinearOrder H]
    [MulLeftMono H] [MulRightMono H] (φ : ∀ i, H →* G i),
    (∀ i, StrictMono (φ i)) → IsRightOrderable (Monoid.PushoutI φ)

/--
**Bludov–Glass theorem (Kourovka Problem 15.34).** Let $(G_i)_{i \in I}$ be a family of groups,
each with a linear order invariant under multiplication on both sides ($a \le b$ implies
$ca \le cb$ and $ac \le bc$), let $H$ be a group with such a linear order, and for each $i$ let
$\varphi_i \colon H \to G_i$ be a strictly increasing group homomorphism. Then the free product of
the $G_i$ with $H$ amalgamated along the maps $\varphi_i$ is right-orderable: it admits a linear
order such that $a \le b$ implies $ac \le bc$ for all $a, b, c$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 15.34 (V. V. Bludov)
(not read; unverified); resolution: V. V. Bludov and A. M. W. Glass, On free products of right
ordered groups with amalgamated subgroups, Math. Proc. Cambridge Philos. Soc. 146 (2009), 591-601,
main theorem (the free product of ordered groups G₁, G₂ with subgroups amalgamated via an
order-preserving isomorphism is right orderable; extended to arbitrary families).
-/
theorem amalgamOfOrderedGroupsRightOrderable_holds :
    amalgamOfOrderedGroupsRightOrderable := by
  intro ι G _ _ _ _ H _ _ _ _ φ hφ
  obtain ⟨o, ho, -⟩ := MathlibExt.GroupTheory.exists_linearOrder_pushoutI φ hφ
  exact ⟨o, fun a b c hab => ho.elim c hab⟩

end MathlibExt.GroupTheory.AmalgamatedOrderedGroupsRightOrderableKourovka15Problem34Wanted
