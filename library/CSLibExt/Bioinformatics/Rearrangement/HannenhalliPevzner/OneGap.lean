/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Spans
public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Gaps

/-!
# Different components lie in single gaps of each other

Two different components of a chord diagram do not cross: all the positions of one lie in a single
gap of the other (`sg_of_conn`). For a chord `{z, G z}` of one component, the positions of the other
are all outside the open interval of the chord or all inside it (`chord_dich`), since an inside
chord and an outside chord never overlap.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

variable {N : ℕ} {G : ℕ → ℕ}

/-- A property that is stable along the steps of a component is constant on it. -/
theorem const_of_conn {q : ℕ} (inside : ℕ → Prop)
    (hstep : ∀ r s, Conn N G q r → Adj N G r s → (inside r ↔ inside s)) {x : ℕ}
    (hx : Conn N G q x) : inside x ↔ inside q := by
  induction hx with
  | refl => exact Iff.rfl
  | @tail r s hr hs ih => exact (hstep r s hr hs).symm.trans ih

/-- Positions of different components are different. -/
theorem conn_disj (hG : Matching N G) {pU pV u v : ℕ} (hne : ¬ Conn N G pU pV)
    (hu : Conn N G pU u) (hv : Conn N G pV v) : u ≠ v := by
  rintro rfl
  exact hne (hu.trans (hv.symm hG))

/-- **A chord of one component has the other component entirely outside or entirely inside.** -/
theorem chord_dich (hG : Matching N G) {pU pV z : ℕ} (hpU : pU < N) (hpV : pV < N)
    (hz : Conn N G pV z)
    (hne : ¬ Conn N G pU pV) :
    (∀ u, Conn N G pU u → u ∉ Set.uIoo z (G z)) ∨ (∀ u, Conn N G pU u → u ∈ Set.uIoo z (G z)) := by
  have hzN : z < N := hz.lt hpV
  have hGz : Conn N G pV (G z) := hz.partner' hG hzN
  by_cases hex : ∃ u, Conn N G pU u ∧ u ∈ Set.uIoo z (G z)
  swap
  · left
    intro u hu hin
    exact hex ⟨u, hu, hin⟩
  right
  obtain ⟨u0, hu0, hin0⟩ := hex
  have key : ∀ r, Conn N G pU r → r ∈ Set.uIoo z (G z) → G r ∈ Set.uIoo z (G z) := by
    intro r hr hin
    have hrN := hr.lt hpU
    have hGr : Conn N G pU (G r) := hr.partner' hG hrN
    by_contra hnot
    have n1 := conn_disj hG hne hGr hz
    have n2 := conn_disj hG hne hGr hGz
    have n3 := conn_disj hG hne hr hz
    have n4 := conn_disj hG hne hr hGz
    have hov : COvl G r z := by
      simp only [COvl, clo, chi]
      simp only [← Set.Ioo_min_max, Set.mem_Ioo] at hin hnot
      omega
    exact hne ((hr.tail ⟨hrN, hzN, Or.inr hov⟩).trans (hz.symm hG))
  have bi : ∀ r, Conn N G pU r → (r ∈ Set.uIoo z (G z) ↔ G r ∈ Set.uIoo z (G z)) := by
    intro r hr
    have hrN := hr.lt hpU
    refine ⟨key r hr, fun h => ?_⟩
    have := key (G r) (Conn.partner' hG hrN hr) h
    rwa [hG.inv r hrN] at this
  have hstep : ∀ r s, Conn N G pU r → Adj N G r s →
      (r ∈ Set.uIoo z (G z) ↔ s ∈ Set.uIoo z (G z)) := by
    intro r s hr hs
    obtain ⟨hrN, hsN, hs'⟩ := hs
    rcases hs' with rfl | hov
    · exact bi r hr
    · have hs𝒰 : Conn N G pU s := hr.tail ⟨hrN, hsN, Or.inr hov⟩
      have br := bi r hr
      have bs := bi s hs𝒰
      have n1 := conn_disj hG hne hr hz
      have n2 := conn_disj hG hne hr hGz
      have n3 := conn_disj hG hne hs𝒰 hz
      have n4 := conn_disj hG hne hs𝒰 hGz
      have n5 := conn_disj hG hne (Conn.partner' hG hrN hr) hz
      have n6 := conn_disj hG hne (Conn.partner' hG hrN hr) hGz
      have n7 := conn_disj hG hne (hs𝒰.partner' hG hsN) hz
      have n8 := conn_disj hG hne (hs𝒰.partner' hG hsN) hGz
      simp only [COvl, clo, chi] at hov
      simp only [← Set.Ioo_min_max, Set.mem_Ioo] at br bs ⊢
      omega
  intro u hu
  have h1 := const_of_conn (· ∈ Set.uIoo z (G z)) hstep hu
  have h2 := const_of_conn (· ∈ Set.uIoo z (G z)) hstep hu0
  exact h1.mpr (h2.mp hin0)

/-- Two positions of one component are in a common gap of another component. -/
theorem sg_of_conn (hG : Matching N G) {pU pV : ℕ} (hpU : pU < N) (hpV : pV < N)
    (hne : ¬ Conn N G pU pV) (KU : Finset ℕ) (hKU : ∀ x, x ∈ KU ↔ x < N ∧ Conn N G pU x) :
    ∀ y, Conn N G pV y → Sg KU pV y := by
  intro y hy
  induction hy with
  | refl => exact Sg.refl _ _
  | @tail r s hr hs ih =>
    obtain ⟨hrN, hsN, hs'⟩ := hs
    have hnot : ∀ {v : ℕ}, Conn N G pV v → v ∉ KU := fun {v} hv hvK =>
      conn_disj hG hne ((hKU v).mp hvK).2 hv rfl
    have hs𝒱 : Conn N G pV s := hr.tail ⟨hrN, hsN, hs'⟩
    have hrs : Sg KU r s := by
      rcases hs' with rfl | hov
      · rcases chord_dich hG hpU hpV hr hne with h | h
        · exact Or.inl (fun u hu => h u ((hKU u).mp hu).2)
        · refine Or.inr (fun u hu => ?_)
          have := h u ((hKU u).mp hu).2
          simp only [← Set.Ioo_min_max, Set.mem_Ioo] at this
          omega
      · by_contra hnS
        obtain ⟨⟨u1, hu1, a1⟩, ⟨u2, hu2, a2⟩⟩ := (not_sg_iff _ _ _).mp hnS
        have d1 := conn_disj hG hne ((hKU u1).mp hu1).2 hr
        have d2 := conn_disj hG hne ((hKU u2).mp hu2).2 hr
        have d3 := conn_disj hG hne ((hKU u1).mp hu1).2 hs𝒱
        have d4 := conn_disj hG hne ((hKU u2).mp hu2).2 hs𝒱
        have d5 := conn_disj hG hne ((hKU u1).mp hu1).2 (Conn.partner' hG hrN hr)
        have d6 := conn_disj hG hne ((hKU u2).mp hu2).2 (Conn.partner' hG hrN hr)
        have d7 := conn_disj hG hne ((hKU u1).mp hu1).2 (Conn.partner' hG hsN hs𝒱)
        have d8 := conn_disj hG hne ((hKU u2).mp hu2).2 (Conn.partner' hG hsN hs𝒱)
        simp only [COvl, clo, chi] at hov
        simp only [← Set.Ioo_min_max, Set.mem_Ioo, Out] at a1 a2
        rcases chord_dich hG hpU hpV hr hne with h1 | h1 <;>
          rcases chord_dich hG hpU hpV hs𝒱 hne with h2 | h2 <;>
          · have e1 := h1 u1 ((hKU u1).mp hu1).2
            have e2 := h1 u2 ((hKU u2).mp hu2).2
            have e3 := h2 u1 ((hKU u1).mp hu1).2
            have e4 := h2 u2 ((hKU u2).mp hu2).2
            simp only [← Set.Ioo_min_max, Set.mem_Ioo] at e1 e2 e3 e4
            omega
    exact ih.trans (hnot Relation.ReflTransGen.refl) (hnot hr) (hnot hs𝒱) hrs

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
