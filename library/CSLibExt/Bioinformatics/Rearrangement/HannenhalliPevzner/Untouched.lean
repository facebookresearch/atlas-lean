/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.CompFam
public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Reversal

/-!
# Components untouched by a reversal

A reversal of the entries `i..j` reflects the positions `2i+1..2j+2`. A gray edge *crosses* the
reflected interval when exactly one of its ends lies in it. A component with no crossing gray edge
is *untouched*: it is again a component after the reversal, with the same orientation, with the
reflected positions, and the separation among untouched components is the same (`sep_srev_iff`).
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

variable {n : ℕ} {π : List ℤ}

/-- The gray edge `t` crosses the interval reflected by the reversal of the entries `i..j`. -/
def Crs (n : ℕ) (π : List ℤ) (i j t : ℕ) : Prop :=
  Cr (2 * i + 1) (2 * j + 2) (ep0 n π t) (ep1 n π t)

theorem inn_rv {a b p : ℕ} : rv a b p ∈ Set.Icc a b ↔ p ∈ Set.Icc a b := by
  unfold rv
  simp only [Set.mem_Icc]; split_ifs <;> omega

theorem cr_rv {a b p q : ℕ} : Cr a b (rv a b p) (rv a b q) ↔ Cr a b p q := by
  unfold Cr; rw [inn_rv, inn_rv]

theorem crs_srev {h : SValid n π} {i j : ℕ} (hij : i ≤ j) (hj : j < n) {t : ℕ} (ht : t ≤ n) :
    Crs n (srevBlock π i j) i j t ↔ Crs n π i j t := by
  unfold Crs
  rw [ep0_srev h i j hij hj ht, ep1_srev h i j hij hj ht, cr_rv]

/-- For two relations that differ only on pairs of crossing elements, if a component of one has no
crossing element, it is a component of the other. -/
theorem rtg_congr {α : Type*} (Q Q' : α → α → Prop) (c : α → Prop)
    (hQ : ∀ s t, s ≠ t → (Q' s t ↔ (Q s t ↔ ¬ (c s ∧ c t))))
    (hirr : ∀ s, ¬ Q s s) (hirr' : ∀ s, ¬ Q' s s) {t : α}
    (hnc : ∀ s, Relation.ReflTransGen Q t s → ¬ c s) (s : α) :
    Relation.ReflTransGen Q' t s ↔ Relation.ReflTransGen Q t s := by
  constructor
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail s' s'' hs hs'' ih =>
      have hne : s' ≠ s'' := fun e => hirr' s' (e ▸ hs'')
      have h3 : ¬ (c s' ∧ c s'') := fun hc => hnc s' ih hc.1
      exact ih.tail (((hQ s' s'' hne).mp hs'').mpr h3)
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail s' s'' hs hs'' ih =>
      have hne : s' ≠ s'' := fun e => hirr s' (e ▸ hs'')
      have h3 : ¬ (c s' ∧ c s'') := fun hc => hnc s' hs hc.1
      exact ih.tail ((hQ s' s'' hne).mpr ⟨fun _ => h3, fun _ => hs''⟩)

theorem overlap_irrefl (h : SValid n π) (s : Fin (n + 1)) : ¬ Overlap n π s s := by
  rw [overlap_iff h]
  intro hc
  unfold Ovl at hc
  simp only [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo] at hc
  omega

theorem mem_points_iff (K : Finset (Fin (n + 1))) (x : ℕ) :
    x ∈ points n π K ↔ ∃ s ∈ K, x = ep0 n π s ∨ x = ep1 n π s := by
  unfold points
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨s, hs, hx⟩
    rw [left_eq, right_eq] at hx
    exact ⟨s, hs, by omega⟩
  · rintro ⟨s, hs, hx⟩
    refine ⟨s, hs, ?_⟩
    rw [left_eq, right_eq]
    omega

section Rev

variable (h : SValid n π) {i j : ℕ} (hij : i ≤ j) (hj : j < n)
include h hij hj

theorem valid_srev : SValid n (srevBlock π i j) :=
  srevBlock_valid n π i j h hij (by rw [SValid_length n π h]; exact hj)

/-- A component with no crossing gray edge is still a component after the reversal. -/
theorem component_srev (t : Fin (n + 1))
    (hu : ∀ s ∈ component n π t, ¬ Crs n π i j s) :
    component n (srevBlock π i j) t = component n π t := by
  have hv := valid_srev h hij hj
  ext s
  rw [mem_component, mem_component]
  refine rtg_congr (Overlap n π) (Overlap n (srevBlock π i j))
    (fun s : Fin (n + 1) => Crs n π i j s) ?_ (overlap_irrefl h) (overlap_irrefl hv) (t := t) ?_ s
  · intro s t hst
    exact overlap_srev_iff h i j hij hj s t hst
  · intro s hs
    exact hu s (mem_component.mpr hs)

/-- The reversal reflects the positions of a component. -/
theorem mem_points_srev (K : Finset (Fin (n + 1))) (x : ℕ) :
    x ∈ points n (srevBlock π i j) K ↔
      ∃ y ∈ points n π K, x = rv (2 * i + 1) (2 * j + 2) y := by
  rw [mem_points_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    have hsn := Nat.lt_succ_iff.mp s.2
    rw [ep0_srev h i j hij hj hsn, ep1_srev h i j hij hj hsn] at hx
    rcases hx with hx | hx
    · exact ⟨ep0 n π s, (mem_points_iff K _).mpr ⟨s, hs, Or.inl rfl⟩, hx⟩
    · exact ⟨ep1 n π s, (mem_points_iff K _).mpr ⟨s, hs, Or.inr rfl⟩, hx⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs, hy'⟩ := (mem_points_iff K y).mp hy
    have hsn := Nat.lt_succ_iff.mp s.2
    refine ⟨s, hs, ?_⟩
    rw [ep0_srev h i j hij hj hsn, ep1_srev h i j hij hj hsn]
    rcases hy' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- A gray edge that does not cross the reflected interval keeps its triviality. -/
theorem isNontrivial_srev_iff (t : Fin (n + 1)) (hnc : ¬ Crs n π i j t) :
    IsNontrivial n (srevBlock π i j) t ↔ IsNontrivial n π t := by
  have ht := Nat.lt_succ_iff.mp t.2
  unfold IsNontrivial
  rw [left_eq, right_eq, left_eq, right_eq, ep0_srev h i j hij hj ht, ep1_srev h i j hij hj ht]
  unfold Crs Cr at hnc
  simp only [Set.mem_Icc] at hnc
  unfold rv
  simp only [Nat.even_iff]
  split_ifs <;> omega

/-- A gray edge that does not cross the reflected interval keeps its orientation. -/
theorem isOriented_srev_of_not_crs (t : Fin (n + 1)) (hnc : ¬ Crs n π i j t) :
    IsOriented n (srevBlock π i j) t ↔ IsOriented n π t := by
  rw [isOriented_srev_iff h i j hij hj]
  have : ¬ Cr (2 * i + 1) (2 * j + 2) (ep0 n π t) (ep1 n π t) := hnc
  tauto

/-- The converse of `component_srev`: a component of the reversed permutation with no crossing gray
edge is a component of the original permutation. -/
theorem component_srev' (t : Fin (n + 1))
    (hu : ∀ s ∈ component n (srevBlock π i j) t, ¬ Crs n π i j s) :
    component n π t = component n (srevBlock π i j) t := by
  have hv := valid_srev h hij hj
  ext s
  rw [mem_component, mem_component]
  refine rtg_congr (Overlap n (srevBlock π i j)) (Overlap n π)
    (fun s : Fin (n + 1) => Crs n π i j s) ?_ (overlap_irrefl hv) (overlap_irrefl h) (t := t) ?_ s
  · intro s t hst
    have := overlap_srev_iff h i j hij hj s t hst
    have e1 := crs_srev (h := h) hij hj (Nat.lt_succ_iff.mp s.2)
    have e2 := crs_srev (h := h) hij hj (Nat.lt_succ_iff.mp t.2)
    unfold Crs at *
    tauto
  · intro s hs
    exact hu s (mem_component.mpr hs)

omit h hij hj in
theorem mem_unoriented {K : Finset (Fin (n + 1))} :
    K ∈ unorientedComponents n π ↔
      ∃ t, IsNontrivial n π t ∧ (∀ s ∈ component n π t, ¬ IsOriented n π s) ∧
        component n π t = K := by
  classical
  unfold unorientedComponents
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, h3⟩; exact ⟨t, h1, h2, h3⟩
  · rintro ⟨t, h1, h2, h3⟩; exact ⟨t, ⟨h1, h2⟩, h3⟩

/-- An unoriented component with no crossing gray edge is an unoriented component after the
reversal, and conversely. -/
theorem untouched_mem_iff {K : Finset (Fin (n + 1))} (hK : ∀ s ∈ K, ¬ Crs n π i j s) :
    K ∈ unorientedComponents n π ↔ K ∈ unorientedComponents n (srevBlock π i j) := by
  have hv := valid_srev h hij hj
  rw [mem_unoriented, mem_unoriented]
  constructor
  · rintro ⟨t, h1, h2, rfl⟩
    have hc := component_srev h hij hj t hK
    refine ⟨t, (isNontrivial_srev_iff h hij hj t (hK t (mem_self_component h t))).mpr h1, ?_, hc⟩
    intro s hs
    rw [hc] at hs
    exact fun ho => h2 s hs ((isOriented_srev_of_not_crs h hij hj s (hK s hs)).mp ho)
  · rintro ⟨t, h1, h2, rfl⟩
    have hc := component_srev' h hij hj t hK
    refine ⟨t, (isNontrivial_srev_iff h hij hj t (hK t (mem_self_component hv t))).mp h1, ?_, hc⟩
    intro s hs
    rw [hc] at hs
    exact fun ho => h2 s hs ((isOriented_srev_of_not_crs h hij hj s (hK s hs)).mpr ho)

end Rev

theorem chdF_mem_component (h : SValid n π) {t : Fin (n + 1)} {x : ℕ} (hx : x < 2 * n + 2)
    (hc : Conn (2 * n + 2) (gray n π) (ep0 n π t) x) : chdF n π x ∈ component n π t := by
  rw [mem_component_iff h]
  rcases pos_eq_ep h hx with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have : ep0 n π (chdF n π x) = x := by rw [chdF_val h hx]; exact e1.symm
    rw [this]; exact hc
  · have : ep0 n π (chdF n π x) = gray n π x := by rw [chdF_val h hx]; exact e2.symm
    rw [this]; exact Conn.partner' (matching_gray h) hx hc

/-- An untouched component lies entirely inside or entirely outside the reflected interval. -/
theorem inn_const_of_untouched (h : SValid n π) (i j : ℕ) {t : Fin (n + 1)}
    (hu : ∀ s ∈ component n π t, ¬ Crs n π i j s) :
    (∀ x ∈ points n π (component n π t), x ∈ Set.Icc (2 * i + 1) (2 * j + 2)) ∨
      (∀ x ∈ points n π (component n π t), x ∉ Set.Icc (2 * i + 1) (2 * j + 2)) := by
  have hG := matching_gray h
  have hq : ep0 n π t < 2 * n + 2 := ep0_lt h (by omega)
  have hstep : ∀ r s, Conn (2 * n + 2) (gray n π) (ep0 n π t) r → Adj (2 * n + 2) (gray n π) r s →
      (r ∈ Set.Icc (2 * i + 1) (2 * j + 2) ↔ s ∈ Set.Icc (2 * i + 1) (2 * j + 2)) := by
    intro r s hr hs
    obtain ⟨hrN, hsN, hs'⟩ := hs
    have c1 := chdF_mem_component h hrN hr
    have n1 := hu _ c1
    unfold Crs Cr at n1
    rw [chdF_val h hrN] at n1
    rcases hs' with rfl | hov
    · rcases pos_eq_ep h hrN with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2] <;>
        simp only [Set.mem_Icc] at n1 ⊢ <;> omega
    · have hs𝒰 : Conn (2 * n + 2) (gray n π) (ep0 n π t) s := hr.tail ⟨hrN, hsN, Or.inr hov⟩
      have c2 := chdF_mem_component h hsN hs𝒰
      have n2 := hu _ c2
      unfold Crs Cr at n2
      rw [chdF_val h hsN] at n2
      have hO := (covl_iff_overlap h hrN hsN).mp hov
      unfold Overlap at hO
      obtain ⟨-, -, hI⟩ := hO
      rw [left_eq, right_eq, left_eq, right_eq] at hI
      simp only [chdF_val h hrN, chdF_val h hsN] at hI
      have p1 := pos_eq_ep h hrN
      have p2 := pos_eq_ep h hsN
      simp only [Set.mem_Icc] at *
      omega
  by_cases hqi : ep0 n π t ∈ Set.Icc (2 * i + 1) (2 * j + 2)
  · left
    intro x hx
    rw [mem_points_component_iff h] at hx
    exact (const_of_conn (· ∈ Set.Icc (2 * i + 1) (2 * j + 2)) hstep hx.2).mpr hqi
  · right
    intro x hx hxi
    rw [mem_points_component_iff h] at hx
    exact hqi ((const_of_conn (· ∈ Set.Icc (2 * i + 1) (2 * j + 2)) hstep hx.2).mp hxi)

theorem qq_iff_ovl {x y u1 u2 : ℕ} (h1 : x ≠ u1) (h2 : x ≠ u2) (h3 : y ≠ u1) (h4 : y ≠ u2) :
    ((u1 ∈ Set.uIoo x y ∧ Out x y u2) ∨ (u2 ∈ Set.uIoo x y ∧ Out x y u1)) ↔ Ovl x y u1 u2 := by
  unfold Out Ovl
  simp only [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo]
  omega

/-- **Reflection preserves the separation of two positions by two positions on the same side of
the reflected interval.** -/
theorem q2_rv {a b x y u1 u2 : ℕ} (hab : a ≤ b) (h1 : x ≠ u1) (h2 : x ≠ u2) (h3 : y ≠ u1)
    (h4 : y ≠ u2) (hu : u1 ∈ Set.Icc a b ↔ u2 ∈ Set.Icc a b) :
    ((u1 ∈ Set.uIoo x y ∧ Out x y u2) ∨ (u2 ∈ Set.uIoo x y ∧ Out x y u1)) ↔
      ((rv a b u1 ∈ Set.uIoo (rv a b x) (rv a b y) ∧ Out (rv a b x) (rv a b y) (rv a b u2)) ∨
        (rv a b u2 ∈ Set.uIoo (rv a b x) (rv a b y) ∧ Out (rv a b x) (rv a b y) (rv a b u1))) := by
  have inj := rv_injective a b
  rw [qq_iff_ovl h1 h2 h3 h4, qq_iff_ovl (fun e => h1 (inj e)) (fun e => h2 (inj e))
    (fun e => h3 (inj e)) (fun e => h4 (inj e)), ovl_rv a b x y u1 u2 hab h1 h2 h3 h4]
  have h6 : ¬ Cr a b u1 u2 := fun hc => hc hu
  have h5 : ¬ (Cr a b x y ∧ Cr a b u1 u2) := fun hc => h6 hc.2
  exact ⟨fun hA => ⟨fun _ => h5, fun _ => hA⟩, fun hAP => hAP.mpr h5⟩

/-- Two positions outside `U` are separated by `U` exactly when their reflections are separated by
the reflection of `U`, when `U` lies entirely inside or entirely outside the reflected interval. -/
theorem not_sg_rv {a b : ℕ} {U : Finset ℕ} {x y : ℕ} (hab : a ≤ b) (hx : x ∉ U) (hy : y ∉ U)
    (hU : (∀ u ∈ U, u ∈ Set.Icc a b) ∨ (∀ u ∈ U, u ∉ Set.Icc a b)) :
    ¬ Sg (U.image (rv a b)) (rv a b x) (rv a b y) ↔ ¬ Sg U x y := by
  have hs : ∀ u1 ∈ U, ∀ u2 ∈ U, (u1 ∈ Set.Icc a b ↔ u2 ∈ Set.Icc a b) := by
    intro u1 h1 u2 h2
    rcases hU with hU | hU
    · exact ⟨fun _ => hU u2 h2, fun _ => hU u1 h1⟩
    · exact ⟨fun h => absurd h (hU u1 h1), fun h => absurd h (hU u2 h2)⟩
  rw [not_sg_iff, not_sg_iff]
  constructor
  · rintro ⟨⟨w1, hw1, a1⟩, ⟨w2, hw2, a2⟩⟩
    obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨u2, hu2, rfl⟩ := Finset.mem_image.mp hw2
    have := (q2_rv hab (fun e => hx (by rw [e]; exact hu1)) (fun e => hx (by rw [e]; exact hu2))
      (fun e => hy (by rw [e]; exact hu1)) (fun e => hy (by rw [e]; exact hu2))
      (hs u1 hu1 u2 hu2)).mpr (Or.inl ⟨a1, a2⟩)
    rcases this with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact ⟨⟨u1, hu1, b1⟩, ⟨u2, hu2, b2⟩⟩
    · exact ⟨⟨u2, hu2, b1⟩, ⟨u1, hu1, b2⟩⟩
  · rintro ⟨⟨u1, hu1, a1⟩, ⟨u2, hu2, a2⟩⟩
    have := (q2_rv hab (fun e => hx (by rw [e]; exact hu1)) (fun e => hx (by rw [e]; exact hu2))
      (fun e => hy (by rw [e]; exact hu1)) (fun e => hy (by rw [e]; exact hu2))
      (hs u1 hu1 u2 hu2)).mp (Or.inl ⟨a1, a2⟩)
    rcases this with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact ⟨⟨_, Finset.mem_image_of_mem _ hu1, b1⟩, ⟨_, Finset.mem_image_of_mem _ hu2, b2⟩⟩
    · exact ⟨⟨_, Finset.mem_image_of_mem _ hu2, b1⟩, ⟨_, Finset.mem_image_of_mem _ hu1, b2⟩⟩

section Sep

variable (h : SValid n π) {i j : ℕ} (hij : i ≤ j) (hj : j < n)
include h hij hj

/-- **Separation among components is unchanged by a reversal when the separating component is
untouched.** -/
theorem sep_srev_iff {U V W : Finset (Fin (n + 1))} (hU : U ∈ compFam n π)
    (hV : V ∈ compFam n π) (hW : W ∈ compFam n π) (hu : ∀ s ∈ U, ¬ Crs n π i j s) :
    Sep (points n (srevBlock π i j)) U V W ↔ Sep (points n π) U V W := by
  have hN := ncFam_compFam h
  have hab : 2 * i + 1 ≤ 2 * j + 2 := by omega
  have hPU : points n (srevBlock π i j) U = (points n π U).image (rv (2 * i + 1) (2 * j + 2)) := by
    ext x
    rw [mem_points_srev h hij hj, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
  have hnon : (∀ x ∈ points n π U, x ∈ Set.Icc (2 * i + 1) (2 * j + 2)) ∨
      (∀ x ∈ points n π U, x ∉ Set.Icc (2 * i + 1) (2 * j + 2)) := by
    obtain ⟨t, rfl⟩ := mem_compFam.mp hU
    exact inn_const_of_untouched h i j hu
  unfold Sep
  constructor
  · rintro ⟨h1, h2, x, hx, y, hy, hns⟩
    rw [mem_points_srev h hij hj] at hx hy
    obtain ⟨x0, hx0, rfl⟩ := hx
    obtain ⟨y0, hy0, rfl⟩ := hy
    rw [hPU] at hns
    exact ⟨h1, h2, x0, hx0, y0, hy0,
      (not_sg_rv hab (mem_not_mem hN hU hV h1 hx0) (mem_not_mem hN hU hW h2 hy0) hnon).mp hns⟩
  · rintro ⟨h1, h2, x, hx, y, hy, hns⟩
    refine ⟨h1, h2, rv (2 * i + 1) (2 * j + 2) x, (mem_points_srev h hij hj V _).mpr ⟨x, hx, rfl⟩,
      rv (2 * i + 1) (2 * j + 2) y, (mem_points_srev h hij hj W _).mpr ⟨y, hy, rfl⟩, ?_⟩
    rw [hPU]
    exact (not_sg_rv hab (mem_not_mem hN hU hV h1 hx) (mem_not_mem hN hU hW h2 hy) hnon).mpr hns

end Sep

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
