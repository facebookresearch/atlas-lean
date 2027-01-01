/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Core
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Regularize

import MathlibExt.GraphTheory.HamiltonCyclePacking.Choice
import MathlibExt.GraphTheory.HamiltonCyclePacking.Labelling
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-!
# Optimal packings when enough vertices are adjacent to all others
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset SimpleGraph

private theorem HasHamPacking.of_comap {n r : ℕ} {G : SimpleGraph (Fin n)} (Ψ : Fin n ≃ Fin n)
    (h : HasHamPacking (G.comap Ψ) r) : HasHamPacking G r := by
  obtain ⟨C, h1, h2, h3⟩ := h
  refine ⟨fun i => (C i).map Ψ.toEmbedding, fun i hc => ?_, fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨a, p, hp⟩ := h1 i hc
    exact ⟨_, _, hp.map (f := (Iso.map Ψ (C i)).toHom) (Iso.map Ψ (C i)).bijective⟩
  · intro x y hxy
    rw [map_adj] at hxy
    obtain ⟨a, b, hab, rfl, rfl⟩ := hxy
    exact h2 i hab
  · rw [SimpleGraph.disjoint_left]
    intro x y hx hy
    rw [map_adj] at hx hy
    obtain ⟨a, b, hab, rfl, rfl⟩ := hx
    obtain ⟨a', b', hab', e1, e2⟩ := hy
    obtain rfl := Ψ.injective e1
    obtain rfl := Ψ.injective e2
    exact SimpleGraph.disjoint_left.mp (h3 i j hij) _ _ hab hab'

/- A largest set of pairs avoiding `U`, containing `E₀` and of degrees at most `d`, has total
deficiency at most `d (d + 1)`. -/
private theorem exists_saturated {n : ℕ} (E₀ : Finset (Sym2 (Fin n))) (h₀ : ∀ e ∈ E₀, ¬ e.IsDiag)
    (U : Finset (Fin n)) (hU : ∀ e ∈ E₀, ∀ x ∈ e, x ∉ U) (d : ℕ) (hd : ∀ x, pairDeg E₀ x ≤ d) :
    ∃ E, E₀ ⊆ E ∧ (∀ e ∈ E, ¬ e.IsDiag) ∧ (∀ e ∈ E, ∀ x ∈ e, x ∉ U) ∧ (∀ x, pairDeg E x ≤ d) ∧
      ∑ x with x ∉ U, (d - pairDeg E x) ≤ d * (d + 1) := by
  classical
  let 𝒮 : Finset (Finset (Sym2 (Fin n))) := {E | E₀ ⊆ E ∧ (∀ e ∈ E, ¬ e.IsDiag) ∧
    (∀ e ∈ E, ∀ x ∈ e, x ∉ U) ∧ ∀ v, pairDeg E v ≤ d}
  obtain ⟨E, hE, hmax⟩ := exists_max_image 𝒮 card
    ⟨E₀, mem_filter.mpr ⟨mem_univ _, Subset.rfl, h₀, hU, hd⟩⟩
  obtain ⟨hsub, hdiag, hEU, hle⟩ := (mem_filter.mp hE).2
  refine ⟨E, hsub, hdiag, hEU, hle, ?_⟩
  let D : Finset (Fin n) := {x | x ∉ U ∧ pairDeg E x < d}
  have hclique : ∀ u ∈ D, ∀ w ∈ D, w ≠ u → s(u, w) ∈ E := by
    intro u hu w hw hwu
    simp only [D, mem_filter, mem_univ, true_and] at hu hw
    by_contra hno
    have hmem : insert s(u, w) E ∈ 𝒮 := by
      simp only [𝒮, mem_filter, mem_univ, true_and]
      refine ⟨hsub.trans (subset_insert _ _), ?_, ?_, fun x => ?_⟩
      · intro e he
        rcases mem_insert.mp he with rfl | he
        · simpa using hwu.symm
        · exact hdiag e he
      · intro e he x hx
        rcases mem_insert.mp he with rfl | he
        · rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact hu.1
          · exact hw.1
        · exact hEU e he x hx
      · rw [pairDeg_insert hno hwu.symm]
        have := hle x
        by_cases h1 : x = u
        · subst h1; simp [hwu.symm]; omega
        · by_cases h2 : x = w
          · subst h2; simp [h1]; omega
          · simp [h1, h2, this]
    have := hmax _ hmem
    rw [card_insert_of_notMem hno] at this
    omega
  have hD : #D ≤ d + 1 := by
    rcases D.eq_empty_or_nonempty with h1 | ⟨u, hu⟩
    · rw [h1]; simp
    · have h2 : D ⊆ insert u ({y | s(u, y) ∈ E} : Finset (Fin n)) := by
        intro w hw
        by_cases h : w = u
        · simp [h]
        · exact mem_insert_of_mem (by simpa using hclique u hu w hw h)
      have h3 := hle u
      rw [pairDeg_eq_card_nbrs] at h3
      exact (card_le_card h2).trans ((card_insert_le _ _).trans (by omega))
  calc ∑ x with x ∉ U, (d - pairDeg E x) ≤ ∑ x ∈ D, d := by
        rw [← sum_filter_add_sum_filter_not (s := ({x | x ∉ U} : Finset (Fin n)))
          (fun x => pairDeg E x < d)]
        have h1 : ∑ x ∈ ({x | x ∉ U} : Finset (Fin n)) with ¬ pairDeg E x < d,
            (d - pairDeg E x) = 0 := by
          refine sum_eq_zero fun x hx => ?_
          have := (mem_filter.mp hx).2; omega
        rw [h1, add_zero, filter_filter]
        exact sum_le_sum fun x _ => Nat.sub_le _ _
    _ = #D * d := by rw [sum_const, smul_eq_mul]
    _ ≤ (d + 1) * d := Nat.mul_le_mul_right _ hD
    _ = _ := mul_comm _ _

private theorem sum_range_two_mul (f : ℕ → ℕ) (h : ℕ) :
    ∑ j ∈ range h, (f (2 * j) + f (2 * j + 1)) = ∑ s ∈ range (2 * h), f s := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, ih, show 2 * (h + 1) = 2 * h + 1 + 1 by ring, sum_range_succ,
      sum_range_succ]
    ring

/-- If `n = 2h + d + 1 + 2t`, a graph with minimum degree at least `n - 1 - d` and at least
`d + 1 + 2t` universal vertices admits `h + t` disjoint Hamiltonian spanning subgraphs whenever
`d ≤ h`, `h ≥ 3`, `8 ≤ t ≤ h` and `80dh ≤ t²`. -/
theorem hasHamPacking_of_universal {n h t d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (hU : ∀ u ∈ U, ∀ x, x ≠ u → G.Adj x u)
    (hdeg : ∀ x, n ≤ G.degree x + d + 1) (hUc : #U = d + 1 + 2 * t)
    (hn : n = 2 * h + (d + 1 + 2 * t)) (hdh : d ≤ h) (hh : 3 ≤ h) (ht : 8 ≤ t) (hth : t ≤ h)
    (htd : 80 * d * h ≤ t ^ 2) : HasHamPacking G (h + t) := by
  classical
  let E₀ := Gᶜ.edgeFinset
  have hE₀ (v) : pairDeg E₀ v ≤ d := by
    have h1 : pairDeg E₀ v = Gᶜ.degree v := by
      rw [pairDeg_eq_card_nbrs, ← card_neighborFinset_eq_degree]
      congr 1
      ext w
      simp [E₀]
    rw [h1, degree_compl, Fintype.card_fin]
    have := hdeg v; omega
  have hE₀U : ∀ e ∈ E₀, ∀ x ∈ e, x ∉ U := by
    intro e he x hx hxU
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
    have h1 : Gᶜ.Adj x y := by simpa [E₀] using he
    exact h1.2 (hU x hxU y h1.1.symm).symm
  obtain ⟨E, hsub, hdiag, hEU, hEd, hEdef⟩ := exists_saturated E₀
    (fun e he => Gᶜ.not_isDiag_of_mem_edgeFinset he) U hE₀U d hE₀
  -- move the vertices outside `U` to the front
  have h2n : 2 * h ≤ n := by omega
  have hcardM : Fintype.card {x : Fin n // x ∉ U} = Fintype.card {a : Fin n // a.val < 2 * h} := by
    have h1 : Fintype.card {a : Fin n // a.val < 2 * h} = 2 * h := by
      refine (Fintype.card_congr (β := Fin (2 * h)) ?_).trans (Fintype.card_fin _)
      exact
        { toFun := fun a => ⟨a.1.val, a.2⟩
          invFun := fun a => ⟨⟨a.val, by omega⟩, a.isLt⟩
          left_inv := fun a => rfl
          right_inv := fun a => rfl }
    rw [h1, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hUc]
    omega
  let σ : Equiv.Perm (Fin n) := (Fintype.equivOfCardEq hcardM).extendSubtype
  have hσ (x) : (σ x).val < 2 * h ↔ x ∉ U := by
    constructor
    · intro h1 h2
      exact (Fintype.equivOfCardEq hcardM).extendSubtype_not_mem x (not_not.mpr h2) h1
    · exact fun h1 => (Fintype.equivOfCardEq hcardM).extendSubtype_mem x h1
  let ι : Fin (2 * h) ↪ Fin n := Fin.castLEEmb h2n
  have : NeZero (2 * h) := ⟨by omega⟩
  let E₁ : Finset (Sym2 (Fin (2 * h))) := {e | e.map (fun a => σ.symm (ι a)) ∈ E}
  have hinj1 : Function.Injective fun a => σ.symm (ι a) := σ.symm.injective.comp ι.injective
  have hE₁ : ∀ e ∈ E₁, ¬ e.IsDiag := by
    intro e he
    induction e with | _ a b
    have h1 := hdiag _ (mem_filter.mp he).2
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at h1 ⊢
    exact fun h2 => h1 (by rw [h2])
  have hE₁c : #E₁ ≤ #E := card_le_card_of_injOn (Sym2.map fun a => σ.symm (ι a))
    (fun e he => (mem_filter.mp he).2) (Sym2.map.injective hinj1).injOn
  obtain ⟨π, hπ⟩ := exists_labelling E₁ hE₁
  let ρ : Equiv.Perm (Fin n) := π.viaEmbedding ι
  have hρ (x : Fin (2 * h)) : ρ.symm (ι x) = ι (π.symm x) := by
    rw [Equiv.symm_apply_eq]
    simp only [ρ]
    rw [Equiv.Perm.viaEmbedding_apply, Equiv.apply_symm_apply]
  have hρ' (a : Fin n) (ha : ¬ a.val < 2 * h) : ρ.symm a = a := by
    rw [Equiv.symm_apply_eq]
    simp only [ρ]
    rw [Equiv.Perm.viaEmbedding_apply_of_notMem]
    rintro ⟨x, rfl⟩
    exact ha x.isLt
  let Ψ : Fin n ≃ Fin n := ρ.symm.trans σ.symm
  have hΨ (a : Fin n) : Ψ a ∉ U ↔ a.val < 2 * h := by
    rw [← hσ]
    simp only [Ψ, Equiv.trans_apply, Equiv.apply_symm_apply]
    by_cases ha : a.val < 2 * h
    · have h1 : a = ι ⟨a, ha⟩ := Fin.ext rfl
      rw [h1, hρ]
      exact iff_of_true (π.symm ⟨a, ha⟩).isLt ha
    · rw [hρ' a ha]
  let F : SimpleGraph (Fin n) := (fromEdgeSet (E : Set (Sym2 (Fin n)))).comap Ψ
  have hFadj (a b) : F.Adj a b ↔ s(Ψ a, Ψ b) ∈ E := by
    simp only [F, comap_adj, fromEdgeSet_adj, mem_coe]
    refine ⟨fun h1 => h1.1, fun h1 => ⟨h1, fun h2 => ?_⟩⟩
    have := hdiag _ h1
    simp [h2] at this
  have hFlow (a b) (hab : F.Adj a b) : a.val < 2 * h :=
    (hΨ a).mp (hEU _ ((hFadj a b).mp hab) _ (Sym2.mem_mk_left _ _))
  have hFlow' (a b) (hab : F.Adj a b) : b.val < 2 * h := hFlow b a hab.symm
  have hdgF (a) : dg F a = pairDeg E (Ψ a) := by
    unfold dg
    rw [pairDeg_eq_card_nbrs]
    norm_cast
    refine card_bij (fun b _ => Ψ b) ?_ (fun _ _ _ _ h1 => Ψ.injective h1) ?_
    · intro b hb
      simpa [hFadj] using hb
    · intro y hy
      exact ⟨Ψ.symm y, by simpa [hFadj] using hy, Ψ.apply_symm_apply y⟩
  -- number of pairs
  have hEh : #E ≤ d * h := by
    have h1 := sum_pairDeg hdiag
    have h2 : ∑ x, pairDeg E x = ∑ x with x ∉ U, pairDeg E x := by
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases h3 : x ∈ U
      · rw [ite_eq_right (not_not.mpr h3)]
        unfold pairDeg
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun e he hx => hEU e he x hx h3
      · rw [ite_eq_left h3]
    have h3 : ∑ x with x ∉ U, pairDeg E x ≤ #({x | x ∉ U} : Finset (Fin n)) * d := by
      rw [← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun x _ => hEd x
    have h4 : #({x | x ∉ U} : Finset (Fin n)) = 2 * h := by
      have h5 : ({x | x ∉ U} : Finset (Fin n)) = Uᶜ := by ext x; simp
      rw [h5, card_compl, Fintype.card_fin, hUc]; omega
    rw [h4] at h3
    nlinarith
  have hPtot : #{a : Fin n × Fin n | F.Adj a.1 a.2} = 2 * #E := by
    have h1 : ((#{a : Fin n × Fin n | F.Adj a.1 a.2} : ℕ) : ℤ) = ∑ a, dg F a := by
      rw [card_filter, Fintype.sum_prod_type]
      push_cast
      refine sum_congr rfl fun a _ => ?_
      unfold dg
      rw [card_filter]
      push_cast
      rfl
    have h2 : ∑ a, dg F a = ((∑ x, pairDeg E x : ℕ) : ℤ) := by
      push_cast
      rw [← Equiv.sum_comp Ψ fun x => (pairDeg E x : ℤ)]
      exact sum_congr rfl fun a _ => hdgF a
    rw [h2, sum_pairDeg hdiag] at h1
    exact_mod_cast h1
  let fo : ℕ → ℕ := fun j => #{a : Fin n × Fin n | F.Adj a.1 a.2 ∧ cls h a.1 a.2 = j}
  let fd : ℕ → ℕ := fun δ => #{a : Fin n × Fin n | F.Adj a.1 a.2 ∧ ds a.1 a.2 = δ}
  have hsumo : ∑ j ∈ range h, fo j = 2 * #E := by
    rw [← hPtot, card_eq_sum_card_fiberwise (f := fun a : Fin n × Fin n => cls h a.1 a.2)
      (t := range h) (fun a _ => by simpa using cls_lt (by omega))]
    simp only [fo, filter_filter]
  have hsumd : ∑ δ ∈ range (2 * h + 1), fd δ ≤ 2 * #E := by
    rw [← hPtot, card_eq_sum_card_fiberwise (f := fun a : Fin n × Fin n => ds a.1 a.2)
      (t := range (2 * h + 1)) (fun a ha => by
        have h1 := (mem_filter.mp ha).2
        have h2 := hFlow _ _ h1
        have h3 := hFlow' _ _ h1
        simp only [coe_range, Set.mem_Iio]
        unfold ds; omega)]
    simp only [fd, filter_filter, le_refl]
  let N : ℕ → ℕ := fun s => #{e ∈ E₁ | (labelSum (e.map π)).val = s}
  have hNsum : ∑ s ∈ range (2 * h), N s ^ 2 =
      ∑ s : Fin (2 * h), #{e ∈ E₁ | labelSum (e.map π) = s} ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun s => N s ^ 2)]
    refine sum_congr rfl fun s _ => ?_
    have h1 : ({e ∈ E₁ | (labelSum (e.map π)).val = s.val} : Finset (Sym2 (Fin (2 * h)))) =
        {e ∈ E₁ | labelSum (e.map π) = s} := filter_congr fun e _ => Fin.ext_iff.symm
    simp only [N, h1]
  have hfoN (s : ℕ) : #{a : Fin n × Fin n | F.Adj a.1 a.2 ∧ (a.1.val + a.2.val) % (2 * h) = s} ≤
      2 * N s := by
    refine (card_le_mul_card_image (f := fun a : Fin n × Fin n => s(a.1, a.2)) _ 2 ?_).trans ?_
    · rintro e -
      induction e with | _ x y
      refine (card_le_card (t := {(x, y), (y, x)}) ?_).trans card_le_two
      rintro ⟨a, b⟩ hab
      have h1 := (mem_filter.mp hab).2
      simp only [Sym2.eq_iff] at h1
      simp only [mem_insert, mem_singleton, Prod.mk.injEq]
      exact h1
    · refine Nat.mul_le_mul_left _ ?_
      refine (card_le_card (t := ({e ∈ E₁ | (labelSum (e.map π)).val = s}).image
        fun e => (e.map π).map ι) ?_).trans card_image_le
      intro e he
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp he
      simp only [mem_filter, mem_univ, true_and] at hab
      have ha := hFlow _ _ hab.1
      have hb := hFlow' _ _ hab.1
      refine mem_image.mpr ⟨s(π.symm ⟨a, ha⟩, π.symm ⟨b, hb⟩), ?_, ?_⟩
      · simp only [E₁, mem_filter, mem_univ, true_and, Sym2.map_mk, labelSum_mk,
          Equiv.apply_symm_apply]
        refine ⟨?_, by rw [← hab.2]; exact Fin.val_add _ _⟩
        have h1 := (hFadj a b).mp hab.1
        have h2 (c : Fin n) (hc : c.val < 2 * h) : Ψ c = σ.symm (ι (π.symm ⟨c, hc⟩)) := by
          have h3 : c = ι ⟨c, hc⟩ := Fin.ext rfl
          conv_lhs => rw [h3]
          simp only [Ψ, Equiv.trans_apply]
          rw [hρ]
        rwa [h2 a ha, h2 b hb] at h1
      · simp only [Sym2.map_mk, Equiv.apply_symm_apply]
        rfl
  have hfo (j) : fo j ≤ 2 * N (2 * j) + 2 * N (2 * j + 1) := by
    refine (card_le_card (t := ({a : Fin n × Fin n | F.Adj a.1 a.2 ∧
      (a.1.val + a.2.val) % (2 * h) = 2 * j} : Finset (Fin n × Fin n)) ∪
      ({a : Fin n × Fin n | F.Adj a.1 a.2 ∧
        (a.1.val + a.2.val) % (2 * h) = 2 * j + 1} : Finset (Fin n × Fin n))) ?_).trans
          ((card_union_le _ _).trans
        (Nat.add_le_add (hfoN _) (hfoN _)))
    intro a ha
    simp only [mem_filter, mem_univ, true_and, mem_union] at ha ⊢
    obtain ⟨h1, h2⟩ := ha
    unfold cls at h2
    rcases (by omega : (a.1.val + a.2.val) % (2 * h) = 2 * j ∨
      (a.1.val + a.2.val) % (2 * h) = 2 * j + 1) with h3 | h3
    · exact .inl ⟨h1, h3⟩
    · exact .inr ⟨h1, h3⟩
  have hsqo : (∑ j ∈ range h, fo j ^ 2) * (2 * h - 3) ≤ 8 * (#E * (2 * h - 3) + #E ^ 2) := by
    have h1 : ∑ j ∈ range h, fo j ^ 2 ≤ 8 * ∑ s ∈ range (2 * h), N s ^ 2 := by
      rw [← sum_range_two_mul, mul_sum]
      refine sum_le_sum fun j _ => ?_
      have h2 := hfo j
      have h3 : fo j ^ 2 ≤ (2 * N (2 * j) + 2 * N (2 * j + 1)) ^ 2 := Nat.pow_le_pow_left h2 2
      have h4 : 2 * N (2 * j) * N (2 * j + 1) ≤ N (2 * j) ^ 2 + N (2 * j + 1) ^ 2 :=
        two_mul_le_add_sq _ _
      nlinarith
    rw [hNsum] at h1
    calc _ ≤ 8 * (∑ s : Fin (2 * h), #{e ∈ E₁ | labelSum (e.map π) = s} ^ 2) * (2 * h - 3) :=
          Nat.mul_le_mul_right _ h1
      _ = 8 * ((∑ s : Fin (2 * h), #{e ∈ E₁ | labelSum (e.map π) = s} ^ 2) * (2 * h - 3)) := by
          ring
      _ ≤ 8 * (#E₁ * (2 * h - 3) + #E₁ ^ 2) := Nat.mul_le_mul_left _ hπ
      _ ≤ _ := by gcongr
  obtain ⟨dl, I, hdl1, hdl2, H1, H2⟩ := exists_choice fo fd hEh hsumo hsqo hsumd hdh hh ht hth htd
  refine HasHamPacking.of_comap Ψ (hasHamPacking_of_labelled_leave (by omega) F _ ?_ hFlow hn
    (fun a => by rw [hdgF]; exact_mod_cast hEd _) ?_ dl hdl1 hdl2 I ?_ ?_)
  · intro x y hxy hF
    rw [comap_adj]
    by_contra hno
    refine hF ((hFadj x y).mpr (hsub ?_))
    simp [E₀, hno, hxy]
  · have h1 : ∑ x with x.val < 2 * h, ((d : ℤ) - dg F x) =
        ((∑ x with x ∉ U, (d - pairDeg E x) : ℕ) : ℤ) := by
      push_cast
      refine sum_equiv Ψ (fun a => by simp [hΨ]) fun a _ => ?_
      rw [hdgF, Nat.cast_sub (hEd _)]
    rw [h1]
    have h2 : ((∑ x with x ∉ U, (d - pairDeg E x) : ℕ) : ℤ) ≤ (d * (d + 1) : ℕ) := by
      exact_mod_cast hEdef
    refine h2.trans ?_
    push_cast
    have : (0 : ℤ) ≤ d * (2 * t) := by positivity
    linarith
  · intro j hj
    convert H1 j hj
  · intro i
    convert H2 i

end MathlibExt.GraphTheory.HamiltonCyclePacking
