/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Energy

import Mathlib.Combinatorics.Additive.Convolution
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-commutative Balog–Szemerédi–Gowers

`WantedExt.GraphTheory.NoncommutativeBalogSzemerediGowers.noncommutativeBalogSzemerediGowers`
shows that a finite nonempty set of high multiplicative energy has a large intersection with a
left translate of an approximate subgroup. The proof extracts a subset with a small quotient set
and applies Ruzsa covering to powers of its popular quotients.
-/

public section

namespace WantedExt.GraphTheory.NoncommutativeBalogSzemerediGowers

open scoped Pointwise

section

open Finset

variable {G : Type*} [Group G] [DecidableEq G]

/-- For finite sets `A`, `B`, `S` in a group, the numbers of representations `x = a * b` with
`a ∈ A` and `b ∈ B`, summed over `x ∈ S`, count the pairs `(a, b) ∈ A × B` with `a * b ∈ S`;
on the right these pairs are grouped by `b`. -/
private lemma sum_convolution (A B S : Finset G) :
    ∑ x ∈ S, (A.convolution B x : ℝ) = ∑ b ∈ B, ((A.filter fun a ↦ a * b ∈ S).card : ℝ) := by
  have h : ∑ x ∈ S, (A.convolution B x : ℝ) =
      (((A ×ˢ B).filter fun p ↦ p.1 * p.2 ∈ S).card : ℝ) := by
    exact_mod_cast sum_card_fiberwise_eq_card_filter (A ×ˢ B) S fun p ↦ p.1 * p.2
  rw [h]
  simp only [natCast_card_filter, sum_product_right]

/-- For finite sets `A`, `B`, `S` in a group, the numbers of representations `x = a * b` with
`a ∈ A` and `b ∈ B`, summed over `x ∈ S`, are at most `|A| |B|` in total. -/
private lemma sum_convolution_le (A B S : Finset G) :
    ∑ x ∈ S, (A.convolution B x : ℝ) ≤ A.card * B.card := by
  rw [sum_convolution, mul_comm, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun _ _ ↦ Nat.cast_le.mpr (card_filter_le _ _)

/-- Let `A`, `B`, `S` be finite sets in a group and `t` a real number. If every `x ∈ S` has at
least `t` representations `x = a * b` with `a ∈ A` and `b ∈ B`, then `t |S| ≤ |A| |B|`. -/
private lemma mul_card_le_of_le_convolution (A B S : Finset G) (t : ℝ)
    (h : ∀ x ∈ S, t ≤ A.convolution B x) : t * S.card ≤ A.card * B.card := by
  rw [mul_comm, ← nsmul_eq_mul]
  exact (card_nsmul_le_sum S _ t h).trans (sum_convolution_le A B S)

/-- Let `A` and `B` be finite sets in a group with `B` nonempty, and let `t ≥ 0` be a real number
such that the multiplicative energy of `A` and `B` is at least `2 t |A| |B|`. Let `S` be the set of
products in `A * B` with at least `t` representations. Then at least `t |A|` pairs
`(a, b) ∈ A × B` have `a * b ∈ S`. -/
private lemma popular_products (A B : Finset G) {t : ℝ} (ht : 0 ≤ t) (hB : B.Nonempty)
    (hE : 2 * t * (A.card * B.card) ≤ A.mulEnergy B) :
    ∃ S : Finset G, (∀ x, x ∈ S ↔ x ∈ A * B ∧ t ≤ A.convolution B x) ∧
      t * A.card ≤ ∑ b ∈ B, ((A.filter fun a ↦ a * b ∈ S).card : ℝ) := by
  refine ⟨(A * B).filter fun x ↦ t ≤ A.convolution B x, fun _ ↦ mem_filter, ?_⟩
  have h (x : G) : (A.convolution B x : ℝ) ^ 2 ≤ t * A.convolution B x +
      if t ≤ A.convolution B x then (B.card : ℝ) * A.convolution B x else 0 := by
    have hr : (0 : ℝ) ≤ A.convolution B x := Nat.cast_nonneg _
    have hM : (A.convolution B x : ℝ) ≤ B.card := Nat.cast_le.mpr convolution_le_card_right
    split_ifs <;> nlinarith
  have hsum := sum_le_sum (s := A * B) fun x _ ↦ h x
  have hs : (A.mulEnergy B : ℝ) = ∑ x ∈ A * B, (A.convolution B x : ℝ) ^ 2 := by
    exact_mod_cast mulEnergy_eq_sum_sq' A B
  rw [← hs, sum_add_distrib, ← mul_sum, ← sum_filter, ← mul_sum] at hsum
  rw [← sum_convolution]
  apply le_of_mul_le_mul_left _ (show 0 < (B.card : ℝ) by exact_mod_cast hB.card_pos)
  linarith only [hE, hsum, mul_le_mul_of_nonneg_left (sum_convolution_le A B (A * B)) ht]

/-- Let `S` and `X` be finite sets in a group and `u`, `v` elements such that `u * x ∈ S` and
`v * x ∈ S` for every `x ∈ X`. Then `u / v` has at least `|X|` representations as a quotient of
two elements of `S`. -/
private lemma card_le_convolution_inv {S X : Finset G} {u v : G}
    (h : ∀ x ∈ X, u * x ∈ S ∧ v * x ∈ S) : X.card ≤ S.convolution S⁻¹ (u / v) := by
  rw [div_eq_mul_inv, ← inv_inv u, ← card_smul_inter_smul]
  exact card_le_card fun x hx ↦ by simpa [mem_inv_smul_finset_iff] using h x hx

-- Average the sizes after deleting vertices incident to too many bad pairs.
private lemma clean_neighborhood {α : Type*} (A : Finset α) (N : α → Finset α) (bad : α → α → Prop)
    [DecidableRel bad] {d k : ℝ} (hA : A.Nonempty) (hk : 0 < k)
    (hsize : 2 * d * A.card ≤ ∑ y ∈ A, ((N y).card : ℝ))
    (hbad : ∑ y ∈ A, ∑ u ∈ N y, (((N y).filter (bad u)).card : ℝ) ≤ k * (d * A.card)) :
    ∃ y ∈ A, ∃ D ⊆ N y, d ≤ D.card ∧
      ∀ u ∈ D, (((N y).filter (bad u)).card : ℝ) ≤ k := by
  classical
  let degree (y u : α) := (((N y).filter (bad u)).card : ℝ)
  let D (y : α) := (N y).filter fun u ↦ degree y u ≤ k
  have hdelete (y : α) :
      k * ((N y).card : ℝ) ≤ k * ((D y).card : ℝ) + ∑ u ∈ N y, degree y u := by
    simp only [D, natCast_card_filter, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _u ∈ N y, k := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro u _
        by_cases hu : degree y u ≤ k
        · simpa [hu] using (show 0 ≤ degree y u from Nat.cast_nonneg _)
        · simpa [hu] using (le_of_not_ge hu)
  have hs := sum_le_sum (s := A) fun y _ ↦ hdelete y
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  have hmean : ∑ _y ∈ A, d ≤ ∑ y ∈ A, ((D y).card : ℝ) := by
    apply le_of_mul_le_mul_left _ hk
    simp only [sum_const, nsmul_eq_mul]
    linarith only [hs, hbad, mul_le_mul_of_nonneg_left hsize hk.le]
  obtain ⟨y, hy, hyD⟩ := exists_le_of_sum_le hA hmean
  exact ⟨y, hy, D y, filter_subset _ _, hyD, fun u hu ↦ (mem_filter.mp hu).2⟩

private lemma extraction (A : Finset G) (L : ℝ) (hL : 0 < L) (hA : A.Nonempty)
    (hE : 2 * (A.card : ℝ) ^ 3 / L ≤ A.mulEnergy A) :
    ∃ D ⊆ A, (A.card : ℝ) / (2 * L) ≤ D.card ∧
      ((D / D).card : ℝ) ≤ 1024 * L ^ 9 * A.card := by
  classical
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  obtain ⟨P, hP, he⟩ := popular_products A A (div_nonneg hn.le hL.le) hA
    (by convert hE using 1; ring)
  have hP' : (P.card : ℝ) ≤ L * A.card := by
    have hh := mul_card_le_of_le_convolution A A P _ fun x hx ↦ ((hP x).mp hx).2
    rw [div_mul_eq_mul_div, div_le_iff₀ hL] at hh
    apply le_of_mul_le_mul_left _ hn
    linarith only [hh]
  let N (y : G) := A.filter fun x ↦ x * y ∈ P
  let t := (A.card : ℝ) / (16 * L ^ 2)
  let k := (A.card : ℝ) / (8 * L)
  let Q := (A / A).filter fun q ↦ t ≤ P.convolution P⁻¹ q
  let bad (u v : G) := u / v ∉ Q
  have ht : 0 < t := by dsimp [t]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hbtotal : ∑ y ∈ A, ∑ u ∈ N y, (((N y).filter (bad u)).card : ℝ) ≤
      k * ((A.card : ℝ) / (2 * L) * A.card) := by
    let w (y u v : G) : ℝ := if u * y ∈ P ∧ v * y ∈ P ∧ bad u v then 1 else 0
    have hw (y : G) : ∑ u ∈ N y, (((N y).filter (bad u)).card : ℝ) =
        ∑ u ∈ A, ∑ v ∈ A, w y u v := by
      simp only [N, natCast_card_filter, sum_filter]
      refine sum_congr rfl fun u _ ↦ ?_
      by_cases h : u * y ∈ P <;> simp [w, h, ite_and]
    calc
      _ = ∑ u ∈ A, ∑ v ∈ A, ∑ y ∈ A, w y u v := by
        simp_rw [hw]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_comm
      _ ≤ ∑ _u ∈ A, ∑ _v ∈ A, t := by
        refine sum_le_sum fun u hu ↦ sum_le_sum fun v hv ↦ ?_
        by_cases hb : bad u v
        · simp only [w, hb, and_true, ← natCast_card_filter]
          exact (Nat.cast_le.mpr (card_le_convolution_inv fun y hy ↦ (mem_filter.mp hy).2)).trans
            (le_of_not_ge fun hh ↦ hb (mem_filter.mpr ⟨div_mem_div hu hv, hh⟩))
        · simpa [w, hb] using ht.le
      _ = _ := by simp [t, k]; ring
  have he' : 2 * ((A.card : ℝ) / (2 * L)) * A.card ≤ ∑ y ∈ A, ((N y).card : ℝ) := by
    convert he using 1
    field_simp
  obtain ⟨y, _, D, hDN, hsize, hgood⟩ := clean_neighborhood A N bad hA hk he' hbtotal
  have hN : 4 * k ≤ (N y).card := by
    calc
      4 * k = (A.card : ℝ) / (2 * L) := by dsimp [k]; ring
      _ ≤ D.card := hsize
      _ ≤ (N y).card := Nat.cast_le.mpr (card_le_card hDN)
  have hquot (q : G) (hq : q ∈ D / D) : 2 * k ≤ Q.convolution Q⁻¹ q := by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_div.mp hq
    let J := (N y).filter fun z ↦ ¬bad u z ∧ ¬bad v z
    have hcover : N y ⊆ (N y).filter (bad u) ∪ (N y).filter (bad v) ∪ J := by
      intro z hz
      by_cases hu' : bad u z <;> by_cases hv' : bad v z <;> simp [J, hz, hu', hv']
    have hcard : ((N y).card : ℝ) ≤
        (((N y).filter (bad u)).card : ℝ) + (((N y).filter (bad v)).card : ℝ) + J.card := by
      exact_mod_cast (card_le_card hcover).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    refine (show 2 * k ≤ (J.card : ℝ) by linarith [hgood u hu, hgood v hv]).trans ?_
    rw [← card_inv J]
    refine Nat.cast_le.mpr (card_le_convolution_inv fun z hz ↦ ?_)
    simpa [bad, div_eq_mul_inv] using (mem_filter.mp (mem_inv'.mp hz)).2
  have hQ := mul_card_le_of_le_convolution P P⁻¹ Q t fun _ h ↦ (mem_filter.mp h).2
  have hQ' : (Q.card : ℝ) ≤ 16 * L ^ 4 * A.card := by
    apply le_of_mul_le_mul_left _ ht
    calc
      _ ≤ (P.card : ℝ) * P⁻¹.card := hQ
      _ = (P.card : ℝ) ^ 2 := by rw [card_inv, sq]
      _ ≤ (L * A.card) ^ 2 := by gcongr
      _ = _ := by dsimp [t]; field_simp
  refine ⟨D, hDN.trans (filter_subset _ _), hsize, ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 2 * k by positivity)
  calc
    _ ≤ (Q.card : ℝ) * Q⁻¹.card := mul_card_le_of_le_convolution _ _ _ _ hquot
    _ = (Q.card : ℝ) ^ 2 := by rw [card_inv, sq]
    _ ≤ (16 * L ^ 4 * A.card) ^ 2 := by gcongr
    _ = _ := by dsimp [k]; field_simp; ring

-- The equality of left quotients in a rectangle is equivalent to that of its right quotients.
private lemma quotient_energy (D : Finset G) : D.mulEnergy D⁻¹ = D⁻¹.mulEnergy D := by
  refine card_nbij' (fun p ↦ ((p.1.2⁻¹, p.2.2), (p.1.1, p.2.1⁻¹)))
    (fun p ↦ ((p.2.1, p.1.1⁻¹), (p.2.2⁻¹, p.1.2))) ?_ ?_ (by simp [Set.LeftInvOn])
    (by simp [Set.LeftInvOn]) <;>
  · rintro ⟨⟨a, b⟩, c, d⟩ h
    simp only [coe_filter, mem_product, mem_inv', Set.mem_ofPred_eq, inv_inv] at h ⊢
    refine ⟨by tauto, ?_⟩
    first
    | rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h.2, mul_inv_cancel_right]
    | rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, h.2, mul_inv_cancel_right]

private lemma popular_right_quotients (D : Finset G) (M : ℝ) (hM : 0 < M)
    (hD : D.Nonempty) (hquot : ((D / D).card : ℝ) ≤ M * D.card) :
    ∃ R : Finset G, 1 ∈ R ∧ R⁻¹ = R ∧
      (∀ r ∈ R, (D.card : ℝ) / (2 * M) ≤ D⁻¹.convolution D r) ∧
      ∃ g : G, (D.card : ℝ) / (2 * M) ≤ (((g • R) ∩ D).card : ℝ) := by
  have hn : 0 < (D.card : ℝ) := by exact_mod_cast hD.card_pos
  have hc : (D.card : ℝ) ^ 4 ≤ ((D / D).card : ℝ) * D⁻¹.mulEnergy D := by
    have h : D.card ^ 4 ≤ (D / D).card * D.mulEnergy D⁻¹ := by
      simpa only [div_eq_mul_inv, card_inv, ← pow_add] using le_card_mul_mul_mulEnergy D D⁻¹
    rw [quotient_energy] at h
    exact_mod_cast h
  have he : 2 * ((D.card : ℝ) / (2 * M)) * (D⁻¹.card * D.card) ≤ D⁻¹.mulEnergy D := by
    have hh := hc.trans (mul_le_mul_of_nonneg_right hquot (Nat.cast_nonneg _))
    apply le_of_mul_le_mul_left _ (mul_pos hM hn)
    rw [card_inv]
    convert hh using 1
    field_simp
  obtain ⟨R, hR, hmass⟩ := popular_products D⁻¹ D (by positivity) hD he
  have hsymm : R⁻¹ = R := by
    ext r
    rw [mem_inv', hR, hR, convolution_inv, inv_inv, ← mem_inv', mul_inv_rev, inv_inv]
  obtain ⟨g, -, hg⟩ := exists_le_of_sum_le hD (f := fun _ ↦ (D.card : ℝ) / (2 * M))
    (by simpa [mul_comm] using hmass)
  have hgR : (D.card : ℝ) / (2 * M) ≤ (((g • R) ∩ D).card : ℝ) := by
    refine hg.trans (Nat.cast_le.mpr ?_)
    rw [← card_inv]
    refine card_le_card fun x hx ↦ ?_
    obtain ⟨hxD, hxR⟩ := mem_filter.mp (mem_inv'.mp hx)
    rw [← hsymm, mem_inv', mul_inv_rev, inv_inv] at hxR
    exact mem_inter.mpr ⟨inv_smul_mem_iff.mp hxR, by simpa using hxD⟩
  refine ⟨R, (hR 1).mpr ⟨?_, hgR.trans ?_⟩, hsymm, fun r hr ↦ ((hR r).mp hr).2, g, hgR⟩
  · simpa [nonempty_iff_ne_empty] using hD
  · rw [← card_inter_smul_inv]
    simpa using card_le_card (inter_subset_right (s₁ := g • R) (s₂ := D))

-- A popular factor supplies many pairs in the two smaller product sets for each output.
private lemma popular_quotient_growth (D R T : Finset G) (t : ℝ)
    (hR : ∀ r ∈ R, t ≤ D⁻¹.convolution D r) :
    t * ((T * R * D⁻¹).card : ℝ) ≤ ((T * D⁻¹).card : ℝ) * (D / D).card := by
  rw [div_eq_mul_inv]
  apply mul_card_le_of_le_convolution
  intro z hz
  obtain ⟨ar, har, c, hc, rfl⟩ := mem_mul.mp hz
  obtain ⟨a, ha, r, hr, rfl⟩ := mem_mul.mp har
  refine (hR r hr).trans (Nat.cast_le.mpr (card_le_card_of_injOn
    (fun p : G × G ↦ (a * p.1, p.2 * c)) ?_ ?_))
  · intro p hp
    obtain ⟨hpD, hpr⟩ := mem_filter.mp hp
    obtain ⟨hpu, hpv⟩ := mem_product.mp hpD
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mul_mem_mul ha hpu, mul_mem_mul hpv hc⟩,
      by simp only [mul_assoc, ← mul_assoc p.1, hpr]⟩
  · intro p _ q _ h
    exact Prod.ext (mul_left_cancel (congrArg Prod.fst h)) (mul_right_cancel (congrArg Prod.snd h))

private lemma popular_quotient_powers (D R : Finset G) (M : ℝ) (hM : 0 < M)
    (hD : D.Nonempty) (hquot : ((D / D).card : ℝ) ≤ M * D.card)
    (hR : ∀ r ∈ R, (D.card : ℝ) / (2 * M) ≤ D⁻¹.convolution D r) :
    ∀ j : ℕ, ((R ^ j).card : ℝ) ≤ (2 * M ^ 2) ^ j * D.card := by
  have hn : 0 < (D.card : ℝ) := by exact_mod_cast hD.card_pos
  have hstep (T : Finset G) :
      ((T * R * D⁻¹).card : ℝ) ≤ (2 * M ^ 2) * (T * D⁻¹).card := by
    have hh := (popular_quotient_growth D R T _ hR).trans
      (mul_le_mul_of_nonneg_left hquot (Nat.cast_nonneg _))
    rw [div_mul_eq_mul_div] at hh
    have hh' := (div_le_iff₀ (by positivity : 0 < 2 * M)).mp hh
    apply le_of_mul_le_mul_left _ hn
    convert hh' using 1
    ring
  have hpower (j : ℕ) : ((R ^ j * D⁻¹).card : ℝ) ≤ (2 * M ^ 2) ^ j * D.card := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ R, pow_succ' (2 * M ^ 2), mul_assoc (2 * M ^ 2)]
        exact (hstep (R ^ j)).trans (mul_le_mul_of_nonneg_left ih (by positivity))
  intro j
  exact (Nat.cast_le.mpr (card_le_card_mul_right hD.inv)).trans (hpower j)

private lemma approximate_cover (A : Finset G) (L : ℝ) (hL : 2 ≤ L) (hA : A.Nonempty)
    (hE : 2 * (A.card : ℝ) ^ 3 / L ≤ A.mulEnergy A) :
    ∃ H : Finset G, H⁻¹ = H ∧
      (∃ X : Finset G, X⁻¹ = X ∧ X ⊆ H * H ∧ (X.card : ℝ) ≤ L ^ 238 ∧ H * H ⊆ X * H) ∧
      (H.card : ℝ) ≤ L ^ 86 * A.card ∧
      ∃ g : G, (A.card : ℝ) / L ^ 24 ≤ (((g • H) ∩ A).card : ℝ) := by
  have hL₀ : 0 < L := by linarith
  obtain ⟨D, hDA, hDcard, hquot⟩ := extraction A L hL₀ hA hE
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hD : D.Nonempty := by
    have hp := (div_pos hn (by positivity : 0 < 2 * L)).trans_le hDcard
    exact card_pos.mp (by exact_mod_cast hp)
  have hAD : (A.card : ℝ) ≤ 2 * L * D.card := by
    simpa only [mul_comm (2 * L)] using (div_le_iff₀ (by positivity : 0 < 2 * L)).mp hDcard
  have hlocal : ((D / D).card : ℝ) ≤ L ^ 21 * D.card := by
    calc
      _ ≤ 1024 * L ^ 9 * A.card := hquot
      _ ≤ 1024 * L ^ 9 * (2 * L * D.card) := by gcongr
      _ = (2048 * L ^ 10) * D.card := by ring
      _ ≤ (L ^ 11 * L ^ 10) * D.card := by
        gcongr
        exact (by norm_num : (2048 : ℝ) = 2 ^ 11).le.trans (pow_le_pow_left₀ (by norm_num) hL _)
      _ = _ := by rw [← pow_add]
  obtain ⟨R, hRone, hRs, hRpop, g, hg⟩ :=
    popular_right_quotients D (L ^ 21) (by positivity) hD hlocal
  have hpow (j : ℕ) : ((R ^ j).card : ℝ) ≤ L ^ (43 * j) * D.card := by
    have hbase : 2 * (L ^ 21) ^ 2 ≤ L ^ 43 := by
      calc
        _ ≤ L * (L ^ 21) ^ 2 := by gcongr
        _ = _ := by ring
    calc
      _ ≤ (2 * (L ^ 21) ^ 2) ^ j * D.card :=
        popular_quotient_powers D R _ (by positivity) hD hlocal hRpop j
      _ ≤ (L ^ 43) ^ j * D.card := by gcongr
      _ = _ := by rw [pow_mul]
  have hRcard : (D.card : ℝ) ≤ L ^ 22 * R.card := by
    have hi : ((((g • R) ∩ D).card : ℕ) : ℝ) ≤ R.card := by
      exact Nat.cast_le.mpr ((card_le_card inter_subset_left).trans
        (card_smul_finset_le (a := g) (s := R)))
    have h := (div_le_iff₀ (by positivity : 0 < 2 * L ^ 21)).mp (hg.trans hi)
    calc
      _ ≤ (R.card : ℝ) * (2 * L ^ 21) := h
      _ ≤ (R.card : ℝ) * (L * L ^ 21) := by gcongr
      _ = _ := by ring
  have hfive : (((R ^ 4 * R).card : ℕ) : ℝ) ≤ L ^ 237 * R.card := by
    rw [← pow_succ]
    calc
      _ ≤ L ^ 215 * D.card := hpow 5
      _ ≤ L ^ 215 * (L ^ 22 * R.card) := by gcongr
      _ = _ := by ring
  obtain ⟨F, hF, hFcard, hcov⟩ := ruzsa_covering_mul ⟨1, hRone⟩ hfive
  let H := R ^ 2
  have hHs : H⁻¹ = H := by simp [H, ← inv_pow, hRs]
  have hHH : H * H = R ^ 4 := by
    change R ^ 2 * R ^ 2 = R ^ 4
    rw [← pow_add]
  let X := F ∪ F⁻¹
  have hXs : X⁻¹ = X := by
    ext a
    simp [X, mem_inv', or_comm]
  have hXcard : (X.card : ℝ) ≤ L ^ 238 := by
    calc
      _ ≤ (F.card : ℝ) + F⁻¹.card := by exact_mod_cast card_union_le F F⁻¹
      _ = 2 * F.card := by rw [card_inv]; ring
      _ ≤ 2 * L ^ 237 := by gcongr
      _ ≤ L * L ^ 237 := by gcongr
      _ = _ := by ring
  have hX : X ⊆ H * H := by
    change F ∪ F⁻¹ ⊆ H * H
    rw [hHH]
    refine union_subset hF ?_
    simpa [← inv_pow, hRs] using inv_subset_inv hF
  refine ⟨H, hHs, ⟨X, hXs, hX, hXcard, ?_⟩, ?_, g, ?_⟩
  · rw [hHH]
    have hh : R / R = H := by
      change R / R = R ^ 2
      rw [div_eq_mul_inv, hRs, sq]
    rw [hh] at hcov
    exact hcov.trans (mul_subset_mul subset_union_left (Subset.rfl))
  · exact (hpow 2).trans (by gcongr)
  · have hrH : R ⊆ H := by
      simpa only [pow_one] using pow_subset_pow_right hRone (by decide : 1 ≤ (2 : ℕ))
    have hmeet : (D.card : ℝ) / (2 * L ^ 21) ≤ (((g • H) ∩ A).card : ℝ) :=
      hg.trans (Nat.cast_le.mpr (card_le_card (inter_subset_inter
        (smul_finset_subset_smul_finset hrH) hDA)))
    refine le_trans ?_ hmeet
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = (A.card : ℝ) * (2 * L ^ 21) := rfl
      _ ≤ (2 * L * D.card) * (2 * L ^ 21) := by gcongr
      _ = (D.card : ℝ) * (4 * L ^ 22) := by ring
      _ ≤ (D.card : ℝ) * (L ^ 2 * L ^ 22) := by
        gcongr
        exact (by norm_num : (4 : ℝ) = 2 ^ 2).le.trans (pow_le_pow_left₀ (by norm_num) hL _)
      _ = _ := by rw [← pow_add]

end

/-- **Non-commutative Balog–Szemerédi–Gowers theorem.** There exist absolute constants
$C_1, C_2 > 0$ such that the following holds. Let $G$ be a group, $A \subseteq G$ a finite
nonempty set, and $K \ge 1$ a real number whose multiplicative energy satisfies
$E_\times(A) \ge |A|^3 / K$, where $E_\times(A)$ is the number of quadruples
$(a_1, a_2, a_3, a_4) \in A^4$ with $a_1 a_2 = a_3 a_4$. Then there is a finite symmetric
set $H \subseteq G$ with $H^{-1} = H$ and a finite symmetric set $X \subseteq H \cdot H$
such that $X^{-1} = X$, $|X| \le C_1 K^{C_1}$, and $H \cdot H \subseteq X \cdot H$.
Moreover, $|H| \le C_2 K^{C_2} |A|$ and some left translate $gH$ meets $A$ in at least
$|A| / (C_2 K^{C_2})$ elements.

The constants are taken in `ℕ`. The energy is `Finset.mulEnergy`, which counts
$a_1 a_3 = a_2 a_4$; this equals the displayed count by swapping the middle coordinates.

Source: T. Tao, *Product set estimates for non-commutative groups*, Combinatorica 28(5)
(2008), 547–594, Theorem 5.4(iv) and Definition 3.8,
https://doi.org/10.1007/s00493-008-2271-7. -/
public theorem noncommutativeBalogSzemerediGowers :
    ∃ C1 C2 : ℕ, 0 < C1 ∧ 0 < C2 ∧
      ∀ {G : Type*} [Group G] [DecidableEq G] (A : Finset G) (K : ℝ),
        A.Nonempty → 1 ≤ K →
        (A.card : ℝ) ^ 3 / K ≤ (Finset.mulEnergy A A : ℝ) →
        ∃ H : Finset G,
          H⁻¹ = H ∧
          (∃ X : Finset G,
            X⁻¹ = X ∧
            X ⊆ H * H ∧
            (X.card : ℝ) ≤ (C1 : ℝ) * K ^ C1 ∧
            H * H ⊆ X * H) ∧
          (H.card : ℝ) ≤ (C2 : ℝ) * K ^ C2 * (A.card : ℝ) ∧
          (∃ g : G, (A.card : ℝ) / ((C2 : ℝ) * K ^ C2) ≤ (((g • H) ∩ A).card : ℝ))
    := by
  let C : ℕ := 2 ^ 238
  have hC : 0 < C := by positivity
  refine ⟨C, C, hC, hC, ?_⟩
  intro G _ _ A K hA hK hE
  let L := 2 * K
  have hL : 2 ≤ L := by dsimp [L]; linarith
  have hL₁ : 1 ≤ L := by linarith
  have he : 2 * (A.card : ℝ) ^ 3 / L ≤ A.mulEnergy A := by
    convert hE using 1
    dsimp [L]
    ring
  have hbound : L ^ 238 ≤ (C : ℝ) * K ^ C := by
    have hlarge : 238 ≤ C := by norm_num [C]
    calc
      _ = (C : ℝ) * K ^ 238 := by simp only [L, C, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK hlarge) (Nat.cast_nonneg _)
  obtain ⟨H, hH, ⟨X, hX, hsub, hcard, hcov⟩, hsize, g, hg⟩ :=
    approximate_cover A L hL hA he
  refine ⟨H, hH, ⟨X, hX, hsub, hcard.trans hbound, hcov⟩, ?_, g, ?_⟩
  · exact hsize.trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ hL₁ (by decide : 86 ≤ 238)).trans hbound) (Nat.cast_nonneg _))
  · exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity : 0 < L ^ 24)
      ((pow_le_pow_right₀ hL₁ (by decide : 24 ≤ 238)).trans hbound)).trans hg

end WantedExt.GraphTheory.NoncommutativeBalogSzemerediGowers
