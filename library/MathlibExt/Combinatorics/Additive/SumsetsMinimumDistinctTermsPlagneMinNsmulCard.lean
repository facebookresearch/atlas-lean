/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.GroupAction.Blocks
import all MathlibExt.Combinatorics.Additive.Kneser

/-!
# Smallest iterated sumsets in cyclic groups

For `1 ≤ k ≤ m` and `1 ≤ h`, `plagne_min_nsmul_card` evaluates the smallest
cardinality of an `h`-fold sumset of a `k`-element subset of `ZMod m`.
Consecutive cosets give the upper bound. Kneser's addition theorem, applied
after saturating by the final sumset's stabilizer, gives the matching lower bound.

## References

* Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
  Article A12, Theorem 6 (Plagne) (`integers-2025-A12-thm-6`).
-/

/-
The stabilizer helpers used below are imported from `MathlibExt.Combinatorics.Additive.Kneser`.
That module contains the adaptation of Mantas Bakšys and Yaël Dillies's Apache 2.0 code and
its source notice.
-/

open Function MulAction
open scoped Pointwise

namespace Finset

/-- Kneser's theorem in terms of `Finset.addStab`. -/
private lemma add_kneser_addStab
    {G : Type*} [AddCommGroup G] [DecidableEq G] {s t : Finset G} (hs : s.Nonempty)
    (ht : t.Nonempty) :
    #(s + (s + t).addStab) + #(t + (s + t).addStab) ≤ #(s + t) + #(s + t).addStab := by
  have h := MetaMathlibExt.add_kneser hs ht
  rwa [← coe_addStab (hs.add ht), ← coe_add, ← coe_add, Set.ncard_coe_finset,
    Set.ncard_coe_finset, ← SetLike.coe_sort_coe, ← coe_addStab (hs.add ht), Nat.card_coe_set_eq,
    Set.ncard_coe_finset] at h

end Finset

namespace MetaMathlibExt

@[expose] public section

open scoped Pointwise

private def cosetBlock (d n r : ℕ) : Finset (ZMod (d * n)) :=
  ((Finset.range r) ×ˢ (Finset.range d)).image fun ij =>
    ((ij.1 + ij.2 * n : ℕ) : ZMod (d * n))

private lemma card_cosetBlock_le (d n r : ℕ) :
    (cosetBlock d n r).card ≤ r * d := by
  exact (Finset.card_image_le).trans_eq (by simp)

private lemma card_cosetBlock (d n r : ℕ) (hr : r ≤ n) :
    (cosetBlock d n r).card = r * d := by
  unfold cosetBlock
  rw [Finset.card_image_of_injOn ?_]
  · simp only [Finset.card_product, Finset.card_range]
  · intro a ha b hb hab
    have ha : a.1 < r ∧ a.2 < d :=
      ⟨Finset.mem_range.mp (Finset.mem_product.mp ha).1,
        Finset.mem_range.mp (Finset.mem_product.mp ha).2⟩
    have hb : b.1 < r ∧ b.2 < d :=
      ⟨Finset.mem_range.mp (Finset.mem_product.mp hb).1,
        Finset.mem_range.mp (Finset.mem_product.mp hb).2⟩
    have hlt (i j : ℕ) (hi : i < r) (hj : j < d) : i + j * n < d * n := by
      have hi' : i < n := hi.trans_le hr
      have hj' : j + 1 ≤ d := hj
      have hm := Nat.mul_le_mul_right n hj'
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    have he := CharP.natCast_injOn_Iio (ZMod (d * n)) (d * n)
      (hlt a.1 a.2 ha.1 ha.2) (hlt b.1 b.2 hb.1 hb.2) hab
    have han : a.1 < n := ha.1.trans_le hr
    have hbn : b.1 < n := hb.1.trans_le hr
    have ha_mod : (a.1 + a.2 * n) % n = a.1 := by simp [Nat.mod_eq_of_lt han]
    have hb_mod : (b.1 + b.2 * n) % n = b.1 := by simp [Nat.mod_eq_of_lt hbn]
    have hfirst : a.1 = b.1 := by rw [← ha_mod, ← hb_mod, he]
    have hprod : a.2 * n = b.2 * n := by omega
    exact Prod.ext hfirst (Nat.eq_of_mul_eq_mul_right (by omega) hprod)

private lemma cosetBlock_add_subset (d n r s : ℕ) (hd : 0 < d) :
    cosetBlock d n r + cosetBlock d n s ⊆ cosetBlock d n (r + s - 1) := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨⟨i', j'⟩, hij', rfl⟩ := Finset.mem_image.mp hb
  simp only [Finset.mem_product, Finset.mem_range] at hij hij'
  refine Finset.mem_image.mpr ⟨(i + i', (j + j') % d), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨by omega, Nat.mod_lt _ hd⟩
  · have hzero : (((j + j') / d * (d * n) : ℕ) : ZMod (d * n)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have he : i + j * n + (i' + j' * n) =
        i + i' + (j + j') % d * n + (j + j') / d * (d * n) := by
      calc
        i + j * n + (i' + j' * n) = i + i' + (j + j') * n := by ring
        _ = i + i' + ((j + j') % d + (j + j') / d * d) * n := by
          rw [Nat.mul_comm ((j + j') / d) d, Nat.mod_add_div]
        _ = _ := by ring
    change ((i + i' + (j + j') % d * n : ℕ) : ZMod (d * n)) =
      (i + j * n : ℕ) + (i' + j' * n : ℕ)
    symm
    rw [← Nat.cast_add, he, Nat.cast_add, hzero, add_zero]

private lemma nsmul_cosetBlock_subset (d n q h : ℕ) (hd : 0 < d) (hq : 1 ≤ q) :
    h • cosetBlock d n q ⊆ cosetBlock d n (h * (q - 1) + 1) := by
  induction h with
  | zero =>
    rw [zero_nsmul, zero_mul, zero_add, ← Finset.singleton_zero]
    apply Finset.singleton_subset_iff.mpr
    exact Finset.mem_image.mpr ⟨(0, 0), by simp [hd], by simp⟩
  | succ h ih =>
    rw [succ_nsmul]
    have he : h * (q - 1) + 1 + q - 1 = (h + 1) * (q - 1) + 1 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact (Finset.add_subset_add ih (Finset.Subset.refl _)).trans
      (he ▸ cosetBlock_add_subset d n (h * (q - 1) + 1) q hd)

private lemma exists_card_nsmul_card_le (m k h d : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hd : 0 < d) (hdm : d ∣ m) :
    ∃ A : Finset (ZMod m), A.card = k ∧
      (h • A).card ≤ (h * ((k + d - 1) / d) - h + 1) * d := by
  obtain ⟨n, rfl⟩ := hdm
  let q := (k + d - 1) / d
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hd).mpr (by simp; omega)
  have hqn : q ≤ n := by
    apply (Nat.div_le_iff_le_mul hd).mpr
    simpa only [Nat.mul_comm n d] using Nat.sub_le_sub_right
      (Nat.add_le_add_right hkm d) 1
  have hround : k ≤ q * d := by
    have he := Nat.mod_add_div (k + d - 1) d
    have hlt := Nat.mod_lt (k + d - 1) hd
    have he' : (k + d - 1) % d + q * d = k + d - 1 := by
      simpa only [q, Nat.mul_comm d] using he
    omega
  obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq (s := cosetBlock d n q) (n := k)
    (by rw [card_cosetBlock d n q hqn]; exact hround)
  refine ⟨A, hcard, ?_⟩
  have hs := (Finset.nsmul_subset_nsmul_left (n := h) hA).trans
    (nsmul_cosetBlock_subset d n q h hd hq)
  have he : h * (q - 1) + 1 = h * q - h + 1 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  exact (Finset.card_le_card hs).trans ((card_cosetBlock_le d n _).trans_eq (by rw [he]))

private lemma minimum_nsmul_card_le (m k h : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    sInf ((fun A : Finset (ZMod m) => (h • A).card) '' {A | A.card = k}) ≤
      sInf ((fun d => (h * ((k + d - 1) / d) - h + 1) * d) '' (m.divisors : Set ℕ)) := by
  have hm : m ≠ 0 := by omega
  have hne : ((fun d => (h * ((k + d - 1) / d) - h + 1) * d) ''
      (m.divisors : Set ℕ)).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (Nat.mem_divisors_self m hm)⟩
  obtain ⟨d, hd, he⟩ := Nat.sInf_mem hne
  have hd' := Nat.mem_divisors.mp hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 (by omega)
  obtain ⟨A, hcard, hbound⟩ := exists_card_nsmul_card_le m k h d hk hkm hdpos hd'.1
  exact (Nat.sInf_le (Set.mem_image_of_mem _ hcard)).trans (hbound.trans_eq he)

open Finset

private lemma nsmul_stabilizer {G : Type*} [AddCommGroup G] [DecidableEq G]
    (C : Finset G) (h : ℕ) (hh : 1 ≤ h) : h • C.addStab = C.addStab := by
  induction h, hh using Nat.le_induction with
  | base => exact one_nsmul _
  | succ h _ ih => rw [succ_nsmul, ih, addStab_add_addStab]
private lemma exists_divisor_formula_le_card (m k h : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hh : 1 ≤ h)
    (A : Finset (ZMod m)) (hcard : A.card = k) :
    ∃ d ∈ m.divisors, (h * ((k + d - 1) / d) - h + 1) * d ≤ (h • A).card := by
  let : NeZero m := ⟨by omega⟩
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  let H := (h • A).addStab
  let d := H.card
  let B := A + H
  have hH : H.Nonempty := hA.nsmul.addStab
  have hd : 0 < d := hH.card_pos
  have hB : B.Nonempty := hA.add hH
  have hprod : h • B = h • A := by
    rw [nsmul_add, nsmul_stabilizer _ h hh, add_addStab]
  let S := AddAction.stabilizer (ZMod m) (h • A : Set (ZMod m))
  have hS : Nat.card S = d := by
    unfold S
    rw [← coe_nsmul]
    rw [← SetLike.coe_sort_coe, ← coe_addStab (s := h • A) hA.nsmul]
    simp [d, H]
  have hdm : d ∣ m := by
    have hc := AddSubgroup.card_addSubgroup_dvd_card S
    simpa only [hS, Nat.card_eq_fintype_card, ZMod.card] using hc
  have hbound (j : ℕ) (hj : 1 ≤ j) (hjh : j ≤ h) :
      j * B.card ≤ (j • B).card + (j - 1) * d := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have ih' := ih (by omega)
      have hsub : ((j + 1) • B).addStab ⊆ H := by
        have hs : ((j + 1) • B).addStab ⊆
            ((j + 1) • B + (h - (j + 1)) • B).addStab :=
          subset_addStab_add_left hB.nsmul
        rwa [← add_nsmul, Nat.add_sub_of_le hjh, hprod] at hs
      have hJ : (j • B + B).addStab.Nonempty := (hB.nsmul.add hB).addStab
      have hK : (j • B).card + B.card ≤
          (j • B + B).card + (j • B + B).addStab.card :=
        (add_le_add (card_le_card_add_right hJ) (card_le_card_add_right hJ)).trans
          (add_kneser_addStab hB.nsmul hB)
      rw [← succ_nsmul] at hK
      have hJcard : ((j + 1) • B).addStab.card ≤ d := card_le_card hsub
      have hjmul : j * d = (j - 1) * d + d := by
        calc
          j * d = (j - 1 + 1) * d := by rw [Nat.sub_add_cancel hj]
          _ = (j - 1) * d + d := by ring
      rw [Nat.succ_mul, Nat.add_sub_cancel]
      omega
  have hBd : d ∣ B.card := card_addStab_dvd_card_add_addStab A (h • A)
  have hkB : k ≤ B.card := hcard ▸ card_le_card_add_right hH
  have hceil : ((k + d - 1) / d) * d ≤ B.card := by
    obtain ⟨q, hq⟩ := hBd
    have hq' : (k + d - 1) / d ≤ q := by
      apply (Nat.div_le_iff_le_mul hd).mpr
      rw [Nat.mul_comm q d]
      omega
    exact (Nat.mul_le_mul_right d hq').trans_eq (by simpa [Nat.mul_comm] using hq.symm)
  have hb := hbound h hh le_rfl
  refine ⟨d, Nat.mem_divisors.mpr ⟨hdm, by omega⟩, ?_⟩
  have hc := Nat.mul_le_mul_left h hceil
  rw [hprod] at hb
  let q := (k + d - 1) / d
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hd).mpr (by simp; omega)
  have hqd : q * d = (q - 1) * d + d := by
    calc
      q * d = (q - 1 + 1) * d := by rw [Nat.sub_add_cancel hq]
      _ = (q - 1) * d + d := by ring
  have hhd : h * d = (h - 1) * d + d := by
    calc
      h * d = (h - 1 + 1) * d := by rw [Nat.sub_add_cancel hh]
      _ = (h - 1) * d + d := by ring
  have heq : h * (q * d) = h * ((q - 1) * d) + h * d := by rw [hqd, Nat.mul_add]
  have hfmt : (h * q - h + 1) * d = h * ((q - 1) * d) + d := by
    rw [← Nat.mul_sub_one, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have hc' : h * (q * d) ≤ (h • A).card + (h - 1) * d := hc.trans hb
  rw [heq, hhd] at hc'
  change (h * q - h + 1) * d ≤ (h • A).card
  rw [hfmt]
  omega

/-- **Plagne's theorem on the smallest iterated sumsets in cyclic groups.** Let $m$, $k$ and $h$
be natural numbers with $1 \le k \le m$ and $h \ge 1$. For a subset $A$ of
$\mathbb{Z}_m = \mathbb{Z}/m\mathbb{Z}$ let $hA = \{a_1 + \dots + a_h : a_1, \dots, a_h \in A\}$
be its $h$-fold sumset. Then the minimum of $|hA|$ over all $k$-element subsets
$A \subseteq \mathbb{Z}_m$ is
$$\min\{(h \lceil k/d \rceil - h + 1)\, d : d \text{ a positive divisor of } m\}.$$

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
Article A12, Theorem 6 (Plagne) (`integers-2025-A12-thm-6`). -/
public theorem plagne_min_nsmul_card (m k h : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hh : 1 ≤ h) :
    sInf ((fun A : Finset (ZMod m) => (h • A).card) '' {A | A.card = k}) =
      sInf ((fun d => (h * ((k + d - 1) / d) - h + 1) * d) '' (m.divisors : Set ℕ))
    := by
  apply Nat.le_antisymm (minimum_nsmul_card_le m k h hk hkm)
  obtain ⟨A, hcard, -⟩ := exists_card_nsmul_card_le m k h m hk hkm (by omega) dvd_rfl
  have hne : ((fun A : Finset (ZMod m) => (h • A).card) ''
      {A | A.card = k}).Nonempty := ⟨_, Set.mem_image_of_mem _ hcard⟩
  obtain ⟨B, hB, he⟩ := Nat.sInf_mem hne
  change B.card = k at hB
  obtain ⟨d, hd, hbound⟩ := exists_divisor_formula_le_card m k h hk hkm hh B hB
  exact (Nat.sInf_le (Set.mem_image_of_mem
    (fun d => (h * ((k + d - 1) / d) - h + 1) * d) hd)).trans (hbound.trans_eq he)

end

end MetaMathlibExt
