/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.Combinatorics.Enumerative.Partition.Overpartition
import MathlibExt.NumberTheory.DivisorCountParity
import MathlibExt.NumberTheory.RepresentationBySquarePlusTwiceSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smallest even parts in overpartitions

With the smallest part unmarked, each other size gives two choices of marking. Modulo four
only one and two sizes matter. The former give a divisor sum. For the latter we use Ferrers
conjugation when the gap is odd and count pairs of rectangles when it is even.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Smallest-even-part contribution of an overpartition.** For an overpartition $O$ of $n$,
let $s$ be the smallest part of $O$. The contribution of $O$ is the number of copies of $s$ in
$O$ if $s$ is even and not overlined, and $0$ otherwise; the empty overpartition, which has no
smallest part, contributes $0$.

Source: Robson da Silva, *Extending Congruences for the Number of Smallest Parts in Overpartitions
with Smallest Part Even*, INTEGERS 26 (2026), Article A62, Section 1 (definition of
`spt2‾(n)`) (not read; unverified). -/
public def overpartitionSpt2Contribution {n : ℕ} (O : Nat.Overpartition n) : ℕ :=
  if h : O.toPartition.parts.toFinset.Nonempty then
    let s := O.toPartition.parts.toFinset.min' h
    if Even s ∧ s ∉ O.overlines then O.toPartition.parts.count s else 0
  else
    0

/-- **Number of smallest even parts in overpartitions.** For a natural number $n$,
$\overline{\mathrm{spt2}}(n)$ is the number of smallest parts in the overpartitions of $n$ whose
smallest part is even and not overlined: the sum, over all overpartitions $O$ of $n$, of the
smallest-even-part contribution of $O$, which is the number of copies of the smallest part $s$
of $O$ when $s$ is even and not overlined, and $0$ otherwise (in particular when $O$ is empty).
For example $\overline{\mathrm{spt2}}(4) = 3$, from $4$ and $2 + 2$, while $\overline{2} + 2$
does not count; the values for $n = 0, \dots, 8$ are $0, 0, 1, 0, 3, 2, 6, 6, 15$.

Source: Robson da Silva, *Extending Congruences for the Number of Smallest Parts in Overpartitions
with Smallest Part Even*, INTEGERS 26 (2026), Article A62, Section 1 (not read; unverified). -/
public def overpartitionSpt2 (n : ℕ) : ℕ :=
  ∑ O : Nat.Overpartition n, overpartitionSpt2Contribution O

/-- **$\overline{\mathrm{spt2}}$ vanishes at zero.** Let $\overline{\mathrm{spt2}}(n)$ be the
number of smallest parts in the overpartitions of $n$ whose smallest part is even and not
overlined. Then $\overline{\mathrm{spt2}}(0) = 0$: the only overpartition of $0$ is empty and has
no smallest part.

Source: Robson da Silva, *Extending Congruences for the Number of Smallest Parts in Overpartitions
with Smallest Part Even*, INTEGERS 26 (2026), Article A62, Section 1 (not read; unverified). -/
public theorem overpartitionSpt2_zero : overpartitionSpt2 0 = 0 := by
  refine Finset.sum_eq_zero fun O _ => ?_
  have h : O.toPartition.parts = 0 := by
    exact Multiset.eq_zero_of_forall_notMem fun a ha =>
      absurd (Multiset.le_sum_of_mem ha)
        (by rw [O.toPartition.parts_sum]; exact Nat.not_le_of_lt (O.toPartition.parts_pos ha))
  simp [overpartitionSpt2Contribution]

/-- **Overpartitions with odd smallest part contribute nothing.** If $O$ is an overpartition of
$n$ with at least one part and the smallest part of $O$ is odd, then the smallest-even-part
contribution of $O$ is $0$.

Source: Robson da Silva, *Extending Congruences for the Number of Smallest Parts in Overpartitions
with Smallest Part Even*, INTEGERS 26 (2026), Article A62, Section 1 (not read; unverified). -/
public theorem overpartitionSpt2Contribution_eq_zero_of_odd {n : ℕ} (O : Nat.Overpartition n)
    (h : O.toPartition.parts.toFinset.Nonempty)
    (hodd : Odd (O.toPartition.parts.toFinset.min' h)) :
    overpartitionSpt2Contribution O = 0 := by
  simp [overpartitionSpt2Contribution, h, Nat.not_even_iff_odd.mpr hodd]

end

open Finset

namespace Spt2

variable {n : ℕ}

private def least (p : n.Partition) : ℕ :=
  if h : p.parts.toFinset.Nonempty then p.parts.toFinset.min' h else 0

private def single (n : ℕ) :=
  univ.filter fun p : n.Partition => p.parts.toFinset.card = 1 ∧ Even (least p)

private def double (n : ℕ) :=
  univ.filter fun p : n.Partition =>
    p.parts.toFinset.card = 2 ∧ Even (least p) ∧ Odd (p.parts.count (least p))

-- Sum first over the possible sets of overlines, excluding the smallest part.
private lemma markings (p : n.Partition) (a : ℕ) (ha : a ∈ p.parts.toFinset) :
    (∑ t : p.parts.toFinset.powerset, if a ∉ t.val then p.parts.count a else 0) =
      2 ^ (p.parts.toFinset.card - 1) * p.parts.count a := by
  rw [← sum_subtype p.parts.toFinset.powerset (fun _ => Iff.rfl)
    (fun t => if a ∉ t then p.parts.count a else 0), ← sum_filter]
  have h : {t ∈ p.parts.toFinset.powerset | a ∉ t} = (p.parts.toFinset.erase a).powerset := by
    ext; simp [subset_erase]
  rw [h, sum_const, card_powerset, card_erase_of_mem ha, smul_eq_mul]

private lemma split_count (n : ℕ) :
    (overpartitionSpt2 n : ZMod 4) =
      ↑(∑ p ∈ single n, p.parts.count (least p)) + 2 * (double n).card := by
  let e : (Σ p : n.Partition, p.parts.toFinset.powerset) ≃ Nat.Overpartition n :=
    { toFun := fun x => ⟨x.1, x.2.val, mem_powerset.mp x.2.property⟩
      invFun := fun O => ⟨O.toPartition, ⟨O.overlines, mem_powerset.mpr O.overlines_subset⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold overpartitionSpt2
  rw [← Equiv.sum_comp e, Fintype.sum_sigma, Nat.cast_sum, Nat.cast_sum, double,
    ← sum_boole (s := univ) (p := fun p : n.Partition =>
      p.parts.toFinset.card = 2 ∧ Even (least p) ∧ Odd (p.parts.count (least p))) (R := ZMod 4)]
  rw [single, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p.parts.toFinset.Nonempty
  · let a := p.parts.toFinset.min' h
    have ha : a ∈ p.parts.toFinset := min'_mem _ _
    have hl : least p = a := dite_eq_left h
    have hm : p.parts.toFinset.min' h = least p := hl.symm
    by_cases he : Even a
    · simp only [hl, overpartitionSpt2Contribution, e, Equiv.coe_fn_mk, dite_eq_left h, hm, he,
        true_and, and_true, markings p a ha]
      have hc := card_pos.mpr h
      rcases (show p.parts.toFinset.card = 1 ∨ p.parts.toFinset.card = 2 ∨
          3 ≤ p.parts.toFinset.card by omega) with h1 | h2 | h3
      · simp [h1]
      · rw [h2]
        have ht : (2 : ZMod 4) * (p.parts.count a : ZMod 4) =
            if Odd (p.parts.count a) then 2 else 0 := by
          split <;> rename_i ho
          · rw [← Nat.cast_ofNat (R := ZMod 4) (n := 2), ← Nat.cast_mul,
              ZMod.natCast_eq_natCast_iff]
            rw [Nat.odd_iff] at ho
            change 2 * p.parts.count a % 4 = 2 % 4
            omega
          · rw [← Nat.cast_ofNat (R := ZMod 4) (n := 2), ← Nat.cast_mul,
              ZMod.natCast_eq_zero_iff]
            rw [Nat.odd_iff] at ho
            change 4 ∣ 2 * p.parts.count a
            omega
        simp [ht]
      · have hd : 4 ∣ 2 ^ (p.parts.toFinset.card - 1) := pow_dvd_pow 2 (by omega :
            2 ≤ p.parts.toFinset.card - 1)
        rw [Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hd]
        simp [show p.parts.toFinset.card ≠ 1 by omega, show p.parts.toFinset.card ≠ 2 by omega]
    · simp only [overpartitionSpt2Contribution, e, Equiv.coe_fn_mk, dite_eq_left h, hm, hl, he,
        false_and, and_false, ite_false, sum_const_zero, Nat.cast_zero, mul_zero, add_zero]
  · have hc := not_nonempty_iff_eq_empty.mp h
    simp [overpartitionSpt2Contribution, e, hc]

private lemma least_mem (p : n.Partition) (h : 0 < p.parts.toFinset.card) :
    least p ∈ p.parts.toFinset := by
  rw [least, dite_eq_left (card_pos.mp h)]
  exact min'_mem _ _

private lemma single_sum (n : ℕ) :
    ∑ p ∈ single (2 * n), p.parts.count (least p) = ∑ d ∈ n.divisors, d := by
  rw [← Nat.sum_divisorsAntidiagonal (fun d _ => d)]
  let f (p : (2 * n).Partition) := (p.parts.count (least p), least p / 2)
  have shape (p : (2 * n).Partition) (hp : p ∈ single (2 * n)) :
      p.parts.toFinset = {least p} ∧ Even (least p) := by
    obtain ⟨hc, he⟩ := (mem_filter.mp hp).2
    have hm := least_mem p (by omega)
    obtain ⟨a, ha⟩ := card_eq_one.mp hc
    rw [ha, mem_singleton] at hm
    exact ⟨by rw [ha, hm], he⟩
  refine sum_bij (fun p _ => f p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hs, he⟩ := shape p hp
    have hm : least p ∈ p.parts := Multiset.mem_toFinset.mp (by rw [hs]; simp)
    have hsum := (sum_multiset_count p.parts).symm.trans p.parts_sum
    rw [hs, sum_singleton, smul_eq_mul] at hsum
    have hpos := Nat.mul_pos (Multiset.count_pos.mpr hm) (p.parts_pos hm)
    have hh : least p = 2 * (least p / 2) := by rw [Nat.even_iff] at he; omega
    apply Nat.mem_divisorsAntidiagonal.mpr
    refine ⟨?_, by omega⟩
    change p.parts.count (least p) * (least p / 2) = n
    nlinarith [congrArg (p.parts.count (least p) * ·) hh]
  · intro p hp q hq h
    obtain ⟨hs, he⟩ := shape p hp
    obtain ⟨ht, hf⟩ := shape q hq
    simp only [f, Prod.mk.injEq] at h
    rw [Nat.even_iff] at he hf
    have heq : least p = least q := by omega
    apply Nat.Partition.ext
    ext a
    by_cases ha : a = least p
    · subst a; exact h.1.trans (by rw [heq])
    · have hp' : a ∉ p.parts := by rw [← Multiset.mem_toFinset, hs]; simpa
      have hq' : a ∉ q.parts := by rw [← Multiset.mem_toFinset, ht, ← heq]; simpa
      rw [Multiset.count_eq_zero.mpr hp', Multiset.count_eq_zero.mpr hq']
  · rintro ⟨u, a⟩ h
    obtain ⟨hu, ha⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal h
    have he : u * a = n := (Nat.mem_divisorsAntidiagonal.mp h).1
    change u ≠ 0 at hu
    change a ≠ 0 at ha
    let p : (2 * n).Partition := ⟨Multiset.replicate u (2 * a), by
      intro d hd
      have := (Multiset.mem_replicate.mp hd).2
      omega, by simp only [Multiset.sum_replicate, smul_eq_mul]; rw [← he]; ring⟩
    have hs : p.parts.toFinset = {2 * a} := by simp [p, hu]
    have hl : least p = 2 * a := by simp [least, hs]
    refine ⟨p, mem_filter.mpr ⟨mem_univ _, by simp [hs, hl]⟩, ?_⟩
    simp [f, hl, p]

private abbrev Quad := ℕ × ℕ × ℕ × ℕ

private def box (n : ℕ) : Finset Quad :=
  Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n

-- Smallest size, gap between sizes, and the respective multiplicities.
private def shapes (n : ℕ) :=
  (box n).filter fun (s, b, u, v) => Even s ∧ Odd u ∧ s * u + (s + b) * v = n

private lemma mem_shapes {s b u v : ℕ} :
    (s, b, u, v) ∈ shapes n ↔ 0 < s ∧ 0 < b ∧ 0 < u ∧ 0 < v ∧ Even s ∧ Odd u ∧
      s * u + (s + b) * v = n := by
  simp only [shapes, box, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨hs, hb, hu, hv⟩, H⟩
    exact ⟨hs.1, hb.1, hu.1, hv.1, H⟩
  · rintro ⟨hs, hb, hu, hv, he, ho, rfl⟩
    refine ⟨⟨⟨hs, ?_⟩, ⟨hb, ?_⟩, ⟨hu, ?_⟩, hv, ?_⟩, he, ho, rfl⟩ <;> nlinarith

private lemma double_card (n : ℕ) : (double n).card = (shapes n).card := by
  let top (p : n.Partition) := if h : p.parts.toFinset.Nonempty then p.parts.toFinset.max' h else 0
  have ends (p : n.Partition) (hp : p ∈ double n) :
      least p < top p ∧ p.parts.toFinset = {least p, top p} := by
    have hc := (mem_filter.mp hp).2.1
    have hn := card_pos.mp (show 0 < p.parts.toFinset.card by omega)
    simp only [least, top, dite_eq_left hn]
    have hl := min'_lt_max'_of_card p.parts.toFinset (by omega)
    refine ⟨hl, (eq_of_subset_of_card_le ?_ ?_).symm⟩
    · simp [insert_subset_iff, min'_mem, max'_mem]
    · rw [hc, card_pair hl.ne]
  let f (p : n.Partition) :=
    (least p, top p - least p, p.parts.count (least p), p.parts.count (top p))
  refine card_bij (fun p _ => f p) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hlt, hs⟩ := ends p hp
    obtain ⟨_, he, ho⟩ := (mem_filter.mp hp).2
    have hl : least p ∈ p.parts := by rw [← Multiset.mem_toFinset, hs]; simp
    have ht : top p ∈ p.parts := by rw [← Multiset.mem_toFinset, hs]; simp
    have hsum := (sum_multiset_count p.parts).symm.trans p.parts_sum
    rw [hs, sum_pair hlt.ne, smul_eq_mul, smul_eq_mul] at hsum
    refine mem_shapes.mpr ⟨p.parts_pos hl, Nat.sub_pos_of_lt hlt, Multiset.count_pos.mpr hl,
      Multiset.count_pos.mpr ht, he, ho, ?_⟩
    rw [Nat.add_sub_of_le hlt.le, mul_comm, mul_comm (top p), hsum]
  · intro p hp q hq h
    obtain ⟨hlt, hs⟩ := ends p hp
    obtain ⟨hlt', ht⟩ := ends q hq
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨hl, hd, hu, hv⟩ := h
    have hh : top p = top q := by omega
    apply Nat.Partition.ext
    ext a
    by_cases ha : a = least p
    · subst a; exact hu.trans (by rw [hl])
    by_cases hb : a = top p
    · subst a; exact hv.trans (by rw [hh])
    have hp' : a ∉ p.parts := by rw [← Multiset.mem_toFinset, hs]; simp [ha, hb]
    have hq' : a ∉ q.parts := by rw [← Multiset.mem_toFinset, ht, ← hl, ← hh]; simp [ha, hb]
    rw [Multiset.count_eq_zero.mpr hp', Multiset.count_eq_zero.mpr hq']
  · rintro ⟨s, b, u, v⟩ h
    obtain ⟨hs, hb, hu, hv, he, ho, hn⟩ := mem_shapes.mp h
    let p : n.Partition :=
      ⟨Multiset.replicate u s + Multiset.replicate v (s + b), by
        intro d hd
        simp only [Multiset.mem_add, Multiset.mem_replicate] at hd
        omega, by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
                  rw [mul_comm, mul_comm v, hn]⟩
    have hsupp : p.parts.toFinset = {s, s + b} := by simp [p, hu.ne', hv.ne']
    have hl : least p = s := by simp [least, hsupp]
    have ht : top p = s + b := by
      have hne : p.parts.toFinset.Nonempty := by rw [hsupp]; simp
      rw [show top p = _ from dite_eq_left hne]
      simp [hsupp]
    have hlt : s < s + b := by omega
    have hc : p.parts.count s = u := by simp [p, Multiset.count_replicate, hb.ne']
    refine ⟨p, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [hsupp, card_pair hlt.ne, hl, hc]
      exact ⟨rfl, he, ho⟩
    · simp [f, hl, ht, p, Multiset.count_replicate, hb.ne']

-- Conjugation sends (s,b,u,v) to (v,u,b,s). For odd gaps it stays in the same class.
private def transpose : Quad → Quad := fun (s, b, u, v) => (v, u, b, s)

private lemma odd_gap {r : ℕ} (hr : r % 4 = 3) :
    Even ((shapes (8 * r)).filter fun q => Odd q.2.1).card := by
  let t := (shapes (8 * r)).filter fun q => Odd q.2.1
  have ro : Odd r := Nat.odd_iff.mpr (by omega)
  have hn : ¬ IsSquare r := by
    rintro ⟨a, rfl⟩
    rw [Nat.mul_mod] at hr
    have := Nat.mod_lt a (by decide : 0 < 4)
    interval_cases a % 4 <;> omega
  have hnon : Even (t.filter fun q => ¬transpose q = q).card := by
    apply even_card_of_involution (f := transpose)
    · rintro ⟨s, b, u, v⟩ h
      simp only [t, mem_filter, mem_shapes] at h ⊢
      simp only [transpose, Prod.mk.injEq, mem_shapes] at h ⊢
      obtain ⟨⟨⟨hs, hb, hu, hv, he, ho, hsum⟩, hodd⟩, hne⟩ := h
      have hev : Even v := by
        by_contra hnv
        have h1 := he.mul_right u
        have h2 := (he.add_odd hodd).mul (Nat.not_even_iff_odd.mp hnv)
        have h3 := h1.add_odd h2
        rw [hsum, Nat.odd_iff] at h3
        omega
      exact ⟨⟨⟨hv, hu, hb, hs, hev, hodd, by nlinarith⟩, ho⟩, by omega⟩
    · intro q _; rfl
    · exact fun _ h => (mem_filter.mp h).2
  -- The self-conjugate shapes give the strictly increasing factor pairs of 2r.
  let d := (2 * r).divisorsAntidiagonal
  have hpairs : (t.filter fun q => transpose q = q).card =
      (d.filter fun z => z.1 < z.2).card := by
    refine card_bij (fun q _ => (q.1 / 2, q.1 / 2 + q.2.1)) ?_ ?_ ?_
    · rintro ⟨s, b, u, v⟩ h
      simp only [t, mem_filter, mem_shapes] at h
      simp only [transpose, Prod.mk.injEq] at h
      obtain ⟨⟨⟨hs, hb, hu, hv, ⟨a, rfl⟩, ho, hsum⟩, hodd⟩, rfl, rfl, _, _⟩ := h
      simp only [d, mem_filter, Nat.mem_divisorsAntidiagonal, show (a + a) / 2 = a by omega]
      exact ⟨⟨by nlinarith, by omega⟩, by omega⟩
    · rintro ⟨s, b, u, v⟩ h ⟨s', b', u', v'⟩ h' heq
      simp only [t, mem_filter, mem_shapes, Nat.even_iff] at h h'
      simp only [transpose, Prod.mk.injEq] at h h' heq ⊢
      omega
    · rintro ⟨a, c⟩ h
      obtain ⟨hac, hlt⟩ := mem_filter.mp h
      obtain ⟨ha, hc⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hac
      have he : a * c = 2 * r := (Nat.mem_divisorsAntidiagonal.mp hac).1
      change a < c at hlt
      change a ≠ 0 at ha
      have ho : Odd (c - a) := by
        have hm : a * c % 4 = 2 := by rw [he]; omega
        rw [Nat.mul_mod] at hm
        rw [Nat.odd_iff]
        have := Nat.mod_lt a (by decide : 0 < 4)
        have := Nat.mod_lt c (by decide : 0 < 4)
        interval_cases ha4 : a % 4 <;> interval_cases hc4 : c % 4 <;> omega
      refine ⟨(2 * a, c - a, c - a, 2 * a), ?_, by simp [Nat.add_sub_of_le hlt.le]⟩
      simp only [t, mem_filter, mem_shapes]
      unfold transpose
      refine ⟨⟨⟨by omega, by omega, by omega, by omega, even_two_mul a, ho, ?_⟩, ho⟩, rfl⟩
      nlinarith [congrArg (a * ·) (Nat.add_sub_of_le hlt.le)]
  have hd : d.card = 2 * r.divisors.card := by
    rw [← Nat.card_divisors_two_mul_of_odd ro]
    simpa [d] using Nat.sum_divisorsAntidiagonal (n := 2 * r) (fun _ _ => (1 : ℕ))
  have hswap : (d.filter fun z => z.1 < z.2).card = (d.filter fun z => ¬z.1 < z.2).card := by
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨a, b⟩ h
      simp only [mem_coe, mem_filter, d, Nat.swap_mem_divisorsAntidiagonal] at h ⊢
      exact ⟨h.1, not_lt.mpr h.2.le⟩
    · rintro ⟨a, b⟩ h
      simp only [mem_coe, mem_filter, d, Nat.swap_mem_divisorsAntidiagonal] at h ⊢
      refine ⟨h.1, lt_of_le_of_ne (le_of_not_gt h.2) ?_⟩
      intro he
      change b = a at he
      have hh : a * b = 2 * r := (Nat.mem_divisorsAntidiagonal.mp h.1).1
      subst b
      have hm : a * a % 4 = 2 := by rw [hh]; omega
      rw [Nat.mul_mod] at hm
      have := Nat.mod_lt a (by decide : 0 < 4)
      interval_cases a % 4 <;> omega
  have hpair := card_filter_add_card_filter_not (s := d) (fun z => z.1 < z.2)
  have hsum := card_filter_add_card_filter_not (s := t) (fun q => transpose q = q)
  have hdiv := Nat.even_card_divisors_of_not_isSquare hn
  change Even t.card
  rw [Nat.even_iff] at hnon hdiv ⊢
  omega

-- Pairs of positive rectangles, the second counted with weight c.
private def rects (c n : ℕ) :=
  (box n).filter fun (x, y, z, w) => x * y + c * (z * w) = n

private lemma mem_rects {x y z w c : ℕ} (hc : 0 < c) :
    (x, y, z, w) ∈ rects c n ↔ 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
      x * y + c * (z * w) = n := by
  simp only [rects, box, mem_filter, mem_product, mem_Icc]
  constructor
  · omega
  · rintro ⟨hx, hy, hz, hw, rfl⟩
    have := Nat.le_mul_of_pos_left (z * w) hc
    refine ⟨⟨⟨hx, ?_⟩, ⟨hy, ?_⟩, ⟨hz, ?_⟩, hw, ?_⟩, rfl⟩ <;> nlinarith

private lemma rects_even {c : ℕ} (hc : 0 < c)
    (h : ∀ x z : ℕ, x * x + c * (z * z) ≠ n) : Even (rects c n).card := by
  apply even_card_of_involution (f := fun (x, y, z, w) => (y, x, w, z))
  · rintro ⟨x, y, z, w⟩ hm
    obtain ⟨hx, hy, hz, hw, he⟩ := (mem_rects hc).mp hm
    exact (mem_rects hc).mpr ⟨hy, hx, hw, hz, by rw [mul_comm y, mul_comm w, he]⟩
  · intro _ _; rfl
  · rintro ⟨x, y, z, w⟩ hm heq
    obtain ⟨_, _, _, _, he⟩ := (mem_rects hc).mp hm
    simp only [Prod.mk.injEq] at heq
    rw [heq.1, heq.2.2.1] at he
    exact h x z he

private lemma odd_rects_even (h₁ : ∀ x z : ℕ, x * x + 1 * (z * z) ≠ n)
    (h₂ : ∀ x z : ℕ, x * x + 2 * (z * z) ≠ n) :
    Even ((rects 1 n).filter fun q => Odd q.2.2.1).card := by
  have hc : ((rects 1 n).filter fun q => ¬Odd q.2.2.1).card = (rects 2 n).card := by
    symm
    refine card_bij (fun q _ => (q.1, q.2.1, 2 * q.2.2.1, q.2.2.2)) ?_ ?_ ?_
    · rintro ⟨x, y, z, w⟩ hm
      obtain ⟨hx, hy, hz, hw, he⟩ := (mem_rects (by decide : 0 < 2)).mp hm
      exact mem_filter.mpr ⟨(mem_rects (by decide : 0 < 1)).mpr
        ⟨hx, hy, Nat.mul_pos (by decide) hz, hw, by nlinarith⟩,
        Nat.not_odd_iff_even.mpr (even_two_mul z)⟩
    · rintro ⟨x, y, z, w⟩ _ ⟨x', y', z', w'⟩ _ he
      simp only [Prod.mk.injEq] at he ⊢
      omega
    · rintro ⟨x, y, z, w⟩ hm
      obtain ⟨ha, hb⟩ := mem_filter.mp hm
      obtain ⟨hx, hy, hz, hw, he⟩ := (mem_rects (by decide : 0 < 1)).mp ha
      obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp hb
      change z = a + a at ha
      subst z
      refine ⟨(x, y, a, w), (mem_rects (by decide : 0 < 2)).mpr
        ⟨hx, hy, by omega, hw, by nlinarith⟩, ?_⟩
      simp [two_mul]
  have h := card_filter_add_card_filter_not (s := rects 1 n) (fun q => Odd q.2.2.1)
  have he := rects_even (by decide) h₁
  have hf := rects_even (by decide) h₂
  rw [Nat.even_iff] at he hf ⊢
  omega

-- The two column heights u+v and v have opposite parity. Write the even one as 2x
-- and the odd one as z. Their widths are even; the width opposite z is a multiple of four.
private def fromRects : Quad → Quad := fun (x, y, z, w) =>
  if z < 2 * x then (2 * y, 4 * w, 2 * x - z, z) else (4 * w, 2 * y, z - 2 * x, 2 * x)

private lemma width {a b c d r : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 0) (hd : d % 2 = 1)
    (h : a * b + c * d = 8 * r) : c % 4 = 0 := by
  have hc : Nat.Coprime 4 d := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hd)).pow_left 2
  have hab : 4 ∣ a * b := mul_dvd_mul (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb)
  exact Nat.mod_eq_zero_of_dvd (hc.dvd_of_dvd_mul_right (by omega))

private lemma even_gap (r : ℕ) :
    ((shapes (8 * r)).filter fun q => ¬Odd q.2.1).card =
      ((rects 1 (2 * r)).filter fun q => Odd q.2.2.1).card := by
  symm
  have hm {x y z w : ℕ} : (x, y, z, w) ∈ (rects 1 (2 * r)).filter (fun q => Odd q.2.2.1) ↔
      (0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧ x * y + z * w = 2 * r) ∧ z % 2 = 1 := by
    rw [mem_filter, mem_rects (by decide : 0 < 1), one_mul, Nat.odd_iff]
  refine card_bij (fun q _ => fromRects q) ?_ ?_ ?_
  · rintro ⟨x, y, z, w⟩ h
    obtain ⟨⟨hx, hy, hz, hw, he⟩, ho⟩ := hm.mp h
    simp only [fromRects]
    split <;> rename_i hlt <;>
      simp only [mem_filter, mem_shapes, Nat.even_iff, Nat.odd_iff]
    · refine ⟨⟨by omega, by omega, by omega, hz, by omega, by omega, ?_⟩, by omega⟩
      nlinarith [congrArg (y * ·) (Nat.sub_add_cancel hlt.le)]
    · refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩, by omega⟩
      nlinarith [congrArg (w * ·) (Nat.sub_add_cancel (le_of_not_gt hlt))]
  · rintro ⟨x, y, z, w⟩ h ⟨x', y', z', w'⟩ h' he
    have hz := (hm.mp h).2
    have hz' := (hm.mp h').2
    simp only [fromRects] at he
    split at he <;> split at he <;> simp only [Prod.mk.injEq] at he ⊢ <;> omega
  · rintro ⟨s, b, u, v⟩ h
    rw [mem_filter, mem_shapes, Nat.even_iff, Nat.odd_iff, Nat.odd_iff] at h
    obtain ⟨⟨hs, hb, hu, hv, he, ho, hn⟩, hg⟩ := h
    change ¬b % 2 = 1 at hg
    by_cases hvo : v % 2 = 1
    · have hb4 : b % 4 = 0 := width (r := r) he (show (u + v) % 2 = 0 by omega) hvo
        (by nlinarith)
      refine ⟨((u + v) / 2, s / 2, v, b / 4), hm.mpr ⟨⟨by omega, by omega, hv, by omega, ?_⟩,
        hvo⟩, ?_⟩
      · rw [show s = 2 * (s / 2) by omega, show b = 4 * (b / 4) by omega] at hn
        nlinarith [congrArg (s / 2 * ·) (show u + v = 2 * ((u + v) / 2) by omega)]
      · have hu2 : 2 * ((u + v) / 2) = u + v := by omega
        simp only [fromRects, hu2]
        rw [ite_eq_left (show v < u + v by omega), Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
        exact ⟨by omega, by omega, by omega, rfl⟩
    · have hs4 : s % 4 = 0 := width (r := r) (show b % 2 = 0 by omega)
        (show v % 2 = 0 by omega) (show (u + v) % 2 = 1 by omega) (by nlinarith)
      refine ⟨(v / 2, b / 2, u + v, s / 4), hm.mpr ⟨⟨by omega, by omega, by omega, by omega, ?_⟩,
        by omega⟩, ?_⟩
      · rw [show s = 4 * (s / 4) by omega, show b = 2 * (b / 2) by omega,
          show v = 2 * (v / 2) by omega] at hn
        nlinarith [congrArg (s / 4 * ·) (show v = 2 * (v / 2) by omega)]
      · simp only [fromRects]; split <;> simp only [Prod.mk.injEq] <;> omega

private lemma sum_divisors_zero {r : ℕ} (hr : r % 4 = 3) :
    ((∑ d ∈ (4 * r).divisors, d : ℕ) : ZMod 4) = 0 := by
  have hc : Nat.Coprime 4 r := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).pow_left 2
  rw [hc.sum_divisors_mul, Nat.cast_mul]
  apply mul_eq_zero_of_right
  rw [← Nat.sum_divisorsAntidiagonal (fun d _ => d), Nat.cast_sum]
  -- Complementary divisors of r have residues 1 and 3, in either order.
  have pair {a b : ℕ} (h : (a, b) ∈ r.divisorsAntidiagonal) : (a + b) % 4 = 0 ∧ b ≠ a := by
    have he : a * b % 4 = 3 := by rw [(Nat.mem_divisorsAntidiagonal.mp h).1]; exact hr
    rw [Nat.mul_mod] at he
    have := Nat.mod_lt a (by decide : 0 < 4)
    have := Nat.mod_lt b (by decide : 0 < 4)
    interval_cases ha : a % 4 <;> interval_cases hb : b % 4 <;> omega
  refine sum_involution (fun q _ => q.swap) ?_ ?_
    (fun _ h => Nat.swap_mem_divisorsAntidiagonal.mpr h) (fun _ _ => rfl)
  · rintro ⟨a, b⟩ h
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero (pair h).1
  · rintro ⟨a, b⟩ h _ he
    exact (pair h).2 (congrArg Prod.fst he)

private lemma count_zero {r : ℕ} (hr : r % 4 = 3)
    (h₂ : ∀ x z : ℕ, x * x + 2 * (z * z) ≠ 2 * r) : overpartitionSpt2 (8 * r) % 4 = 0 := by
  have h₁ : ∀ x z : ℕ, x * x + 1 * (z * z) ≠ 2 * r := by
    intro x z he
    have h8 : (x * x + z * z) % 8 = 6 := by rw [one_mul] at he; omega
    rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod z] at h8
    have := Nat.mod_lt x (by decide : 0 < 8)
    have := Nat.mod_lt z (by decide : 0 < 8)
    interval_cases x % 8 <;> interval_cases z % 8 <;> contradiction
  have hd : Even (double (8 * r)).card := by
    rw [double_card, ← card_filter_add_card_filter_not (fun q => Odd q.2.1), even_gap]
    exact (odd_gap hr).add (odd_rects_even h₁ h₂)
  have hs : ((∑ p ∈ single (8 * r), p.parts.count (least p) : ℕ) : ZMod 4) = 0 := by
    rw [show 8 * r = 2 * (4 * r) by ring, single_sum, sum_divisors_zero hr]
  apply Nat.mod_eq_zero_of_dvd
  rw [← ZMod.natCast_eq_zero_iff, split_count, hs, zero_add]
  obtain ⟨a, ha⟩ := hd
  rw [ha, Nat.cast_add, ← two_mul, ← mul_assoc, show (2 : ZMod 4) * 2 = 0 by decide, zero_mul]

end Spt2

/--
**Congruences modulo 4 for $\overline{\mathrm{spt2}}$ at primes $p \equiv 5, 7 \pmod 8$.** Let
$\overline{\mathrm{spt2}}(N)$ be the number of smallest parts in the overpartitions of $N$ whose
smallest part is even and not overlined. Let $p > 3$ be a prime with $p \equiv 5 \pmod 8$ or
$p \equiv 7 \pmod 8$. Then for all natural numbers $k$ and $m$ with $p \nmid m$, the number
$\overline{\mathrm{spt2}}(32 p^{2k+1} m + 24 p^{2k+2})$ is divisible by $4$.

Source: Robson da Silva, *Extending Congruences for the Number of Smallest Parts in
Overpartitions with Smallest Part Even*, INTEGERS 26 (2026), Article A62, Theorem 3
(not read; unverified).
-/
public theorem overpartitionSpt2_prime_congruence
    (p k m : ℕ) (hp : Nat.Prime p) (hp3 : 3 < p)
    (hp8 : p % 8 = 5 ∨ p % 8 = 7) (hm : ¬p ∣ m) :
    overpartitionSpt2 (32 * p ^ (2 * k + 1) * m + 24 * p ^ (2 * k + 2)) % 4 = 0 := by
  let r := p ^ (2 * k + 1) * (4 * m + 3 * p)
  have hr : r % 4 = 3 := by
    have hsq : p ^ 2 ≡ 1 [MOD 4] := by
      change p ^ 2 % 4 = 1 % 4
      rw [sq, Nat.mul_mod]
      rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h <;> rw [h]
    have hpow : (p ^ 2) ^ k % 4 = 1 := by simpa [Nat.ModEq] using hsq.pow k
    unfold r
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.mul_mod _ p, hpow]
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h
    · rw [h, show (4 * m + 3 * p) % 4 = 3 by omega]
    · rw [h, show (4 * m + 3 * p) % 4 = 1 by omega]
  rw [show 32 * p ^ (2 * k + 1) * m + 24 * p ^ (2 * k + 2) = 8 * r by
    unfold r; rw [pow_succ p (2 * k + 1)]; ring]
  apply Spt2.count_zero hr
  intro x z he
  have heven := (sq_add_two_mul_sq_rep_iff (2 * r) (by omega)).mp
    ⟨x, z, by rw [sq, sq]; exact_mod_cast he⟩ p hp hp8
  have hp4 : ¬p ∣ 4 := by exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hp2 : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (lt_trans (by decide) hp3)
  have hnd : ¬p ∣ 4 * m + 3 * p := by
    intro hd
    exact (hp.dvd_mul.mp ((Nat.dvd_add_iff_left (dvd_mul_left p 3)).mpr hd)).elim hp4 hm
  have hpos := hp.pos
  unfold r at heven
  rw [Nat.factorization_mul (by decide) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hp2, Nat.factorization_eq_zero_of_not_dvd hnd,
    Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, Nat.even_iff]
    at heven
  omega

end MetaMathlibExt
