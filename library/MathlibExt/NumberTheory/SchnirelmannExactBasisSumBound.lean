/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Schnirelmann

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Schnirelmann density of a sum with an exact additive basis

A finite-prefix proof combines truncated Plünnecke growth with induction on the prefix length.
When the prefix can be split without losing the lower density bound on the tail, the two smaller
estimates add. Otherwise the least element of a nonempty subset reaches an entire tail after `k`
additions. This gives a lower bound for the `k`-step growth ratio, and Bernoulli's inequality turns
the resulting power bound into the stated linear density increment.

## References

* [H. Plünnecke, *Eine zahlentheoretische Anwendung der Graphentheorie*](https://doi.org/10.1515/crll.1970.243.171), J. Reine Angew. Math. 243 (1970), 171–183.
* [I. Z. Ruzsa, *Sumsets and structure*](https://www.math.cmu.edu/~af1p/Teaching/AdditiveCombinatorics/Additive-Combinatorics.pdf), Chapter 4, §7, Theorem 7.1 and Exercise 79.
* [G. Petridis, *New Proofs of Plünnecke-type Estimates for Product Sets in Groups*](https://arxiv.org/abs/1101.3507), Proposition 2.1, adapted here to truncated sums.
* [T. F. Bloom, *Erdős Problems*, Problem 35](https://www.erdosproblems.com/35), exact-basis variant.

The prior [Lean formalization by Codex and GPT-5.6 Sol](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos35.lean#L1738) uses weighted separators in the truncated addition graph. The proof below instead uses a direct translate-by-translate argument and does not import that formalization.
-/

open scoped Pointwise

namespace Finset

private def cutAdd (N : ℕ) (X B : Finset ℕ) : Finset ℕ :=
  (X + B) ∩ Icc 1 N

private lemma mem_cutAdd {N y : ℕ} {X B : Finset ℕ} :
    y ∈ cutAdd N X B ↔ (∃ x ∈ X, ∃ b ∈ B, x + b = y) ∧ y ∈ Icc 1 N := by
  simp only [cutAdd, mem_inter, mem_add]

private lemma cutAdd_mono {N : ℕ} {X Y B C : Finset ℕ} (hXY : X ⊆ Y) (hBC : B ⊆ C) :
    cutAdd N X B ⊆ cutAdd N Y C :=
  inter_subset_inter (add_subset_add hXY hBC) Subset.rfl

-- If the final sum is in the interval, the intermediate sum cannot have overflowed.
private lemma cutAdd_cutAdd {N : ℕ} {X : Finset ℕ} (hX : X ⊆ Icc 1 N) (C B : Finset ℕ) :
    cutAdd N (cutAdd N X C) B = cutAdd N X (C + B) := by
  ext y
  simp only [mem_cutAdd, mem_add]
  constructor
  · rintro ⟨⟨z, ⟨⟨x, hx, c, hc, rfl⟩, _⟩, b, hb, hz⟩, hy⟩
    exact ⟨⟨x, hx, c + b, ⟨c, hc, b, hb, rfl⟩, by omega⟩, hy⟩
  · rintro ⟨⟨x, hx, _, ⟨c, hc, b, hb, rfl⟩, hz⟩, hy⟩
    have hx' := mem_Icc.mp (hX hx)
    have hy' := mem_Icc.mp hy
    exact ⟨⟨x + c, ⟨⟨x, hx, c, hc, rfl⟩, mem_Icc.mpr (by omega)⟩, b, hb, by omega⟩, hy⟩

private lemma card_cutAdd_cutAdd_le {N : ℕ} {X B : Finset ℕ} {d : ℝ}
    (hX : X ⊆ Icc 1 N) (hd : ((cutAdd N X B).card : ℝ) = d * X.card)
    (hmin : ∀ Y ⊆ X, d * Y.card ≤ (cutAdd N Y B).card) (C : Finset ℕ) :
    ((cutAdd N (cutAdd N X C) B).card : ℝ) ≤ d * (cutAdd N X C).card := by
  induction C using Finset.induction_on with
  | empty => simp [cutAdd]
  | insert t C _ ih =>
    let P := cutAdd N X C
    let P' := cutAdd N X (insert t C)
    let Q := cutAdd N P B
    let Q' := cutAdd N P' B
    -- Discard inputs whose new translate either overflows or was already covered.
    let O := X.filter (fun x => x + t ∉ Icc 1 N ∨ x + t ∈ P)
    have hO : O ⊆ X := filter_subset _ _
    have hOmem {x : ℕ} (hx : x ∈ X) : x ∈ O ↔ x + t ∉ Icc 1 N ∨ x + t ∈ P := by
      simp [O, hx]
    have hP : P ⊆ P' := cutAdd_mono Subset.rfl (subset_insert _ _)
    have hQ : Q ⊆ Q' := cutAdd_mono hP Subset.rfl
    have hPdiff : P' \ P = (X \ O).image (fun x => x + t) := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyP', hyP⟩ := mem_sdiff.mp hy
        obtain ⟨⟨x, hx, c, hc, rfl⟩, hyI⟩ := mem_cutAdd.mp hyP'
        rcases mem_insert.mp hc with rfl | hc
        · exact mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hx, fun hxO =>
            ((hOmem hx).mp hxO).elim (fun h => h hyI) hyP⟩, rfl⟩
        · exact (hyP (mem_cutAdd.mpr ⟨⟨x, hx, c, hc, rfl⟩, hyI⟩)).elim
      · intro hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        obtain ⟨hxX, hxO⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨mem_cutAdd.mpr
          ⟨⟨x, hxX, t, mem_insert_self _ _, rfl⟩,
            not_not.mp (fun h => hxO ((hOmem hxX).mpr (Or.inl h)))⟩,
          fun h => hxO ((hOmem hxX).mpr (Or.inr h))⟩
    -- A new output has a new intermediate point. Translating back by `t` puts it
    -- in `cutAdd N X B`, but it cannot be reached from `O` before that translation.
    have hQdiff : Q' \ Q ⊆ ((cutAdd N X B) \ (cutAdd N O B)).image (fun x => x + t) := by
      intro y hy
      obtain ⟨hyQ', hyQ⟩ := mem_sdiff.mp hy
      obtain ⟨⟨z, hz, b, hb, hzb⟩, hyI⟩ := mem_cutAdd.mp hyQ'
      have hz_new : z ∈ P' \ P := mem_sdiff.mpr
        ⟨hz, fun hzP => hyQ (mem_cutAdd.mpr ⟨⟨z, hzP, b, hb, hzb⟩, hyI⟩)⟩
      rw [hPdiff] at hz_new
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz_new
      have hxX := (mem_sdiff.mp hx).1
      have hxI := mem_Icc.mp (hX hxX)
      have hyI' := mem_Icc.mp hyI
      refine mem_image.mpr ⟨x + b, mem_sdiff.mpr ⟨?_, ?_⟩, by omega⟩
      · exact mem_cutAdd.mpr ⟨⟨x, hxX, b, hb, rfl⟩, mem_Icc.mpr (by omega)⟩
      · intro hzO
        obtain ⟨⟨x', hx'O, b', hb', hxb⟩, _⟩ := mem_cutAdd.mp hzO
        have hx'X := hO hx'O
        have hx'I := mem_Icc.mp (hX hx'X)
        have hx'tI : x' + t ∈ Icc 1 N := mem_Icc.mpr (by omega)
        have hx'tP := ((hOmem hx'X).mp hx'O).resolve_left (fun h => h hx'tI)
        exact hyQ (mem_cutAdd.mpr ⟨⟨x' + t, hx'tP, b', hb', by omega⟩, hyI⟩)
    have hQle : (Q' \ Q).card ≤ (cutAdd N X B \ cutAdd N O B).card :=
      (card_le_card hQdiff).trans card_image_le
    have hPcard : ((X \ O).card : ℝ) + P.card = P'.card := by
      have h := card_sdiff_add_card_eq_card hP
      rw [hPdiff, card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)] at h
      exact_mod_cast h
    have hXcard : ((X \ O).card : ℝ) + O.card = X.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hO
    have hQcard : ((Q' \ Q).card : ℝ) + Q.card = Q'.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hQ
    have hBcard : ((cutAdd N X B \ cutAdd N O B).card : ℝ) + (cutAdd N O B).card =
        (cutAdd N X B).card := by
      exact_mod_cast card_sdiff_add_card_eq_card (cutAdd_mono (N := N) hO (Subset.rfl (s := B)))
    change (Q'.card : ℝ) ≤ d * P'.card
    calc
      (Q'.card : ℝ) = (Q' \ Q).card + Q.card := hQcard.symm
      _ ≤ (cutAdd N X B \ cutAdd N O B).card + d * P.card :=
        add_le_add (by exact_mod_cast hQle) ih
      _ = (cutAdd N X B).card - (cutAdd N O B).card + d * P.card := by
        rw [← hBcard, add_sub_cancel_right]
      _ ≤ d * X.card - d * O.card + d * P.card := by
        rw [hd]
        exact add_le_add (sub_le_sub_left (hmin O hO) _) le_rfl
      _ = d * P'.card := by
        rw [← hPcard, mul_add, ← mul_sub, ← hXcard, add_sub_cancel_right]

/-- A nonempty finite set of positive naturals contained in `[1, N]` has a nonempty subset
whose growth under every iterated addition by `B`, truncated to `[1, N]`, is bounded by
its containing set's one-step truncated growth ratio raised to the number of steps. -/
private lemma exists_truncated_pluennecke {N : ℕ} {A : Finset ℕ} (B : Finset ℕ)
    (hA : A ⊆ Icc 1 N) (hAn : A.Nonempty) :
    ∃ X ⊆ A, X.Nonempty ∧ ∀ k : ℕ,
      (((X + k • B) ∩ Icc 1 N).card : ℝ) / X.card ≤
        ((((A + B) ∩ Icc 1 N).card : ℝ) / A.card) ^ k := by
  let F := A.powerset.erase ∅
  let ratio (X : Finset ℕ) : ℝ := (cutAdd N X B).card / X.card
  have hAF : A ∈ F := mem_erase.mpr ⟨hAn.ne_empty, mem_powerset_self _⟩
  obtain ⟨X, hXF, hmin⟩ := exists_min_image F ratio ⟨A, hAF⟩
  have hXA : X ⊆ A := mem_powerset.mp (mem_erase.mp hXF).2
  have hXn : X.Nonempty := nonempty_iff_ne_empty.mpr (mem_erase.mp hXF).1
  have hX : X ⊆ Icc 1 N := hXA.trans hA
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hXn.card_pos
  have hd : ((cutAdd N X B).card : ℝ) = ratio X * X.card :=
    (div_mul_cancel₀ _ hXpos.ne').symm
  have hmin' : ∀ Y ⊆ X, ratio X * Y.card ≤ (cutAdd N Y B).card := by
    intro Y hY
    obtain rfl | hYn := Y.eq_empty_or_nonempty
    · simp [cutAdd]
    have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hYn.card_pos
    exact (le_div_iff₀ hYpos).mp
      (hmin Y (mem_erase.mpr ⟨hYn.ne_empty, mem_powerset.mpr (hY.trans hXA)⟩))
  have hratio : 0 ≤ ratio X := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hgrow (k : ℕ) : ((cutAdd N X (k • B)).card : ℝ) ≤ ratio X ^ k * X.card := by
    induction k with
    | zero => simp [cutAdd, inter_eq_left.mpr hX]
    | succ k ih =>
      calc
        ((cutAdd N X ((k + 1) • B)).card : ℝ) = (cutAdd N (cutAdd N X (k • B)) B).card := by
          rw [add_nsmul, one_nsmul, cutAdd_cutAdd hX]
        _ ≤ ratio X * (cutAdd N X (k • B)).card := card_cutAdd_cutAdd_le hX hd hmin' _
        _ ≤ ratio X * (ratio X ^ k * X.card) := mul_le_mul_of_nonneg_left ih hratio
        _ = ratio X ^ (k + 1) * X.card := by rw [pow_succ', mul_assoc]
  refine ⟨X, hXA, hXn, fun k => ?_⟩
  change ((cutAdd N X (k • B)).card : ℝ) / X.card ≤ ratio A ^ k
  exact ((div_le_iff₀ hXpos).mpr (hgrow k)).trans (pow_le_pow_left₀ hratio (hmin A hAF) k)

end Finset

namespace MathlibExt.NumberTheory.SchnirelmannBasisSumErdosProblem35Wanted

open Finset

open Classical in
private noncomputable def slice (A : Set ℕ) (l n : ℕ) : Finset ℕ :=
  (Ioc l n).filter (· ∈ A)

private noncomputable abbrev pref (A : Set ℕ) (n : ℕ) : ℝ := (slice A 0 n).card

private def shift (A : Set ℕ) (l : ℕ) : Set ℕ := {j | l + j ∈ A}

open Classical in
private lemma slice_subset_interval (A : Set ℕ) (l n : ℕ) : slice A l n ⊆ Ioc l n :=
  filter_subset _ _

private lemma pref_le (A : Set ℕ) (n : ℕ) : pref A n ≤ n := by
  have h := card_le_card (slice_subset_interval A 0 n)
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  exact_mod_cast h

private lemma pref_mono (A : Set ℕ) {m n : ℕ} (hmn : m ≤ n) : pref A m ≤ pref A n := by
  exact_mod_cast card_le_card (show slice A 0 m ⊆ slice A 0 n from fun j hj => by
    simp only [slice, mem_filter, mem_Ioc] at hj ⊢
    exact ⟨⟨hj.1.1, hj.1.2.trans hmn⟩, hj.2⟩)

private lemma pref_split (A : Set ℕ) {m n : ℕ} (hmn : m ≤ n) :
    pref A n = pref A m + ((slice A m n).card : ℝ) := by
  have hunion : slice A 0 m ∪ slice A m n = slice A 0 n := by
    unfold slice
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le m) hmn]
  have hdisj : Disjoint (slice A 0 m) (slice A m n) :=
    (Ioc_disjoint_Ioc_of_le (le_refl m)).mono (slice_subset_interval _ _ _)
      (slice_subset_interval _ _ _)
  exact_mod_cast show (slice A 0 n).card = (slice A 0 m).card + (slice A m n).card from
    hunion ▸ card_union_of_disjoint hdisj

open Classical in
private lemma shift_pref (A : Set ℕ) (m t : ℕ) :
    ((slice A m (m + t)).card : ℝ) = pref (shift A m) t := by
  let f : ℕ ↪ ℕ := ⟨fun j => m + j, fun _ _ h => Nat.add_left_cancel h⟩
  have hf : (slice (shift A m) 0 t).map f = slice A m (m + t) := by
    apply Finset.ext
    intro j
    rw [mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨hi, hmem⟩ := mem_filter.1 hi
      have hit := mem_Ioc.1 hi
      change m + i ∈ slice A m (m + t)
      exact mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩, hmem⟩
    · intro hj
      obtain ⟨hj, hmem⟩ := mem_filter.1 hj
      obtain ⟨hmj, hjmt⟩ := mem_Ioc.1 hj
      have hsum : m + (j - m) = j := Nat.add_sub_of_le hmj.le
      refine ⟨j - m, mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩, ?_⟩, hsum⟩
      change m + (j - m) ∈ A
      rwa [hsum]
  rw [← hf, card_map]

private lemma shift_add_subset (A B : Set ℕ) (m : ℕ) :
    shift A m + B ⊆ shift (A + B) m := by
  intro j hj
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 hj
  exact Set.mem_add.2 ⟨m + a, ha, b, hb, Nat.add_assoc m a b⟩

private lemma pref_subset {A B : Set ℕ} (hAB : A ⊆ B) (n : ℕ) : pref A n ≤ pref B n := by
  exact_mod_cast card_le_card (show slice A 0 n ⊆ slice B 0 n from fun j hj => by
    simp only [slice, mem_filter] at hj ⊢
    exact ⟨hj.1, hAB hj.2⟩)

-- If no proper positive cut leaves a tail with all prefix densities at least α,
-- every proper tail has overall density at most α.
private lemma tail_le (A : Set ℕ) (α : ℝ) (n : ℕ)
    (hbad : ∀ m, 0 < m → m < n → ∃ t, t ≤ n - m ∧ pref (shift A m) t < α * t)
    (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) : pref A n ≤ pref A m + α * (n - m : ℕ) := by
  by_cases he : m = n
  · subst m
    simp
  have hlt : m < n := by omega
  obtain ⟨t, ht, hfail⟩ := hbad m hm hlt
  have htpos : 0 < t := by
    by_contra! h
    have : t = 0 := by omega
    subst t
    simp [pref, slice] at hfail
  have hmt : m + t ≤ n := by omega
  have hrec := tail_le A α n hbad (m + t) (by omega) hmt
  have hsplit := pref_split A (show m ≤ m + t by omega)
  rw [shift_pref] at hsplit
  have hlen : t + (n - (m + t)) = n - m := by omega
  have hlenR : (t : ℝ) + (↑(n - (m + t) : ℕ) : ℝ) = ↑(n - m : ℕ) := by exact_mod_cast hlen
  linarith only [hrec, hsplit, hfail, congrArg (α * ·) hlenR]
termination_by n - m
decreasing_by omega

private lemma increase_bound {a b : ℝ} {k : ℕ} (hk : k ≠ 0) (ha : 0 < a)
    (hab : a ≤ b) (ha1 : a ≤ 1) (hp : (a / b) ^ k ≤ a) :
    a + a * (1 - a) / k ≤ b := by
  have hb : 0 < b := ha.trans_le hab
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hbase : (-2 : ℝ) ≤ a / b - 1 := by
    have := div_nonneg ha.le hb.le
    linarith
  have h : 1 + (k : ℝ) * (a / b - 1) ≤ a := (one_add_mul_le_pow hbase k).trans (by
    rwa [show 1 + (a / b - 1) = a / b by ring])
  have hlinear : (1 - a) * b ≤ (k : ℝ) * (b - a) := by
    have heq : a / b - 1 = (a - b) / b := by field_simp
    rw [heq, ← mul_div_assoc] at h
    have h' := (div_le_iff₀ hb).1 (show (k : ℝ) * (a - b) / b ≤ a - 1 by linarith)
    nlinarith only [h']
  have hinc : a * (1 - a) / (k : ℝ) ≤ b - a :=
    (div_le_iff₀ hkR).2 (by
      have h0 := mul_le_mul_of_nonneg_right hab (sub_nonneg.2 ha1)
      linarith only [h0, hlinear, mul_comm a (1 - a), mul_comm b (1 - a), mul_comm (k : ℝ) (b - a)])
  linarith only [hinc]

private lemma increase_mono {α a : ℝ} {k : ℕ} (hk : k ≠ 0) (hα : α ≤ a)
    (ha : a ≤ 1) : α + α * (1 - α) / k ≤ a + a * (1 - a) / k := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hkpos : (0 : ℝ) < k := by linarith
  have H := mul_nonneg (sub_nonneg.2 hα) (show 0 ≤ (k : ℝ) + 1 - a - α by linarith)
  apply le_of_mul_le_mul_left _ hkpos
  have hcalc : (k : ℝ) * (a + a * (1 - a) / ↑k - (α + α * (1 - α) / ↑k)) =
      (a - α) * (↑k + 1 - a - α) := by
    field_simp [hkpos.ne']
    ring
  linarith only [hcalc, H]

private lemma prefix_mem {A : Set ℕ} {n j : ℕ} :
    j ∈ slice A 0 n ↔ j ∈ Icc 1 n ∧ j ∈ A := by
  simp only [slice, mem_filter, mem_Ioc, mem_Icc, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

private lemma sum_mem_iterate {V : Finset ℕ} {k : ℕ} (x : Fin k → ℕ) (hx : ∀ i, x i ∈ V) :
    ∑ i, x i ∈ k • V := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : (k + 1) • V = V + k • V := by rw [succ_nsmul, add_comm]
    rw [Fin.sum_univ_succ, hs]
    exact add_mem_add (hx 0) (ih (x ∘ Fin.succ) (fun i => hx i.succ))

open Classical in
private lemma clipped_basis {B : Set ℕ} {k n d : ℕ}
    (hB : ∀ j, ∃ x : Fin k → ℕ, (∀ i, x i ∈ B) ∧ j = ∑ i, x i) (hd : d ≤ n) :
    d ∈ k • (Iic n).filter (· ∈ B) := by
  obtain ⟨x, hx, hdx⟩ := hB d
  rw [hdx]
  apply sum_mem_iterate x
  intro i
  have hterm : x i ≤ ∑ j, x j := single_le_sum (fun j _ => Nat.zero_le (x j)) (mem_univ i)
  rw [← hdx] at hterm
  exact mem_filter.2 ⟨mem_Iic.2 (hterm.trans hd), hx i⟩

-- A subset's least element reaches the entire interval above it after k additions.
-- In the absence of a good split, the number of available starting points in that
-- same tail is at most the tail length times α.
open Classical in
private lemma prefix_expansion {A : Set ℕ} {n : ℕ} {α : ℝ} {X Y : Finset ℕ}
    (hα0 : 0 ≤ α) (hα : α * n ≤ pref A n) (hX : X.Nonempty) (hXA : X ⊆ slice A 0 n)
    (hbad : ∀ m, 0 < m → m < n → ∃ t, t ≤ n - m ∧ pref (shift A m) t < α * t)
    (hcover : ∀ a ∈ X, Icc a n ⊆ Y) :
    (n : ℝ) * X.card ≤ (Y.card : ℝ) * pref A n := by
  let a := X.min' hX
  have hax : a ∈ X := min'_mem _ _
  have ha := mem_Icc.1 (prefix_mem.1 (hXA hax)).1
  let m := a - 1
  have ham : a = m + 1 := by dsimp [m]; omega
  have hmn : m ≤ n := by omega
  have hrange : (Icc a n).card = n - m := by rw [Nat.card_Icc]; omega
  have hY : ((n - m : ℕ) : ℝ) ≤ Y.card := by
    exact_mod_cast hrange ▸ card_le_card (hcover a hax)
  by_cases hm : m = 0
  · have hY' : (n : ℝ) ≤ Y.card := by simpa [hm] using hY
    have hX' : (X.card : ℝ) ≤ pref A n := by exact_mod_cast card_le_card hXA
    exact mul_le_mul hY' hX' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · have hpart : X ⊆ slice A m n := by
      intro j hj
      have h := prefix_mem.1 (hXA hj)
      have hmin : a ≤ j := min'_le _ _ hj
      exact mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, (mem_Icc.1 h.1).2⟩, h.2⟩
    have hX' : (X.card : ℝ) ≤ ((slice A m n).card : ℝ) := by exact_mod_cast card_le_card hpart
    have htail := tail_le A α n hbad m (Nat.pos_of_ne_zero hm) hmn
    have hψ : (X.card : ℝ) ≤ α * (n - m : ℕ) := by
      linarith only [hX', htail, pref_split A hmn]
    calc
      (n : ℝ) * X.card ≤ (n : ℝ) * (α * (n - m : ℕ)) :=
        mul_le_mul_of_nonneg_left hψ (Nat.cast_nonneg _)
      _ = (↑(n - m : ℕ) : ℝ) * (α * n) := by ring
      _ ≤ Y.card * pref A n := mul_le_mul hY hα (mul_nonneg hα0 (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)

open Classical in
private lemma clipped_growth {A B : Set ℕ} {k n : ℕ} {α : ℝ}
    (hk : k ≠ 0) (hn : 0 < n) (hαpos : 0 < α) (hαA : α * n ≤ pref A n)
    (h0 : 0 ∈ B)
    (hB : ∀ j, ∃ x : Fin k → ℕ, (∀ i, x i ∈ B) ∧ j = ∑ i, x i)
    (hbad : ∀ m, 0 < m → m < n → ∃ t, t ≤ n - m ∧ pref (shift A m) t < α * t) :
    (α + α * (1 - α) / k) * n ≤ pref (A + B) n := by
  let U := slice A 0 n
  let V := (Iic n).filter (· ∈ B)
  let W := (U + V) ∩ Icc 1 n
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hu : (0 : ℝ) < U.card := (mul_pos hαpos hnR).trans_le hαA
  have hU : U ⊆ Icc 1 n := fun _ hj => (prefix_mem.1 hj).1
  have hUs : U ⊆ W := by
    intro j hj
    have hz : 0 ∈ V := mem_filter.2 ⟨mem_Iic.2 (Nat.zero_le _), h0⟩
    exact mem_inter.2 ⟨by simpa using add_mem_add hj hz, hU hj⟩
  have hUW : (U.card : ℝ) ≤ W.card := by exact_mod_cast card_le_card hUs
  have hw : (0 : ℝ) < W.card := hu.trans_le hUW
  have hW : (W.card : ℝ) ≤ pref (A + B) n := by
    exact_mod_cast card_le_card (show W ⊆ slice (A + B) 0 n from fun j hj => by
      obtain ⟨hab, hint⟩ := mem_inter.1 hj
      obtain ⟨a, ha, b, hb, he⟩ := Finset.mem_add.1 hab
      exact prefix_mem.2 ⟨hint, Set.mem_add.2 ⟨a, (prefix_mem.1 ha).2, b, (mem_filter.1 hb).2, he⟩⟩)
  have hUn : U.Nonempty := card_pos.1 (by exact_mod_cast hu)
  obtain ⟨X, hxU, hxne, hpow⟩ := exists_truncated_pluennecke V hU hUn
  let Y := (X + k • V) ∩ Icc 1 n
  have hcov : ∀ a ∈ X, Icc a n ⊆ Y := by
    intro a ha j hj
    have ⟨haj,hjn⟩ := mem_Icc.1 hj
    have hx := mem_Icc.1 (hU (hxU ha))
    have hB' : j - a ∈ k • V := clipped_basis hB (by omega)
    exact mem_inter.2 ⟨Finset.mem_add.2 ⟨a,ha,j - a,hB',Nat.add_sub_of_le haj⟩,
      mem_Icc.2 ⟨hx.1.trans haj,hjn⟩⟩
  have hmin := prefix_expansion hαpos.le hαA hxne hxU hbad hcov
  have hxp : (0 : ℝ) < X.card := Nat.cast_pos.2 hxne.card_pos
  have hlower : (n : ℝ) / U.card ≤ (Y.card : ℝ) / X.card :=
    (div_le_div_iff₀ hu hxp).2 hmin
  have huwp : ((U.card : ℝ) / W.card) ^ k ≤ (U.card : ℝ) / n := by
    have top : (n : ℝ) / U.card ≤ ((W.card : ℝ) / U.card) ^ k := hlower.trans (hpow k)
    rw [div_pow] at top ⊢
    apply (div_le_div_iff₀ (pow_pos hw _) hnR).2
    simpa only [mul_comm] using (div_le_div_iff₀ hu (pow_pos hu _)).1 top
  let a := (U.card : ℝ) / n
  let b := (W.card : ℝ) / n
  have haα : α ≤ a := (le_div_iff₀ hnR).2 hαA
  have hab : a ≤ b := div_le_div_of_nonneg_right hUW hnR.le
  have ha1 : a ≤ 1 := (div_le_iff₀ hnR).2 (by simpa using pref_le A n)
  have hd : a / b = (U.card : ℝ) / W.card := by
    dsimp [a,b]
    field_simp [hnR.ne',hw.ne']
  have hb := (increase_mono hk haα ha1).trans
    (increase_bound hk (hαpos.trans_le haα) hab ha1 (by simpa only [hd] using huwp))
  exact ((le_div_iff₀ hnR).1 (show _ ≤ (W.card : ℝ) / n from hb)).trans hW

-- Split at any proper prefix that leaves a tail whose prefixes meet the same lower bound.
-- If no such split exists, use the least-element bound and truncated Plünnecke.
private lemma prefix_bound {B : Set ℕ} {k : ℕ} (hk : k ≠ 0) (h0 : 0 ∈ B)
    (hB : ∀ j, ∃ x : Fin k → ℕ, (∀ i, x i ∈ B) ∧ j = ∑ i, x i) {α : ℝ} (hα : 0 < α)
    (A : Set ℕ) (n : ℕ) (hA : ∀ t ≤ n, α * t ≤ pref A t) :
    (α + α * (1 - α) / k) * n ≤ pref (A + B) n := by
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp [pref, slice]
    by_cases hgood : ∃ m, 0 < m ∧ m < n ∧ ∀ t ≤ n - m, α * t ≤ pref (shift A m) t
    · obtain ⟨m, hm, hmn, htail⟩ := hgood
      have hmt : m + (n - m) = n := Nat.add_sub_of_le hmn.le
      have hsplit := pref_split (A + B) hmn.le
      have hshift := shift_pref (A + B) m (n - m)
      rw [hmt] at hshift
      rw [hshift] at hsplit
      have hu := ih m hmn A (fun t ht => hA t (ht.trans hmn.le))
      have hv := ih (n - m) (by omega) (shift A m) htail
      have hmono := pref_subset (shift_add_subset A B m) (n - m)
      have hs : (m : ℝ) + (↑(n - m : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmt
      linarith only [hu,hv,hmono,hsplit,congrArg ((α + α * (1 - α) / k)* ·) hs]
    · have hbad : ∀ m, 0 < m → m < n → ∃ t, t ≤ n - m ∧ pref (shift A m) t < α * t := by
        intro m hm hmn
        by_contra! h
        exact hgood ⟨m,hm,hmn,h⟩
      exact clipped_growth hk (Nat.pos_of_ne_zero hn) hα (hA n le_rfl) h0 hB hbad

open Classical in
private lemma exact_basis_density (B : Set ℕ) (k : ℕ) (h0 : 0 ∈ B)
    (hB : ∀ j, ∃ x : Fin k → ℕ, (∀ i, x i ∈ B) ∧ j = ∑ i, x i) (A : Set ℕ) :
    schnirelmannDensity A + schnirelmannDensity A * (1 - schnirelmannDensity A) / k ≤
      schnirelmannDensity (A + B) := by
  have hk : k ≠ 0 := by
    rintro rfl
    obtain ⟨x, _, hx⟩ := hB 1
    simp at hx
  by_cases hα : schnirelmannDensity A = 0
  · simpa [hα] using (schnirelmannDensity_nonneg (A := A + B))
  refine le_schnirelmannDensity_iff.2 fun n hn => ?_
  exact (le_div_iff₀ (Nat.cast_pos.2 hn)).2
    (prefix_bound hk h0 hB (lt_of_le_of_ne schnirelmannDensity_nonneg (Ne.symm hα)) A n
      (fun _ _ => schnirelmannDensity_mul_le_card_filter))

@[expose] public section

open Classical in
/-- The exact-basis variant of Erdős Problem 35, with "additive basis of order `k`" in the sense of
Plünnecke's theorem (not erdosproblems.com's asymptotic one, under which the claim is false): if
`0 ∈ B` and every `n ∈ ℕ` is a sum of exactly `k` elements of `B`, then
`d_s(A + B) ≥ α + α (1 - α) / k` for every `A ⊆ ℕ`, where `α = d_s(A)` is the Schnirelmann
density. -/
def schnirelmannExactBasisSumBound : Prop :=
  ∀ (B : Set ℕ) (k : ℕ), 0 ∈ B → (∀ n : ℕ, ∃ x : Fin k → ℕ, (∀ i, x i ∈ B) ∧ n = ∑ i, x i) →
    ∀ A : Set ℕ, schnirelmannDensity A +
        schnirelmannDensity A * (1 - schnirelmannDensity A) / k ≤ schnirelmannDensity (A + B)

/--
Resolved true for the exact-basis variant only (bases in the sense of Plünnecke's theorem): if
`0 ∈ B` and every `n ∈ ℕ` is a sum of exactly `k` elements of `B`, Plünnecke proved
`d_s(A + B) ≥ d_s(A)^{1 - 1/k}` for every `A` with `d_s(A) > 0`, and `α^{1 - 1/k} ≥ α + α (1 - α)/k`
on `[0, 1]` (Ruzsa's observation; Erdős had the bound with `2k`). The statement uses that definition
because the resolution does: with erdosproblems.com's asymptotic definition (all large integers are
sums of at most `k` elements of `B`) the claim is false, e.g. `B = {0} ∪ [M, ∞)` and
`A = [1, L] ∪ [M + 1, ∞)` with `0 < L < M` give `d_s(A + B) = d_s(A) = L/M`. Source of the variant:
H. Plünnecke, Eine zahlentheoretische Anwendung der Graphentheorie, J. Reine Angew. Math. (1970),
171-183; related problem: T. F. Bloom, Erdős Problems, Problem #35, https://www.erdosproblems.com/35
(status PROVED (LEAN)), where Ruzsa observed that the claim follows from Plünnecke's inequality
d_s(A + B) ≥ d_s(A)^{1 - 1/k}, since α^{1 - 1/k} ≥ α + α(1 - α)/k for α ∈ [0, 1],
https://www.erdosproblems.com/35.
-/
theorem schnirelmannExactBasisSumBound_holds : schnirelmannExactBasisSumBound :=
  exact_basis_density

end

end MathlibExt.NumberTheory.SchnirelmannBasisSumErdosProblem35Wanted
