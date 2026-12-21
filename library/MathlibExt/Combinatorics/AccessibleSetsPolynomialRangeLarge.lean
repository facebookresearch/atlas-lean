/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import MathlibExt.Combinatorics.AccessibleSets
public import MathlibExt.Combinatorics.AccessibleSetsGrowth
public import MathlibExt.Combinatorics.AccessibleSetsQuotients
public import MathlibExt.Combinatorics.AccessibleSetsRecurrence
public import MathlibExt.Combinatorics.EvenFibonacciAccessibility
public import MathlibExt.Combinatorics.AccessibleSetsDegreeGrowth
public import MathlibExt.Combinatorics.FibonacciGapTwoColoring
public import MathlibExt.Combinatorics.AccessibleSetsRecurrenceAccessibilityEquivalences
public import MathlibExt.Combinatorics.AccessibleSetsFurstenbergWeissCorrespondence

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Positive polynomial values as common differences

`MetaMathlibExt.polynomial_range_large` follows by polynomial exhaustion induction.
At each degree we count distinct leading coefficients. Subtracting a polynomial of
least positive degree from translated polynomials reduces this count at that degree.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Polynomial Finset Filter

private def heads (S : Finset ℤ[X]) (i : ℕ) : Finset ℤ :=
  (S.filter fun p => p.natDegree = i).image leadingCoeff

private def Drops (R S : Finset ℤ[X]) (i : ℕ) : Prop :=
  (heads R i).card < (heads S i).card ∧
    ∀ j > i, (heads R j).card ≤ (heads S j).card

-- Peel off the lower degrees first, retaining the induction hypotheses for higher ones.
private lemma exhaustion (P : Finset ℤ[X] → Prop)
    (step : ∀ S, (∀ R i, 0 < i → Drops R S i → P R) → P S) (S : Finset ℤ[X]) :
    P S := by
  have aux (d : ℕ) (F : Finset ℤ[X])
      (h : ∀ R i, d < i → Drops R F i → P R) : P F := by
    induction d generalizing F with
    | zero => exact step F h
    | succ d ih =>
      suffices ∀ n : ℕ, ∀ G : Finset ℤ[X], (heads G (d + 1)).card ≤ n →
          (∀ R i, d + 1 < i → Drops R G i → P R) → P G from this _ F le_rfl h
      intro n
      induction n with
      | zero =>
        intro G hG hhigh
        apply ih G
        intro R i hi hd
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | he
        · exact False.elim ((Nat.not_lt_zero _) (hd.1.trans_le hG))
        exact hhigh R i he hd
      | succ n hn =>
        intro G hG hhigh
        apply ih G
        intro R i hi hd
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | he
        · apply hn R (Nat.le_of_lt_succ (hd.1.trans_le hG))
          intro U j hj hu
          exact hhigh U j hj ⟨hu.1.trans_le (hd.2 j hj),
            fun k hk => (hu.2 k hk).trans (hd.2 k (hj.trans hk))⟩
        exact hhigh R i he hd
  apply aux (S.sup natDegree) S
  intro R i hi hd
  obtain ⟨a, ha⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hd.1)
  obtain ⟨p, hp, _⟩ := mem_image.mp ha
  obtain ⟨hpS, rfl⟩ := mem_filter.mp hp
  exact False.elim (hi.not_ge (Finset.le_sup hpS))

private noncomputable def reduced (S : Finset ℤ[X]) (q : ℤ[X]) (T : Finset ℕ) :
    Finset ℤ[X] :=
  ((S.filter fun p => 0 < p.natDegree) ×ˢ T).image fun u => taylor (u.2 : ℤ) u.1 - q

private lemma reduced_drops (S : Finset ℤ[X]) (q : ℤ[X]) (hq : q ∈ S)
    (hqpos : 0 < q.natDegree)
    (hmin : ∀ p ∈ S, 0 < p.natDegree → q.natDegree ≤ p.natDegree) (T : Finset ℕ) :
    Drops (reduced S q T) S q.natDegree := by
  have sub (i : ℕ) (hi : q.natDegree ≤ i) :
      heads (reduced S q T) i ⊆
        ((heads S i).erase (q.coeff i)).image (fun a => a - q.coeff i) := by
    intro a ha
    obtain ⟨g, hg, rfl⟩ := mem_image.mp ha
    obtain ⟨hg, hdeg⟩ := mem_filter.mp hg
    obtain ⟨⟨p, t⟩, hpt, rfl⟩ := mem_image.mp hg
    obtain ⟨hp, hp'⟩ := mem_filter.mp (mem_product.mp hpt).1
    change (taylor (t : ℤ) p - q).natDegree = i at hdeg
    have he : p.natDegree = i := by
      apply le_antisymm
      · rw [← natDegree_taylor p (t : ℤ)]
        exact (natDegree_sub_le_iff_left hi).mp hdeg.le
      · rw [← hdeg]
        exact (natDegree_sub_le _ _).trans (max_le (natDegree_taylor ..).le (hmin p hp hp'))
    have hl : (taylor (t : ℤ) p - q).leadingCoeff = p.leadingCoeff - q.coeff i := by
      rw [leadingCoeff, hdeg, coeff_sub, ← he, coeff_taylor_natDegree]
    refine mem_image.mpr ⟨p.leadingCoeff, mem_erase.mpr ⟨?_, mem_image.mpr
      ⟨p, mem_filter.mpr ⟨hp, he⟩, rfl⟩⟩, hl.symm⟩
    intro heq
    have hz := leadingCoeff_eq_zero.mp (hl.trans (sub_eq_zero.mpr heq))
    rw [hz, natDegree_zero] at hdeg
    omega
  constructor
  · apply lt_of_le_of_lt ((card_le_card (sub _ le_rfl)).trans card_image_le)
    exact card_erase_lt_of_mem (mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, rfl⟩, rfl⟩)
  · intro j hj
    exact ((card_le_card (sub j hj.le)).trans card_image_le).trans (card_le_card (erase_subset ..))

-- Subtract the constant term implicitly, so every displacement vanishes at zero.
private def shiftVal (p : ℤ[X]) (n : ℕ) : ℤ := p.eval (n : ℤ) - p.eval 0

private def Pattern (S : Finset ℤ[X]) {α : Type} (c : ℤ → α) (x : ℤ) (n : ℕ) (a : α) :
    Prop :=
  ∀ p ∈ S, 0 < p.natDegree → c (x + shiftVal p n) = a

private lemma pattern_apply {S : Finset ℤ[X]} {α : Type} {c : ℤ → α} {x : ℤ} {n : ℕ}
    (h : Pattern S c x n (c x)) (p : ℤ[X]) (hp : p ∈ S) :
    c (x + shiftVal p n) = c x := by
  by_cases hd : 0 < p.natDegree
  · exact h p hp hd
  rw [eq_C_of_natDegree_le_zero (Nat.le_of_not_gt hd)]
  simp [shiftVal]

private def Ramsey (S : Finset ℤ[X]) : Prop :=
  ∀ (α : Type) [Fintype α] (N : ℕ), ∃ (B : Finset ℤ) (T : Finset ℕ),
    ∀ c : ℤ → α, ∃ x ∈ B, ∃ n ∈ T, N ≤ n ∧ Pattern S c x n (c x)

-- A fan records distinct colors of patterns about a common center. A match with
-- the center finishes the argument, otherwise we can add the center's color.
private lemma fans (S : Finset ℤ[X]) (q : ℤ[X])
    (ih : ∀ T, Ramsey (reduced S q T)) (α : Type) [Finite α] (N m : ℕ) :
    ∃ (B : Finset ℤ) (T : Finset ℕ), ∀ c : ℤ → α, ∃ x ∈ B, ∃ A : Finset α,
      (m ≤ A.card ∨ c x ∈ A) ∧ ∀ a ∈ A, ∃ t ∈ T, N ≤ t ∧ Pattern S c x t a := by
  classical
  let := Fintype.ofFinite α
  induction m with
  | zero =>
    exact ⟨{0}, ∅, fun _ => ⟨0, by simp, ∅, Or.inl (Nat.zero_le _), by simp⟩⟩
  | succ m hm =>
    obtain ⟨B, T, h⟩ := hm
    let U := insert 0 T
    let D := B ×ˢ (S ×ˢ U)
    let offset (u : ℤ × ℤ[X] × ℕ) := u.1 + shiftVal u.2.1 u.2.2
    obtain ⟨E, L, he⟩ := ih U (↥D → α) N
    let F := (E ×ˢ B).image fun z => z.1 + z.2
    refine ⟨F ∪ (F ×ˢ L).image (fun z => z.1 - shiftVal q z.2),
      T ∪ (L ×ˢ U).image (fun z => z.1 + z.2), ?_⟩
    intro c
    let v (y : ℤ) (u : ↥D) := c (y + offset u)
    obtain ⟨y, hy, n, hn, hnN, hv⟩ := he v
    obtain ⟨x, hx, A, hA, ha⟩ := h (fun z => c (y + z))
    have hf : y + x ∈ F := mem_image.mpr ⟨(y, x), mem_product.mpr ⟨hy, hx⟩, rfl⟩
    by_cases hc : c (y + x) ∈ A
    · refine ⟨y + x, mem_union_left _ hf, A, Or.inr hc, ?_⟩
      intro a hmem
      obtain ⟨t, ht, htN, ht'⟩ := ha a hmem
      refine ⟨t, mem_union_left _ ht, htN, fun p hp hd => ?_⟩
      rw [add_assoc]
      exact ht' p hp hd
    refine ⟨y + x - shiftVal q n, mem_union_right _ (mem_image.mpr
      ⟨(y + x, n), mem_product.mpr ⟨hf, hn⟩, rfl⟩), insert (c (y + x)) A,
      Or.inl (by rw [card_insert_of_notMem hc]; exact Nat.succ_le_succ (hA.resolve_right hc)), ?_⟩
    intro a ham
    obtain ⟨t, ht, ht'⟩ : ∃ t ∈ U, Pattern S (fun z => c (y + z)) x t a := by
      rcases mem_insert.mp ham with rfl | hmem
      · exact ⟨0, mem_insert_self .., fun p _ _ => by simp [shiftVal]⟩
      obtain ⟨t, ht, _, ht'⟩ := ha a hmem
      exact ⟨t, mem_insert_of_mem ht, ht'⟩
    refine ⟨n + t, mem_union_right _ (mem_image.mpr
      ⟨(n, t), mem_product.mpr ⟨hn, ht⟩, rfl⟩), by omega, ?_⟩
    intro p hp hd
    have hg : taylor (t : ℤ) p - q ∈ reduced S q U :=
      mem_image.mpr ⟨(p, t), mem_product.mpr ⟨mem_filter.mpr ⟨hp, hd⟩, ht⟩, rfl⟩
    let u : ↥D := ⟨(x, p, t), mem_product.mpr ⟨hx, mem_product.mpr ⟨hp, ht⟩⟩⟩
    have eq := congrFun (pattern_apply hv _ hg) u
    have hid : y + x - shiftVal q n + shiftVal p (n + t) =
        y + shiftVal (taylor (t : ℤ) p - q) n + (x + shiftVal p t) := by
      simp only [shiftVal, eval_sub, taylor_eval, zero_add, Nat.cast_add]
      ring
    rw [hid]
    exact eq.trans (ht' p hp hd)

private lemma polynomial_ramsey (S : Finset ℤ[X]) : Ramsey S := by
  classical
  apply exhaustion Ramsey _ S
  intro F ih α inst N
  by_cases h : (F.filter fun p => 0 < p.natDegree).Nonempty
  · obtain ⟨q, hq, hmin⟩ := exists_min_image _ natDegree h
    obtain ⟨hq, hd⟩ := mem_filter.mp hq
    have hs (T : Finset ℕ) : Ramsey (reduced F q T) :=
      ih _ _ hd (reduced_drops F q hq hd (fun p hp hp' => hmin p (mem_filter.mpr ⟨hp, hp'⟩)) T)
    obtain ⟨B, T, hfan⟩ := fans F q hs α N (Fintype.card α + 1)
    refine ⟨B, T, fun c => ?_⟩
    obtain ⟨x, hx, A, ha, hpat⟩ := hfan c
    exact ⟨x, hx, hpat _ (ha.resolve_left (Nat.not_succ_le_self _ ∘
      fun hle => hle.trans (card_le_univ A)))⟩
  exact ⟨{0}, {N}, fun _ => ⟨0, by simp, N, by simp, le_rfl, fun p hp hd =>
    False.elim (h ⟨p, mem_filter.mpr ⟨hp, hd⟩⟩)⟩⟩

private lemma positive_tail (p : ℤ[X]) (hl : 0 < p.leadingCoeff) (hz : p.eval 0 = 0) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < p.eval (n : ℤ) := by
  let f := Int.castRingHom ℚ
  have hi : Function.Injective f := Int.cast_injective
  have hd : 0 < (p.map f).degree := by
    rw [degree_map_eq_of_injective hi]
    exact degree_pos_of_root (leadingCoeff_ne_zero.mp hl.ne') hz
  have hle : 0 ≤ (p.map f).leadingCoeff := by
    rw [leadingCoeff_map_of_injective hi]
    change 0 ≤ (p.leadingCoeff : ℚ)
    exact_mod_cast hl.le
  have ht := (tendsto_atTop_of_leadingCoeff_nonneg hd hle).comp
    (tendsto_natCast_atTop_atTop (R := ℚ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_gt_atTop 0)
  refine ⟨N, fun n hn => ?_⟩
  have he : (p.map f).eval (n : ℚ) = ((p.eval (n : ℤ) : ℤ) : ℚ) := by
    simp [f]
  have h : 0 < (p.map f).eval (n : ℚ) := hN n hn
  rw [he] at h
  exact_mod_cast h

end Helpers

/-- **Positive values of a polynomial vanishing at zero form a large set.** Let $p$ be a
polynomial with integer coefficients, positive leading coefficient and $p(0) = 0$. Then the set
of positive integers $d$ such that $p(n) = d$ for some positive integer $n$ is large.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Theorem 9. -/
public theorem polynomial_range_large (p : Polynomial ℤ)
    (hlead : 0 < p.leadingCoeff) (hzero : p.eval 0 = 0) :
    IsLarge {d : ℕ | 0 < d ∧ ∃ n : ℕ+, p.eval (n : ℤ) = (d : ℤ)}
    := by
  classical
  intro r hr
  refine ⟨fun _ hd => hd.1, hr, ?_⟩
  intro c k _
  obtain ⟨N, hN⟩ := positive_tail p hlead hzero
  let P (i : Fin k) := Polynomial.C (i.val : ℤ) * p
  let S := Finset.univ.image P
  obtain ⟨B, T, h⟩ := polynomial_ramsey S (Fin r) (N + 1)
  -- A single translation puts all possible centers in the positive integers.
  let b := B.sup Int.natAbs + 1
  let pos (z : ℤ) : ℕ+ := ⟨(z + b).toNat + 1, Nat.succ_pos _⟩
  obtain ⟨x, hx, n, _, hn, hc⟩ := h (fun z => c (pos z))
  have hb : x.natAbs ≤ B.sup Int.natAbs := Finset.le_sup hx
  have hp := hN n (by omega)
  let d := (p.eval (n : ℤ)).toNat
  have he : p.eval (n : ℤ) = (d : ℤ) := by unfold d; omega
  refine ⟨fun i => pos (x + shiftVal (P i) n), IsMonochromatic.of_color_eq
    (a := c (pos x)) (fun i => pattern_apply hc (P i) (Finset.mem_image_of_mem P
      (Finset.mem_univ i))), pos x, d, ⟨by omega, ⟨n, by omega⟩, he⟩, ?_⟩
  intro i
  have hs : shiftVal (P i) n = ((i.val * d : ℕ) : ℤ) := by
    simp [shiftVal, P, hzero, he]
  change (x + shiftVal (P i) n + b).toNat + 1 = (x + b).toNat + 1 + i.val * d
  rw [hs]
  unfold b
  omega

end

end MetaMathlibExt
