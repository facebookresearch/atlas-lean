/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosProblem343.Extension
import MathlibExt.NumberTheory.ErdosProblem343.Compression
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Long finite progressions in submultiset sums

Induct on the radius through powers of eight, keeping a length bound in terms of the
*number of terms*. If the lowest eighth is already dense, use it to start the progression.
Otherwise reserve half the input from the upper seven eighths and compress disjoint pairs
in the remainder. In both cases the smaller problem gives a progression long enough to
absorb the reserved terms. A value of large multiplicity supplies a progression directly.
-/

namespace MathlibExt.NumberTheory.MultisetProgression

private def AtScale (r : ℕ) : Prop :=
  ∀ (s : Multiset ℕ), (∀ x ∈ s, 0 < x ∧ x ≤ r) → 1024 * r ≤ s.card →
    ∃ a d L, 0 < d ∧ d ≤ r ∧ s.card ≤ 64 * (L + r) ∧ Covers s a d L

private lemma repeated (s : Multiset ℕ) (x : ℕ) : Covers s 0 x (s.count x) := by
  intro i hi
  exact ⟨Multiset.replicate i x, Multiset.le_count_iff_replicate_le.mp hi, by simp⟩

private lemma base : AtScale 1 := by
  intro s hb _
  have he : s = Multiset.replicate s.card 1 := Multiset.eq_replicate_of_mem fun x hx ↦ by
    obtain ⟨h₁, h₂⟩ := hb x hx
    omega
  have hc : s.count 1 = s.card := by conv_lhs => rw [he, Multiset.count_replicate_self]
  exact ⟨0, 1, s.count 1, by decide, le_rfl, by omega, repeated s 1⟩

private lemma high_block {r : ℕ} (hr : 0 < r) (ih : AtScale r) (s p q : Multiset ℕ)
    (he : p + q = s) (hb : ∀ x ∈ s, 0 < x ∧ x ≤ 8 * r) (hm : 1024 * (8 * r) ≤ s.card)
    (hc : ∀ x, s.count x ≤ s.card / 64) (hhalf : q.card = s.card / 2)
    (hbig : ∀ x ∈ q, r ≤ x) :
    ∃ a d L, 0 < d ∧ d ≤ r ∧ s.card ≤ 64 * (L + 8 * r) ∧ Covers s a d L := by
  subst s
  have hp := Multiset.le_add_right p q
  have hq := Multiset.le_add_left q p
  obtain ⟨D, b, hD, hsize, hlift⟩ := compress p hr (fun x hx ↦ hb x (Multiset.mem_of_le hp hx))
    (fun x ↦ (Multiset.count_le_of_le x hp).trans (hc x))
  simp only [Multiset.card_add] at hhalf hsize hm ⊢
  obtain ⟨a, d, l, hd, hdr, hl, hcov⟩ := ih D hD (by omega)
  have hseed : Covers p (b + a) d l := by
    intro i hi
    obtain ⟨t, ht, htSum⟩ := hcov i hi
    obtain ⟨u, hu, huSum⟩ := hlift t ht
    exact ⟨u, hu, by rw [huSum, htSum, Nat.add_assoc]⟩
  obtain ⟨L, _, hgain, hL⟩ := extend hseed hd q fun x hx ↦
    ⟨hdr.trans (hbig x hx), (hb x (Multiset.mem_of_le hq hx)).2.trans (by omega)⟩
  exact ⟨_, d, L, hd, by omega, by omega, hL⟩

private lemma step {r n : ℕ} (hr : 0 < r) (ih : AtScale r) (hrn : r ≤ n) (hn : n ≤ 8 * r)
    (s : Multiset ℕ) (hb : ∀ x ∈ s, 0 < x ∧ x ≤ n) (hm : 1024 * (8 * r) ≤ s.card) :
    ∃ a d L, 0 < d ∧ d ≤ n ∧ s.card ≤ 64 * (L + 8 * r) ∧ Covers s a d L := by
  by_cases heavy : ∃ x ∈ s, s.card ≤ 64 * s.count x
  · obtain ⟨x, hx, hc⟩ := heavy
    exact ⟨0, x, _, (hb x hx).1, (hb x hx).2, by omega, repeated s x⟩
  let lo := s.filter (· ≤ r)
  let hi := s.filter (fun x ↦ ¬x ≤ r)
  have he : lo + hi = s := Multiset.filter_add_not ..
  have hcard : lo.card + hi.card = s.card := by rw [← Multiset.card_add, he]
  by_cases dense : 1024 * r ≤ lo.card
  · obtain ⟨a, d, l, hd, hdr, hl, hcov⟩ := ih lo (fun x hx ↦
      ⟨(hb x (Multiset.mem_of_mem_filter hx)).1, (Multiset.mem_filter.mp hx).2⟩) dense
    obtain ⟨L, _, hgain, hL⟩ := extend hcov hd hi (by
      intro x hx
      have hxlo := Multiset.of_mem_filter (show x ∈ s.filter (fun z ↦ ¬z ≤ r) from hx)
      exact ⟨by omega, (hb x (Multiset.mem_of_mem_filter hx)).2.trans (by omega)⟩)
    exact ⟨a, d, L, hd, by omega, by omega, he ▸ hL⟩
  · have henough : s.card / 2 ≤ hi.card := by omega
    obtain ⟨v, hv, hvsize⟩ := Finset.exists_subset_card_eq (s := hi.toEnumFinset)
      (by simpa using henough)
    let q := v.val.map Prod.fst
    have hq : q ≤ hi := Multiset.map_fst_le_of_subset_toEnumFinset hv
    have hhalf : q.card = s.card / 2 := by simpa [q] using hvsize
    obtain ⟨p, hp⟩ := Multiset.le_iff_exists_add.mp (hq.trans (Multiset.filter_le ..))
    obtain ⟨a, d, L, hd, hdr, hsize, hcov⟩ := high_block hr ih s p q
      (by simpa [add_comm] using hp.symm) (fun x hx ↦ ⟨(hb x hx).1, (hb x hx).2.trans hn⟩)
      hm (fun x ↦ by
        by_cases hx : x ∈ s
        · have h : ¬s.card ≤ 64 * s.count x := fun hc ↦ heavy ⟨x, hx, hc⟩
          omega
        · simp [Multiset.count_eq_zero.mpr hx]) hhalf (fun x hx ↦ by
          have ht := Multiset.of_mem_filter (show x ∈ s.filter (fun z ↦ ¬z ≤ r) from
            Multiset.mem_of_le hq hx)
          omega)
    exact ⟨a, d, L, hd, hdr.trans hrn, hsize, hcov⟩

private lemma pow_scale (k : ℕ) : AtScale (8 ^ k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    rw [pow_succ']
    exact step (Nat.pow_pos (by decide)) ih (by omega) le_rfl

/-- If `s` contains at least `1024 * 8 ^ k` terms in `[1, 8 ^ k]` and no terms outside this
interval, its submultiset sums contain `a + i * d` for every `0 ≤ i ≤ L`, for some `a`, `d`,
and `L` with `0 < d ≤ 8 ^ k` and `s.card ≤ 64 * (L + 8 ^ k)`. -/
public theorem finite_progression (k : ℕ) (s : Multiset ℕ) (hb : ∀ x ∈ s, 0 < x ∧ x ≤ 8 ^ k)
    (hc : 1024 * 8 ^ k ≤ s.card) :
    ∃ a d L, 0 < d ∧ d ≤ 8 ^ k ∧ s.card ≤ 64 * (L + 8 ^ k) ∧ Covers s a d L :=
  pow_scale k s hb hc

/-- For `n ≥ 1`, the sums of submultisets of `8192 * n` or more terms in `[1, n]` contain a
progression of `10 * n + 1` terms with positive step at most `n`. -/
public theorem long_progression (n : ℕ) (hn : 0 < n) (s : Multiset ℕ)
    (hb : ∀ x ∈ s, 0 < x ∧ x ≤ n) (hc : 8192 * n ≤ s.card) :
    ∃ a d, 0 < d ∧ d ≤ n ∧ Covers s a d (10 * n) := by
  let k := Nat.log 8 n
  have hr : 8 ^ k ≤ n := Nat.pow_log_le_self _ hn.ne'
  have hn' := Nat.lt_pow_succ_log_self (by decide : 1 < 8) n
  change n < 8 ^ (k + 1) at hn'
  rw [pow_succ'] at hn'
  obtain ⟨a, d, L, hd, hdn, hsize, hcov⟩ := step (Nat.pow_pos (by decide)) (pow_scale k)
    hr hn'.le s hb (by omega)
  exact ⟨a, d, hd, hdn, fun i hi ↦ hcov i (by omega)⟩

end MathlibExt.NumberTheory.MultisetProgression
