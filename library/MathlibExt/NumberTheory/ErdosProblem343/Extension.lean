/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv

/-!
# Extending progressions in sums of submultisets

Group the new terms into packets of size `d` with sum divisible by `d`. If each term lies
between `d` and the old length, adding a packet extends the progression without a gap.
-/

namespace MathlibExt.NumberTheory.MultisetProgression

/-- The sums of submultisets of `s` contain `l + 1` consecutive terms of `a + i * d`. -/
@[expose] public def Covers (s : Multiset ℕ) (a d l : ℕ) : Prop :=
  ∀ i ≤ l, ∃ t ≤ s, t.sum = a + i * d

private lemma packet (q : Multiset ℕ) (d : ℕ) (hq : 2 * d ≤ q.card) :
    ∃ t ≤ q, t.card = d ∧ d ∣ t.sum := by
  have hcard : 2 * d - 1 ≤ q.toEnumFinset.card := by simpa using Nat.le_trans (Nat.sub_le ..) hq
  obtain ⟨v, hv, hvd, hz⟩ := Int.erdos_ginzburg_ziv (fun p : ℕ × ℕ ↦ (p.1 : ℤ)) hcard
  refine ⟨v.val.map Prod.fst, Multiset.map_fst_le_of_subset_toEnumFinset hv, by simpa using hvd, ?_⟩
  rw [← Finset.sum_eq_multiset_sum]
  exact_mod_cast hz

private lemma add_packet {s t : Multiset ℕ} {a d l k : ℕ} (h : Covers s a d l)
    (hs : t.sum = d * k) (hk : k ≤ l) : Covers (s + t) a d (l + k) := by
  intro i hi
  by_cases hil : i ≤ l
  · obtain ⟨u, hu, he⟩ := h i hil
    exact ⟨u, hu.trans (Multiset.le_add_right ..), he⟩
  · obtain ⟨u, hu, he⟩ := h (i - k) (by omega)
    refine ⟨u + t, add_le_add hu le_rfl, ?_⟩
    rw [Multiset.sum_add, he, hs, mul_comm d k, add_assoc, ← Nat.add_mul,
      Nat.sub_add_cancel (by omega : k ≤ i)]

/-- If `d > 0` and each new term lies in `[d, l]`, the progression with start `a` and step `d`
can be extended without shortening it, with a gain of at least `q.card - 2 * d` steps. -/
public theorem extend {s : Multiset ℕ} {a d l : ℕ} (h : Covers s a d l) (hd : 0 < d)
    (q : Multiset ℕ) (hq : ∀ x ∈ q, d ≤ x ∧ x ≤ l) :
    ∃ L, l ≤ L ∧ l + q.card ≤ L + 2 * d ∧ Covers (s + q) a d L := by
  by_cases hcard : 2 * d ≤ q.card
  · obtain ⟨t, ht, htd, k, hk⟩ := packet q d hcard
    obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp ht
    have hbounds (x : ℕ) (hx : x ∈ t) := hq x (Multiset.mem_of_le ht hx)
    have hlo := Multiset.card_nsmul_le_sum (fun x hx ↦ (hbounds x hx).1)
    have hhi := Multiset.sum_le_card_nsmul t l (fun x hx ↦ (hbounds x hx).2)
    simp only [htd, nsmul_eq_mul, hk] at hlo hhi
    have hkl := Nat.le_of_mul_le_mul_left hhi hd
    have hdk := Nat.le_of_mul_le_mul_left hlo hd
    obtain ⟨L, hL, hLu, hrun⟩ := extend (add_packet h hk hkl) hd u (by
      intro x hx
      obtain ⟨h₁, h₂⟩ := hq x (Multiset.mem_add.mpr (.inr hx))
      exact ⟨h₁, by omega⟩)
    refine ⟨L, by omega, ?_, by simpa [add_assoc] using hrun⟩
    rw [Multiset.card_add, htd]
    omega
  · exact ⟨l, le_rfl, by omega, fun i hi ↦
      let ⟨t, ht, he⟩ := h i hi
      ⟨t, ht.trans (Multiset.le_add_right ..), he⟩⟩
termination_by q.card
decreasing_by
  subst_vars
  simp_all [Multiset.card_add]

end MathlibExt.NumberTheory.MultisetProgression
