/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.LargeEuler
import Mathlib.Data.List.Nodup

/-!
# Known and remaining prime divisors

A partial factorization consists of distinct bases with either a fixed
exponent or an inclusive lower bound. In the large-exponent case the
Euler prime is removed from the visible support and retained in the
abundance estimates.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

/-- A base with an exponent, exact if `fixed` is true and a lower bound otherwise. -/
structure Term where
  /-- Base of the power. -/
  p : ℕ
  /-- Exponent or lower bound. -/
  k : ℕ
  /-- Whether the exponent is fixed. -/
  fixed : Bool

/-- Bases already present in the partial factorization. -/
def bases (ts : List Term) := ts.map Term.p

/-- The prime divisors to be listed, omitting `E` when `o` is true. -/
def visible (N E : ℕ) (o : Bool) :=
  if o then N.primeFactors.erase E else N.primeFactors

/-- Visible prime divisors still to be accounted for. -/
def rest (N E : ℕ) (o : Bool) (ts : List Term) :=
  visible N E o \ (bases ts).toFinset

/-- Upper bound on the number of visible prime divisors for a candidate. -/
def capacity (o : Bool) : ℕ := if o then 9 else 10

/-- The exponent is odd and fixed. -/
def Term.special (t : Term) := t.fixed && t.k % 2 == 1

/-- Whether the odd exponent is accounted for by an omitted prime
or by a term with fixed exponent. -/
def locked (o : Bool) (ts : List Term) := o || ts.any Term.special

/-- A term correctly records a visible base and its exponent information. -/
structure Term.Valid (N E : ℕ) (o : Bool) (t : Term) : Prop where
  mem : t.p ∈ visible N E o
  pos : 0 < t.k
  lower : t.k ≤ N.factorization t.p
  eqn : t.fixed = true → t.k = N.factorization t.p

/-- A candidate consistent with a partial factorization. Every unlisted
visible prime is at least `lo`, which is strictly greater than five. -/
structure Fits (N E : ℕ) (o : Bool) (ts : List Term) (lo : ℕ) : Prop where
  cand : Candidate N E
  large : o = true → cutoff ≤ E
  distinct : (bases ts).Nodup
  valid : ∀ t ∈ ts, Term.Valid N E o t
  lower : 5 < lo
  unlisted : ∀ p ∈ rest N E o ts, lo ≤ p

variable {N E lo p : ℕ} {o : Bool} {ts : List Term} {t : Term}

/-- Every visible prime is a prime divisor of `N`. -/
theorem visible_sub (N E : ℕ) (o : Bool) : visible N E o ⊆ N.primeFactors := by
  cases o
  · exact Finset.Subset.refl _
  exact Finset.erase_subset _ _

/-- The visible prime divisors of a candidate fit within the capacity
by `Finset.card_erase_of_mem` in the omitted case. -/
theorem Candidate.visible_card (h : Candidate N E) (o : Bool) :
    (visible N E o).card ≤ capacity o := by
  cases o
  · exact h.card
  simp only [visible, capacity, ↓reduceIte, Finset.card_erase_of_mem h.mem]
  have := h.card
  omega

namespace Fits

variable (h : Fits N E o ts lo)
include h

/-- Every listed base belongs to the visible support. -/
theorem subset : (bases ts).toFinset ⊆ visible N E o := by
  intro p hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  exact (h.valid t ht).mem

/-- The listed bases and the remaining primes cover the visible support. -/
theorem cover : (bases ts).toFinset ∪ rest N E o ts = visible N E o :=
  Finset.union_sdiff_of_subset h.subset

/-- The number of listed terms cannot exceed capacity. -/
theorem length : ts.length ≤ capacity o := by
  have hu := (Finset.card_le_card h.subset).trans (h.cand.visible_card o)
  rwa [List.toFinset_card_of_nodup h.distinct, bases, List.length_map] at hu

/-- There are at most as many remaining prime divisors as free places. -/
theorem slots : (rest N E o ts).card ≤ capacity o - ts.length := by
  rw [rest, Finset.card_sdiff_of_subset h.subset, List.toFinset_card_of_nodup h.distinct,
    bases, List.length_map]
  exact Nat.sub_le_sub_right (h.cand.visible_card o) _

/-- A locked state forces its Euler prime to be omitted or to appear as
a listed term with a fixed exponent. -/
theorem locked_mem (hs : locked o ts = true) :
    o = true ∨ ∃ u ∈ ts, u.p = E ∧ u.fixed = true := by
  simp only [locked, Bool.or_eq_true, List.any_eq_true] at hs
  refine hs.imp_right ?_
  rintro ⟨u, hu, he⟩
  simp only [Term.special, Bool.and_eq_true, beq_iff_eq] at he
  refine ⟨u, hu, ?_, he.1⟩
  by_contra hn
  have hv := h.valid u hu
  have := Nat.even_iff.mp (h.cand.others _ (visible_sub N E o hv.mem) hn)
  have := hv.eqn he.1
  omega

/-- When a consistent state is locked, no remaining prime equals `E`. -/
theorem off_rest (hp : p ∈ rest N E o ts) (hs : locked o ts = true) : p ≠ E := by
  obtain ⟨hv, hn⟩ := Finset.mem_sdiff.mp hp
  rcases h.locked_mem hs with rfl | ⟨u, hu, he, _⟩
  · exact (Finset.mem_erase.mp hv).1
  rintro rfl
  exact hn (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, he⟩))

/-- For any open term the adjusted exponent is still a lower bound. -/
theorem raised (ht : t ∈ ts) (he : t.fixed = false) :
    raise (locked o ts) t.p t.k ≤ N.factorization t.p := by
  have hv := h.valid t ht
  apply raise_le _ hv.lower
  apply h.cand.admissible (visible_sub N E o hv.mem)
  intro hs
  rcases h.locked_mem hs with rfl | ⟨u, hu, hf, hx⟩
  · exact (Finset.mem_erase.mp hv.mem).1
  intro hte
  have htu : t = u := List.inj_on_of_nodup_map h.distinct ht hu (hte.trans hf.symm)
  subst u
  simp [he] at hx

/-- A complete list passes the support test for five. -/
theorem full_test (he : rest N E o ts = ∅) : supply o (bases ts) = true := by
  apply supply_eq
  cases o
  · have hc := h.cover
    rw [he, Finset.union_empty] at hc
    rw [hc]
    exact Or.inr (h.cand.supplies h.cand.small_factors.1)
  exact Or.inl rfl

end Fits

/-- The initial terms. Zero labels the case where the exponent of five
is at least forty. In all cases seven starts with lower bound one. -/
def root (e : ℕ) : List Term :=
  [⟨5, if e == 0 then 40 else e, e != 0⟩, ⟨7, 1, false⟩]

/-- The twenty labels for the initial cases of the search. -/
def labels := (List.range 20).map (fun i => 2 * i)

/-- Every candidate starts at one of the twenty initial states with
the least unlisted prime at least eleven. -/
theorem Candidate.root (h : Candidate N E) :
    ∃ e ∈ labels, Fits N E (e == 0) (OddPerfectSupport.root e) 11 := by
  obtain ⟨h5, h7⟩ := h.small_factors
  have hk := Nat.even_iff.mp (h.even_of_mod h5 (by decide))
  have hp := Nat.prime_five.factorization_pos_of_dvd h.perfect.2.ne'
    (Nat.dvd_of_mem_primeFactors h5)
  have hq := (Nat.prime_of_mem_primeFactors h7).factorization_pos_of_dvd h.perfect.2.ne'
    (Nat.dvd_of_mem_primeFactors h7)
  let e := if N.factorization 5 < 40 then N.factorization 5 else 0
  have hm : e ∈ labels := by
    apply List.mem_map.mpr
    refine ⟨e / 2, List.mem_range.mpr ?_, ?_⟩ <;> dsimp [e] <;> split <;> omega
  have hf : e = 0 → 40 ≤ N.factorization 5 := by unfold e; split <;> omega
  have hg : e = 0 → cutoff ≤ E := fun he => h.large_euler (hf he)
  have hh (p : ℕ) (hin : p ∈ N.primeFactors) (hs : p ≤ 7) : p ∈ visible N E (e == 0) := by
    simp only [visible, beq_iff_eq]
    split
    · rename_i he
      have hu : 7 < E := lt_of_lt_of_le (by decide : 7 < cutoff) (hg he)
      exact Finset.mem_erase.mpr ⟨by omega, hin⟩
    exact hin
  refine ⟨e, hm, h, fun he => hg (beq_iff_eq.mp he), ?_, ?_, by decide, ?_⟩
  · simp [bases, OddPerfectSupport.root]
  · intro t ht
    simp only [OddPerfectSupport.root, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨hh 5 h5 (by decide), ?_, ?_, ?_⟩ <;>
        simp only [beq_iff_eq, bne_iff_ne, e] <;> split_ifs <;> omega
    exact ⟨hh _ h7 le_rfl, by decide, hq, by simp⟩
  intro p hin
  obtain ⟨hm, he⟩ := Finset.mem_sdiff.mp hin
  have ht := visible_sub _ _ _ hm
  have := h.five_le ht
  have hodd := (Nat.prime_of_mem_primeFactors ht).eq_two_or_odd
  have h3 : ¬3 ∣ p := fun hd => h.three (hd.trans (Nat.dvd_of_mem_primeFactors ht))
  simp [bases, OddPerfectSupport.root] at he
  omega

end MetaMathlibExt.OddPerfectSupport
