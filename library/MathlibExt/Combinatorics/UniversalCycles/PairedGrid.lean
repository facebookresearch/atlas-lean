/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.LinkPath
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Two simultaneous path decompositions of a transversal grid

The rows with zero total label are the starting tuples. A forward window changes a prefix
of the coordinates; its opposite changes the complementary suffix. Each collection of
changes visits every checksum once, with the same starting tuples on both sides.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

open scoped Fin.NatCast

private abbrev A (r : ℕ) := Fin (r + 1)
private abbrev Z (r : ℕ) := Fin (r + (r + 1) - 1)

private def mark {r : ℕ} (back : Bool) (test : Prop) [Decidable test] : A r :=
  if back then 1 - (if test then 1 else 0) else if test then 1 else 0

private def delta {r : ℕ} (back : Bool) (t : A r) (j : Fin r) : A r := mark back (j.val < t.val)

private theorem pref_card {r : ℕ} (t : A r) :
    (Finset.univ.filter fun j : Fin r ↦ j.val < t.val).card = t.val := by
  by_cases h : t.val < r
  · rw [show (Finset.univ.filter fun j : Fin r ↦ j.val < t.val) = Finset.Iio (⟨t.val, h⟩ : Fin r) by
      ext j; simp [Fin.lt_def], Fin.card_Iio]
  · have ht : t.val = r := by have he := t.isLt; omega
    rw [Finset.filter_eq_self.mpr (fun j _ ↦ by rw [ht]; exact j.isLt), Finset.card_univ,
      Fintype.card_fin, ht]

private theorem phase {r : ℕ} (back : Bool) (t : A r) :
    ∑ j, delta back t j = if back then (r : A r) - t else t := by
  have fwd : (∑ j, delta false t j) = t := by
    simp only [delta, mark, Bool.false_eq_true, ↓reduceIte, Finset.sum_ite, Finset.sum_const,
      nsmul_zero, add_zero, nsmul_one, pref_card]
    exact Fin.ext (Nat.mod_eq_of_lt t.isLt)
  cases back
  · exact fwd
  · change (∑ j : Fin r, ((1 : A r) - delta false t j)) = (r : A r) - t
    rw [Finset.sum_sub_distrib, fwd]; simp

private def bases (r : ℕ) := Finset.univ.filter fun a : Fin r → A r ↦ ∑ j, a j = 0

private theorem cover_bij (r : ℕ) (back : Bool) : Function.Bijective
    (fun p : ↥(bases r) × A r ↦ p.1.val + delta back p.2) := by
  have inj : Function.Injective (fun t : A r ↦ ∑ j, delta back t j) := by
    intro x y h
    cases back <;> simpa only [phase, Bool.false_eq_true, ↓reduceIte, sub_right_inj] using h
  have onto := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, rfl⟩).2
  constructor
  · rintro ⟨a, i⟩ ⟨b, j⟩ he
    change a.val + delta back i = b.val + delta back j at he
    have hs := congrArg (fun x : Fin r → A r ↦ ∑ z, x z) he
    simp only [Pi.add_apply, Finset.sum_add_distrib, (Finset.mem_filter.mp a.property).2,
      (Finset.mem_filter.mp b.property).2, zero_add] at hs
    have hij := inj hs
    subst j
    exact Prod.ext (Subtype.ext (add_right_cancel he)) rfl
  · intro v
    obtain ⟨t, ht⟩ := onto (∑ j, v j)
    let a := v - delta back t
    have ha : a ∈ bases r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp only [a, Pi.sub_apply, Finset.sum_sub_distrib, ht, sub_self]⟩
    exact ⟨(⟨a, ha⟩, t), sub_add_cancel ..⟩

private theorem reduce {r u : ℕ} (h : u < 2 * r) : u % r = if u < r then u else u - r := by
  split_ifs with h'
  · exact Nat.mod_eq_of_lt h'
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private def letter {r : ℕ} [NeZero r] (a : Fin r → A r) (back : Bool) (i : Z r) :=
  let j := Fin.ofNat r i.val
  (j, a j + mark back (r ≤ i.val))

private theorem letter_inj {r : ℕ} [NeZero r] (a : Fin r → A r) (back : Bool) :
    Function.Injective (letter a back) := by
  intro i j h
  have hr := Nat.pos_of_ne_zero (NeZero.ne r)
  have hi : i.val < 2 * r := by have h := i.isLt; dsimp [Z] at h; omega
  have hj : j.val < 2 * r := by have h := j.isLt; dsimp [Z] at h; omega
  have hc : Fin.ofNat r i.val = Fin.ofNat r j.val := congrArg Prod.fst h
  have ht := congrArg Prod.snd h
  change a (Fin.ofNat r i.val) + _ = a (Fin.ofNat r j.val) + _ at ht
  rw [hc] at ht
  have eq := add_left_cancel ht
  have hm := congrArg Fin.val hc
  simp only [Fin.val_ofNat, reduce hi, reduce hj] at hm
  have nz : (1 : A r) ≠ 0 := by
    intro h; have hh := congrArg Fin.val h
    change 1 % (r + 1) = 0 at hh
    rw [Nat.mod_eq_of_lt (by omega)] at hh; omega
  apply Fin.ext
  by_cases x : i.val < r <;> by_cases y : j.val < r <;> simp only [x, y, ↓reduceIte] at hm
  all_goals first | omega | cases back <;> simp_all [mark, Nat.not_le_of_lt]

private theorem interchange {r : ℕ} [NeZero r] (a : Fin r → A r) (i : Z r) :
    letter a true i = letter a false ⟨if i.val < r then i.val + r else i.val - r, by
      have h := i.isLt; dsimp [Z] at h ⊢; split_ifs <;> omega⟩ := by
  have hi : i.val < 2 * r := by have h := i.isLt; dsimp [Z] at h; omega
  by_cases h : i.val < r
  · simp [letter, h, mark, Nat.not_le_of_lt h]
  · have hc : Fin.ofNat r (i.val - r) = Fin.ofNat r i.val := Fin.ext (by
      change (i.val - r) % r = i.val % r; exact (Nat.mod_eq_sub_mod (by omega)).symm)
    simp only [letter, mark, h, Bool.false_eq_true, ↓reduceIte, show r ≤ i.val by omega,
      show ¬r ≤ i.val - r by omega, hc, sub_self]

private theorem window {r : ℕ} [NeZero r] (a : Fin r → A r) (back : Bool) (t : A r) :
    (Finset.univ.image fun j : Fin r ↦ letter a back ⟨t.val + j.val, by
      have h := t.isLt; have h' := j.isLt; dsimp [A, Z] at *; omega⟩) =
      Finset.univ.image fun j : Fin r ↦ (j, (a + delta back t) j) := by
  have entry (j : Fin r) : let v := Fin.ofNat r t.val + j
      letter a back ⟨t.val + j.val, by
        have h := t.isLt; have h' := j.isLt; dsimp [A, Z] at *; omega⟩ =
        (v, (a + delta back t) v) := by
    dsimp only
    have col : Fin.ofNat r (t.val + j.val) = Fin.ofNat r t.val + j := by
      apply Fin.ext; simp only [Fin.val_ofNat, Fin.val_add, Nat.mod_add_mod]
    have ht : t.val < r + 1 := t.isLt
    have hsum : t.val + j.val < 2 * r := by have hj := j.isLt; omega
    have test : r ≤ t.val + j.val ↔ (Fin.ofNat r t.val + j).val < t.val := by
      rw [← col, Fin.val_ofNat, reduce hsum]
      have hj := j.isLt; split_ifs <;> omega
    simp only [letter, col, Pi.add_apply, delta, test]
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨_, (entry j).symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨j - Fin.ofNat r t.val, ?_⟩
    simpa only [add_comm (Fin.ofNat r t.val), sub_add_cancel] using entry (j - Fin.ofNat r t.val)

/-- **Opposite tight-path partitions of a transversal grid.** Let $r>0$ and give each of
$r$ vertex classes the labels $\mathbb Z/(r+1)\mathbb Z$. There is a finite family of
injective words of length $2r$ whose $r+1$ consecutive $r$-windows partition all
transversals. Interchanging the two halves of every word also partitions exactly the same
transversals. The two enumerations are bijections on row and starting-position pairs.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight paths as links;
paired transversal construction)][glockJoosKuhnOsthus2020]. -/
public theorem paired_transversal_paths (r : ℕ) [NeZero r] :
    ∃ (B : Finset (Fin r → Fin (r + 1)))
      (w : Bool → ↥B → (Fin (r + (r + 1) - 1) ↪ (Fin r × Fin (r + 1))))
      (E : Bool → (↥B × Fin (r + 1)) ≃ (Fin r → Fin (r + 1))),
      (∀ b j, w true b j = w false b ⟨if j.val < r then j.val + r else j.val - r, by
        have h := j.isLt; split_ifs <;> omega⟩) ∧ ∀ z b t,
      (Finset.univ.image fun j : Fin r ↦ w z b ⟨t.val + j.val, by
        have h := t.isLt; have h' := j.isLt; omega⟩) =
        Finset.univ.image (fun j : Fin r ↦ (j, E z (b, t) j)) :=
  ⟨bases r, fun z b ↦ ⟨letter b.val z, letter_inj b.val z⟩,
    fun z ↦ Equiv.ofBijective _ (cover_bij r z), fun b j ↦ interchange b.val j,
    fun z b t ↦ window b.val z t⟩

end MathlibExt.Combinatorics.UniversalCycles
