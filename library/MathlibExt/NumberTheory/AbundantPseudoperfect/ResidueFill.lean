/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AbundantPseudoperfect.GapChoices
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-!
# Filling the residues of a progression

Primes larger than the step have invertible residues. A large enough
fiber supplies a bounded subset sum in every residue class. These sums
fill a consecutive interval when the progression is long enough.
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

variable {P S : Finset ℕ} {d D Y H m n w : ℕ}

private lemma residue (hd : 0 < d) (hc : d * d ≤ P.card)
    (hp : ∀ p ∈ P, p.Prime ∧ d < p ∧ p ≤ Y) (n : ℕ) :
    ∃ F ⊆ P, (∑ x ∈ F, x) ≤ d * Y ∧ (∑ x ∈ F, x) ≡ n [MOD d] := by
  have hm (p) (_ : p ∈ P) : p % d ∈ Finset.range d := Finset.mem_range.mpr (Nat.mod_lt _ hd)
  obtain ⟨r, -, hr⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := (· % d)) (n := d) hm ⟨0, Finset.mem_range.mpr hd⟩ (by simpa)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (hd.trans_le hr)
  obtain ⟨hpa, hda, -⟩ := hp a (Finset.mem_filter.mp ha).1
  have hc' := hpa.coprime_iff_not_dvd.mpr (fun h ↦ hda.not_ge (Nat.le_of_dvd hd h))
  let j := ((n : ZMod d) * (ZMod.unitOfCoprime a hc')⁻¹).val
  let : NeZero d := ⟨hd.ne'⟩
  have hj : j < d := ZMod.val_lt _
  obtain ⟨F, hF, hcard⟩ := Finset.exists_subset_card_eq (hj.le.trans hr)
  have hsub : F ⊆ P := hF.trans (Finset.filter_subset ..)
  refine ⟨F, hsub, ?_, ?_⟩
  · calc
      _ ≤ ∑ _x ∈ F, Y := Finset.sum_le_sum fun x hx ↦ (hp x (hsub hx)).2.2
      _ = j * Y := by rw [Finset.sum_const, hcard, smul_eq_mul]
      _ ≤ d * Y := Nat.mul_le_mul_right Y hj.le
  · have he : (∑ x ∈ F, x) ≡ ∑ _x ∈ F, a [MOD d] :=
      Nat.ModEq.sum fun x hx ↦ (Finset.mem_filter.mp (hF hx)).2.trans
        (Finset.mem_filter.mp ha).2.symm
    apply he.trans
    rw [Finset.sum_const, hcard, smul_eq_mul, ← ZMod.natCast_eq_natCast_iff]
    simp only [j, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [mul_assoc]
    have hu : ((ZMod.unitOfCoprime a hc' : (ZMod d)ˣ) : ZMod d) = a := rfl
    rw [← hu, Units.inv_mul, mul_one]

/-- Let `S` contain at least `H + 2 D m` naturals below `H D`, with `D > 0`.
A disjoint set of at least `D²` primes in `(D,Y]` gives, together with `S`,
an interval of subset sums of width `w` if `D Y + w ≤ m`. Its start is
at most `D m (H D) + D Y`. -/
public theorem seed_interval (hD : 0 < D) (hS : ∀ x ∈ S, x < H * D)
    (hc : H + 2 * (D * m) ≤ S.card) (hp : ∀ p ∈ P, p.Prime ∧ D < p ∧ p ≤ Y)
    (hcard : D * D ≤ P.card) (hne : Disjoint P S) (hm : D * Y + w ≤ m) :
    ∃ L ≤ D * m * (H * D) + D * Y, Cover (P ∪ S) L w := by
  obtain ⟨l, hl, d, hd, hdD, hs⟩ := progression hD hS hc
  refine ⟨l + D * Y, Nat.add_le_add_right hl _, ?_⟩
  intro t ht
  let n := D * Y + t
  obtain ⟨F, hF, hv, he⟩ := residue hd ((Nat.mul_le_mul hdD hdD).trans hcard)
    (fun p h ↦ ⟨(hp p h).1, hdD.trans_lt (hp p h).2.1, (hp p h).2.2⟩) n
  have hn : n ≤ d * m := (Nat.add_le_add_left ht _).trans
    (hm.trans (Nat.le_mul_of_pos_left m hd))
  have hle : (∑ x ∈ F, x) ≤ n := hv.trans
    ((Nat.mul_le_mul_right Y hdD).trans (Nat.le_add_right ..))
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).mp he
  have hjm : j ≤ m := Nat.le_of_mul_le_mul_left (by omega) hd
  obtain ⟨s, hsub, hsum⟩ := hs j hjm
  refine ⟨F ∪ s, Finset.union_subset_union hF hsub, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hF hsub hne), hsum]
  unfold n at *
  omega

end MathlibExt.NumberTheory.AbundantPseudoperfect
