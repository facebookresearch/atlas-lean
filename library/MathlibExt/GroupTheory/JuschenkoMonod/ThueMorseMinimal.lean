/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.ThueMorseSubshift
import MathlibExt.GroupTheory.JuschenkoMonod.ThueMorseRecurrence

/-! # Minimality of the two-sided Thue–Morse subshift

Every sufficiently long interval of any configuration realizes a given factor of any other
configuration. In particular every positive orbit tail is dense in the subshift.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Set SymbolicDynamics.FullShift

/-- For any finite interval in one configuration of the Thue–Morse subshift there is a
window length such that every window of that length in every configuration contains a copy. -/
theorem thueMorseSubshift_uniformReturn (y : thueMorseSubshift.carrier) (a : ℤ) (l : ℕ) :
    ∃ M : ℕ, ∀ (x : thueMorseSubshift.carrier) (b : ℤ), ∃ r : ℕ, r + l ≤ M ∧
      ∀ i < l, x.val (b + r + i) = y.val (a + i) := by
  obtain ⟨s, hs⟩ := exists_thueMorse_factor y a l
  obtain ⟨M, hM⟩ := thueMorse_boundedGaps s l
  refine ⟨M, fun x b => ?_⟩
  obtain ⟨t, ht⟩ := exists_thueMorse_factor x b M
  obtain ⟨r, hr, hri⟩ := hM t
  refine ⟨r, hr, fun i hi => ?_⟩
  rw [hs i hi, ← hri i hi, Nat.add_assoc, ← ht (r + i) (by omega), Nat.cast_add, add_assoc]

private theorem match_finset (y : thueMorseSubshift.carrier) (I : Finset ℤ) : ∃ M : ℕ,
    ∀ (x : thueMorseSubshift.carrier) (N : ℤ), ∃ r : ℕ, r ≤ M ∧
      ∀ i ∈ I, x.val (N + r + i) = y.val i := by
  let R := I.sup Int.natAbs
  obtain ⟨M, hM⟩ := thueMorseSubshift_uniformReturn y (-(R : ℤ)) (2 * R + 1)
  refine ⟨M, fun x N => ?_⟩
  obtain ⟨r, hlen, hr⟩ := hM x (N - R)
  refine ⟨r, by omega, fun i hi => ?_⟩
  have habs : i.natAbs ≤ R := Finset.le_sup hi
  have hlo : -(R : ℤ) ≤ i := by omega
  have hhi : i ≤ (R : ℤ) := by omega
  have h := hr (i + R).toNat (by omega)
  convert h using 2 <;> omega

/-- For each nonempty open subset of the Thue–Morse space there is a uniform bound on
how long any orbit, starting at any integer time, must wait to enter it. -/
theorem thueMorseSubshift_syndetic {U : Set thueMorseSubshift.carrier} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ M : ℕ, ∀ (x : thueMorseSubshift.carrier) (N : ℤ), ∃ r : ℕ, r ≤ M ∧
    (⟨shift (N + r) x.val, thueMorseSubshift.mapsTo (N + r) x.property⟩ :
      thueMorseSubshift.carrier) ∈ U := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨A, hA, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨I, v, hv, hsub⟩ := isOpen_pi_iff.mp hA y.val hy
  obtain ⟨M, hM⟩ := match_finset y I
  refine ⟨M, fun x N => ?_⟩
  obtain ⟨r, hr, hagree⟩ := hM x N
  refine ⟨r, hr, hsub ?_⟩
  intro i hi
  simpa only [shift_apply, hagree i hi] using (hv i hi).2

/-- Every integer orbit in the Thue–Morse subshift meets every nonempty open subset
after any prescribed lower bound on the shift. -/
theorem thueMorseSubshift_return (x : thueMorseSubshift.carrier) {U : Set thueMorseSubshift.carrier}
    (hU : IsOpen U) (hne : U.Nonempty) (N : ℤ) :
    ∃ n : ℤ, N ≤ n ∧ (⟨shift n x.val, thueMorseSubshift.mapsTo n x.property⟩ :
      thueMorseSubshift.carrier) ∈ U := by
  obtain ⟨_, h⟩ := thueMorseSubshift_syndetic hU hne
  obtain ⟨r, _, hr⟩ := h x N
  exact ⟨N + r, by omega, hr⟩

end MathlibExt.GroupTheory.JuschenkoMonod
