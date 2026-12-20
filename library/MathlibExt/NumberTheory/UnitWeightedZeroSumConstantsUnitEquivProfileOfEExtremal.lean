/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Units
import MathlibExt.NumberTheory.EvenIntersectionSubset
import MathlibExt.NumberTheory.UnitWeightedZeroSumOfDivPrime
import MathlibExt.NumberTheory.UnitWeightedZeroSumOfEvenUnits
import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePowerParity


/-!
# Structure of extremal unit-weighted sequences

For `r ≥ 1`, a sequence of length `2 ^ r + r - 1` in `ZMod (2 ^ r)` with no
unit-weighted zero-sum subsequence of length `2 ^ r` is unit-equivalent, up to a
permutation and a common unit, to a profile with one occurrence of each power `2 ^ i`
for `i < r - 1`, an odd number of copies of `2 ^ (r - 1)`, and zeros elsewhere.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38 (arXiv:2203.02665).
-/

namespace MetaMathlibExt

private theorem subset_even_positive {ι : Type*} [Fintype ι] {L : ℕ}
    (hL : Even L) (hL2 : 2 ≤ L) (hcard : L + 1 ≤ Fintype.card ι)
    (P : ι → Prop) [DecidablePred P]
    (hP : 2 ≤ (Finset.univ.filter P).card) :
    ∃ I : Finset ι, I.card = L ∧ 0 < (I.filter P).card ∧ Even (I.filter P).card := by
  classical
  let U := Finset.univ.filter P
  let V := Finset.univ.filter fun i => ¬ P i
  let q := 2 * (min L U.card / 2)
  have hq : 2 ≤ q ∧ q ≤ U.card ∧ q ≤ L ∧ L - q ≤ V.card := by
    have htotal : U.card + V.card = Fintype.card ι := by
      simpa [U, V] using Finset.card_filter_add_card_filter_not (s := Finset.univ) P
    have hu2 : 2 ≤ U.card := hP
    obtain ⟨k, hk⟩ := hL
    have hmin : min L U.card ≤ L ∧ min L U.card ≤ U.card := ⟨min_le_left _ _, min_le_right _ _⟩
    have hcases := le_total L U.card
    dsimp [q]
    rcases hcases with h | h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h]
      omega
  obtain ⟨A, hAU, hA⟩ := Finset.exists_subset_card_eq hq.2.1
  obtain ⟨B, hBV, hB⟩ := Finset.exists_subset_card_eq hq.2.2.2
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_filter.mp (hBV hj)).2 (Finset.mem_filter.mp (hAU hi)).2
  have hfilter : (A ∪ B).filter P = A := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hi | hi, hp⟩
      · exact hi
      · exact False.elim ((Finset.mem_filter.mp (hBV hi)).2 hp)
    · intro hi
      exact ⟨Or.inl hi, (Finset.mem_filter.mp (hAU hi)).2⟩
  refine ⟨A ∪ B, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis, hA, hB]
    omega
  · rw [hfilter, hA]
    omega
  · rw [hfilter, hA]
    exact ⟨min L U.card / 2, by dsimp [q]; omega⟩

private theorem even_intersections {ι : Type*} [Fintype ι] {L a : ℕ}
    (hL : Even L) (hpow : 2 ^ a ≤ L) (hcard : Fintype.card ι = L + a)
    (P : Fin a → ι → Prop) [∀ i, DecidablePred (P i)] :
    ∃ I : Finset ι, I.card = L ∧ ∀ i, Even (I.filter (P i)).card := by
  classical
  let e : ι ≃ Fin (L + a) := Fintype.equivOfCardEq (by simpa using hcard)
  let f : ι → ℕ := fun j => (e j).val + 1
  have hf : Function.Injective f := by
    intro i j h
    exact e.injective (Fin.ext (by dsimp [f] at h; omega))
  let X : Fin a → Finset ℕ := fun i => (Finset.univ.filter (P i)).image f
  obtain ⟨Y, hY, hYcard, hYe⟩ := exists_card_even_inter hL hpow X
  let I := Finset.univ.filter fun j => f j ∈ Y
  have hsurj : ∀ j ∈ Y, ∃ i, f i = j := by
    intro j hj
    have hb := Finset.mem_Icc.mp (hY hj)
    refine ⟨e.symm ⟨j - 1, by omega⟩, ?_⟩
    simp only [f, Equiv.apply_symm_apply]
    omega
  have hI : I.card = Y.card := by
    apply Finset.card_bij (fun j _ => f j)
    · intro j hj
      exact (Finset.mem_filter.mp hj).2
    · intro i _ j _ h
      exact hf h
    · intro j hj
      obtain ⟨i, hi⟩ := hsurj j hj
      exact ⟨i, by simp [I, hi, hj], hi⟩
  refine ⟨I, hI.trans hYcard, fun i => ?_⟩
  have hcount : (I.filter (P i)).card = (Y ∩ X i).card := by
    apply Finset.card_bij (fun j _ => f j)
    · intro j hj
      obtain ⟨hj, hp⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).2,
        Finset.mem_image.mpr ⟨j, by simp [hp], rfl⟩⟩
    · intro j _ k _ h
      exact hf h
    · intro j hj
      obtain ⟨hy, hx⟩ := Finset.mem_inter.mp hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨k, by simp [I, hy, (Finset.mem_filter.mp hk).2], rfl⟩
  rw [hcount]
  exact hYe i

private theorem zero_sum_of_even_units_on {ι : Type*} {r : ℕ}
    (I : Finset ι) (x : ι → ZMod (2 ^ r))
    (h0 : 0 < (I.filter fun j => IsUnit (x j)).card)
    (he : Even (I.filter fun j => IsUnit (x j)).card) :
    ∃ a : ι → ZMod (2 ^ r), (∀ j ∈ I, IsUnit (a j)) ∧ ∑ j ∈ I, a j * x j = 0 := by
  classical
  let e := I.equivFin.symm
  let z : Fin I.card → ZMod (2 ^ r) := fun j => x (e j).val
  have hc : (Finset.univ.filter fun j => IsUnit (z j)).card =
      (I.filter fun j => IsUnit (x j)).card := by
    apply Finset.card_bij (fun j _ => (e j).val)
    · intro j hj
      exact Finset.mem_filter.mpr ⟨(e j).property, (Finset.mem_filter.mp hj).2⟩
    · intro j _ k _ h
      exact e.injective (Subtype.ext h)
    · intro j hj
      obtain ⟨hj, hu⟩ := Finset.mem_filter.mp hj
      exact ⟨I.equivFin ⟨j, hj⟩, by simp [z, e, hu], by simp [e]⟩
  obtain ⟨b, hb, hs⟩ := unitWeightedZeroSum_of_even_units z
    (by rw [hc]; omega) (by rwa [hc])
  let a : ι → ZMod (2 ^ r) := fun j => if h : j ∈ I then b (I.equivFin ⟨j, h⟩) else 1
  refine ⟨a, fun j hj => by simpa [a, hj] using hb (I.equivFin ⟨j, hj⟩), ?_⟩
  rw [← Finset.sum_coe_sort I (fun j => a j * x j), ← e.sum_comp]
  simpa [a, z, e] using hs

private theorem zero_sum_of_parities_on {ι : Type*} {r : ℕ}
    (I : Finset ι) (x : ι → ZMod (2 ^ r))
    (h : ∀ k ∈ Finset.Icc 1 r, Even (I.filter fun j => ¬ 2 ^ k ∣ (x j).val).card) :
    ∃ a : ι → ZMod (2 ^ r), (∀ j ∈ I, IsUnit (a j)) ∧ ∑ j ∈ I, a j * x j = 0 := by
  classical
  let e := I.equivFin.symm
  let z : Fin I.card → ZMod (2 ^ r) := fun j => x (e j).val
  have hp : ∀ k ∈ Finset.Icc 1 r,
      Even (Finset.univ.filter fun j => ¬ 2 ^ k ∣ (z j).val).card := by
    intro k hk
    have hc : (Finset.univ.filter fun j => ¬ 2 ^ k ∣ (z j).val).card =
        (I.filter fun j => ¬ 2 ^ k ∣ (x j).val).card := by
      apply Finset.card_bij (fun j _ => (e j).val)
      · intro j hj
        exact Finset.mem_filter.mpr ⟨(e j).property, (Finset.mem_filter.mp hj).2⟩
      · intro j _ l _ hjl
        exact e.injective (Subtype.ext hjl)
      · intro j hj
        obtain ⟨hj, hd⟩ := Finset.mem_filter.mp hj
        exact ⟨I.equivFin ⟨j, hj⟩, by simp [z, e, hd], by simp [e]⟩
    rw [hc]
    exact h k hk
  obtain ⟨b, hb, hs⟩ := unitWeightedZeroSum_of_even_nonDivisible Nat.prime_two z hp
  let a : ι → ZMod (2 ^ r) := fun j => if h : j ∈ I then b (I.equivFin ⟨j, h⟩) else 1
  refine ⟨a, fun j hj => by simpa [a, hj] using hb (I.equivFin ⟨j, hj⟩), ?_⟩
  rw [← Finset.sum_coe_sort I (fun j => a j * x j), ← e.sum_comp]
  simpa [a, z, e] using hs

private theorem unit_count_eq_one {ι : Type*} [Fintype ι] {r L : ℕ}
    (hr : 2 ≤ r) (hL : Even L) (hpow : 2 ^ r ≤ L)
    (hcard : Fintype.card ι = L + r - 1) (x : ι → ZMod (2 ^ r))
    (hx : ¬ ∃ I : Finset ι, I.card = L ∧ ∃ a : ι → ZMod (2 ^ r),
      (∀ j ∈ I, IsUnit (a j)) ∧ ∑ j ∈ I, a j * x j = 0) :
    (Finset.univ.filter fun j => IsUnit (x j)).card = 1 := by
  classical
  have htwo : 2 ≤ L := by
    have hp : 2 ^ 1 ≤ 2 ^ r := pow_le_pow_right₀ (by decide) (by omega)
    norm_num at hp
    omega
  have hu : (Finset.univ.filter fun j => IsUnit (x j)).card < 2 := by
    by_contra h
    obtain ⟨I, hI, h0, he⟩ := subset_even_positive hL htwo (by omega)
      (fun j => IsUnit (x j)) (by omega)
    exact hx ⟨I, hI, zero_sum_of_even_units_on I x h0 he⟩
  have hn : (Finset.univ.filter fun j => IsUnit (x j)).card ≠ 0 := by
    intro hz
    have hnot : ∀ j, ¬ IsUnit (x j) := by
      intro j hj
      have hempty := Finset.card_eq_zero.mp hz
      have hm : j ∈ Finset.univ.filter fun k => IsUnit (x k) := by simp [hj]
      rw [hempty] at hm
      simp at hm
    have hdiv : ∀ j, 2 ∣ (x j).val := by
      intro j
      have hi := ZMod.isUnit_natCast_iff_not_dvd_pow
        (a := (x j).val) Nat.prime_two (by omega : 0 < r)
      rw [ZMod.natCast_zmod_val] at hi
      exact not_not.mp (fun h => hnot j (hi.mpr h))
    obtain ⟨I, hI, he⟩ := even_intersections hL
      ((pow_le_pow_right₀ (by decide) (Nat.sub_le r 1)).trans hpow)
      (by omega : Fintype.card ι = L + (r - 1))
      (fun (k : Fin (r - 1)) j => ¬ 2 ^ (k.val + 2) ∣ (x j).val)
    apply hx
    refine ⟨I, hI, zero_sum_of_parities_on I x ?_⟩
    intro k hk
    have hkb := Finset.mem_Icc.mp hk
    by_cases hk1 : k = 1
    · subst k
      have hempty : (I.filter fun j => ¬ 2 ^ 1 ∣ (x j).val) = ∅ := by
        simp only [pow_one]
        exact Finset.filter_eq_empty_iff.mpr fun j _ => not_not.mpr (hdiv j)
      rw [hempty, Finset.card_empty]
      exact ⟨0, rfl⟩
    · simpa only [Nat.sub_add_cancel (by omega : 2 ≤ k)] using he ⟨k - 2, by omega⟩
  omega

private theorem halve_free {ι : Type*} {n m L : ℕ} [NeZero m] (hn : n = 2 * m)
    (V : Finset ι) (x : ι → ZMod n) (hv : ∀ j ∈ V, Even (x j).val)
    (hx : ¬ ∃ I : Finset ι, I.card = L ∧ ∃ a : ι → ZMod n,
      (∀ j ∈ I, IsUnit (a j)) ∧ ∑ j ∈ I, a j * x j = 0) :
    ¬ ∃ I : Finset V, I.card = L ∧ ∃ a : V → ZMod m,
      (∀ j ∈ I, IsUnit (a j)) ∧
        ∑ j ∈ I, a j * (((x j.val).val / 2 : ℕ) : ZMod m) = 0 := by
  classical
  subst n
  let : NeZero (2 * m) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩
  rintro ⟨I, hI, a, ha, hs⟩
  let e := I.equivFin.symm
  let z : Fin I.card → ZMod (2 * m) := fun j => ((x (e j).val.val).val / 2 : ℕ)
  have hsmall : ∃ b : Fin I.card → ZMod m, (∀ j, IsUnit (b j)) ∧
      ∑ j, b j * ZMod.castHom (dvd_mul_left m 2) (ZMod m) (z j) = 0 := by
    refine ⟨fun j => a (e j).val, fun j => ha _ (e j).property, ?_⟩
    rw [← Finset.sum_coe_sort I (fun j => a j * (((x j.val).val / 2 : ℕ) : ZMod m)),
      ← e.sum_comp] at hs
    simpa [z] using hs
  obtain ⟨b, hb, hbs⟩ := unitWeightedZeroSum_of_div_prime Nat.prime_two z hsmall
  let J := I.image Subtype.val
  let f : Fin I.card → ι := fun j => (e j).val.val
  have hf : Function.Injective f := by
    intro j k h
    exact e.injective (Subtype.ext (Subtype.ext h))
  let c : ι → ZMod (2 * m) := Function.extend f b (fun _ => 1)
  have hc : ∀ j, c (f j) = b j := fun j => hf.extend_apply _ _ j
  have htwo : ∀ j : Fin I.card, (2 : ZMod (2 * m)) * z j = x (e j).val.val := by
    intro j
    have heven := hv _ (e j).val.property
    simpa only [z, Nat.cast_mul, Nat.cast_two, ZMod.natCast_zmod_val] using
      congrArg (fun k : ℕ => (k : ZMod (2 * m))) (Nat.two_mul_div_two_of_even heven)
  refine hx ⟨J, ?_, c, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Subtype.val_injective, hI]
  · intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    have heq : c k.val = b (I.equivFin ⟨k, hk⟩) := by
      simpa only [f, e, Equiv.symm_apply_apply] using hc (I.equivFin ⟨k, hk⟩)
    rw [heq]
    exact hb _
  · have hsum : ∑ j : Fin I.card, c (e j).val.val * x (e j).val.val =
        ∑ j ∈ J, c j * x j := by
      rw [Finset.sum_image]
      · rw [← Finset.sum_coe_sort I (fun j : V => c j.val * x j.val), ← e.sum_comp]
      · intro j _ k _ h
        exact Subtype.ext h
    rw [← hsum]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hbs
    change c (f j) * x (f j) = b j * (2 * z j)
    rw [hc, htwo]

private theorem profile_general (r : ℕ) (hr : 1 ≤ r) {ι : Type*} [Fintype ι] {L : ℕ}
    (hL : Even L) (hpow : 2 ^ r ≤ L) (hcard : Fintype.card ι = L + r - 1)
    (x : ι → ZMod (2 ^ r))
    (hx : ¬ ∃ I : Finset ι, I.card = L ∧ ∃ a : ι → ZMod (2 ^ r),
      (∀ j ∈ I, IsUnit (a j)) ∧ ∑ j ∈ I, a j * x j = 0) :
    ∃ y : ι → ZMod (2 ^ r),
      ((∀ i < r - 1, (Finset.univ.filter fun j => y j = 2 ^ i).card = 1) ∧
        Odd (Finset.univ.filter fun j => y j = 2 ^ (r - 1)).card ∧
        ∀ j, y j = 0 ∨ ∃ i < r, y j = 2 ^ i) ∧
      ∃ b : ι → ZMod (2 ^ r), (∀ j, IsUnit (b j)) ∧ ∀ j, y j = b j * x j := by
  classical
  induction r generalizing ι L with
  | zero => omega
  | succ s ih =>
    by_cases hs : s = 0
    · subst s
      have hx01 : ∀ j, x j = 0 ∨ x j = 1 := by
        intro j
        have hv := ZMod.val_lt (x j)
        change (x j).val < 2 at hv
        have hcast := ZMod.natCast_zmod_val (x j)
        rcases (by omega : (x j).val = 0 ∨ (x j).val = 1) with hj | hj
        · left
          simpa [hj] using hcast.symm
        · right
          simpa [hj] using hcast.symm
      have hodd : Odd (Finset.univ.filter fun j => x j = 1).card := by
        apply Nat.not_even_iff_odd.mp
        intro he
        apply hx
        refine ⟨Finset.univ, by simpa using hcard, zero_sum_of_parities_on Finset.univ x ?_⟩
        intro k hk
        have hk1 : k = 1 := by have hb := Finset.mem_Icc.mp hk; omega
        subst k
        have hf : (Finset.univ.filter fun j => ¬ 2 ^ 1 ∣ (x j).val) =
            (Finset.univ.filter fun j => x j = 1) := by
          ext j
          rcases hx01 j with hj | hj <;> simp [hj, ZMod.val_one_eq_one_mod]
        rwa [hf]
      refine ⟨x, ⟨fun i hi => by omega, by simpa using hodd, ?_⟩,
        fun _ => 1, fun _ => isUnit_one, fun _ => by simp⟩
      intro j
      rcases hx01 j with hj | hj
      · exact Or.inl hj
      · exact Or.inr ⟨0, by decide, by simpa using hj⟩
    · have hs1 : 1 ≤ s := by omega
      have hunit := unit_count_eq_one (by omega : 2 ≤ s + 1) hL hpow hcard x hx
      obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hunit
      have hu0 : IsUnit (x j0) := by
        have hmem : j0 ∈ Finset.univ.filter fun j => IsUnit (x j) := by rw [hj0]; simp
        exact (Finset.mem_filter.mp hmem).2
      let V := Finset.univ.erase j0
      have hv : ∀ j ∈ V, Even (x j).val := by
        intro j hj
        have hjne := (Finset.mem_erase.mp hj).1
        have hnot : ¬ IsUnit (x j) := by
          intro h
          have hm : j ∈ Finset.univ.filter fun k => IsUnit (x k) := by simp [h]
          rw [hj0, Finset.mem_singleton] at hm
          exact hjne hm
        have hiff := ZMod.isUnit_natCast_iff_not_dvd_pow
          (a := (x j).val) Nat.prime_two (by omega : 0 < s + 1)
        rw [ZMod.natCast_zmod_val] at hiff
        exact even_iff_two_dvd.mpr (not_not.mp (fun h => hnot (hiff.mpr h)))
      have hn : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ, mul_comm]
      let z : V → ZMod (2 ^ s) := fun j => ((x j.val).val / 2 : ℕ)
      have hfree := halve_free hn V x hv hx
      have hV : Fintype.card V = L + s - 1 := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ j0)]
        simp only [Finset.card_univ]
        omega
      obtain ⟨y, ⟨hylow, hytop, hyform⟩, b, hb, hyb⟩ := ih hs1 hL
        ((pow_le_pow_right₀ (by decide) (Nat.le_succ s)).trans hpow) hV z hfree
      let D : ZMod (2 ^ s) → ZMod (2 ^ (s + 1)) := fun u => ((2 * u.val : ℕ) : ZMod _)
      have hDval : ∀ u, (D u).val = 2 * u.val := by
        intro u
        apply ZMod.val_natCast_of_lt
        rw [hn]
        exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt u) (by decide)
      have hDinj : Function.Injective D := by
        intro u v h
        have hval := congrArg ZMod.val h
        rw [hDval, hDval] at hval
        apply ZMod.val_injective
        omega
      have hDpow : ∀ i < s, D (2 ^ i) = 2 ^ (i + 1) := by
        intro i hi
        have hval : (2 ^ i : ZMod (2 ^ s)).val = 2 ^ i := by
          have hc : (2 ^ i : ZMod (2 ^ s)) = ((2 ^ i : ℕ) : ZMod (2 ^ s)) := by simp
          rw [hc]
          exact ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hi)
        simp only [D, hval, Nat.cast_mul, Nat.cast_two, Nat.cast_pow, pow_succ']
      have hDne : ∀ u, D u ≠ 1 := by
        intro u h
        have he := congrArg ZMod.val h
        have hN : 1 < 2 ^ (s + 1) := one_lt_pow₀ (by decide) (by omega)
        rw [hDval, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hN] at he
        omega
      let Y : ι → ZMod (2 ^ (s + 1)) := fun j =>
        if h : j ∈ V then D (y ⟨j, h⟩) else 1
      have hY0 : Y j0 = 1 := by simp [Y, V]
      have hYV : ∀ j : V, Y j.val = D (y j) := fun j => by simp [Y, j.property]
      have hcount : ∀ i < s,
          (Finset.univ.filter fun j => Y j = 2 ^ (i + 1)).card =
          (Finset.univ.filter fun j => y j = 2 ^ i).card := by
        intro i hi
        symm
        apply Finset.card_bij (fun j _ => j.val)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [hYV, hj, hDpow i hi]
        · intro j _ k _ h
          exact Subtype.ext h
        · intro j hj
          have he : Y j = 2 ^ (i + 1) := (Finset.mem_filter.mp hj).2
          have hjV : j ∈ V := by
            by_contra h
            have hYj : Y j = 1 := by simp [Y, h]
            have hp : D (2 ^ i) = 1 := by rw [hDpow i hi, ← he, hYj]
            exact hDne _ hp
          refine ⟨⟨j, hjV⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply hDinj
          rw [← hYV, hDpow i hi]
          exact he
      have hones : (Finset.univ.filter fun j => Y j = 1).card = 1 := by
        have he : (Finset.univ.filter fun j => Y j = 1) = {j0} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h
            by_contra hj
            have hjV : j ∈ V := by simp [V, hj]
            exact hDne _ ((hYV ⟨j, hjV⟩).symm.trans h)
          · rintro rfl
            exact hY0
        rw [he, Finset.card_singleton]
      refine ⟨Y, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i hi
        by_cases hi0 : i = 0
        · subst i
          simpa only [pow_zero] using hones
        · have his : i - 1 < s := by omega
          have hiadd : i - 1 + 1 = i := by omega
          rw [← hiadd, hcount (i - 1) his]
          exact hylow (i - 1) (by omega)
      · have hsadd : s - 1 + 1 = s := by omega
        have hct := hcount (s - 1) (by omega)
        rw [hsadd] at hct
        simpa only [Nat.add_sub_cancel] using hct.symm ▸ hytop
      · intro j
        by_cases hj : j ∈ V
        · rcases hyform ⟨j, hj⟩ with he | ⟨i, hi, he⟩
          · left
            rw [hYV ⟨j, hj⟩, he]
            simp [D]
          · right
            exact ⟨i + 1, by omega, by rw [hYV ⟨j, hj⟩, he, hDpow i hi]⟩
        · right
          exact ⟨0, by omega, by simp [Y, hj]⟩
      · have hd : 2 ^ s ∣ 2 ^ (s + 1) := ⟨2, pow_succ 2 s⟩
        choose B hB using fun j : V => ZMod.unitsMap_surjective hd (hb j).unit
        have hred : ∀ j : V, ZMod.castHom hd (ZMod (2 ^ s)) (B j : ZMod _) = b j := by
          intro j
          rw [ZMod.castHom_apply, ← ZMod.unitsMap_val hd, hB, (hb j).unit_spec]
        let C : ι → ZMod (2 ^ (s + 1)) := fun j =>
          if h : j ∈ V then (B ⟨j, h⟩ : ZMod _) else ((hu0.unit⁻¹ : (ZMod (2 ^ (s + 1)))ˣ) : ZMod _)
        refine ⟨C, fun j => ?_, fun j => ?_⟩
        · by_cases hj : j ∈ V
          · simpa only [C, dite_eq_left hj] using (B ⟨j, hj⟩).isUnit
          · simpa only [C, dite_eq_right hj] using hu0.unit⁻¹.isUnit
        · by_cases hj : j ∈ V
          · let v : V := ⟨j, hj⟩
            have hnat : (((B v : ZMod (2 ^ (s + 1))).val * ((x j).val / 2) : ℕ) :
                ZMod (2 ^ s)) = ((y v).val : ZMod (2 ^ s)) := by
              calc
                _ = ZMod.castHom hd (ZMod (2 ^ s)) (B v : ZMod _) * z v := by
                  rw [Nat.cast_mul, ← map_natCast (ZMod.castHom hd (ZMod (2 ^ s))),
                    ZMod.natCast_zmod_val]
                _ = y v := by rw [hred]; exact (hyb v).symm
                _ = _ := by simp
            have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hnat
            have hscaled := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmod.mul_left' 2)
            rw [← hn] at hscaled
            have hxeven := Nat.two_mul_div_two_of_even (hv j hj)
            have hxc : (2 : ZMod (2 ^ (s + 1))) * (((x j).val / 2 : ℕ) : ZMod _) = x j := by
              simpa only [Nat.cast_mul, Nat.cast_two, ZMod.natCast_zmod_val] using
                congrArg (fun n : ℕ => (n : ZMod (2 ^ (s + 1)))) hxeven
            simp only [Y, C, dite_eq_left hj]
            change D (y v) = (B v : ZMod _) * x j
            rw [← hxc]
            simpa only [D, Nat.cast_mul, Nat.cast_two, ZMod.natCast_zmod_val,
              mul_left_comm] using hscaled.symm
          · have hj0 : j = j0 := by simpa [V] using hj
            subst j
            simp only [Y, C, dite_eq_right hj]
            have hinv := congrArg (fun u : (ZMod (2 ^ (s + 1)))ˣ =>
              (u : ZMod (2 ^ (s + 1)))) (inv_mul_cancel hu0.unit)
            simp only [Units.val_mul, Units.val_one] at hinv
            simpa only [hu0.unit_spec] using hinv.symm


@[expose] public section

set_option quotPrecheck false in
local notation "HasUnitWeightedZeroSumOfCard" n:max L:max x:max =>
  ∃ I : Finset _, I.card = L ∧
    ∃ a : _ → ZMod n, (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0

/-- **Structure of extremal sequences for unit-weighted zero sums of length $2^r$.** Let $r \ge 1$,
let $n = 2^r$, let $U(n)$ be the set of units of $\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$, and let
$x = (x_1, \dots, x_{n+r-1})$ be a sequence in $\mathbb{Z}_n$ with no $U(n)$-weighted zero-sum
subsequence of length $n$: there is no set $I$ of exactly $n$ indices with units $a_i \in U(n)$
for $i \in I$ such that $\sum_{i \in I} a_i x_i = 0$. Then $x$ is $U(n)$-equivalent to a sequence
$(y_1, \dots, y_{n+r-1})$ in $\mathbb{Z}_n$ in which $2^i$ occurs exactly once for each
$i \in [0, r - 2]$, $2^{r-1}$ occurs an odd number of times and every other term is $0$: there
are a unit $c$, units $b_1, \dots, b_{n+r-1}$ and a permutation $\sigma$ of the indices with
$c \, y_{\sigma(i)} = b_i x_i$ for every $i$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Theorem 6.6 (`integers-2024-A38-thm-6-6`). -/
public theorem unitEquiv_profile_of_eExtremal {r : ℕ} (hr : 1 ≤ r)
    (x : Fin (2 ^ r + r - 1) → ZMod (2 ^ r))
    (hx : ¬ HasUnitWeightedZeroSumOfCard (2 ^ r) (2 ^ r) x) :
    ∃ y : Fin (2 ^ r + r - 1) → ZMod (2 ^ r),
      ((∀ i < r - 1, (Finset.univ.filter fun j => y j = 2 ^ i).card = 1) ∧
        Odd (Finset.univ.filter fun j => y j = 2 ^ (r - 1)).card ∧
        ∀ j, y j = 0 ∨ ∃ i < r, y j = 2 ^ i) ∧
      ∃ c : ZMod (2 ^ r), IsUnit c ∧ ∃ σ : Equiv.Perm (Fin (2 ^ r + r - 1)),
        ∃ b : Fin (2 ^ r + r - 1) → ZMod (2 ^ r), (∀ i, IsUnit (b i)) ∧
          ∀ i, c * y (σ i) = b i * x i
    := by
  have he : Even (2 ^ r) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact ⟨2 ^ s, by rw [pow_succ]; omega⟩
  obtain ⟨y, hy, b, hb, hxy⟩ := profile_general r hr he le_rfl (by simp) x hx
  refine ⟨y, hy, 1, isUnit_one, Equiv.refl _, b, hb, fun i => ?_⟩
  simpa using hxy i


end

end MetaMathlibExt
