/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.SlopeBlocks
public import MathlibExt.NumberTheory.KFull
import Mathlib.Tactic.Ring

/-!
# Changing the slope without changing the norm

The inverse of 2 modulo an odd prime determines the number of
exchanges needed. In `Imaginary p K`, a principal ideal of slope zero
with nonsquare norm coprime to p has norm equal to a sum of two
positive squarefull numbers.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open NumberField Finset

namespace Imaginary

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

/-- For prime p, a principal ideal in `E` of slope zero whose norm is
nonsquare and coprime to p has norm equal to a sum of two positive
squarefull numbers. -/
theorem squarefull_of_slope_zero (I : away p (𝓞 K))
    (hc : idealClass p (𝓞 K) I = 1) (hs : slope E.coord I = 0)
    (hn : ¬IsSquare (Ideal.absNorm (I : Ideal (𝓞 K)))) :
    ∃ a b, Nat.IsKFull 2 a ∧ Nat.IsKFull 2 b ∧ Ideal.absNorm (I : Ideal (𝓞 K)) = a + b := by
  have h := (idealClass_eq_one I).mp hc
  let z := Submodule.IsPrincipal.generator (I : Ideal (𝓞 K))
  have hz : (I : Ideal (𝓞 K)) = Ideal.span {z} := (Ideal.span_singleton_generator _).symm
  have hform := E.norm_span z
  rw [← hz] at hform
  have hx : ((E.coord z).re : ZMod p) ≠ 0 := by
    intro he
    have hmod := congrArg (fun n : ℤ => (n : ZMod p)) hform
    apply (show (Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod p) ≠ 0 from I.property)
    simpa [he] using hmod
  rw [slope_eq E.coord hz, div_eq_zero_iff] at hs
  obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hs.resolve_right hx)
  let x := (E.coord z).re
  have hxy : Ideal.absNorm (I : Ideal (𝓞 K)) = x.natAbs ^ 2 + p ^ 3 * y.natAbs ^ 2 := by
    apply Nat.cast_injective (R := ℤ)
    rw [hform, hy, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      Int.natAbs_sq, Int.natAbs_sq]
    dsimp [x]
    ring
  have hxn : x.natAbs ≠ 0 := by
    intro he
    exact hx (by rw [show (E.coord z).re = 0 from Int.natAbs_eq_zero.mp he, Int.cast_zero])
  have hyn : y.natAbs ≠ 0 := by
    intro he
    exact hn ⟨x.natAbs, by simpa [he, sq] using hxy⟩
  have hsq (n : ℕ) (hn : n ≠ 0) : Nat.IsKFull 2 (n ^ 2) :=
    ⟨pow_ne_zero _ hn, fun _ hq hd => pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow hd) _⟩
  exact ⟨_, _, hsq _ hxn, Nat.isKFull_prime_pow_mul Fact.out (by decide : 2 ≤ 3)
    (hsq _ hyn), hxy⟩

/-- For an odd prime p, a principal product of oriented split factors in `E`
with nonsquare norm gives a sum of two squarefull numbers if every label of
a slope-one principal list l occurs at least p times the length of l. -/
theorem squarefull_of_supply (hp : p ≠ 2) {l : List (ℕ × Bool)} {s : Finset (ℕ × Bool)}
    (hl : idealClass p (𝓞 K) (l.map E.side).prod = 1)
    (h₁ : slope E.coord (l.map E.side).prod = 1)
    (hs : ∀ i ∈ s, Split p i.1) (h : E.supply l s (p * l.length))
    (hc : idealClass p (𝓞 K) (∏ i ∈ s, E.side i) = 1)
    (hn : ¬IsSquare (∏ i ∈ s, i.1)) :
    ∃ a b, Nat.IsKFull 2 a ∧ Nat.IsKFull 2 b ∧ (∏ i ∈ s, i.1) = a + b := by
  have ht : (2 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (mt (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hp)
  let m := slope E.coord (∏ i ∈ s, E.side i)
  let k := (m / 2).val
  have hk : k < p := ZMod.val_lt _
  have hl' : E.supply l s (k * l.length) := by
    intro i hi
    obtain ⟨u, hu, hb, he⟩ := h i hi
    exact ⟨u, hu, (Nat.mul_le_mul_right _ hk.le).trans hb, he⟩
  obtain ⟨I, hi, hiN, his⟩ := E.flip_many hl h₁ k 1 hs hl' (by simpa only [one_mul] using hc)
  rw [one_mul, E.norm_sides hs] at hiN
  rw [one_mul, show (k : ZMod p) = m / 2 from ZMod.natCast_zmod_val _,
    div_mul_cancel₀ _ ht, show m = slope E.coord (∏ i ∈ s, E.side i) from rfl, sub_self] at his
  rw [← hiN] at hn ⊢
  exact E.squarefull_of_slope_zero I hi his hn

end Imaginary

end MathlibExt.NumberTheory.SquarefullSums
