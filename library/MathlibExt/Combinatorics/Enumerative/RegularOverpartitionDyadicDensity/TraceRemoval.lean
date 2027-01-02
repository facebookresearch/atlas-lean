/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Ring

/-!
# Removing the nonidentity terms of a modular trace

For products `f H^m`, the contribution from each coset is geometric in `m`. If the
nonidentity ratios are twice multipliers of an additive group of functions, membership
of the first few remainders controls all the later ones. This avoids any hypothesis on
the individual translates of `f` at the other cusps.

For a finitely generated additive coefficient module in characteristic zero, sufficiently
large powers of two times the module meet the integers only in even integers.
-/

namespace MetaMathlibExt.RegularOverpartitionDyadicDensity

variable {R ι : Type*} [CommRing R]

/-- For a finitely generated ℤ-submodule `B` of a commutative ring of characteristic zero,
every integer in `2 ^ m * B` is even for all sufficiently large natural `m`. We apply
`monotone_stabilizes_iff_noetherian` to the elements of `B` becoming integral after scaling. -/
public theorem two_dvd_int_of_mem_pow_mul [CharZero R] (B : Submodule ℤ R) (hB : B.FG) :
    ∃ e : ℕ, ∀ m ≥ e, ∀ z : ℤ, ∀ y ∈ B, (z : R) = 2 ^ m * y → 2 ∣ z := by
  let C (n : ℕ) := (Submodule.span ℤ {(1 : R)}).comap (((2 : ℤ) ^ n) • B.subtype)
  have mem (n : ℕ) (y : B) : y ∈ C n ↔ ∃ z : ℤ, (z : R) = 2 ^ n * (y : R) := by
    simp [C, Submodule.mem_span_singleton, zsmul_eq_mul]
  have mono : Monotone C := by
    apply monotone_nat_of_le_succ
    intro n y hy
    obtain ⟨z, hz⟩ := (mem n y).mp hy
    exact (mem (n + 1) y).mpr ⟨2 * z, by rw [Int.cast_mul, Int.cast_ofNat, hz,
      pow_succ', mul_assoc]⟩
  obtain ⟨e, he⟩ := monotone_stabilizes_iff_noetherian.mpr
    (isNoetherian_of_fg_of_noetherian B hB) ⟨C, mono⟩
  refine ⟨e + 1, ?_⟩
  rintro (_ | m) hm z y hy hz
  · omega
  have eq : C m = C (m + 1) := (he m (by omega)).symm.trans (he _ (by omega))
  have hmem : (⟨y, hy⟩ : B) ∈ C m := eq.symm ▸ (mem _ _).mpr ⟨z, hz⟩
  obtain ⟨t, ht⟩ := (mem _ _).mp hmem
  refine ⟨t, Int.cast_injective (α := R) ?_⟩
  rw [Int.cast_mul, Int.cast_ofNat, ht, hz, pow_succ', mul_assoc]

-- Subtracting a multiple of the sequence from its shift removes one ratio at a time.
private theorem sum_mul_pow_mem (B : AddSubgroup R) (s : Finset ι) (g h : ι → R)
    (hh : ∀ i ∈ s, ∃ u : R, h i = 2 * u ∧ ∀ x ∈ B, u * x ∈ B)
    (hinit : ∀ n < s.card, ∑ i ∈ s, g i * h i ^ n ∈ B) (m : ℕ) :
    ∃ y ∈ B, ∑ i ∈ s, g i * h i ^ m = (2 : R) ^ (m + 1 - s.card) * y := by
  classical
  induction s using Finset.induction_on generalizing g m with
  | empty => exact ⟨0, B.zero_mem, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u, hu, hm⟩ := hh i (by simp)
    let G (j : ι) := g j * (h j - h i)
    have step (n : ℕ) : ∑ j ∈ s, G j * h j ^ n =
        ∑ j ∈ insert i s, g j * h j ^ (n + 1) -
          h i * ∑ j ∈ insert i s, g j * h j ^ n := by
      simp only [Finset.sum_insert hi, mul_add, Finset.mul_sum, pow_succ]
      rw [add_sub_add_comm, show g i * (h i ^ n * h i) - h i * (g i * h i ^ n) = 0 by ring,
        zero_add, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [G]
      ring
    rw [Finset.card_insert_of_notMem hi] at hinit ⊢
    have h0 (n : ℕ) (hn : n < s.card) : ∑ j ∈ s, G j * h j ^ n ∈ B := by
      rw [step, hu, mul_assoc, two_mul]
      have hx := hm _ (hinit n (by omega))
      exact B.sub_mem (hinit _ (by omega)) (B.add_mem hx hx)
    induction m with
    | zero => exact ⟨_, hinit 0 (by omega), by simp⟩
    | succ m prev =>
      by_cases hm' : m < s.card
      · exact ⟨_, hinit (m + 1) (by omega), by
          rw [show m.succ + 1 - (s.card + 1) = 0 by omega, pow_zero, one_mul]⟩
      obtain ⟨x, hx, he⟩ := ih G (fun j hj => hh j (Finset.mem_insert_of_mem hj)) h0 m
      obtain ⟨y, hy, hf⟩ := prev
      refine ⟨x + u * y, B.add_mem hx (hm _ hy), ?_⟩
      rw [step] at he
      rw [sub_eq_iff_eq_add.mp he, hf, hu,
        show m.succ + 1 - (s.card + 1) = m + 1 - (s.card + 1) + 1 by omega,
        show m + 1 - s.card = m + 1 - (s.card + 1) + 1 by omega, pow_succ]
      ring

open UpperHalfPlane ModularForm SlashInvariantForm
open scoped ModularForm

variable {K G : Subgroup (GL (Fin 2) ℝ)} [K.HasDetPlusMinusOne] [G.HasDetPlusMinusOne]
  [K.IsFiniteRelIndex G] {k w : ℤ}

local notation "𝒬" => G ⧸ K.subgroupOf G

/-- Let `K` have finite relative index in `G`, both with determinants ±1, and put
`t = K.relIndex G - 1`. For modular forms `f,H` on `K`, suppose each translate of `H`
by an element of `G` outside `K` is twice a multiplier preserving an additive subgroup
`B` of functions. If the trace of `f H^n` minus `f H^n` belongs to `B` for `0 ≤ n < t`,
then for every natural `m` that difference at `m` belongs to `2 ^ (m + 1 - t) * B`,
with truncated subtraction. -/
public theorem trace_mul_pow_sub_mem (f : ModularForm K k) (H : ModularForm K w)
    (B : AddSubgroup (ℍ → ℂ))
    (hH : ∀ γ ∈ G, γ ∉ K → ∃ u : ℍ → ℂ, (H : ℍ → ℂ) ∣[w] γ = 2 * u ∧
      ∀ x ∈ B, u * x ∈ B)
    (hinit : ∀ n < K.relIndex G - 1,
      ⇑(ModularForm.trace G (f.mul (H.pow n))) - ⇑(f.mul (H.pow n)) ∈ B) (m : ℕ) :
    ∃ y ∈ B, ⇑(ModularForm.trace G (f.mul (H.pow m))) - ⇑(f.mul (H.pow m)) =
      2 ^ (m + 1 - (K.relIndex G - 1)) * y := by
  classical
  let : Fintype 𝒬 := Fintype.ofFinite _
  let e : 𝒬 := QuotientGroup.mk (1 : G)
  let s := (Finset.univ : Finset 𝒬).erase e
  have card : s.card = K.relIndex G - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  -- The inverse in quotientFunc makes these the right cosets Kγ for the right slash action.
  have err (n : ℕ) : ⇑(ModularForm.trace G (f.mul (H.pow n))) - ⇑(f.mul (H.pow n)) =
      ∑ q ∈ s, quotientFunc f q * quotientFunc H q ^ n := by
    have idTerm : quotientFunc (f.mul (H.pow n)) e = ⇑(f.mul (H.pow n)) := by
      simp [e, quotientFunc_mk]
    rw [ModularForm.coe_trace, ← idTerm, ← Finset.sum_erase_eq_sub (Finset.mem_univ e)]
    apply Finset.sum_congr rfl
    intro q _
    induction q using QuotientGroup.induction_on with
    | H a =>
      simp only [quotientFunc_mk, ModularForm.coe_mul, ModularForm.coe_pow, mul_slash,
        pow_slash, Subgroup.HasDetPlusMinusOne.abs_det (G.inv_mem a.2), one_zpow, one_smul]
  rw [err, ← card]
  apply sum_mul_pow_mem
  · intro q hq
    have hne := (Finset.mem_erase.mp hq).1
    clear hq
    induction q using QuotientGroup.induction_on with
    | H a =>
      apply hH _ (G.inv_mem a.2)
      intro ha
      apply hne
      exact QuotientGroup.eq.mpr (by simpa [Subgroup.mem_subgroupOf] using ha)
  · intro n hn
    rw [← err]
    exact hinit n (card ▸ hn)

end MetaMathlibExt.RegularOverpartitionDyadicDensity
