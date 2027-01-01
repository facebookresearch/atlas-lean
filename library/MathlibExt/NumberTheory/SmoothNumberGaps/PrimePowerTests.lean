/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmoothNumberGaps.CyclotomicSeparation
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# Power tests in one number field

Adjoin a root for each pair of a proposed difference and a coprime element
of the finite support. The exponent is fixed by the difference. Each step
preserves the nonpower obstructions for all differences.
-/

open NumberField Finset

namespace MathlibExt.NumberTheory.SmoothNumberGaps

variable {ι : Type} {d n : ι → ℕ}

private theorem adjoin_pairs {K : Type} [Field K] [NumberField K]
    (hn : ∀ i, (n i).Prime) (hinj : Function.Injective n)
    (hz : ∀ i, ∃ z : K, IsPrimitiveRoot z (n i)) (hd : ∀ i, NoPowerMultiple K (d i) (n i))
    (T : Finset (ι × ℕ)) (hT : ∀ t ∈ T, (d t.1).Coprime t.2) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L),
      (∀ i, ∃ z : L, IsPrimitiveRoot z (n i)) ∧ (∀ i, NoPowerMultiple L (d i) (n i)) ∧
      ∀ t ∈ T, ∃ x : L, x ^ n t.1 = (t.2 : L) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨K, inferInstance, inferInstance, hz, hd, by simp⟩
  | @insert t T _ ih =>
    obtain ⟨E, _, _, hz', hd', hr⟩ := ih (fun s hs => hT s (mem_insert_of_mem hs))
    obtain ⟨L, _, _, _, ht, hL⟩ := adjoin_test_root hn hinj hz' hd' t.1 (hT t (mem_insert_self ..))
    refine ⟨L, inferInstance, inferInstance, fun i => ?_, hL, fun s hs => ?_⟩
    · obtain ⟨z, hzE⟩ := hz' i
      exact ⟨_, hzE.map_of_injective (algebraMap E L).injective⟩
    · rcases mem_insert.mp hs with rfl | hs
      · exact ht
      obtain ⟨x, hx⟩ := hr s hs
      exact ⟨algebraMap E L x, by rw [← map_pow, hx, map_natCast]⟩

/-- For finitely many natural differences `d i > 1`, a natural bound `B` and
a finite set `S` of naturals, choose a number field and prime exponents
`n i > B`. Each `d i` is a nonpower of the corresponding exponent in the field.
Its ring of integers contains a primitive root of unity of order `n i` and
an `n i`th root of each element of `S` coprime to `d i`. -/
public theorem power_test_field [Finite ι] (d : ι → ℕ) (hd : ∀ i, 1 < d i) (B : ℕ)
    (S : Finset ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (n : ι → ℕ) (z : ι → 𝓞 K), ∀ i,
      (n i).Prime ∧ B < n i ∧ IsPrimitiveRoot (z i) (n i) ∧
      (∀ b : K, b ^ n i ≠ (d i : K)) ∧
      ∀ q ∈ S, (d i).Coprime q → ∃ x : 𝓞 K, x ^ n i = (q : 𝓞 K) := by
  let := Fintype.ofFinite ι
  obtain ⟨n, E, _, _, hinj, h⟩ := cyclotomic_obstructions d hd B
  let T := (univ ×ˢ S).filter fun t : ι × ℕ => (d t.1).Coprime t.2
  obtain ⟨K, _, _, hz, hp, hr⟩ := adjoin_pairs (fun i => (h i).1) hinj
    (fun i => (h i).2.2.1) (fun i => (h i).2.2.2) T (fun _ ht => (mem_filter.mp ht).2)
  choose z hζ using hz
  have hnz (i : ι) : NeZero (n i) := ⟨(h i).1.ne_zero⟩
  refine ⟨K, inferInstance, inferInstance, n, fun i => (hζ i).toInteger, fun i =>
    ⟨(h i).1, (h i).2.1, (hζ i).toInteger_isPrimitiveRoot, ?_, fun q hq hc => ?_⟩⟩
  · simpa using hp i 1 (by simp)
  · obtain ⟨x, hx⟩ := hr (i, q) (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, hq⟩, hc⟩)
    let y : 𝓞 K := ⟨x, IsIntegral.of_pow (h i).1.pos (hx.symm ▸ isIntegral_natCast q)⟩
    refine ⟨y, RingOfIntegers.ext ?_⟩
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, RingOfIntegers.coe_eq_algebraMap, map_natCast]
    exact hx

end MathlibExt.NumberTheory.SmoothNumberGaps
