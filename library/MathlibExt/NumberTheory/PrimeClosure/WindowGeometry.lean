/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.PropagationBounds
import Mathlib.Tactic

/-!
# Geometry of the input and output windows

For `N ≥ 1000` and `10 L ≤ 23 N`, a missing output at index `t`
and a reached third input at index `r`
specify the integer sum `t - 1 - r`. The windows ensure that each such
sum has many ordered representations, and that congruence modulo the
counting modulus suffices to recover the integer equality.
-/

open Finset

namespace MathlibExt.NumberTheory.PrimeClosure

/-- The third input, in the opposite class, has index in `[⌊7N/10⌋,⌊8N/10⌋)`. -/
@[expose] public def third (N : ℕ) := Ico (7 * N / 10) (8 * N / 10)

/-- The output window `[⌊22N/10⌋,L)` ends at the prefix cutoff `L`. -/
@[expose] public def output (N L : ℕ) := Ico (22 * N / 10) L

variable {N L : ℕ} [NeZero N]

private def band (N : ℕ) := Icc (135 * N / 100) (165 * N / 100)

omit [NeZero N] in
private theorem in_band (hl : 10 * L ≤ 23 * N) {t r : ℕ}
    (ht : t ∈ output N L) (hr : r ∈ third N) :
    t - 1 - r ∈ band N ∧ r + 1 ≤ t := by
  simp only [output, third, band, mem_Ico, mem_Icc] at *
  omega

omit [NeZero N] in
/-- Suppose `10 L ≤ 23 N`. A difference between an output
index and a third input, offset by one, agrees with a sum of two input
indices modulo `N` only when the corresponding equality holds over ℕ. -/
public theorem recover_sum (hl : 10 * L ≤ 23 * N)
    {t r x y : ℕ} (ht : t ∈ output N L) (hr : r ∈ third N)
    (hx : x ∈ inputs N) (hy : y ∈ inputs N)
    (he : (t : ZMod N) - 1 - r = (x : ZMod N) + y) : x + y + r + 1 = t := by
  have h₀ : x + y + r + 1 ≡ t [MOD N] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    rw [← he]
    abel
  simp only [output, third, inputs, mem_Ico] at *
  exact le_antisymm (h₀.le_of_lt_add (by omega)) (h₀.symm.le_of_lt_add (by omega))

private theorem per_sum {c : ℝ} (hc : 0 ≤ c) (hn : 1000 ≤ N) {s : ℕ} (hs : s ∈ band N) :
    let u : ZMod N → ℝ := window (inputs N) (fun _ => c)
    c ^ 2 * N / 10 ≤ ∑ x, u x * u (s - x) := by
  intro u
  let I := Ico (max (6 * N / 10) (s + 1 - 9 * N / 10))
    (min (9 * N / 10) (s + 1 - 6 * N / 10))
  have hf (x) (hx : x ∈ I) : x ∈ inputs N ∧ s - x ∈ inputs N ∧ x ≤ s := by
    simp only [I, band, inputs, mem_Icc, mem_Ico] at *
    omega
  have hcard : (N : ℝ) ≤ 10 * I.card := by
    exact_mod_cast (show N ≤ 10 * I.card by
      simp only [band, mem_Icc, I, Nat.card_Ico] at *
      omega)
  have hi {x : ℕ} (hx : x ∈ inputs N) : x < N := by
    have := (mem_Ico.mp hx).2
    omega
  have hu {x : ℕ} (hx : x ∈ inputs N) : u x = c := by
    simp [u, window, ZMod.val_natCast_of_lt (hi hx), hx]
  have hu₀ (x) : 0 ≤ u x := by unfold u window; split <;> simp [hc]
  have hinj : Set.InjOn (fun n : ℕ => (n : ZMod N)) I := by
    intro a ha b hb h
    simpa [ZMod.val_natCast_of_lt (hi (hf _ ha).1), ZMod.val_natCast_of_lt (hi (hf _ hb).1)]
      using congrArg ZMod.val h
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (I.image (fun n : ℕ => (n : ZMod N)))) (fun x _ _ => mul_nonneg (hu₀ x) (hu₀ _)))
  rw [sum_image hinj]
  have he (x) (hx : x ∈ I) : u x * u ((s : ZMod N) - x) = c ^ 2 := by
    obtain ⟨h₁, h₂, h₃⟩ := hf x hx
    rw [← Nat.cast_sub h₃, hu h₁, hu h₂, sq]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hcard (sq_nonneg c)]

/-- For `N ≥ 1000`, `10 L ≤ 23 N` and any set of offset differences
arising from the output and third-input windows, the weight equal to
`c ≥ 0` on the input window and zero elsewhere has at least
`c² N |B| / 10` total pair weight at those residues. -/
public theorem dense_pairs {c : ℝ} (hc : 0 ≤ c) (hn : 1000 ≤ N) (hl : 10 * L ≤ 23 * N)
    {B : Finset (ZMod N)} (hb : ∀ z ∈ B, ∃ t ∈ output N L,
      ∃ r ∈ third N, (t : ZMod N) - 1 - r = z) :
    let u : ZMod N → ℝ := window (inputs N) (fun _ => c)
    c ^ 2 * N * B.card / 10 ≤ pairs u u B := by
  intro u
  rw [group_pairs]
  calc
    _ = ∑ _ ∈ B, c ^ 2 * N / 10 := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨t, ht, r, hr, rfl⟩ := hb z hz
      obtain ⟨hs, he⟩ := in_band hl ht hr
      have h := per_sum hc hn hs
      rwa [Nat.cast_sub (by omega : r ≤ t - 1), Nat.cast_sub (by omega : 1 ≤ t),
        Nat.cast_one] at h

end MathlibExt.NumberTheory.PrimeClosure
