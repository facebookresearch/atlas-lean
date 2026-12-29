/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.PropagationStep
import Mathlib.Tactic

/-!
# Prime weights for a set closed under the three-input operation

Suppose `S` is closed under prime sums of three distinct members and `b` is reduced modulo
`W ≥ 3`. The first two inputs have class `b` and the third has the distinct class `W - b`.
Thus a prime outside `S` represented by three members in those classes must have equal first
inputs.
-/

open Finset

namespace MathlibExt.NumberTheory.PrimeClosure

/-- Every prime sum of three distinct members of `S` belongs to `S`. -/
@[expose] public def ClosedSums (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → (x + y + z).Prime → x + y + z ∈ S

/-- The scaled prime weight of indices whose corresponding prime is
absent from `S`. -/
@[expose] public noncomputable def missing (S : Finset ℕ) (c : ℝ) (W b n : ℕ) : ℝ :=
  if W * n + b ∈ S then 0 else c * primeWeight W b n

/-- The part of the scaled prime weight retained by `S`. -/
@[expose] public noncomputable def retained (S : Finset ℕ) (c : ℝ) (W b n : ℕ) : ℝ :=
  c * primeWeight W b n - missing S c W b n

variable {W b K N L : ℕ} {c d ε : ℝ} {S : Finset ℕ}

/-- A nonzero missing weight gives a prime outside the set. -/
public theorem missing_support {n : ℕ} (h : missing S c W b n ≠ 0) :
    (W * n + b).Prime ∧ W * n + b ∉ S := by
  constructor
  · by_contra hn
    simp [missing, primeWeight, hn] at h
  · exact fun hs => h (by simp [missing, hs])

/-- A nonzero retained weight gives a member of the set. -/
public theorem retained_support {n : ℕ} (h : retained S c W b n ≠ 0) : W * n + b ∈ S := by
  by_contra hn
  simp [retained, missing, hn] at h

/-- Missing weights are nonnegative and dominated by the original
scaled prime weights when `c ≥ 0`. -/
public theorem missing_bounds (hc : 0 ≤ c) (S : Finset ℕ) (W b n : ℕ) :
    0 ≤ missing S c W b n ∧ missing S c W b n ≤ c * primeWeight W b n := by
  have ht := mul_nonneg hc (primeWeight_nonneg W b n)
  unfold missing
  split <;> simp [ht]

private theorem distinct (hw : 3 ≤ W) (hb : Reduced W b) (x r : ℕ) :
    W * x + b ≠ W * r + (W - b) := by
  intro he
  have h : b ≡ W - b [MOD W] := by
    have h₁ : W * x + b ≡ b [MOD W] := Nat.modulus_mul_add_modEq_iff.mpr .rfl
    have h₂ : W * r + (W - b) ≡ W - b [MOD W] := Nat.modulus_mul_add_modEq_iff.mpr .rfl
    rw [he] at h₁
    exact h₁.symm.trans h₂
  have hb₀ := hb.1
  have hb₁ := hb.2.1
  have ht := (h.add_right b)
  rw [Nat.sub_add_cancel hb₁.le, ← two_mul] at ht
  have hd := Nat.modEq_zero_iff_dvd.mp (ht.trans Nat.modulus_modEq_zero)
  have := Nat.le_of_dvd (by decide : 0 < 2) (hb.2.2.symm.dvd_of_dvd_mul_right hd)
  omega

private theorem closed_rep (hs : ClosedSums S) (hw : 3 ≤ W) (hb : Reduced W b)
    {x y r t : ℕ} (hx : retained S c W b x ≠ 0) (hy : retained S c W b y ≠ 0)
    (hr : retained S c W (W - b) r ≠ 0) (ht : missing S c W b t ≠ 0)
    (he : x + y + r + 1 = t) : x = y := by
  have heq : W * x + b + (W * y + b) + (W * r + (W - b)) = W * t + b := by
    rw [← he]
    have := Nat.sub_add_cancel hb.2.1.le
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  obtain ⟨hp, hn⟩ := missing_support ht
  rw [← heq] at hp hn
  by_contra h
  exact hn (hs _ (retained_support hx) _ (retained_support hy) _ (retained_support hr)
    (fun hh => h (Nat.eq_of_mul_eq_mul_left (by omega : 0 < W) (Nat.add_right_cancel hh)))
    (distinct hw hb x r) (distinct hw hb y r) hp)

private theorem wbound {f : ℕ → ℝ} {I : Finset ℕ} (hf : ∀ x, 0 ≤ f x ∧
    f x ≤ c * primeWeight W b x) (x : ZMod N) :
    0 ≤ window I f x ∧ window I f x ≤ c * primeWeight W b x.val := by
  unfold window
  split
  · exact hf _
  exact ⟨le_rfl, (hf _).1.trans (hf _).2⟩

/-- Assume the propagation bounds at `K ≥ 1000`, modulus `W ≥ 3`, and
a reduced class `b`. At odd `N ≥ K` with `ε² N ≥ 2` and `10 L ≤ 23 N`,
let `d = c/1000`, `ε = d⁴ c²/50000000`, `c > 0`. For a set closed
under prime sums of distinct triples, a missing mass of at most `d N`
on the first window in class `b` and a retained mass of at least `d N`
on the third window in class `W - b` imply a missing mass of at most
`d N/20` on the output window in class `b`. -/
public theorem Bounds.closed_step [NeZero N] (H : Bounds W K c d ε) (hc : 0 < c)
    (hd : d = c / 1000) (he : ε = d ^ 4 * c ^ 2 / 50000000)
    (hk : 1000 ≤ K) (hn : K ≤ N) (hε : 2 ≤ ε ^ 2 * N) (hodd : N.Coprime 2)
    (hl : 10 * L ≤ 23 * N) (hw : 3 ≤ W) (hb : Reduced W b) (hs : ClosedSums S)
    (hv : ∑ n ∈ inputs N, missing S c W b n ≤ d * N)
    (hh : d * N ≤ ∑ n ∈ third N, retained S c W (W - b) n) :
    ∑ n ∈ output N L, missing S c W b n ≤ d * N / 20 := by
  have hb' : Reduced W (W - b) := ⟨Nat.sub_pos_of_lt hb.2.1,
    Nat.sub_lt (by omega) hb.1, (Nat.coprime_self_sub_left hb.2.1.le).mpr hb.2.2⟩
  have hi (n) (hn : n ∈ inputs N) : n < N := by have := (mem_Ico.mp hn).2; omega
  have hj (n) (hn : n ∈ third N) : n < N := by have := (mem_Ico.mp hn).2; omega
  have ho (n) (hn : n ∈ output N L) : n < 3 * N := by have := (mem_Ico.mp hn).2; omega
  rw [← sum_window hi] at hv
  rw [← sum_window hj] at hh
  rw [← sum_window ho]
  refine H.step hc hd he hk hn hε hodd hl hb hb' _ _ _
    (wbound (fun x => ⟨sub_nonneg.mpr (missing_bounds hc.le S W (W - b) x).2,
      sub_le_self _ (missing_bounds hc.le S W (W - b) x).1⟩))
    (wbound (missing_bounds hc.le S W b)) (fun _ h => (ite_ne_right_iff.mp h).1)
    (fun _ h => (ite_ne_right_iff.mp h).1) hh hv ?_ ?_
  · intro x
    unfold window
    split
    · exact missing_bounds hc.le S W b _
    simp
  intro x y r t hx hy hr ht heq
  have hu (z : ZMod N) :
      ((window (inputs N) (fun n => c * primeWeight W b n) : ZMod N → ℝ) -
        window (inputs N) (missing S c W b) : ZMod N → ℝ) z =
        window (inputs N) (retained S c W b) z := by
    simp only [Pi.sub_apply, window, retained]
    split <;> simp
  rw [hu] at hx hy
  exact ZMod.val_injective N (closed_rep hs hw hb (ite_ne_right_iff.mp hx).2
    (ite_ne_right_iff.mp hy).2 (ite_ne_right_iff.mp hr).2 (ite_ne_right_iff.mp ht).2 heq)

end MathlibExt.NumberTheory.PrimeClosure
