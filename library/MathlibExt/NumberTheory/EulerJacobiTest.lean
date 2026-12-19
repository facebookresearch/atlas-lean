/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.GroupTheory.Index
import Mathlib.Tactic
import MathlibExt.NumberTheory.SolovayStrassenBound

/-!
# The Euler–Jacobi primality test

The trial is stated on natural-number bases, nonunits included. The half-unit bound at an odd
composite is read off from `MathlibExt.NumberTheory.solovay_strassen_bound`.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, joint author draft,
8 January 2007, §7.2.1, printed p. 118, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This proves the finite one-sided test and its half-unit bound, not its bit complexity.
-/

public section

namespace NumberTheory.EulerJacobi

open Finset

/-- **One Euler–Jacobi trial at a specified base.**
For an odd modulus $n>1$ and a base $a$, reject if $a$ is not coprime to $n$. Otherwise compare
$a^{\lfloor n/2\rfloor}$ modulo $n$ with the Jacobi symbol of $a$ at $n$. Returning true means
that the trial did not find compositeness; the exponent equals $(n-1)/2$ for the intended inputs.

Source: Arora and Barak, 8 January 2007 draft, §7.2.1, p. 118,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The base convention for random trials is
$1\le a<n$; the deterministic test below can also be evaluated at other natural representatives. -/
@[expose] def accepts (n a : ℕ) : Bool := decide (a.Coprime n ∧
  (a : ZMod n) ^ (n / 2) = (jacobiSym (a : ℤ) n : ZMod n))

/-- **Every nonzero base passes at an odd prime.**
For a prime $p$ and $0<a<p$, the trial accepts. At an odd prime this is perfect completeness
for the Euler–Jacobi test; the same formula also accepts the sole base at two.

Source: Arora and Barak, 8 January 2007 draft, §7.2.1, p. 118,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The displayed prime congruence is Euler's
criterion; the prime-two case is included by the chosen floor exponent. -/
theorem accepts_prime {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hlt : a < p) : accepts p a := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply decide_eq_true
  refine ⟨(hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hlt)).symm, ?_⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]; exact_mod_cast (legendreSym.eq_pow p (a : ℤ)).symm

/-- **At most half the units pass the Euler–Jacobi test at an odd composite.**
Let $n>1$ be odd and composite. Twice the number of invertible residue classes passing the
trial is at most the number of units. Thus a uniform unit detects compositeness with probability
at least one half.

Source: Arora and Barak, 8 January 2007 draft, §7.2.1, p. 118,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the source's half-unit bound. In
this library it is a corollary of `MathlibExt.NumberTheory.solovay_strassen_bound`, which states
it for the subgroup `MathlibExt.NumberTheory.eulerJacobiSubgroup`. -/
theorem twice_passing_le {n : ℕ} [NeZero n] (hn : 1 < n) (odd : Odd n) (hnp : ¬n.Prime) :
    2 * (univ.filter (fun u : (ZMod n)ˣ ↦ accepts n (u : ZMod n).val)).card ≤
      Fintype.card (ZMod n)ˣ := by
  classical
  let G := MathlibExt.NumberTheory.eulerJacobiSubgroup n
  let S := univ.filter (fun u : (ZMod n)ˣ ↦ accepts n (u : ZMod n).val)
  have half : n / 2 = (n - 1) / 2 := by obtain ⟨k, hk⟩ := odd; omega
  have mem (u : (ZMod n)ˣ) : u ∈ S ↔ u ∈ G := by
    rw [MathlibExt.NumberTheory.mem_eulerJacobiSubgroup]
    simp only [S, mem_filter, mem_univ, true_and, accepts, decide_eq_true_eq,
      ZMod.natCast_zmod_val, half]
    exact and_iff_right (ZMod.val_coe_unit_coprime u)
  let e : ↥S ≃ G := Equiv.subtypeEquivRight mem
  have hcard : S.card = Nat.card G := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_congr e
  change 2 * S.card ≤ _
  rw [hcard, ZMod.card_units_eq_totient]
  exact (MathlibExt.NumberTheory.solovay_strassen_bound hn odd).2 hnp

/-- **Independent uniform bases miss an odd composite with probability at most two to minus k.**
For odd composite $n>1$, draw $k$ bases uniformly and independently from the full interval
$1,\ldots,n-1$, not just from the units. The number of ordered sequences on which every base
passes, multiplied by $2^k$, is at most $(n-1)^k$.

Source: Arora and Barak, 8 January 2007 draft, §7.2.1, p. 118,
<https://theory.cs.princeton.edu/complexity/book.pdf>, for the one-trial bound, sampling from the
full interval and the remark that repetition amplifies detection. The $k$-trial bound, a count of
sequences in $\{1,\ldots,n-1\}^k$ including nonunits, is derived here. -/
theorem repeated_bound {n : ℕ} (hn : 1 < n) (odd : Odd n) (hnp : ¬n.Prime) (k : ℕ) :
    let passing := (Ico 1 n).filter (fun a ↦ accepts n a)
    2 ^ k * Fintype.card (Fin k → ↥passing) ≤ (n - 1) ^ k := by
  let _ : NeZero n := ⟨by omega⟩
  intro passing
  let units := univ.filter (fun u : (ZMod n)ˣ ↦ accepts n (u : ZMod n).val)
  let u (a : ↥passing) := ZMod.unitOfCoprime a.val (of_decide_eq_true (mem_filter.mp a.prop).2).1
  have val (a : ↥passing) : ((u a : (ZMod n)ˣ) : ZMod n).val = a.val := by
    rw [show ((u a : (ZMod n)ˣ) : ZMod n) = a.val from rfl,
      ZMod.val_natCast_of_lt (mem_Ico.mp (mem_filter.mp a.prop).1).2]
  let pack (a : ↥passing) : ↥units := ⟨u a, mem_filter.mpr ⟨mem_univ _, by
    rw [val]; exact (mem_filter.mp a.prop).2⟩⟩
  have inj : Function.Injective pack := by
    intro a b h; apply Subtype.ext
    simpa only [pack, val] using congrArg (fun z : ↥units ↦ (z.val : ZMod n).val) h
  have bound : passing.card ≤ units.card := by simpa using Fintype.card_le_of_injective pack inj
  have half : 2 * units.card ≤ n.totient := by
    rw [← ZMod.card_units_eq_totient]; exact twice_passing_le hn odd hnp
  have htot := Nat.totient_lt n hn
  simpa [Fintype.card_pi_const, mul_pow] using Nat.pow_le_pow_left
    (show 2 * passing.card ≤ n - 1 by omega) k

end NumberTheory.EulerJacobi
