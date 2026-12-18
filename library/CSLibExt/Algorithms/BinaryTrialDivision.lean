/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Nat.BitEncodingLaws
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Ring

/-!
# Exact cost of exhaustive trial division on a binary word

Read each candidate remainder one bit at a time: doubling a reduced remainder and adding a
bit needs at most one subtraction to reduce it again. The second output of the decider counts
these digit updates, including the successful pass. We do not charge arbitrary-precision
arithmetic as if it were a single bit operation.
-/

@[expose] public section

namespace Cslib.Algorithms.TrialDivision

private def reduce (a r : ℕ) (b : Bool) :=
  let z := 2*r + b.toNat
  if a ≤ z then z-a else z

private def scan (a : ℕ) : List Bool → ℕ → ℕ × ℕ
  | [], r => (r,0)
  | b::w, r => let ans := scan a w (reduce a r b); (ans.1, ans.2+1)

private theorem reduce_eq {a r : ℕ} (hr : r < a) (b : Bool) :
    reduce a r b = (2*r+b.toNat)%a := by
  have h : b.toNat ≤ 1 := by cases b <;> decide
  dsimp only [reduce]; split_ifs with ge
  · rw [Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt (by omega)]
  · exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem scan_ok {a : ℕ} (w : List Bool) (r : ℕ) (hr : r < a) :
    scan a w r = ((r * 2^w.length + Nat.ofBitsBE w) % a, w.length) := by
  induction w generalizing r with
  | nil => simp [scan,show Nat.ofBitsBE [] = 0 from rfl, Nat.mod_eq_of_lt hr]
  | cons b w ih =>
    have pos : 0 < a := by omega
    simp only [scan,reduce_eq hr,ih _ (Nat.mod_lt _ pos),List.length_cons,Nat.ofBitsBE_cons]
    congr 1
    have e : r * 2^(w.length+1) + (b.toNat * 2^w.length + Nat.ofBitsBE w) =
        (2*r+b.toNat)*2^w.length + Nat.ofBitsBE w := by ring
    rw [e]; simp [Nat.add_mod, Nat.mul_mod]

private def seek (w : List Bool) : ℕ → ℕ → Option ℕ × ℕ
  | 0, _ => (none,0)
  | fuel+1, a =>
    let pass := scan a w 0
    if pass.1 = 0 then (some a, pass.2) else
      let next := seek w fuel (a+1); (next.1, pass.2 + next.2)

/-- **Trial division with counted binary remainder scans.**
For a big-endian bit word $w$ of value $x$, try the integers $2,3,\ldots,x-1$ in order until a
divisor is found. Return that divisor, or no witness, together with the number of digit updates.
Each attempted divisor uses a fresh pass over $w$, including any leading zeros. The empty word
represents zero; the range of candidates is empty for $x\le2$.

Source: Maheshwari–Smid, *Introduction to Theory of Computation*, 29 August 2024, §6.3.2,
Figure 6.3, p. 209, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The book's algorithm returns a verdict; the witness and the binary scan counter are defined here. -/
@[no_expose] def trial (w : List Bool) : Option ℕ × ℕ := seek w (Nat.ofBitsBE w - 2) 2

private theorem miss (w : List Bool) (k a : ℕ) (ha : 0 < a)
    (no : ∀ j, a ≤ j → j < a + k → ¬j ∣ Nat.ofBitsBE w) :
    seek w k a = (none, k*w.length) := by
  induction k generalizing a with
  | zero => simp [seek]
  | succ k ih =>
    have nz := no a le_rfl (by omega)
    have next := ih (a+1) (by omega) (fun j lo hi => no j (by omega) (by omega))
    have hn : Nat.ofBitsBE w % a ≠ 0 := fun h => nz (Nat.dvd_of_mod_eq_zero h)
    simp [seek,scan_ok w 0 ha,hn,next,Nat.succ_mul,Nat.add_comm]

private theorem hit (w : List Bool) (k a m : ℕ) (ha : 0 < a) (lo : a ≤ m) (hi : m < a + k)
    (dv : m ∣ Nat.ofBitsBE w) (no : ∀ j, a ≤ j → j < m → ¬j ∣ Nat.ofBitsBE w) :
    seek w k a = (some m, (m+1-a)*w.length) := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    obtain rfl | lt := lo.eq_or_lt
    · simp [seek,scan_ok w 0 ha,Nat.mod_eq_zero_of_dvd dv]
    · have nz : Nat.ofBitsBE w % a ≠ 0 := fun h => no a le_rfl lt (Nat.dvd_of_mod_eq_zero h)
      have rest := ih (a+1) (by omega) (by omega) (by omega) (fun j l h => no j (by omega) h)
      simp only [seek,scan_ok w 0 ha,Nat.zero_mul,Nat.zero_add,ite_eq_right nz,rest,Prod.mk.injEq,
        true_and]
      rw [show m+1-a = (m+1-(a+1))+1 by omega, Nat.succ_mul, Nat.add_comm]

/-- **First divisor and exact digit cost on every input.**
Write $x$ for the unsigned value of a bit word of length $n$, with no canonical-encoding
requirement. If $x\ge2$ is composite with least prime divisor $p$, the result is $p$ after
$(p-1)n$ digit updates. Otherwise it is no witness after $\max(x-2,0)n$ updates. In particular
a witness exists precisely for the nonprimes at least two.

Source: Maheshwari–Smid, 29 August 2024, §6.3.2, Figure 6.3 and the analysis on p. 209,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source gives $x-2$
iterations for primes $x>2$; the exact first-divisor and padded-word digit costs are proved here. -/
theorem trial_exact (w : List Bool) :
    let x := Nat.ofBitsBE w
    trial w = if 2 ≤ x ∧ ¬ x.Prime then (some x.minFac, (x.minFac - 1) * w.length)
      else (none, (x - 2) * w.length) := by
  dsimp only; set x := Nat.ofBitsBE w
  split_ifs with h
  · have hp := Nat.minFac_prime (show x ≠ 1 by omega)
    have lo := hp.two_le
    have lt : x.minFac < x := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun eq => h.2 (eq ▸ hp))
    have res := hit w (x-2) 2 x.minFac (by decide) lo (by omega) (Nat.minFac_dvd x)
      (fun j l less dv => less.not_ge (Nat.minFac_le_of_dvd l dv))
    simpa [trial,show x.minFac+1-2 = x.minFac-1 by omega] using res
  · apply miss _ _ _ (by decide); intro j hl hj
    by_cases hx : 2 ≤ x
    · exact Nat.prime_def_lt'.mp (by tauto : x.Prime) |>.2 j hl (by omega)
    · omega

/-- **Exponential worst-case digit cost at every binary width.**
For every $k\ge1$ there is a prime with a shortest big-endian encoding of length $k+1$ on
which exhaustive trial division returns no witness and uses at least $(2^k-2)(k+1)$ digit
updates. Natural differences are truncated at zero. This counts the displayed algorithm's
scans, not an intrinsic lower bound for deciding primality.

Source: Maheshwari–Smid, 29 August 2024, §6.3.2, Figure 6.3, p. 209,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The book gives a
per-prime iteration bound; existence at every width uses Bertrand's postulate here. -/
theorem hard_each_width (k : ℕ) (hk : 1 ≤ k) : ∃ w : List Bool,
    w.length = k + 1 ∧ (Nat.ofBitsBE w).size = k + 1 ∧ (Nat.ofBitsBE w).Prime ∧
    (trial w).1 = none ∧ (2 ^ k - 2) * (k + 1) ≤ (trial w).2 := by
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^k) (by positivity)
  have more : 1 < 2^k := Nat.one_lt_pow (by omega) (by decide)
  have lt : p < 2^(k+1) := by
    rw [pow_succ]; by_contra! ge
    have eq : p = 2 * 2^k := by omega
    exact (Nat.prime_def_lt'.mp hp).2 2 (by omega) (by omega) (eq ▸ dvd_mul_right ..)
  have sz : p.size = k+1 := by
    apply le_antisymm (Nat.size_le.mpr lt); by_contra! bad
    have := Nat.size_le.mp (show p.size ≤ k by omega); omega
  have tv := trial_exact (Nat.toBitsBE (k+1) p)
  simp only [Nat.ofBitsBE_toBitsBE_of_lt lt,Nat.length_toBitsBE,hp,not_true_eq_false,
    and_false,ite_false] at tv
  refine ⟨_,Nat.length_toBitsBE (k+1) p,by rwa [Nat.ofBitsBE_toBitsBE_of_lt lt],
    by rwa [Nat.ofBitsBE_toBitsBE_of_lt lt],by rw [tv],?_⟩
  rw [tv]; exact Nat.mul_le_mul_right _ (by omega)

end Cslib.Algorithms.TrialDivision
