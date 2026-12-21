/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.PumpingLemma

/-!
# Counting ones in finite bitstrings

**Divisibility of the number of ones by a fixed modulus is regular; a minimum rational
proportion of ones strictly between zero and one is not regular.** Here `false` is zero and `true`
is one.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The modular-weight characterization and
the nonregularity of proper proportional thresholds are proved here.
-/

@[expose] public section

namespace Cslib.Language

open RegularExpression
open scoped Computability

/-- **Expression for a multiple of $m$ ones.** The expression $((0^*1)^m)^*0^*$ uses $m$-fold
concatenation of the block $0^*1$. Here $0$ and $1$ are literal bits.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).

Source: A. Maheshwari and M. Smid, *Introduction to Theory of Computation*, 29 August 2024,
Definition 2.7.2, p. 55, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The authors give the language semantics of concatenation and star over a nonempty alphabet. The
expression grouping ones in blocks of $m$ is defined here. -/
def onesMultipleRegex (m : ℕ) : RegularExpression Bool :=
  (((char false).star * char true) ^ m).star * (char false).star

private theorem mem_zeroStar_iff (w : List Bool) :
    w ∈ (char false).star.matches' ↔ true ∉ w := by
  constructor
  · rintro ⟨blocks, rfl, hblocks⟩ h
    obtain ⟨u, hu, ht⟩ := List.mem_flatten.mp h
    have he : u = [false] := hblocks u hu
    simp [he] at ht
  · intro h
    have he : w = List.replicate w.length false := List.eq_replicate_of_mem fun b hb ↦ by
      cases b <;> simp_all
    refine ⟨List.replicate w.length [false], by simpa using he, ?_⟩
    intro u hu
    exact List.eq_of_mem_replicate hu

private theorem mem_exactOnes_iff (n : ℕ) (w : List Bool) :
    w ∈ ((char false).star.matches' * (char true).matches') ^ n * (char false).star.matches' ↔
      w.count true = n := by
  induction n generalizing w with
  | zero => rw [pow_zero, one_mul, mem_zeroStar_iff, List.count_eq_zero]
  | succ n ih =>
    rw [pow_succ', mul_assoc, mul_assoc, Language.mem_mul]
    constructor
    · rintro ⟨u, hu, _, ⟨v, hv, t, ht, rfl⟩, rfl⟩
      have hv' : v = [true] := hv
      simp [hv', List.count_eq_zero_of_not_mem ((mem_zeroStar_iff u).mp hu), (ih t).mp ht]
    · intro hw
      have hm : true ∈ w := List.count_pos_iff.mp (by omega)
      obtain ⟨u, t, rfl, hu⟩ := List.eq_append_cons_of_mem hm
      refine ⟨u, (mem_zeroStar_iff u).mpr hu, _, ⟨[true], rfl, t, (ih t).mpr ?_, rfl⟩, rfl⟩
      simpa [List.count_eq_zero_of_not_mem hu] using hw

/-- **Modular Hamming weight.** A word matches $((0^*1)^m)^*0^*$ exactly when $m$ divides its
number of ones. At $m=0$ only words of zeros match. The empty word matches for every $m$.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The equivalence with divisibility of
Hamming weight, including $m=0$, is proved here. -/
theorem mem_onesMultipleRegex_iff (m : ℕ) (w : List Bool) :
    w ∈ (onesMultipleRegex m).matches' ↔ m ∣ w.count true := by
  rw [onesMultipleRegex, matches'_mul, matches'_star, matches'_pow, matches'_mul,
    Language.kstar_eq_iSup_pow, Language.iSup_mul, Language.mem_iSup]
  simp_rw [← pow_mul]
  exact exists_congr fun k ↦ mem_exactOnes_iff (m * k) w

/-- **Divisibility by four.** The expression $((0^*1)^4)^*0^*$ matches exactly the finite
bitstrings whose number of ones is divisible by four, including the empty word.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The characterization for four ones per
group is proved here. -/
theorem mem_fourOnesRegex_iff (w : List Bool) :
    w ∈ ((((char false).star * char true) ^ 4).star * (char false).star).matches' ↔
      4 ∣ w.count true :=
  mem_onesMultipleRegex_iff 4 w

/-- **Nonregularity of a proportional threshold.** For $0<a<q$, the words $w$ with
$a|w|\le q\,\#_1(w)$ do not form a regular language. Here $\#_1(w)$ counts ones.
The inequality includes the empty word and does not round the threshold.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The nonregularity assertion for every
rational threshold strictly between zero and one is proved here. -/
theorem not_isRegular_onesDensity {a q : ℕ} (ha : 0 < a) (haq : a < q) :
    ¬Language.IsRegular {w : List Bool | a * w.length ≤ q * w.count true} := by
  apply not_isRegular_of_fixed_pump
  intro p
  let zeros := List.replicate ((q - a) * p) false
  let w := zeros ++ List.replicate (a * p) true
  have hz : p ≤ zeros.length := by
    simpa [zeros] using Nat.le_mul_of_pos_left p (show 0 < q - a by omega)
  have hlen : w.length = q * p := by
    simp [w, zeros, ← Nat.add_mul, Nat.sub_add_cancel haq.le]
  have hones : w.count true = a * p := by simp [w, zeros, List.count_replicate]
  have hboundary : a * w.length = q * w.count true := by rw [hlen, hones, Nat.mul_left_comm]
  refine ⟨w, hboundary.le, ?_, 2, ?_⟩
  · exact hz.trans (by simp [w])
  intro x y z hsplit hprefix hy
  have hxy : (x ++ y).length ≤ zeros.length := by simpa using hprefix.trans hz
  have ht := congrArg (List.take (x ++ y).length) hsplit
  rw [List.take_left] at ht
  have hzero : y.count true = 0 := by
    change (zeros ++ List.replicate (a * p) true).take (x ++ y).length = x ++ y at ht
    rw [List.take_append_of_le_length hxy] at ht
    have hcount := congrArg (List.count true) ht
    simp [zeros, List.count_replicate] at hcount
    omega
  have hylen : 0 < y.length := List.length_pos_iff.mpr hy
  have hlong : w.length < (pump x y z 2).length := by
    simp [hsplit, pump, List.replicate_succ]
    omega
  have hsame : (pump x y z 2).count true = w.count true := by
    simp [hsplit, pump, List.replicate_succ, hzero]
  change ¬a * (pump x y z 2).length ≤ q * (pump x y z 2).count true
  rw [hsame, ← hboundary]
  exact (Nat.mul_lt_mul_of_pos_left hlong ha).not_ge

/-- **A quarter-density threshold is not regular.** The language of finite bitstrings with at least
one quarter as many ones as bits is not regular. Equality qualifies, in particular for the empty
word.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The quarter-density nonregularity
assertion, with equality included, is proved here. -/
theorem not_isRegular_quarterOnes :
    ¬Language.IsRegular {w : List Bool | w.length ≤ 4 * w.count true} := by
  simpa using not_isRegular_onesDensity (a := 1) (q := 4) (by decide) (by decide)

end Cslib.Language
