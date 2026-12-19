/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import CSLibExt.Computability.Complexity.ReadOnceBranchingProgram
public import MathlibExt.Analysis.Fourier.BooleanCube
public import CSLibExt.Complexity.BooleanFunctions.KKL.KKLfromHC
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Last resets in binary two-state read-once programs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, Definition 7.1, p. 214; §8.2.1, pp. 291–292. The source defines computational
indistinguishability and discusses read-once branching programs. The exact permutation-program
advantage and quantitative two-state reset analysis are local results, not a construction of a
space-bounded generator.
-/

@[expose] public section
open Finset

namespace TwoStateParityTests

variable {n : ℕ}
local notation "Word" n => Fin n → Bool
local notation "Prog" n => Fin n → Bool → Bool → Bool

/-- **Run a two-state program.** `T j b s` is the next state from `s` on bit `b` at layer `j`.
Start at `s`, read the input once in order, and accept in state true. A nonconstant final
Boolean observation amounts to keeping or negating the state; a constant test has zero gap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.2.1, p. 291, describes the read-once state-update model. Here the state space and input
alphabet both have exactly two elements. -/
def run : (n : ℕ) → (Prog n) → Bool → (Word n) → Bool
  | 0, _, s, _ => s
  | n + 1, T, s, x => T (Fin.last n) (x (Fin.last n)) (run n (fun j => T j.castSucc) s (Fin.init x))

/-- **Parity character.** A true mask bit selects that coordinate; the result is `(-1)` to the
parity of the selected input bits. The all-false mask gives the constant one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.2.1, p. 292, mentions permutation programs. This character is the signed statistic used for
the width-two analysis here. -/
def chi (M x : Word n) : ℝ := ∏ j, if M j && x j then (-1 : ℝ) else 1

/-- **State sign.** Encode false by +1 and true by −1, so changing the state negates its sign.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.2.1, p. 291. This sign convention is used here. -/
abbrev stateSign (b : Bool) : ℝ := StatMech.Probability.khc_sign b

/-- **Surviving signed factor.** For a unary state map `f`, return zero on reset maps and ±1
on permutations: +1 for identity and −1 for flip. Thus its product on a suffix vanishes on
any actual input which resets within that suffix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.2.1, pp. 291–292. The signed survival calculus is local. -/
def slope (f : Bool → Bool) : ℝ := if f false = f true then 0 else stateSign (f false)

/-- **Reset contribution.** If the two prior states coalesce, take the sign of the common
new state. Otherwise return zero. No conditional probability or division by survival is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.2.1, p. 291. This local reset factor is defined here. -/
def reset (f : Bool → Bool) : ℝ := if f false = f true then stateSign (f false) else 0

private theorem update (f : Bool → Bool) (s : Bool) :
    stateSign (f s) = slope f * stateSign s + reset f := by
  cases s <;> cases h : f false <;> cases k : f true <;>
    norm_num [slope, reset, stateSign, StatMech.Probability.khc_sign, h, k]

/-- **Last-reset expansion.** On a particular full input the no-reset term propagates the
initial sign; each candidate last reset supplies its signed state and multiplies by the signed
survival factors on the later coordinates. Exactly one contribution survives: a reset erases
all earlier contributions, and a permutation never supplies a reset term.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.2.1, pp. 291–292, describes general and permutation programs. This inputwise width-two
expansion is proved here. -/
theorem last_reset (T : Prog n) (s : Bool) (x : Word n) :
    (if run n T s x then (-1 : ℝ) else 1) = (if s then -1 else 1) * (∏ j, slope (T j (x j))) +
      ∑ i, ∏ j, (if j = i then reset (T j (x j)) else if i < j then slope (T j (x j)) else 1) := by
  change stateSign (run n T s x) = stateSign s * _ + _
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run, update, ih, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have ne (i : Fin n) : Fin.last n ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
    have nlt (i : Fin n) : ¬Fin.last n < i.castSucc := (Fin.castSucc_lt_last i).asymm
    simp only [Fin.prod_univ_castSucc, Fin.castSucc_inj, Fin.castSucc_lt_castSucc_iff,
      Fin.castSucc_ne_last, ne, Fin.castSucc_lt_last, nlt, ↓reduceIte, prod_const_one, one_mul,
      Fin.init]
    rw [← sum_mul]; ring

/-- **Two possible permutation transitions.** A bijection of the Boolean state set acts by
XOR with its value at false, hence is identity or flip.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.2.1, p. 292. The two-state specialization is elementary and local. -/
theorem permutation (f : Bool → Bool) (h : Function.Bijective f) (s : Bool) :
    f s = xor (f false) s := by
  have ne : f false ≠ f true := fun e => Bool.false_ne_true (h.1 e)
  cases s <;> cases hf : f false <;> cases ht : f true <;> simp_all

private theorem affine (f : Bool → Bool) (b : Bool) :
    stateSign (f b) = stateSign (f false) * (if xor (f false) (f true) && b then -1 else 1) := by
  cases b <;> cases hf : f false <;> cases ht : f true <;>
    norm_num [stateSign, StatMech.Probability.khc_sign, hf, ht]

/-- **Permutation programs are affine parities.** When every transition on a fixed input bit
is bijective on states, the final sign is a constant sign times a parity character. The mask
selects exactly the layers whose flip status differs on the two input bits. This does not
require either transition separately to depend on its input bit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.2.1, p. 292, mentions permutation branching programs. The exact width-two classification is
derived here. -/
theorem perm_parity (T : Prog n) (hp : ∀ j b, Function.Bijective (T j b)) (s : Bool) (x : Word n) :
    let M j := xor (T j false false) (T j true false)
    (if run n T s x then (-1 : ℝ) else 1) =
      ((if s then -1 else 1) * ∏ j, stateSign (T j false false)) * chi M x := by
  rw [last_reset]
  have f (j) (b) : T j b false ≠ T j b true := fun e => Bool.false_ne_true ((hp j b).1 e)
  simp only [reset, slope, ite_eq_right (f _ _)]
  have zero (i : Fin n) : (∏ j, if j = i then (0 : ℝ) else
      if i < j then stateSign (T j (x j) false) else 1) = 0 := prod_eq_zero (mem_univ i) (by simp)
  simp only [zero, sum_const_zero, add_zero]
  have g (j : Fin n) := affine (fun b => T j b false) (x j)
  simp only [g, prod_mul_distrib, chi]; ring

/-- **Signed expectation gap.** Supply the difference `d` of two input mass tables. Pairing
with a Boolean acceptance indicator gives the usual signed acceptance gap; taking absolute
value gives advantage. Equal total masses ensure that constants contribute zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 7.1, §7.1.1, p. 214, defines advantage with probabilities. This linear functional is
the finite signed-table notation used here. -/
abbrev gap (d f : (Word n) → ℝ) : ℝ := dotProduct d f

private theorem indicator (d : (Word n) → ℝ) (hd : ∑ x, d x = 0) (F : (Word n) → Bool) :
    gap d (fun x => if F x then 1 else 0) = -gap d (fun x => stateSign (F x)) / 2 := by
  have e (x) : (if F x then (1 : ℝ) else 0) = (1 - stateSign (F x)) / 2 := by
    cases F x <;> norm_num [stateSign, StatMech.Probability.khc_sign]
  simp only [gap, dotProduct, e, mul_div_assoc', ← sum_div, mul_sub, mul_one,
    sum_sub_distrib, hd, zero_sub]

private theorem fourier (f : Fin n → Bool → ℝ) (x : Word n) :
    let c j (b : Bool) := if b then (f j false - f j true) / 2 else (f j false + f j true) / 2
    (∏ j, f j (x j)) = ∑ M : Word n, (∏ j, c j (M j)) * chi M x := by
  intro c
  simp only [chi, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j b => c j b * (if b && x j then (-1 : ℝ) else 1))]
  apply prod_congr rfl; intro j _; cases x j <;> simp [c] <;> ring

private theorem box (d : (Word n) → ℝ) (ε : ℝ) (hb : ∀ M, |gap d (chi M)| ≤ ε)
    (f : Fin n → Bool → ℝ) (hf : ∀ j b, |f j b| ≤ 1) :
    |gap d (fun x => ∏ j, f j (x j))| ≤ ε := by
  let c j (b : Bool) := if b then (f j false - f j true) / 2 else (f j false + f j true) / 2
  have row (j) : ∑ b, |c j b| ≤ 1 := by
    have h := abs_le.mp (hf j false); have k := abs_le.mp (hf j true)
    rw [Fintype.sum_bool]; dsimp [c]
    rcases le_total 0 ((f j false - f j true)/2) with h₁ | h₁ <;>
      rcases le_total 0 ((f j false + f j true)/2) with h₂ | h₂ <;>
      simp only [abs_of_nonneg, abs_of_nonpos, *] <;> linarith
  have norm : (∑ M : Word n, |∏ j, c j (M j)|) ≤ 1 := by
    simp only [Finset.abs_prod]; rw [← Fintype.prod_sum (fun j b => |c j b|)]
    calc
      _ ≤ ∏ _ : Fin n, (1 : ℝ) := by gcongr with j; exact row j
      _ = _ := by simp
  have coeff := fourier f
  change |∑ x, d x * ∏ j, f j (x j)| ≤ ε
  simp_rw [coeff, mul_sum]; rw [sum_comm]
  calc
    _ ≤ ∑ M : Word n, |(∏ j, c j (M j)) * gap d (chi M)| := by
      refine (abs_sum_le_sum_abs ..).trans_eq ?_
      apply sum_congr rfl; intro M _; congr 1
      simp only [gap, dotProduct, mul_sum, c]; apply sum_congr rfl; intro x _; ring
    _ ≤ ∑ M : Word n, |∏ j, c j (M j)| * ε := sum_le_sum fun M _ => by
      rw [abs_mul]; gcongr; exact hb M
    _ ≤ ε := by
      rw [← sum_mul]; simpa using mul_le_mul_of_nonneg_right norm
        ((abs_nonneg _).trans (hb (fun _ => false)))

/-- **Acceptance advantage against uniform.** Subtract uniform atom mass from each input mass
`p x`, sum over accepting words, and take absolute value. The two distributions are compared
on exactly the same initial state and layer maps.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, Definition 7.1, p. 214, defines the absolute acceptance gap. Here the tests are the
two-state ordered programs of §8.2.1. -/
noncomputable def advantage (p : (Word n) → ℝ) (T : Prog n) (s : Bool) : ℝ :=
  |gap (fun x => p x - 1 / (2 : ℝ) ^ n) (fun x => if run n T s x then 1 else 0)|

private theorem center (p : (Word n) → ℝ) (hn : ∑ x, p x = 1) :
    (∑ x, (p x - 1 / (2 : ℝ) ^ n)) = 0 := by simp [sum_sub_distrib, hn]

private theorem center_chi (p : (Word n) → ℝ) (M : Word n) (hM : M ≠ fun _ => false) :
    gap (fun x => p x - 1 / (2 : ℝ) ^ n) (chi M) = gap p (chi M) := by
  have hm : ∃ j, M j = true := by
    by_contra! h; exact hM (funext fun j => Bool.eq_false_iff.mpr (h j))
  obtain ⟨j, hj⟩ := hm
  have e : ∑ x, chi M x = 0 := by
    refine (Fintype.prod_sum (fun j (b : Bool) => if M j && b then (-1 : ℝ) else 1)).symm.trans ?_
    exact prod_eq_zero (mem_univ j) (by simp [hj])
  simp only [gap, dotProduct, sub_mul, sum_sub_distrib, ← mul_sum, e, mul_zero, sub_zero]

private theorem sg (b : Bool) : |stateSign b| = 1 := by
  cases b <;> norm_num [stateSign, StatMech.Probability.khc_sign]

private theorem perm_gap (p : (Word n) → ℝ) (hn : ∑ x, p x = 1) (T : Prog n)
    (hp : ∀ j b, Function.Bijective (T j b)) (s : Bool) :
    let M j := xor (T j false false) (T j true false)
    advantage p T s = if M = (fun _ => false) then 0 else |gap p (chi M)| / 2 := by
  intro M
  let d (x : Word n) := p x - 1 / (2 : ℝ) ^ n
  have hd := center p hn
  rw [advantage, indicator _ hd, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  let C := stateSign s * ∏ j, stateSign (T j false false)
  have hc : |C| = 1 := by simp [C, abs_mul, Finset.abs_prod, sg]
  have eq : gap d (fun x => stateSign (run n T s x)) = C * gap d (chi M) := by
    simp only [gap, dotProduct, mul_sum]; apply sum_congr rfl; intro x _
    change d x * (if run n T s x then (-1 : ℝ) else 1) = _
    rw [perm_parity T hp]; change d x * (C * chi M x) = C * (d x * chi M x); ring
  change |gap d (fun x => stateSign (run n T s x))| / 2 = _
  rw [eq, abs_mul, hc, one_mul]; split_ifs with h
  · simp [h, chi, gap, dotProduct, d, hn]
  · rw [center_chi p M h]

/-- **Maximum advantage of permutation programs.**
On a normalized binary law of positive length, some nonempty parity mask maximizes the absolute
signed bias. One half of that maximum is exactly the greatest acceptance advantage of any
two-state permutation program. The factor two converts a ±1 expectation to a Boolean acceptance
probability. At length zero every test is constant; no nonempty mask exists there. Nonnegativity
of $p$ is not used by the proof; the statement holds for every real table of total mass one, and
it is kept because $p$ is a probability law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, p. 214, defines advantage; §8.2.1, p. 292, mentions restricted programs. The exact
extremal equivalence here is specific to two states. -/
theorem maximum (p : (Word n) → ℝ) (_pos : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1) (len : 0 < n) :
    ∃ M : Word n, M ≠ (fun _ => false) ∧ (∀ N : Word n, N ≠ (fun _ => false) →
      |gap p (chi N)| ≤ |gap p (chi M)|) ∧ IsGreatest {v | ∃ (T : Prog n) (s : Bool),
        (∀ j b, Function.Bijective (T j b)) ∧ advantage p T s = v} (|gap p (chi M)| / 2) := by
  classical
  let masks := univ.erase (fun _ : Fin n => false)
  have hm : masks.Nonempty := by
    refine ⟨fun _ => true, mem_erase.mpr ⟨fun h => ?_, mem_univ _⟩⟩
    exact Bool.false_ne_true (congrFun h ⟨0, len⟩).symm
  obtain ⟨M, hM, best⟩ := exists_max_image masks (fun M => |gap p (chi M)|) hm
  have ne := (mem_erase.mp hM).1
  refine ⟨M, ne, fun N h => best N (mem_erase.mpr ⟨h, mem_univ _⟩), ?_, ?_⟩
  · let T (j : Fin n) (b s : Bool) := xor (M j && b) s
    have hp (j : Fin n) (b : Bool) : Function.Bijective (T j b) := by
      cases h : M j && b <;>
        simp [T, h, Function.Bijective, Function.Injective, Function.Surjective]
    refine ⟨T, false, hp, ?_⟩
    simpa [T, ne] using perm_gap p hn T hp false
  · rintro _ ⟨T, s, hp, rfl⟩; rw [perm_gap p hn T hp]; split_ifs with h
    · positivity
    · exact div_le_div_of_nonneg_right (best _ (mem_erase.mpr ⟨h, mem_univ _⟩)) (by norm_num)

/-- **Linear small-bias bound for all width-two programs.**
Suppose `ε ≥ 0` and the absolute signed bias of every nonempty input parity is at most `ε`. The
acceptance gap is at most `(n+1)ε/2` even with arbitrary resets. Each of the at most `n+1` terms in the
last-reset expansion is a product of unary functions taking values in `[-1,1]`. Its Fourier
coefficients have absolute sum at most one; no independence of the bits of the tested law is
required. Nonnegativity of $p$ is not used by the proof; the statement holds for every real table
of total mass one, and it is kept because $p$ is a probability law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.2.1, pp. 291–292, describes restricted read-once tests. This finite width-two error transfer
is proved here; it does not construct a generator for wider programs. -/
theorem small_bias (p : (Word n) → ℝ) (_pos : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1)
    (ε : ℝ) (he : 0 ≤ ε) (hb : ∀ M : Word n, M ≠ (fun _ => false) → |gap p (chi M)| ≤ ε)
    (T : Prog n) (s : Bool) : advantage p T s ≤ (n + 1) * ε / 2 := by
  let d (x : Word n) := p x - 1 / (2 : ℝ) ^ n
  have hd := center p hn
  have mask (M : Word n) : |gap d (chi M)| ≤ ε := by
    by_cases h : M = fun _ => false
    · simpa [h, chi, gap, dotProduct, d, hn] using he
    · change |gap (fun x => p x - 1 / (2 : ℝ) ^ n) (chi M)| ≤ ε
      rw [center_chi _ _ h]; exact hb _ h
  let f j (b : Bool) := slope (T j b)
  let g (i j : Fin n) (b : Bool) := if j = i then reset (T j b) else if i < j then f j b else 1
  have fs j b : |f j b| ≤ 1 := by simp [f, slope]; split_ifs <;> simp [sg]
  have gs i j b : |g i j b| ≤ 1 := by simp only [g, reset]; split_ifs <;> simp [fs, sg]
  let B (a : Fin n → Bool → ℝ) := gap d (fun x => ∏ j, a j (x j))
  have eq : gap d (fun x => stateSign (run n T s x)) = stateSign s * B f + ∑ i, B (g i) := by
    simp only [gap, dotProduct, B, mul_sum]
    rw [sum_comm (f := fun i x => d x * ∏ j, g i j (x j))]
    rw [← sum_add_distrib]; apply sum_congr rfl; intro x _
    change d x * (if run n T s x then (-1 : ℝ) else 1) = _
    rw [last_reset, mul_add, mul_sum]; dsimp [f, g, stateSign, StatMech.Probability.khc_sign]; ring
  rw [advantage, indicator _ hd, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change |gap d (fun x => stateSign (run n T s x))| / 2 ≤ _
  rw [eq]; apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ |stateSign s * B f| + ∑ i, |B (g i)| := (abs_add_le ..).trans
      (add_le_add le_rfl (abs_sum_le_sum_abs ..))
    _ ≤ ε + ∑ _ : Fin n, ε := by
      rw [abs_mul, sg, one_mul]
      exact add_le_add (box d ε mask f fs) (sum_le_sum fun i _ => box d ε mask (g i) (gs i))
    _ = _ := by simp; ring

/-- **A specified last reset erases the past.** If on the actual word the two possible states
merge at `q` and never merge later, the final sign is the sign written at `q` times the product
of later flip signs. Neither the initial state nor the earlier input bits enter this expression.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.2.1, p. 291. This last-reset rule is local to the two-state model. -/
theorem suffix (T : Prog n) (s : Bool) (x : Word n) (q : Fin n)
    (hq : T q (x q) false = T q (x q) true) (hl : ∀ j, q < j → T j (x j) false ≠ T j (x j) true) :
    stateSign (run n T s x) = stateSign (T q (x q) false) *
      ∏ j, (if q < j then stateSign (T j (x j) false) else 1) := by
  change (if run n T s x then (-1 : ℝ) else 1) = _
  rw [last_reset, prod_eq_zero (mem_univ q) (by simp [slope, hq]), mul_zero, zero_add,
    sum_eq_single q _ (by simp)]
  · have e : (∏ j, if j = q then stateSign (T j (x j) false) else 1) =
        stateSign (T q (x q) false) := by simp
    rw [← e, ← prod_mul_distrib]
    apply prod_congr rfl; intro j _
    rcases lt_trichotomy j q with l | rfl | l
    · simp [l.ne, l.asymm]
    · simp [reset, hq]
    · simp [l.ne', l, slope, hl j l]
  · intro i _ h
    rcases lt_or_gt_of_ne h with l | l
    · exact prod_eq_zero (mem_univ q) (by simp [l.ne', l, slope, hq])
    · exact prod_eq_zero (mem_univ i) (by simp [reset, hl i l])

/-! ### Bridges to the shared branching-program, advantage and Fourier APIs -/

open Cslib.Complexity.Classes (ReadOnceBranchingProgram)
open Cslib.Probability.PMF (uniformOfFintype)

/-- **The parity character is a Fourier character of the complemented input.** For masks and
inputs in `Fin n → Bool`, `chi M x` equals `BooleanCube.cubeChi n S x'`, where `S` is the set of
coordinates `j` with `M j` true and `x'` is `x` with every bit negated. The negation accounts for
the opposite sign conventions: `chi` gives a true bit the sign $-1$, while `BooleanCube.cubeVal`
gives true the sign $1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.2.1, p. 292, mentions permutation programs. This identification of conventions is local. -/
theorem chi_eq_cubeChi (M x : Word n) :
    chi M x = BooleanCube.cubeChi n (univ.filter fun j => M j = true) (fun j => !x j) := by
  rw [chi, BooleanCube.cubeChi, prod_filter]
  apply prod_congr rfl; intro j _
  cases M j <;> cases x j <;> rfl

private def trace (T : Prog n) (s : Bool) (x : Word n) : Fin (n + 1) → Bool :=
  Fin.induction s (fun i st => T i (x i) st)

private theorem trace_castSucc (T : Fin (n + 1) → Bool → Bool → Bool) (s : Bool)
    (x : Fin (n + 1) → Bool)
    (i : Fin (n + 1)) :
    trace T s x i.castSucc = trace (fun j => T j.castSucc) s (Fin.init x) i := by
  induction i using Fin.induction with
  | zero => simp [trace]
  | succ i ih =>
    rw [← Fin.succ_castSucc]; simp only [trace, Fin.induction_succ] at ih ⊢; rw [ih]; rfl

private theorem run_eq_trace (T : Prog n) (s : Bool) (x : Word n) :
    run n T s x = trace T s x (Fin.last n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, ih, ← trace_castSucc, ← Fin.succ_last]; simp only [trace, Fin.induction_succ]

private def enc {m : ℕ} (v : Fin m) : Bool := decide (v.val ≠ 0)

private def dec {m : ℕ} (h : 0 < m) (b : Bool) : Fin m :=
  if b then ⟨m - 1, by omega⟩ else ⟨0, h⟩

private theorem dec_enc {m : ℕ} (hm : m ≤ 2) (h : 0 < m) (v : Fin m) : dec h (enc v) = v := by
  ext; unfold dec enc; by_cases hv : v.val = 0
  · simp [hv]
  · simp [hv]; omega

private theorem enc_dec (b : Bool) : enc (dec two_pos b) = b := by
  cases b <;> rfl

/-- **Every program of width at most two runs as a two-state recurrence.** For every read-once
branching program `P` of length `n` and width at most two
(`Cslib.Complexity.Classes.ReadOnceBranchingProgram 2 n`; singleton layers are allowed), there
are transitions `T`, an initial state `s` and a final map `g : Bool → Bool` with
`P.eval y = g (run n T s y)` for every input `y`. Such a `g` is constant, the identity or
negation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.2.1, p. 291, describes the read-once model. This width-two encoding is local. -/
theorem eval_eq_run (P : ReadOnceBranchingProgram 2 n) :
    ∃ (T : Prog n) (s : Bool) (g : Bool → Bool), ∀ y, P.eval y = g (run n T s y) := by
  have pos : ∀ i, 0 < P.layerSize i := by
    intro i; induction i using Fin.induction with
    | zero => exact Fin.pos P.start
    | succ i ih => exact Fin.pos (P.next i ⟨0, ih⟩ false)
  let T : Prog n := fun i b st => enc (P.next i (dec (pos _) st) b)
  refine ⟨T, enc P.start, fun b => P.accepts (dec (pos _) b), fun y => ?_⟩
  rw [run_eq_trace]
  refine P.eval_eq_accepts_of_trace y (fun i => dec (pos i) (trace T (enc P.start) y i)) ?_ ?_
  · simp only [trace, Fin.induction_zero]; exact dec_enc (P.width_le 0) _ _
  · intro i; simp only [trace, Fin.induction_succ]; exact dec_enc (P.width_le _) _ _

private def toProgram (T : Prog n) (s : Bool) : ReadOnceBranchingProgram 2 n where
  layerSize _ := 2
  width_le _ := le_rfl
  start := dec two_pos s
  next i v b := dec two_pos (T i b (enc v))
  accepts v := enc v

/-- **Every two-state recurrence is a program of width two.** For transitions `T` and an initial
state `s`, there is a read-once branching program `P` of length `n` and width two with
`P.eval y = run n T s y` for every input `y`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§8.2.1, p. 291, describes the read-once model. This width-two encoding is local. -/
theorem run_eq_eval (T : Prog n) (s : Bool) :
    ∃ P : ReadOnceBranchingProgram 2 n, ∀ y, P.eval y = run n T s y := by
  refine ⟨toProgram T s, fun y => ?_⟩
  rw [run_eq_trace]
  have h := (toProgram T s).eval_eq_accepts_of_trace y
    (fun i => dec two_pos (trace T s y i)) (by simp [trace, toProgram])
    (fun i => by simp only [trace, Fin.induction_succ, toProgram, enc_dec])
  rw [h]; exact enc_dec _

private theorem winProb_map (μ : PMF (Word n)) (F : (Word n) → Bool) :
    Cslib.Crypto.Framework.winProb (μ.map F) = ∑ x, (μ x).toReal * (if F x then 1 else 0) := by
  rw [Cslib.Crypto.Framework.winProb, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [μ.apply_ne_top])]
  apply sum_congr rfl; intro x _; by_cases h : F x <;> simp [h]

private theorem uniform_toReal (x : Word n) :
    (uniformOfFintype (Word n) x).toReal = 1 / (2 : ℝ) ^ n := by
  rw [Cslib.Probability.PMF.uniformOfFintype_apply]; simp

/-- **The acceptance gap is the framework advantage.** For a probability law `μ` on
`Fin n → Bool` and a test `F : (Fin n → Bool) → Bool`, the absolute `gap` of the acceptance
indicator of `F` against `μ` minus the uniform atom mass $1/2^n$ equals
`Cslib.Crypto.Framework.advantage` of the push-forwards of `μ` and of the uniform law along
`F`. In particular `advantage (fun x => (μ x).toReal) T s` is the framework advantage of the
test `run n T s`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, Definition 7.1, p. 214, defines advantage with probabilities. This identification of
notations is local. -/
theorem gap_eq_advantage (μ : PMF (Word n)) (F : (Word n) → Bool) :
    |gap (fun x => (μ x).toReal - 1 / (2 : ℝ) ^ n) (fun x => if F x then 1 else 0)| =
      Cslib.Crypto.Framework.advantage (μ.map F) ((uniformOfFintype (Word n)).map F) := by
  rw [Cslib.Crypto.Framework.advantage, winProb_map, winProb_map]
  congr 1; simp only [gap, dotProduct, sub_mul, sum_sub_distrib, uniform_toReal]

private theorem pmf_sum (μ : PMF (Word n)) : ∑ x, (μ x).toReal = 1 := by
  have h := μ.tsum_coe; rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun x _ => μ.apply_ne_top x), h]; rfl

/-- **Linear small-bias bound for programs of width at most two.** Let `μ` be a probability law
on `Fin n → Bool` and `ε ≥ 0`, and suppose that for every nonempty parity mask `M` the absolute
signed bias `|gap (fun x => (μ x).toReal) (chi M)|` is at most `ε`. Then for every read-once
branching program `P` of length `n` and width at most two, the framework advantage
`Cslib.Crypto.Framework.advantage` between `P.eval` applied to `μ` and to the uniform law is at
most `(n+1)ε/2`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, Definition 7.1, p. 214, and §8.2.1, pp. 291–292, describe advantage and read-once tests.
This width-two bound is proved here; it does not construct a generator. -/
theorem small_bias_eval (μ : PMF (Word n)) (ε : ℝ) (he : 0 ≤ ε)
    (hb : ∀ M : Word n, M ≠ (fun _ => false) → |gap (fun x => (μ x).toReal) (chi M)| ≤ ε)
    (P : ReadOnceBranchingProgram 2 n) :
    Cslib.Crypto.Framework.advantage (μ.map P.eval) ((uniformOfFintype (Word n)).map P.eval) ≤
      (n + 1) * ε / 2 := by
  obtain ⟨T, s, g, hg⟩ := eval_eq_run P
  let d (x : Word n) := (μ x).toReal - 1 / (2 : ℝ) ^ n
  have hd : ∑ x, d x = 0 := center _ (pmf_sum μ)
  have base := small_bias (fun x => (μ x).toReal) (fun _ => ENNReal.toReal_nonneg) (pmf_sum μ)
    ε he hb T s
  rw [advantage] at base
  rw [← gap_eq_advantage]
  simp only [hg]
  change |gap d (fun x => if g (run n T s x) then 1 else 0)| ≤ _
  have bound : 0 ≤ (n + 1) * ε / 2 := by positivity
  cases h0 : g false <;> cases h1 : g true
  · have e (b : Bool) : g b = false := by cases b <;> assumption
    simp only [e, Bool.false_eq_true, ↓reduceIte, gap, dotProduct, mul_zero,
      sum_const_zero, abs_zero]
    exact bound
  · have e (b : Bool) : g b = b := by cases b <;> assumption
    simpa only [e] using base
  · have e (b : Bool) : (if g b then (1 : ℝ) else 0) = 1 - (if b then 1 else 0) := by
      cases b <;> simp [h0, h1]
    simp only [e, gap, dotProduct, mul_sub, mul_one, sum_sub_distrib, hd, zero_sub, abs_neg]
    exact base
  · have e (b : Bool) : g b = true := by cases b <;> assumption
    simp only [e, ↓reduceIte, gap, dotProduct, mul_one, hd, abs_zero]
    exact bound

end TwoStateParityTests
