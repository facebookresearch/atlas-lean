/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.OfFn
import MathlibExt.Probability.Concentration.BoundedDifferences
import Mathlib.Tactic

/-!
# Randomized certification of a supplied generator table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.10(1), pp. 274–275. The problem asks for membership of a generator-certification
promise problem in prBPP. The finite test model, sample counts and accounting proved here are not
a complexity-class inclusion without an implementation assumption.
-/

@[expose] public section
open Finset
open scoped BigOperators

namespace GeneratorTableCertification

variable {d m N : ℕ} {J C : Type}
local notation "Word" m => Fin m → Bool
local notation "Row" d "," m "," C => Fin (2 ^ d) × (Fin m → Bool) × C

/-- **All binary descriptions through a length bound.** Include the empty program and every
bit string of length at most `L`, not just those of length exactly `L`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.10(1), pp. 274–275, bounds program length. This list is an enumeration used here;
the meaning of a code is supplied by an evaluator. -/
def descriptions : ℕ → List (List Bool)
  | 0 => [[]]
  | L + 1 => [] :: ((descriptions L).map (false :: ·) ++ (descriptions L).map (true :: ·))

/-- **Coverage and count of program descriptions.** The enumeration at bound `L` contains a
string exactly when its length is at most `L`; its list length is $2^{L+1}-1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.10(1), pp. 274–275. These are finite counts for the explicit enumeration, not a
complexity result from the exercise. -/
theorem descriptions_spec (L : ℕ) : (∀ w, w ∈ descriptions L ↔ w.length ≤ L) ∧
    (descriptions L).length + 1 = 2 ^ (L + 1) := by
  induction L with
  | zero => simp [descriptions]
  | succ L ih =>
    constructor
    · rintro (_ | ⟨b, w⟩)
      · simp [descriptions]
      · cases b <;> simp [descriptions, ih.1]
    · simp only [descriptions, List.length_cons, List.length_append, List.length_map,
        pow_succ _ (_ + 1)]
      omega

/-- **Shared table lookup batch.** Each row supplies a uniform seed index, an independent
uniform reference word and private test coins. Replace the index by its actual table entry
once before testing descriptions. One private string is reused for the two calls in a row;
the generated word, reference word and coins have independent marginal sources.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.10(1), pp. 274–275, gives a proposed generator truth table. This batch layout and
sharing are choices of the verifier here. -/
def prepare (G : Vector (Word m) (2 ^ d)) (w : Fin N → Row d,m,C) :
    Vector ((Word m) × (Word m) × C) N := .ofFn fun i => (G[(w i).1], (w i).2)

/-- **Signed observation.** On a generated and a reference test result, subtract the reference
acceptance indicator from the generated one. This integer can be negative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.10(1), p. 275, uses an absolute difference of probabilities. The paired signed
count below is used to estimate it. -/
def diff (v : Bool × Bool) : ℤ := (if v.1 then 1 else 0) - (if v.2 then 1 else 0)

/-- **Verifier transcript.** For every listed description and every one of `N` prepared rows,
record its two Boolean answers, on generated and reference words, with the row's private coins.
No independence across descriptions or between these two answers is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.10(1), pp. 274–275. This finite shared-sample certification procedure is supplied
here, not a printed algorithm. -/
def transcript (P : List J) (T : J → (Word m) → C → Bool) (v : Vector ((Word m) × (Word m) × C) N) :
    List (J × Vector (Bool × Bool) N) := P.map fun j => (j, .ofFn fun i =>
      let (g, u, c) := v[i]
      (T j g c, T j u c))

/-- **Check every empirical gap.** Accept exactly if each transcript row of `N` answer pairs
has absolute signed count at most `N` times a rational cutoff `q`. Equality is accepted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.10(1), p. 275, asks for a promise verifier. This rational threshold rule defines
the verdict here. -/
def verdict (q : ℚ) (log : List (J × Vector (Bool × Bool) N)) : Bool :=
  log.all fun p => decide (|(∑ i : Fin N, (diff p.2[i] : ℚ))| ≤ N * q)

/-- **Table verifier and its evaluation count.** Apply all supplied programs to the table batch
and return the rational-threshold verdict. The charge counts both recorded test results on
every row, not the running time of a program evaluation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.10(1), p. 275, asks for promise-BPP membership. Here test calls are charged
explicitly and no universal interpreter time is claimed. -/
def audit (G : Vector (Word m) (2 ^ d)) (P : List J) (T : J → (Word m) → C → Bool)
    (q : ℚ) (w : Fin N → Row d,m,C) : Bool × ℕ :=
  let log := transcript P T (prepare G w)
  (verdict q log, (log.map fun p => 2 * p.2.toArray.size).sum)

private def obs (G : Vector (Word m) (2 ^ d)) (T : J → (Word m) → C → Bool)
    (j : J) (w : Row d,m,C) : ℤ := diff (T j G[w.1] w.2.2, T j w.2.1 w.2.2)

private theorem audit_spec (G : Vector (Word m) (2 ^ d)) (P : List J) (T : J → (Word m) → C → Bool)
    (q : ℚ) (w : Fin N → Row d,m,C) :
    ((audit G P T q w).1 = true ↔ ∀ j ∈ P, |∑ i, (obs G T j (w i) : ℝ)| ≤ N * (q : ℝ)) ∧
      (audit G P T q w).2 = P.length * (2 * N) := by
  constructor
  · simp only [audit, verdict, transcript, List.all_map, List.all_eq_true, Function.comp_apply,
      decide_eq_true_eq, prepare, obs]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    norm_cast
  · simp [audit, transcript, List.map_map, Function.comp_def]

/-- **A rejecting batch has a witness.** For any proposed table, program list, finite batch and
rational cutoff, rejection is equivalent to a listed program whose observed absolute difference
exceeds the cutoff times the batch size. This is an empirical witness, not a certificate that
the program has large true gap on every batch.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.10(1), p. 275, defines the no promise by a violating program. Here a rejecting
transcript instead identifies an observed threshold crossing. -/
theorem rejection_iff (G : Vector (Word m) (2 ^ d)) (P : List J) (T : J → (Word m) → C → Bool)
    (q : ℚ) (w : Fin N → Row d,m,C) : (audit G P T q w).1 = false ↔ ∃ j ∈ P,
    N * (q : ℝ) < |∑ i, (diff (T j G[(w i).1] (w i).2.2, T j (w i).2.1 (w i).2.2) : ℝ)| := by
  rw [← Bool.not_eq_true, (audit_spec G P T q w).1]; push Not; rfl

/-- **Actual test gap.** For the table `G` and a probabilistic test `t`, average acceptance
first over uniform seed indices and private coins. Subtract acceptance averaged over a uniform
`m`-bit word and the same private coin law. Security bounds its absolute value, not an average
across tests.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.10(1), pp. 274–275, defines this bounded-description test advantage. Here
generators are explicit finite vectors. -/
noncomputable def gap [Fintype C] (G : Vector (Word m) (2 ^ d)) (t : (Word m) → C → Bool) : ℝ :=
  (𝔼 s : Fin (2 ^ d), 𝔼 c, if t G[s] c then (1 : ℝ) else 0) -
    𝔼 u : Word m, 𝔼 c, if t u c then (1 : ℝ) else 0

private theorem mean_obs [Fintype C] (G : Vector (Word m) (2 ^ d))
    (T : J → (Word m) → C → Bool) (j : J) : (𝔼 w, (obs G T j w : ℝ)) = gap G (T j) := by
  simp only [obs, diff, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, gap,
    ← univ_product_univ, expect_product, expect_sub_distrib]
  congr 1
  · apply expect_congr rfl
    intro s _
    exact Fintype.expect_const (ι := Fin m → Bool) (𝔼 c : C, if T j G[s] c then (1 : ℝ) else 0)
  · exact Fintype.expect_const (ι := Fin (2 ^ d))
      (𝔼 u : Fin m → Bool, 𝔼 c : C, if T j u c then (1 : ℝ) else 0)

private theorem marginal {X : Type} [Fintype X] [Nonempty X] (i : Fin N) (F : X → ℝ) :
    (𝔼 w : Fin N → X, F (w i)) = 𝔼 x, F x := by
  let E := Equiv.piSplitAt i fun _ => X
  rw [Fintype.expect_equiv E (fun w => F (w i)) (fun p => F p.1) (fun _ => rfl),
    ← univ_product_univ, expect_product]
  simp

private theorem concentrate {X : Type} [Fintype X] [Nonempty X] (F : X → ℝ)
    (hf : ∀ x y, |F x - F y| ≤ 2) (hN : 0 < N) {η : ℝ} (hη : 0 < η) :
    (#{w : Fin N → X | N * η ≤ |(∑ i, F (w i)) - N * (𝔼 x, F x)|} : ℝ) ≤
      Fintype.card (Fin N → X) * (2 * Real.exp (-N * η ^ 2 / 2)) := by
  let mass : ℝ := 1 / Fintype.card X
  let S (w : Fin N → X) := ∑ i, F (w i)
  have hp : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have pn : (0 : ℝ) < N := by exact_mod_cast hN
  have hn : ∑ _x : X, mass = 1 := by simp [mass, hp.ne']
  have he : ∑ w : Fin N → X, (∏ _i : Fin N, mass) * S w = N * (𝔼 x, F x) := calc
    _ = 𝔼 w, S w := by simp [mass, expect, NNRat.smul_def, ← mul_sum]
    _ = ∑ i : Fin N, 𝔼 w : Fin N → X, F (w i) := expect_sum_comm ..
    _ = _ := by simp [marginal]
  have hd (i : Fin N) (w v : Fin N → X) (h : ∀ j, j ≠ i → w j = v j) : |S w - S v| ≤ 2 := by
    have hsub : S w - S v = F (w i) - F (v i) := by
      simp only [S, ← sum_sub_distrib]
      exact sum_eq_single i (fun j _ hj => by simp [h j hj]) (by simp)
    rw [hsub]; exact hf _ _
  have hb := mcdiarmid_product_two_sided_general (α := fun _ : Fin N => X)
    (fun _ _ => mass) (fun _ _ => by positivity) (fun _ => hn) S (fun _ => 2)
    (fun _ => by norm_num) _ (mul_pos pn hη) hd
  rw [he] at hb
  have hx : -2 * ((N : ℝ) * η) ^ 2 / ((N : ℝ) * 2 ^ 2) = -N * η ^ 2 / 2 := by field_simp
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  rw [hx] at hb
  let B := #{w : Fin N → X | N * η ≤ |S w - N * (𝔼 x, F x)|}
  have ht : (B : ℝ) / (Fintype.card X : ℝ) ^ N ≤ 2 * Real.exp (-N * η ^ 2 / 2) := by
    simpa [B, mass, div_eq_mul_inv] using hb
  have := (div_le_iff₀ (pow_pos hp N)).mp ht
  simpa [B, S, mul_comm] using this

/-- **Finite promise certification.** Test every description in `P`, allowing repeats, at
rational midpoint `q` using `N>0` shared independent rows. For a yes instance every true
absolute gap is at most `q-η`; for a no instance at least one listed test has absolute gap
strictly over `q+η`, with `η>0`. The probability of the wrong verdict is at most
$2|P|\exp(-N\eta^2/2)$ and each batch records exactly $2N|P|$ test evaluations. No guarantee
is made between the two promises or about independence of errors across tests.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.10(1), pp. 274–275, asks for a randomized promise verifier. The finite error
bound, paired draws and transcript cost are established here. -/
theorem certify [Fintype C] [Nonempty C] (G : Vector (Word m) (2 ^ d)) (P : List J)
    (T : J → (Word m) → C → Bool) (q : ℚ) (η : ℝ) (hη : 0 < η) (hN : 0 < N) (yes : Bool)
    (h : if yes then ∀ j ∈ P, |gap G (T j)| ≤ q - η else ∃ j ∈ P, q + η < |gap G (T j)|) :
    let Ω := Fin N → Row d,m,C
    (#{w : Ω | (audit G P T q w).1 ≠ yes} : ℝ) / Fintype.card Ω ≤
        2 * P.length * Real.exp (-N * η ^ 2 / 2) ∧
      ∀ w : Ω, (audit G P T q w).2 = P.length * (2 * N) := by
  classical
  dsimp only
  refine ⟨?_, fun w => (audit_spec G P T q w).2⟩
  let Ω := Fin N → Row d,m,C
  let S (j : J) (w : Ω) := ∑ i, (obs G T j (w i) : ℝ)
  let B (j : J) := univ.filter fun w : Ω => N * η ≤ |S j w - N * gap G (T j)|
  let U := univ.biUnion fun i : Fin P.length => B P[i]
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  have cover : univ.filter (fun w : Ω => (audit G P T q w).1 ≠ yes) ⊆ U := by
    intro w hw
    by_contra hu
    have good (j : J) (hj : j ∈ P) : |(|S j w| - N * |gap G (T j)|)| < N * η := by
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hj
      have hn : w ∉ B P[i] := fun hmem => hu (mem_biUnion.mpr ⟨i, mem_univ _, hmem⟩)
      have hd : |S P[i] w - N * gap G (T P[i])| < N * η := by simpa [B] using hn
      exact lt_of_le_of_lt (by simpa [abs_mul, abs_of_nonneg pos.le] using
        abs_abs_sub_abs_le_abs_sub (S P[i] w) (N * gap G (T P[i]))) hd
    have wrong := (mem_filter.mp hw).2
    cases yes
    · obtain ⟨j, hj, hh⟩ := h
      have ha := (audit_spec G P T q w).1.mp (by simpa using wrong) j hj
      have he := (abs_lt.mp (good j hj)).1
      have := mul_lt_mul_of_pos_left hh pos
      dsimp [S] at he; linarith
    · apply wrong
      apply (audit_spec G P T q w).1.mpr
      intro j hj
      have he := (abs_lt.mp (good j hj)).2
      have := mul_le_mul_of_nonneg_left (h j hj) pos.le
      dsimp [S] at he; linarith
  have per (j : J) : ((B j).card : ℝ) ≤ Fintype.card Ω * (2 * Real.exp (-N * η ^ 2 / 2)) := by
    have hd (x y : Row d,m,C) : |(obs G T j x : ℝ) - obs G T j y| ≤ 2 := by
      simp only [obs, diff, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
      split_ifs <;> norm_num
    simpa only [B, S, mean_obs] using concentrate (fun x => (obs G T j x : ℝ)) hd hN hη
  have cnt := (card_le_card cover).trans
    (card_biUnion_le : U.card ≤ ∑ i : Fin P.length, (B P[i]).card)
  have hr : (#{w : Ω | (audit G P T q w).1 ≠ yes} : ℝ) ≤
      ∑ i : Fin P.length, ((B P[i]).card : ℝ) := by exact_mod_cast cnt
  have mass : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ mass).2
  refine hr.trans ((sum_le_sum fun i _ => per P[i]).trans_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Log-length descriptions at the exercise thresholds.** Let the supplied table map `d` bits
to `m>0` bits. Enumerate every program of length at most $L=\lfloor\log_2 m\rfloor$ with a
supplied total evaluator on words and uniform private coins. A yes table has absolute gap at most
`1/m` for all these programs; a no table has a witness with gap strictly greater than `2/m`.
With $N=8m^2(L+4)$ uniform shared rows and cutoff $3/(2m)$, at least two thirds of batches
yield the promised verdict. Each batch needs `N` prepared table entries and at most `4mN`
recorded evaluator calls. This is not a bound on the cost of an arbitrary supplied evaluator.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.10(1), pp. 274–275, asks for promise-BPP membership for time-`m` tests at these
thresholds. The concrete sample and invocation budgets are proved here. -/
theorem log_budget [Fintype C] [Nonempty C] (hm : 0 < m) (G : Vector (Word m) (2 ^ d))
    (T : List Bool → (Word m) → C → Bool) (yes : Bool) :
    let L := Nat.log2 m
    let N := 8 * m ^ 2 * (L + 4)
    let q : ℚ := 3 / (2 * m)
    let Ω := Fin N → Row d,m,C
    (if yes then ∀ j : List Bool, j.length ≤ L → |gap G (T j)| ≤ 1 / m
      else ∃ j : List Bool, j.length ≤ L ∧ 2 / m < |gap G (T j)|) →
    2 * Fintype.card Ω ≤ 3 * #{w : Ω | (audit G (descriptions L) T q w).1 = yes} ∧
      ∀ w : Ω, (audit G (descriptions L) T q w).2 ≤ 4 * m * N := by
  intro L N q Ω h
  let P := descriptions L
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  let η : ℝ := 1 / (2 * m)
  have hη : 0 < η := by dsimp [η]; positivity
  have cut₁ : (q : ℝ) - η = 1 / m := by dsimp [q, η]; push_cast; field_simp; ring
  have cut₂ : (q : ℝ) + η = 2 / m := by dsimp [q, η]; push_cast; field_simp; ring
  have promise : if yes then ∀ j ∈ P, |gap G (T j)| ≤ q - η
      else ∃ j ∈ P, q + η < |gap G (T j)| := by
    simpa only [P, (descriptions_spec L).1, cut₁, cut₂] using h
  have hN : 0 < N := by dsimp [N]; positivity
  obtain ⟨bad, cost⟩ := certify G P T q η hη hN yes promise
  have hlen := (descriptions_spec L).2
  change P.length + 1 = _ at hlen
  have expEq : -(N : ℝ) * η ^ 2 / 2 = -(L + 4 : ℕ) := by dsimp [N, η]; push_cast; field_simp; ring
  rw [expEq, Real.exp_neg, ← div_eq_mul_inv] at bad
  have hpow : (2 : ℝ) ^ (L + 4) ≤ Real.exp (L + 4 : ℕ) := by
    rw [← mul_one ((L + 4 : ℕ) : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  have hb : 2 * (P.length : ℝ) / Real.exp (L + 4 : ℕ) ≤ 1 / 3 := by
    apply (div_le_iff₀ (Real.exp_pos _)).2
    have hc : (P.length : ℝ) + 1 = 2 ^ (L + 1) := by exact_mod_cast hlen
    rw [show L + 4 = L + 1 + 3 by omega, pow_add, ← hc] at hpow
    linarith
  have err := (div_le_iff₀ (by exact_mod_cast (Fintype.card_pos (α := Ω)) :
    (0 : ℝ) < Fintype.card Ω)).mp (bad.trans hb)
  have he : 3 * #{w : Ω | (audit G P T q w).1 ≠ yes} ≤ Fintype.card Ω := by
    exact_mod_cast (by linarith : 3 * (#{w : Ω | (audit G P T q w).1 ≠ yes} : ℝ) ≤ Fintype.card Ω)
  constructor
  · have hu := card_filter_add_card_filter_not (s := (univ : Finset Ω))
      (fun w => (audit G P T q w).1 = yes)
    rw [card_univ] at hu
    change 2 * Fintype.card Ω ≤ 3 * #{w : Ω | (audit G P T q w).1 = yes}
    change 3 * #{w : Ω | ¬(audit G P T q w).1 = yes} ≤ Fintype.card Ω at he
    omega
  · intro w
    rw [cost w]
    have hc : 2 ^ L ≤ m := Nat.log2_self_le hm.ne'
    rw [pow_succ] at hlen
    nlinarith [Nat.mul_le_mul_right (2 * N) (show P.length ≤ 2 * m by omega)]

end GeneratorTableCertification
