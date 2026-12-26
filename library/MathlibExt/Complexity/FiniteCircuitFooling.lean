/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.HoeffdingPi
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A random finite table fools bounded Boolean circuits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1, Proposition 7.8, pp. 218–219; The book gives nonexplicit logarithmic-seed fooling for
size-m circuits; here the gate model, finite failure probability and dyadic budget are explicit.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Complexity.FiniteCircuitFooling

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal

private abbrev Bits (k : ℕ) := Fin k → Bool

/-- **Acceptance fraction.** For a test $T$ and a nonempty finite sample space, the uniform
acceptance probability is the number of accepting samples divided by the total number.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1, Proposition 7.8, pp. 218–219; The proof compares a Boolean test on generator and uniform
samples; here acceptance is defined by a normalized finite count. -/
noncomputable def acceptance {A : Type*} [Fintype A] (T : A → Bool) : ℝ :=
  (#{x | T x = true} : ℕ) / (Fintype.card A : ℝ)

private noncomputable def wordLaw (m : ℕ) := Measure.uniformOfFinset (univ : Finset (Bits m))

private instance (m : ℕ) : IsProbabilityMeasure (wordLaw m) := ⟨by
  classical
  suffices (2 : ℝ≥0∞)^m / 2^m = 1 by simpa [wordLaw, Measure.uniformOfFinset_apply] using this
  exact ENNReal.div_self (by positivity) (by finiteness)⟩

/-- **Uniform random binary-seed table.** For $d$ seed bits and $m$ output bits, take the
product law of independent uniform $m$-bit words indexed by all $2^d$ seeds. Repeated output
words are allowed: uniformity here is on tables, not on injective generators.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1, Proposition 7.8, pp. 218–219; The proof samples a random function; here its law is a
product of uniform words indexed by all binary seeds, allowing repetitions. -/
noncomputable def tableLaw (m d : ℕ) : Measure ((Fin d → Bool) → Fin m → Bool) :=
  Measure.pi fun _ : Fin d → Bool ↦ Measure.uniformOfFinset (univ : Finset (Fin m → Bool))

private instance (m d : ℕ) : IsProbabilityMeasure (tableLaw m d) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Bits d ↦ wordLaw m))

/-- **Every table has the same probability.** Prescribing every entry of a table with $2^d$
seeds and $m$ bits per entry has probability $2^{-m2^d}$ under the sampling law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1, Proposition 7.8, pp. 218–219; The proof uses a uniform random function; here the mass of
each complete table is computed as $2^{-m2^d}$. -/
theorem table_atom (m d : ℕ) (G : (Fin d → Bool) → Fin m → Bool) :
    tableLaw m d {G} = ((2 : ℝ≥0∞)^(m*2^d))⁻¹ := by
  change (Measure.pi fun _ : Bits d ↦ wordLaw m) {G} = _
  rw [Measure.pi_singleton]; simp [wordLaw, Bits, pow_mul, ENNReal.inv_pow]

private lemma single_tail (m d : ℕ) (T : Bits m → Bool) {ε : ℝ} (he : 0 < ε) :
    (tableLaw m d).real {G | ε < |acceptance (T ∘ G) - acceptance T|} ≤
      2 * exp (-2 * (2 : ℝ) ^ d * ε ^ 2) := by
  classical
  let Z (x : Bits m) : ℝ := if T x then 1 else 0
  have hZ : Measurable Z := measurable_of_finite _
  have hmean : ∫ x, Z x ∂wordLaw m = acceptance T := by
    have hz : Z = ({x | T x = true} : Set (Bits m)).indicator (1 : Bits m → ℝ) := by
      ext x; cases h : T x <;> simp [Z, Set.indicator, h]
    rw [hz, integral_indicator_one (Set.toFinite _).measurableSet]
    simp [measureReal_def, wordLaw, Measure.uniformOfFinset_apply, acceptance, ENNReal.toReal_div]
  let N : ℝ := (2:ℝ)^d
  have hn : 0 < N := by dsimp [N]; positivity
  have hcard : (Fintype.card (Bits d) : ℝ) = N := by simp [N, Bits]
  have hz (x : Bits m) : Z x ∈ Set.Icc (0:ℝ) 1 := by cases h : T x <;> simp [Z, h]
  have H := measure_pi_le_abs_sum_sub_integral_le (μ := wordLaw m) hZ hz (univ : Finset (Bits d))
    (mul_nonneg hn.le he.le)
  have hc (G : Bits d → Bits m) : ∑ x, (Z (G x) - ∫ y, Z y ∂wordLaw m) =
      N * (acceptance (T ∘ G) - acceptance T) := by
    rw [hmean, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard]
    have hsum : ∑ x, Z (G x) = (#{x | T (G x) = true} : ℝ) := by simp [Z]
    have ha : acceptance (T ∘ G) = (#{x | T (G x) = true} : ℝ)/N := by
      rw [acceptance, hcard]; rfl
    rw [hsum, ha, mul_sub]; field_simp
  have hsub : {G | ε < |acceptance (T ∘ G) - acceptance T|} ⊆
      {G : Bits d → Bits m | N*ε ≤ |∑ x, (Z (G x) - ∫ y, Z y ∂wordLaw m)|} := by
    intro G h; rw [Set.mem_ofPred_eq, hc, abs_mul, abs_of_pos hn]
    exact mul_le_mul_of_nonneg_left h.le hn.le
  have heq : -2 * (N*ε)^2 / (N * (1-(0:ℝ))^2) = -2*N*ε^2 := by field_simp; ring
  simp only [card_univ, hcard, heq] at H
  have hh := (measure_mono (μ := tableLaw m d) hsub).trans H
  exact (ENNReal.toReal_mono (by finiteness) hh).trans_eq (by
    simp [ENNReal.toReal_mul, N, Real.exp_nonneg])

/-- **Simultaneous failure bound for a finite test class.** For a uniform table on $2^d$ seeds,
any finite indexed class of Boolean tests on $m$-bit strings, and $\varepsilon>0$, the chance
that at least one test has absolute acceptance gap strictly larger than $\varepsilon$ is at most
$2|C|\exp(-2\cdot 2^d\varepsilon^2)$. No independence between different tests is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1, Proposition 7.8, pp. 218–219; The proof union-bounds circuit distinguishers; here the
two-sided bound is $2|C|\exp(-2\cdot2^d\varepsilon^2)$ for any finite test class. -/
theorem class_failure {C : Type*} [Fintype C] (m d : ℕ) (T : C → (Fin m → Bool) → Bool)
    {ε : ℝ} (he : 0 < ε) :
    (tableLaw m d).real {G | ∃ c, ε < |acceptance (T c ∘ G) - acceptance (T c)|} ≤
      2 * Fintype.card C * exp (-2 * (2 : ℝ) ^ d * ε ^ 2) := by
  let A c := {G : Bits d → Bits m | ε < |acceptance (T c ∘ G) - acceptance (T c)|}
  change (tableLaw m d).real _ ≤ _
  rw [show {G | ∃ c, ε < |acceptance (T c ∘ G) - acceptance (T c)|} = ⋃ c, A c by ext; simp [A]]
  calc
    _ ≤ ∑ c, (tableLaw m d).real (A c) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _c : C, 2 * exp (-2 * (2 : ℝ) ^ d * ε ^ 2) := sum_le_sum fun c _ ↦ single_tail
      m d (T c) he
    _ = _ := by simp; ring

/-- **Existence for any specified finite family.** For positive error $\varepsilon$, a single
table agrees with uniform to within $\varepsilon$ for every test in $C$ whenever
$2|C|\exp(-2\cdot2^d\varepsilon^2)<1$. The same table works simultaneously for all tests.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1, Proposition 7.8, pp. 218–219; The proof requires total failure probability below one; here
the criterion uses the actual finite class size and an explicit exponential tail. -/
theorem exists_for_class {C : Type*} [Fintype C] (m d : ℕ) (T : C → (Fin m → Bool) → Bool)
    {ε : ℝ} (he : 0 < ε) (hsmall : 2 * Fintype.card C * exp (-2 * (2 : ℝ) ^ d * ε ^ 2) < 1) :
    ∃ G : (Fin d → Bool) → Fin m → Bool, ∀ c, |acceptance (T c ∘ G) - acceptance (T c)| ≤ ε := by
  have H := (class_failure m d T he).trans_lt hsmall
  by_contra! h
  have hu : {G : Bits d → Bits m | ∃ c, ε < |acceptance (T c ∘ G) - acceptance (T c)|} = Set.univ :=
    Set.eq_univ_of_forall h
  rw [hu] at H; simp [measureReal_def] at H

/-- **One two-input gate.** With $m$ primary inputs and $i$ earlier gate outputs, each gate
specifies a four-entry Boolean truth table and two ordered wire indices below $m+i$. Both
indices may coincide and different gates may reuse a wire.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1, Proposition 7.8, pp. 218–219; The proof counts size-m circuits asymptotically; the
four-bit gate table and ordered, reusable predecessor wires are the model chosen here. -/
abbrev Gate (m i : ℕ) := (Bool × Bool → Bool) × Fin (m+i) × Fin (m+i)

/-- **Size-bounded circuit description.** On $m$ primary inputs choose a gate count $s\le m$,
one two-input instruction for each of its $s$ topologically ordered gates, and one of the
$m+s$ available wires as the output. The class counts descriptions even if they agree on all
inputs. All unary and constant gates are included as truth tables ignoring arguments when a
wire is available.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1, Proposition 7.8, pp. 218–219; The source bounds the number of nonuniform tests; here
descriptions include a topologically ordered gate sequence and a selected output wire. -/
abbrev Description (m : ℕ) := Σ s : Fin (m+1), ((i : Fin s.val) → Gate m i.val) × Fin (m+s.val)

/-- **Wire values after a gate prefix.** For a Boolean input of length $m$ and $s$ ordered
gates, the first $m$ wires hold the input and each new wire holds its gate table evaluated on
two predecessors. The output can designate any wire, including an input wire.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1, Proposition 7.8, pp. 218–219; The source uses circuit tests; here a prefix evaluator
records every input and previously computed gate value for reuse. -/
def wires (m : ℕ) (x : Fin m → Bool) :
    (s : ℕ) → ((i : Fin s) → Gate m i.val) → Fin (m+s) → Bool
  | 0, _ => x
  | s+1, g =>
    let w := wires m x s (fun i ↦ g i.castSucc)
    let gate := g (Fin.last s)
    Fin.snoc w (gate.1 (w gate.2.1, w gate.2.2))

/-- **Evaluation of a circuit description.** Evaluate each Boolean gate on the two indicated
earlier wires, append its value, and read the designated output. Gate values are shared rather
than duplicated as formula subtrees.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1, Proposition 7.8, pp. 218–219; The proposition concerns acceptance by circuits; here
evaluation reads the designated wire of the completed circuit description. -/
def evaluate (m : ℕ) (c : Description m) (x : Fin m → Bool) : Bool :=
  wires m x c.1.val c.2.1 c.2.2

/-- **Counting the bounded fan-in tests.** For $m$ Boolean inputs and at most $m$ gates, the
number of descriptions is the sum over sizes $s$ of $(m+s)\prod_{i<s}16(m+i)^2$: a choice of
output wire, gate table and two predecessors per gate. In particular it is at most
$2^{8(m+1)^2}$. This coarse envelope suffices for logarithmic seed length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1, Proposition 7.8, pp. 218–219; The proof needs at most $2^{\mathrm{poly}(m)}$ tests; here
the description count is computed for the chosen basis and bounded by $2^{8(m+1)^2}$. -/
theorem descriptions (m : ℕ) : Fintype.card (Description m) =
    ∑ s : Fin (m+1), (∏ i : Fin s.val, 16*(m+i.val)^2) * (m+s.val) ∧
    Fintype.card (Description m) ≤ 2^(8*(m+1)^2) := by
  have he : Fintype.card (Description m) =
      ∑ s : Fin (m+1), (∏ i : Fin s.val, 16*(m+i.val)^2) * (m+s.val) := by
    simp [Description, Fintype.card_sigma, Gate, Fintype.card_pi, pow_two]
  refine ⟨he, ?_⟩; rw [he]
  let a := m+1
  have hm : m < 2^m := Nat.lt_pow_self (by decide : 1 < 2)
  have hma : m+1 ≤ 2^a := by dsimp [a]; rw [pow_succ]; omega
  have hw (j : ℕ) (hj : j ≤ m) : m+j ≤ 2^a := by dsimp [a]; rw [pow_succ]; omega
  have hline j (hj : j ≤ m) : 16*(m+j)^2 ≤ 2^(4+2*a) := calc
    _ ≤ 16*(2^a)^2 := by gcongr; exact hw j hj
    _ = _ := by rw [pow_add 2 4 (2*a), Nat.mul_comm 2 a, pow_mul]; rfl
  have hc (s : Fin (m+1)) : (∏ i : Fin s.val, 16*(m+i.val)^2) * (m+s.val) ≤ 2^((4+2*a)*m+a) := by
    have hprod : (∏ i : Fin s.val, 16*(m+i.val)^2) ≤ ∏ _ : Fin s.val, 2^(4+2*a) :=
      prod_le_prod fun i _ ↦ hline i.val (by omega)
    simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul] at hprod
    rw [pow_add]; exact Nat.mul_le_mul (hprod.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (by omega)))) (hw s.val (by omega))
  calc
    _ ≤ ∑ _ : Fin (m+1), 2^((4+2*a)*m+a) := sum_le_sum fun s _ ↦ hc s
    _ = (m+1)*2^((4+2*a)*m+a) := by simp
    _ ≤ 2^a*2^((4+2*a)*m+a) := Nat.mul_le_mul_right _ hma
    _ ≤ _ := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); dsimp [a]; nlinarith

/-- **A single table fools every circuit.** For $m$ input bits and $\varepsilon>0$, suppose
$m+1\le 2^a$ and $1/\varepsilon\le 2^b$. There exists a table on $d=4+2(a+b)$ seed bits such
that every circuit of at most $m$ two-input gates has acceptance gap at most $\varepsilon$.
The proof samples a table and gives no efficient method to compute a successful one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1, Proposition 7.8, pp. 218–219; The source gives a big-O seed length for size-m tests; here
$4+2(a+b)$ seed bits suffice when $2^a\ge m+1$ and $2^b\ge1/\varepsilon$. -/
theorem exists_table (m a b : ℕ) {ε : ℝ} (hε : 0 < ε) (ha : m + 1 ≤ 2 ^ a)
    (hb : 1 / ε ≤ (2 : ℝ) ^ b) :
    ∃ G : (Fin (4+2*(a+b)) → Bool) → Fin m → Bool,
      ∀ c : Description m, |acceptance (evaluate m c ∘ G) - acceptance (evaluate m c)| ≤ ε := by
  let d := 4+2*(a+b)
  let P := tableLaw m d
  let B := 8*(m+1)^2
  have hA : (m:ℝ)+1 ≤ (2:ℝ)^a := by exact_mod_cast ha
  have hB : 1 ≤ (2:ℝ)^b * ε := (div_le_iff₀ hε).mp hb
  have he : (2:ℝ)^d * ε^2 = 16*((2:ℝ)^a)^2 * ((2:ℝ)^b * ε)^2 := by
    dsimp [d]; rw [pow_add, Nat.mul_comm 2 (a+b), pow_mul, pow_add]; ring
  have hbig : (B:ℝ)+1 < 2*(2:ℝ)^d*ε^2 := by
    rw [mul_assoc, he]; dsimp [B]; push_cast
    have h₁ := pow_le_pow_left₀ (by positivity) hA 2
    have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hB 2
    nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg ((2:ℝ)^a))]
  have hcount : (Fintype.card (Description m) : ℝ) ≤ (2:ℝ)^B := by exact_mod_cast (descriptions m).2
  have htail : 2 * Fintype.card (Description m) * exp (-2 * (2 : ℝ) ^ d * ε ^ 2) < 1 := by
    have hh : (2:ℝ)^(B+1) ≤ exp (B+1 : ℕ) := by
      simpa using (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (by linarith [add_one_le_exp (1:ℝ)] : (2:ℝ) ≤ exp 1) (B+1)).trans_eq
        (exp_nat_mul (B + 1) 1).symm
    calc
      _ ≤ exp (B+1 : ℕ) * exp (-2 * (2 : ℝ) ^ d * ε ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        exact (mul_le_mul_of_nonneg_left hcount (by norm_num)).trans
          (by simpa [pow_succ, mul_comm] using hh)
      _ < _ := by rw [← exp_add, ← exp_zero]; apply exp_lt_exp.mpr; push_cast; linarith
  exact exists_for_class m d (evaluate m) hε htail

/-- **Explicit logarithmic seed budget.** For every output length $m$ and error $\varepsilon>0$,
a table fooling all size-at-most-$m$ circuits in the specified two-input basis exists with
$d=4+2(\lceil\log_2(m+1)\rceil+\lceil\log_2\lceil1/\varepsilon\rceil\rceil)$ seed bits. The
base-two ceiling logarithm is zero at one. For small parameters this budget may exceed $m$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1, Proposition 7.8, pp. 218–219; The source states $O(\log m+\log(1/\varepsilon))$; here
base-two ceiling logs yield a sufficient integer seed length, not necessarily below $m$. -/
theorem logarithmic_seed (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let d := 4 + 2 * (Nat.clog 2 (m+1) + Nat.clog 2 ⌈1/ε⌉₊)
    ∃ G : (Fin d → Bool) → Fin m → Bool, ∀ c : Description m,
      |acceptance (evaluate m c ∘ G) - acceptance (evaluate m c)| ≤ ε := by
  have hp (n : ℕ) : n ≤ 2 ^ Nat.clog 2 n := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  exact exists_table _ _ _ hε (hp _) ((Nat.le_ceil _).trans (by exact_mod_cast hp ⌈1/ε⌉₊))

/-- **An unrestricted detector for the image.** For any table from $d$ bits to $m$ bits,
there exists a test accepting every table output and at most a $2^d/2^m$ fraction under the
uniform output law. This test need not have a small circuit; fooling the restricted class does
not imply closeness to uniform against all predicates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1, Proposition 7.8, pp. 218–219; The source restricts the test class by size; here the image
indicator distinguishes any short table from uniform without that restriction. -/
theorem support_test (m d : ℕ) (G : (Fin d → Bool) → Fin m → Bool) :
    ∃ T : (Fin m → Bool) → Bool, acceptance (T ∘ G) = 1 ∧ acceptance T ≤ (2:ℝ)^d / 2^m := by
  classical
  let S := univ.image G
  let T (y : Bits m) := decide (y ∈ S)
  have ht x : T (G x) = true := decide_eq_true (mem_image_of_mem _ (mem_univ _))
  refine ⟨T, ?_, ?_⟩
  · simp [acceptance, ht]
  · have h : S.card ≤ 2 ^ d := card_image_le.trans_eq (by simp)
    simpa [acceptance, T, S] using div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr h)
      (by positivity : (0 : ℝ) ≤ 2^m)

end MathlibExt.Complexity.FiniteCircuitFooling
