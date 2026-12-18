/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
# The deterministic one-bit extraction threshold for unpredictable bits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6 and preceding discussion, p. 170; §6.4, Problem 6.6(1)–(2), pp. 205–206:
the proposition gives a deterministic one-bit obstruction and the exercise asks for a proof.
Here a full-support atom tilt proves it and yields the attained minimax error for n>0 and
0<δ≤1/2. -/

namespace InformationTheory.UnpredictableBits

open Finset

variable {n : ℕ}
private abbrev Word (n : ℕ) := Fin n → Bool

private def branch (i : Fin n) (p : Fin i.val → Bool) (b : Bool) : Finset (Word n) :=
  univ.filter fun x ↦ (∀ j : Fin i.val, x ⟨j.val, j.isLt.trans i.isLt⟩ = p j) ∧ x i = b

/-- **Probability of a prefix continuation.** For a distribution on $n$-bit words, an index
$i<n$, a specified prefix $p$ of length $i$, and a bit $b$, sum the probabilities of the
words starting with $p$ and having bit $b$ in position $i$. Positions are numbered from zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, unpredictable-bit source in Proposition 6.6, p. 170: the book bounds conditional
next-bit probabilities; this auxiliary sum computes the mass of a specified prefix and
continuation. -/
public noncomputable def branchMass (P : PMF (Fin n → Bool)) (i : Fin n) (p : Fin i.val → Bool)
    (b : Bool) : ℝ := ∑ x ∈ branch i p b, (P x).toReal

/-- **Santha–Vazirani next-bit condition.** An $n$-bit distribution $P$ has parameter $δ$
when every positive-probability prefix of length $i<n$ has next-bit one probability in
$[δ,1 - δ]$. The denominator sums the masses of the two disjoint continuations of that prefix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6 and definition of unpredictable bits, p. 170: next-bit probabilities lie
between δ and 1−δ. Here the condition is imposed only on positive-mass prefixes using the ratio
of continuation masses. -/
public def IsSource (δ : ℝ) (P : PMF (Fin n → Bool)) : Prop :=
  ∀ i p, let u := branchMass P i p true
         let v := branchMass P i p false
         0 < u + v → δ ≤ u / (u + v) ∧ u / (u + v) ≤ 1 - δ

private def flip (i : Fin n) (x : Word n) := Function.update x i (!(x i))

private lemma flip_twice (i : Fin n) (x : Word n) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst j; simp [flip]
  · simp [flip, h]

private lemma flip_mem (i : Fin n) (p : Fin i.val → Bool) (b : Bool) {x : Word n}
    (hx : x ∈ branch i p b) : flip i x ∈ branch i p (!b) := by
  simp only [branch, mem_filter, mem_univ, true_and] at hx ⊢
  refine ⟨fun j ↦ ?_, by simp [flip, hx.2]⟩
  have h : (⟨j.val, j.isLt.trans i.isLt⟩ : Fin n) ≠ i := fun he ↦ j.isLt.ne (congrArg Fin.val he)
  simpa only [flip, Function.update_of_ne h] using hx.1 j

/-- **A global atom ratio suffices for unpredictability.** For a distribution $P$ on $n$-bit
words and real $δ$, assume $δP(x)≤(1 - δ)P(y)$ for every ordered pair of words. On every
positive prefix the conditional probability of one then lies between $δ$ and $1 - δ$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.6(1), p. 205, asks to deduce next-bit bounds from the global atom-ratio bound.
Here the cross-multiplied hypothesis avoids division by zero and gives the bounds on
positive-probability prefixes. -/
public theorem of_atom_ratio (δ : ℝ) (P : PMF (Fin n → Bool))
    (h : ∀ x y, δ * (P x).toReal ≤ (1 - δ) * (P y).toReal) : IsSource δ P := by
  have hb (i : Fin n) (p : Fin i.val → Bool) (b : Bool) :
      δ * branchMass P i p b ≤ (1 - δ) * branchMass P i p (!b) := by
    simp only [branchMass, mul_sum]
    apply le_trans (sum_le_sum (fun x _ ↦ h x (flip i x)))
    apply le_of_eq
    exact sum_bij' (fun x _ ↦ flip i x) (fun x _ ↦ flip i x) (fun _ ↦ flip_mem i p b)
      (fun x hx ↦ by simpa only [Bool.not_not] using flip_mem i p (!b) hx)
      (fun x _ ↦ flip_twice i x) (fun x _ ↦ flip_twice i x) (fun _ _ ↦ rfl)
  intro i p
  dsimp only
  intro hp
  constructor
  · apply (le_div_iff₀ hp).mpr
    have hh := hb i p false
    simp only [Bool.not_false] at hh
    linarith
  · apply (div_le_iff₀ hp).mpr
    have hh := hb i p true
    simp only [Bool.not_true] at hh
    linarith

private noncomputable def weight (f : Word n → Bool) (b : Bool) (δ : ℝ) (x : Word n) :=
  if f x = b then 1 - δ else δ

private lemma weight_pos (f : Word n → Bool) (b : Bool) {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1 / 2)
    (x : Word n) : 0 < weight f b δ x := by unfold weight; split <;> linarith

private lemma total_pos (f : Word n → Bool) (b : Bool) {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1 / 2) :
    0 < ∑ x, weight f b δ x := sum_pos (fun x _ ↦ weight_pos f b hδ hh x) univ_nonempty

/-- **Tilted finite distribution.** For any Boolean function $f$ on $n$ bits, chosen bit $b$
and $0<δ≤1 / 2$, assign raw weight $1 - δ$ to each word with output $b$ and $δ$ to each other
word. Divide all weights by their sum. Every word has strictly positive probability, including
when one fiber is empty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.6(2) and hint, pp. 205–206: the exercise asks for an adversarial source and
suggests weighting output fibers. Here weights 1−δ and δ are assigned per input word before
normalizing, not as fixed total masses per fiber; empty fibers cause no division. -/
public noncomputable def tilted (f : (Fin n → Bool) → Bool) (b : Bool) (δ : ℝ)
    (hδ : 0 < δ) (hh : δ ≤ 1 / 2) : PMF (Fin n → Bool) := by
  let Z := ∑ x, weight f b δ x
  have hZ : 0 < Z := total_pos f b hδ hh
  refine PMF.ofFintype (fun x ↦ ENNReal.ofReal (weight f b δ x / Z)) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ div_nonneg (weight_pos f b hδ hh x).le hZ.le),
    ← sum_div, div_self hZ.ne', ENNReal.ofReal_one]

private lemma tilted_atom (f : Word n → Bool) (b : Bool) {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1 / 2)
    (x : Word n) : ((tilted f b δ hδ hh) x).toReal = weight f b δ x / ∑ y, weight f b δ y := by
  rw [tilted, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  exact div_nonneg (weight_pos f b hδ hh _).le (total_pos f b hδ hh).le

/-- **Every tilt satisfies the source condition.** For all $n$, any Boolean $f$, chosen bit
$b$ and $0<δ≤1 / 2$, the normalized two-weight distribution has full support and satisfies
the Santha–Vazirani condition at every prefix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.6(1)–(2), pp. 205–206: the exercise links atom ratios to the obstruction; here
every normalized per-word tilt is proved full-support and conditionally unpredictable for
0<δ≤1/2. -/
public theorem tilted_source (f : (Fin n → Bool) → Bool) (b : Bool) {δ : ℝ}
    (hδ : 0 < δ) (hh : δ ≤ 1 / 2) :
    IsSource δ (tilted f b δ hδ hh) ∧ ∀ x, 0 < (tilted f b δ hδ hh x).toReal := by
  have hZ := total_pos f b hδ hh
  refine ⟨of_atom_ratio _ _ ?_, fun x ↦ ?_⟩
  · intro x y
    rw [tilted_atom, tilted_atom, ← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hZ.le
    dsimp [weight]; split <;> split <;>
      nlinarith [mul_nonneg hδ.le (show 0 ≤ 1 - 2 * δ by linarith),
      mul_nonneg (show 0 ≤ 1 - δ by linarith) (show 0 ≤ 1 - 2 * δ by linarith)]
  · rw [tilted_atom]; exact div_pos (weight_pos f b hδ hh x) hZ

private lemma output_mass (P : PMF (Word n)) (f : Word n → Bool) (b : Bool) :
    ((P.map f) b).toReal = ∑ x ∈ univ.filter (fun x ↦ f x = b), (P x).toReal := by
  rw [PMF.map_apply, tsum_fintype, ← ENNReal.toReal_sum (fun x _ ↦ P.apply_ne_top x), sum_filter]
  congr 1
  apply sum_congr rfl; intro x _
  by_cases h : f x = b <;> simp [h, eq_comm (a := b)]

private lemma outputs_add (P : PMF (Word n)) (f : Word n → Bool) :
    ((P.map f) true).toReal + ((P.map f) false).toReal = 1 := by
  have h := (P.map f).tsum_coe
  rw [tsum_fintype] at h
  rw [← Fintype.sum_bool (fun b ↦ ((P.map f) b).toReal),
    ← ENNReal.toReal_sum (fun b _ ↦ (P.map f).apply_ne_top b), h, ENNReal.toReal_one]

/-- **Mass of the favored output.** Let $f$ be an $n$-bit Boolean function, choose a bit $b$
and $0<δ≤1/2$, and write $M$ and $L$ for the sizes of the fibers of $b$ and its opposite.
Under the two-weight tilt favoring $b$, that output occurs with probability
$M(1 - δ)/(M(1 - δ)+Lδ)$. The denominator is positive even for a constant function.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6, p. 170, and §6.4, Problem 6.6(2), pp. 205–206: the source seeks a
biased output. The exact favored probability M(1−δ)/(M(1−δ)+Lδ) for unequal fiber sizes is
computed here. -/
public theorem tilted_output (f : (Fin n → Bool) → Bool) (b : Bool) {δ : ℝ}
    (hδ : 0 < δ) (hh : δ ≤ 1 / 2) :
    let M := (univ.filter fun x ↦ f x = b).card
    let L := (univ.filter fun x ↦ f x ≠ b).card
    (((tilted f b δ hδ hh).map f) b).toReal = M * (1 - δ) / (M * (1 - δ) + L * δ) := by
  intro M L
  have h₁ : ∑ x ∈ univ.filter (fun x ↦ f x = b), weight f b δ x = M * (1 - δ) := by
    calc
      _ = ∑ _x ∈ univ.filter (fun x ↦ f x = b), (1 - δ) := sum_congr rfl fun x hx ↦ by
        simp [weight, (mem_filter.mp hx).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have h₂ : ∑ x ∈ univ.filter (fun x ↦ f x ≠ b), weight f b δ x = L * δ := by
    calc
      _ = ∑ _x ∈ univ.filter (fun x ↦ f x ≠ b), δ := sum_congr rfl fun x hx ↦ by
        simp [weight, (mem_filter.mp hx).2]
      _ = _ := by simp [L]
  have htot := sum_filter_add_sum_filter_not univ (fun x ↦ f x = b) (weight f b δ)
  rw [h₁, h₂] at htot
  rw [output_mass]; simp only [tilted_atom, ← sum_div, h₁, ← htot]

private lemma large_output (f : Word n → Bool) (b : Bool) {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1 / 2)
    (h : (univ.filter fun x ↦ f x ≠ b).card ≤ (univ.filter fun x ↦ f x = b).card) :
    1 - δ ≤ (((tilted f b δ hδ hh).map f) b).toReal := by
  let M := (univ.filter fun x ↦ f x = b).card
  let L := (univ.filter fun x ↦ f x ≠ b).card
  have hsum : M + L = Fintype.card (Word n) :=
    (card_filter_add_card_filter_not (fun x ↦ f x = b)).trans card_univ
  have hm : 0 < M := by have := Fintype.card_pos (α := Word n); change L ≤ M at h; omega
  have hδ' : 0 < 1 - δ := by linarith
  rw [tilted_output]
  change 1 - δ ≤ M * (1 - δ) / (M * (1 - δ) + L * δ)
  apply (le_div_iff₀ (by positivity)).mpr
  have hd : (L : ℝ) ≤ M := by exact_mod_cast h
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (mul_nonneg hδ.le hδ'.le)]

/-- **One-bit extraction obstruction for unpredictable bits.** For any $n$, deterministic
Boolean output function $f$ on $n$ bits and $0<δ≤1/2$, there is an actual distribution on
these words with every positive-prefix next-bit probability in $[δ,1 - δ]$, yet the output
one probability is at most $δ$ or at least $1 - δ$. The witness is positive on every word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6, p. 170; §6.4, Problem 6.6(2), pp. 205–206: the proposition states
opposite tails for Pr[one], while the exercise prints its second alternative for Pr[zero]. Here
a full-support witness proves the proposition’s two-tail statement for 0<δ≤1/2. -/
public theorem obstruction (f : (Fin n → Bool) → Bool) {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1 / 2) :
    ∃ P : PMF (Fin n → Bool), IsSource δ P ∧ (∀ x, 0 < (P x).toReal) ∧
      (((P.map f) true).toReal ≤ δ ∨ 1 - δ ≤ ((P.map f) true).toReal) := by
  by_cases h : (univ.filter fun x ↦ f x ≠ true).card ≤ (univ.filter fun x ↦ f x = true).card
  · exact ⟨_, (tilted_source f true hδ hh).1, (tilted_source f true hδ hh).2,
      Or.inr (large_output f true hδ hh h)⟩
  · have hf : (univ.filter fun x ↦ f x ≠ false).card ≤ (univ.filter fun x ↦ f x = false).card := by
      simpa only [Bool.not_eq_false, Bool.not_eq_true] using (le_of_not_ge h)
    let P := tilted f false δ hδ hh
    refine ⟨P, (tilted_source f false hδ hh).1, (tilted_source f false hδ hh).2, Or.inl ?_⟩
    have hl : 1 - δ ≤ ((P.map f) false).toReal := large_output f false hδ hh hf
    linarith [outputs_add P f]

/-- **The first bit attains the error bound.** For $n>0$, let $P$ be any distribution on
$n$ bits satisfying the next-bit condition with real parameter $δ$. Its first-bit marginal
has probability of one within $1/2-δ$ of $1/2$. This uses just the empty prefix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, discussion before Proposition 6.6, p. 170: outputting the first bit gives the immediate
upper bound. Here this is derived from the empty-prefix condition for a nonempty input word. -/
public theorem first_bit_error (hn : 0 < n) {δ : ℝ} (P : PMF (Fin n → Bool)) (hp : IsSource δ P) :
    |((P.map fun x ↦ x ⟨0, hn⟩) true).toReal - 1 / 2| ≤ 1 / 2 - δ := by
  let i : Fin n := ⟨0, hn⟩
  let f (x : Word n) := x i
  let p : Fin i.val → Bool := fun _ ↦ false
  have hb (b : Bool) : branchMass P i p b = ((P.map f) b).toReal := by
    rw [branchMass, output_mass]; congr 1
  have hc := hp i p
  dsimp only at hc
  rw [hb, hb, outputs_add P f, div_one] at hc
  obtain ⟨hl, hu⟩ := hc zero_lt_one
  change |((P.map f) true).toReal - 1 / 2| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Binary variation distance from the fair law.** For a Boolean function $f$ of any
$n$-bit distribution $P$, half the sum of the two absolute output-mass deviations equals
$|\Pr[f=1]-1/2|$. Thus bounding the one-event deviation bounds the full variation distance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Lemma 6.3(7), p. 169, and Proposition 6.6, p. 170: the finite half-ℓ₁ distance used for
extraction specializes here to |Pr[one]−1/2| for a Boolean law. -/
public theorem bit_variation (P : PMF (Fin n → Bool)) (f : (Fin n → Bool) → Bool) :
    (∑ b : Bool, |((P.map f) b).toReal - 1 / 2|) / 2 = |((P.map f) true).toReal - 1 / 2| := by
  rw [Fintype.sum_bool, show ((P.map f) false).toReal - 1 / 2 = -(((P.map f) true).toReal - 1 / 2)
    by linarith [outputs_add P f], abs_neg]; ring

/-- **Exact optimal worst-case error.** For a positive word length and $0<δ≤1/2$, the least
error achievable by one deterministic Boolean output on all parameter-$δ$ unpredictable-bit
distributions is $1/2-δ$. Error is $|\Pr[f=1]-1/2|$, the variation distance of a bit from
fair. The first input bit attains the bound; every smaller tolerance fails.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6 and preceding discussion, p. 170: the source rules out any smaller error
and compares with the first bit. Here these are combined into the achieved optimum 1/2−δ for n>0
and 0<δ≤1/2. -/
public theorem optimal_error (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1 / 2) :
    IsLeast {ε : ℝ | ∃ f : (Fin n → Bool) → Bool, ∀ P : PMF (Fin n → Bool),
      IsSource δ P → |((P.map f) true).toReal - 1 / 2| ≤ ε} (1 / 2 - δ) := by
  constructor
  · exact ⟨fun x ↦ x ⟨0, hn⟩, first_bit_error hn⟩
  · rintro ε ⟨f, hf⟩
    obtain ⟨P, hp, _, hl | hu⟩ := obstruction f hδ hh
    · linarith [(abs_le.mp (hf P hp)).1]
    · linarith [(abs_le.mp (hf P hp)).2]

end InformationTheory.UnpredictableBits
