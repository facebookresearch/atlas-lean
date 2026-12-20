/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Compiling adaptive finite-range draws into blocks of fair bits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41. The exercise asks whether allowing uniform integer draws changes BPP or
RP. The finite adaptive simulation, probability loss and charged bit budgets are proved here; an
asymptotic complexity-class result would additionally require an implementation model.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Complexity.AdaptiveRangeSimulation

open Finset

variable {A X Y : Type*}

/-- **Range-request tree.** At depth budget $d$ one may already return an answer. A request
at budget $d+1$ chooses from $m+1$ values and branches to a new tree of budget $d$, so every
later range may depend on the entire history. Neither the leaf alphabet nor the set of trees
needs to be finite.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, allows sampling a range whose size was computed earlier. This finite-depth
tree represents the resulting adaptive requests. -/
inductive Tree (A : Type*) : ℕ → Type _ where
  | done {d} (answer : A) : Tree A d
  | ask {d} (m : ℕ) (next : Fin (m + 1) → Tree A d) : Tree A (d+1)

/-- **Trace with early timeout.** Each successful request records its range size and zero-based
answer. A final `none` denotes a timed-out request, with the earlier successful prefix intact.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, asks about decision algorithms. The stronger trace observation and explicit
timeout convention are defined here. -/
abbrev Trace (A : Type*) := List (ℕ × ℕ) × Option A

private def prepend (m i : ℕ) (z : Trace A) : Trace A := ((m,i) :: z.1, z.2)

/-- **Binary indexing of a fair block.** Pack the $w$ Boolean bits bijectively as a number
between zero and $2^w-1$. This recursive bijection fixes the indexing used by the compiler.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, starts with fair random bits; this representation of a fixed-width block is
used to realize one node in the simulation. -/
def pack : (w : ℕ) → (Fin w → Bool) ≃ Fin (2^w)
  | 0 => ⟨fun _ ↦ 0, fun _ ↦ Fin.elim0, fun _ ↦ Subsingleton.elim ..,
      fun i ↦ Fin.ext (by have := i.isLt; simp at this; omega)⟩
  | w+1 => (Fin.consEquiv (fun _ : Fin (w+1) ↦ Bool)).symm.trans
      (((finTwoEquiv.symm.prodCongr (pack w)).trans finProdFinEquiv).trans
        (finCongr (by rw [pow_succ, mul_comm])))

/-- **Complete copies and leftover indices.** This explicit bijection enumerates the quotient
many complete copies of a range before the remainder.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, asks for a simulation, not a particular indexing; this
division-with-remainder bijection is the indexing used here. -/
def chunks (N m : ℕ) : (Fin (N / m) × Fin m) ⊕ Fin (N % m) ≃ Fin N :=
  ((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (by rw [Nat.mul_comm, Nat.add_comm]; exact Nat.mod_add_div ..))

/-- **One block, one attempted request.** Take the second index in a complete copy of a range
of size $m$; time out on the residual $2^w\bmod m$ indices. Not even a biased value is emitted
on a timeout. Trees always request a nonempty range.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, asks for robustness to range sampling. The complete-copy indexing and finite
timeout rule are one implementation here. -/
def draw (w m : ℕ) (block : Fin w → Bool) : Option (Fin m) :=
  ((chunks (2^w) m).symm (pack w block)).elim (fun p ↦ some p.2) (fun _ ↦ none)

/-- **Execution on a binary tape.** A request consumes the first block of $w$ bits. On a
successful draw, run the selected child on the remaining independent blocks; otherwise end
with a timeout. A completed leaf consumes no bits, even when there are unused tape blocks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, asks for simulation by fair bits. This evaluator fixes a single deterministic
tape-to-transcript map for the adaptive interaction. -/
def run (w : ℕ) : {d : ℕ} → Tree A d → (Fin d → Fin w → Bool) → Trace A
  | _, .done a, _ => ([], some a)
  | _, .ask m next, bits => match draw w (m + 1) (bits 0) with
    | none => ([], none)
    | some i => let z := run w (next i) (Fin.tail bits); ((m+1,i.val) :: z.1, z.2)

/-- **Uniform finite mean.** On a finite nonempty alphabet, average a real observation under
the uniform law. Every range and tape type used below is nonempty, including the empty tape.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, specifies uniform range samples and fair bits; these averages express the two
finite laws on transcripts. -/
noncomputable def mean [Fintype X] (f : X → ℝ) := (∑ x, f x) / Fintype.card X

/-- **Exact range semantics.** Evaluate a trace score by averaging freshly and uniformly at
each requested range, with no timeout. The test receives both the range-answer history and the
leaf output. An event is represented by its zero-one score.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, starts with an adaptive algorithm using exact uniform draws; this recursion
states the finite observation law of that algorithm. -/
noncomputable def ideal : {d : ℕ} → Tree A d → (Trace A → ℝ) → ℝ
  | _, .done a, F => F ([], some a)
  | _, .ask m next, F => mean fun i ↦ ideal (next i) (fun z ↦ F ((m+1,i.val) :: z.1, z.2))

/-- **Range bound along every branch.** All requested sizes are at most the specified integer.
Only nodes on the actual tree are constrained; different branches can have different sizes
and can terminate at different depths.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, refers to the binary representation of the current range. This predicate is
the uniform finite bound used to allocate bit blocks. -/
def Fits (R : ℕ) : {d : ℕ} → Tree A d → Prop
  | _, .done _ => True
  | _, .ask m next => m+1 ≤ R ∧ ∀ i, Fits R (next i)

private lemma mconst [Fintype X] [Nonempty X] (c : ℝ) : mean (fun _ : X ↦ c) = c := by
  simp [mean, Fintype.card_ne_zero]

private lemma mono [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ h x) (Nat.cast_nonneg _)

private lemma msub [Fintype X] (f g : X → ℝ) :
    mean f - mean g = mean (fun x ↦ f x - g x) := by simp [mean, sum_sub_distrib, sub_div]

private lemma headMean {d w : ℕ} (f : (Fin w → Bool) → (Fin d → Fin w → Bool) → ℝ) :
    mean (fun bits : Fin (d+1) → Fin w → Bool ↦ f (bits 0) (Fin.tail bits)) =
      mean (fun b ↦ mean (f b)) := by
  let e := Fin.consEquiv (fun _ : Fin (d+1) ↦ Fin w → Bool)
  unfold mean; rw [← e.sum_comp, ← Fintype.card_congr e]
  simp [e, Fin.consEquiv, Fintype.sum_prod_type, ← sum_div, Fintype.card_prod]; ring

private lemma oneDraw (w m : ℕ) (f : Option (Fin (m + 1)) → ℝ) :
    mean (fun b ↦ f (draw w (m + 1) b)) =
      (1 - (2^w % (m + 1) : ℕ) / (2 : ℝ)^w) * mean (fun i ↦ f (some i)) +
        ((2^w % (m + 1) : ℕ) / (2 : ℝ)^w) * f none := by
  let N := 2^w
  let e := (chunks N (m + 1)).trans (pack w).symm
  have h (i : (Fin (N / (m + 1)) × Fin (m + 1)) ⊕ Fin (N % (m + 1))) :
      draw w (m + 1) (e i) = i.elim (fun z ↦ some z.2) (fun _ ↦ none) := by simp [draw, e, N]
  unfold mean; rw [← e.sum_comp]; simp only [h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  have hc : ((N / (m + 1) : ℕ) : ℝ) * (m + 1) + ((N % (m + 1) : ℕ) : ℝ) = 2^w := by
    exact_mod_cast (show N / (m + 1) * (m + 1) + N % (m + 1) = N by
      rw [Nat.mul_comm, Nat.add_comm]; exact Nat.mod_add_div ..)
  have hm : (0 : ℝ) < m+1 := by positivity
  change _ = (1 - ((N % (m + 1) : ℕ) : ℝ) / 2^w) * (_ / ↑(m + 1)) + _
  push_cast; field_simp; dsimp only [N] at *
  nlinarith [congrArg (fun z : ℝ ↦ z * ∑ i, f (some i)) hc]

private lemma step {d : ℕ} (w m : ℕ) (next : Fin (m + 1) → Tree A d) (F : Trace A → ℝ) :
    mean (fun tape ↦ F (run w (.ask m next) tape)) =
      (1 - (2^w % (m + 1) : ℕ) / (2 : ℝ)^w) * mean (fun i ↦ mean (fun tail ↦
        F (prepend (m + 1) i.val (run w (next i) tail)))) +
      ((2^w % (m + 1) : ℕ) / (2 : ℝ)^w) * F ([], none) := by
  let g (o : Option (Fin (m + 1))) (tail : Fin d → Fin w → Bool) := match o with
    | none => F ([],none)
    | some i => F (prepend (m + 1) i.val (run w (next i) tail))
  have he : mean (fun tape ↦ F (run w (.ask m next) tape)) =
      mean (fun block ↦ mean (g (draw w (m + 1) block))) := by
    rw [← headMean]; congr 1; funext tape
    simp only [run]; cases draw w (m + 1) (tape 0) <;> rfl
  rw [he, oneDraw w m (fun o ↦ mean (g o))]; simp only [g, mconst]

/-- **Transcript approximation with reject-on-timeout domination.** On a depth-$d$ tree whose
requested sizes never exceed $R$, any $[0,1]$-valued test of the entire recorded transcript has
expectations differing by at most $dR/2^w$ under fair blocks of width $w$ and exact draws. For
tests scoring every timeout zero the simulated mass cannot exceed its ideal value. In
particular this treats all events, including ones depending on earlier choices and ranges.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41, asks for robustness of BPP and RP. This all-transcript additive
estimate and one-sided domination are specific finite results here. -/
theorem transcript {d R : ℕ} (w : ℕ) (tree : Tree A d) (fit : Fits R tree) (F : Trace A → ℝ)
    (hr : ∀ z, F z ∈ Set.Icc (0 : ℝ) 1) :
    let sim := mean (fun tape ↦ F (run w tree tape))
    |sim - ideal tree F| ≤ d * (R / (2 : ℝ)^w) ∧
      ((∀ log, F (log,none) = 0) → sim ≤ ideal tree F) := by
  induction tree generalizing F with
  | @done d a =>
    simpa [run, ideal, mconst] using (show (0 : ℝ) ≤ d * (R / (2 : ℝ)^w) by positivity)
  | @ask d m next ih =>
    let g (i : Fin (m + 1)) := fun z ↦ F (prepend (m + 1) i.val z)
    let u i := mean (fun tape ↦ g i (run w (next i) tape))
    let v i := ideal (next i) (g i)
    let rate := R / (2 : ℝ)^w
    let rem := (2^w % (m + 1) : ℕ) / (2 : ℝ)^w
    have hi i := ih i (fit.2 i) (g i) (fun z ↦ hr _)
    have h0 : 0 ≤ mean u := (mconst (X := Fin (m + 1)) 0) ▸ mono (fun i ↦
      (mconst (X := Fin d → Fin w → Bool) 0) ▸ mono (fun tape ↦ (hr _).1))
    have h1 : mean u ≤ 1 := (mconst (X := Fin (m + 1)) 1) ▸ mono (fun i ↦
      (mconst (X := Fin d → Fin w → Bool) 1) ▸ mono (fun tape ↦ (hr _).2))
    have hN : (0 : ℝ) < 2^w := by positivity
    have hrem : 0 ≤ rem := div_nonneg (Nat.cast_nonneg _) hN.le
    have hR : rem ≤ rate := div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((Nat.mod_lt _ (Nat.succ_pos m)).le.trans fit.1)) hN.le
    have hav : |mean u - mean v| ≤ d * rate := by
      rw [msub, abs_le]; constructor
      · exact (mconst (X := Fin (m + 1)) (-(d * rate))) ▸ mono (fun i ↦ (abs_le.mp (hi i).1).1)
      · exact (mconst (X := Fin (m + 1)) (d * rate)) ▸ mono (fun i ↦ (abs_le.mp (hi i).1).2)
    dsimp only; rw [step]; change |(1-rem)*mean u + rem*F ([],none) - mean v| ≤ _ ∧ _
    have hf := hr ([],none); constructor
    · rw [abs_le] at hav ⊢; push_cast; change _ ≤ _ ∧ _ ≤ (d+1)*rate
      constructor
      · nlinarith [mul_nonneg hrem (show 0 ≤ 1 - mean u + F ([],none) by linarith [hf.1])]
      · nlinarith [mul_nonneg hrem (show 0 ≤ 1 + mean u - F ([],none) by linarith [hf.2])]
    · intro h; change (1-rem)*mean u + rem*F ([],none) ≤ mean v
      have hs : mean u ≤ mean v := mono (fun i ↦ (hi i).2 fun l ↦ h ((m+1,i.val) :: l))
      rw [h, mul_zero, add_zero]; nlinarith [mul_nonneg hrem h0]

/-- **Cost of an actual path.** Successful entries in the trace count the simulated range
requests. One further request used a block exactly when the simulation timed out. The number
of consumed blocks is bounded by the original query budget and their bit length by $dw$.
A shorter path does not have to use the padding at the end of the supplied tape.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, asks about a random-bit machine simulation. Here the bound counts range
queries and bits, not time for computing the range or the next node. -/
theorem cost {d : ℕ} (w : ℕ) (tree : Tree A d) (tape : Fin d → Fin w → Bool) :
    let z := run w tree tape
    let used := z.1.length + (if z.2.isNone then 1 else 0)
    used ≤ d ∧ used * w ≤ d * w := by
  suffices H : (run w tree tape).1.length + (if (run w tree tape).2.isNone then 1 else 0) ≤ d from
    ⟨H, Nat.mul_le_mul_right w H⟩
  induction tree with
  | done a => simp [run]
  | ask m next ih =>
    simp only [run]; split
    · simp
    · rename_i i _; simpa [Nat.add_right_comm] using Nat.succ_le_succ (ih i (Fin.tail tape))

/-- **Fair-bit budget for a decision margin.** Suppose every request has size at most
$2^b$. Use $b+s$ bits per attempted request and reject on timeout. The simulated acceptance
probability lies between the ideal one minus $d/2^s$ and the ideal one. Thus an ideal yes-side
margin of at least $d/2^s$ above a threshold is enough, and any upper bound on the no side
survives unchanged. If ideal acceptance is zero, *every* binary tape rejects. At most $d(b+s)$
bits are read, so taking $2^s\ge d/e$ budgets additive loss at most $e>0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41, asks about BPP and RP. The margin, finite bit budget and
zero-false-acceptance statements here do not model machine running time. -/
theorem decision {d : ℕ} (b s : ℕ) (tree : Tree Bool d) (fit : Fits (2 ^ b) tree) :
    let F := fun z : Trace Bool ↦ if z.2 = some true then (1 : ℝ) else 0
    let sim := mean (fun tape ↦ F (run (b+s) tree tape))
    let prob := ideal tree F
    (prob - d / (2 : ℝ)^s ≤ sim ∧ sim ≤ prob) ∧
      (∀ θ : ℝ, θ + d / (2 : ℝ)^s ≤ prob → θ ≤ sim) ∧
      (prob = 0 → ∀ tape, (run (b+s) tree tape).2 ≠ some true) := by
  intro F sim prob
  have hr z : F z ∈ Set.Icc (0 : ℝ) 1 := by dsimp [F]; split_ifs <;> constructor <;> norm_num
  obtain ⟨hap, hle⟩ := transcript (b+s) tree fit F hr
  have he : (d : ℝ) * ((2^b : ℕ) / (2 : ℝ)^(b+s)) = d / (2 : ℝ)^s := by
    push_cast; rw [pow_add]; field_simp
  rw [he] at hap
  have hlo : prob - d / (2 : ℝ)^s ≤ sim := by linarith [(abs_le.mp hap).1]
  have hu : sim ≤ prob := hle fun _ ↦ rfl
  refine ⟨⟨hlo, hu⟩, fun θ hθ ↦ by linarith, ?_⟩
  intro h tape ha
  have hm : sim ≤ 0 := hu.trans_eq h
  change (∑ z, F (run (b+s) tree z)) / _ ≤ 0 at hm
  have hN : 0 < (Fintype.card (Fin d → Fin (b+s) → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum := (div_le_iff₀ hN).mp hm
  have term := single_le_sum (fun z _ ↦ (hr (run (b+s) tree z)).1) (mem_univ tape)
  have ht : F (run (b+s) tree tape) = 1 := by simp [F,ha]
  linarith

end MathlibExt.Complexity.AdaptiveRangeSimulation
