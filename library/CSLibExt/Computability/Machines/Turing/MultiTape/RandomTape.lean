/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Uniform probabilistic Turing machines

A single finite transition table runs on a binary input and a two-way infinite tape of fair
bits. We use CSLib's work tape number zero for the random tape. Its head can move like any
work head, but no action can write there. Once the tape is fixed, the run is deterministic.

Pass and shelat, *A Course in Cryptography* (Cornell, 2010), Definitions 23.4 and 23.5.
We allow a constant term in the polynomial bound, including at input length zero.
-/

@[expose] public section

open _root_.Turing MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Cslib.Turing

/-- **Finite random-tape machines.** A binary Turing machine with $s$ control states, one
read-only input tape, a write-only output, $k$ ordinary binary work tapes and a read-only random
tape. To initialise the configuration, `run` uses `loadTape` to put the random bits on tape zero
among the $k+1$ auxiliary tapes. Every table entry forbids writes to that tape but may move its
head. The table sees only the state and the symbols under the heads.

Source: R. Pass and A. shelat, *A Course in Cryptography*, Cornell University, 2010,
[§2.1.2, Definition 23.4, p. 23](https://www.cs.cornell.edu/courses/cs4830/2010fa/lecnotes.pdf) (a
randomized algorithm as a machine with an additional tape of random bits); the tape layout is
derived here. -/
structure RandomTapeTM (k s : ℕ) where
  /-- Initial control state. -/
  start : Fin s
  /-- One local action for each possible tuple of scanned symbols and control state. -/
  transition : Fin s → Option Bool → (Fin (k + 1) → Option Bool) → Action (k + 1) Bool (Fin s)
  /-- The random head never writes or erases a cell. -/
  readOnly : ∀ q a w, ((transition q a w).workTapes 0).1 = none

namespace RandomTapeTM

variable {k s : ℕ} (M : RandomTapeTM k s) {x : List Bool}

/-- **Loading the random tape.** Write the bits $r(i)$, for $i \in \mathbb{Z}$, into auxiliary
tape zero, leaving all heads, the state, the output and every ordinary work tape unchanged.

Source: derived here. -/
def loadTape (r : ℤ → Bool) (c : Cfg (k + 1) Bool (Fin s) x) : Cfg (k + 1) Bool (Fin s) x :=
  { c with workTapes := Function.update c.workTapes 0 (fun i ↦ some (r i)) }

/-- **Running a machine with a fixed random tape.** The configuration after $t$ transitions on
input $x$ and random tape $r$. Initially the random head is at zero, all ordinary work tapes are
blank, and the output is empty.
A halted configuration remains fixed (by `Turing.MultiTapeTM.runFrom_eq_of_halt`).

Source: derived here. -/
noncomputable def run (x : List Bool) (r : ℤ → Bool) (t : ℕ) : Cfg (k + 1) Bool (Fin s) x :=
  (_root_.Turing.MultiTapeTM.ofTr M.start M.transition).runFrom (loadTape r (.init M.start x)) t

/-- **Iterating the transition table.** With the random tape fixed, the run after $t$
transitions is the $t$-th iterate of the successor map given by the machine's table, applied to
the initial configuration with the tape loaded.

Source: derived here. -/
theorem run_eq_iterate (x : List Bool) (r : ℤ → Bool) (t : ℕ) :
    M.run x r t = (MultiTapeTM.stepWith M.transition)^[t] (loadTape r (.init M.start x)) :=
  MultiTapeTM.runFrom_ofTr ..

/-- **Worst-case running time.** A function $T$ bounds the running time when, on every binary
word $x$ and every assignment of bits to the random tape, the machine has halted after $T(|x|)$
transitions.

Source: R. Pass and A. shelat, *A Course in Cryptography*, Cornell University, 2010,
[§2.1.2, Definition 23.5, pp. 23–24](https://www.cs.cornell.edu/courses/cs4830/2010fa/lecnotes.pdf).
-/
def RunsInTime (T : ℕ → ℕ) : Prop := ∀ x r, (M.run x r (T x.length)).Halted

/-- **Uniform probabilistic polynomial-time machines.** A finite random-tape machine is uniform
probabilistic polynomial-time when a single polynomial $q$ with natural-number coefficients bounds
its running time: on every binary input $x$, the empty word included, and every random tape, it
has halted after $q(|x|)$ transitions.

Source: R. Pass and A. shelat, *A Course in Cryptography*, Cornell University, 2010, §2.1.2,
Definitions 23.4 and 23.5. Definition 23.5 takes the bound $n^c$ for a constant $c$; the polynomial
here may have a constant term, which pays for transitions on the shortest inputs. -/
def IsPPT : Prop := ∃ p : Polynomial ℕ, M.RunsInTime p.eval

/-- **The law of the random tape.** The random tape has the product law of independent fair
bits, one for each cell $i \in \mathbb{Z}$.

Source: R. Pass and A. shelat, *A Course in Cryptography*, Cornell University, 2010,
[§2.1.2, Definition 23.4, p. 23](https://www.cs.cornell.edu/courses/cs4830/2010fa/lecnotes.pdf)
(independent uniform bits on the random tape). -/
noncomputable def tapeLaw : Measure (ℤ → Bool) :=
  Measure.infinitePi fun _ : ℤ ↦ bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

instance : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance

private theorem load_load (r v : ℤ → Bool) (c : Cfg (k + 1) Bool (Fin s) x) :
    loadTape r (loadTape v c) = loadTape r c := by simp [loadTape, Function.update_idem]

private theorem apply_load (a : Action (k + 1) Bool (Fin s)) (ha : (a.workTapes 0).1 = none)
    (r : ℤ → Bool) (c : Cfg (k + 1) Bool (Fin s) x) :
    a.apply (loadTape r c) = loadTape r (a.apply c) := by
  apply Cfg.ext <;> try rfl
  funext i
  by_cases hi : i = 0
  · subst i; simp [Action.apply, loadTape, ha]
  · simp [Action.apply, loadTape, hi]

-- At a fixed configuration only the bit at the current random head selects the next branch.
private theorem step_load (r : ℤ → Bool) (c : Cfg (k + 1) Bool (Fin s) x) :
    MultiTapeTM.stepWith M.transition (loadTape r c) =
      loadTape r (MultiTapeTM.stepWith M.transition
        (loadTape (fun _ ↦ r (c.workTapePos 0)) c)) := by
  let v := fun _ : ℤ ↦ r (c.workTapePos 0)
  have hs : (loadTape r c).workTapeSymbols = (loadTape v c).workTapeSymbols := by
    funext i
    by_cases hi : i = 0
    · subst i; simp [Cfg.workTapeSymbols, loadTape, v]
    · simp [Cfg.workTapeSymbols, loadTape, hi]
  change MultiTapeTM.stepWith M.transition (loadTape r c) =
    loadTape r (MultiTapeTM.stepWith M.transition (loadTape v c))
  cases h : c.state with
  | none => simpa only [MultiTapeTM.stepWith, show (loadTape r c).state = none from h,
      show (loadTape v c).state = none from h] using (load_load r v c).symm
  | some q =>
    simp only [MultiTapeTM.stepWith, show (loadTape r c).state = some q from h,
      show (loadTape v c).state = some q from h, hs]
    change (M.transition q c.inputSymbol _).apply (loadTape r c) =
      loadTape r ((M.transition q c.inputSymbol _).apply (loadTape v c))
    simp only [apply_load _ (M.readOnly ..), load_load]

-- The word space is countable and discrete. Use its mass function for the public output law.
local instance : MeasurableSpace (List Bool) := ⊤

private theorem measurable_iterate_read {α : Type*} [MeasurableSpace α]
    (read : Option (Fin s) → List Bool → α) (t : ℕ) (c : Cfg (k + 1) Bool (Fin s) x) :
    Measurable fun r ↦
      let d := (MultiTapeTM.stepWith M.transition)^[t] (loadTape r c)
      read d.state d.output := by
  induction t generalizing c with
  | zero => exact measurable_const (a := read c.state c.output)
  | succ t ih =>
    let next := fun b : Bool ↦ MultiTapeTM.stepWith M.transition (loadTape (fun _ ↦ b) c)
    have he : MeasurableSet {r : ℤ → Bool | r (c.workTapePos 0) = true} :=
      measurableSet_eq_fun (measurable_pi_apply _) measurable_const
    let out := fun b (r : ℤ → Bool) ↦
      let d := (MultiTapeTM.stepWith M.transition)^[t] (loadTape r (next b))
      read d.state d.output
    have hm : Measurable fun r ↦ if r (c.workTapePos 0) = true then out true r else out false r :=
      Measurable.ite he (ih (next true)) (ih (next false))
    convert hm using 1
    funext r
    rw [Function.iterate_succ_apply, M.step_load]
    by_cases h : r (c.workTapePos 0) = true
    · simp [out, next, h]
    · simp [out, next, Bool.eq_false_iff.mpr h]

/-- **Measurability of the output word.** For every input $x$ and every number $t$ of
transitions, the output word after $t$ transitions is a measurable function of the random tape,
for the product σ-algebra on tapes and the discrete σ-algebra on binary words.

Source: derived here. -/
theorem measurable_run_output (x : List Bool) (t : ℕ) :
    Measurable[inferInstance, ⊤] fun r ↦ (M.run x r t).output := by
  simp only [M.run_eq_iterate]
  exact M.measurable_iterate_read (fun _ y ↦ y) t (.init M.start x)

/-- **Measurability of halting by a deadline.** For a finite random-tape machine, a binary
input $x$ and a natural number $t$, the set of random tapes on which the machine has halted
after $t$ transitions is measurable for the product σ-algebra.

Source: derived here. -/
theorem measurableSet_run_halted (x : List Bool) (t : ℕ) :
    MeasurableSet {r | (M.run x r t).Halted} := by
  have h : Measurable fun r ↦ (M.run x r t).state.isNone := by
    simp only [M.run_eq_iterate]
    exact M.measurable_iterate_read (fun q _ ↦ q.isNone) t (.init M.start x)
  simpa only [Option.isNone_iff_eq_none] using
    (measurableSet_eq_fun h (measurable_const (a := true)))

/-- **The distribution of the output word.** For a uniform probabilistic polynomial-time machine
and an input $x$, the distribution on binary words obtained from the law of the random tape by
reading the output word after $q(|x|)$ transitions, for a polynomial running-time bound $q$
chosen for the machine.

Source: derived here. -/
noncomputable def outputLaw (h : M.IsPPT) (x : List Bool) : PMF (List Bool) :=
  let f := fun r ↦ (M.run x r (h.choose.eval x.length)).output
  haveI : IsProbabilityMeasure (tapeLaw.map f) :=
    (Measure.isProbabilityMeasure_map_iff (M.measurable_run_output ..).aemeasurable).2 inferInstance
  (tapeLaw.map f).toPMF

/-- **Output probabilities at any valid time bound.** Let $M$ be a uniform probabilistic
polynomial-time machine, and let $T$ be any worst-case running-time bound for $M$, not necessarily
a polynomial. On every input $x$, the probability of a word $y$ under the output distribution of
$M$ is the probability, under the law of the random tape, that the output after $T(|x|)$
transitions is $y$.

Source: derived here. -/
theorem outputLaw_apply (h : M.IsPPT) {T : ℕ → ℕ} (hT : M.RunsInTime T) (x y : List Bool) :
    M.outputLaw h x y = tapeLaw {r | (M.run x r (T x.length)).output = y} := by
  rw [outputLaw, Measure.toPMF_apply, Measure.map_apply (M.measurable_run_output ..)
    (measurableSet_singleton y)]
  congr 1
  ext r
  change (M.run x r _).output = y ↔ (M.run x r _).output = y
  have hp := h.choose_spec x r
  have ht := hT x r
  rcases le_total (h.choose.eval x.length) (T x.length) with hle | hle
  · rw [show M.run x r (T x.length) = M.run x r (h.choose.eval x.length) from
      _root_.Turing.MultiTapeTM.runFrom_eq_of_halt _ _ hle hp]
  · rw [show M.run x r (h.choose.eval x.length) = M.run x r (T x.length) from
      _root_.Turing.MultiTapeTM.runFrom_eq_of_halt _ _ hle ht]

end RandomTapeTM
end Cslib.Turing
