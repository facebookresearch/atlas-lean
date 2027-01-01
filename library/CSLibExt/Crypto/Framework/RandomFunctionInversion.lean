/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.MonteCarlo
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Crypto.Framework.Oracle
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finsupp.Encodable
import MathlibExt.MeasureTheory.Measure.InfinitePiSplit

/-!
# Inverting a random function on a uniform target

Draw a length-preserving function `f` on bitstrings with independent uniform values. An algorithm
with oracle access to `f` receives a target `Y` and tries to output a bitstring that `f` maps to
`Y`. For a fixed target of length `n`, an algorithm that asks at most `q` queries succeeds with
probability at most `(q + 1) / 2 ^ n` over `f`. Markov's inequality and the Borel–Cantelli lemma
turn this into a statement about single functions: for almost every `f` and every probabilistic
polynomial-time oracle machine there is a polynomial `p` such that the machine inverts `f` on a
uniform target of length `n` with probability at most `p n / 2 ^ n`, for every `n`.

* `LengthPreservingFunction`, `applyWord`: length-preserving functions, and their action on
  bitstrings of all lengths.
* `uniformLengthPreserving`: the law of the random function.
* `uniformLengthPreserving_inverts_le`: the query bound for a fixed target.
* `PPTOracleMachine`, `PPTOracleMachine.run`: probabilistic polynomial-time oracle machines.
* `inversionProb`: the probability of inverting a fixed function on a uniform target.
* `ae_exists_polynomial_inversionProb_le`: the theorem for almost every function.

## The machine model

A probabilistic oracle machine is represented as `Cslib.Complexity.Classes.evalOracle` represents a
deterministic one, by the functions that compute the next query and the output from the input and
the history of queries and answers. Here each of the two functions is computed by a finite
random-tape machine (`RandomTapeTM`) satisfying `RandomTapeTM.IsPPT`, and both read the same random
tape in every run. The reason for this choice is that a machine with an oracle tape and a random
tape can be run again from the start, on the same input and random tape and with the answers to its
earlier queries read from the history, to find its next query or its output. No machine with an
oracle tape is formalized here.

## References

* S. Rudich, *Limits on the Provable Consequences of One-way Functions*, PhD dissertation,
  University of California, Berkeley, 1988, §§6.1–6.2 (pp. 10–12) (not read; unverified).
-/

@[expose] public section

namespace Cslib.Crypto.Framework

open MeasureTheory Cslib.Turing Cslib.Complexity.Classes
open MetaMathlibExt.BitstringEncoding
open scoped ENNReal

/-! ### Random length-preserving functions -/

/-- **Length-preserving functions on bitstrings.** A length-preserving function assigns to every
finite bitstring $x$ a bitstring of the same length $|x|$, given by its bits at the positions
$0, \dots, |x| - 1$.

Source: derived here. -/
abbrev LengthPreservingFunction := (x : List Bool) → Fin x.length → Bool

/-- **Value of a length-preserving function.** For a length-preserving function $f$ and a finite
bitstring $x$, the value $f(x)$ as a finite bitstring, whose bits in order are those that $f$
assigns to $x$. This makes $f$ a function from finite bitstrings to finite bitstrings, which can
serve as an oracle.

Source: derived here. -/
def applyWord (f : LengthPreservingFunction) (x : List Bool) : List Bool := List.ofFn (f x)

/-- **Random length-preserving function.** The law of a length-preserving function $f$ on finite
bitstrings whose values $f(x)$, for all finite bitstrings $x$, are independent, each uniform among
the bitstrings of length $|x|$: the product over all $x$ of the uniform laws on the bitstrings of
length $|x|$.

Source: S. Rudich, *Limits on the Provable Consequences of One-way Functions*, PhD dissertation,
University of California, Berkeley, 1988, §6.1 (p. 10) (not read; unverified). -/
noncomputable def uniformLengthPreserving : Measure LengthPreservingFunction :=
  Measure.infinitePi fun x => (PMF.uniformFintype (Fin x.length → Bool)).toMeasure

-- The law of the random function is a probability measure.
instance instIsProbabilityMeasureUniformLengthPreserving :
    IsProbabilityMeasure uniformLengthPreserving := by
  unfold uniformLengthPreserving; infer_instance

/-! ### The query bound -/

section QueryBound

-- The value at `x` is independent of an event that does not depend on it.
private theorem measure_apply_mem_inter (x : List Bool) (B : Set (Fin x.length → Bool))
    {E : Set LengthPreservingFunction} (h : ∀ f z, Function.update f x z ∈ E ↔ f ∈ E) :
    uniformLengthPreserving ({f | f x ∈ B} ∩ E) =
      uniformLengthPreserving {f | f x ∈ B} * uniformLengthPreserving E := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun x : List Bool => Fin x.length → Bool) (· = x)
  have he := MeasurePreserving.mk e.measurable (Measure.infinitePi_map_piEquivPiSubtypeProd
    (fun x : List Bool => (PMF.uniformFintype (Fin x.length → Bool)).toMeasure) (· = x))
  let S₁ : Set (∀ i : {i // i = x}, Fin i.1.length → Bool) := {g | g ⟨x, rfl⟩ ∈ B}
  let S₂ : Set (∀ i : {i // ¬i = x}, Fin i.1.length → Bool) :=
    {g | e.symm ((e fun _ _ => false).1, g) ∈ E}
  have h₁ : {f : LengthPreservingFunction | f x ∈ B} = e ⁻¹' (S₁ ×ˢ Set.univ) := by
    ext f
    simp [S₁, e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  have h₂ : E = e ⁻¹' (Set.univ ×ˢ S₂) := by
    ext f
    have hu : e.symm ((e fun _ _ => false).1, (e f).2) = Function.update f x fun _ => false := by
      funext i
      by_cases hi : i = x
      · subst hi
        simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
      · simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi]
    simp [S₂, hu, h]
  rw [h₁, h₂, ← Set.preimage_inter, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter,
    uniformLengthPreserving, he.measure_preimage_equiv, he.measure_preimage_equiv,
    he.measure_preimage_equiv, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

private theorem measure_apply_mem (x : List Bool) (B : Set (Fin x.length → Bool)) :
    uniformLengthPreserving {f | f x ∈ B} =
      (PMF.uniformFintype (Fin x.length → Bool)).toMeasure B := by
  rw [← Measure.infinitePi_map_eval
    (fun x : List Bool => (PMF.uniformFintype (Fin x.length → Bool)).toMeasure) x,
    Measure.map_apply (measurable_pi_apply x) .of_discrete]
  rfl

private theorem measure_applyWord_eq_le (x : List Bool) {n : ℕ} (y : Fin n → Bool) :
    uniformLengthPreserving {f | applyWord f x = List.ofFn y} ≤ (2 ^ n)⁻¹ := by
  by_cases hx : x.length = n
  · subst hx
    have h : {f | applyWord f x = List.ofFn y} = {f | f x ∈ ({y} : Set _)} := by
      ext f
      simp [applyWord]
    rw [h, measure_apply_mem, PMF.toMeasure_apply_singleton _ _ .of_discrete]
    simp
  · have h : {f | applyWord f x = List.ofFn y} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun f hf => hx ?_
      simpa [applyWord] using congrArg List.length hf
    simp [h]

-- The function that agrees with `g` on the finite set `S` of answered queries and with `f` off it.
private def patch (S : Finset (List Bool)) (g f : LengthPreservingFunction) :
    LengthPreservingFunction := S.piecewise g f

private theorem applyWord_patch_of_mem {S : Finset (List Bool)} {x : List Bool} (hx : x ∈ S)
    (g f : LengthPreservingFunction) : applyWord (patch S g f) x = applyWord g x := by
  simp only [applyWord, patch, Finset.piecewise, hx, ite_true]

private theorem applyWord_patch_of_notMem {S : Finset (List Bool)} {x : List Bool} (hx : x ∉ S)
    (g f : LengthPreservingFunction) : applyWord (patch S g f) x = applyWord f x := by
  simp only [applyWord, patch, Finset.piecewise, hx, ite_false]

private theorem patch_insert {S : Finset (List Bool)} {x : List Bool} (hx : x ∉ S)
    (g f : LengthPreservingFunction) :
    patch (insert x S) (Function.update g x (f x)) f = patch S g f := by
  funext i
  by_cases hi : i = x
  · subst hi
    simp [patch, hx]
  · by_cases hS : i ∈ S <;> simp [patch, Finset.piecewise, hi, hS]

private theorem patch_insert_update (S : Finset (List Bool)) (x : List Bool)
    (g f : LengthPreservingFunction) (z : Fin x.length → Bool) :
    patch (insert x S) g (Function.update f x z) = patch (insert x S) g f := by
  funext i
  by_cases hi : i = x
  · subst hi
    simp [patch]
  · by_cases hS : i ∈ S <;> simp [patch, Finset.piecewise, hi, hS]

-- The algorithm `A` with the oracle `f` outputs a word that `f` maps to `y`.
private def Inverts {n : ℕ} (y : Fin n → Bool) (A : OracleComp (List Bool) (List Bool) (List Bool))
    (f : LengthPreservingFunction) : Prop :=
  applyWord f (OracleComp.run (applyWord f) A) = List.ofFn y

-- Induction on the algorithm. The answers to the queries in `S` are already fixed by `g`, and none
-- of them is the target. A new query is answered by the target with probability at most `2 ^ (-n)`.
-- For every other answer `a`, fix it: the rest of the run no longer depends on `f x`.
private theorem measure_inverts_patch_le {n : ℕ} (y : Fin n → Bool) :
    ∀ (A : OracleComp (List Bool) (List Bool) (List Bool)) (q : ℕ), FreeM.IsQueryBounded q A →
      ∀ (S : Finset (List Bool)) (g : LengthPreservingFunction),
        (∀ x ∈ S, applyWord g x ≠ List.ofFn y) →
          uniformLengthPreserving {f | Inverts y A (patch S g f)} ≤ (q + 1) * (2 ^ n)⁻¹
  | .pure x, q, _, S, g, hg => by
    change uniformLengthPreserving {f | applyWord (patch S g f) x = List.ofFn y} ≤ _
    by_cases hx : x ∈ S
    · simp [applyWord_patch_of_mem hx, hg x hx]
    · simp only [applyWord_patch_of_notMem hx]
      exact (measure_applyWord_eq_le x y).trans (le_mul_of_one_le_left zero_le (by simp))
  | .liftBind _ _, 0, hA, _, _, _ => hA.elim
  | .liftBind x k, q + 1, hA, S, g, hg => by
    change uniformLengthPreserving
      {f | Inverts y (k (applyWord (patch S g f) x)) (patch S g f)} ≤ _
    by_cases hx : x ∈ S
    · simp only [applyWord_patch_of_mem hx]
      refine (measure_inverts_patch_le y _ q (hA _) S g hg).trans ?_
      gcongr
      simp
    simp only [applyWord_patch_of_notMem hx]
    let E (a : Fin x.length → Bool) : Set LengthPreservingFunction :=
      {f | Inverts y (k (List.ofFn a)) (patch (insert x S) (Function.update g x a) f)}
    let good : Finset (Fin x.length → Bool) := {a | List.ofFn a ≠ List.ofFn y}
    have hsub : {f | Inverts y (k (applyWord f x)) (patch S g f)} ⊆
        {f | applyWord f x = List.ofFn y} ∪ ⋃ a ∈ good, {f | f x ∈ ({a} : Set _)} ∩ E a := by
      intro f hf
      by_cases hy : applyWord f x = List.ofFn y
      · exact .inl hy
      · refine .inr (Set.mem_iUnion₂.mpr ⟨f x, by simpa [good, applyWord] using hy, rfl, ?_⟩)
        change Inverts y (k (applyWord f x)) (patch _ _ f)
        rwa [patch_insert hx]
    have hE (a : Fin x.length → Bool) (ha : a ∈ good) :
        uniformLengthPreserving ({f | f x ∈ ({a} : Set _)} ∩ E a) ≤
          (PMF.uniformFintype (Fin x.length → Bool)).toMeasure {a} * ((q + 1) * (2 ^ n)⁻¹) := by
      rw [measure_apply_mem_inter x {a} fun f z => by
        simp only [E, Set.mem_ofPred_eq, patch_insert_update], measure_apply_mem]
      gcongr
      refine measure_inverts_patch_le y _ q (hA _) _ _ fun z hz => ?_
      by_cases hzx : z = x
      · subst hzx
        simpa [applyWord, good] using ha
      · simpa [applyWord, hzx] using hg z ((Finset.mem_insert.mp hz).resolve_left hzx)
    calc _ ≤ _ := measure_mono hsub
      _ ≤ (2 ^ n)⁻¹ + ∑ a ∈ good, (PMF.uniformFintype (Fin x.length → Bool)).toMeasure {a} *
            ((q + 1) * (2 ^ n)⁻¹) :=
        (measure_union_le _ _).trans (add_le_add (measure_applyWord_eq_le x y)
          ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hE)))
      _ ≤ (2 ^ n)⁻¹ + 1 * ((q + 1) * (2 ^ n)⁻¹) := by
        rw [← Finset.sum_mul, sum_measure_singleton]
        gcongr
        exact prob_le_one
      _ = ((q + 1 : ℕ) + 1) * (2 ^ n)⁻¹ := by push_cast; ring

/-- **Query bound for inverting a random function.** Let $f$ be a random length-preserving function
on finite bitstrings, with independent values $f(x)$, each uniform among the bitstrings of length
$|x|$. Fix a bitstring $y$ of length $n$ and a deterministic adaptive oracle algorithm $A$ whose
queries, answers and output are finite bitstrings and which asks at most $q$ queries, whatever the
answers. The probability over $f$ that $A$, run with the oracle $f$, outputs a bitstring $z$ with
$f(z) = y$ is at most $(q + 1) / 2^n$. The algorithm may depend on $y$, its local computation is not
restricted, its queries and its output may have any length, and the output need not be one of the
queries.

Source: derived here. -/
theorem uniformLengthPreserving_inverts_le {n q : ℕ} (y : Fin n → Bool)
    {A : OracleComp (List Bool) (List Bool) (List Bool)} (hA : FreeM.IsQueryBounded q A) :
    uniformLengthPreserving {f | applyWord f (OracleComp.run (applyWord f) A) = List.ofFn y} ≤
      (q + 1) / 2 ^ n := by
  simpa [Inverts, patch, ENNReal.div_eq_inv_mul, mul_comm] using
    measure_inverts_patch_le y A q hA ∅ (fun _ _ => false) (by simp)

end QueryBound

/-! ### Oracle machines with a random tape -/

/-- **Probabilistic polynomial-time oracle machine.** Such a machine consists of two finite
random-tape machines, the query machine and the output machine, each with any numbers of work tapes
and control states and each probabilistic polynomial-time, and of two polynomials with
natural-number coefficients. In a run (`PPTOracleMachine.run`) the machines compute the next query
and the output from the input and the history of queries and answers so far. At the length of the
input, one polynomial bounds the number of queries and the other the length of each query.

Source: derived here, as the probabilistic form of the oracle machines of
`Cslib.Complexity.Classes.evalOracle`. -/
structure PPTOracleMachine where
  /-- The number of ordinary work tapes of the query machine. -/
  queryTapes : ℕ
  /-- The number of control states of the query machine. -/
  queryStates : ℕ
  /-- The finite random-tape machine that computes the next query. -/
  queryMachine : RandomTapeTM queryTapes queryStates
  /-- The query machine is probabilistic polynomial-time. -/
  isPPT_queryMachine : queryMachine.IsPPT
  /-- The number of ordinary work tapes of the output machine. -/
  outputTapes : ℕ
  /-- The number of control states of the output machine. -/
  outputStates : ℕ
  /-- The finite random-tape machine that computes the output. -/
  outputMachine : RandomTapeTM outputTapes outputStates
  /-- The output machine is probabilistic polynomial-time. -/
  isPPT_outputMachine : outputMachine.IsPPT
  /-- The polynomial in the input length that bounds the number of queries. -/
  queryCount : Polynomial ℕ
  /-- The polynomial in the input length that bounds the length of each query. -/
  queryLength : Polynomial ℕ

/-- **Output of an oracle machine with a fixed oracle and a fixed random tape.** Let $T$ be a
probabilistic polynomial-time oracle machine with query bound $p$ and query length bound $\ell$,
let $H$ be a function from finite bitstrings to finite bitstrings, $x$ a finite bitstring and $r$ an
assignment of bits to the cells of a random tape indexed by the integers. The output
$T^H(x; r)$ is computed as follows. Starting from the empty history $h$, repeat $p(|x|)$ times: run
the query machine with random tape $r$ on the canonical binary encoding of $(x, h)$ until it halts,
and let $u$ be its output word; if $|u| \le \ell(|x|)$, append $(u, H(u))$ to $h$, and otherwise
skip all remaining rounds. Then $T^H(x; r)$ is the output word of the output machine, run with
random tape $r$ on the canonical binary encoding of $(x, h)$ until it halts. The tape $r$ is the
same in every run. Both machines are probabilistic polynomial-time, so every run halts.

Source: derived here, as the probabilistic form of the oracle machines of
`Cslib.Complexity.Classes.evalOracle`. -/
noncomputable def PPTOracleMachine.run (T : PPTOracleMachine) (H : List Bool → List Bool)
    (x : List Bool) (r : ℤ → Bool) : List Bool :=
  evalOracle (T.queryLength.eval x.length)
    (fun p => ((T.queryMachine.outcome (bitEncode p) r).map Prod.snd).getD [])
    (fun p => ((T.outputMachine.outcome (bitEncode p) r).map Prod.snd).getD [])
    H x (T.queryCount.eval x.length) []

section Machines

-- The oracle algorithm that `evalOracle` runs.
private def algorithm (cap : ℕ) (next final : List Bool × List (List Bool × List Bool) → List Bool)
    (x : List Bool) : ℕ → List (List Bool × List Bool) →
      OracleComp (List Bool) (List Bool) (List Bool)
  | 0, h => .pure (final (x, h))
  | k + 1, h => if (next (x, h)).length ≤ cap then
      .liftBind (next (x, h)) fun a => algorithm cap next final x k (h ++ [(next (x, h), a)])
    else .pure (final (x, h))

private theorem run_algorithm (cap : ℕ)
    (next final : List Bool × List (List Bool × List Bool) → List Bool)
    (H : List Bool → List Bool) (x : List Bool) (k : ℕ) (h : List (List Bool × List Bool)) :
    (algorithm cap next final x k h).run H = evalOracle cap next final H x k h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    by_cases hc : (next (x, h)).length ≤ cap
    · simp only [algorithm, evalOracle, hc, ite_true]
      exact ih _
    · simp only [algorithm, evalOracle, hc, ite_false, OracleComp.run]

private theorem isQueryBounded_algorithm (cap : ℕ)
    (next final : List Bool × List (List Bool × List Bool) → List Bool)
    (x : List Bool) (k : ℕ) (h : List (List Bool × List Bool)) :
    FreeM.IsQueryBounded k (algorithm cap next final x k h) := by
  induction k generalizing h with
  | zero => trivial
  | succ k ih =>
    by_cases hc : (next (x, h)).length ≤ cap
    · simpa only [algorithm, hc, ite_true] using FreeM.isQueryBounded_liftBind fun a => ih _
    · simp only [algorithm, hc, ite_false]
      exact FreeM.isQueryBounded_pure _ _

private instance instCountableRandomTapeTM (k s : ℕ) : Countable (RandomTapeTM k s) := by
  have : Countable (Turing.Action (k + 1) Bool (Fin s)) := by
    refine Function.Injective.countable
      (f := fun a : Turing.Action (k + 1) Bool (Fin s) =>
        (a.inputTape, a.workTapes, a.output, a.state)) ?_
    rintro ⟨⟩ ⟨⟩ h
    simp_all
  refine Function.Injective.countable
    (f := fun M : RandomTapeTM k s => (M.start, M.transition)) ?_
  rintro ⟨⟩ ⟨⟩ h
  simp_all

private instance instCountablePPTOracleMachine : Countable PPTOracleMachine := by
  have : Countable (Polynomial ℕ) :=
    Function.Injective.countable (AddMonoidAlgebra.coeff_injective (R := ℕ) (M := ℕ))
  refine Function.Injective.countable (f := fun T : PPTOracleMachine =>
    ((⟨_, _, T.queryMachine⟩ : Σ k s, RandomTapeTM k s),
      (⟨_, _, T.outputMachine⟩ : Σ k s, RandomTapeTM k s), T.queryCount, T.queryLength)) ?_
  rintro ⟨⟩ ⟨⟩ h
  simp only [Prod.mk.injEq, Sigma.mk.injEq] at h
  obtain ⟨⟨rfl, h₁⟩, ⟨rfl, h₂⟩, rfl, rfl⟩ := h
  obtain ⟨rfl, h₁⟩ := Sigma.mk.injEq _ _ _ _ ▸ eq_of_heq h₁
  obtain ⟨rfl, h₂⟩ := Sigma.mk.injEq _ _ _ _ ▸ eq_of_heq h₂
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  rfl

-- Words form a countable discrete space.
@[instance_reducible]
private def wordMeasurableSpace : MeasurableSpace (List Bool) := ⊤

attribute [local instance] wordMeasurableSpace

private noncomputable def answer {k s : ℕ} (M : RandomTapeTM k s) (x : List Bool)
    (r : ℤ → Bool) : List Bool := ((M.outcome x r).map Prod.snd).getD []

private theorem measurable_answer {k s : ℕ} (M : RandomTapeTM k s) (x : List Bool) :
    Measurable (answer M x) :=
  Measurable.comp (mβ := ⊤) (g := fun o : Option (ℕ × List Bool) => (o.map Prod.snd).getD [])
    measurable_from_top (M.measurable_outcome x)

-- A family of measurable functions indexed by a countable type, at a measurable index.
private theorem measurable_bind {Ω α β : Type*} [MeasurableSpace Ω] [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] {f : Ω → α}
    {g : α → Ω → β} (hf : Measurable f) (hg : ∀ x, Measurable (g x)) :
    Measurable fun ω => g (f ω) ω :=
  (measurable_from_prod_countable_right (f := fun p : α × Ω => g p.1 p.2) hg).comp
    (hf.prodMk measurable_id)

private theorem measurableSet_word (x w : List Bool) :
    MeasurableSet {f : LengthPreservingFunction | applyWord f x = w} :=
  (MeasurableSet.of_discrete (s := {z | List.ofFn z = w})).preimage (measurable_pi_apply x)

private theorem measurable_word (x : List Bool) :
    Measurable fun f : LengthPreservingFunction => applyWord f x :=
  measurable_to_countable' fun w => measurableSet_word x w

private theorem measurable_evalOracle (cap : ℕ)
    {next final : (ℤ → Bool) → List Bool × List (List Bool × List Bool) → List Bool}
    (hn : ∀ p, Measurable fun r => next r p) (hd : ∀ p, Measurable fun r => final r p)
    (x : List Bool) (k : ℕ) (h : List (List Bool × List Bool)) :
    Measurable fun p : LengthPreservingFunction × (ℤ → Bool) =>
      evalOracle cap (next p.2) (final p.2) (applyWord p.1) x k h := by
  induction k generalizing h with
  | zero => exact (hd _).comp measurable_snd
  | succ k ih =>
    refine measurable_bind (g := fun u p => if u.length ≤ cap then
      evalOracle cap (next p.2) (final p.2) (applyWord p.1) x k (h ++ [(u, applyWord p.1 u)])
        else final p.2 (x, h)) ((hn (x, h)).comp measurable_snd) fun u => ?_
    by_cases hu : u.length ≤ cap
    · simp only [hu, ite_true]
      exact measurable_bind (g := fun a p =>
        evalOracle cap (next p.2) (final p.2) (applyWord p.1) x k (h ++ [(u, a)]))
        ((measurable_word u).comp measurable_fst) fun a => ih _
    · simp only [hu, ite_false]
      exact (hd _).comp measurable_snd

end Machines

/-! ### Inversion by an oracle machine -/

/-- **Probability of inverting a length-preserving function on a uniform target.** Let $T$ be a
probabilistic polynomial-time oracle machine, $f$ a length-preserving function on finite bitstrings
and $n$ a natural number. This is the probability
$$\Pr_{Y, r}\bigl[f(T^f(Y; r)) = Y\bigr]$$
that $T$, given the target $Y$ as its input and $f$ as its oracle, outputs a bitstring that $f$ maps
to $Y$. The function $f$ is fixed. The target $Y$ is uniform among the bitstrings of length $n$, and
it is independent of the random tape $r$, whose cells, indexed by the integers, hold independent
fair bits. The target is not obtained by applying $f$ to a uniform input.

Source: S. Rudich, *Limits on the Provable Consequences of One-way Functions*, PhD dissertation,
University of California, Berkeley, 1988, §6.2, just before Lemma 6.3 (pp. 10–12)
(not read; unverified). -/
noncomputable def inversionProb (T : PPTOracleMachine) (f : LengthPreservingFunction) (n : ℕ) : ℝ :=
  ((PMF.uniformFintype (Fin n → Bool)).toMeasure.prod RandomTapeTM.tapeLaw).real
    {z | applyWord f (T.run (applyWord f) (List.ofFn z.1) z.2) = List.ofFn z.1}

section Inversion

attribute [local instance] wordMeasurableSpace

private theorem measurable_run (T : PPTOracleMachine) (x : List Bool) :
    Measurable fun p : LengthPreservingFunction × (ℤ → Bool) => T.run (applyWord p.1) x p.2 :=
  measurable_evalOracle _ (fun _ => measurable_answer _ _) (fun _ => measurable_answer _ _) _ _ _

-- The value of `inversionProb T f n` as an extended nonnegative real number.
private noncomputable def success (T : PPTOracleMachine) (n : ℕ) (f : LengthPreservingFunction) :
    ℝ≥0∞ :=
  ((PMF.uniformFintype (Fin n → Bool)).toMeasure.prod RandomTapeTM.tapeLaw)
    {z | applyWord f (T.run (applyWord f) (List.ofFn z.1) z.2) = List.ofFn z.1}

private theorem measurableSet_inverts (T : PPTOracleMachine) (n : ℕ) :
    MeasurableSet {p : LengthPreservingFunction × (Fin n → Bool) × (ℤ → Bool) |
      applyWord p.1 (T.run (applyWord p.1) (List.ofFn p.2.1) p.2.2) = List.ofFn p.2.1} := by
  refine measurableSet_eq_fun ?_
    ((measurable_of_finite fun y : Fin n → Bool => List.ofFn y).comp measurable_snd.fst)
  refine measurable_bind (g := fun u (p : LengthPreservingFunction × (Fin n → Bool) × (ℤ → Bool)) =>
    applyWord p.1 u) ?_ fun u => (measurable_word u).comp measurable_fst
  exact measurable_bind (g := fun y (p : LengthPreservingFunction × (Fin n → Bool) × (ℤ → Bool)) =>
    T.run (applyWord p.1) (List.ofFn y) p.2.2) measurable_snd.fst
    fun y => (measurable_run T _).comp (measurable_fst.prodMk measurable_snd.snd)

-- The average over the function: for each target and random tape the query bound applies.
private theorem lintegral_success_le (T : PPTOracleMachine) (n : ℕ) :
    ∫⁻ f, success T n f ∂uniformLengthPreserving ≤ (T.queryCount.eval n + 1) / 2 ^ n := by
  have hm := measurableSet_inverts T n
  calc _ = _ := (Measure.prod_apply hm).symm
    _ = _ := Measure.prod_apply_symm hm
    _ ≤ ∫⁻ _, (T.queryCount.eval n + 1) / 2 ^ n ∂_ := by
      refine lintegral_mono fun z => ?_
      have h := uniformLengthPreserving_inverts_le z.1 (isQueryBounded_algorithm
        (T.queryLength.eval (List.ofFn z.1).length)
        (fun p => answer T.queryMachine (bitEncode p) z.2)
        (fun p => answer T.outputMachine (bitEncode p) z.2) (List.ofFn z.1)
        (T.queryCount.eval (List.ofFn z.1).length) [])
      simp only [run_algorithm] at h
      exact h.trans_eq (by rw [List.length_ofFn])
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

-- Markov's inequality.
private theorem measure_success_ge_le (T : PPTOracleMachine) (n : ℕ) :
    uniformLengthPreserving {f | ((n : ℝ≥0∞) + 1) ^ 2 * ((T.queryCount.eval n + 1) / 2 ^ n) ≤
      success T n f} ≤ (((n : ℝ≥0∞) + 1) ^ 2)⁻¹ := by
  let b : ℝ≥0∞ := (T.queryCount.eval n + 1) / 2 ^ n
  have hb : b ≠ 0 := by simp [b]
  have hb' : b ≠ ∞ := by finiteness
  have hm : Measurable (success T n) := measurable_measure_prodMk_left (measurableSet_inverts T n)
  have h := (mul_meas_ge_le_lintegral hm ((n + 1) ^ 2 * b)).trans (lintegral_success_le T n)
  rw [ENNReal.le_inv_iff_mul_le, ← ENNReal.mul_le_mul_iff_left hb hb', one_mul]
  exact le_of_eq_of_le (by ring) h

/-- **Inverting a random function on a uniform target.** Draw a length-preserving function $f$ on
finite bitstrings by choosing each $f(x)$ independently and uniformly among the bitstrings of
length $|x|$. With probability one over $f$, for every probabilistic polynomial-time oracle machine
$T$ there is a polynomial $p$ with natural-number coefficients such that, for every natural number
$n$,
$$\Pr_{Y, r}\bigl[f(T^f(Y; r)) = Y\bigr] \le \frac{p(n)}{2^n}.$$
Here $T^f(Y; r)$ is the output of $T$ on input $Y$ with random tape $r$ and forward access to $f$ as
its oracle, $Y$ is uniform among the bitstrings of length $n$, and $r$ is independent of $Y$ and
consists of independent fair bits. The probability holds $f$ fixed, and $p$ may depend on $f$ and
$T$. The target $Y$ is drawn uniformly, not by applying $f$ to a uniform input.

Source: S. Rudich, *Limits on the Provable Consequences of One-way Functions*, PhD dissertation,
University of California, Berkeley, 1988, §6.1 (p. 10) for the distribution and access to the
function; §6.2, Lemmas 6.1–6.3 and Theorem 6.1 (pp. 10–12) (not read; unverified). The
representation of the machines is introduced here. -/
theorem ae_exists_polynomial_inversionProb_le :
    ∀ᵐ f ∂uniformLengthPreserving, ∀ T : PPTOracleMachine, ∃ p : Polynomial ℕ, ∀ n : ℕ,
      inversionProb T f n ≤ p.eval n / 2 ^ n := by
  rw [ae_all_iff]
  intro T
  have hs : ∑' n : ℕ, (((n : ℝ≥0∞) + 1) ^ 2)⁻¹ ≠ ∞ := by
    have h := ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)).tsum_ofReal_ne_top
    convert h using 4 with n
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)]
    norm_cast
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top hs
    (tsum_le_tsum (measure_success_ge_le T)))] with f hf
  -- From some length on the bound of Markov's inequality holds; `2 ^ N` covers the shorter lengths.
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hf
  refine ⟨(Polynomial.X + 1) ^ 2 * (T.queryCount + 1) + Polynomial.C (2 ^ N), fun n => ?_⟩
  have h : success T n f ≤
      (((n + 1) ^ 2 * (T.queryCount.eval n + 1) + 2 ^ N : ℕ) : ℝ≥0∞) / 2 ^ n := by
    rcases le_or_gt N n with hn | hn
    · refine (not_le.mp (hN n hn)).le.trans ?_
      rw [← mul_div_assoc]
      gcongr
      push_cast
      exact le_self_add
    · refine prob_le_one.trans ?_
      rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]
      push_cast
      exact (pow_le_pow_right₀ one_le_two hn.le).trans le_add_self
  refine (ENNReal.toReal_mono (by finiteness) h).trans_eq ?_
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast]
  simp

end Inversion

end Cslib.Crypto.Framework
