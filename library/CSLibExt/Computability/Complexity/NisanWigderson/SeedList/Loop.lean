/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.TuringMachine.Iteration
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
public import CSLibExt.Complexity.KeyTheorems.PHCollapse
public import CSLibExt.Computability.Complexity.BoolClosure

/-!
# Polynomial-time loops on raw bit strings

A general tool for proving that a function on bit strings is polynomial-time without writing a
Turing machine, built on
`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate_of_length_bound`.

* `Cslib.Complexity.NisanWigderson.SeedList.polyRunLoop`: for polynomial-time maps $g$, $F$ and
  $B$ on raw bit strings, the loop that applies $g$ to $s$ exactly $|F(s)|$ times, skipping any
  application that would make the value longer than $B(s)$, is polynomial-time. With
  `runLoop_eq_iterate` it computes $g^{|F(s)|}(s)$ whenever no value of the run exceeds $|B(s)|$.

Records of several bit strings are stored as the concatenation of their self-delimiting forms
(`pk`), with field projections `fld`; `polyPk` builds records from polynomial-time fields.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§1.5,
  Definition 1.20)][arora2007complexity]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.SeedList

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

set_option autoImplicit false

/-! ### Basic maps -/

/-- **The identity is polynomial-time.** The identity map on bit strings is polynomial-time. -/
theorem polyId : IsPolyTime (fun x : List Bool => x) := ⟨Turing.idComputableInPolyTime _⟩

/-- **One-bit outputs.** If the test $g$ on bit strings is polynomial-time, so is
$x \mapsto [g(x)]$. -/
theorem polyBit {g : List Bool → Bool} (hg : IsPolyTime g) : IsPolyTime (fun x => [g x]) :=
  hg.comp isPolyTime_singleton

/-- **Comparing lengths is polynomial-time.** For polynomial-time maps $f$ and $g$ on bit strings,
the test $|f(x)| \le |g(x)|$ is polynomial-time. -/
theorem polyLenLe {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => decide ((f x).length ≤ (g x).length)) :=
  (polyPair hg hf).comp polyLengthLe

/-- **Choice by a polynomial-time proposition.** If the test $p(x)$ is polynomial-time and so
are $f$ and $h$, then so is $x \mapsto f(x)$ when $p(x)$ holds and $h(x)$ otherwise. -/
theorem polyIteP {p : List Bool → Prop} [DecidablePred p] {f h : List Bool → List Bool}
    (hp : IsPolyTime fun x => decide (p x)) (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => if p x then f x else h x) := by
  simpa using polyIte hp hf hh

/-- **Emptiness test.** If $f$ is polynomial-time, so is the test whether $f(x)$ is empty. -/
theorem polyEmpty {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).isEmpty) :=
  hf.comp polyIsEmpty

/-! ### Records of bit strings -/

/-- **Record of bit strings.** The concatenation of the self-delimiting forms of the entries of a
list of bit strings. -/
def pk (l : List (List Bool)) : List Bool := (l.map delimit).flatten

/-- **Field of a record.** Field $i$ of a bit string $s$: the payload of the first frame after
skipping $i$ frames. On a record `pk l` it is entry $i$ of $l$, or empty past the end. -/
def fld (i : ℕ) (s : List Bool) : List Bool := firstFrame (afterFrame^[i] s)

/-- **The empty record.** The record of no fields is empty. -/
@[simp] theorem pk_nil : pk [] = [] := rfl

/-- **Record of a cons.** The record of $a :: l$ is the self-delimiting form of $a$ followed by the
record of $l$. -/
theorem pk_cons (a : List Bool) (l : List (List Bool)) :
    pk (a :: l) = delimit a ++ pk l := rfl

/-- **Record of an append.** The record of $l \mathbin{+\!\!+} l'$ is the record of $l$ followed by
the record of $l'$. -/
theorem pk_append (l l' : List (List Bool)) : pk (l ++ l') = pk l ++ pk l' := by
  simp [pk]

/-- **Length of a record.** The record of $a_1, \dots, a_k$ has length $\sum_i (2|a_i| + 1)$. -/
theorem length_pk (l : List (List Bool)) :
    (pk l).length = (l.map fun a => 2 * a.length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [pk_cons, ih]

/-- **Fields of a record.** Field $i$ of the record of $l$ is entry $i$ of $l$, or empty past the
end. -/
@[simp] theorem fld_pk (i : ℕ) (l : List (List Bool)) : fld i (pk l) = l.getD i [] := by
  induction l generalizing i with
  | nil =>
    have h : ∀ j : ℕ, afterFrame^[j] [] = [] := fun j =>
      Function.iterate_fixed afterFrame_nil j
    simp [fld, h]
  | cons a l ih =>
    cases i with
    | zero => simp [fld, pk_cons]
    | succ i =>
      have := ih i
      simp only [fld, Function.iterate_succ_apply, pk_cons, afterFrame_delimit] at this ⊢
      simpa using this

/-- **Field projections.** Each field projection `fld i` is polynomial-time. -/
theorem polyFld (i : ℕ) : IsPolyTime (fld i) := by
  induction i with
  | zero => exact polyFirstFrame
  | succ i ih =>
    have h : fld (i + 1) = fld i ∘ afterFrame := by
      funext s
      simp [fld, Function.iterate_succ_apply]
    rw [h]
    exact polyAfterFrame.comp ih

/-- **Records of polynomial-time fields are polynomial-time.** For a list of polynomial-time maps
$f_1, \dots, f_k$ on bit strings, the map sending $s$ to the record of $f_1(s), \dots, f_k(s)$ is
polynomial-time. -/
theorem polyPk : ∀ (fs : List (List Bool → List Bool)), (∀ f ∈ fs, IsPolyTime f) →
    IsPolyTime (fun s => pk (fs.map fun f => f s))
  | [], _ => polyConst []
  | f :: fs, h => by
    have hf := h f (by simp)
    have hfs := polyPk fs (fun g hg => h g (by simp [hg]))
    simpa [pk_cons] using polyPack hf hfs

/-! ### Guarded loops -/

/-- **Guarded step.** Apply $g$ to $s$ unless the result would be longer than $b$; in that case
keep $s$. -/
def guardStep (g : List Bool → List Bool) (b s : List Bool) : List Bool :=
  if (g s).length ≤ b.length then g s else s

/-- **Guarded loop.** Apply the guarded step of $g$ with bound $B(s)$ to $s$, $|F(s)|$ times. -/
def runLoop (g F B : List Bool → List Bool) (s : List Bool) : List Bool :=
  (guardStep g (B s))^[(F s).length] s

private theorem length_guardStep (g : List Bool → List Bool) (b s : List Bool) :
    (guardStep g b s).length ≤ max b.length s.length := by
  unfold guardStep
  split_ifs <;> omega

/-- **Length along a guarded loop.** Iterating the guarded step of $g$ with bound $b$ never makes
$s$ longer than $\max(|b|, |s|)$. -/
theorem length_guardStep_iterate (g : List Bool → List Bool) (b : List Bool) :
    ∀ (k : ℕ) (s : List Bool), ((guardStep g b)^[k] s).length ≤ max b.length s.length := by
  intro k
  induction k with
  | zero => intro s; simp
  | succ k ih =>
    intro s
    rw [Function.iterate_succ_apply]
    have h₁ := ih (guardStep g b s)
    have h₂ := length_guardStep g b s
    omega

private theorem guardStep_iterate_eq (g : List Bool → List Bool) (b : List Bool) :
    ∀ (k : ℕ) (s : List Bool), (∀ i < k, (g^[i + 1] s).length ≤ b.length) →
      (guardStep g b)^[k] s = g^[k] s := by
  intro k
  induction k with
  | zero => intro s _; rfl
  | succ k ih =>
    intro s h
    have h0 : guardStep g b s = g s := by
      have := h 0 (by omega)
      simp only [zero_add, Function.iterate_one] at this
      simp [guardStep, this]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h0]
    apply ih
    intro i hi
    have := h (i + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this

/-- **A guarded loop that never hits its bound is plain iteration.** If no value
$g^{i+1}(s)$ with $i < |F(s)|$ is longer than $B(s)$, the guarded loop computes
$g^{|F(s)|}(s)$. -/
theorem runLoop_eq_iterate {g F B : List Bool → List Bool} (s : List Bool)
    (h : ∀ i < (F s).length, (g^[i + 1] s).length ≤ (B s).length) :
    runLoop g F B s = g^[(F s).length] s :=
  guardStep_iterate_eq g (B s) _ s h

-- One step of the machine-level loop on `delimit fuel ++ delimit bound ++ value`.
private def loopStep (g : List Bool → List Bool) (p : List Bool) : List Bool :=
  delimit (firstFrame p).tail ++ (delimit (firstFrame (afterFrame p)) ++
    (if (firstFrame p).isEmpty then afterFrame (afterFrame p)
     else guardStep g (firstFrame (afterFrame p)) (afterFrame (afterFrame p))))

private theorem loopStep_eq (g : List Bool → List Bool) (f b u : List Bool) :
    loopStep g (delimit f ++ (delimit b ++ u)) =
      delimit f.tail ++ (delimit b ++ (if f.isEmpty then u else guardStep g b u)) := by
  simp [loopStep]

private theorem loopStep_iter (g : List Bool → List Bool) (b : List Bool) :
    ∀ (k : ℕ) (f u : List Bool),
      (loopStep g)^[k] (delimit f ++ (delimit b ++ u)) =
        delimit (f.drop k) ++ (delimit b ++ (guardStep g b)^[min k f.length] u) := by
  intro k
  induction k with
  | zero => intro f u; simp
  | succ k ih =>
    intro f u
    rw [Function.iterate_succ_apply, loopStep_eq]
    cases f with
    | nil => simpa using ih [] u
    | cons c f =>
      simp only [List.tail_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [ih, List.drop_succ_cons, List.length_cons,
        show min (k + 1) (f.length + 1) = min k f.length + 1 by omega,
        Function.iterate_succ_apply]

private theorem polyLoopStep {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime (loopStep g) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hb : IsPolyTime fun p => firstFrame (afterFrame p) := hA.comp hF
  have hu : IsPolyTime fun p => afterFrame (afterFrame p) := hA.comp hA
  have hgu : IsPolyTime fun p => g (afterFrame (afterFrame p)) := hu.comp hg
  have hguard : IsPolyTime fun p =>
      guardStep g (firstFrame (afterFrame p)) (afterFrame (afterFrame p)) := by
    unfold guardStep
    exact polyIteP (polyLenLe hgu hb) hgu hu
  unfold loopStep
  exact polyPack (hF.comp polyTail) (polyPack hb (polyIte (polyEmpty hF) hu hguard))

private theorem length_loopStep_iterate (g : List Bool → List Bool) (p : List Bool) (i : ℕ) :
    ((loopStep g)^[i] p).length ≤ 5 * p.length + 2 := by
  cases i with
  | zero => simp; omega
  | succ i =>
    rw [Function.iterate_succ_apply]
    have e : loopStep g p = delimit (firstFrame p).tail ++ (delimit (firstFrame (afterFrame p)) ++
        (if (firstFrame p).isEmpty then afterFrame (afterFrame p)
         else guardStep g (firstFrame (afterFrame p)) (afterFrame (afterFrame p)))) := rfl
    rw [e, loopStep_iter]
    have h₁ := length_frames p
    have h₂ := length_frames (afterFrame p)
    have h₃ := length_guardStep g (firstFrame (afterFrame p)) (afterFrame (afterFrame p))
    have h₄ := length_guardStep_iterate g (firstFrame (afterFrame p))
      (min i (firstFrame p).tail.length)
      (if (firstFrame p).isEmpty then afterFrame (afterFrame p)
       else guardStep g (firstFrame (afterFrame p)) (afterFrame (afterFrame p)))
    have h₅ : (if (firstFrame p).isEmpty then afterFrame (afterFrame p)
        else guardStep g (firstFrame (afterFrame p)) (afterFrame (afterFrame p))).length ≤
        p.length := by
      split_ifs <;> omega
    have h₆ : ((firstFrame p).tail.drop i).length ≤ (firstFrame p).tail.length := by
      rw [List.length_drop]; omega
    have h₇ : (firstFrame p).tail.length ≤ (firstFrame p).length := by simp
    simp only [List.length_append, length_delimit]
    omega

/-- **Guarded loops are polynomial-time.** For polynomial-time maps $g$, $F$ and $B$ on bit
strings, the guarded loop `runLoop g F B`, which applies to $s$ the step of $g$ guarded by the
bound $B(s)$ exactly $|F(s)|$ times, is polynomial-time. -/
theorem polyRunLoop {g F B : List Bool → List Bool} (hg : IsPolyTime g) (hF : IsPolyTime F)
    (hB : IsPolyTime B) : IsPolyTime (runLoop g F B) := by
  have hinit : IsPolyTime fun s => delimit (F s) ++ (delimit (B s) ++ s) :=
    polyPack hF (polyPack hB polyId)
  have hiter := IsPolyTime.iterate_of_length_bound (polyLoopStep hg)
    (Polynomial.C 5 * Polynomial.X + Polynomial.C 6) (fun p i _ => by
      rw [length_bitEncode_bits, length_bitEncode_bits]
      have := length_loopStep_iterate g p i
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have h := (hinit.comp hiter).comp (polyAfterFrame.comp polyAfterFrame)
  convert h using 1
  funext s
  simp only [Function.comp_apply]
  rw [loopStep_iter]
  simp only [afterFrame_delimit, runLoop]
  congr 1
  rw [length_bitEncode_bits]
  simp only [List.length_append, length_delimit]
  omega

end Cslib.Complexity.NisanWigderson.SeedList
