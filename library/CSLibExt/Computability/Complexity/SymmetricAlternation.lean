/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.EncodingConverters
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor

/-!
# Symmetric alternation

The two provers have opposite objectives but share a deterministic referee. The time bound
controls both the referee's running time and the exact length of each message. To pass to
bounded quantifiers in the polynomial hierarchy, we pad short messages and compile the
resulting input transformation into a polynomial-time machine.

Source: ATLAS, *Symmetric alternation: the classes S2TIME[T], S2P and S2E*, clauses 1 and 2
and the paragraph following them. The machine encoding and the proof are developed here.
-/

@[expose] public section

namespace Cslib.Complexity.Classes

open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding _root_.Turing

/-- **Running time of a symmetric verifier.** For a bound $T$ on natural numbers, a Boolean
referee $V(x,a,b)$ on bit strings must run on a single deterministic finite-alphabet
multi-stack machine. For every input $x$ of length $n$ and messages $a,b$ each of length
$m=T(n)$, the machine must return the bit $V(x,a,b)$ in at most $c(m+1)$ steps, for some
fixed natural number $c$. There is no requirement on other message lengths.

The input stack contains the two self-delimiting messages followed by the first $d(m+1)$
bits of $x$ (all of $x$ if shorter), for a fixed natural number $d$. This models sequential
input access even for sublinear bounds: the machine can inspect only a linear-in-budget
prefix, whose cutoff it can compute from the message length. It need not erase an unread
suffix of arbitrary length to reach the clean final configuration. -/
def S2Verifier (T : ℕ → ℕ) (V : List Bool → List Bool → List Bool → Bool) : Prop :=
  ∃ (M : TM2ComputableAux Bool Bool) (c d : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
    ∀ x a b : List Bool, a.length = T x.length → b.length = T x.length →
      Nonempty (TM2OutputsInTime M.tm
        ((delimit a ++ (delimit b ++ x.take (d * (T x.length + 1)))).map M.inputAlphabet.invFun)
        (some ([V x a b].map M.outputAlphabet.invFun)) (c * (T x.length + 1)))

/-- **Winning messages for symmetric alternation.** Given a language $L$, a referee $V$, an
input $x$ and a natural number $m$, both messages have exactly $m$ bits. If $x$ belongs to
$L$, one first message forces acceptance against every second message. Otherwise one second
message forces rejection against every first message. When $m=0$ both messages are empty. -/
def S2Wins (L : DecisionProblem) (V : List Bool → List Bool → List Bool → Bool)
    (x : List Bool) (m : ℕ) : Prop :=
  (L x = true → ∃ a : List Bool, a.length = m ∧ ∀ b : List Bool, b.length = m → V x a b = true) ∧
  (L x = false → ∃ b : List Bool, b.length = m ∧ ∀ a : List Bool, a.length = m → V x a b = false)

/-- **Symmetric alternation in time $T$.** For $T : \mathbb{N} \to \mathbb{N}$, a binary
language belongs to $\mathrm{S}_2\mathrm{TIME}[T]$ if one deterministic referee on $n$-bit
inputs and two $T(n)$-bit messages lets the first prover force acceptance on each member and
the second force rejection on each nonmember. Running time is $O(T(n))$ with an additive
constant allowed, including when $T(n)=0$. -/
def S2TIME (T : ℕ → ℕ) : DecisionComplexityClass :=
  {L | ∃ V, S2Verifier T V ∧ ∀ x, S2Wins L V x (T x.length)}

/-- **Symmetric polynomial time.** A binary language belongs to $\mathrm{S}_2\mathrm{P}$ if
it admits symmetric alternation with bound $n^k$ for some natural number $k$. -/
def S2P : DecisionComplexityClass := ⋃ k : ℕ, S2TIME (fun n => n ^ k)

/-- **Symmetric exponential time.** A binary language belongs to $\mathrm{S}_2\mathrm{E}$ if
it admits symmetric alternation with bound $2^{cn}$ for some natural number $c$. -/
def S2E : DecisionComplexityClass := ⋃ c : ℕ, S2TIME (fun n => 2 ^ (c * n))

/-- **Symmetric exponential time with one bit of advice.** For some natural number $c$, one
bit chosen for each input length $n$ selects between two fixed referees with bound $2^{cn}$.
For every input of that length, the selected referee must let the first prover force acceptance
on members and the second force rejection on nonmembers. Both referees respect the time bound;
the unselected one need not give either side a winning message. -/
def S2EOneBit : DecisionComplexityClass :=
  {L | ∃ (c : ℕ) (advice : ℕ → Bool) (V : Bool → List Bool → List Bool → List Bool → Bool),
    (∀ i, S2Verifier (fun n => 2 ^ (c * n)) (V i)) ∧
    ∀ x, S2Wins L (V (advice x.length)) x (2 ^ (c * x.length))}

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse PolynomialEncoding.StreamScan

-- Pad or truncate, so the machine is only ever called on its promised message lengths.
private def fit (m : ℕ) (w : Bits) := (w ++ List.replicate m false).take m

private theorem fit_length (m : ℕ) (w : Bits) : (fit m w).length = m := by
  simp [fit]

private theorem fit_exact {m : ℕ} {w : Bits} (h : w.length = m) : fit m w = w := by
  subst m
  simp [fit]

private theorem polyTake (p : Polynomial ℕ) {x w : Bits → Bits}
    (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => (w s).take (p.eval (x s).length) := by
  have copy (n : ℕ) (l : Bits) : List.zipWith xor (List.replicate n false) l = l.take n := by
    induction n generalizing l with
    | zero => simp
    | succ n ih => cases l <;> simp [List.replicate_succ, ih]
  simpa only [Function.comp_def, copy] using
    (polyPair (hx.comp (polySize p)) hw).comp PolynomialEncoding.ZipXor.isPolyTime_zipWith_xor

private theorem polyFit (p : Polynomial ℕ) {x w : Bits → Bits}
    (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => fit (p.eval (x s).length) (w s) :=
  polyTake p hx (polyAppend hw (hx.comp (polySize p)))

-- Compile the promised-input machine after a polynomial-time preparation of its input stack.
private theorem polyReferee (p : Polynomial ℕ) {V : Bits → Bits → Bits → Bool}
    (hV : S2Verifier p.eval V) {x a b : Bits → Bits}
    (hx : IsPolyTime x) (ha : IsPolyTime a) (hb : IsPolyTime b)
    (la : ∀ s, (a s).length = p.eval (x s).length)
    (lb : ∀ s, (b s).length = p.eval (x s).length) :
    IsPolyTime fun s => V (x s) (a s) (b s) := by
  obtain ⟨M, c, d, _, run⟩ := hV
  let code (s : Bits) := delimit (a s) ++ (delimit (b s) ++
    (x s).take (d * (p.eval (x s).length + 1)))
  have hcode : IsPolyTime code := by
    have hp := polyTake (Polynomial.C d * (p + 1)) hx hx
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_one] at hp
    exact polyAppend (ha.comp polyDelimit) (polyAppend (hb.comp polyDelimit) hp)
  obtain ⟨writer⟩ := hcode
  obtain ⟨raw⟩ := tm2ComputableInPolyTime_comp writer DenseSAT.DecodeBits.computable
  let prepare : TM2ComputableInPolyTime bitEncode code id :=
    { raw with outputsFun := raw.outputsFun }
  let check : TM2ComputableInPolyTime code bitEncode (fun s => V (x s) (a s) (b s)) := {
    toTM2ComputableAux := M
    time := Polynomial.C c * (Polynomial.X + 1)
    outputsFun := fun s => by
      let r := (run (x s) (a s) (b s) (la s) (lb s)).some
      refine ⟨r.toEvalsTo, r.steps_le_m.trans ?_⟩
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
      apply Nat.mul_le_mul_left
      simp only [code, List.length_append, length_delimit, la]
      omega }
  exact tm2ComputableInPolyTime_comp prepare check

-- Read the three successive frames of the canonical encoding of (x, [u,v]).
private def word (s : Bits) := unframeBits (field true false s)

private def matrix (p : Polynomial ℕ) (V : Bits → Bits → Bits → Bool) (rev : Bool)
    (z : Bits × List Bits) : Bool :=
  let s := bitEncode z
  let x := word s
  let u := word (field false true s)
  let v := word (field false true (field false true s))
  V x (fit (p.eval x.length) (if rev then v else u))
    (fit (p.eval x.length) (if rev then u else v))

private theorem matrix_pair (p : Polynomial ℕ) (V : Bits → Bits → Bits → Bool)
    (rev : Bool) (x u v : Bits) :
    matrix p V rev (x, [u, v]) = V x (fit (p.eval x.length) (if rev then v else u))
      (fit (p.eval x.length) (if rev then u else v)) := by
  have enc : bitEncode (x, [u, v]) = delimit (bitEncode x) ++ (delimit (bitEncode u) ++
      (delimit (bitEncode v) ++ [])) := rfl
  have last : field true false (delimit (bitEncode v)) = bitEncode v := by
    simpa using field_delimit true false (bitEncode v) []
  simp only [matrix, enc, word, field_delimit, ite_true, Bool.false_eq_true, ite_false,
    List.nil_append, List.append_nil, last, unframeBits_encode]

private theorem polyMatrix (p : Polynomial ℕ) {V : Bits → Bits → Bits → Bool}
    (hV : S2Verifier p.eval V) (rev : Bool) : IsPolyTime (matrix p V rev) := by
  have hx : IsPolyTime word := (polyField _ _).comp (polyBlocks _ _ _)
  have hu := (polyField false true).comp hx
  have hv := (polyField false true).comp hu
  cases rev
  · exact polyEncode.comp (polyReferee p hV hx (polyFit p hx hu) (polyFit p hx hv)
      (fun _ => fit_length _ _) (fun _ => fit_length _ _))
  · exact polyEncode.comp (polyReferee p hV hx (polyFit p hx hv) (polyFit p hx hu)
      (fun _ => fit_length _ _) (fun _ => fit_length _ _))

/-- **Symmetric polynomial time lies on both sides of the second level.** Every language in
$\mathrm{S}_2\mathrm{P}$ belongs to both $\Sigma_2^p$ and $\Pi_2^p$. The two predicates use
the same referee with opposite orders of the quantified messages.

Source: derived here. -/
theorem s2p_subset_sigmaK_inter_piK : S2P ⊆ SigmaK 2 ∩ PiK 2 := by
  intro L hL
  obtain ⟨k, V, hV, wins⟩ := Set.mem_iUnion.mp hL
  let p : Polynomial ℕ := Polynomial.X ^ k
  have htime : S2Verifier p.eval V := by
    have he : p.eval = fun n => n ^ k := by funext n; simp [p]
    rwa [he]
  have hw (x : Bits) : S2Wins L V x (p.eval x.length) := by simpa [p] using wins x
  constructor
  · refine ⟨p, matrix p V false, polyMatrix p htime false, fun x => ?_⟩
    simp only [AltQuant, matrix_pair, Bool.false_eq_true, ite_false]
    constructor
    · intro yes
      obtain ⟨a, ha, win⟩ := (hw x).1 yes
      refine ⟨a, ha.le, fun b _ => ?_⟩
      rw [fit_exact ha]
      exact win _ (fit_length _ _)
    · rintro ⟨a, _, win⟩
      by_contra hx
      obtain ⟨b, hb, lose⟩ := (hw x).2 (Bool.eq_false_iff.mpr hx)
      have clash := win b hb.le
      rw [fit_exact hb, lose _ (fit_length _ _)] at clash
      contradiction
  · refine ⟨p, matrix p V true, polyMatrix p htime true, fun x => ?_⟩
    simp only [AltQuant, matrix_pair, ite_true]
    constructor
    · intro yes b _
      obtain ⟨a, ha, win⟩ := (hw x).1 yes
      refine ⟨a, ha.le, ?_⟩
      rw [fit_exact ha]
      exact win _ (fit_length _ _)
    · intro win
      by_contra hx
      obtain ⟨b, hb, lose⟩ := (hw x).2 (Bool.eq_false_iff.mpr hx)
      obtain ⟨a, _, clash⟩ := win b hb.le
      rw [fit_exact hb, lose _ (fit_length _ _)] at clash
      contradiction

end Cslib.Complexity.Classes
