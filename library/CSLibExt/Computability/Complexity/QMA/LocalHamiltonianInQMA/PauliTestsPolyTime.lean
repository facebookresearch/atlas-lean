/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.LocalHamiltonianInQMA.PauliTestsPolyTimeAux
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Polynomial-time classical preprocessing of the 2-local Hamiltonian verifier

The verifier circuit for the 2-local Hamiltonian problem
(`Cslib.Complexity.Classes.QMA.LocalHamiltonian.lhGates`) runs the label-controlled energy test
with a register layout determined by the input length $n$ and a list of weighted Pauli tests read
off the decoded instance. This file proves that this classical preprocessing is polynomial-time:

* `isPolyTime_lhPreTotal`: decoding the input and computing the list of tests, with a flag for
  decoding success, is polynomial-time;
* `isPolyTime_lhLayout`: the layout (register size, label bits $K$, weight bits $R$, answer, flag
  and pool qubits) is polynomial-time as a function of the input;
* `isPolyTime_lhData`: both together, and `lhGates_eq_lhData` writes the verifier circuit as the
  energy-test circuit of these data, or the empty circuit when decoding fails;
* `lhGates_eq_lhPre`: the same factorization through an optional pair of the input length and the
  list of tests;
* `isPolyTime_indexBits`, `isPolyTime_weightBits`, `isPolyTime_ancQubit`, `isPolyTime_flagQubit`
  and `isPolyTime_regSize`: the scalar layout parameters are polynomial-time in a binary $n$.
  The pool qubits form a list of $K + R \approx 2n$ numbers, which is exponential in the length
  of a binary $n$; they are polynomial-time in the input (`isPolyTime_poolQubits`).

The tests are computed through their encoded twin
(`Cslib.Complexity.Classes.QMA.LocalHamiltonian.Preprocess.lhTestsEnc`), written with the
closure properties of raw polynomial-time maps and binary arithmetic on natural numbers; the
power $2^R$ is built by doubling once per bit of $x$ and $x$ again.

Sources: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4; J. Kempe, A. Y. Kitaev and O. Regev, The complexity of
the local Hamiltonian problem, SIAM Journal on Computing 35 (2006), 1070-1097, Section 1.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalHamiltonian.Preprocess

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA Cslib.Complexity.Classes.QMA.EnergyTest
open Cslib.Complexity.Classes.QMA.LocalHamiltonian
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.RatEncArith
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.BinaryNatArith
open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polyDecode)
open Cslib.Complexity.PolynomialEncoding.BinaryNatGcd
  (pcomp raw_natEqZero add2 sub2 mul2 div2 mod2 le2 lt2 eq2 ite_dec raw_not raw_headD getD_eq_headD)

/-! ### Arithmetic on encoded data -/

section Arith

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

-- Encoded sublists have shorter encodings.
private theorem length_encode_sublist {s l : List β} (h : s.Sublist l) :
    (bitEncode s).length ≤ (bitEncode l).length := by
  rw [PolyRaw.encode_list, PolyRaw.encode_list]
  exact ((h.map _).map _).flatten.length_le

end Arith

/-! ### Encoded rationals -/

section RatOps

variable {α : Type} [BitstringEncoding α]

private theorem ratLe2 {f g : α → RatEnc} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => ratEncLe (f a) (g a)) := pcomp (PolyRaw.pair hf hg) raw_ratEncLe

-- Components of an encoded rational.
private theorem ratSign {f : α → RatEnc} (hf : PolyRaw f) : PolyRaw (fun a => (f a).1) :=
  pcomp hf PolyRaw.fst

private theorem ratNum {f : α → RatEnc} (hf : PolyRaw f) : PolyRaw (fun a => (f a).2.1) :=
  pcomp hf (pcomp PolyRaw.snd PolyRaw.fst)

private theorem ratDen {f : α → RatEnc} (hf : PolyRaw f) : PolyRaw (fun a => (f a).2.2) :=
  pcomp hf (pcomp PolyRaw.snd PolyRaw.snd)

private theorem ratMk {s : α → Bool} {p q : α → ℕ} (hs : PolyRaw s) (hp : PolyRaw p)
    (hq : PolyRaw q) : PolyRaw (fun a => ((s a, p a, q a) : RatEnc)) :=
  PolyRaw.pair hs (PolyRaw.pair hp hq)

end RatOps

/-! ### Pauli coefficients -/

private theorem raw_entryAt :
    PolyRaw (fun p : List (RatEnc × RatEnc) × ℕ => entryAt p.1 p.2) :=
  (pcomp PolyRaw.dropTakeOne (raw_headD ((false, 0, 1), (false, 0, 1)))).congr
    fun _ => (getD_eq_headD _ _ _).symm

private theorem raw_pickVal :
    PolyRaw (fun p : List (RatEnc × RatEnc) × EntryPick => pickVal p.1 p.2) := by
  have hz : PolyRaw (fun p : List (RatEnc × RatEnc) × EntryPick => entryAt p.1 p.2.1) :=
    pcomp (PolyRaw.pair PolyRaw.fst (pcomp PolyRaw.snd PolyRaw.fst)) raw_entryAt
  have him : PolyRaw (fun p : List (RatEnc × RatEnc) × EntryPick => p.2.2.1) :=
    pcomp (pcomp PolyRaw.snd PolyRaw.snd) PolyRaw.fst
  have hng : PolyRaw (fun p : List (RatEnc × RatEnc) × EntryPick => p.2.2.2) :=
    pcomp (pcomp PolyRaw.snd PolyRaw.snd) PolyRaw.snd
  have hv : PolyRaw (fun p : List (RatEnc × RatEnc) × EntryPick =>
      if p.2.2.1 then (entryAt p.1 p.2.1).2 else (entryAt p.1 p.2.1).1) :=
    PolyRaw.ite him (pcomp hz PolyRaw.snd) (pcomp hz PolyRaw.fst)
  exact PolyRaw.ite hng (pcomp hv raw_ratEncNeg) hv

private theorem raw_coeffEnc : PolyRaw (fun p : List (RatEnc × RatEnc) ×
    (EntryPick × EntryPick × EntryPick × EntryPick) => coeffEnc p.1 p.2) := by
  have he : PolyRaw (fun p : List (RatEnc × RatEnc) ×
      (EntryPick × EntryPick × EntryPick × EntryPick) => p.1) := PolyRaw.fst
  have pk1 : PolyRaw (fun p : List (RatEnc × RatEnc) ×
      (EntryPick × EntryPick × EntryPick × EntryPick) => pickVal p.1 p.2.1) :=
    pcomp (PolyRaw.pair he (pcomp PolyRaw.snd PolyRaw.fst)) raw_pickVal
  have pk2 : PolyRaw (fun p : List (RatEnc × RatEnc) ×
      (EntryPick × EntryPick × EntryPick × EntryPick) => pickVal p.1 p.2.2.1) :=
    pcomp (PolyRaw.pair he
      (pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.fst))) raw_pickVal
  have pk3 : PolyRaw (fun p : List (RatEnc × RatEnc) ×
      (EntryPick × EntryPick × EntryPick × EntryPick) => pickVal p.1 p.2.2.2.1) :=
    pcomp (PolyRaw.pair he (pcomp PolyRaw.snd
      (pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.fst)))) raw_pickVal
  have pk4 : PolyRaw (fun p : List (RatEnc × RatEnc) ×
      (EntryPick × EntryPick × EntryPick × EntryPick) => pickVal p.1 p.2.2.2.2) :=
    pcomp (PolyRaw.pair he (pcomp PolyRaw.snd
      (pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.snd)))) raw_pickVal
  have hs := ratAdd2 (ratAdd2 pk1 pk2) (ratAdd2 pk3 pk4)
  exact ratMk (ratSign hs) (ratNum hs) (mul2 (ratDen hs) (PolyRaw.const 4))

/-! ### Tests of a term -/

private theorem raw_rankOf : PolyRaw (fun p : List ℕ × ℕ => rankOf p.1 p.2) := by
  have hf : PolyRaw (fun q : (List ℕ × ℕ) × ℕ => if q.2 < q.1.2 then [q.2] else []) :=
    ite_dec (P := fun q : (List ℕ × ℕ) × ℕ => q.2 < q.1.2)
      (lt2 PolyRaw.snd (pcomp PolyRaw.fst PolyRaw.snd)) (PolyRaw.singleton PolyRaw.snd)
      PolyRaw.nil
  exact pcomp (PolyRaw.listFlatMap (h := fun p : List ℕ × ℕ => p.1)
    (f := fun p v => if v < p.2 then [v] else []) PolyRaw.fst hf) PolyRaw.length

section Tests

variable {α : Type} [BitstringEncoding α]

private theorem raw_coeffTestEnc {pw q₁ q₂ : α → ℕ} {lab : α → (Bool × Bool) × (Bool × Bool)}
    {r : α → RatEnc} (hpw : PolyRaw pw) (hq₁ : PolyRaw q₁) (hq₂ : PolyRaw q₂)
    (hlab : PolyRaw lab) (hr : PolyRaw r) :
    PolyRaw (fun a => coeffTestEnc (pw a) (q₁ a) (q₂ a) (lab a) (r a)) := by
  have hw : PolyRaw (fun a => (r a).2.1 * pw a / (r a).2.2) :=
    div2 (mul2 (ratNum hr) hpw) (ratDen hr)
  have hmin : PolyRaw (fun a => min ((r a).2.1 * pw a / (r a).2.2) (pw a)) :=
    (ite_dec (P := fun a => (r a).2.1 * pw a / (r a).2.2 ≤ pw a) (le2 hw hpw) hw hpw).congr
      fun _ => Nat.min_def.symm
  have hs : PolyRaw (fun a => (r a).1 && !decide ((r a).2.1 = 0)) :=
    PolyRaw.boolOp (fun x y => x && !y) (ratSign hr) (pcomp (ratNum hr) raw_natEqZero)
  exact PolyRaw.pair (PolyRaw.pair hq₁ hq₂) (PolyRaw.pair hlab (PolyRaw.pair hs hmin))

private theorem raw_biasTest {n w : α → ℕ} {neg : α → Bool} (hn : PolyRaw n) (hneg : PolyRaw neg)
    (hw : PolyRaw w) : PolyRaw (fun a => biasTest (n a) (neg a) (w a)) :=
  PolyRaw.pair (PolyRaw.pair hn (add2 hn (PolyRaw.const 1)))
    (PolyRaw.pair (PolyRaw.const ((false, false), (false, false))) (PolyRaw.pair hneg hw))

end Tests

-- Domain of the per-label map of the tests of a term.
local notation "TTS" => ((ℕ × ℕ × List ℕ) × LocalTerm) ×
  (((Bool × Bool) × (Bool × Bool)) × (EntryPick × EntryPick × EntryPick × EntryPick))

private theorem tt_q₁ : PolyRaw (fun s : TTS => s.1.1.1 + rankOf s.1.1.2.2 s.1.2.1) :=
  add2 (pcomp PolyRaw.fst (pcomp PolyRaw.fst PolyRaw.fst))
    (pcomp (PolyRaw.pair (pcomp PolyRaw.fst (pcomp PolyRaw.fst (pcomp PolyRaw.snd PolyRaw.snd)))
      (pcomp PolyRaw.fst (pcomp PolyRaw.snd PolyRaw.fst))) raw_rankOf)

private theorem tt_q₂ : PolyRaw (fun s : TTS => s.1.1.1 + rankOf s.1.1.2.2 s.1.2.2.1) :=
  add2 (pcomp PolyRaw.fst (pcomp PolyRaw.fst PolyRaw.fst))
    (pcomp (PolyRaw.pair (pcomp PolyRaw.fst (pcomp PolyRaw.fst (pcomp PolyRaw.snd PolyRaw.snd)))
      (pcomp PolyRaw.fst (pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.fst)))) raw_rankOf)

private theorem tt_r : PolyRaw (fun s : TTS => coeffEnc s.1.2.2.2 s.2.2) :=
  pcomp (PolyRaw.pair (pcomp PolyRaw.fst (pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.snd)))
    (pcomp PolyRaw.snd PolyRaw.snd)) raw_coeffEnc

private theorem tt_P : PolyRaw (fun s : TTS => s.1.1.2.1) :=
  pcomp PolyRaw.fst (pcomp PolyRaw.fst (pcomp PolyRaw.snd PolyRaw.fst))

private theorem tt_lab : PolyRaw (fun s : TTS => s.2.1) := pcomp PolyRaw.snd PolyRaw.fst

-- One test of a term for one label, with the context `(n, P, L)` and the term.
private def termLabelAt (p : (ℕ × ℕ × List ℕ) × LocalTerm)
    (d : ((Bool × Bool) × (Bool × Bool)) × (EntryPick × EntryPick × EntryPick × EntryPick)) :
    PauliTest :=
  coeffTestEnc p.1.2.1 (p.1.1 + rankOf p.1.2.2 p.2.1) (p.1.1 + rankOf p.1.2.2 p.2.2.1) d.1
    (coeffEnc p.2.2.2 d.2)

-- The maps over lists below take a named function: a lambda that projects the context makes
-- the elaborator unfold the mapped list.
private theorem tt_f : PolyRaw (fun s : TTS => termLabelAt s.1 s.2) :=
  (raw_coeffTestEnc tt_P tt_q₁ tt_q₂ tt_lab tt_r).congr fun _ => rfl

private theorem tt_map : PolyRaw (fun p : (ℕ × ℕ × List ℕ) × LocalTerm => labData.map fun d =>
    coeffTestEnc p.1.2.1 (p.1.1 + rankOf p.1.2.2 p.2.1) (p.1.1 + rankOf p.1.2.2 p.2.2.1) d.1
      (coeffEnc p.2.2.2 d.2)) :=
  (PolyRaw.listMap (h := fun _ => labData) (f := termLabelAt) (PolyRaw.const labData) tt_f).congr
    fun _ => rfl

private theorem tt_eq :
    PolyRaw (fun p : (ℕ × ℕ × List ℕ) × LocalTerm => decide (p.2.1 = p.2.2.1)) :=
  eq2 (pcomp PolyRaw.snd PolyRaw.fst) (pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.fst))

private theorem raw_termTestsEnc :
    PolyRaw (fun p : (ℕ × ℕ × List ℕ) × LocalTerm => termTestsEnc p.1.1 p.1.2.1 p.1.2.2 p.2) :=
  ite_dec (P := fun p : (ℕ × ℕ × List ℕ) × LocalTerm => p.2.1 = p.2.2.1) tt_eq PolyRaw.nil tt_map

/-! ### Touched qubits -/

private theorem length_flatMap_eq_zero (l : List ℕ) (v : ℕ) :
    (l.flatMap fun w => if w = v then [w] else []).length = 0 ↔ v ∉ l := by
  induction l with
  | nil => simp
  | cons w l ih =>
    by_cases h : w = v
    · subst h
      simp
    · simp only [List.flatMap_cons, h, ↓reduceIte, List.nil_append]
      rw [ih]
      simp [Ne.symm h]

private theorem raw_dedupStep : PolyRaw (fun q : List ℕ × ℕ => dedupStep q.1 q.2) := by
  have hc : PolyRaw (fun q : List ℕ × ℕ =>
      (q.1.flatMap fun w => if w = q.2 then [w] else []).length) :=
    pcomp (PolyRaw.listFlatMap (h := fun q : List ℕ × ℕ => q.1)
      (f := fun q w => if w = q.2 then [w] else []) PolyRaw.fst
      (ite_dec (P := fun s : (List ℕ × ℕ) × ℕ => s.2 = s.1.2)
        (eq2 PolyRaw.snd (pcomp PolyRaw.fst PolyRaw.snd))
        (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)) PolyRaw.length
  have hmem : PolyRaw (fun q : List ℕ × ℕ => decide (q.2 ∈ q.1)) := by
    refine (pcomp (pcomp hc raw_natEqZero) raw_not).congr fun q => ?_
    by_cases hv : q.2 ∈ q.1
    · have h : (q.1.flatMap fun w => if w = q.2 then [w] else []).length ≠ 0 :=
        fun h0 => (length_flatMap_eq_zero _ _).mp h0 hv
      rw [decide_eq_false h, decide_eq_true hv]
      rfl
    · have h := (length_flatMap_eq_zero q.1 q.2).mpr hv
      rw [decide_eq_true h, decide_eq_false hv]
      rfl
  exact ite_dec (P := fun q : List ℕ × ℕ => q.2 ∈ q.1) hmem PolyRaw.fst
    (PolyRaw.append PolyRaw.fst (PolyRaw.singleton PolyRaw.snd))

private theorem raw_touchedList : PolyRaw touchedList := by
  have hflat : PolyRaw (fun terms : List LocalTerm => terms.flatMap fun t => [t.1, t.2.1]) :=
    PolyRaw.listFlatMap (h := fun terms : List LocalTerm => terms) (f := fun _ t => [t.1, t.2.1])
      PolyRaw.id (PolyRaw.cons (pcomp PolyRaw.snd PolyRaw.fst)
        (PolyRaw.cons (pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.fst))
          PolyRaw.nil))
  have hfold := PolyRaw.foldl raw_dedupStep Polynomial.X (fun c l => by
    obtain ⟨s, hs, he⟩ := foldl_dedupStep_eq l c
    change (bitEncode (l.foldl dedupStep c)).length ≤ _
    rw [he, PolyRaw.encode_append, Polynomial.eval_X, PolyRaw.encode_pair, List.length_append,
      List.length_append, length_delimit]
    have := length_encode_sublist hs
    omega)
  exact (pcomp (PolyRaw.pair (PolyRaw.const ([] : List ℕ)) hflat) hfold).congr
    fun _ => rfl

/-! ### The power of two -/

private theorem foldl_double (l : List Bool) (c : ℕ) :
    l.foldl (fun c _ => c + c) c = c * 2 ^ l.length := by
  induction l generalizing c with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih, List.length_cons, pow_succ]
    ring

private theorem raw_twoPow : PolyRaw (fun x : List Bool => 2 ^ weightBits x.length) := by
  have hstep : PolyRaw (fun q : ℕ × Bool => q.1 + q.1) := add2 PolyRaw.fst PolyRaw.fst
  have hfold := PolyRaw.foldl hstep Polynomial.X (fun c l => by
    change (bitEncode (l.foldl (fun c _ => c + c) c)).length ≤ _
    rw [foldl_double, Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
    simp only [BinaryNatEncoding.length_bitEncode]
    have h1 : (c * 2 ^ l.length).size ≤ c.size + l.length := by
      apply Nat.size_le.mpr
      have := Nat.lt_size_self c
      have hp : 0 < 2 ^ l.length := by positivity
      rw [pow_add]
      nlinarith
    have h2 := PolyRaw.length_le_encode_list l
    omega)
  have h7 : PolyRaw (fun x : List Bool => x ++ x ++ [true, true, true, true, true, true, true]) :=
    PolyRaw.append (PolyRaw.append PolyRaw.id PolyRaw.id) (PolyRaw.const _)
  refine (pcomp (PolyRaw.pair (PolyRaw.const 1) h7) hfold).congr fun x => ?_
  change (x ++ x ++ _).foldl (fun c _ => c + c) 1 = _
  rw [foldl_double, one_mul]
  unfold weightBits
  congr 1
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-! ### Bias tests -/

-- Domain of the bias tests.
local notation "BTU" => ℕ × ℕ × List LocalTerm × RatEnc × RatEnc

private theorem bt_P : PolyRaw (fun u : BTU => u.2.1) := pcomp PolyRaw.snd PolyRaw.fst

private theorem bt_T : PolyRaw (fun u : BTU => u.2.2.1.length) :=
  pcomp (pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.fst)) PolyRaw.length

private theorem bt_a : PolyRaw (fun u : BTU => u.2.2.2.1) :=
  pcomp PolyRaw.snd (pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.fst))

private theorem bt_b : PolyRaw (fun u : BTU => u.2.2.2.2) :=
  pcomp PolyRaw.snd (pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.snd))

section Mid

variable {α : Type} [BitstringEncoding α]

private theorem raw_halfEnc {f : α → RatEnc} (hf : PolyRaw f) :
    PolyRaw (fun a => halfEnc (f a)) :=
  ratMk (ratSign hf) (ratNum hf) (mul2 (ratDen hf) (PolyRaw.const 2))

private theorem raw_minEnc {f g : α → RatEnc} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => minEnc (f a) (g a)) := PolyRaw.ite (ratLe2 hf hg) hf hg

private theorem raw_maxEnc {f g : α → RatEnc} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => maxEnc (f a) (g a)) := PolyRaw.ite (ratLe2 hf hg) hg hf

private theorem raw_midEnc {T : α → ℕ} {f g : α → RatEnc} (hT : PolyRaw T) (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw (fun a => midEnc (T a) (f a) (g a)) :=
  raw_maxEnc (PolyRaw.const ((true, 1, 1) : RatEnc)) (raw_minEnc (raw_halfEnc (ratAdd2 hf hg))
    (ratMk (PolyRaw.const false) (add2 hT (PolyRaw.const 1)) (PolyRaw.const 1)))

end Mid

private theorem bt_neg : PolyRaw (fun u : BTU => negEnc u.2.2.1.length u.2.2.2.1 u.2.2.2.2) :=
  pcomp (raw_midEnc bt_T bt_a bt_b) raw_ratEncNeg

private theorem bt_sign : PolyRaw (fun u : BTU => negSign u.2.2.1.length u.2.2.2.1 u.2.2.2.2) :=
  PolyRaw.boolOp (fun x y => x && !y) (ratSign bt_neg) (pcomp (ratNum bt_neg) raw_natEqZero)

private theorem bt_weight :
    PolyRaw (fun u : BTU => negWeight u.2.1 u.2.2.1.length u.2.2.2.1 u.2.2.2.2) :=
  div2 (mul2 (ratNum bt_neg) bt_P) (ratDen bt_neg)

private theorem bt_range : PolyRaw (fun u : BTU =>
    List.range (negWeight u.2.1 u.2.2.1.length u.2.2.2.1 u.2.2.2.2 / u.2.1)) :=
  PolyRaw.range (div2 bt_weight bt_P) (Polynomial.X + 1) (fun u => by
    obtain ⟨n, P, terms, a, b⟩ := u
    have h1 := negWeight_div_le P terms.length a b
    have h2 := PolyRaw.length_le_encode_list terms
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, PolyRaw.encode_pair,
      List.length_append, length_delimit]
    omega)

-- A full-weight bias test.
private def biasRowAt (u : BTU) (_ : ℕ) : PauliTest :=
  biasTest u.1 (negSign u.2.2.1.length u.2.2.2.1 u.2.2.2.2) u.2.1

private theorem bt_row : PolyRaw (fun q : BTU × ℕ => biasRowAt q.1 q.2) :=
  (raw_biasTest (pcomp PolyRaw.fst PolyRaw.fst) (pcomp PolyRaw.fst bt_sign)
    (pcomp PolyRaw.fst bt_P)).congr fun _ => rfl

private theorem bt_full : PolyRaw (fun u : BTU =>
    (List.range (negWeight u.2.1 u.2.2.1.length u.2.2.2.1 u.2.2.2.2 / u.2.1)).map
      (fun _ => biasTest u.1 (negSign u.2.2.1.length u.2.2.2.1 u.2.2.2.2) u.2.1)) :=
  (PolyRaw.listMap (f := biasRowAt) bt_range bt_row).congr fun _ => rfl

private theorem bt_last : PolyRaw (fun u : BTU =>
    [biasTest u.1 (negSign u.2.2.1.length u.2.2.2.1 u.2.2.2.2)
      (negWeight u.2.1 u.2.2.1.length u.2.2.2.1 u.2.2.2.2 % u.2.1)]) :=
  PolyRaw.singleton (raw_biasTest PolyRaw.fst bt_sign (mod2 bt_weight bt_P))

private theorem raw_biasTestsEnc : PolyRaw (fun u : BTU =>
    biasTestsEnc u.1 u.2.1 u.2.2.1.length u.2.2.2.1 u.2.2.2.2) :=
  PolyRaw.append bt_full bt_last

/-! ### All tests -/

-- Domain of the tests: the input and its decoding.
local notation "LTP" => List Bool × (ℕ × List LocalTerm × RatEnc × RatEnc)

private theorem lt_n : PolyRaw (fun p : LTP => p.1.length) := pcomp PolyRaw.fst PolyRaw.length

private theorem lt_P : PolyRaw (fun p : LTP => 2 ^ weightBits p.1.length) :=
  pcomp PolyRaw.fst raw_twoPow

private theorem lt_terms : PolyRaw (fun p : LTP => p.2.2.1) :=
  pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.fst)

private theorem lt_ctx : PolyRaw (fun p : LTP =>
    (p.1.length, 2 ^ weightBits p.1.length, touchedList p.2.2.1)) :=
  PolyRaw.pair lt_n (PolyRaw.pair lt_P (pcomp lt_terms raw_touchedList))

-- The tests of one term, with the input and its decoding as context.
private def termTestsAt (p : LTP) (t : LocalTerm) : List PauliTest :=
  termTestsEnc p.1.length (2 ^ weightBits p.1.length) (touchedList p.2.2.1) t

private theorem lt_term : PolyRaw (fun q : LTP × LocalTerm => termTestsAt q.1 q.2) :=
  (pcomp (PolyRaw.pair (pcomp PolyRaw.fst lt_ctx) PolyRaw.snd) raw_termTestsEnc).congr
    fun _ => rfl

private theorem lt_flat : PolyRaw (fun p : LTP => p.2.2.1.flatMap
    (termTestsEnc p.1.length (2 ^ weightBits p.1.length) (touchedList p.2.2.1))) :=
  (PolyRaw.listFlatMap (f := termTestsAt) lt_terms lt_term).congr fun _ => rfl

private theorem lt_bias : PolyRaw (fun p : LTP => biasTestsEnc p.1.length
    (2 ^ weightBits p.1.length) p.2.2.1.length p.2.2.2.1 p.2.2.2.2) :=
  pcomp (PolyRaw.pair lt_n (PolyRaw.pair lt_P (PolyRaw.pair lt_terms
    (PolyRaw.pair (pcomp PolyRaw.snd (pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.fst)))
      (pcomp PolyRaw.snd (pcomp PolyRaw.snd (pcomp PolyRaw.snd PolyRaw.snd))))))) raw_biasTestsEnc

private theorem raw_lhTestsEnc : PolyRaw (fun p : LTP =>
    lhTestsEnc p.1.length (2 ^ weightBits p.1.length) p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
  PolyRaw.append lt_flat lt_bias

/-! ### Running on a decoded input -/

-- A raw polynomial-time map of the input and its decoding, run when decoding succeeds.
private theorem decodeElimCtx {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {g : List Bool × α → β} (hc : PolyCanonical α) (hd : PolyDecodable α) (hg : PolyRaw g)
    (d : β) :
    IsPolyTime (fun x : List Bool => (bitDecode (α := α) x).elim d (fun a => g (x, a))) := by
  obtain ⟨C, hC, hCe⟩ := hc
  obtain ⟨G, hG, hGe⟩ := hg
  apply polyDecode
  have h := polyIte (hd _ (PolyRaw.id (α := List Bool)).isPolyTime)
    (IsPolyTime.comp (polyPack (polyEncode (α := List Bool)) hC) hG) (polyConst (bitEncode d))
  convert h using 2 with x
  cases hx : bitDecode (α := α) x with
  | none => simp
  | some a =>
    have : G (delimit (bitEncode x) ++ C x) = bitEncode (g (x, a)) := by
      rw [hCe x a hx, ← PolyRaw.encode_pair, hGe]
    simp [this]

private theorem canon_ratEnc : PolyCanonical RatEnc :=
  polyCanonical_prod polyCanonical_bool (polyCanonical_prod polyCanonical_nat polyCanonical_nat)

private theorem canon_inst : PolyCanonical (ℕ × List LocalTerm × RatEnc × RatEnc) :=
  polyCanonical_prod polyCanonical_nat (polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod canon_ratEnc canon_ratEnc)))))
    (polyCanonical_prod canon_ratEnc canon_ratEnc))

private theorem dec_ratEnc : PolyDecodable RatEnc :=
  polyDecodable_prod polyDecodable_bool (polyDecodable_prod polyDecodable_nat polyDecodable_nat)

private theorem dec_inst : PolyDecodable (ℕ × List LocalTerm × RatEnc × RatEnc) :=
  polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod dec_ratEnc dec_ratEnc)))))
    (polyDecodable_prod dec_ratEnc dec_ratEnc))

/-! ### Layout parameters -/

section Layout

variable {α : Type} [BitstringEncoding α] {N : α → ℕ}

private theorem raw_witnessCount (hN : PolyRaw N) : PolyRaw (fun a => witnessCount (N a)) :=
  add2 (mul2 (PolyRaw.const 2) hN) (PolyRaw.const 2)

/-- **Label bits are raw polynomial-time.** If $N$ is raw polynomial-time, then so is
$a \mapsto K(N(a))$, the number of label bits $\lfloor \log_2 (17 N(a) + 3) \rfloor + 1$.

Source: derived here. -/
theorem polyRaw_indexBits (hN : PolyRaw N) : PolyRaw (fun a => indexBits (N a)) := by
  have h1 : PolyRaw (fun a => labelBound (N a)) :=
    add2 (mul2 (PolyRaw.const 17) hN) (PolyRaw.const 3)
  have h2 : PolyRaw (fun m : ℕ => (bitEncode m).length) :=
    pcomp (PolyRaw.of_nat (polyEncode (α := ℕ))) PolyRaw.length
  exact (pcomp h1 h2).congr fun a => by
    rw [indexBits_eq_size, BinaryNatEncoding.length_bitEncode]

-- The other scalar parameters of the layout.
theorem polyRaw_weightBits (hN : PolyRaw N) : PolyRaw (fun a => weightBits (N a)) :=
  add2 (mul2 (PolyRaw.const 2) hN) (PolyRaw.const 7)

theorem polyRaw_ancQubit (hN : PolyRaw N) : PolyRaw (fun a => ancQubit (N a)) :=
  add2 hN (raw_witnessCount hN)

theorem polyRaw_flagQubit (hN : PolyRaw N) : PolyRaw (fun a => flagQubit (N a)) :=
  add2 (polyRaw_ancQubit hN) (PolyRaw.const 1)

theorem polyRaw_regSize (hN : PolyRaw N) :
    PolyRaw (fun a => N a + witnessCount (N a) + extraCount (N a)) :=
  add2 (polyRaw_ancQubit hN) (sub2 (add2 (mul2 (PolyRaw.const 38) hN) (PolyRaw.const 23))
    (add2 (polyRaw_indexBits hN) (add2 (polyRaw_weightBits hN) (PolyRaw.const 1))))

/-- **Pool qubits are raw polynomial-time for a unary length.** If $N$ is raw polynomial-time and
$N(a)$ is at most the length of the encoding of $a$, then $a \mapsto$ the pool qubits of
$N(a)$ is raw polynomial-time. Some bound is needed: there are about $2 N(a)$ pool qubits.

Source: derived here. -/
theorem polyRaw_poolQubits (hN : PolyRaw N) (hb : ∀ a, N a ≤ (bitEncode a).length) :
    PolyRaw (fun a => poolQubits (N a)) := by
  have hg : PolyRaw (fun a => indexBits (N a) + weightBits (N a)) :=
    add2 (polyRaw_indexBits hN) (polyRaw_weightBits hN)
  have hr := PolyRaw.range hg (Polynomial.C 19 * Polynomial.X + Polynomial.C 10) (fun a => by
    have h1 := indexBits_le (N a)
    have h2 := hb a
    unfold labelBound at h1
    unfold weightBits
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega)
  have hbase : PolyRaw (fun a => N a + witnessCount (N a) + 2) :=
    add2 (polyRaw_ancQubit hN) (PolyRaw.const 2)
  exact PolyRaw.listMap (f := fun a i => N a + witnessCount (N a) + 2 + i) hr
    (add2 (pcomp PolyRaw.fst hbase) PolyRaw.snd)

end Layout

/-- **Label bits are polynomial-time.** The map $n \mapsto K(n)$ on binary natural numbers is
polynomial-time computable.

Source: derived here. -/
theorem isPolyTime_indexBits : IsPolyTime indexBits := (polyRaw_indexBits PolyRaw.id).isPolyTime

/-- **Weight bits are polynomial-time.** The map $n \mapsto R(n) = 2n + 7$ on binary natural
numbers is polynomial-time computable.

Source: derived here. -/
theorem isPolyTime_weightBits : IsPolyTime weightBits :=
  (polyRaw_weightBits PolyRaw.id).isPolyTime

/-- **The answer qubit is polynomial-time.** The map $n \mapsto 3n + 2$ on binary natural numbers
is polynomial-time computable.

Source: derived here. -/
theorem isPolyTime_ancQubit : IsPolyTime ancQubit := (polyRaw_ancQubit PolyRaw.id).isPolyTime

/-- **The flag qubit is polynomial-time.** The map $n \mapsto 3n + 3$ on binary natural numbers
is polynomial-time computable.

Source: derived here. -/
theorem isPolyTime_flagQubit : IsPolyTime flagQubit := (polyRaw_flagQubit PolyRaw.id).isPolyTime

/-- **The size of the work register is polynomial-time.** The map sending a binary natural number
$n$ to the number of work qubits $n + (2n + 2) + (38 n + 23 - (K + R + 1))$ is polynomial-time
computable.

Source: derived here. -/
theorem isPolyTime_regSize :
    IsPolyTime (fun n : ℕ => n + witnessCount n + extraCount n) :=
  (polyRaw_regSize PolyRaw.id).isPolyTime

/-- **The pool qubits are polynomial-time in the input.** The map sending a bit string $x$ to the
pool qubits of the verifier for inputs of length $|x|$ is polynomial-time computable.

Source: derived here. -/
theorem isPolyTime_poolQubits : IsPolyTime (fun x : List Bool => poolQubits x.length) :=
  (polyRaw_poolQubits PolyRaw.length PolyRaw.length_le_encode_list).isPolyTime

/-- **Layout of the verifier.** For inputs of length $n$: the number of work qubits, the label
bits $K$, the weight bits $R$, the answer qubit, the flag qubit and the pool qubits. -/
def lhLayout (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ :=
  (n + witnessCount n + extraCount n, indexBits n, weightBits n, ancQubit n, flagQubit n,
    poolQubits n)

private theorem polyRaw_lhLayout : PolyRaw (fun x : List Bool => lhLayout x.length) :=
  have hN : PolyRaw (fun x : List Bool => x.length) := PolyRaw.length
  PolyRaw.pair (polyRaw_regSize hN) (PolyRaw.pair (polyRaw_indexBits hN)
    (PolyRaw.pair (polyRaw_weightBits hN) (PolyRaw.pair (polyRaw_ancQubit hN)
      (PolyRaw.pair (polyRaw_flagQubit hN) (polyRaw_poolQubits hN
        PolyRaw.length_le_encode_list)))))

/-- **The layout is polynomial-time in the input.** The map sending a bit string $x$ to the layout
of the verifier for inputs of length $|x|$ is polynomial-time computable.

Source: derived here. -/
theorem isPolyTime_lhLayout : IsPolyTime (fun x : List Bool => lhLayout x.length) :=
  polyRaw_lhLayout.isPolyTime

end Cslib.Complexity.Classes.QMA.LocalHamiltonian.Preprocess

namespace Cslib.Complexity.Classes.QMA.LocalHamiltonian

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA Cslib.Complexity.Classes.QMA.EnergyTest
open Cslib.Complexity.Classes.QMA.LocalHamiltonian.Preprocess
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.BinaryNatGcd (pcomp)

/-! ### Preprocessing of the verifier -/

/-- **Classical preprocessing of the verifier.** Decode the input $x$; on success, the input
length $n = |x|$ and the list of Pauli tests of the decoded instance; otherwise nothing. -/
def lhPre (x : List Bool) : Option (ℕ × List PauliTest) :=
  match (bitDecode x : Option (ℕ × List LocalTerm × RatEnc × RatEnc)) with
  | some (_, terms, a, b) => some (x.length, lhTests x.length terms a b)
  | none => none

/-- **Total classical preprocessing.** The preprocessing with a success flag: the flag true with
$(n, L)$ when the preprocessing gives $(n, L)$, and the flag false with $0$ and the empty list
when decoding fails. -/
def lhPreTotal (x : List Bool) : Bool × ℕ × List PauliTest :=
  match lhPre x with
  | some p => (true, p)
  | none => (false, 0, [])

/-- **Data of the verifier circuit.** The success flag of decoding, the layout for inputs of
length $|x|$, and the list of tests (empty when decoding fails). -/
def lhData (x : List Bool) : Bool × (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) × List PauliTest :=
  ((lhPreTotal x).1, lhLayout x.length, (lhPreTotal x).2.2)

/-- **The verifier factors through the preprocessing.** For every bit string $x$, the verifier
circuit is the energy-test circuit of the layout for $n$ and the list of tests $L$ when the
preprocessing gives $(n, L)$, and the empty circuit when it gives nothing. -/
theorem lhGates_eq_lhPre (x : List Bool) :
    lhGates x = match lhPre x with
      | some (n, L) => energyTestCircuit (n + witnessCount n + extraCount n) (indexBits n)
          (weightBits n) (ancQubit n) (flagQubit n) (poolQubits n) L
      | none => [] := by
  unfold lhGates lhPre
  cases (bitDecode x : Option (ℕ × List LocalTerm × RatEnc × RatEnc)) with
  | none => rfl
  | some v =>
    obtain ⟨n₀, terms, a, b⟩ := v
    rfl

theorem lhPre_length {x : List Bool} {n : ℕ} {L : List PauliTest} (h : lhPre x = some (n, L)) :
    n = x.length := by
  unfold lhPre at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  · simp at h

theorem lhPre_eq_lhPreTotal (x : List Bool) :
    lhPre x = if (lhPreTotal x).1 then some (lhPreTotal x).2 else none := by
  unfold lhPreTotal
  cases lhPre x <;> rfl

/-- **The verifier factors through the data.** For every bit string $x$, the verifier circuit is
the energy-test circuit of the layout and the tests of the data of $x$ when its flag is set, and
the empty circuit otherwise. -/
theorem lhGates_eq_lhData (x : List Bool) :
    lhGates x = if (lhData x).1 then
      energyTestCircuit (lhData x).2.1.1 (lhData x).2.1.2.1 (lhData x).2.1.2.2.1
        (lhData x).2.1.2.2.2.1 (lhData x).2.1.2.2.2.2.1 (lhData x).2.1.2.2.2.2.2 (lhData x).2.2
    else [] := by
  rw [lhGates_eq_lhPre]
  unfold lhData lhPreTotal
  cases h : lhPre x with
  | none => rfl
  | some p =>
    obtain ⟨n, L⟩ := p
    obtain rfl := lhPre_length h
    rfl

/-- **The preprocessing is polynomial-time.** The total classical preprocessing of the verifier
for the 2-local Hamiltonian problem, from the input bit string to the success flag, the input
length and the list of Pauli tests, is polynomial-time computable.

Source: derived here. -/
theorem isPolyTime_lhPreTotal : IsPolyTime lhPreTotal := by
  have hg : PolyRaw (fun p : List Bool × (ℕ × List LocalTerm × RatEnc × RatEnc) =>
      (true, p.1.length,
        lhTestsEnc p.1.length (2 ^ weightBits p.1.length) p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :=
    PolyRaw.pair (PolyRaw.const true) (PolyRaw.pair (pcomp PolyRaw.fst PolyRaw.length)
      raw_lhTestsEnc)
  have h := decodeElimCtx canon_inst dec_inst hg ((false, 0, []) : Bool × ℕ × List PauliTest)
  convert h using 1
  funext x
  unfold lhPreTotal lhPre
  cases (bitDecode x : Option (ℕ × List LocalTerm × RatEnc × RatEnc)) with
  | none => rfl
  | some v =>
    obtain ⟨n₀, terms, a, b⟩ := v
    change (true, x.length, lhTests x.length terms a b) =
      (true, x.length, lhTestsEnc x.length (2 ^ weightBits x.length) terms a b)
    rw [lhTestsEnc_eq]

/-- **The data of the verifier are polynomial-time.** The map sending a bit string $x$ to the
success flag of decoding, the layout for inputs of length $|x|$ and the list of Pauli tests is
polynomial-time computable.

Source: derived here. -/
theorem isPolyTime_lhData : IsPolyTime lhData := by
  have hT : PolyRaw lhPreTotal := PolyRaw.of_bits isPolyTime_lhPreTotal
  exact (PolyRaw.pair (pcomp hT PolyRaw.fst) (PolyRaw.pair polyRaw_lhLayout
    (pcomp hT (pcomp PolyRaw.snd PolyRaw.snd)))).isPolyTime

end Cslib.Complexity.Classes.QMA.LocalHamiltonian
