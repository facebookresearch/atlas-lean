/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.EncoderPolyTime.Realize
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Realizable arithmetic on unary numbers

Counted loops `natFold` (the state after rounds $0, \dots, N-1$, round $i$ reading its index), and
from them, on unary numbers: addition, truncated subtraction, multiplication, comparisons,
counting, sums, division and remainder, binary digits, powers of two below a realizable bound,
constant powers, and reading binary digits back as numbers. Also lookup in a bit string and the
basic operations on lists of numbers: head, tail, appending an entry, lookup and the check that
every entry satisfies a realizable test.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§1.5,
  Definition 1.20)][arora2007complexity]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.Amplification.PolyKit

open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.NisanWigderson.SeedList (polyId)

set_option autoImplicit false

/-- **Counted loop.** $\mathrm{natFold}\ g\ N\ x$ applies $g\ 0, g\ 1, \dots, g\ (N-1)$ to $x$ in
this order. -/
def natFold {σ : Type} (g : ℕ → σ → σ) : ℕ → σ → σ
  | 0, x => x
  | n + 1, x => g n (natFold g n x)

/-- **Counted loop, no rounds.** `natFold g 0 x = x`. -/
@[simp] theorem natFold_zero {σ : Type} (g : ℕ → σ → σ) (x : σ) : natFold g 0 x = x := rfl

/-- **Counted loop, one more round.** `natFold g (n + 1) x = g n (natFold g n x)`. -/
theorem natFold_succ {σ : Type} (g : ℕ → σ → σ) (n : ℕ) (x : σ) :
    natFold g (n + 1) x = g n (natFold g n x) := rfl

/-- **Counted loops are left folds.** `natFold g n x` is the left fold of $y \mapsto g(i, y)$ over
$i = 0, \dots, n - 1$ starting at $x$. -/
theorem natFold_eq_foldl {σ : Type} (g : ℕ → σ → σ) (n : ℕ) (x : σ) :
    natFold g n x = (List.range n).foldl (fun y i => g i y) x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natFold_succ, ih, List.range_succ, List.foldl_append]; rfl

variable {α β γ σ : Type} [Enc α] [Enc β] [Enc γ] [Enc σ]

/-- **Counted loops are realizable.** If the number of rounds $N$, an allowance $W$, the initial
state and the round map (reading the input, the round index and the state) are realizable, and
each round lengthens the code of the state by at most $W$, then the counted loop is realizable. -/
theorem Re.natFold (N W : α → ℕ) (init : α → σ) (g : α → ℕ → σ → σ) (hN : Re N) (hW : Re W)
    (hinit : Re init) (hg : Re (fun p : α × ℕ × σ => g p.1 p.2.1 p.2.2))
    (hgrow : ∀ a, ∀ i < N a, (enc (PolyKit.natFold (g a) (i + 1) (init a))).length ≤
      (enc (PolyKit.natFold (g a) i (init a))).length + W a) :
    Re (fun a => PolyKit.natFold (g a) (N a) (init a)) := by
  let step : α → ℕ × σ → ℕ × σ := fun a p => (p.1 + 1, g a p.1 p.2)
  have hit : ∀ a j, (step a)^[j] (0, init a) = (j, PolyKit.natFold (g a) j (init a)) := by
    intro a j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl
  have hstep : Re (fun p : α × (ℕ × σ) => step p.1 p.2) :=
    Re.pair (Re.succ (Re.fst (Re.snd Re.id))) hg
  have h := Re.loop N (fun a => W a + 1 + 1) (fun a => ((0 : ℕ), init a)) step hN
    (Re.succ (Re.succ hW)) (Re.pair (Re.const 0) hinit) hstep (by
      intro a i hi
      rw [hit, hit]
      have := hgrow a i hi
      simp only [length_enc_prod, length_enc_nat]
      omega)
  refine Re.congr (Re.snd h) fun a => ?_
  simp only [hit]

/-- **Counted loops with bounded states are realizable.** -/
theorem Re.natFoldB (N W : α → ℕ) (init : α → σ) (g : α → ℕ → σ → σ) (hN : Re N) (hW : Re W)
    (hinit : Re init) (hg : Re (fun p : α × ℕ × σ => g p.1 p.2.1 p.2.2))
    (hb : ∀ a, ∀ i ≤ N a, (enc (PolyKit.natFold (g a) i (init a))).length ≤ W a) :
    Re (fun a => PolyKit.natFold (g a) (N a) (init a)) :=
  Re.natFold N W init g hN hW hinit hg fun a i hi => by
    have := hb a (i + 1) hi
    omega

/-! ### Arithmetic -/

/-- **Addition is realizable.** If $f$ and $g$ are realizable, so is $a \mapsto f(a) + g(a)$. -/
theorem Re.add {f g : α → ℕ} (hf : Re f) (hg : Re g) : Re (fun a => f a + g a) := by
  have h := Re.natFold g (fun _ => 1) f (fun _ _ x => x + 1) hg (Re.const 1) hf
    (Re.succ (Re.snd (Re.snd Re.id))) (fun a i _ => by simp [natFold_succ])
  refine Re.congr h fun a => ?_
  generalize g a = n
  induction n with
  | zero => rfl
  | succ n ih => rw [natFold_succ, ih]; rfl

/-- **Truncated subtraction is realizable.** If $f$ and $g$ are realizable, so is
$a \mapsto f(a) - g(a)$. -/
theorem Re.sub {f g : α → ℕ} (hf : Re f) (hg : Re g) : Re (fun a => f a - g a) := by
  have h := Re.natFold g (fun _ => 0) f (fun _ _ x => x - 1) hg (Re.const 0) hf
    (Re.pred (Re.snd (Re.snd Re.id))) (fun a i _ => by simp [natFold_succ])
  refine Re.congr h fun a => ?_
  generalize g a = n
  induction n with
  | zero => rfl
  | succ n ih => rw [natFold_succ, ih]; omega

/-- **Sum over a range.** -/
def sumB (N : ℕ) (f : ℕ → ℕ) : ℕ := PolyKit.natFold (fun i x => x + f i) N 0

private theorem sumB_eq (N : ℕ) (f : ℕ → ℕ) : sumB N f = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => rfl
  | succ N ih => rw [sumB, natFold_succ, ← sumB, ih, Finset.sum_range_succ]

/-- **Bounded sums are realizable.** If $N$, $W$ and $(a, i) \mapsto f(a, i)$ are realizable and
$f(a, i) \le W(a)$ for all $i < N(a)$, then $a \mapsto \sum_{i < N(a)} f(a, i)$ is realizable. -/
theorem Re.sumB {N W : α → ℕ} {f : α → ℕ → ℕ} (hN : Re N) (hW : Re W)
    (hf : Re (fun p : α × ℕ => f p.1 p.2)) (hb : ∀ a, ∀ i < N a, f a i ≤ W a) :
    Re (fun a => PolyKit.sumB (N a) (f a)) :=
  Re.natFold N W (fun _ => 0) (fun a i x => x + f a i) hN hW (Re.const 0)
    (Re.add (Re.snd (Re.snd Re.id)) (hf.comp (Re.pair (Re.fst Re.id) (Re.fst (Re.snd Re.id)))))
    (fun a i hi => by
      simp only [natFold_succ, enc_nat, List.length_replicate]
      have := hb a i hi
      omega)

/-- **Multiplication is realizable.** If $f$ and $g$ are realizable, so is $a \mapsto f(a) g(a)$. -/
theorem Re.mul {f g : α → ℕ} (hf : Re f) (hg : Re g) : Re (fun a => f a * g a) := by
  have h := Re.sumB (f := fun a _ => f a) hg hf (hf.comp (Re.fst Re.id)) (fun _ _ _ => le_rfl)
  refine Re.congr h fun a => ?_
  rw [sumB_eq, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

/-- **Fixed powers are realizable.** If $f$ is realizable, so is $a \mapsto f(a)^k$ for every fixed
$k$. -/
theorem Re.pow_const {f : α → ℕ} (hf : Re f) (k : ℕ) : Re (fun a => f a ^ k) := by
  induction k with
  | zero => simpa using Re.const (α := α) 1
  | succ k ih => simpa [pow_succ] using Re.mul ih hf

/-- **Case distinction on a proposition is realizable.** If the test $p$ and the maps $f$, $g$ are
realizable, so is $a \mapsto$ (if $p(a)$ then $f(a)$ else $g(a)$). -/
theorem Re.ite' {p : α → Prop} [DecidablePred p] {f g : α → β} (hp : Re (fun a => decide (p a)))
    (hf : Re f) (hg : Re g) : Re (fun a => if p a then f a else g a) :=
  Re.congr (Re.ite hp hf hg) fun a => by by_cases h : p a <;> simp [h]

/-- **Comparison is realizable.** If $f$ and $g$ are realizable, so is the test $f(a) \le g(a)$. -/
theorem Re.le {f g : α → ℕ} (hf : Re f) (hg : Re g) : Re (fun a => decide (f a ≤ g a)) :=
  Re.congr (Re.isZero (Re.sub hf hg)) fun a => by simp [Nat.sub_eq_zero_iff_le]

/-- **Strict comparison is realizable.** If $f$ and $g$ are realizable, so is the test
$f(a) < g(a)$. -/
theorem Re.lt {f g : α → ℕ} (hf : Re f) (hg : Re g) : Re (fun a => decide (f a < g a)) :=
  Re.congr (Re.le (Re.succ hf) hg) fun a => by simp

/-- **Equality of numbers is realizable.** If $f$ and $g$ are realizable, so is the test
$f(a) = g(a)$. -/
theorem Re.eq {f g : α → ℕ} (hf : Re f) (hg : Re g) : Re (fun a => decide (f a = g a)) :=
  Re.congr (Re.and (Re.le hf hg) (Re.le hg hf)) fun a => by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

/-- **Equality of Booleans is realizable.** If $f$ and $g$ are realizable, so is the test
$f(a) = g(a)$. -/
theorem Re.boolEq {f g : α → Bool} (hf : Re f) (hg : Re g) : Re (fun a => decide (f a = g a)) :=
  Re.congr (Re.not (Re.xor hf hg)) fun a => by cases f a <;> cases g a <;> rfl

/-- **Minimum is realizable.** If $f$ and $g$ are realizable, so is $a \mapsto \min(f(a), g(a))$. -/
theorem Re.min {f g : α → ℕ} (hf : Re f) (hg : Re g) : Re (fun a => min (f a) (g a)) :=
  Re.congr (Re.ite' (p := fun a => f a ≤ g a) (Re.le hf hg) hf hg) fun a => by
    by_cases h : f a ≤ g a
    · simp [h]
    · simp [h]; omega

/-- **Maximum is realizable.** If $f$ and $g$ are realizable, so is $a \mapsto \max(f(a), g(a))$. -/
theorem Re.max {f g : α → ℕ} (hf : Re f) (hg : Re g) : Re (fun a => max (f a) (g a)) :=
  Re.congr (Re.ite' (p := fun a => f a ≤ g a) (Re.le hf hg) hg hf) fun a => by
    by_cases h : f a ≤ g a
    · simp [h]
    · simp [h]; omega

/-- **Counting over a range.** The number of $i < N$ with $P(i)$. -/
def countB (N : ℕ) (P : ℕ → Bool) : ℕ := PolyKit.natFold (fun i x => if P i then x + 1 else x) N 0

/-- **Counting as a cardinality.** `countB N P` is the number of $i < N$ with $P(i)$ true. -/
theorem countB_eq (N : ℕ) (P : ℕ → Bool) :
    countB N P = ((Finset.range N).filter fun i => P i = true).card := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [countB, natFold_succ, ← countB, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : P N = true
    · rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem (by simp)]
    · simp [h]

private theorem countB_le (N : ℕ) (P : ℕ → Bool) : countB N P ≤ N := by
  rw [countB_eq]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **Bounded counting is realizable.** If $N$ and $(a, i) \mapsto P(a, i)$ are realizable, so is
the number of $i < N(a)$ with $P(a, i)$ true. -/
theorem Re.countB {N : α → ℕ} {P : α → ℕ → Bool} (hN : Re N)
    (hP : Re (fun p : α × ℕ => P p.1 p.2)) : Re (fun a => PolyKit.countB (N a) (P a)) :=
  Re.natFold N (fun _ => 1) (fun _ => 0) (fun a i x => if P a i then x + 1 else x) hN
    (Re.const 1) (Re.const 0)
    (Re.ite (hP.comp (Re.pair (Re.fst Re.id) (Re.fst (Re.snd Re.id))))
      (Re.succ (Re.snd (Re.snd Re.id))) (Re.snd (Re.snd Re.id)))
    (fun a i _ => by
      simp only [natFold_succ, enc_nat, List.length_replicate]
      split <;> omega)

/-- **Division is realizable.** If $f$ and $g$ are realizable, so is
$a \mapsto \lfloor f(a) / g(a) \rfloor$ (with $x / 0 = 0$). -/
theorem Re.div {f g : α → ℕ} (hf : Re f) (hg : Re g) : Re (fun a => f a / g a) := by
  have hc : Re (fun a => PolyKit.countB (f a) (fun q => decide ((q + 1) * g a ≤ f a))) :=
    Re.countB hf (Re.le (Re.mul (Re.succ (Re.snd Re.id)) (hg.comp (Re.fst Re.id)))
      (hf.comp (Re.fst Re.id)))
  have h := Re.ite' (p := fun a => g a = 0) (Re.isZero hg) (Re.const 0) hc
  refine Re.congr h fun a => ?_
  by_cases h0 : g a = 0
  · simp [h0]
  · simp only [h0, ite_false, countB_eq]
    have hpos : 0 < g a := Nat.pos_of_ne_zero h0
    have : ((Finset.range (f a)).filter fun q => decide ((q + 1) * g a ≤ f a) = true) =
        Finset.range (f a / g a) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
      rw [← Nat.le_div_iff_mul_le hpos]
      constructor
      · rintro ⟨_, h⟩; omega
      · intro h
        refine ⟨?_, by omega⟩
        exact lt_of_lt_of_le h (Nat.div_le_self _ _)
    rw [this, Finset.card_range]

/-- **Remainder is realizable.** If $f$ and $g$ are realizable, so is $a \mapsto f(a) \bmod g(a)$.
-/
theorem Re.mod {f g : α → ℕ} (hf : Re f) (hg : Re g) : Re (fun a => f a % g a) :=
  Re.congr (Re.sub hf (Re.mul hg (Re.div hf hg))) fun _ => (Nat.mod_eq_sub_mul_div).symm

/-- **Shifting right.** -/
theorem Re.shiftR {f g : α → ℕ} (hf : Re f) (hg : Re g) : Re (fun a => f a / 2 ^ g a) := by
  have key : ∀ (x n : ℕ), PolyKit.natFold (fun _ y => y / 2) n x = x / 2 ^ n := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih => rw [natFold_succ, ih, Nat.div_div_eq_div_mul, pow_succ]
  have h := Re.natFoldB g f f (fun _ _ y => y / 2) hg hf hf
    (Re.div (Re.snd (Re.snd Re.id)) (Re.const 2)) (fun a i _ => by
      simp only [key, enc_nat, List.length_replicate]
      exact Nat.div_le_self _ _)
  exact Re.congr h fun a => key _ _

/-- **Binary digits are realizable.** If $f$ and $g$ are realizable, so is digit $g(a)$ of $f(a)$.
-/
theorem Re.testBit {f g : α → ℕ} (hf : Re f) (hg : Re g) : Re (fun a => (f a).testBit (g a)) :=
  Re.congr (Re.eq (Re.mod (Re.shiftR hf hg) (Re.const 2)) (Re.const 1)) fun a => by
    rw [Nat.testBit_eq_decide_div_mod_eq]

/-- **Powers of two below a realizable bound.** -/
theorem Re.pow2 {E W : α → ℕ} (hE : Re E) (hW : Re W) (h : ∀ a, 2 ^ E a ≤ W a) :
    Re (fun a => 2 ^ E a) := by
  have key : ∀ n, PolyKit.natFold (fun _ (y : ℕ) => 2 * y) n 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [natFold_succ, ih, pow_succ]; ring
  have h2v : Re (fun p : α × ℕ × ℕ => 2 * p.2.2) :=
    (Re.add (Re.snd (Re.snd Re.id)) (Re.snd (Re.snd Re.id))).congr fun p => by ring
  have h := Re.natFold E W (fun _ => 1) (fun _ _ y => 2 * y) hE hW (Re.const 1)
    h2v (fun a i hi => by
      simp only [key, enc_nat, List.length_replicate, pow_succ]
      have := h a
      have : 2 ^ i ≤ 2 ^ E a := Nat.pow_le_pow_right (by norm_num) hi.le
      omega)
  exact Re.congr h fun a => key _

/-- **Reading binary digits.** $\mathrm{horner}\ b\ L = \sum_{j < L} b(j) 2^j$, computed from the
most significant digit down. -/
def horner (b : ℕ → Bool) (L : ℕ) : ℕ :=
  PolyKit.natFold (fun i v => 2 * v + if b (L - 1 - i) then 1 else 0) L 0

private theorem horner_aux (b : ℕ → Bool) (L i : ℕ) (hi : i ≤ L) :
    PolyKit.natFold (fun i v => 2 * v + if b (L - 1 - i) then 1 else 0) i 0 =
      ∑ j ∈ Finset.range i, (if b (L - i + j) then (1 : ℕ) else 0) * 2 ^ j := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [natFold_succ, ih (by omega), Finset.sum_range_succ', Finset.mul_sum]
    have e : L - 1 - i = L - (i + 1) + 0 := by omega
    rw [e, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show L - i + j = L - (i + 1) + (j + 1) by omega, pow_succ]
    ring

/-- **Horner's rule.** `horner b L` is $\sum_{j < L} b_j 2^j$. -/
theorem horner_eq (b : ℕ → Bool) (L : ℕ) :
    horner b L = ∑ j ∈ Finset.range L, (if b j then (1 : ℕ) else 0) * 2 ^ j := by
  rw [horner, horner_aux b L L le_rfl]
  simp

private theorem geom_two_lt (i : ℕ) : ∑ j ∈ Finset.range i, 2 ^ j < 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- **Partial Horner values.** After $i \le L$ rounds, Horner's rule for the top $i$ digits gives a
number below $2^i$. -/
theorem horner_partial_lt (b : ℕ → Bool) (L i : ℕ) (hi : i ≤ L) :
    PolyKit.natFold (fun i v => 2 * v + if b (L - 1 - i) then 1 else 0) i 0 < 2 ^ i := by
  rw [horner_aux b L i hi]
  calc _ ≤ ∑ j ∈ Finset.range i, 2 ^ j :=
        Finset.sum_le_sum fun j _ => by split <;> simp
    _ < 2 ^ i := geom_two_lt i

/-- **Reading binary digits is realizable** below a realizable bound $W \ge 2^L$. -/
theorem Re.horner {L W : α → ℕ} {b : α → ℕ → Bool} (hL : Re L) (hW : Re W)
    (hb : Re (fun p : α × ℕ => b p.1 p.2)) (hLW : ∀ a, 2 ^ L a ≤ W a) :
    Re (fun a => PolyKit.horner (b a) (L a)) := by
  have h2v : Re (fun p : α × ℕ × ℕ => 2 * p.2.2) :=
    (Re.add (Re.snd (Re.snd Re.id)) (Re.snd (Re.snd Re.id))).congr fun p => by ring
  have hidx : Re (fun p : α × ℕ × ℕ => (p.1, L p.1 - 1 - p.2.1)) :=
    Re.pair (Re.fst Re.id) (Re.sub (Re.pred (hL.comp (Re.fst Re.id))) (Re.fst (Re.snd Re.id)))
  have hbit : Re (fun p : α × ℕ × ℕ => b p.1 (L p.1 - 1 - p.2.1)) :=
    (hb.comp hidx).congr fun p => rfl
  have hbody : Re (fun p : α × ℕ × ℕ =>
      2 * p.2.2 + if b p.1 (L p.1 - 1 - p.2.1) then 1 else 0) :=
    Re.add h2v (Re.ite hbit (Re.const 1) (Re.const 0))
  refine Re.natFoldB L W (fun _ => 0)
    (fun a i v => 2 * v + if b a (L a - 1 - i) then 1 else 0) hL hW (Re.const 0) ?_ ?_
  · refine Re.congr hbody fun p => ?_
    rfl
  · intro a i hi
    simp only [enc_nat, List.length_replicate]
    have := horner_partial_lt (b a) (L a) i hi
    have : 2 ^ i ≤ 2 ^ L a := Nat.pow_le_pow_right (by norm_num) hi
    have := hLW a
    omega

/-! ### Bit strings and lists of numbers -/

/-- **The length of a bit string is realizable.** -/
theorem Re.length' : Re (fun l : List Bool => l.length) := by
  refine ⟨scan (fun (_ : Unit) _ => ((), [true])) (fun _ => []) (), polyScan _ _ _, ?_⟩
  intro l
  simp only [enc_bits, enc_nat]
  induction l with
  | nil => rfl
  | cons b l ih => simp [scan, ih, List.replicate_succ]

/-- **The tail of a bit string is realizable.** -/
theorem Re.tail' : Re (fun l : List Bool => l.tail) := ⟨List.tail, polyTail, fun _ => rfl⟩

/-- **The first bit of a bit string is realizable.** The first bit, or false for the empty string,
is realizable. -/
theorem Re.headD' : Re (fun l : List Bool => l.headD false) :=
  ⟨fun s => [s.headD false], (polyHead polyId).comp isPolyTime_singleton, fun _ => rfl⟩

private theorem getD_eq_headD_drop (t : List Bool) (i : ℕ) :
    t.getD i false = (t.drop i).headD false := by
  induction t generalizing i with
  | nil => simp
  | cons b t ih => cases i <;> simp

/-- **Lookup in a bit string is realizable.** -/
theorem Re.getD {t : α → List Bool} {i : α → ℕ} (ht : Re t) (hi : Re i) :
    Re (fun a => (t a).getD (i a) false) := by
  have key : ∀ (s : List Bool) n, PolyKit.natFold (fun _ (l : List Bool) => l.tail) n s =
      s.drop n := by
    intro s n
    induction n with
    | zero => rfl
    | succ n ih => rw [natFold_succ, ih, List.tail_drop]
  have h := Re.natFoldB i (fun a => (t a).length) t (fun _ _ l => l.tail) hi
    (Re.length'.comp ht) ht (Re.tail'.comp (Re.snd (Re.snd Re.id))) (fun a j _ => by
      simp [key])
  exact Re.congr (Re.headD'.comp h) fun a => by simp [key]

/-- **Code of an append.** The code of $l \mathbin{+\!\!+} l'$ is the code of $l$ followed by the
code of $l'$. -/
theorem enc_listNat_append (l l' : List ℕ) : enc (l ++ l') = enc l ++ enc l' := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

private theorem delimit_ne_nil (x : List Bool) : delimit x ≠ [] := by
  cases x <;> simp [delimit]

private theorem enc_listNat_eq_nil (l : List ℕ) : enc l = [] ↔ l = [] := by
  cases l <;> simp [delimit_ne_nil]

/-- **The tail of a list of numbers is realizable.** -/
theorem Re.lTail' : Re (fun l : List ℕ => l.tail) :=
  ⟨afterFrame, polyAfterFrame, fun l => by cases l <;> simp⟩

/-- **The head of a list of numbers is realizable.** The first entry, or $0$ for the empty list, is
realizable. -/
theorem Re.lHead' : Re (fun l : List ℕ => l.headD 0) :=
  ⟨firstFrame, polyFirstFrame, fun l => by cases l <;> simp⟩

/-- **The emptiness test of a list of numbers is realizable.** -/
theorem Re.lIsEmpty' : Re (fun l : List ℕ => l.isEmpty) := by
  refine ⟨(fun b => [b]) ∘ List.isEmpty, polyIsEmpty.comp isPolyTime_singleton, fun l => ?_⟩
  cases l <;> simp [delimit_ne_nil]

/-- **Appending a number to a list is realizable.** -/
theorem Re.lSnoc' : Re (fun p : List ℕ × ℕ => p.1 ++ [p.2]) := by
  refine ⟨fun s => firstFrame s ++ delimit (afterFrame s),
    polyAppend polyFirstFrame (polyAfterFrame.comp polyDelimit), fun p => ?_⟩
  simp [enc_listNat_append]

/-- **The code length of a list of numbers is realizable.** -/
theorem Re.lCodeLength' : Re (fun l : List ℕ => (enc l).length) :=
  Re.length'.comp (f := fun l : List ℕ => enc l) ⟨_root_.id, polyId, fun _ => rfl⟩

private theorem length_enc_listNat_ge (l : List ℕ) : l.length ≤ (enc l).length := by
  induction l with
  | nil => simp
  | cons x l ih => simp [length_delimit]; omega

/-- **Lookup in a list of numbers is realizable.** -/
theorem Re.lGetD {l : α → List ℕ} {i : α → ℕ} (hl : Re l) (hi : Re i) :
    Re (fun a => (l a).getD (i a) 0) := by
  have key : ∀ (s : List ℕ) n, PolyKit.natFold (fun _ (l : List ℕ) => l.tail) n s =
      s.drop n := by
    intro s n
    induction n with
    | zero => rfl
    | succ n ih => rw [natFold_succ, ih, List.tail_drop]
  have h := Re.natFoldB i (fun a => (enc (l a)).length) l (fun _ _ l => l.tail) hi
    (Re.lCodeLength'.comp hl) hl (Re.lTail'.comp (Re.snd (Re.snd Re.id))) (fun a j _ => by
      rw [key]
      conv_rhs => rw [← List.take_append_drop j (l a)]
      rw [enc_listNat_append, List.length_append]
      omega)
  refine Re.congr (Re.lHead'.comp h) fun a => ?_
  simp only [key]
  generalize i a = n
  generalize l a = s
  induction s generalizing n with
  | nil => simp
  | cons x s ih => cases n <;> simp

/-- **Checking every entry of a list is realizable.** -/
theorem Re.lAll {l : α → List ℕ} {P : α → ℕ → Bool} (hl : Re l)
    (hP : Re (fun p : α × ℕ => P p.1 p.2)) : Re (fun a => (l a).all (P a)) := by
  let g : α → ℕ → List ℕ × Bool → List ℕ × Bool := fun a _ s =>
    (s.1.tail, s.2 && (s.1.isEmpty || P a (s.1.headD 0)))
  have key : ∀ a (s : List ℕ) (acc : Bool) n, PolyKit.natFold (g a) n (s, acc) =
      (s.drop n, acc && (s.take n).all (P a)) := by
    intro a s acc n
    induction n generalizing s acc with
    | zero => simp
    | succ n ih =>
      rw [natFold_succ, ih]
      simp only [g, List.tail_drop, Prod.mk.injEq, true_and]
      rw [List.take_add_one, List.all_append, ← Bool.and_assoc]
      congr 1
      cases h : s.drop n with
      | nil => simp [List.getElem?_eq_none_iff.mpr (by simpa using h)]
      | cons x r =>
        have : s[n]? = some x := by
          rw [← List.head?_drop, h]; rfl
        simp [this]
  have hg : Re (fun p : α × ℕ × (List ℕ × Bool) => g p.1 p.2.1 p.2.2) :=
    Re.pair (Re.lTail'.comp (Re.fst (Re.snd (Re.snd Re.id))))
      (Re.and (Re.snd (Re.snd (Re.snd Re.id)))
        (Re.or (Re.lIsEmpty'.comp (Re.fst (Re.snd (Re.snd Re.id))))
          (hP.comp (Re.pair (Re.fst Re.id) (Re.lHead'.comp (Re.fst (Re.snd (Re.snd Re.id))))))))
  have h := Re.natFoldB (fun a => (enc (l a)).length) (fun a => 2 * (enc (l a)).length + 3)
    (fun a => (l a, true)) g (Re.lCodeLength'.comp hl)
    (Re.succ (Re.succ (Re.succ (Re.add (Re.lCodeLength'.comp hl) (Re.lCodeLength'.comp hl)) |>.congr
      fun a => by ring)))
    (Re.pair hl (Re.const true)) hg (fun a j _ => by
      rw [key]
      simp only [length_enc_prod, enc_bool, List.length_singleton]
      have : (enc ((l a).drop j)).length ≤ (enc (l a)).length := by
        conv_rhs => rw [← List.take_append_drop j (l a)]
        rw [enc_listNat_append, List.length_append]
        omega
      omega)
  refine Re.congr (Re.snd h) fun a => ?_
  rw [key]
  simp only [Bool.true_and]
  rw [List.take_of_length_le (length_enc_listNat_ge _)]

/-- **Appending realizable numbers.** If $l$ and $x$ are realizable, so is
$a \mapsto l(a) \mathbin{+\!\!+} [x(a)]$. -/
theorem Re.lSnoc {l : α → List ℕ} {x : α → ℕ} (hl : Re l) (hx : Re x) :
    Re (fun a => l a ++ [x a]) := Re.lSnoc'.comp (Re.pair hl hx)

end Cslib.Complexity.NisanWigderson.Amplification.PolyKit
