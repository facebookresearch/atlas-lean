/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KFlowAndCompression.Counting
import Mathlib.Tactic

/-!
# Verifying the ballots

The advice fixes the rosters, but does not assert the result of any ballot. A certificate
supplies the two preimages for every ballot it claims is successful.
-/

@[expose] public section

namespace Cslib.Complexity.AndCompression

open PolynomialEncoding Check Finset MetaMathlibExt MetaMathlibExt.BitstringEncoding FrameLoop
open MathlibExt.Complexity.AffineHash

private theorem all_iff {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    k ≤ #{i | P i} ↔ ∀ i, P i := by
  have he := card_filter_eq_iff (s := univ) (p := P)
  rw [← (card_filter_le univ P).ge_iff_eq] at he
  simpa using he

private theorem vote_handles {A R X : Type} [BitstringEncoding A]
    {V : Check A} {q u n d k : ℕ} {e : X → A}
    (S : X → Finset R) (c : R → Bits d) (a : Roster n d k)
    (hu : 2 * (6 * (n + 1)) ≤ u)
    (h : ∀ m : Seed d k, V.Handles q e (fun x => ∃ r ∈ S x, eval m (c r) = 0)) :
    V.batch.batch.Handles (cost u (cost u q)) e (fun x => accepts c a (S x)) := by
  classical
  let F (i : Fin (2 * (6 * (n + 1)))) (j : Fin 2) := if j = 0 then (a i).1 else (a i).2
  have h₂ : 2 ≤ u := by omega
  have hh (i) := batch_handles h₂ h₂ (fun j => h (F i j))
  have hh' (i) : V.batch.Handles (cost u q) e (fun x =>
      (∃ r ∈ S x, eval (a i).1 (c r) = 0) ∧ (∃ r ∈ S x, eval (a i).2 (c r) = 0)) := by
    refine (hh i).congr fun x => ?_
    rw [all_iff, Fin.forall_fin_two]
    simp [F]
  have hq : 2 * (6 * (n + 1)) / 2 + 1 ≤ u := by omega
  refine (batch_handles hu hq hh').congr fun x => ?_
  simp only [accepts, BlackBoxCoinFixing.vote, decide_eq_true_eq, Nat.succ_le_iff]
  congr!

private theorem matrix_bound {d k : ℕ} (h : Seed d k) :
    (bitEncode (matrixTape h)).length ≤ k * (2 * (3 * (d + 1)) + 1) := by
  apply array_bound
  intro i
  rw [length_bitEncode_bits, List.length_cons, tape, List.length_ofFn]

private theorem block_bound {t : ℕ} (r : Fin 64 → Word t) :
    (bitEncode (block r)).length ≤ 64 * (2 * (3 * t) + 1) := by
  apply array_bound
  intro i
  rw [length_bitEncode_bits, List.length_ofFn]

/-- A slot described by polynomially many bits on which `run` computes the given probe. -/
def Implements {n m : ℕ} (run : List Bool × List Bool × Bool × List Bool → List Bool)
    (p : Polynomial ℕ) (f : Word n → Bool → Word (width m) → Word m) : Prop :=
  ∃ a : List Bool, a.length ≤ p.eval n ∧ ∀ x b r,
    run (a, List.ofFn x, b, List.ofFn r) = List.ofFn (f x b r)

private def allowance {R : Type} [Semiring R] (u : R) : ℕ → R
  | 0 => 0
  | j + 1 => cost u (allowance u j)

private theorem allowance_eval (u : Polynomial ℕ) (j n : ℕ) :
    (allowance u j).eval n = allowance (u.eval n) j := by
  induction j with
  | zero => simp [allowance]
  | succ j ih => simp [allowance, cost, ih]

private def slotCheck {run : Run} (hr : PolyRaw run) : Check Tape :=
  let one := (doneCheck _).guess (raw_innerOk hr)
  let level := one.batch.batch.guess raw_levelOk
  (level.batch.guess raw_outerOk).batch.batch

private def capacity {R : Type} [Semiring R] (x z : R) := 10 ^ 9 * (x + z + 1) ^ 2

private theorem slot_handles {run : Run} (hr : PolyRaw run) {p : Polynomial ℕ} {n m : ℕ}
    (hm : m ≤ p.eval n) (f : Word n → Bool → Word (width m) → Word m)
    (hf : Implements run p f) (h : Coins n (width m) m) :
    (slotCheck hr).Handles (allowance (capacity n (p.eval n)) 8) List.ofFn
      (fun x => verdict h (f x)) := by
  classical
  obtain ⟨a, ha, he⟩ := hf
  let t := width m
  let D := 64 * t
  let B := n + p.eval n + 1
  let u := capacity n (p.eval n)
  have hB : B ≤ B ^ 2 := Nat.le_self_pow (by decide) _
  have hu : u = 10 ^ 9 * B ^ 2 := rfl
  have hg : D + 64 * m + 56 ≤ 9000 * B := by unfold D t width B; omega
  have hb : 1 ≤ B := by unfold B; omega
  have hm' : m ≤ B := by unfold B; omega
  have hn : n ≤ B := by unfold B; omega
  have ht : t ≤ 128 * B := by unfold t width B; omega
  have ha' : a.length ≤ B := by unfold B; omega
  have mat {d k : ℕ} (s : Seed d k) (hd : d ≤ 9000 * B) (hk : k ≤ 9000 * B) :
      (bitEncode (matrixTape s)).length ≤ 500000000 * B ^ 2 := by
    refine (matrix_bound s).trans ?_
    have h₁ : 2 * (3 * (d + 1)) + 1 ≤ 54007 * B := by omega
    nlinarith only [Nat.mul_le_mul hk h₁, Nat.zero_le (B ^ 2)]
  let Z := (Fin 64 → Word m) × Word D
  let X := Word n × Z
  let outer := fun z : X => (List.ofFn z.1, point z.2)
  let inner := fun z : X × Word 64 => (outer z.1, List.ofFn z.2)
  let S := fun z : X × Word 64 => fiber (copies (f z.1.1) z.2) z.1.2.1
  let one := (doneCheck _).guess (raw_innerOk hr)
  have ihit {k : ℕ} (hk : k ≤ D) (s : Seed D k) :
      one.Handles (allowance u 1) inner (fun z => ∃ r ∈ S z, eval s (rows r) = 0) := by
    have hs : (bitEncode (t, a, matrixTape s)).length ≤ u := by
      have hh := mat s (by omega) (by omega)
      have hsize : t.size ≤ t := Nat.size_le.mpr Nat.lt_two_pow_self
      rw [PolyRaw.encode_pair, List.length_append, length_delimit,
        BinaryNatEncoding.length_bitEncode, PolyRaw.encode_pair, List.length_append,
        length_delimit, length_bitEncode_bits]
      omega
    have hw (r : Fin 64 → Word t) : (bitEncode (block r)).length ≤ u :=
      (block_bound r).trans (by omega)
    refine (guess_handles (raw_innerOk hr) (e := inner) (P := fun z r =>
      r ∈ S z ∧ eval s (rows r) = 0) block (done_handles _) (t, a, matrixTape s) hs hw
        (fun z w => inner_iff a f he s z.1.1 z.1.2.1 _ z.2 w)).congr ?_
    intro z; simp
  let test := fun (x : Word n) (b : Word 64) (y : Fin 64 → Word m) (k : Fin (D + 1)) =>
    accepts rows (h.1 k) (fiber (copies (f x) b) y)
  let level := one.batch.batch.guess raw_levelOk
  have ihlevel (k : Fin (D + 1)) : level.Handles (allowance u 4) outer
      (fun z => ∃ b, Padded z.2.2 k.val ∧ test z.1 b z.2.1 k) := by
    have hc := vote_handles (e := inner) S rows (h.1 k) (u := u) (by omega)
      (ihit (Nat.le_of_lt_succ k.isLt))
    have hs : (bitEncode k.val).length ≤ u := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr (Nat.lt_two_pow_self : k.val < 2 ^ k.val)).trans (by omega)
    have hw (b : Word 64) : (bitEncode (List.ofFn b)).length ≤ u := by
      rw [length_bitEncode_bits, List.length_ofFn]; omega
    exact guess_handles raw_levelOk (e := outer) (P := fun z _ => Padded z.2.2 k.val)
      List.ofFn hc k.val hs hw (fun z w => level_iff _ _ _ _ w)
  let T := fun x => projection (test x)
  have ihlevel' : level.batch.Handles (allowance u 5) outer (fun z => z.2 ∈ T z.1) := by
    refine (batch_handles (u := u) (r := 1) (by omega) (by omega) ihlevel).congr ?_
    intro z
    rw [Nat.succ_le_iff, card_pos]
    simp only [Finset.Nonempty, mem_filter, mem_univ, true_and, T, projection]
    exact exists_comm
  have ohit (s : Seed (64 * m + D) (D + 56)) :
      (level.batch.guess raw_outerOk).Handles (allowance u 6) List.ofFn
        (fun x : Word n => ∃ z ∈ T x, eval s (paddedRows z) = 0) := by
    have hs : (bitEncode (m, D, matrixTape s)).length ≤ u := by
      have hh := mat s (by omega) (by omega)
      have hsize : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
      have hd : D.size ≤ D := Nat.size_le.mpr Nat.lt_two_pow_self
      rw [PolyRaw.encode_pair, List.length_append, length_delimit,
        BinaryNatEncoding.length_bitEncode, PolyRaw.encode_pair, List.length_append,
        length_delimit, BinaryNatEncoding.length_bitEncode]
      omega
    have hw (z : Z) : (bitEncode (point z)).length ≤ u := by
      rw [point, PolyRaw.encode_pair, List.length_append, length_delimit, length_bitEncode_bits,
        List.length_ofFn]
      have := block_bound z.1
      omega
    refine (guess_handles raw_outerOk (e := List.ofFn) (P := fun _ z => eval s (paddedRows z) = 0)
      point ihlevel' (m, D, matrixTape s) hs hw (fun _ w => outer_iff s _ w)).congr ?_
    intro x
    exact exists_congr fun _ => and_comm
  exact vote_handles T paddedRows h.2 (u := u) (by omega) ohit

/-- Fix a polynomial `p` and one raw polynomial-time evaluator `run` with `PolyRaw run`.
For `m ≤ p.eval n`, consider any list of at most `budget n m` slots. The same `run` must
implement every slot's probe on every query, with at most `p.eval n` advice bits per slot.
One polynomial-time verifier and one polynomial `q` work for all such lists. Each list has
advice of length at most `q.eval n` such that, for every input, all slots pass the two-stage
vote exactly when the verifier accepts some witness of length at most `q.eval n`. -/
theorem exists_verifier (p : Polynomial ℕ)
    {run : List Bool × List Bool × Bool × List Bool → List Bool} (hr : PolyRaw run) :
    ∃ (q : Polynomial ℕ) (V : (List Bool × List Bool) × List Bool → Bool), IsPolyTime V ∧
      ∀ (n m : ℕ), m ≤ p.eval n →
      ∀ S : List ((Word n → Bool → Word (width m) → Word m) × Coins n (width m) m),
        S.length ≤ budget n m → (∀ s ∈ S, Implements run p s.1) →
        ∃ a : List Bool, a.length ≤ q.eval n ∧ ∀ x : Word n,
          (∀ s ∈ S, verdict s.2 (s.1 x) = true) ↔
            ∃ w : List Bool, w.length ≤ q.eval n ∧ V ((List.ofFn x, a), w) := by
  let V := (slotCheck hr).batch
  have hv : PolyRaw (fun x : (Tape × Tape) × Tape => V.run (x.1.1, x.1.2, x.2)) :=
    ((PolyRaw.fst.comp PolyRaw.fst).pair
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd)).comp V.raw
  refine ⟨allowance (capacity Polynomial.X p) 9, _, hv.isPolyTime, ?_⟩
  intro n m hm S hlen hs
  have ub : S.length ≤ capacity n (p.eval n) := by
    refine hlen.trans ?_
    unfold budget width capacity
    have hh := Nat.mul_le_mul (show m + 1 ≤ n + p.eval n + 1 by omega)
      (show n + 1 ≤ n + p.eval n + 1 by omega)
    nlinarith
  have h (i : Fin S.length) := slot_handles hr hm (S.get i).1 (hs _ (List.get_mem S i)) (S.get i).2
  have hb : V.Handles (allowance (capacity n (p.eval n)) 9) List.ofFn
      (fun x : Word n => ∀ s ∈ S, verdict s.2 (s.1 x)) := by
    refine (batch_handles ub ub h).congr fun x => ?_
    rw [all_iff, List.forall_mem_iff_get]
  simp only [allowance_eval, capacity, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  obtain ⟨a, ha, hv'⟩ := hb
  refine ⟨a, ha, fun x => ⟨(hv' x).1, ?_⟩⟩
  rintro ⟨w, _, hw⟩
  exact (hv' x).2 w hw

end Cslib.Complexity.AndCompression
