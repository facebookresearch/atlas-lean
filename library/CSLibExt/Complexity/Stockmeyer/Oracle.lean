/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Stockmeyer.PolyTime
public import MathlibExt.Computability.Complexity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The NP oracle of the approximate counter

A query is the encoding of a pair $(s, i)$, where $s$ encodes a triple $(x, r, w)$ of bit lists.
Writing $(k, j)$ for the pair that $i$ codes (Cantor pairing), $m = p(|x|)$ and
$T = 100 |w|^2$, the oracle answers whether $j \le T + 1$ and some list of $j$ distinct bit lists
of length $m$ consists of witnesses $v$ of $R(x, v)$ whose first $k$ hash bits, for the hash read
from $r$, vanish. The list together with $k$ and $j$ is a certificate of polynomial length, so the
oracle is in NP; on the queries of the approximate counter it answers $j \le \min(T + 1, c_k)$,
where $c_k$ is the size of the bucket of level $k$.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.Stockmeyer

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.AffineHashGF2

/-- **Verifier of the approximate-counting oracle.** On a query $q$ and a certificate $c$, decode
$q$ as a pair $(s, i)$, $s$ as a triple $(x, r, w)$ and $c$ as a triple $(k, j, L)$; accept when
$i$ is the Cantor pair of $(k, j)$, $j \le 100 |w|^2 + 1$ and $L$ is a list of $j$ distinct
bit lists of length $p(|x|)$ satisfying $R(x, \cdot)$ whose first $k$ hash bits vanish. -/
def verifier (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (qw : List Bool × List Bool) : Bool :=
  decide (Nat.pair (decodeD qw.2 : ℕ × ℕ × List (List Bool)).1
      (decodeD qw.2 : ℕ × ℕ × List (List Bool)).2.1 = (decodeD qw.1 : List Bool × ℕ).2) &&
    decide ((decodeD qw.2 : ℕ × ℕ × List (List Bool)).2.1 ≤
      100 * (decodeD (decodeD qw.1 : List Bool × ℕ).1 :
        List Bool × List Bool × List Bool).2.2.length ^ 2 + 1) &&
    listOk R (decodeD (decodeD qw.1 : List Bool × ℕ).1 : List Bool × List Bool × List Bool).1
      (decodeD (decodeD qw.1 : List Bool × ℕ).1 : List Bool × List Bool × List Bool).2.1
      (p.eval (decodeD (decodeD qw.1 : List Bool × ℕ).1 :
        List Bool × List Bool × List Bool).1.length)
      (decodeD qw.2 : ℕ × ℕ × List (List Bool)).1 (decodeD qw.2 : ℕ × ℕ × List (List Bool)).2.1
      (decodeD qw.2 : ℕ × ℕ × List (List Bool)).2.2

/-- **Certificate-length bound of the approximate-counting oracle.** The polynomial
$4X + 2 + (100X^2 + 1)(6p + 1)$. -/
noncomputable def witnessBound (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 2 +
    (Polynomial.C 100 * Polynomial.X ^ 2 + Polynomial.C 1) * (Polynomial.C 6 * p + Polynomial.C 1)

/-- **The approximate-counting oracle.** A query $q$ is accepted when some certificate of length
at most the certificate-length bound at $|q|$ is accepted by the verifier. -/
noncomputable def oracle (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) :
    DecisionProblem := fun q =>
  @decide (∃ w : List Bool, w.length ≤ (witnessBound p).eval q.length ∧
    verifier p R (q, w) = true) (Classical.propDecidable _)

private theorem isPolyTime_verifier (p : Polynomial ℕ) {R : List Bool × List Bool → Bool}
    (hR : IsPolyTime R) : IsPolyTime (verifier p R) := by
  have d1 : IsPolyTime (decodeD (α := List Bool × ℕ)) := PolyDecode.isPolyTime_decodeD
  have d2 : IsPolyTime (decodeD (α := List Bool × List Bool × List Bool)) :=
    PolyDecode.isPolyTime_decodeD
  have d3 : IsPolyTime (decodeD (α := ℕ × ℕ × List (List Bool))) := PolyDecode.isPolyTime_decodeD
  have hq : IsPolyTime fun qw : List Bool × List Bool => (decodeD qw.1 : List Bool × ℕ) := by
    fun_prop
  have hs : IsPolyTime fun qw : List Bool × List Bool =>
      (decodeD (decodeD qw.1 : List Bool × ℕ).1 : List Bool × List Bool × List Bool) := by
    fun_prop
  have hw : IsPolyTime fun qw : List Bool × List Bool =>
      (decodeD qw.2 : ℕ × ℕ × List (List Bool)) := by
    fun_prop
  have hl := isPolyTime_listOk hR (isPolyTime_fun_fst hs)
    (isPolyTime_fun_fst (isPolyTime_fun_snd hs))
    (isPolyTime_fun_polyEval p (isPolyTime_fun_length (isPolyTime_fun_fst hs)))
    (isPolyTime_fun_fst hw) (isPolyTime_fun_fst (isPolyTime_fun_snd hw))
    (isPolyTime_fun_snd (isPolyTime_fun_snd hw))
  unfold verifier
  exact isPolyTime_fun_and (isPolyTime_fun_and (by fun_prop) (by fun_prop)) hl

/-- **The approximate-counting oracle is in NP.** -/
theorem oracle_mem_NP (p : Polynomial ℕ) {R : List Bool × List Bool → Bool}
    (hR : IsPolyTime R) : oracle p R ∈ NP :=
  ⟨witnessBound p, verifier p R, isPolyTime_verifier p hR, fun q => by simp [oracle]⟩

private theorem listOk_shape {R : List Bool × List Bool → Bool} {x rl : List Bool} {m k j : ℕ}
    {ws : List (List Bool)} (h : listOk R x rl m k j ws = true) :
    ws.length = j ∧ ∀ w ∈ ws, w.length = m := by
  simp only [listOk, witnessOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, fun w hw => (h.2 w hw).1.1.1⟩

/-- **Length of a query of the approximate counter.** The query encoding the pair $(s, i)$, where
$s$ encodes $(x, r, w)$, has length $6(6|x| + 6|r| + 3|w| + 2) + 1 + \lvert i \rvert_2$, where
$\lvert i \rvert_2$ is the number of binary digits of $i$. -/
theorem length_query (x rl prec : List Bool) (i : ℕ) :
    (bitEncode (bitEncode (x, rl, prec), i)).length =
      2 * (3 * (6 * x.length + 6 * rl.length + 3 * prec.length + 2)) + 1 + i.size := by
  simp only [length_encode_prod, length_encode_bits, BinaryNatEncoding.length_bitEncode]
  omega

private theorem length_certificate (k j : ℕ) (ws : List (List Bool)) (m : ℕ)
    (hws : ∀ w ∈ ws, w.length = m) :
    (bitEncode (k, j, ws)).length ≤ 2 * k.size + 2 * j.size + 2 + ws.length * (6 * m + 1) := by
  simp only [length_encode_prod, BinaryNatEncoding.length_bitEncode]
  have := length_encode_list_le ws (3 * m) (fun w hw => by rw [length_encode_bits, hws w hw])
  have h2 : ws.length * (2 * (3 * m) + 1) = ws.length * (6 * m + 1) := by ring
  rw [h2] at this
  omega

/-- **Answers of the approximate-counting oracle.** On the query encoding $(s, i)$, where $s$
encodes $(x, r, w)$ and $i$ is the Cantor pair of $(k, j)$, the oracle answers whether
$j \le 100 |w|^2 + 1$ and $j \le c_k$, where $c_k$ is the size of the bucket of level $k$ of
$\{v \in \{0,1\}^{p(|x|)} : R(x, v)\}$ for the hash read from $r$. -/
theorem oracle_query (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (x rl prec : List Bool) (i : ℕ) :
    oracle p R (bitEncode (bitEncode (x, rl, prec), i)) =
      decide ((Nat.unpair i).2 ≤ 100 * prec.length ^ 2 + 1 ∧
        (Nat.unpair i).2 ≤ (bucket (Finset.univ.filter
          fun w : Fin (p.eval x.length) → Bool => R (x, List.ofFn w) = true)
          (hashOfBits (p.eval x.length) rl).1 (hashOfBits (p.eval x.length) rl).2
          (Nat.unpair i).1).card) := by
  unfold oracle
  rw [decide_eq_decide]
  simp only [verifier, decodeD_bitEncode, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨w, -, ⟨hpair, hj⟩, hl⟩
    have hu : Nat.unpair i = ((decodeD w : ℕ × ℕ × List (List Bool)).1,
        (decodeD w : ℕ × ℕ × List (List Bool)).2.1) := by
      rw [← hpair, Nat.unpair_pair]
    rw [hu]
    exact ⟨hj, (exists_listOk_iff R x rl _ _ _).1 ⟨_, hl⟩⟩
  · rintro ⟨hj, hc⟩
    obtain ⟨ws, hws⟩ := (exists_listOk_iff R x rl _ _ _).2 hc
    obtain ⟨hlen, hm⟩ := listOk_shape hws
    refine ⟨bitEncode ((Nat.unpair i).1, (Nat.unpair i).2, ws), ?_, ⟨?_, ?_⟩, ?_⟩
    · have hc := length_certificate (Nat.unpair i).1 (Nat.unpair i).2 ws _ hm
      rw [length_query]
      set L := 2 * (3 * (6 * x.length + 6 * rl.length + 3 * prec.length + 2)) + 1 + i.size
        with hL
      have hk : (Nat.unpair i).1.size ≤ L :=
        (Nat.size_le_size (Nat.unpair_left_le i)).trans (by omega)
      have hk' : (Nat.unpair i).2.size ≤ L :=
        (Nat.size_le_size (Nat.unpair_right_le i)).trans (by omega)
      have hn : prec.length ≤ L := by omega
      have hx : x.length ≤ L := by omega
      have hpm : p.eval x.length ≤ p.eval L := MetaMathlibExt.TM2Composition.eval_mono p hx
      have hjL : (Nat.unpair i).2 ≤ 100 * L ^ 2 + 1 := by
        have := Nat.pow_le_pow_left hn 2
        linarith
      have hmul : ws.length * (6 * p.eval x.length + 1) ≤
          (100 * L ^ 2 + 1) * (6 * p.eval L + 1) := by
        rw [hlen]
        exact Nat.mul_le_mul hjL (by omega)
      simp only [witnessBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
      linarith
    · simpa only [decodeD_bitEncode] using Nat.pair_unpair i
    · simpa only [decodeD_bitEncode] using hj
    · simpa only [decodeD_bitEncode] using hws

end MetaMathlibExt.Complexity.Stockmeyer
