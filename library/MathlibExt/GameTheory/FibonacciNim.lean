/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import MathlibExt.GameTheory.SpragueGrundyZero
import Mathlib.Tactic

/-!
# Winning threshold in Fibonacci Nim

**The smallest summand controls play.** With $n>0$ counters and current removal limit $r$, the
next player loses precisely when the least Zeckendorf summand of $n$ exceeds $r$. Otherwise
that summand itself is a legal winning removal. The empty heap is terminal for every limit.

Source: U. Larsson and S. Rubinstein-Salzedo, [*Grundy values of Fibonacci nim*](https://arxiv.org/pdf/1410.0332v2),
arXiv:1410.0332v2 (19 May 2015), §§3–4, Theorem 4.1 and its proof, pp. 3–4, crediting Whinihan.
-/

@[expose] public section

namespace MetaMathlibExt.SpragueGrundy.FibonacciNim

open Nat (fib zeckendorf)

/-- **Fibonacci Nim position.** The starting pair is $(n,r)$: heap size and current limit.
Either player may take a positive $k$ not exceeding either component, leaving $(n-k,2k)$.
Play is normal, so a player with no move loses. The standard initial limit for a fresh heap
is $n-1$; the position here allows any limit, including zero.

Source: U. Larsson and S. Rubinstein-Salzedo, [*Grundy values of Fibonacci nim*](https://arxiv.org/pdf/1410.0332v2),
arXiv:1410.0332v2 (19 May 2015), §1, pp. 1–2. -/
abbrev game (n r : ℕ) : ImpartialGame where
  Pos := ℕ × ℕ
  eqDec := inferInstance
  moves p := (Finset.Icc 1 (min p.1 p.2)).image fun k => (p.1 - k, 2 * k)
  rank := Prod.fst
  rank_lt := by
    rintro ⟨p,r⟩ _ h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    simp only [le_min_iff] at h2
    dsimp at *; omega
  start := (n,r)

/-- **Least Zeckendorf summand.** For $n>0$, return the Fibonacci number indexed last in the
canonical descending list of nonconsecutive indices of $n$. At $n=0$ this natural-valued
function returns zero; the game theorems treat the terminal position separately, not as a
heap with a finite winning threshold.

Source: U. Larsson and S. Rubinstein-Salzedo, [*Grundy values of Fibonacci nim*](https://arxiv.org/pdf/1410.0332v2),
arXiv:1410.0332v2 (19 May 2015), §3, p. 3, for $z_1$ at positive heaps; the paper uses infinity
for a missing summand, whereas the zero default here is not used to test the empty heap. -/
def leastSummand (n : ℕ) : ℕ := fib ((zeckendorf n).getLast?.getD 0)

private abbrev value (l : List ℕ) := (l.map fib).sum
private abbrev Gap (x y : ℕ) := y + 2 ≤ x
private local instance : IsTrans ℕ Gap := ⟨fun _ _ _ h g => by unfold Gap at *; omega⟩

private theorem valid {l : List ℕ} : l.IsZeckendorfRep ↔ l.Pairwise Gap ∧ ∀ i ∈ l, 2 ≤ i := by
  simp [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append]

private theorem nonempty_digits {n : ℕ} (hn : 0 < n) : zeckendorf n ≠ [] := by
  intro h
  have := Nat.sum_zeckendorf_fib n
  simp [h] at this
  omega

private theorem least_le (n : ℕ) : leastSummand n ≤ n := by
  cases h : (zeckendorf n).getLast? with
  | none => simp [leastSummand, h]
  | some t =>
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fib) (List.mem_of_getLast? h))
    simpa [leastSummand, h] using this

-- A nonempty lower block with all its indices separated from a higher block retains its
-- last digit when the higher block is added.
private theorem append_lower {l : List ℕ} (hl : l.IsZeckendorfRep) {m : ℕ} (hm : 0 < m)
    (gap : ∀ i ∈ l, ∀ j ∈ zeckendorf m, Gap i j) :
    leastSummand (value l + m) = leastSummand m := by
  have hrep := valid.mp (Nat.isZeckendorfRep_zeckendorf m)
  have rep : (l ++ zeckendorf m).IsZeckendorfRep := valid.mpr
    ⟨List.pairwise_append.mpr ⟨(valid.mp hl).1, hrep.1, gap⟩, fun i hi =>
      (List.mem_append.mp hi).elim ((valid.mp hl).2 i) (hrep.2 i)⟩
  have e := Nat.zeckendorf_sum_fib rep
  rw [List.map_append, List.sum_append, Nat.sum_zeckendorf_fib] at e
  have last := mt List.getLast?_eq_none_iff.mp (nonempty_digits hm)
  cases hlast : (zeckendorf m).getLast? <;> simp_all [leastSummand, value, List.getLast?_append]

private theorem idx_lt {m t j : ℕ} (hm : m < fib t) (hj : j ∈ zeckendorf m) : j < t := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fib) hj)
  rw [Nat.sum_zeckendorf_fib] at this
  exact lt_of_not_ge fun h => (hm.trans_le ((Nat.fib_mono h).trans this)).false

-- Borrow from a single Fibonacci summand. A small removal leaves F_(u+1) intact and
-- recurses on F_u - k. For a larger removal the entire remainder is already at most 2k.
private theorem borrow_fib (t k : ℕ) (hk : 0 < k) (hlt : k < fib t) :
    leastSummand (fib t - k) ≤ 2 * k := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    match t with
    | 0 | 1 => simp_all
    | u + 2 =>
      have hu : 0 < u := by
        by_contra! hz
        obtain rfl : u = 0 := by omega
        norm_num [Nat.fib_add_two] at hlt
        omega
      by_cases small : k < fib u
      · have rep : [u+1].IsZeckendorfRep := valid.mpr ⟨by simp, by simp; omega⟩
        have gap : ∀ i ∈ [u+1], ∀ j ∈ zeckendorf (fib u - k), Gap i j := by
          intro i hi j hj
          obtain rfl : i = u+1 := by simpa using hi
          have := idx_lt (Nat.sub_lt (Nat.fib_pos.mpr hu) hk) hj
          unfold Gap; omega
        have e := append_lower rep (Nat.sub_pos_of_lt small) gap
        have eq : fib (u+2) - k = value [u+1] + (fib u - k) := by
          simp only [Nat.fib_add_two, value, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero]; omega
        rw [eq, e]
        exact ih u (by omega) small
      · obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
        have hm : fib v ≤ fib v.succ := Nat.fib_le_fib_succ
        have h1 : fib (v + 2) = fib v + fib v.succ := Nat.fib_add_two
        have h2 : fib (v.succ + 2) = fib v.succ + fib (v + 2) := Nat.fib_add_two
        apply (least_le _).trans
        omega

private theorem split_digits {n : ℕ} (hn : 0 < n) : ∃ l t, zeckendorf n = l ++ [t] ∧
    2 ≤ t ∧ l.IsZeckendorfRep ∧ (∀ i ∈ l, Gap i t) ∧ value l + fib t = n ∧
    leastSummand n = fib t := by
  obtain hz | ⟨l,t,e⟩ := List.eq_nil_or_concat' (zeckendorf n)
  · exact (nonempty_digits hn hz).elim
  have hv := valid.mp (Nat.isZeckendorfRep_zeckendorf n)
  rw [e] at hv
  obtain ⟨⟨hl, _, hg⟩, hmin⟩ := (List.pairwise_append.mp hv.1), hv.2
  refine ⟨l,t,e, hmin t (by simp), valid.mpr ⟨hl, fun i hi => hmin i (by simp [hi])⟩,
    fun i hi => hg i hi t (by simp), ?_, ?_⟩
  · simpa [e, value] using Nat.sum_zeckendorf_fib n
  · simp [leastSummand, e]

/-- **Borrowing below the least summand.** If $0<k<z_1(n)$ for a positive heap $n$, the
smallest Zeckendorf summand remaining after the subtraction is at most $2k$.

Source: U. Larsson and S. Rubinstein-Salzedo, [*Grundy values of Fibonacci nim*](https://arxiv.org/pdf/1410.0332v2),
arXiv:1410.0332v2 (19 May 2015), §4, Lemma 4.3, p. 4, the $2k$ bound only. -/
theorem leastSummand_sub_le_double {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hlt : k < leastSummand n) :
    leastSummand (n - k) ≤ 2 * k := by
  obtain ⟨l,t,_,_,hl,hgap,hs,he⟩ := split_digits hn
  rw [he] at hlt
  have gap : ∀ i ∈ l, ∀ j ∈ zeckendorf (fib t - k), Gap i j := by
    intro i hi j hj
    have := idx_lt (Nat.sub_lt (by omega : 0 < fib t) hk) hj
    have bound := hgap i hi
    unfold Gap at *
    omega
  rw [show n - k = value l + (fib t - k) by omega, append_lower hl (Nat.sub_pos_of_lt hlt) gap]
  exact borrow_fib t k hk hlt

private theorem take_least {n : ℕ} (hn : 0 < n) :
    0 < leastSummand n ∧
      (n - leastSummand n = 0 ∨ 2 * leastSummand n < leastSummand (n - leastSummand n)) := by
  obtain ⟨l,t,_,ht,hl,hgap,hs,he⟩ := split_digits hn
  rw [he, ← hs, Nat.add_sub_cancel]
  refine ⟨Nat.fib_pos.mpr (by omega), ?_⟩
  cases last : l.getLast? with
  | none => left; simp [List.getLast?_eq_none_iff.mp last, value]
  | some j =>
    right
    have hj := hgap j (List.mem_of_getLast? last)
    have bound := Nat.fib_mono hj
    have step := Nat.fib_lt_fib_succ ht
    rw [Nat.fib_add_two] at bound
    change _ < fib ((zeckendorf (value l)).getLast?.getD 0)
    rw [Nat.zeckendorf_sum_fib hl, last]; simpa using (by omega : 2 * fib t < fib j)

private theorem moves_iff (N R n r : ℕ) (q : ℕ × ℕ) : q ∈ (game N R).moves (n,r) ↔
    ∃ k, 0 < k ∧ k ≤ n ∧ k ≤ r ∧ (n-k, 2*k) = q := by
  simp only [game, Finset.mem_image, Finset.mem_Icc, le_min_iff, and_assoc, Nat.succ_le_iff]

private theorem classify (N R n r : ℕ) :
    IsP (game N R) (n,r) ↔ n = 0 ∨ r < leastSummand n := by
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    rw [isP_iff]
    constructor
    · intro avoid
      by_contra! h
      obtain ⟨hk, hnext⟩ := take_least (Nat.pos_of_ne_zero h.1)
      let k := leastSummand n
      have hm := (moves_iff N R n r (n-k,2*k)).mpr ⟨k,hk,least_le n,h.2,rfl⟩
      exact avoid _ hm ((ih (n-k) (by dsimp [k]; omega) (2*k)).mpr hnext)
    · rintro h q hq
      obtain ⟨k,hk,hn,hr,rfl⟩ := (moves_iff N R n r q).mp hq
      have hsmall : k < leastSummand n := by omega
      have hbound := leastSummand_sub_le_double (by omega : 0 < n) hk hsmall
      have hrem : 0 < n-k := by have := least_le n; omega
      rw [ih _ (by omega)]
      omega

/-- **Losing positions in Fibonacci Nim.** For every heap $n$ and current removal cap $r$, the
position is losing for the player about to move exactly when the heap is empty or the cap is
strictly below the least Zeckendorf summand of $n$. A removal of $k$ sets the opponent's cap to
$2k$, and normal play is used throughout.

Source: U. Larsson and S. Rubinstein-Salzedo, [*Grundy values of Fibonacci nim*](https://arxiv.org/pdf/1410.0332v2),
arXiv:1410.0332v2 (19 May 2015), Theorem 4.1, pp. 3–4, attributed there to Whinihan (1963).
The explicit empty-heap disjunct implements the source's missing-summand convention. -/
theorem isP_iff_threshold (n r : ℕ) :
    IsP (game n r) (n, r) ↔ n = 0 ∨ r < leastSummand n := classify n r n r

/-- **Grundy-zero criterion.** A one-heap Fibonacci Nim position $(n,r)$ is equivalent in
normal-play impartial sums to a Nim heap of size zero if and only if $n=0$ or the least
Zeckendorf summand of the nonempty heap exceeds the current cap $r$.

Source: U. Larsson and S. Rubinstein-Salzedo, [*Grundy values of Fibonacci nim*](https://arxiv.org/pdf/1410.0332v2),
arXiv:1410.0332v2 (19 May 2015), Theorem 4.1 and proof, pp. 3–4, crediting Whinihan. -/
theorem grundy_zero_iff (n r : ℕ) :
    Equiv (game n r) (nimHeap 0) ↔ n = 0 ∨ r < leastSummand n := by
  rw [← isP_iff_threshold]
  constructor
  · intro h
    exact (isP_start_iff_of_equiv_nimHeap _ _ h).mpr rfl
  · intro h
    obtain ⟨g,hg⟩ := sprague_grundy (game n r)
    exact (isP_start_iff_of_equiv_nimHeap _ _ hg).mp h ▸ hg

/-- **A certified winning removal.** Let $k$ be the least Zeckendorf summand of a nonempty heap
$n$. If $k\le r$, taking exactly $k$ is legal and leaves a losing position with heap $n-k$ and
cap $2k$. The conclusion includes taking the entire heap when $n$ has just one summand.

Source: U. Larsson and S. Rubinstein-Salzedo, [*Grundy values of Fibonacci nim*](https://arxiv.org/pdf/1410.0332v2),
arXiv:1410.0332v2 (19 May 2015), §3 and proof of Theorem 4.1, pp. 3–4. -/
theorem take_least_wins {n r : ℕ} (hn : 0 < n) (hr : leastSummand n ≤ r) :
    let k := leastSummand n
    (n - k, 2 * k) ∈ (game n r).moves (n, r) ∧ IsP (game n r) (n - k, 2 * k) := by
  obtain ⟨hk, hnext⟩ := take_least hn
  exact ⟨(moves_iff ..).mpr ⟨_, hk, least_le n, hr, rfl⟩, (classify ..).mpr hnext⟩

end MetaMathlibExt.SpragueGrundy.FibonacciNim
