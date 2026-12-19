/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Stockmeyer.Oracle
public import CSLibExt.Complexity.Stockmeyer.Estimate
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# The oracle machine of the approximate counter

The machine asks its queries non-adaptively: the query number $i$ is the encoding of the pair
$(s, i)$, where $s$ is the input. After all queries, it reads the capped bucket sizes
$t_k = |\{j < T + 1 : \text{the answer to query } \langle k, j + 1 \rangle \text{ is yes}\}|$ for
$k \le m$, where $\langle \cdot, \cdot \rangle$ is Cantor pairing, and outputs the estimate
computed from them. Both the query function and the output function are polynomial-time.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.Stockmeyer

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.Classes MetaMathlibExt.AffineHashGF2

attribute [local fun_prop] isPolyTime_find_getD

/-- **Query function of the approximate counter.** On the input $s$ and a history $h$, the query
is the encoding of the pair $(s, |h|)$. -/
def nextQuery (a : List Bool × List (List Bool × Bool)) : List Bool :=
  bitEncode (a.1, a.2.length)

/-- **Count of positive answers at a level.** For a list $L$ of numbers, a level $k$ and a list
of answers $b$, the number of $j \in L$ with $b_{\langle k, j + 1 \rangle}$ true (missing
answers read as false). -/
def levelCount (L : List ℕ) (k : ℕ) (ans : List Bool) : ℕ :=
  (L.filter fun j => ans.getD (Nat.pair k (j + 1)) false).length

/-- **Output function of the approximate counter.** On the input $s$, decoded as $(x, r, w)$,
and a history $h$ with answers $b$, the estimate with threshold $T = 100 |w|^2$, top level
$p(|x|)$ and capped counts $t_k$ the number of $j \le T$ with $b_{\langle k, j + 1 \rangle}$
true. -/
def finalEstimate (p : Polynomial ℕ) (a : List Bool × List (List Bool × Bool)) : ℕ :=
  estimateOf (100 * (decodeD a.1 : List Bool × List Bool × List Bool).2.2.length ^ 2)
    (p.eval (decodeD a.1 : List Bool × List Bool × List Bool).1.length)
    (fun k => levelCount
      (List.range (100 * (decodeD a.1 : List Bool × List Bool × List Bool).2.2.length ^ 2 + 1))
      k (a.2.map Prod.snd))

/-- **The query function of the approximate counter is polynomial-time.** -/
theorem isPolyTime_nextQuery : IsPolyTime nextQuery := by
  have h : IsPolyTime fun a : List Bool × List (List Bool × Bool) => (a.1, a.2.length) := by
    fun_prop
  exact h.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

section poly

variable {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]

/-- **Counts of positive answers are polynomial-time.** The count at level $k(a)$ over the list
$L(a)$ and the answers $b(a)$ is polynomial-time when $L$, $k$ and $b$ are. -/
@[fun_prop]
theorem isPolyTime_levelCount {L : α → List ℕ} {k : α → ℕ} {ans : α → List Bool}
    (hL : IsPolyTime L) (hk : IsPolyTime k) (hans : IsPolyTime ans) :
    IsPolyTime fun a => levelCount (L a) (k a) (ans a) := by
  unfold levelCount
  fun_prop

end poly

-- The chosen level, read from a given list of candidate levels.
private def pickL (T : ℕ) (L : List ℕ) (t : ℕ → ℕ) : ℕ × ℕ :=
  ((L.map fun k => (k, t k)).find? fun q => decide (q.2 ≤ T)).getD (0, 0)

private theorem pick_fst_le (T m : ℕ) (t : ℕ → ℕ) : (pick T m t).1 ≤ m := by
  unfold pick
  cases h : ((List.range (m + 1)).map fun k => (k, t k)).find? (fun q => decide (q.2 ≤ T)) with
  | none => simp
  | some q =>
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
    simp only [Option.getD_some]
    have := List.mem_range.1 hk
    omega

/-- **The output function of the approximate counter is polynomial-time.** -/
theorem isPolyTime_finalEstimate (p : Polynomial ℕ) : IsPolyTime (finalEstimate p) := by
  have d : IsPolyTime (decodeD (α := List Bool × List Bool × List Bool)) :=
    PolyDecode.isPolyTime_decodeD
  have hs : IsPolyTime fun a : List Bool × List (List Bool × Bool) =>
      (decodeD a.1 : List Bool × List Bool × List Bool) := by fun_prop
  have hx : IsPolyTime fun a : List Bool × List (List Bool × Bool) =>
      (decodeD a.1 : List Bool × List Bool × List Bool).1 := isPolyTime_fun_fst hs
  have hw : IsPolyTime fun a : List Bool × List (List Bool × Bool) =>
      (decodeD a.1 : List Bool × List Bool × List Bool).2.2 :=
    isPolyTime_fun_snd (isPolyTime_fun_snd hs)
  have hT : IsPolyTime fun a : List Bool × List (List Bool × Bool) =>
      100 * (decodeD a.1 : List Bool × List Bool × List Bool).2.2.length ^ 2 := by fun_prop
  have hm : IsPolyTime fun a : List Bool × List (List Bool × Bool) =>
      p.eval (decodeD a.1 : List Bool × List Bool × List Bool).1.length := by fun_prop
  have hR1 := isPolyTime_range_of_le_length (isPolyTime_fun_succ hm) hx (p + 1)
    (fun a => by simp)
  have hR2 := isPolyTime_range_of_le_length (isPolyTime_fun_succ hT) hw
    (Polynomial.C 100 * Polynomial.X ^ 2 + 1) (fun a => by simp)
  have hans : IsPolyTime fun a : List Bool × List (List Bool × Bool) => a.2.map Prod.snd := by
    fun_prop
  have key : IsPolyTime fun z : ℕ × List ℕ × List ℕ × List Bool =>
      pickL z.1 z.2.1 (fun k => levelCount z.2.2.1 k z.2.2.2) := by
    unfold pickL
    fun_prop
  have hP : IsPolyTime fun a : List Bool × List (List Bool × Bool) =>
      pick (100 * (decodeD a.1 : List Bool × List Bool × List Bool).2.2.length ^ 2)
        (p.eval (decodeD a.1 : List Bool × List Bool × List Bool).1.length)
        (fun k => levelCount
          (List.range (100 * (decodeD a.1 : List Bool × List Bool × List Bool).2.2.length ^ 2 + 1))
          k (a.2.map Prod.snd)) :=
    (isPolyTime_fun_pair hT (isPolyTime_fun_pair hR1 (isPolyTime_fun_pair hR2 hans))).comp key
  have h2 := isPolyTime_fun_two_pow (isPolyTime_fun_fst hP) hx p (fun a => pick_fst_le _ _ _)
  exact isPolyTime_fun_mul (isPolyTime_fun_snd hP) h2

/-- **History of the approximate counter.** For an input $s$, an oracle $O$ and a number $F$, the
history of the first $F$ queries $(s, i)$ and their answers. -/
def history (O : List Bool → Bool) (s : List Bool) (F : ℕ) : List (List Bool × Bool) :=
  (List.range F).map fun i => (bitEncode (s, i), O (bitEncode (s, i)))

/-- **Runs of the approximate counter.** If every query $(s, i)$ with $i < F$ is within the cap,
the oracle computation with $F$ queries outputs the output function on the full history. -/
theorem evalOracle_nextQuery {β : Type} (cap F : ℕ) (fin : List Bool × List (List Bool × Bool) → β)
    (O : List Bool → Bool) (s : List Bool)
    (hcap : ∀ i < F, (bitEncode (s, i)).length ≤ cap) :
    evalOracle cap nextQuery fin O s F [] = fin (s, history O s F) := by
  suffices h : ∀ j k, k + j = F →
      evalOracle cap nextQuery fin O s j (history O s k) = fin (s, history O s F) by
    simpa [history] using h F 0 (by omega)
  intro j
  induction j with
  | zero => intro k hk; simp only [Nat.add_zero] at hk; subst hk; rfl
  | succ j ih =>
    intro k hk
    have hq : nextQuery (s, history O s k) = bitEncode (s, k) := by
      simp [nextQuery, history]
    rw [evalOracle, hq]
    simp only [hcap k (by omega), ↓reduceIte]
    have : history O s k ++ [(bitEncode (s, k), O (bitEncode (s, k)))] = history O s (k + 1) := by
      simp [history, List.range_succ]
    rw [this]
    exact ih (k + 1) (by omega)

private theorem length_filter_range_succ_le (n c : ℕ) :
    ((List.range n).filter fun j => decide (j + 1 ≤ c)).length = min c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n + 1 ≤ c
    · rw [List.filter_singleton, decide_eq_true h, Bool.cond_true, List.length_singleton]
      omega
    · rw [List.filter_singleton, decide_eq_false h, Bool.cond_false, List.length_nil]
      omega

private theorem estimateOf_congr (T m : ℕ) {t t' : ℕ → ℕ} (h : ∀ k ≤ m, t k = t' k) :
    estimateOf T m t = estimateOf T m t' := by
  have hp : pick T m t = pick T m t' := by
    unfold pick
    congr 2
    exact List.map_congr_left fun k hk => by rw [h k (by simp at hk; omega)]
  simp only [estimateOf, hp]

/-- **Output of the approximate counter.** On the input encoding $(x, r, w)$, with $m = p(|x|)$,
$T = 100 |w|^2$ and at least $(m + T + 2)^2$ queries, the output function applied to the history
with the approximate-counting oracle is the estimate computed from the capped bucket sizes
$\min(c_k, T + 1)$ for the hash read from $r$. -/
theorem finalEstimate_history (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (x rl prec : List Bool) (F : ℕ)
    (hF : (p.eval x.length + 100 * prec.length ^ 2 + 2) ^ 2 ≤ F) :
    finalEstimate p (bitEncode (x, rl, prec), history (oracle p R) (bitEncode (x, rl, prec)) F) =
      estimateOf (100 * prec.length ^ 2) (p.eval x.length) (fun k => min
        (bucket (Finset.univ.filter fun w : Fin (p.eval x.length) → Bool =>
          R (x, List.ofFn w) = true) (hashOfBits (p.eval x.length) rl).1
          (hashOfBits (p.eval x.length) rl).2 k).card (100 * prec.length ^ 2 + 1)) := by
  unfold finalEstimate
  rw [decodeD_bitEncode]
  dsimp only
  apply estimateOf_congr
  intro k hk
  unfold levelCount
  rw [← length_filter_range_succ_le]
  congr 1
  apply List.filter_congr
  intro j hj
  have hj' := List.mem_range.1 hj
  have hlt : Nat.pair k (j + 1) < F := by
    refine (Nat.pair_lt_max_add_one_sq k (j + 1)).trans_le (le_trans ?_ hF)
    exact Nat.pow_le_pow_left (by omega) 2
  simp only [history, List.map_map, Function.comp_def, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some,
    oracle_query, Nat.unpair_pair]
  simp only [decide_eq_decide]
  omega

end MetaMathlibExt.Complexity.Stockmeyer
