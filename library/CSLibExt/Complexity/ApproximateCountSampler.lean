/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.KarpLubyDefs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Sampling satisfying leaves using approximate completion counts

Sources: M. R. Jerrum, L. G. Valiant and V. V. Vazirani, *Random generation of combinatorial
structures from a uniform distribution*, Theoretical Computer Science 43 (1986), 169–188,
Theorem 3.3 and its proof, pp. 174–176 (not read; unverified), for the
sampler that branches in proportion to completion counts and for its exact uniformity. Background
on approximate DNF counting: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §7.8, Problem 7.4(2), pp. 270–271. Here counts at prefixes are
supplied. The factor in `likelihood` multiplies per-level ratio bounds along the path, as
inequality (3) in Jerrum–Valiant–Vazirani's proof of Theorem 3.3, p. 176, does for a constant
ratio; the induction on p. 176 there shows that outputs under approximate counts are solutions
extending the prefix. No runtime claim is made.
-/

@[expose] public section
open Finset MetaMathlibExt.Complexity.KeyTheorems.KarpLuby
open scoped BigOperators

namespace ApproximateCountSampler

/-- **DNF leaf test.** Interpret a list of clauses as an OR of terms, each a list of
variable/polarity pairs. A bit list assigns its indexed variables and defaults to false outside
its length; for an `n`-variable formula all indices should be below `n`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.4(2), pp. 270–271, asks about counting DNF models. This executable test uses the
library's DNF satisfaction convention. -/
def accepts (φ : List (List (ℕ × Bool))) (w : List Bool) : Bool :=
  φ.any fun term => term.all fun p => w[p.1]?.getD false == p.2

/-- **DNF test correctness.** The Boolean leaf test agrees with DNF satisfaction on the
assignment obtained from the list, including empty disjunctions and empty conjunctions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.4(2), pp. 270–271. This semantic connection is local. -/
theorem accepts_iff (φ : List (List (ℕ × Bool))) (w : List Bool) :
    accepts φ w = true ↔ dnfSat (fun i => w[i]?.getD false) φ := by simp [accepts, dnfSat]

/-- **Completion count.** Count the satisfying leaves of the binary trie extending prefix `p`
by exactly `k` bits, with the given Boolean leaf predicate `V` (in particular `accepts φ`).

Source: M. R. Jerrum, L. G. Valiant and V. V. Vazirani, *Random generation of combinatorial
structures from a uniform distribution*, Theoretical Computer Science 43 (1986), 169–188,
p. 175 (not read; unverified), the extension-counting function $\mathrm{Ext}_R(x,w)$. Background
on multiplicative DNF counts: Salil P. Vadhan, *Pseudorandomness*, published December 2012
version, §7.8, Problem 7.4(2), pp. 270–271. -/
def count (V : List Bool → Bool) : ℕ → List Bool → ℕ
  | 0, p => (V p).toNat
  | k + 1, p => count V k (p ++ [false]) + count V k (p ++ [true])

/-- **Exact cardinality of completions.** Equal-length suffixes are enumerated once each, not
once per satisfied term: `count V k p` is the number of length-`k` suffixes `z` with
`V (p ++ z)`.

Source: M. R. Jerrum, L. G. Valiant and V. V. Vazirani, *Random generation of combinatorial
structures from a uniform distribution*, Theoretical Computer Science 43 (1986), 169–188,
p. 175 (not read; unverified), defines $\mathrm{Ext}_R(x,w)$ as the number of solutions
extending $w$; this identifies `count V k p` with that cardinality for length-`k` suffixes.
Background on multiplicative DNF counts: Salil P. Vadhan, *Pseudorandomness*, published December
2012 version, §7.8, Problem 7.4(2), pp. 270–271. -/
theorem count_eq (V : List Bool → Bool) (k : ℕ) (p : List Bool) :
    count V k p = #{z : Fin k → Bool | V (p ++ List.ofFn z) = true} := by
  induction k generalizing p with
  | zero => cases h : V p <;> simp [count, h]
  | succ k ih =>
    let e := Fin.consEquiv fun _ : Fin (k + 1) => Bool
    rw [count, ih, ih, card_filter, card_filter, card_filter]
    rw [← e.sum_comp (fun z => if V (p ++ List.ofFn z) = true then 1 else 0),
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [e, Fin.consEquiv_apply, List.ofFn_cons, List.append_assoc, List.singleton_append]
    exact Nat.add_comm ..

/-- **Finite uniform draws.** An instruction either returns a result or requests a fresh
uniform index in `Fin N` with `N>0`, continuing with the selected subtree. Ranges may depend
on earlier choices. This is a finite random-choice model, not a fixed-length fair-bit claim.

Source: defined here to state the sampler's law; it is not taken from a source. -/
inductive Draw (Y : Type) : Type
  | pure (y : Y)
  | uniform (N : ℕ) (pos : 0 < N) (next : Fin N → Draw Y)

/-- **Execute a draw.** Use a source of legal random indices indexed by draw position and
requested range. No index is requested for a terminal result.

Source: defined here; this execution rule is local and not taken from a source. -/
def Draw.run {Y : Type} (roll : ℕ → (N : ℕ) → 0 < N → Fin N) : Draw Y → ℕ → Y
  | .pure y, _ => y
  | .uniform N h g, j => (g (roll j N h)).run roll (j + 1)

/-- **Probability of an event.** Average over each requested uniform index independently.
At a terminal result `y`, return the zero-one indicator of `H y`.

Source: defined here to analyze the sampler; it is not taken from a source. -/
def Draw.prob {Y : Type} (H : Y → Bool) : Draw Y → ℚ
  | .pure y => if H y then 1 else 0
  | .uniform _ _ g => 𝔼 j, (g j).prob H

private theorem nonneg {Y : Type} (H : Y → Bool) (D : Draw Y) : 0 ≤ D.prob H := by
  induction D with
  | pure y => simp [Draw.prob]; split <;> norm_num
  | uniform N hp g ih =>
    let _ : Nonempty (Fin N) := ⟨⟨0, hp⟩⟩
    exact le_expect univ_nonempty (fun i _ => ih i)

/-- **Split-proportional sampling.** At a prefix with `k+1` bits left, request the two child
estimates `a,b`. If their sum is zero return `none`; otherwise a uniform draw below `a+b`
selects false for the first `a` outcomes and true for the remaining `b`. Only the selected
continuation is executed. At depth zero verify the assignment rather than trusting the estimate.

Source: M. R. Jerrum, L. G. Valiant and V. V. Vazirani, *Random generation of combinatorial
structures from a uniform distribution*, Theoretical Computer Science 43 (1986), 169–188,
Theorem 3.3 and its proof, pp. 174–176 (not read; unverified). Here the
child estimates are supplied nonnegative integers, not the output of a counting algorithm. -/
def sample (V : List Bool → Bool) (E : ℕ → List Bool → ℕ) :
    ℕ → List Bool → Draw (Option (List Bool))
  | 0, p => .pure (if V p then some p else none)
  | k + 1, p =>
    let a := E k (p ++ [false]); let b := E k (p ++ [true])
    if hp : 0 < a + b then .uniform (a + b) hp (fun j =>
      if j.val < a then sample V E k (p ++ [false]) else sample V E k (p ++ [true])) else .pure none

/-- **Unequal multiplicative errors.** At a prefix of total target length `n` with `k` bits
left, a supplied integer estimate underestimates its true count by a factor at most `α k`.
Factors may differ by remaining depth. Estimates are needed only at lengths used by the run.

Source: this per-prefix, per-height hypothesis is assumed here. Background on multiplicative
approximation of DNF counts: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §7.8, Problem 7.4(2), pp. 270–271. -/
def Accurate (n : ℕ) (V : List Bool → Bool) (E : ℕ → List Bool → ℕ) (α : ℕ → ℚ) :=
  ∀ k < n, ∀ p : List Bool, p.length + k = n →
    E k p ≤ count V k p ∧ (count V k p : ℚ) ≤ α k * E k p

private theorem split_mean (a b : ℕ) (L R : ℚ) (_hp : 0 < a + b) :
    (𝔼 j : Fin (a + b), if j.val < a then L else R) = (a * L + b * R) / (a + b : ℚ) := by
  have e : (fun j : Fin (a + b) => if j.val < a then L else R) =
      Fin.append (fun _ => L) (fun _ => R) := by
    funext j; induction j using Fin.addCases <;> simp [Fin.append, Fin.addCases, *]
  rw [expect, e, Fin.sum_univ_add]
  simp [NNRat.smul_def, div_eq_mul_inv, mul_comm]; ring

private theorem leaf (V H : List Bool → Bool) (p : List Bool) (E : ℕ → List Bool → ℕ) :
    (sample V E 0 p).prob (fun o => o.any H) = if V p && H p then 1 else 0 := by
  cases hv : V p <;> cases hh : H p <;> simp [sample, hv, hh, Draw.prob]

private theorem branch (V H : List Bool → Bool) (E : ℕ → List Bool → ℕ) (k : ℕ) (p : List Bool) :
    let a := E k (p ++ [false]); let b := E k (p ++ [true])
    (sample V E (k + 1) p).prob (fun o => o.any H) = if 0 < a + b then
        (a * (sample V E k (p ++ [false])).prob (fun o => o.any H) +
         b * (sample V E k (p ++ [true])).prob (fun o => o.any H)) / (a + b : ℚ) else 0 := by
  dsimp only
  by_cases h : 0 < E k (p ++ [false]) + E k (p ++ [true])
  · simp only [sample, dif_pos h, if_pos h, Draw.prob]
    rw [← split_mean _ _ _ _ h]
    apply expect_congr rfl; intro j _
    by_cases hj : j.val < E k (p ++ [false]) <;> simp [hj]
  · simp only [sample, dif_neg h, if_neg h, Draw.prob, Option.any_none,
      Bool.false_eq_true, ite_false]

private theorem mix_bounds {a b c d u v y z A F : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : a ≤ c) (hd : b ≤ d) (hc' : c ≤ A * a) (hd' : d ≤ A * b) (hA : 1 ≤ A) (hF : 1 ≤ F)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : y ≤ F * (u * c)) (hz : z ≤ F * (v * d))
    (hy' : u * c ≤ F * y) (hz' : v * d ≤ F * z) :
    let w := (a * u + b * v) / (a + b)
    y + z ≤ F * A * (w * (c + d)) ∧ w * (c + d) ≤ F * A * (y + z) := by
  intro w
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have prod : w * (a + b) = a * u + b * v := by
    by_cases h : a + b = 0
    · have ea : a = 0 := by linarith
      have eb : b = 0 := by linarith
      simp [w, ea, eb]
    · exact div_mul_cancel₀ _ h
  have ab : 0 ≤ F * A := by positivity
  have lo := mul_le_mul_of_nonneg_left (add_le_add hc hd) hw
  have hi := mul_le_mul_of_nonneg_left (add_le_add hc' hd') hw
  constructor
  · calc
      y + z ≤ F * (u * c + v * d) := by linarith
      _ ≤ F * (u * (A * a) + v * (A * b)) := by gcongr
      _ = F * A * (w * (a + b)) := by rw [prod]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lo ab
  · calc
      w * (c + d) ≤ w * (A * a + A * b) := hi
      _ = A * (a * u + b * v) := by rw [← prod]; ring
      _ ≤ A * (c * u + d * v) := by gcongr
      _ ≤ A * (F * y + F * z) := by rw [mul_comm c u, mul_comm d v]; gcongr
      _ = _ := by ring

/-- **Finite event likelihood bounds.** Under per-height multiplicative count guarantees, put
`F=∏_{i<k} α i` for the `k` remaining levels. For any event `H` on assignments, its successful
sampling probability times the true number of completions lies between the number satisfying
both `V` and `H` divided by `F`, and that number times `F`. The division-free bounds also
hold at infeasible prefixes. In particular they apply to individual leaves or any set of leaves.

Source: M. R. Jerrum, L. G. Valiant and V. V. Vazirani, *Random generation of combinatorial
structures from a uniform distribution*, Theoretical Computer Science 43 (1986), 169–188,
Theorem 3.3 and its proof, pp. 174–176 (not read; unverified), for the
sampler. The factor `∏_{i<k} α i` multiplies per-level ratio bounds along the path, as
inequality (3) in the proof of Theorem 3.3 (p. 176) does for a constant ratio $r^3$; here both
bounds are stated, for one-sided, height-dependent estimates and any event `H`. -/
theorem likelihood {n : ℕ} (V H : List Bool → Bool) (E : ℕ → List Bool → ℕ) (α : ℕ → ℚ)
    (hα : ∀ j, 1 ≤ α j) (h : Accurate n V E α) (k : ℕ) (p : List Bool) (hp : p.length + k = n) :
    let C : ℚ := count V k p
    let Y : ℚ := count (fun w => V w && H w) k p
    let F := ∏ j ∈ range k, α j
    let P := (sample V E k p).prob (fun o => o.any H)
    Y ≤ F * (P * C) ∧ P * C ≤ F * Y := by
  dsimp only
  induction k generalizing p with
  | zero => cases hv : V p <;> cases hh : H p <;> simp [leaf, count, hv, hh]
  | succ k ih =>
    let L := p ++ [false]; let R := p ++ [true]
    have hl : L.length + k = n := by simp [L]; omega
    have hr : R.length + k = n := by simp [R]; omega
    have el := h k (by omega) L hl
    have er := h k (by omega) R hr
    obtain ⟨l₁, l₂⟩ := ih L hl
    obtain ⟨r₁, r₂⟩ := ih R hr
    have prodOne (j : ℕ) : 1 ≤ ∏ i ∈ range j, α i := by
      induction j with
      | zero => simp
      | succ j hj => rw [prod_range_succ]; exact one_le_mul_of_one_le_of_one_le hj (hα j)
    have hh := mix_bounds (a := (E k L : ℚ)) (b := (E k R : ℚ)) (by positivity) (by positivity)
      (by exact_mod_cast el.1 : (E k L : ℚ) ≤ count V k L)
      (by exact_mod_cast er.1 : (E k R : ℚ) ≤ count V k R) el.2 er.2 (hα k)
      (prodOne k) (nonneg _ _) (nonneg _ _) l₁ r₁ l₂ r₂
    simp only [count, Nat.cast_add, prod_range_succ, branch]
    dsimp only at hh ⊢
    by_cases ht : 0 < E k L + E k R
    · dsimp [L, R] at ht
      simpa only [L, R, ht, ite_true] using hh
    · have ea : E k L = 0 := by omega
      have eb : E k R = 0 := by omega
      simp only [L, R] at ea eb
      simpa [L, R, ea, eb] using hh

/-- **Exact counts sample uniformly.** If `C>0` completions of `p` satisfy `V`, using exact
child counts gives any event `H` probability `count(V∧H)/C`.

Source: M. R. Jerrum, L. G. Valiant and V. V. Vazirani, *Random generation of combinatorial
structures from a uniform distribution*, Theoretical Computer Science 43 (1986), 169–188,
Theorem 3.3 and its proof, pp. 174–176 (not read; unverified). -/
theorem uniform_exact (V H : List Bool → Bool) (k : ℕ) (p : List Bool) (hc : 0 < count V k p) :
    (sample V (count V) k p).prob (fun o => o.any H) =
      (count (fun w => V w && H w) k p : ℚ) / count V k p := by
  have ht := likelihood (n := p.length + k) V H (count V) (fun _ => 1) (by simp)
    (fun _ _ _ _ => by simp) k p rfl
  simp only [prod_const_one, one_mul] at ht
  exact (eq_div_iff (by exact_mod_cast hc.ne' : (count V k p : ℚ) ≠ 0)).2 (le_antisymm ht.2 ht.1)

/-- **Exact support on every legal draw.** Starting at any prefix, `run` returns `none` iff
there is no satisfying completion. Otherwise it returns a word `w` with `V w`, having `p` as a
prefix and length `n`.

Source: M. R. Jerrum, L. G. Valiant and V. V. Vazirani, *Random generation of combinatorial
structures from a uniform distribution*, Theoretical Computer Science 43 (1986), 169–188,
Theorem 3.3 and its proof, pp. 174–176 (not read; unverified), for exact
counts. Under approximate counts, the induction on p. 176 of that proof shows that every output
is a solution extending the prefix (the second conjunct, in probability form). -/
theorem support {n : ℕ} (V : List Bool → Bool) (E : ℕ → List Bool → ℕ) (α : ℕ → ℚ)
    (h : Accurate n V E α) (roll : ℕ → (N : ℕ) → 0 < N → Fin N) (k : ℕ) (p : List Bool)
    (hp : p.length + k = n) (t : ℕ) :
    let a := (sample V E k p).run roll t
    (a = none ↔ count V k p = 0) ∧ ∀ w, a = some w → V w = true ∧ p <+: w ∧ w.length = n := by
  induction k generalizing p t with
  | zero => cases hv : V p <;> simp_all [sample, count, Draw.run]
  | succ k ih =>
    have hl (b : Bool) : (p ++ [b]).length + k = n := by simp; omega
    have he (b : Bool) := h k (by omega) _ (hl b)
    have zero (b : Bool) : E k (p ++ [b]) = 0 ↔ count V k (p ++ [b]) = 0 := by
      obtain ⟨lo, hi⟩ := he b
      constructor
      · intro z; simpa [z] using hi
      · omega
    rw [sample]; dsimp only; split <;> rename_i hsum
    · simp only [Draw.run]; split <;> rename_i sel
      · obtain ⟨hnone, hout⟩ := ih _ (hl false) (t + 1)
        have hpos := (he false).1
        refine ⟨by rw [hnone, count]; omega, fun w hw => ?_⟩
        obtain ⟨good, pref, len⟩ := hout w hw
        exact ⟨good, List.IsPrefix.trans (List.prefix_append ..) pref, len⟩
      · obtain ⟨hnone, hout⟩ := ih _ (hl true) (t + 1)
        have hroll := (roll t _ hsum).isLt
        have hpos := (he true).1
        refine ⟨by rw [hnone, count]; omega, fun w hw => ?_⟩
        obtain ⟨good, pref, len⟩ := hout w hw
        exact ⟨good, List.IsPrefix.trans (List.prefix_append ..) pref, len⟩
    · have za : E k (p ++ [false]) = 0 := by omega
      have zb : E k (p ++ [true]) = 0 := by omega
      simp [Draw.run, count, (zero false).mp za, (zero true).mp zb]

end ApproximateCountSampler
