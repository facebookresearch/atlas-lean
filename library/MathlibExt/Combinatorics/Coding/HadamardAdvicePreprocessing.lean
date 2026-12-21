/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packing randomized Hadamard advice into deterministic coefficient vectors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.6, Definition 7.54, pp. 254–255; §7.8, Problem 7.12(3), p. 276. The exercise asks for a
deterministic linear-time second stage. This finite transformation assumes a suitable randomized
candidate list; it does not construct the list decoder from part (2). The simultaneous guarantee,
query counts and arithmetic operation counts are proved here.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.HadamardAdvicePreprocessing

open Finset

variable {A H Q F R : Type*} {m L : ℕ}

/-- **Finite adaptive bit-oracle computation.** A leaf returns a value; a query obtains one
bit from the received-word oracle and continues on that answer. The input routines below may
use different such trees for different coins, candidates and query positions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.12(1)–(3), p. 276, concerns oracle decoders. This finite tree formalizes the calls of
the supplied routines, not their construction or machine time. -/
inductive Probe (Q A : Type*) where
  | pure (a : A)
  | query (position : Q) (next : Bool → Probe Q A)

/-- **Answer and number of oracle calls.** Count just the queries made along the realized path.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.12, p. 276, describes access to the received word. Counting calls separately from
arithmetic and storage operations is the convention used here. -/
def observe (oracle : Q → Bool) : Probe Q A → A × ℕ
  | .pure a => (a, 0)
  | .query q next => let z := observe oracle (next (oracle q)); (z.1, z.2 + 1)

/-- **Binary linear evaluation and standard basis.** Evaluate the Hadamard word whose stored
coefficients are the entries of a length-$m$ vector: sum their products with the query bits
in the two-element field. No oracle or random tape is an argument of this deterministic map.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.12(1),(3), p. 276, uses linear functions and asks for a deterministic second stage.
Here its stored advice is explicitly a coefficient vector. -/
def eval (coeff : Vector (ZMod 2) m) (x : Fin m → ZMod 2) : ZMod 2 := ∑ i, coeff[i] * x i

/-- **Basis probe.** Query the unit vector at coordinate $i$ to read the coefficient there.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.12(3), p. 276, asks for deterministic evaluation. Reading the coefficients on basis
vectors is the preprocessing implementation here. -/
def basis (i j : Fin m) : ZMod 2 := if i = j then 1 else 0

private lemma eval_basis (a : Vector (ZMod 2) m) (i : Fin m) : eval a (basis i) = a[i] := by
  simp [eval, basis, mul_ite, sum_ite_eq]

/-- **Binary majority.** A strict majority of ones gives one; ties give zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.12(3), p. 276, asks for determinization. This vote and its tie convention are part of
the preprocessing chosen here. -/
def vote {n : ℕ} (answers : Vector (ZMod 2) n) : ZMod 2 :=
  if n < 2 * #{j : Fin n | answers[j] = 1} then 1 else 0

/-- **Materialized advice and preprocessing query count.** Run the first oracle procedure
once; for every candidate and basis vector run its local predictor on all $n$ tapes, taking
a majority (ties give zero). Store $L$ length-$m$ vectors. The same $n$ tapes can be reused for
every candidate and basis position: only independence within an amplified vote is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.12(3), p. 276, asks for a deterministic second stage. The actual first-stage
preprocessing, reuse of independent tapes and call accounting are given here. -/
def prepare (oracle : Q → Bool) (first : F → Probe Q (Vector H L))
    (localRun : H → (Fin m → ZMod 2) → R → Probe Q (ZMod 2)) {n : ℕ} (s : F) (t : Fin n → R) :
    Vector (Vector (ZMod 2) m) L × ℕ :=
  let a := observe oracle (first s)
  let bank := Vector.ofFn fun i : Fin L ↦ Vector.ofFn fun j : Fin m ↦
      Vector.ofFn fun b : Fin n ↦ observe oracle (localRun a.1[i] (basis j) (t b))
  let out := Vector.ofFn fun i : Fin L ↦ Vector.ofFn fun j : Fin m ↦
    vote ((bank[i][j]).map Prod.fst)
  (out, a.2 + ∑ i : Fin L, ∑ j : Fin m, ∑ b : Fin n, (bank[i][j][b]).2)

/-- **Exact query accounting with supplied bounds.** If the list builder costs at most $u$
queries and every predictor invocation at most $v$, preprocessing uses at most $u+Lmnv$
received-word calls on any tapes. The bank is indexed even if some candidates are duplicates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.12(2)–(3), p. 276, asks for efficient decoding. This bound charges actual oracle calls
under supplied budgets, not the time to construct the original list. -/
theorem calls (oracle : Q → Bool) (first : F → Probe Q (Vector H L))
    (localRun : H → (Fin m → ZMod 2) → R → Probe Q (ZMod 2)) {u v : ℕ}
    (hu : ∀ s, (observe oracle (first s)).2 ≤ u)
    (hv : ∀ a x r, (observe oracle (localRun a x r)).2 ≤ v) {n : ℕ} (s : F) (t : Fin n → R) :
    (prepare oracle first localRun s t).2 ≤ u + L*m*n*v := by
  apply Nat.add_le_add (hu s)
  calc
    _ ≤ ∑ _i : Fin L, ∑ _j : Fin m, ∑ _b : Fin n, v := sum_le_sum fun i _ ↦
      sum_le_sum fun j _ ↦ sum_le_sum fun b _ ↦ by
        simpa using hv (observe oracle (first s)).1[i] (basis j) (t b)
    _ = _ := by simp; ring

/-- **Uniform probability of a finite coin event.** Divide the count of successful tapes by
the number of possible tapes. Probability results use nonempty alphabets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 7.54, pp. 254–255, quantifies first and second stage randomness separately. These
finite fractions instantiate those experiments. -/
noncomputable def prob [Fintype A] (P : A → Prop) [DecidablePred P] : ℝ :=
  (univ.filter P).card / (Fintype.card A : ℝ)

private lemma mono [Fintype A] {P T : A → Prop} [DecidablePred P] [DecidablePred T]
    (h : ∀ x, P x → T x) : prob P ≤ prob T := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _); apply Nat.cast_le.mpr; apply card_le_card
  exact fun x hx ↦ mem_filter.mpr ⟨mem_univ x, h x (mem_filter.mp hx).2⟩

private lemma formula {Y : Type*} [Fintype Y] (f : Y → Prop) [DecidablePred f] :
      prob f = (∑ y, if f y then (1 : ℝ) else 0) / Fintype.card Y := by simp [prob]

private lemma split_prob [Fintype A] [Fintype R] (P : A × R → Prop) [DecidablePred P] :
    prob P = (∑ a, prob (fun r ↦ P (a,r))) / Fintype.card A := by
  classical
  rw [formula, Fintype.sum_prod_type]; simp_rw [formula (fun r ↦ P (_,r))]
  simp [Fintype.card_prod, ← sum_div]; ring

private lemma vote_fail [Fintype R] [Nonempty R] (f : R → ZMod 2) (a : ZMod 2) (h : ℕ)
    (good : prob (fun r ↦ f r ≠ a) ≤ 1 / 3) :
    prob (fun t : Fin (2*h) → R ↦ vote (Vector.ofFn (fun b ↦ f (t b))) ≠ a) ≤ (8/9 : ℝ)^h := by
  classical
  let n := Fintype.card R
  let bad := univ.filter fun r ↦ f r ≠ a
  let fail := fun t : Fin (2*h) → R ↦ vote (Vector.ofFn fun b ↦ f (t b)) ≠ a
  have splitBit (z : ZMod 2) : z = 0 ∨ z = 1 := by decide +revert
  have weight (t : Fin (2*h) → R) (ht : fail t) : h ≤ #{b | f (t b) ≠ a} := by
    let ones := univ.filter fun b ↦ f (t b) = 1
    have hc : ones.card + onesᶜ.card = 2*h := by
      rw [card_compl, Fintype.card_fin]; have u := card_le_univ ones
      rw [Fintype.card_fin] at u; omega
    have hv : vote (Vector.ofFn fun b ↦ f (t b)) = (if 2*h < 2*ones.card then 1 else 0) := by
      simp [vote, ones]
    change vote _ ≠ a at ht; rw [hv] at ht
    rcases splitBit a with rfl | rfl
    · have he : (univ.filter fun b ↦ f (t b) ≠ 0) = ones := by
        ext i; simp only [ones, mem_filter, mem_univ, true_and]
        rcases splitBit (f (t i)) with hh | hh <;> simp [hh]
      rw [he]; split_ifs at ht <;> first | exact (ht rfl).elim | omega
    · have he : (univ.filter fun b ↦ f (t b) ≠ 1) = onesᶜ := by ext; simp [ones]
      rw [he]; split_ifs at ht <;> first | exact (ht rfl).elim | omega
  let W r : ℕ := if r ∈ bad then 2 else 1
  have hw (t : Fin (2*h) → R) : (∏ i, W (t i)) = 2 ^ #{i : Fin (2*h) | f (t i) ≠ a} := by
    simp [W, bad, prod_ite]
  have hmark : (univ.filter fail).card * 2^h ≤ (∑ r, W r)^(2*h) := by
    calc
      _ = ∑ _t ∈ univ.filter fail, 2^h := by simp
      _ ≤ ∑ t ∈ univ.filter fail, ∏ i, W (t i) := sum_le_sum fun t ht ↦ by
        rw [hw]; exact Nat.pow_le_pow_right (by decide) (weight t (mem_filter.mp ht).2)
      _ ≤ ∑ t : Fin (2*h) → R, ∏ i, W (t i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
      _ = _ := by rw [← Fintype.prod_sum (fun (_ : Fin (2*h)) r ↦ W r)]; simp
  have hW : (∑ r, W r) = n + bad.card := by
    have he r : W r = 1 + (if r ∈ bad then 1 else 0) := by dsimp [W]; split_ifs <;> rfl
    simp [he, sum_add_distrib, n]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hh : (n : ℝ) + bad.card ≤ n * (4/3) := by
    change (bad.card : ℝ) / n ≤ _ at good; rw [div_le_iff₀ hn] at good; linarith
  rw [hW] at hmark
  have hcast : ((univ.filter fail).card : ℝ) * 2^h ≤ ((n : ℝ) + bad.card)^(2*h) := by
    exact_mod_cast hmark
  have H := hcast.trans (pow_le_pow_left₀ (by positivity) hh (2*h))
  change ((univ.filter fail).card : ℝ) / _ ≤ _
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  apply (div_le_iff₀ (pow_pos hn _)).mpr
  rw [mul_pow, pow_mul (4/3 : ℝ)] at H
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2^h)
  convert H using 1
  rw [mul_right_comm, ← mul_pow, mul_comm]; norm_num

private lemma union_bound [Fintype R] (P : Fin m → R → Prop) [∀ j, DecidablePred (P j)] :
    prob (fun r ↦ ∃ j, P j r) ≤ ∑ j, prob (P j) := by
  classical
  let bad j := univ.filter (P j)
  have he : (univ.filter fun r ↦ ∃ j, P j r) = univ.biUnion bad := by ext; simp [bad]
  simp only [prob, ← sum_div]; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast he ▸ card_biUnion_le (s := univ) (t := bad)

private lemma at_most_one [Fintype R] [Nonempty R] (P : R → Prop) [DecidablePred P] :
    prob P ≤ 1 := by
  apply (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr; exact_mod_cast card_le_univ _

/-- **One packed entry works on every query.** Fix a target coefficient vector. Assume the
first-stage failure probability is at most $a$: outside this failure there is one candidate
with error at most $1/3$ on each basis query. With $2h$ independent repetitions drawn afresh
after the first list, the chance that no stored vector evaluates correctly everywhere is at
most $a+m(8/9)^h$. Only one good candidate per good list is needed: there is no factor $L$.
The conclusion is per target, not a simultaneous guarantee for all target codewords.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 7.54, pp. 254–255, quantifies a good advice before the query, and Problem 7.12(3), p.
276, asks for deterministic Hadamard decoding. This finite preprocessing uses a supplied basis
guarantee and proves an explicit simultaneous-query bound. -/
theorem packed [Fintype F] [Nonempty F] [Fintype R] [Nonempty R] (oracle : Q → Bool)
    (first : F → Probe Q (Vector H L)) (localRun : H → (Fin m → ZMod 2) → R → Probe Q (ZMod 2))
    (target : Vector (ZMod 2) m) (h : ℕ) {a : ℝ}
    (start : prob (fun s ↦ ¬∃ i : Fin L, ∀ j : Fin m, prob (fun r ↦
      (observe oracle (localRun (observe oracle (first s)).1[i] (basis j) r)).1 ≠
        eval target (basis j)) ≤ 1 / 3) ≤ a) :
    prob (fun z : F × (Fin (2*h) → R) ↦ ¬∃ i : Fin L, ∀ x,
      eval (prepare oracle first localRun z.1 z.2).1[i] x = eval target x) ≤
        a + m * (8/9 : ℝ)^h := by
  classical
  let pred s (i : Fin L) (j : Fin m) r :=
    (observe oracle (localRun (observe oracle (first s)).1[i] (basis j) r)).1
  let good s := ∃ i : Fin L, ∀ j : Fin m, prob (fun r ↦ pred s i j r ≠ target[j]) ≤ 1/3
  let fail (s : F) (t : Fin (2*h) → R) := ¬∃ i : Fin L, ∀ x,
    eval (prepare oracle first localRun s t).1[i] x = eval target x
  have bad s : prob (fail s) ≤ (if good s then 0 else 1) + m * (8/9 : ℝ)^h := by
    by_cases hs : good s
    · obtain ⟨i,hi⟩ := hs
      let miss j (t : Fin (2*h) → R) := vote (Vector.ofFn fun b ↦ pred s i j (t b)) ≠ target[j]
      have link t : fail s t → ∃ j, miss j t := by
        contrapose!; intro ht; refine ⟨i, ?_⟩
        have eqv : (prepare oracle first localRun s t).1[i] = target := by
          ext j hj; have := ht ⟨j,hj⟩; simpa [miss, prepare, pred, Function.comp_def] using this
        rw [eqv]; exact fun _ ↦ rfl
      have H := (mono link).trans (union_bound miss)
      apply H.trans; apply (sum_le_sum fun j _ ↦ vote_fail (pred s i j) target[j] h (hi j)).trans
      simp [show good s from ⟨i,hi⟩]
    · rw [ite_eq_right hs]; exact (at_most_one _).trans (le_add_of_nonneg_right (by positivity))
  have hb : prob (fun s ↦ ¬good s) ≤ a := by simpa only [good, pred, eval_basis] using start
  rw [split_prob]; apply (div_le_div_of_nonneg_right (sum_le_sum fun s _ ↦ bad s)
    (Nat.cast_nonneg _)).trans
  rw [sum_add_distrib, add_div]
  have he : (∑ s, if good s then (0 : ℝ) else 1) / Fintype.card F = prob (fun s ↦ ¬good s) := by
    rw [formula]; congr 1; apply sum_congr rfl; intro s _; by_cases hs : good s <;> simp [hs]
  rw [he]; simpa [Fintype.card_ne_zero] using hb

/-- **Two independent preprocessing runs restore constant success.** Concatenate the two
materialized lists (hence $2L$ slots). If the probability of missing the fixed target is at
most $b$ in one run, it is at most $b^2$ in the concatenation. In particular $a\le1/3$ and
$m(8/9)^h\le1/6$ above give failure at most $1/4$, better than the required $1/3$. Duplicate
entries do not affect the event, and no independence inside a list is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 7.54, pp. 254–255, requires first-stage success at least $2/3$. This independent
repetition offsets loss due to coefficient recovery in Problem 7.12(3). -/
theorem repeat_list [Fintype F] (bank : F → Vector (Vector (ZMod 2) m) L)
    (target : Vector (ZMod 2) m) :
    let misses := fun (l : List (Vector (ZMod 2) m)) ↦ ¬∃ v ∈ l, ∀ x, eval v x = eval target x
    prob (fun z : F × F ↦ misses ((bank z.1).toList ++ (bank z.2).toList)) =
      (prob fun s ↦ misses (bank s).toList)^2 := by
  classical
  intro misses; let fail s := misses (bank s).toList
  have he (x y : F) : misses ((bank x).toList ++ (bank y).toList) ↔ fail x ∧ fail y := by
    simp only [misses, fail, List.mem_append, or_and_right, exists_or, not_or]
  rw [formula, Fintype.sum_prod_type]; simp_rw [he]; rw [formula fail]
  have H (x : F) : (∑ y, if fail x ∧ fail y then (1 : ℝ) else 0) =
      (if fail x then 1 else 0) * ∑ y, if fail y then 1 else 0 := by
    by_cases hx : fail x <;> simp [hx]
  simp_rw [H]; simp only [← sum_mul, Fintype.card_prod, Nat.cast_mul, sq, div_mul_div_comm]

/-- **Logarithmic vote budget.** With $h=6\lceil\log_2(6m)\rceil$ (natural ceiling logarithm,
zero at zero), $2h$ repetitions per basis value suffice for total coefficient failure at most
$1/6$ on a good first-stage list. Thus two lists suffice starting from success $2/3$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.12(3), p. 276, asks for deterministic evaluation, without specifying this repetition
count. The concrete logarithmic budget is derived here. -/
theorem budget (m : ℕ) : (m : ℝ) * (8/9 : ℝ)^(6 * Nat.clog 2 (6*m)) ≤ 1/6 := by
  let t := Nat.clog 2 (6*m)
  have h : 6 * (m : ℝ) ≤ 2^t := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (6*m)
  rw [pow_mul]; apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by norm_num : (8/9 : ℝ)^6 ≤ 1/2) t) (Nat.cast_nonneg m)).trans
  rw [div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]; linarith

/-- **Deterministic readout loop.** Scan the coordinates, accumulating one binary-field
multiply and one add per step. The second component counts just those field operations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.12(3), p. 276, asks for $O(m)$ deterministic decoding. The linear scan below has
neither a received-word oracle nor a random seed. -/
def scan : (n : ℕ) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 × ℕ
  | 0, _, _ => (0, 0)
  | n+1, c, x => let z := scan n (Fin.tail c) (Fin.tail x); (c 0 * x 0 + z.1, z.2 + 2)

/-- **Exact readout cost.** On a stored vector the scan evaluates the specified Hadamard
codeword using $2m$ binary-field operations, regardless of the query bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.12(3), p. 276, asks for deterministic linear time. Here the count is exact in the
field-operation model, not an abstract-machine time theorem. -/
theorem readout (coeff : Vector (ZMod 2) m) (x : Fin m → ZMod 2) :
    scan m (fun j ↦ coeff[j]) x = (eval coeff x, 2*m) := by
  have H n (c y : Fin n → ZMod 2) : scan n c y = (∑ i, c i * y i, 2*n) := by
    induction n with
    | zero => simp [scan]
    | succ n ih => simp [scan, ih, Fin.sum_univ_succ, Fin.tail, Nat.mul_succ]
  exact H m _ _

end MathlibExt.Combinatorics.Coding.HadamardAdvicePreprocessing
