/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.SchoeningTrial
public import CSLibExt.Algorithms.SAT.TwoSAT.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.InformationTheory.Hamming
import MathlibExt.Probability.MarkovChain.AdditiveDrift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# The random walk for 2-SAT finds a satisfying assignment within n² flips on average

How fast does flipping a variable of a false clause find a satisfying assignment of a satisfiable
2-CNF? For a satisfiable CNF on the variables $0, \dots, n - 1$ whose clauses have at most two
literals, and every start, let $P_m$ be the probability that Schöning's walk with at most $m$ flips
ends without success. Then $(m + 1) P_m \le n^2$ for every $m \ge 0$, and the mean number of flips
until success, $\sum_{m \ge 0} P_m$, is at most $n^2$. The bound $n^2$ on the mean is attained: for
every $n \ge 1$ the clauses $x_p \lor \lnot x_q$ for all $p \ne q$, followed by the unit clause
$x_0$, form a 2-CNF with the single satisfying assignment all true, on which the mean number of
flips from a start with $d$ false variables is exactly $d(2n - d)$, and $n^2$ from all false.

**Setting.** A CNF is a list of clauses, each a list of literals $(x, b)$ with a variable index
$x$ and a polarity $b$; an assignment satisfies $(x, b)$ when it gives $x$ the value $b$. The walk
checks the current assignment and stops with success if it satisfies the formula. Otherwise, given
the history, it chooses a literal occurrence uniformly from the current first false clause in list
order, using fresh randomness, and flips the variable of that literal. With at most $m$
flips it checks the start and the assignment after each flip, and with no flip left it stops
without success. The mean number of flips until success is written as the sum over $m \ge 0$ of
the probability of no success within $m$ flips, the encoding of the expected hitting time of the
additive drift theorem.

* `walk_fail_le`: for a satisfiable 2-CNF on the variables below $n$ and every start,
  $(m + 1) P_m \le n^2$ for every $m$, and $\sum_{m \ge 0} P_m \le n^2$.
* `allPairsFormula`: the clauses $x_p \lor \lnot x_q$ for $p \ne q$ below $n$, then $x_0$.
* `allPairsFormula_spec`: for $n \ge 1$, a 2-CNF on the variables below $n$ whose only satisfying
  assignment is all true.
* `allPairsFormula_walk_mean`: on it, the mean number of flips from a start with $d$ false
  variables is $d(2n - d)$, and $n^2$ from all false.

## References

* C. H. Papadimitriou, *On selecting a satisfying truth assignment*, Proceedings of the 32nd
  Annual Symposium on Foundations of Computer Science (1991).
* R. Motwani and P. Raghavan, *Randomized Algorithms*, Cambridge University Press (1995),
  Section 6.1.
* J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks on
  correlated landscapes*, Genetics 205 (2017), Appendix C, Theorem 4 (additive drift).
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.TwoSAT.RandomWalk

open Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.CNF.Schoening
open scoped ENNReal

/-! ### The walk as a Markov chain on assignments -/

section Chain

variable {n : ℕ} {φ : CNF}

-- Flipping the variable of index `x`.
private def flipAt (a : Fin n → Bool) (x : ℕ) : Fin n → Bool :=
  fun j => if j.1 = x then !(a j) else a j

private theorem walk_none (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) {a : Fin n → Bool}
    (h : firstFalseClause φ (extendAssignment a) = none) (m : ℕ) :
    walk φ hφ m a = PMF.pure (some a) := by
  rw [walk]
  split
  · rfl
  · simp_all
  · simp_all

private theorem walk_nil (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) {a : Fin n → Bool}
    (h : firstFalseClause φ (extendAssignment a) = some []) (m : ℕ) :
    walk φ hφ m a = PMF.pure none := by
  rw [walk]
  split
  · simp_all
  · rfl
  · simp_all

private theorem walk_zero_cons (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) {a : Fin n → Bool}
    {l : ℕ × Bool} {ls : List (ℕ × Bool)}
    (h : firstFalseClause φ (extendAssignment a) = some (l :: ls)) :
    walk φ hφ 0 a = PMF.pure none := by
  rw [walk]
  split
  · simp_all
  · simp_all
  · rfl

private theorem walk_succ_cons (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) {a : Fin n → Bool}
    {l : ℕ × Bool} {ls : List (ℕ × Bool)}
    (h : firstFalseClause φ (extendAssignment a) = some (l :: ls)) (m : ℕ) :
    walk φ hφ (m + 1) a = (PMF.uniformFintype (Fin (ls.length + 1))).bind fun p =>
      walk φ hφ m (flipAt a ((l :: ls).get p).1) := by
  rw [walk]
  split
  · simp_all
  · simp_all
  · rename_i l' ls' h'
    rw [h] at h'
    obtain ⟨rfl, rfl⟩ : l = l' ∧ ls = ls' := by simpa using h'
    dsimp only
    congr 1
    funext p
    congr 1
    funext j
    simp only [flipAt, Fin.ext_iff]

-- The transition matrix of the walk: from an assignment whose first false clause is nonempty,
-- each literal occurrence of that clause has weight one over their number and flips its variable;
-- from any other assignment the walk stays.
private noncomputable def trans (φ : CNF) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ := fun a y =>
  match firstFalseClause φ (extendAssignment a) with
  | some (l :: ls) => ∑ p : Fin (ls.length + 1),
      1 / ((ls.length : ℝ) + 1) * if y = flipAt a ((l :: ls).get p).1 then 1 else 0
  | _ => if y = a then 1 else 0

-- The assignments that satisfy the formula.
private def Sat (φ : CNF) : Set (Fin n → Bool) := {a | φ.Satisfies (extendAssignment a)}

private theorem mem_sat {a : Fin n → Bool} :
    a ∈ Sat φ ↔ firstFalseClause φ (extendAssignment a) = none :=
  firstFalseClause_eq_none_iff.symm

-- One step from an assignment with a nonempty first false clause.
private theorem sum_trans_cons {a : Fin n → Bool} {l : ℕ × Bool} {ls : List (ℕ × Bool)}
    (h : firstFalseClause φ (extendAssignment a) = some (l :: ls)) (F : (Fin n → Bool) → ℝ) :
    ∑ y, trans φ a y * F y =
      ∑ p : Fin (ls.length + 1), 1 / ((ls.length : ℝ) + 1) * F (flipAt a ((l :: ls).get p).1) := by
  simp only [trans, h, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [mul_assoc, ite_mul, one_mul, zero_mul, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

-- One step from any other assignment.
private theorem sum_trans_stay {a : Fin n → Bool}
    (h : ∀ l ls, firstFalseClause φ (extendAssignment a) ≠ some (l :: ls))
    (F : (Fin n → Bool) → ℝ) : ∑ y, trans φ a y * F y = F a := by
  have ht : ∀ y, trans φ a y = if y = a then 1 else 0 := fun y => by
    unfold trans
    split
    · rename_i l ls hc
      exact absurd hc (h l ls)
    · rfl
  simp only [ht, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem trans_nonneg (a y : Fin n → Bool) : 0 ≤ trans φ a y := by
  unfold trans
  split
  · exact Finset.sum_nonneg fun p _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  · split_ifs <;> norm_num

private theorem trans_mem : trans φ ∈ Matrix.rowStochastic ℝ (Fin n → Bool) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨trans_nonneg, fun a => ?_⟩
  rcases hc : firstFalseClause φ (extendAssignment a) with _ | _ | ⟨l, ls⟩
  · simpa using sum_trans_stay (φ := φ) (a := a) (by simp [hc]) (fun _ => 1)
  · simpa using sum_trans_stay (φ := φ) (a := a) (by simp [hc]) (fun _ => 1)
  · have := sum_trans_cons hc (fun _ => 1)
    simp only [mul_one] at this
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp

-- The failure probabilities of the walk follow the first-step recursion of the chain.
private theorem walk_none_eq (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) (m : ℕ) (a : Fin n → Bool) :
    walk φ hφ m a none =
      ENNReal.ofReal (Matrix.hittingSurvival (trans φ) (Sat φ) m a) := by
  induction m generalizing a with
  | zero =>
    rcases hc : firstFalseClause φ (extendAssignment a) with _ | _ | ⟨l, ls⟩
    · rw [walk_none hφ hc, Matrix.hittingSurvival_of_mem (mem_sat.2 hc)]
      simp
    · rw [walk_nil hφ hc, Matrix.hittingSurvival_zero_of_notMem (by rw [mem_sat, hc]; simp)]
      simp
    · rw [walk_zero_cons hφ hc, Matrix.hittingSurvival_zero_of_notMem (by rw [mem_sat, hc]; simp)]
      simp
  | succ m ih =>
    rcases hc : firstFalseClause φ (extendAssignment a) with _ | _ | ⟨l, ls⟩
    · rw [walk_none hφ hc, Matrix.hittingSurvival_of_mem (mem_sat.2 hc)]
      simp
    · rw [Matrix.hittingSurvival_succ_of_notMem (by rw [mem_sat, hc]; simp),
        sum_trans_stay (by simp [hc]), ← ih, walk_nil hφ hc, walk_nil hφ hc]
    · rw [Matrix.hittingSurvival_succ_of_notMem (by rw [mem_sat, hc]; simp), sum_trans_cons hc,
        walk_succ_cons hφ hc, PMF.bind_apply, tsum_fintype,
        ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (by positivity)
          (Matrix.hittingSurvival_nonneg trans_nonneg _ _)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [ENNReal.ofReal_mul (by positivity), ← ih, PMF.uniformFintype_apply, Fintype.card_fin,
        one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 2
      rw [ENNReal.ofReal_add (by positivity) zero_le_one]
      simp

/-! ### Distance to a satisfying assignment -/

-- Flipping a variable moves the Hamming distance to `b` by one: down if `a` and `b` differ there.
private theorem hammingDist_flipAt (a b : Fin n → Bool) (x : Fin n) :
    (a x ≠ b x → hammingDist (flipAt a x.1) b + 1 = hammingDist a b) ∧
      (a x = b x → hammingDist (flipAt a x.1) b = hammingDist a b + 1) := by
  have hset : (Finset.univ.filter fun j => flipAt a x.1 j ≠ b j) =
      if a x = b x then insert x (Finset.univ.filter fun j => a j ≠ b j)
      else (Finset.univ.filter fun j => a j ≠ b j).erase x := by
    ext j
    rw [Finset.mem_filter]
    by_cases hj : j = x
    · subst hj
      by_cases hx : a j = b j <;> simp [flipAt, hx]
    · have hj' : j.1 ≠ x.1 := fun e => hj (Fin.ext e)
      split_ifs <;> simp [flipAt, hj, hj']
  unfold hammingDist
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [hset, ite_eq_right hx, Finset.card_erase_add_one (by simp [hx])]
  · rw [hset, ite_eq_left hx, Finset.card_insert_of_notMem (by simp [hx])]

-- The potential `k (2n - k)` of a distance `k`.
private def pot (n k : ℕ) : ℝ := k * (2 * n - k)

private theorem pot_nonneg {k : ℕ} (hk : k ≤ n) : 0 ≤ pot n k := by
  unfold pot
  have : (k : ℝ) ≤ n := by exact_mod_cast hk
  exact mul_nonneg (by positivity) (by linarith)

private theorem pot_le {k : ℕ} : pot n k ≤ (n : ℝ) ^ 2 := by
  unfold pot
  nlinarith [sq_nonneg ((n : ℝ) - k)]

-- One step down lowers the potential by at least one.
private theorem pot_down {e d : ℕ} (he : e + 1 = d) (hd : d ≤ n) : pot n e ≤ pot n d - 1 := by
  have hd' : (d : ℝ) = e + 1 := by exact_mod_cast he.symm
  have hn : (d : ℝ) ≤ n := by exact_mod_cast hd
  unfold pot
  rw [hd'] at hn ⊢
  nlinarith

-- One step down and one step up, with equal weights, lower the potential by exactly one.
private theorem pot_avg {e₁ e₂ d : ℕ} (h₁ : e₁ + 1 = d) (h₂ : e₂ = d + 1) :
    pot n e₁ / 2 + pot n e₂ / 2 = pot n d - 1 := by
  have h₁' : (e₁ : ℝ) = d - 1 := by
    have : (e₁ : ℝ) + 1 = d := by exact_mod_cast h₁
    linarith
  have h₂' : (e₂ : ℝ) = d + 1 := by exact_mod_cast h₂
  unfold pot
  rw [h₁', h₂']
  ring

-- A literal of the first false clause: flipping its variable moves the distance to `b` by one,
-- down when `b` satisfies the literal.
private theorem flip_lit (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) {a b : Fin n → Bool} {c : CNFClause}
    (hc : firstFalseClause φ (extendAssignment a) = some c) {lit : ℕ × Bool} (hlit : lit ∈ c) :
    (hammingDist (flipAt a lit.1) b + 1 = hammingDist a b ∨
      hammingDist (flipAt a lit.1) b = hammingDist a b + 1) ∧
    (extendAssignment b lit.1 = lit.2 → hammingDist (flipAt a lit.1) b + 1 = hammingDist a b) := by
  have hx : lit.1 < n := hφ c (List.mem_of_find?_eq_some hc) lit hlit
  have hfalse : extendAssignment a lit.1 ≠ lit.2 := by
    have := List.find?_some hc
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at this
    exact this lit hlit
  have hext : ∀ v : Fin n → Bool, extendAssignment v lit.1 = v ⟨lit.1, hx⟩ := fun v => by
    simp [extendAssignment, hx]
  rw [hext] at hfalse
  obtain ⟨hdown, hup⟩ := hammingDist_flipAt a b ⟨lit.1, hx⟩
  refine ⟨?_, fun hb => hdown ?_⟩
  · by_cases h : a ⟨lit.1, hx⟩ = b ⟨lit.1, hx⟩
    · exact Or.inr (hup h)
    · exact Or.inl (hdown h)
  · rw [hext] at hb
    rw [hb]
    exact hfalse

-- On a 2-CNF satisfied by `b`, one step of the walk lowers the mean potential by at least one.
private theorem drift_le (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) (h2 : IsTwoCNF φ) {b : Fin n → Bool}
    (hb : b ∈ Sat φ) (a : Fin n → Bool) (ha : a ∉ Sat φ) :
    ∑ y, trans φ a y * pot n (hammingDist y b) ≤ pot n (hammingDist a b) - 1 := by
  rcases hc : firstFalseClause φ (extendAssignment a) with _ | c
  · exact absurd (mem_sat.2 hc) ha
  have hcφ : c ∈ φ := List.mem_of_find?_eq_some hc
  obtain ⟨lit₀, hlit₀, hb₀⟩ := (hb c hcφ)
  have hlen := h2 c hcφ
  have hdn : hammingDist a b ≤ n := by
    simpa using (hammingDist_le_card_fintype (x := a) (y := b))
  rcases c with _ | ⟨l, _ | ⟨l₂, _ | ⟨l₃, ls⟩⟩⟩
  · simp at hlit₀
  · rw [sum_trans_cons hc]
    simp only [List.mem_singleton] at hlit₀
    subst hlit₀
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, List.length_cons, List.length_nil,
      List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, add_zero, Nat.cast_zero,
      zero_add, div_one, one_mul]
    exact pot_down ((flip_lit hφ hc List.mem_cons_self).2 hb₀) hdn
  · rw [sum_trans_cons hc]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, List.length_cons, List.length_nil,
      List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, add_zero, Nat.cast_one, zero_add]
    have h₁ := flip_lit (b := b) hφ hc (List.mem_cons_self (a := l) (l := [l₂]))
    have h₂ := flip_lit (b := b) hφ hc (List.mem_cons_of_mem l (List.mem_singleton_self l₂))
    have hhalf : ∀ x y : ℝ, 1 / (1 + 1) * x + 1 / (1 + 1) * y = x / 2 + y / 2 := fun x y => by ring
    rw [hhalf]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit₀
    rcases hlit₀ with rfl | rfl
    · have hd₁ := h₁.2 hb₀
      rcases h₂.1 with hd₂ | hd₂
      · linarith [pot_down hd₁ hdn, pot_down hd₂ hdn]
      · exact (pot_avg hd₁ hd₂).le
    · have hd₂ := h₂.2 hb₀
      rcases h₁.1 with hd₁ | hd₁
      · linarith [pot_down hd₁ hdn, pot_down hd₂ hdn]
      · linarith [pot_avg (n := n) hd₂ hd₁]
  · simp at hlen

-- With more flips allowed, the walk fails less often.
private theorem survival_succ_le (t : ℕ) (x : Fin n → Bool) :
    Matrix.hittingSurvival (trans φ) (Sat φ) (t + 1) x ≤
      Matrix.hittingSurvival (trans φ) (Sat φ) t x := by
  induction t generalizing x with
  | zero =>
    by_cases hx : x ∈ Sat φ
    · rw [Matrix.hittingSurvival_of_mem hx, Matrix.hittingSurvival_of_mem hx]
    · rw [Matrix.hittingSurvival_zero_of_notMem hx]
      exact Matrix.hittingSurvival_le_one trans_mem _ _
  | succ t ih =>
    by_cases hx : x ∈ Sat φ
    · rw [Matrix.hittingSurvival_of_mem hx, Matrix.hittingSurvival_of_mem hx]
    · rw [Matrix.hittingSurvival_succ_of_notMem hx, Matrix.hittingSurvival_succ_of_notMem hx]
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (trans_nonneg x y)

-- A satisfiable formula on the variables below `n` has a satisfying assignment on them.
private theorem exists_sat (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) (hsat : CNFSat φ) :
    ∃ b : Fin n → Bool, b ∈ Sat φ := by
  obtain ⟨v, hv⟩ := cnfSat_iff_exists_satisfies.1 hsat
  refine ⟨fun j => v j, fun c hc => ?_⟩
  obtain ⟨lit, hlit, h⟩ := hv c hc
  exact ⟨lit, hlit, by simpa [extendAssignment, hφ c hc lit hlit] using h⟩

end Chain

/-- **For a satisfiable CNF on the variables below $n$ with at most two literals per clause, and
every start, Schöning's walk fails within $m$ flips with a probability $P_m$ such that
$(m + 1) P_m \le n^2$, and its mean number of flips until success is at most $n^2$.** Let $\varphi$
be a CNF formula whose variable indices are all below $n$, whose clauses have at most two literals
each (repeated literals counted), and which some assignment of the natural numbers satisfies. Let
$a$ be an assignment of the variables $0, \dots, n - 1$, and let $P_m$ be the probability that
Schöning's walk with at most $m$ flips, started at $a$, returns no assignment. That walk checks the
current assignment and stops with success if it satisfies the formula. Otherwise, given the history,
it chooses a literal occurrence uniformly from the current first false clause in list order, using
fresh randomness, flips the variable of that literal and repeats; with no flip left it stops without
success. Then:

1. $(m + 1) P_m \le n^2$ for every $m \ge 0$;
2. $\sum_{m \ge 0} P_m \le n^2$, a sum in $[0, \infty]$: the mean number of flips until success,
   written as the sum of the probabilities of no success within $m$ flips, the encoding of the
   expected hitting time of the additive drift theorem.

Source: in substance, C. H. Papadimitriou, *On selecting a satisfying truth assignment*, Proceedings
of the 32nd Annual Symposium on Foundations of Computer Science (1991), and R. Motwani and
P. Raghavan, *Randomized Algorithms*, Cambridge University Press (1995), Section 6.1, for a walk
that flips a variable of any false clause, with the mean at most $n^2$; derived here: this statement
for the first false clause, with its proof through the additive drift theorem of J. P. Heredia,
B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks on correlated
landscapes*, Genetics 205 (2017), Appendix C, Theorem 4. -/
theorem walk_fail_le {n : ℕ} {φ : CNF} (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) (h2 : IsTwoCNF φ)
    (hsat : CNFSat φ) (a : Fin n → Bool) :
    (∀ m : ℕ, ((m : ℝ≥0∞) + 1) * walk φ hφ m a none ≤ (n : ℝ≥0∞) ^ 2) ∧
      ∑' m, walk φ hφ m a none ≤ (n : ℝ≥0∞) ^ 2 := by
  obtain ⟨b, hb⟩ := exists_sat hφ hsat
  have hg : ∀ y : Fin n → Bool, 0 ≤ pot n (hammingDist y b) := fun y =>
    pot_nonneg (by simpa using (hammingDist_le_card_fintype (x := y) (y := b)))
  have hdrift : ∀ x ∉ Sat φ, ∑ y, trans φ x y * pot n (hammingDist y b) ≤
      pot n (hammingDist x b) - 1 := fun x hx => drift_le hφ h2 hb x hx
  have hn2 : ENNReal.ofReal (pot n (hammingDist a b)) ≤ (n : ℝ≥0∞) ^ 2 := by
    rw [show (n : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((n : ℝ) ^ 2) by
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_natCast]]
    exact ENNReal.ofReal_le_ofReal pot_le
  refine ⟨fun m => ?_, ?_⟩
  · rw [walk_none_eq hφ]
    have hpart := Matrix.sum_range_hittingSurvival_le_of_drift trans_nonneg hg one_pos hdrift
      (m + 1) a
    rw [div_one] at hpart
    have hmono : ((m : ℝ) + 1) * Matrix.hittingSurvival (trans φ) (Sat φ) m a ≤
        ∑ t ∈ Finset.range (m + 1), Matrix.hittingSurvival (trans φ) (Sat φ) t a := by
      have : ∀ t ∈ Finset.range (m + 1), Matrix.hittingSurvival (trans φ) (Sat φ) m a ≤
          Matrix.hittingSurvival (trans φ) (Sat φ) t a := fun t ht =>
        antitone_nat_of_succ_le (f := fun t => Matrix.hittingSurvival (trans φ) (Sat φ) t a)
          (fun t => survival_succ_le t a) (by simp at ht; omega)
      calc ((m : ℝ) + 1) * Matrix.hittingSurvival (trans φ) (Sat φ) m a
          = ∑ t ∈ Finset.range (m + 1), Matrix.hittingSurvival (trans φ) (Sat φ) m a := by
            simp [Finset.sum_const, Finset.card_range]
        _ ≤ _ := Finset.sum_le_sum this
    rw [show ((m : ℝ≥0∞) + 1) = ENNReal.ofReal ((m : ℝ) + 1) by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one], ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_le_ofReal (hmono.trans hpart)).trans hn2
  · simp_rw [walk_none_eq hφ]
    have := Matrix.expectedHittingTime_le_of_drift trans_nonneg hg one_pos hdrift a
    rw [div_one] at this
    exact this.trans hn2

/-- **The clauses $x_p \lor \lnot x_q$ for all $p \ne q$ below $n$, followed by the unit clause
$x_0$.** For a natural number $n$, the CNF formula whose clauses are
$[(p, \mathrm{true}), (q, \mathrm{false})]$, for $p = 0, \dots, n - 1$ and, for each $p$, the
indices $q = 0, \dots, n - 1$ other than $p$ in increasing order, followed by the unit clause
$[(0, \mathrm{true})]$. For $n = 0$ it is the unit clause alone, whose variable $0$ is not below
$n$; the theorems on it take $n \ge 1$.

Source: introduced here, as notation. -/
def allPairsFormula (n : ℕ) : CNF :=
  ((List.range n).flatMap fun p =>
    ((List.range n).filter (· ≠ p)).map fun q => [(p, true), (q, false)]) ++ [[(0, true)]]

-- The clauses of `allPairsFormula n` before the unit clause.
private def pairs (n : ℕ) : CNF :=
  (List.range n).flatMap fun p =>
    ((List.range n).filter (· ≠ p)).map fun q => [(p, true), (q, false)]

private theorem allPairsFormula_eq (n : ℕ) : allPairsFormula n = pairs n ++ [[(0, true)]] := rfl

private theorem mem_pairs {n : ℕ} {C : CNFClause} :
    C ∈ pairs n ↔ ∃ p < n, ∃ j < n, j ≠ p ∧ C = [(p, true), (j, false)] := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨p, hi, j, ⟨hj, hji⟩, rfl⟩
    exact ⟨p, hi, j, hj, hji, rfl⟩
  · rintro ⟨p, hi, j, hj, hji, rfl⟩
    exact ⟨p, hi, j, ⟨hj, hji⟩, rfl⟩

-- An assignment satisfying every clause `x_i ∨ ¬x_j` is constant.
private theorem const_of_pairs {n : ℕ} {a : Fin n → Bool}
    (h : ∀ C ∈ pairs n, CNFClause.Satisfies (extendAssignment a) C) :
    a = (fun _ => true) ∨ a = (fun _ => false) := by
  by_cases ht : ∃ j, a j = true
  · obtain ⟨j, hj⟩ := ht
    left
    funext p
    by_cases hij : p = j
    · rw [hij, hj]
    · obtain ⟨lit, hlit, hsat⟩ := h [(p.1, true), (j.1, false)]
        (mem_pairs.2 ⟨p.1, p.2, j.1, j.2, fun e => hij (Fin.ext e.symm), rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl
      · simpa [extendAssignment] using hsat
      · simp [extendAssignment, hj] at hsat
  · right
    funext p
    simpa using fun h' => ht ⟨p, h'⟩

/-- **For $n \ge 1$, the clauses $x_p \lor \lnot x_q$ for $p \ne q$ below $n$ followed by $x_0$ form
a 2-CNF on the variables below $n$ whose only satisfying assignment is all true.** For every
$n \ge 1$, every clause of the formula has at most two literals, every variable index in it is below
$n$, and an assignment $a$ of the variables $0, \dots, n - 1$, extended by false beyond them,
satisfies the formula exactly when $a$ is true everywhere.

Source: derived here. -/
theorem allPairsFormula_spec (n : ℕ) (hn : 1 ≤ n) :
    IsTwoCNF (allPairsFormula n) ∧ (∀ c ∈ allPairsFormula n, ∀ l ∈ c, l.1 < n) ∧
      ∀ a : Fin n → Bool,
        (allPairsFormula n).Satisfies (extendAssignment a) ↔ a = fun _ => true := by
  refine ⟨fun C hC => ?_, fun C hC l hl => ?_, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [allPairsFormula_eq, List.mem_append, mem_pairs] at hC
    rcases hC with ⟨p, -, j, -, -, rfl⟩ | hC
    · simp
    · simp only [List.mem_singleton] at hC
      simp [hC]
  · rw [allPairsFormula_eq, List.mem_append, mem_pairs] at hC
    rcases hC with ⟨p, hi, j, hj, -, rfl⟩ | hC
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact hi
      · exact hj
    · simp only [List.mem_singleton] at hC
      subst hC
      simp only [List.mem_singleton] at hl
      subst hl
      exact hn
  · rcases const_of_pairs
      (fun C hC => h C (by rw [allPairsFormula_eq]; exact List.mem_append_left _ hC))
      with h' | h'
    · exact h'
    · obtain ⟨lit, hlit, hsat⟩ := h [(0, true)] (by rw [allPairsFormula_eq]; simp)
      simp only [List.mem_singleton] at hlit
      subst hlit h'
      simp [extendAssignment] at hsat
  · subst h
    intro C hC
    rw [allPairsFormula_eq, List.mem_append, mem_pairs] at hC
    rcases hC with ⟨p, hi, j, -, -, rfl⟩ | hC
    · exact ⟨(p, true), List.mem_cons_self, by simp [extendAssignment, hi]⟩
    · simp only [List.mem_singleton] at hC
      subst hC
      exact ⟨(0, true), List.mem_cons_self, by simp [extendAssignment, show 0 < n by omega]⟩

-- On `allPairsFormula n`, one step of the walk lowers the mean potential, at the distance to all
-- true, by exactly one.
private theorem allPairsFormula_drift {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool)
    (hx : x ∉ Sat (allPairsFormula n)) :
    ∑ y, trans (allPairsFormula n) x y * pot n (hammingDist y fun _ => true) =
      pot n (hammingDist x fun _ => true) - 1 := by
  have hdn : hammingDist x (fun _ => true) ≤ n := by
    simpa using (hammingDist_le_card_fintype (x := x) (y := fun _ => true))
  have hfind : firstFalseClause (allPairsFormula n) (extendAssignment x) =
      ((pairs n).find? fun c => !(c.any fun l => extendAssignment x l.1 == l.2)).or
        ([[(0, true)]].find? fun c => !(c.any fun l => extendAssignment x l.1 == l.2)) := by
    rw [firstFalseClause, allPairsFormula_eq, List.find?_append]
  rcases hpf : (pairs n).find? (fun c => !(c.any fun l => extendAssignment x l.1 == l.2)) with
    _ | c
  · -- Every clause `x_i ∨ ¬x_j` holds, so `x` is all false and the unit clause is chosen.
    have hall : ∀ C ∈ pairs n, CNFClause.Satisfies (extendAssignment x) C := by
      intro C hC
      have h0 := List.find?_eq_none.1 hpf C hC
      have h1 : (C.any fun l => extendAssignment x l.1 == l.2) = true := by
        cases h : (C.any fun l => extendAssignment x l.1 == l.2)
        · rw [h] at h0
          exact absurd rfl h0
        · rfl
      obtain ⟨l, hl, hl'⟩ := List.any_eq_true.1 h1
      exact ⟨l, hl, by simpa using hl'⟩
    have hx0 : x = fun _ => false := by
      rcases const_of_pairs hall with h | h
      · exact absurd (by rw [h]; exact ((allPairsFormula_spec n hn).2.2 _).2 rfl) hx
      · exact h
    subst hx0
    have hc : firstFalseClause (allPairsFormula n) (extendAssignment fun _ : Fin n => false) =
        some [(0, true)] := by
      rw [hfind, hpf]
      simp [extendAssignment]
    rw [sum_trans_cons hc]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, List.length_nil, List.get_eq_getElem,
      Fin.val_zero, List.getElem_cons_zero, add_zero, Nat.cast_zero, zero_add, div_one, one_mul]
    have hd := (hammingDist_flipAt (fun _ => false) (fun _ => true) ⟨0, hn⟩).1 (by simp)
    have hall' : hammingDist (fun _ : Fin n => false) (fun _ => true) = n := by
      simp [hammingDist]
    rw [hall'] at hd ⊢
    have h₁ : ((hammingDist (flipAt (fun _ : Fin n => false) 0) fun _ => true : ℕ) : ℝ) =
        n - 1 := by
      have : ((hammingDist (flipAt (fun _ : Fin n => false) 0) fun _ => true : ℕ) : ℝ) + 1 = n := by
        exact_mod_cast hd
      linarith
    unfold pot
    rw [h₁]
    ring
  · -- The first false clause is some `x_i ∨ ¬x_j`, with `x_i` false and `x_j` true.
    have hc : firstFalseClause (allPairsFormula n) (extendAssignment x) = some c := by
      rw [hfind, hpf]
      rfl
    obtain ⟨p, hi, j, hj, -, rfl⟩ := mem_pairs.1 (List.mem_of_find?_eq_some hpf)
    have hfalse := List.find?_some hpf
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_or, Bool.and_eq_true,
      Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hfalse
    have hxi : x ⟨p, hi⟩ ≠ true := by simpa [extendAssignment, hi] using hfalse.1
    have hxj : x ⟨j, hj⟩ = true := by simpa [extendAssignment, hj] using hfalse.2
    rw [sum_trans_cons hc]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, List.length_cons, List.length_nil,
      List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, add_zero, Nat.cast_one, zero_add]
    have h₁ := (hammingDist_flipAt x (fun _ => true) ⟨p, hi⟩).1 hxi
    have h₂ := (hammingDist_flipAt x (fun _ => true) ⟨j, hj⟩).2 hxj
    have hhalf : ∀ u v : ℝ, 1 / (1 + 1) * u + 1 / (1 + 1) * v = u / 2 + v / 2 := fun u v => by
      ring
    rw [hhalf]
    exact pot_avg h₁ h₂

/-- **On the clauses $x_p \lor \lnot x_q$ for $p \ne q$ below $n$ followed by $x_0$, for $n \ge 1$,
Schöning's walk from a start with $d$ false variables has the mean number of flips $d(2n - d)$ until
success, and $n^2$ from all false.** Let $n$ be such that every variable index of the formula is
below $n$, which holds exactly when $n \ge 1$. For an assignment $a$ of the variables
$0, \dots, n - 1$, let $P_m$ be the probability that Schöning's walk with at most $m$ flips, on this
formula and started at $a$, returns no assignment, and let $d$ be the number of variables false
under $a$, the Hamming distance from $a$ to all true. That walk checks the current
assignment and stops with success if it satisfies the formula. Otherwise, given the history, it
chooses a literal occurrence uniformly from the current first false clause in list order, using
fresh randomness, flips the variable of that literal and repeats; with no flip left it stops without
success. Then:

1. $\sum_{m \ge 0} P_m = d(2n - d)$, a sum in $[0, \infty]$: the mean number of flips until success,
   written as in the theorem above;
2. from the start with every variable false, $\sum_{m \ge 0} P_m = n^2$.

The first false clause depends on the order of the clauses; here the unit clause comes last.

Source: derived here; the upper bound $n^2$ is in substance in C. H. Papadimitriou, *On selecting a
satisfying truth assignment*, Proceedings of the 32nd Annual Symposium on Foundations of Computer
Science (1991). -/
theorem allPairsFormula_walk_mean (n : ℕ) (hφ : ∀ c ∈ allPairsFormula n, ∀ l ∈ c, l.1 < n) :
    (∀ a : Fin n → Bool, ∑' m, walk (allPairsFormula n) hφ m a none =
      ((hammingDist a (fun _ => true) * (2 * n - hammingDist a (fun _ => true)) : ℕ) : ℝ≥0∞)) ∧
      ∑' m, walk (allPairsFormula n) hφ m (fun _ => false) none = (n : ℝ≥0∞) ^ 2 := by
  have hn : 1 ≤ n := hφ [(0, true)] (by rw [allPairsFormula_eq]; simp) (0, true) (by simp)
  let S := fun (t : ℕ) (x : Fin n → Bool) =>
    Matrix.hittingSurvival (trans (allPairsFormula n)) (Sat (allPairsFormula n)) t x
  let g := fun x : Fin n → Bool => pot n (hammingDist x fun _ => true)
  have hdn : ∀ x : Fin n → Bool, hammingDist x (fun _ => true) ≤ n := fun x => by
    simpa using (hammingDist_le_card_fintype (x := x) (y := fun _ => true))
  have hg : ∀ x, 0 ≤ g x := fun x => pot_nonneg (hdn x)
  have hgA : ∀ x ∈ Sat (allPairsFormula n), g x = 0 := fun x hx => by
    have : x = fun _ => true := ((allPairsFormula_spec n hn).2.2 x).1 hx
    simp [g, this, pot]
  have hS0 : ∀ t x, 0 ≤ S t x := fun t x => Matrix.hittingSurvival_nonneg trans_nonneg t x
  have bound : ∀ m x, ∑ t ∈ Finset.range m, S t x ≤ g x := fun m x => by
    have := Matrix.sum_range_hittingSurvival_le_of_drift trans_nonneg hg one_pos
      (fun y hy => (allPairsFormula_drift hn y hy).le) m x
    rwa [div_one] at this
  have sm : ∀ x, Summable fun t => S t x := fun x =>
    summable_of_sum_range_le (hS0 · x) (bound · x)
  have dif : ∀ m x, g x - ∑ t ∈ Finset.range m, S t x ≤ (n : ℝ) ^ 2 * S m x := by
    intro m
    induction m with
    | zero =>
      intro x
      by_cases hx : x ∈ Sat (allPairsFormula n)
      · simp [hgA x hx, S, Matrix.hittingSurvival_of_mem hx]
      · simp only [S, Matrix.hittingSurvival_zero_of_notMem hx, Finset.range_zero,
          Finset.sum_empty, sub_zero, mul_one]
        exact pot_le
    | succ m ih =>
      intro x
      by_cases hx : x ∈ Sat (allPairsFormula n)
      · simp [hgA x hx, S, Matrix.hittingSurvival_of_mem hx]
      · have hstep := Matrix.sum_range_succ_hittingSurvival
          (P := trans (allPairsFormula n)) (A := Sat (allPairsFormula n)) hx m
        simp only [S] at ih ⊢
        rw [hstep, Matrix.hittingSurvival_succ_of_notMem hx,
          show g x = (∑ y, trans (allPairsFormula n) x y * g y) + 1 by
            linarith [allPairsFormula_drift hn x hx]]
        have h := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
          mul_le_mul_of_nonneg_left (ih y) (trans_nonneg (φ := allPairsFormula n) x y)
        simp only [mul_sub, Finset.sum_sub_distrib] at h
        simp_rw [mul_left_comm (trans (allPairsFormula n) x _) ((n : ℝ) ^ 2), ← Finset.mul_sum] at h
        linarith
  have heq : ∀ x, ∑' t, S t x = g x := fun x => by
    have fLim := (sm x).hasSum.tendsto_sum_nat
    have zLim := (sm x).tendsto_atTop_zero.const_mul ((n : ℝ) ^ 2)
    apply le_antisymm (le_of_tendsto fLim (Filter.Eventually.of_forall fun m => bound m x))
    have h := le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub fLim) zLim (fun m => dif m x)
    simp only [mul_zero] at h
    linarith
  have key : ∀ x, ∑' m, walk (allPairsFormula n) hφ m x none = ENNReal.ofReal (g x) := fun x => by
    simp_rw [walk_none_eq hφ]
    rw [← ENNReal.ofReal_tsum_of_nonneg (hS0 · x) (sm x)]
    exact congrArg ENNReal.ofReal (heq x)
  have hcast : ∀ x, g x =
      ((hammingDist x (fun _ => true) * (2 * n - hammingDist x (fun _ => true)) : ℕ) : ℝ) :=
    fun x => by
      have := hdn x
      simp only [g, pot]
      push_cast [show hammingDist x (fun _ => true) ≤ 2 * n by omega]
      ring
  refine ⟨fun a => by rw [key, hcast, ENNReal.ofReal_natCast], ?_⟩
  have hall : hammingDist (fun _ : Fin n => false) (fun _ => true) = n := by
    simp [hammingDist]
  rw [key, hcast, hall, ENNReal.ofReal_natCast]
  rw [show n * (2 * n - n) = n ^ 2 by rw [show 2 * n - n = n by omega, sq]]
  push_cast
  rfl

end Cslib.Algorithms.SAT.TwoSAT.RandomWalk
