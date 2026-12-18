/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SignedMatchingMoment
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Youngest branching labels in recursive trees

Start with the root labeled zero. Each new vertex chooses an earlier parent uniformly and
independently. For the last $m$ labels, count the parents with at least two children.
The generating function of this count has a Poisson limit on the $n^{2/3}$ scale.
The youngest parent and the youngest branching parent have asymptotically independent
gaps on different scales. For an existing parent, a gap of at least $m$ labels means
there is no such parent in the last $m$. The branching-window void event includes a
branchless tree.

For the exact law, a suffix without a branch is a forest of increasing chains. With $c$
chains, the next arrival has one unused terminal parent per chain, or can choose any of
the $N$ older vertices to start a new chain. This is the second-kind Stirling recurrence.
For the limit theorem, let $J$ count suffix edges, $U$ the distinct parents among them,
and $B$ the branching parents. The next step creates a new branching parent precisely
when it chooses one of the $U-B$ labels used once. Repeated attachments are not independent.
The independent internal-edge indicators instead control the variance of $J$, and
$0\le B\le J-U$ controls the error in replacing the random rate by a deterministic rate.
The sum of these rates tends to $s^3/6$; a separate exposure of the final Rayleigh-scale
window gives the product survival law. Only the recursive growth model is taken from the source.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*,
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf).
-/

open Finset Filter Topology
namespace MathlibExt.Probability.RecursiveTreeYoungestBranch

/-- **Independent parent choices.** With `N` vertices labelled $0,\dots,N-1$ already present,
record the parents of the next `m` vertices: the vertex with label $N+k$ takes its parent among
$0,\dots,N+k-1$. A full recursive tree on `n+1` vertices is `History 1 n`.

Source: Frieze–Karoński, [§20.2](https://www.math.cmu.edu/~af1p/Book.pdf), model only. -/
@[expose, reducible] public def History (N : ℕ) : ℕ → Type
  | 0 =>
    Unit
  | m + 1 =>
    History N m × Fin (N + m)

/-- **Enumeration of all growth histories.** The next parent is any one of the existing labels.

Source: the independent parent law in Frieze–Karoński §20.2. -/
public instance historyFintype (N : ℕ) : (m : ℕ) → Fintype (History N m)
  | 0 =>
    inferInstanceAs (Fintype Unit)
  | m + 1 =>
    letI := historyFintype N m
    inferInstanceAs (Fintype (History N m × Fin (N + m)))

/-- **Parent labels in reverse arrival order.** A repeated label has more than one child.

Source: the uniform recursive tree model in Frieze–Karoński §20.2. -/
@[expose] public def parents {N : ℕ} : {m : ℕ} → History N m → List ℕ
  | 0, _ =>
    []
  | _ + 1, (h, q) =>
    q.val :: parents h

/-- **Edges with parent in the suffix.** `cut` is the first label of the suffix.

Source: defined here for the recursive parent table. -/
@[expose] public def edges {N m} (cut : ℕ) (h : History N m) :=
    ((parents h).filter (cut ≤ ·)).length

private def seen {N m} (cut : ℕ) (h : History N m) := ((parents h).filter (cut ≤ ·)).toFinset

private def fork {N m} (cut : ℕ) (h : History N m) :=
    (seen cut h).filter (fun i ↦ 2 ≤ (parents h).count i)

/-- **Number of distinct branching parents in a suffix.** The number of labels at least `cut`
that are the parent of two or more of the arrivals recorded in `h`; a label with three or more
such children still counts once.

Source: defined here for the outdegrees of the recursive parent table. -/
@[expose] public def branches {N m} (cut : ℕ) (h : History N m) :=
  (((parents h).filter (cut ≤ ·)).toFinset.filter (fun i ↦ 2 ≤ (parents h).count i)).card

/-- **Uniform average.** The mean of `f` over all growth histories in `History N m`: the sum
of its values divided by the number of histories, which is the rising factorial
$N(N+1)\cdots(N+m-1)$. When $N = 0$ and $m \ge 1$ there are no histories, and the average is
$0$ (the convention $x / 0 = 0$).

Source: independent earlier-parent choices, Frieze–Karoński
[§20.2](https://www.math.cmu.edu/~af1p/Book.pdf). -/
public noncomputable abbrev average {N m} (f : History N m → ℝ) :=
  MathlibExt.Combinatorics.SignedMatchingMoment.mean f

private lemma cardH (N m) : Fintype.card (History N m) = N.ascFactorial m := by
  induction m with
  | zero =>
    rfl
  | succ m ih =>
    change Fintype.card (History N m × Fin (N + m)) = _
    rw [Fintype.card_prod, ih, Fintype.card_fin, Nat.ascFactorial_succ, mul_comm]

private lemma cardP {N m} (p : 0 < N) : 0 < (Fintype.card (History N m) : ℝ) := by
  rw [cardH]
  induction m with
  | zero =>
    norm_num
  | succ m ih =>
    rw [Nat.ascFactorial_succ, Nat.cast_mul]
    positivity

private lemma constA {N} (p : 0 < N) (m) (c : ℝ) : average (fun _ : History N m ↦ c) = c := by
  simp [average, MathlibExt.Combinatorics.SignedMatchingMoment.mean]
  field_simp [(cardP (m := m) p).ne']

private lemma zeroA (N) (f : History N 0 → ℝ) : average f = f () := by
  let : Unique (History N 0) := inferInstanceAs (Unique Unit)
  simp [average, MathlibExt.Combinatorics.SignedMatchingMoment.mean]

private lemma addA {N m} (f g : History N m → ℝ) :
    average (fun h ↦ f h + g h) = average f + average g := by
  simp [average, MathlibExt.Combinatorics.SignedMatchingMoment.mean, sum_add_distrib, add_div]

private lemma subA {N m} (f g : History N m → ℝ) :
    average (fun h ↦ f h - g h) = average f - average g := by
  simp [average, MathlibExt.Combinatorics.SignedMatchingMoment.mean, sum_sub_distrib, sub_div]

private lemma mulA {N m} (c : ℝ) (f : History N m → ℝ) :
    average (fun h ↦ c * f h) = c * average f := by
  unfold average MathlibExt.Combinatorics.SignedMatchingMoment.mean
  rw [← mul_sum, mul_div_assoc]

private lemma monoA {N m} {f g : History N m → ℝ} (l : ∀ h, f h ≤ g h) : average f ≤ average g := by
  unfold average MathlibExt.Combinatorics.SignedMatchingMoment.mean
  gcongr with h _
  exact l h

private lemma stepA {N m} (f : History N (m + 1) → ℝ) :
    average f = average (fun h : History N m ↦ (∑ q : Fin (N + m), f (h, q)) / (N + m : ℝ)) := by
  unfold average MathlibExt.Combinatorics.SignedMatchingMoment.mean
  change (∑ z : History N m × Fin (N + m), f z) / (Fintype.card (History N m × Fin (N + m)) : ℝ) = _
  rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin]
  push_cast
  rw [← sum_div, div_div, mul_comm (N + m : ℝ)]

private lemma parent_lt {N m} (h : History N m) {v} (hv : v ∈ parents h) : v < N + m := by
  induction m with
  | zero =>
    simp [parents] at hv
  | succ m ih =>
    rcases h with ⟨h, q⟩
    rw [parents, List.mem_cons] at hv
    rcases hv with rfl | hv
    · have := q.isLt
      omega
    · have := ih h hv
      omega

private lemma seen_mem {N m cut v} {h : History N m} :
    v ∈ seen cut h ↔ v ∈ parents h ∧ cut ≤ v := by
  simp [seen]

private lemma fork_mem {N m cut v} {h : History N m} :
    v ∈ fork cut h ↔ 2 ≤ (parents h).count v ∧ cut ≤ v := by
  rw [fork, mem_filter, seen_mem]
  constructor <;> rintro h'
  · tauto
  · exact ⟨⟨List.count_pos_iff.mp (by omega), h'.2⟩, h'.1⟩

private lemma seen_le {N m} (h : History N m) : (seen N h).card ≤ edges N h := by
  exact List.toFinset_card_le _

private lemma fork_sub {N m} (h : History N m) : fork N h ⊆ seen N h := filter_subset ..

private lemma edges_step {N m} (h : History N m) (q : Fin (N + m)) :
    edges N (m := m + 1) (h, q) = edges N h + (if N ≤ q.val then 1 else 0) := by
  by_cases l : N ≤ q.val <;> simp [edges, parents, l]

private lemma seen_step {N m} (h : History N m) (q : Fin (N + m)) :
    seen N (m := m + 1) (h, q) = if N ≤ q.val then insert q.val (seen N h) else seen N h := by
  by_cases l : N ≤ q.val <;> simp [seen, parents, l]

private lemma fork_step {N m} (h : History N m) (q : Fin (N + m)) :
    fork N (m := m + 1) (h, q) = if q.val ∈ seen N h then insert q.val
    (fork N h) else fork N h := by
  ext i
  rw [fork_mem]
  change (2 ≤ (q.val :: parents h).count i ∧ N ≤ i) ↔ _
  by_cases e : q.val = i
  · subst i
    by_cases s : q.val ∈ seen N h
    · rw [ite_eq_left s]
      simp only [mem_insert, eq_self, true_or, iff_true, List.count_cons_self]
      have z := List.count_pos_iff.mpr (seen_mem.mp s).1
      exact ⟨by omega, (seen_mem.mp s).2⟩
    · rw [ite_eq_right s, fork_mem, List.count_cons_self]
      rw [seen_mem] at s
      by_cases l : N ≤ q.val
      · have nn : q.val ∉ parents h := fun v ↦ s ⟨v, l⟩
        simp [List.count_eq_zero.mpr nn]
      · simp [l]
  · rw [List.count_cons_of_ne e]
    split_ifs <;> simp [fork_mem, Ne.symm e]

private def J {N m} (h : History N m) : ℝ := edges N h

private def U {N m} (h : History N m) : ℝ := (seen N h).card

private def B {N m} (h : History N m) : ℝ := branches N h
-- Counts beyond the first use of a suffix parent, including third and later children.

private def R {N m} (h : History N m) : ℝ := J h - U h

private lemma Rp {N m} (h : History N m) : 0 ≤ R h := sub_nonneg.mpr (Nat.cast_le.mpr (seen_le h))

private lemma Jstep {N m} (h : History N m) (q : Fin (N + m)) :
    J (m := m + 1) (h, q) = J h + if N ≤ q.val then 1 else 0 := by
  rw [J, edges_step, Nat.cast_add]
  split_ifs <;> simp [J]

private lemma Rstep {N m} (h : History N m) (q : Fin (N + m)) :
    R (m := m + 1) (h, q) = R h + if q.val ∈ seen N h then 1 else 0 := by
  unfold R U
  rw [Jstep, seen_step]
  by_cases s : q.val ∈ seen N h
  · simp [s, (seen_mem.mp s).2]
    ring
  · by_cases l : N ≤ q.val <;> simp [s, l, card_insert_of_notMem]

private lemma Bstep {N m} (h : History N m) (q : Fin (N + m)) :
    branches N (m := m + 1) (h, q) = branches N h +
    if q.val ∈ seen N h \ fork N h then 1 else 0 := by
  change (fork N (m := m + 1) (h, q)).card = (fork N h).card + _
  rw [fork_step]
  by_cases v : q.val ∈ seen N h <;> by_cases b :
      q.val ∈ fork N h <;> simp [v, b, card_insert_of_notMem]

private lemma BR {N m} (h : History N m) : B h ≤ R h := by
  induction m with
  | zero =>
    cases h
    simp [B, R, J, U, edges, seen, branches, parents]
  | succ m ih =>
    rcases h with ⟨h, q⟩
    unfold B
    rw [Bstep, Rstep, Nat.cast_add]
    have v := ih h
    unfold B at v
    by_cases a : q.val ∈ seen N h <;> by_cases b : q.val ∈ fork N h <;> simp [a, b] <;> linarith

private lemma seen_subset {N m} (h : History N m) : seen N h ⊆ Ico N (N + m) := by
  intro v hv
  exact mem_Ico.mpr ⟨(seen_mem.mp hv).2, parent_lt h (seen_mem.mp hv).1⟩

private lemma used_le {N m} (h : History N m) : (seen N h).card ≤ m := by
  simpa using card_le_card (seen_subset h)
/-! ## Counting histories without branching -/

private lemma good_step {N m} (h : History N m) (q : Fin (N + m)) :
    branches N (m := m + 1) (h, q) = 0 ↔ branches N h = 0 ∧ q.val ∉ seen N h := by
  change (fork N (m := m + 1) (h, q)).card = 0 ↔ (fork N h).card = 0 ∧ _
  rw [fork_step]
  by_cases s : q.val ∈ seen N h <;> simp [s]

private lemma distinct_good {N m} (h : History N m) (z : branches N h = 0) :
    (seen N h).card = edges N h := by
  induction m with
  | zero =>
    cases h
    rfl
  | succ m ih =>
    rcases h with ⟨h, q⟩
    obtain ⟨g, no⟩ := (good_step ..).mp z
    rw [seen_step, edges_step]
    split_ifs <;> simp [card_insert_of_notMem no, ih h g]

private def Good {N m} (h : History N m) (c : ℕ) := branches N h = 0 ∧ (seen N h).card + c = m

private instance {N m} (h : History N m) (c) : Decidable (Good h c) := by
  unfold Good
  infer_instance

private def cnt (N m c : ℕ) := ∑ h : History N m, if Good h c then 1 else (0 : ℕ)

private lemma count_set {d} {s : Finset ℕ} (sub : s ⊆ range d) :
    (∑ q : Fin d, if q.val ∈ s then 1 else (0 : ℕ)) = s.card := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j ∈ s then 1 else (0 : ℕ)), ← card_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  exact and_iff_right_of_imp (fun h ↦ mem_range.mp (sub h))

private def freshSet {N m} (h : History N m) := Ico N (N + m) \ seen N h

private lemma fresh_sub {N m} (h : History N m) : freshSet h ⊆ range (N + m) := by
  intro i hi
  exact mem_range.mpr (mem_Ico.mp (mem_sdiff.mp hi).1).2

private lemma fresh_card {N m} (h : History N m) : (freshSet h).card = m - (seen N h).card := by
  rw [freshSet, card_sdiff_of_subset (seen_subset h)]
  simp

private lemma good_split {N m} (h : History N m) (q : Fin (N + m)) (c) :
    Good (m := m + 1) (h, q) (c + 1) ↔ (q.val < N ∧ Good h c) ∨ (q.val ∈ freshSet h ∧ Good h (c +
    1)) := by
  unfold Good
  rw [good_step, seen_step]
  by_cases l : N ≤ q.val
  · have nl := not_lt.mpr l
    by_cases v : q.val ∈ seen N h <;> simp [freshSet, l, nl, q.isLt, v, card_insert_of_notMem]
    omega
  · have no : q.val ∉ seen N h := fun v ↦ l (seen_mem.mp v).2
    simp [freshSet, l, no, Nat.lt_of_not_ge l]
    omega

private lemma good_zero {N m} (h : History N m) (q : Fin (N + m)) :
    ¬ Good (m := m + 1) (h, q) 0 := by
  rintro ⟨g, size⟩
  obtain ⟨_, s⟩ := (good_step ..).mp g
  rw [seen_step] at size
  by_cases l : N ≤ q.val
  · have v : q.val ∈ Ico N (N + m) := mem_Ico.mpr ⟨l, q.isLt⟩
    have sub : insert q.val (seen N h) ⊆ Ico N (N + m) := insert_subset v (seen_subset h)
    have := card_le_card sub
    simp [l, card_insert_of_notMem s] at size this
    omega
  · simp [l] at size
    have := used_le h
    omega

private lemma cnt_law (N m c : ℕ) : cnt N m c = Nat.stirlingSecond m c * N ^ c := by
  induction m generalizing c with
  | zero =>
    cases c with
    | zero =>
      simp [cnt, Good, branches, seen, parents, Nat.stirlingSecond]
    | succ c =>
      simp [cnt, Good, seen, parents, Nat.stirlingSecond]
  | succ m ih =>
    cases c with
    | zero =>
      unfold cnt
      change (∑ h : History N m × Fin (N + m), if Good (N := N) (m := m +
          1) h 0 then 1 else (0 : ℕ)) = _
      rw [Fintype.sum_prod_type]
      simp [good_zero, Nat.stirlingSecond]
    | succ c =>
      have row (h : History N m) : (∑ q : Fin (N + m), if Good (m := m + 1) (h, q) (c +
          1) then 1 else (0 : ℕ)) = N * (if Good h c then 1 else 0) + (c + 1) * (if Good h (c +
          1) then 1 else 0) := by
        have one (q : Fin (N + m)) : (if Good (m := m + 1) (h, q) (c + 1) then 1 else (0 : ℕ)) =
            (if q.val ∈ range N then 1 else 0) * (if Good h c then 1 else 0) +
            (if q.val ∈ freshSet h then 1 else 0) * (if Good h (c + 1) then 1 else 0) := by
          simp only [good_split]
          by_cases v : q.val < N <;> by_cases w : q.val ∈ freshSet h <;> by_cases g :
              Good h c <;> by_cases j : Good h (c + 1) <;> simp_all [mem_range, freshSet]
          omega
        simp_rw [one, sum_add_distrib, ← sum_mul]
        rw [count_set (range_mono (Nat.le_add_right N m)), card_range, count_set (fresh_sub h),
          fresh_card]
        split_ifs <;> simp_all [Good] <;> omega
      unfold cnt
      change (∑ h : History N m × Fin (N + m), if Good (N := N) (m := m + 1) h (c +
          1) then 1 else (0 : ℕ)) = _
      rw [Fintype.sum_prod_type]
      simp_rw [row, sum_add_distrib, ← mul_sum]
      change N * cnt N m c + (c + 1) * cnt N m (c + 1) = _
      rw [ih, ih, Nat.stirlingSecond_succ_succ, pow_succ]
      ring

/-- **Marked no-branch law.** For every number $N$ of older vertices and $0 \le j \le m$, under
the uniform average over the parent choices of the next $m$ arrivals (`average` over
`History N m`), the probability that exactly $j$ of their edges have a parent among these
arrivals and that none of these arrivals has two or more children equals the second-kind
Stirling weight
$S(m,m-j)N^{m-j}/N^{\overline m}$, where $N^{\overline m} = N(N+1)\cdots(N+m-1)$.
The statement involves only the parent choices of the $m$ new vertices. For $N = 0$ and
$m \ge 1$ there are no histories, and both sides are $0$ by the convention $x / 0 = 0$.

Source: derived here by extending a chain or starting a new chain. -/
public theorem marked_no_branch {N m j : ℕ} (hj : j ≤ m) :
    average (fun h : History N m ↦ if branches N h = 0 ∧ edges N h = j then (1 : ℝ) else 0) =
    (Nat.stirlingSecond m (m - j) * N ^ (m - j) : ℕ) / (N.ascFactorial m : ℝ) := by
  have e (h : History N m) : branches N h = 0 ∧ edges N h = j ↔ Good h (m - j) := by
    unfold Good
    by_cases z : branches N h = 0
    · simp only [z, true_and, distinct_good h z]
      omega
    · simp [z]
  unfold average MathlibExt.Combinatorics.SignedMatchingMoment.mean
  rw [cardH, ← cnt_law, cnt, Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro h _
  dsimp only
  simp only [e]
  split_ifs <;> simp

private lemma update {N m} (np : 0 < N) (F : History N (m + 1) → ℝ) (v w : History N m → ℝ)
    (s : History N m → Finset ℕ) (sub : ∀ h, s h ⊆ range (N + m)) (step : ∀ h q, F (h, q) =
        if q.val ∈ s h then v h else w h) :
    average F = average (fun h ↦ w h + (v h - w h) * (s h).card / (N + m : ℝ)) := by
  rw [stepA]
  congr 1
  funext h
  have a (q : Fin (N + m)) : F (h, q) = w h + (v h - w h) * (if q.val ∈ s h then 1 else 0) := by
    rw [step]
    split_ifs <;> ring
  have cnts : (∑ q : Fin (N + m), if q.val ∈ s h then (1 : ℝ) else 0) = (s h).card := by
    exact_mod_cast count_set (sub h)
  simp_rw [a, sum_add_distrib, ← mul_sum, cnts]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]
  have p : 0 < (N + m : ℝ) := by
    positivity
  field_simp
noncomputable section

/-! ## Moments of the number of suffix edges -/

private def p (N m : ℕ) : ℝ := (m : ℝ) / (N + m)

private def mu (N m : ℕ) := ∑ j ∈ range m, p N j

private lemma mu_step (N m) : mu N (m + 1) = mu N m + p N m := sum_range_succ ..

private lemma mu_bd {N : ℕ} (np : 0 < N) (m : ℕ) : 0 ≤ mu N m ∧ mu N m ≤ (m : ℝ) ^ 2 / N := by
  unfold mu p
  constructor
  · positivity
  · have eq := sum_le_sum (f := fun j : ℕ ↦ (j : ℝ) / (N + j)) (g := fun _ ↦ (m : ℝ) / N) (s :=
        range m) (fun j hj ↦ div_le_div₀ (by positivity) (Nat.cast_le.mpr (mem_range.mp hj).le)
        (Nat.cast_pos.mpr np) (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    apply eq.trans_eq
    simp
    ring

private lemma internal_step {N m} (np : 0 < N) (F : History N (m + 1) → ℝ) (v w : History N m →
    ℝ) (h : ∀ t q, F (t, q) = if N ≤ q.val then v t else w t) : average F = average (fun t ↦ w t +
    (v t - w t) * p N m) := by
  rw [update np F v w (fun _ ↦ Ico N (N + m)) (fun _ j hj ↦ mem_range.mpr (mem_Ico.mp hj).2)
    (fun t q ↦ by simpa [q.isLt] using h t q)]
  simp [p, mul_div_assoc]

private lemma meanJ {N} (np : 0 < N) (m) : average (J (N := N) (m := m)) = mu N m := by
  induction m with
  | zero =>
    rw [zeroA]
    simp [J, edges, parents, mu]
  | succ m ih =>
    rw [internal_step np J (fun t ↦ J t + 1) J (by intro t q; rw [Jstep]; split_ifs <;> ring),
      mu_step]
    simp only [add_sub_cancel_left, one_mul, addA, constA np, ih]

private lemma varJ {N} (np : 0 < N) (m) :
    average (fun h : History N m ↦ (J h - mu N m) ^ 2) ≤ mu N m := by
  induction m with
  | zero =>
    rw [zeroA]
    norm_num [J, parents, edges, mu]
  | succ m ih =>
    let d (t : History N m) := J t - mu N m
    let q := p N m
    have eq := internal_step np (fun t : History N (m + 1) ↦ (J t - mu N (m + 1)) ^ 2)
      (fun t ↦ (d t + 1 - q) ^ 2) (fun t ↦ (d t - q) ^ 2) (by
        intro t a
        rw [Jstep, mu_step]
        dsimp [d, q]
        split_ifs <;> ring)
    have easy (t : History N m) : (d t - q) ^ 2 + ((d t + 1 - q) ^ 2 - (d t - q) ^ 2) * p N m =
        (d t) ^ 2 + (q - q ^ 2) := by
      dsimp [q]
      ring
    simp_rw [easy] at eq
    rw [eq, addA, constA np, mu_step]
    dsimp [q, d]
    linarith [sq_nonneg (p N m)]

private lemma absA {N m} (f : History N m → ℝ) : |average f| ≤ average (fun h ↦ |f h|) := by
  unfold average MathlibExt.Combinatorics.SignedMatchingMoment.mean
  rw [abs_div]
  simp only [Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)

private lemma dev {N} (np : 0 < N) (m) :
    average (fun h : History N m ↦ |J h - mu N m|) ≤ (m + 1 : ℝ) / Real.sqrt N := by
  let v := (m + 1 : ℝ) / Real.sqrt N
  have pos : 0 < v := by
    dsimp [v]
    positivity
  have pt (h : History N m) : (2 * v)*|J h - mu N m| ≤ (J h - mu N m) ^ 2 + v ^ 2 := by
    nlinarith only [sq_nonneg (|J h - mu N m|-v), sq_abs (J h - mu N m)]
  have bound := monoA pt
  rw [mulA, addA, constA np] at bound
  have var := varJ np m
  have vv : mu N m ≤ v ^ 2 := by
    apply (mu_bd (by exact np) m).2.trans
    dsimp [v]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    gcongr
    linarith
  change _ ≤ v
  nlinarith only [bound, var, vv, mul_pos pos (show 0 < (2 : ℝ) by norm_num)]

private lemma Rmean_step {N} (np : 0 < N) (m) :
    average (R (N := N) (m := m + 1)) = average (R (N := N) (m := m)) + (1 / (N + m : ℝ)) *
    average (U (N := N) (m := m)) := by
  have e := update np (R (N := N) (m := m + 1)) (fun t ↦ R t + 1) R (seen N) (fun t i hi ↦
      mem_range.mpr (parent_lt t (seen_mem.mp hi).1)) (fun t q ↦ by rw [Rstep]; split_ifs <;> ring)
  simp only [add_sub_cancel_left, one_mul] at e
  rw [e, ← mulA, ← addA]
  congr 1
  funext t
  unfold U
  ring

private lemma meanR {N} (np : 0 < N) (m) : average (R (N := N) (m := m)) ≤ (m : ℝ) ^ 3 / N ^ 2 := by
  induction m with
  | zero =>
    rw [zeroA]
    norm_num [R, J, U, edges, parents, seen]
  | succ m ih =>
    have u := monoA (fun t : History N m ↦ (Nat.cast_le.mpr (seen_le t) : U t ≤ J t))
    change average (U (N := N) (m := m)) ≤ average J at u
    rw [meanJ np] at u
    rw [Rmean_step np]
    have e := (mu_bd np m).2
    have step : 1 / (N + m : ℝ) * average (U (N := N) (m := m)) ≤ (1 / (N : ℝ)) * ((m : ℝ) ^ 2 /
        N) := by
      apply mul_le_mul _ (u.trans e)
        (by unfold average MathlibExt.Combinatorics.SignedMatchingMoment.mean U; positivity)
        (by positivity)
      apply one_div_le_one_div_of_le (Nat.cast_pos.mpr np)
      linarith [Nat.cast_nonneg (α := ℝ) m]
    push_cast
    apply (add_le_add ih step).trans
    rw [show 1 / (N : ℝ) * ((m : ℝ) ^ 2 / N) = m ^ 2 / (N : ℝ) ^ 2 by ring, ← add_div]
    gcongr
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-! ## One-step error for the branching-count generating function -/

private def G (N m : ℕ) (z : ℝ) := average (fun h : History N m ↦ z ^ branches N h)

private def rate (N m : ℕ) := mu N m / (N + m : ℝ)

private def single {N m} (h : History N m) := seen N h \ fork N h

private lemma single_card {N m} (h : History N m) : ((single h).card : ℝ) = J h - R h - B h := by
  rw [single, card_sdiff_of_subset (fork_sub h), Nat.cast_sub (card_le_card (fork_sub h))]
  change U h - B h = _
  unfold R
  ring

private lemma single_dev {N m} (h : History N m) :
    |((single h).card : ℝ) - mu N m| ≤ |J h - mu N m| + 2 * R h := by
  rw [single_card, show J h - R h - B h - mu N m = (J h - mu N m) - (R h + B h) by ring]
  apply (abs_sub ..).trans
  rw [abs_of_nonneg (add_nonneg (Rp h) (by unfold B; positivity))]
  linarith only [BR h]

private lemma rate_nonneg (N m) : 0 ≤ rate N m := by
  unfold rate mu p
  positivity

private lemma rate_hi {N} (np : 0 < N) (m) : rate N m ≤ (m : ℝ) ^ 2 / N ^ 2 := by
  unfold rate
  rw [pow_two (N : ℝ), ← div_div]
  exact div_le_div₀ (by positivity) (mu_bd np _).2 (Nat.cast_pos.mpr np)
      (by linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma G_bounds {N} (np : 0 < N) (m) {z : ℝ} (zp : 0 ≤ z) (zl : z ≤ 1) :
    0 ≤ G N m z ∧ G N m z ≤ 1 := by
  constructor
  · unfold G average MathlibExt.Combinatorics.SignedMatchingMoment.mean
    positivity
  · exact (monoA (fun h : History N m ↦ (pow_le_one₀ zp zl : z ^ branches N h ≤ 1))).trans_eq
      (constA np m 1)

private lemma drift {N} (np : 0 < N) (m) {z : ℝ} (zp : 0 ≤ z) (zl : z ≤ 1) :
    |G N (m + 1) z - G N m z * (1 - (1 - z) * rate N m)| ≤ ((m + 1 : ℝ) / Real.sqrt N + 2 *
    (m : ℝ) ^ 3 / N ^ 2) / N := by
  let f (h : History N m) := z ^ branches N h
  let d (h : History N m) := ((single h).card : ℝ) - mu N m
  have ex := update np (fun h : History N (m + 1) ↦ z ^ branches N h) (fun h ↦ z *
      f h) f single (fun t i hi ↦ mem_range.mpr (parent_lt t (seen_mem.mp (mem_sdiff.mp hi).1).1))
      (fun t q ↦ by
        rw [Bstep]
        by_cases b : q.val ∈ single t <;> simp [single] at b ⊢ <;> simp [b, f, pow_succ, mul_comm]
        aesop)
  have e : G N (m + 1) z - G N m z * (1 - (1 - z) * rate N m) = ((z - 1) / (N + m : ℝ)) *
      average (fun h ↦ f h * d h) := by
    change average _ - average f * _ = _
    rw [ex, mul_comm (average f), ← mulA, ← subA, ← mulA]
    congr 1
    funext h
    unfold d rate
    ring
  have v := (absA (fun h ↦ f h * d h)).trans (monoA (g := fun h ↦ |J h - mu N m| + 2 * R h) (fun h ↦
      by rw [abs_mul, abs_of_nonneg (pow_nonneg zp _ : 0 ≤
      f h)]; exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ zp zl)).trans (single_dev h)))
  rw [addA, mulA] at v
  have bound := v.trans (add_le_add (dev np m) (mul_le_mul_of_nonneg_left (meanR np m)
      (by norm_num : (0 : ℝ) ≤ 2)))
  rw [e, abs_mul, abs_div, abs_of_nonneg (show 0 ≤ (N + m : ℝ) by positivity),
    abs_of_nonpos (by linarith : z - 1 ≤ 0), div_mul_eq_mul_div]
  have denom : (N : ℝ) ≤ N + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  apply div_le_div₀ (by positivity) _ (Nat.cast_pos.mpr np) denom
  rw [mul_div_assoc]
  apply (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans bound

private lemma exp_err {a : ℝ} (h : 0 ≤ a) : |(1 - a) - Real.exp (-a)| ≤ a ^ 2 := by
  rw [abs_of_nonpos (by linarith [Real.add_one_le_exp (-a)] : 1 - a - Real.exp (-a) ≤ 0)]
  have hi : Real.exp (-a) ≤ 1 / (1 + a) := by
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (by linarith)
    linarith [Real.add_one_le_exp a]
  have r : 1 / (1 + a) ≤ 1 - a + a ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [pow_nonneg h 3]
  linarith

private def cum (N m) := ∑ j ∈ range m, rate N j

private def err (N m : ℕ) : ℝ := ((m + 1 : ℝ) / Real.sqrt N + 2 * (m : ℝ) ^ 3 / N ^ 2) / N +
    ((m : ℝ) ^ 2 / N ^ 2) ^ 2
-- The deterministic exponential factors lie in [0,1], so earlier absolute errors
-- can be summed without amplification.

private lemma approximation {N} (np : 0 < N) {z : ℝ} (zp : 0 ≤ z) (zl : z ≤ 1) (M : ℕ) :
    ∀ m ≤ M, |G N m z - Real.exp (-(1 - z) * cum N m)| ≤ (m : ℝ) * err N M := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [G, zeroA]
    simp [branches, parents, cum]
  | succ m ih =>
    intro fit
    have le : m ≤ M := by
      omega
    let a := (1 - z) * rate N m
    let T := Real.exp (-a)
    have ap : 0 ≤ a := mul_nonneg (sub_nonneg.mpr zl) (rate_nonneg ..)
    have tl : T ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ap)
    have z1 := (G_bounds np m zp zl)
    have d := drift np m zp zl
    have row : |G N (m + 1) z - G N m z * T| ≤ err N M := by
      rw [show G N (m + 1) z - G N m z * T = (G N (m + 1) z - G N m z * (1 - a)) + G N m z *
        ((1 - a) - T) by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul, abs_of_nonneg z1.1]
      apply (add_le_add d ((mul_le_of_le_one_left (abs_nonneg _) z1.2).trans (exp_err ap))).trans
      unfold err
      apply add_le_add
      · gcongr
      · apply pow_le_pow_left₀ ap _
        apply (mul_le_of_le_one_left (rate_nonneg ..) (by linarith : 1 - z ≤ 1)).trans
        apply (rate_hi np m).trans
        gcongr
    have ext : Real.exp (-(1 - z) * cum N (m + 1)) = Real.exp (-(1 - z) * cum N m) * T := by
      rw [cum, sum_range_succ, mul_add, Real.exp_add]
      simp only [cum, T, a, neg_mul]
    rw [ext, show G N (m + 1) z - Real.exp (-(1 - z) * cum N m) * T = (G N (m + 1) z - G N m z *
      T) + (G N m z - Real.exp (-(1 - z) * cum N m)) * T by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    apply (add_le_add row ((mul_le_of_le_one_right (abs_nonneg _) tl).trans (ih le))).trans_eq
    push_cast
    ring

/-! ## Accumulation of the collision rate -/

private def tri (m : ℕ) := (m : ℝ) * (m - 1) / 2

private def cub (m : ℕ) := (m : ℝ) * (m - 1) * (m - 2) / 6

private lemma sum_tri (m : ℕ) : (∑ i ∈ range m, (i : ℝ)) = tri m := by
  induction m with
  | zero =>
    simp [tri]
  | succ m ih =>
    rw [sum_range_succ, ih]
    unfold tri
    push_cast
    ring

private lemma sum_cub (m : ℕ) : (∑ j ∈ range m, tri j) = cub m := by
  induction m with
  | zero =>
    simp [cub]
  | succ m ih =>
    rw [sum_range_succ, ih]
    unfold cub tri
    push_cast
    ring

private lemma cum_bounds {N : ℕ} (np : 0 < N) (m) :
    cub m / (N + m : ℝ) ^ 2 ≤ cum N m ∧ cum N m ≤ cub m / (N : ℝ) ^ 2 := by
  have row (j : ℕ) (l : j < m) : tri j / (N + m : ℝ) ^ 2 ≤ rate N j ∧ rate N j ≤ tri j /
      (N : ℝ) ^ 2 := by
    unfold rate mu p
    rw [← sum_tri, sum_div, sum_div, sum_div]
    constructor <;> apply sum_le_sum <;> intro i hi <;> rw [div_div] <;>
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) <;> rw [sq] <;> gcongr
    all_goals first
      | exact_mod_cast ((mem_range.mp hi).trans l).le
      | linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  unfold cum
  rw [← sum_cub, sum_div, sum_div]
  exact ⟨sum_le_sum fun j h ↦ (row j (mem_range.mp h)).1, sum_le_sum fun j h ↦
      (row j (mem_range.mp h)).2⟩

private def root (n : ℕ) := (n : ℝ) ^ (1 / 6 : ℝ)

private lemma root_pow (n j : ℕ) : root n ^ j = (n : ℝ) ^ ((j : ℝ) / 6) := by
  rw [root, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  congr 1
  ring

private lemma root6 (n : ℕ) : root n ^ 6 = (n : ℝ) := by
  rw [root_pow n]
  norm_num

private lemma root3 (n : ℕ) : root n ^ 3 = Real.sqrt n := by
  rw [root_pow n, Real.sqrt_eq_rpow]
  norm_num

private lemma root4 (n : ℕ) : root n ^ 4 = (n : ℝ) ^ (2 / 3 : ℝ) := by
  rw [root_pow n]
  norm_num

private lemma root_inf {N : ℕ → ℕ} (ln : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ root (N n)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp (tendsto_natCast_atTop_atTop.comp ln)

private lemma norm_cub {N m : ℕ → ℕ} {s : ℝ} (ln : Tendsto N atTop atTop) (h : Tendsto (fun n ↦
    (m n : ℝ) / root (N n) ^ 4) atTop (𝓝 s)) : Tendsto (fun n ↦ cub (m n) / (N n :
    ℝ) ^ 2) atTop (𝓝 (s ^ 3 / 6)) := by
  have v := tendsto_inv_atTop_zero.comp (root_inf ln)
  have a := h.sub (v.pow 4)
  have b := h.sub ((v.pow 4).const_mul 2)
  have L := ((h.mul a).mul b).div_const 6
  norm_num at L
  rw [show s ^ 3 / 6 = s * s * s / 6 by ring]
  apply L.congr'
  filter_upwards [ln.eventually_gt_atTop 0] with n hn
  unfold cub
  rw [← root6 (N n)]
  have pos : 0 < root (N n) := by
    unfold root
    positivity
  field_simp

private lemma small_frac {N m : ℕ → ℕ} {s : ℝ} (ln : Tendsto N atTop atTop) (h : Tendsto (fun n ↦
    (m n : ℝ) / root (N n) ^ 4) atTop (𝓝 s)) : Tendsto (fun n ↦ (m n : ℝ) / N n) atTop (𝓝 0) := by
  have a := h.mul ((tendsto_inv_atTop_zero.comp (root_inf ln)).pow 2)
  norm_num at a
  apply a.congr'
  filter_upwards [ln.eventually_gt_atTop 0] with n hn
  rw [← root6 (N n)]
  have pos : 0 < root (N n) := by
    unfold root
    positivity
  field_simp

private lemma cum_lim {N m : ℕ → ℕ} {s : ℝ} (ln : Tendsto N atTop atTop) (h : Tendsto (fun n ↦
    (m n : ℝ) / root (N n) ^ 4) atTop (𝓝 s)) : Tendsto (fun n ↦ cum (N n) (m n)) atTop (𝓝 (s ^ 3 /
    6)) := by
  have hi := norm_cub ln h
  have den := (tendsto_const_nhds (x := (1 : ℝ))).add (small_frac ln h)
  have lo := hi.div (den.pow 2) (by norm_num)
  norm_num only [add_zero, one_pow, div_one] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi _ _ <;>
      filter_upwards [ln.eventually_gt_atTop 0] with n hn
  · apply le_trans _ (cum_bounds hn _).1
    apply le_of_eq
    change _ / (1 + (m n : ℝ) / N n) ^ 2 = _
    have pos : 0 < (N n : ℝ) := Nat.cast_pos.mpr hn
    rw [show 1 + (m n : ℝ) / N n = (N n + m n : ℝ) / N n by field_simp]
    field_simp
  · exact (cum_bounds hn _).2

private lemma err_lim {N m : ℕ → ℕ} {s : ℝ} (ln : Tendsto N atTop atTop) (h : Tendsto (fun n ↦
    (m n : ℝ) / root (N n) ^ 4) atTop (𝓝 s)) : Tendsto (fun n ↦ (m n :
    ℝ) * err (N n) (m n)) atTop (𝓝 0) := by
  let u := fun n ↦ root (N n)
  let a := fun n ↦ (m n : ℝ) / u n ^ 4
  have v := tendsto_inv_atTop_zero.comp (root_inf ln)
  have z := (((h.pow 2).mul v).add (h.mul (v.pow 5))).add ((((h.pow 4).const_mul 2).mul
      (v.pow 2)).add ((h.pow 5).mul (v.pow 4)))
  norm_num at z
  apply z.congr'
  filter_upwards [ln.eventually_gt_atTop 0] with n hn
  unfold err
  rw [← root3 (N n), ← root6 (N n)]
  have pos : 0 < root (N n) := by
    unfold root
    positivity
  field_simp
  ring

private lemma G_lim {N m : ℕ → ℕ} {s : ℝ} (ln : Tendsto N atTop atTop) (h : Tendsto (fun n ↦
    (m n : ℝ) / root (N n) ^ 4) atTop (𝓝 s)) {z : ℝ} (zp : 0 ≤ z) (zl : z ≤ 1) : Tendsto (fun n ↦
    G (N n) (m n) z) atTop (𝓝 (Real.exp ((z - 1) * s ^ 3 / 6))) := by
  have a := (Real.continuous_exp.continuousAt.tendsto.comp ((cum_lim ln h).const_mul (-(1 - z))))
  have v := err_lim ln h
  have diff : Tendsto (fun n ↦ G (N n) (m n) z - Real.exp (-(1 - z) *
      cum (N n) (m n))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using
        v.neg) v _ _ <;> filter_upwards [ln.eventually_gt_atTop 0] with n hn <;>
        first | exact (abs_le.mp (approximation hn zp zl (m n) _ le_rfl)).1 | exact (abs_le.mp
        (approximation hn zp zl (m n) _ le_rfl)).2
  have both := diff.add a
  rw [zero_add] at both
  rw [show (z - 1) * s ^ 3 / 6 = -(1 - z) * (s ^ 3 / 6) by ring]
  apply both.congr
  intro n
  dsimp
  ring

/-! ## Exposing two consecutive blocks -/

private def join (N c : ℕ) : (r : ℕ) → (History N c × History (N + c) r ≃ History N (c + r))
  | 0 =>
    Equiv.prodPUnit _
  | r + 1 =>
    (Equiv.prodAssoc _ _ _).symm.trans ((join N c r).prodCongr (finCongr (Nat.add_assoc ..)))

private lemma parents_join {N c r} (h : History N c) (w : History (N + c) r) :
    parents (join N c r (h, w)) = parents w ++ parents h := by
  induction r with
  | zero =>
    rfl
  | succ r ih =>
    rcases w with ⟨w, q⟩
    change q.val :: parents (join N c r (h, w)) = q.val :: (parents w ++ parents h)
    rw [ih]

private lemma joined_avg {N c r} (F : History N (c + r) → ℝ) :
    average F = average (fun h : History N c ↦ average (fun w : History (N + c) r ↦
        F (join N c r (h, w)))) := by
  unfold average MathlibExt.Combinatorics.SignedMatchingMoment.mean
  rw [← Equiv.sum_comp (join N c r), ← Fintype.card_congr (join N c r), Fintype.card_prod,
    Fintype.sum_prod_type, Nat.cast_mul, ← sum_div, div_div, mul_comm (Fintype.card (History (N +
    c) r) : ℝ)]

private lemma ignore_prefix {N c r cut} (h : History N c) (w : History (N + c) r) (le : N + c ≤
    cut) :
    edges cut (join N c r (h, w)) = edges cut w ∧ branches cut (join N c r (h, w)) =
        branches cut w := by
  have no {i} (hi : cut ≤ i) : i ∉ parents h :=
      fun v ↦ (Nat.not_lt_of_ge (le.trans hi)) (parent_lt h v)
  have empty : (parents h).filter (cut ≤ ·)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simp
    have := parent_lt h hi
    omega
  simp only [edges, branches, parents_join, List.filter_append, empty, List.append_nil, true_and,
    List.count_append]
  congr 1
  apply filter_congr
  intro i hi
  have l : cut ≤ i := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2 |> of_decide_eq_true
  rw [List.count_eq_zero.mpr (no l), add_zero]

private lemma branch_old {N c r} (h : History N c) (w : History (N + c) r) :
    branches N h ≤ branches N (join N c r (h, w)) := by
  unfold branches
  apply card_le_card
  intro i hi
  obtain ⟨a, b⟩ := mem_filter.mp hi
  rw [parents_join]
  apply mem_filter.mpr
  constructor
  · simp only [List.filter_append, List.toFinset_append, mem_union]
    exact Or.inr a
  · rw [List.count_append]
    omega

private def zeroI (n : ℕ) : ℝ := if n = 0 then 1 else 0

private lemma pow_zeroI (n : ℕ) : (0 : ℝ) ^ n = zeroI n := by
  cases n <;> simp [zeroI]

private def void (N r : ℕ) := average (fun h : History N r ↦ zeroI (edges N h))

private def joint (N c r : ℕ) := average (fun h : History N (c + r) ↦ zeroI (branches N h) *
    zeroI (edges (N + c) h))
-- The early branch-void event is independent of the final parent-void event.
-- Replacing the former by the full branch void costs at most their marginal difference.

private lemma joint_bd {N} (np : 0 < N) (c r) :
    G N c 0 * void (N + c) r - (G N c 0 - G N (c + r) 0) ≤ joint N c r ∧ joint N c r ≤ G N c 0 *
        void (N + c) r := by
  let a (h : History N c) := zeroI (branches N h)
  let b (h : History N c) (w : History (N + c) r) := zeroI (branches N (join N c r (h, w)))
  let v (w : History (N + c) r) := zeroI (edges (N + c) w)
  have np' : 0 < N + c := by
    omega
  have prod : average (fun h : History N c ↦ average (fun w : History (N + c) r ↦ a h * v w)) =
      G N c 0 * void (N + c) r := by
    simp_rw [mulA]
    rw [show (fun h ↦ a h * average v) = (fun h ↦ average v * a h) by funext; ring, mulA, mul_comm]
    simp only [G, pow_zeroI]
    rfl
  have old : average (fun h : History N c ↦ average (fun _ : History (N + c) r ↦ a h)) =
      G N c 0 := by
    simp only [constA np', G, pow_zeroI]
    rfl
  have both : average (fun h : History N c ↦ average (fun w ↦ b h w)) = G N (c + r) 0 := by
    unfold G
    rw [joined_avg]
    simp only [pow_zeroI, b]
  have je : joint N c r = average (fun h : History N c ↦ average (fun w : History (N + c) r ↦
      b h w * v w)) := by
    unfold joint
    rw [joined_avg]
    simp_rw [(ignore_prefix _ _ le_rfl).1]
    rfl
  have pt (h : History N c) (w : History (N + c) r) :
      a h * v w - (a h - b h w) ≤ b h w * v w ∧ b h w * v w ≤ a h * v w := by
    have l := branch_old h w
    unfold a b v zeroI
    split_ifs <;> norm_num <;> omega
  rw [← prod, ← both, ← old, je, ← subA, ← subA]
  simp_rw [← subA]
  constructor <;> apply monoA <;> intro h <;> apply monoA <;> intro w <;>
      first | exact (pt h w).1 | exact (pt h w).2

private lemma void_rec {N} (np : 0 < N) (r) : void N (r + 1) = void N r * ((N : ℝ) / (N + r)) := by
  have e := internal_step np (fun h : History N (r + 1) ↦ zeroI (edges N h)) (fun _ ↦ 0) (fun h ↦
      zeroI (edges N h)) (by intro h q; rw [edges_step]; split_ifs <;> simp [zeroI])
  change average _ = _
  rw [e, mul_comm (void N r), void, ← mulA]
  congr 1
  funext h
  unfold p
  have pos : 0 < (N + r : ℝ) := by
    positivity
  field_simp
  ring

private lemma void_prod {N} (np : 0 < N) (r) : void N r = ∏ j ∈ range r, ((N : ℝ) / (N + j)) := by
  induction r with
  | zero =>
    rw [void, zeroA]
    simp [zeroI, edges, parents]
  | succ r ih =>
    rw [void_rec np, ih, prod_range_succ]

private lemma void_bounds {N : ℕ} (np : 0 < N) (r : ℕ) :
    Real.exp (-tri r / N) ≤ void N r ∧ void N r ≤ Real.exp (-tri r / (N + r)) := by
  have pos (j : ℕ) : 0 < (N : ℝ) / (N + j) := by
    positivity
  have logeq := Real.log_prod (s := range r) (fun i _ ↦ (pos i).ne')
  rw [void_prod np]
  have vp : 0 < ∏ i ∈ range r, ((N : ℝ) / (N + i)) := prod_pos (fun i _ ↦ pos i)
  rw [← Real.log_le_log_iff (Real.exp_pos _) vp, Real.log_exp, logeq, ← Real.log_le_log_iff vp
    (Real.exp_pos _), Real.log_exp, logeq, ← sum_tri, ← sum_neg_distrib, sum_div, sum_div]
  constructor <;> apply sum_le_sum <;> intro j hj
  · apply le_trans _ (Real.one_sub_inv_le_log_of_pos (pos j))
    rw [inv_div]
    apply le_of_eq
    field_simp
    ring
  · apply (Real.log_le_sub_one_of_pos (pos j)).trans
    have e : (N : ℝ) / (N + j) - 1 = -(j : ℝ) / (N + j) := by
      field_simp
      ring
    rw [e, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by gcongr; exact_mod_cast
        (mem_range.mp hj).le)

/-! ## Changing from prefix size to total tree size -/

private lemma root_ratio {N T : ℕ → ℕ} (h : Tendsto (fun n ↦ (N n : ℝ) / T n) atTop (𝓝 1)) :
    Tendsto (fun n ↦ root (N n) / root (T n)) atTop (𝓝 1) := by
  have c : ContinuousAt (fun x : ℝ ↦ x ^ (1 / 6 : ℝ)) 1 :=
      Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
  have l := c.tendsto.comp h
  rw [Real.one_rpow] at l
  apply l.congr
  intro n
  exact Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) _

private lemma transfer {T N m : ℕ → ℕ} {x : ℝ} (j : ℕ) (lT : Tendsto T atTop atTop) (frac : Tendsto
    (fun n ↦ (N n : ℝ) / T n) atTop (𝓝 1)) (h :
    Tendsto (fun n ↦ (m n : ℝ) / root (T n) ^ j) atTop (𝓝 x)) : Tendsto (fun n ↦ (m n : ℝ) /
    root (N n) ^ j) atTop (𝓝 x) := by
  have u := h.div ((root_ratio frac).pow j) (by simp)
  rw [one_pow, div_one] at u
  apply u.congr'
  filter_upwards [lT.eventually_gt_atTop 0] with n hn
  have pos : 0 < root (T n) := by
    unfold root
    positivity
  simp only [Pi.div_apply, div_pow]
  field_simp

private lemma older_large {T N : ℕ → ℕ} (lT : Tendsto T atTop atTop) (h : Tendsto (fun n ↦
    (N n : ℝ) / T n) atTop (𝓝 1)) : Tendsto N atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [lT.eventually_ge_atTop (2 * k + 1), (tendsto_order.mp h).1 (1 /
      2) (by norm_num)] with n t f
  have p : 0 < (T n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [lt_div_iff₀ p] at f
  have v : (2 : ℝ) * k + 1 ≤ T n := by
    exact_mod_cast t
  exact_mod_cast (by linarith : (k : ℝ) ≤ N n)

private lemma frac_old {T N m : ℕ → ℕ} (add : ∀ n, N n + m n = T n) (lT : Tendsto T atTop atTop)
    (small : Tendsto (fun n ↦ (m n : ℝ) / T n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (N n : ℝ) / T n) atTop (𝓝 1) := by
  have u := (tendsto_const_nhds (x := (1 : ℝ))).sub small
  rw [sub_zero] at u
  apply u.congr'
  filter_upwards [lT.eventually_gt_atTop 0] with n hn
  have e : (N n : ℝ) + m n = T n := by
    exact_mod_cast add n
  have pos := (Nat.cast_pos.mpr hn : (0 : ℝ) < T n)
  field_simp
  linarith

private lemma short_frac {T r : ℕ → ℕ} {t : ℝ} (lT : Tendsto T atTop atTop) (h : Tendsto (fun n ↦
    (r n : ℝ) / root (T n) ^ 3) atTop (𝓝 t)) : Tendsto (fun n ↦ (r n : ℝ) / T n) atTop (𝓝 0) := by
  have u := h.mul ((tendsto_inv_atTop_zero.comp (root_inf lT)).pow 3)
  norm_num at u
  apply u.congr'
  filter_upwards [lT.eventually_gt_atTop 0] with n hn
  rw [← root6 (T n)]
  have pos : 0 < root (T n) := by
    unfold root
    positivity
  field_simp

private lemma void_lim {T N r : ℕ → ℕ} {t : ℝ} (add : ∀ n, N n + r n =
    T n) (lT : Tendsto T atTop atTop) (hr :
    Tendsto (fun n ↦ (r n : ℝ) / root (T n) ^ 3) atTop (𝓝 t)) : Tendsto (fun n ↦ void (N n)
    (r n)) atTop (𝓝 (Real.exp (-t ^ 2 / 2))) := by
  have frac := frac_old add lT (short_frac lT hr)
  have lN := older_large lT frac
  have v := tendsto_inv_atTop_zero.comp (root_inf lT)
  have base := (hr.mul (hr.sub (v.pow 3))).div_const 2
  norm_num at base
  have hi : Tendsto (fun n ↦ tri (r n) / (T n : ℝ)) atTop (𝓝 (t ^ 2 / 2)) := by
    rw [sq]
    apply base.congr'
    filter_upwards [lT.eventually_gt_atTop 0] with n hn
    unfold tri
    rw [← root6 (T n)]
    have pos : 0 < root (T n) := by
      unfold root
      positivity
    field_simp
  have lo := hi.div frac one_ne_zero
  rw [div_one] at lo
  have f := Real.continuous_exp.continuousAt.tendsto.comp lo.neg
  have g := Real.continuous_exp.continuousAt.tendsto.comp hi.neg
  rw [neg_div]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' f g _ _ <;>
      filter_upwards [lT.eventually_gt_atTop 0, lN.eventually_gt_atTop 0] with n ht hn
  · apply le_trans _ (void_bounds hn _).1
    apply le_of_eq
    apply congrArg Real.exp
    change - (tri (r n) / T n / ((N n : ℝ) / T n)) = _
    field_simp
  · apply (void_bounds hn _).2.trans
    apply le_of_eq
    apply congrArg Real.exp
    rw [← Nat.cast_add, add]
    ring

private lemma pgf_total {N m T : ℕ → ℕ} {s : ℝ} (add : ∀ n, N n + m n =
    T n) (lT : Tendsto T atTop atTop) (hm :
    Tendsto (fun n ↦ (m n : ℝ) / root (T n) ^ 4) atTop (𝓝 s)) {z : ℝ} (zp : 0 ≤ z) (zl :
    z ≤ 1) : Tendsto (fun n ↦ G (N n) (m n) z) atTop (𝓝 (Real.exp ((z - 1) * s ^ 3 / 6))) := by
  have frac := frac_old add lT (small_frac lT hm)
  exact G_lim (older_large lT frac) (transfer 4 lT frac hm) zp zl

private lemma joint_limit {N c r T : ℕ → ℕ} {s t : ℝ} (add : ∀ n, N n + (c n + r n) =
    T n) (lT : Tendsto T atTop atTop) (hm :
    Tendsto (fun n ↦ ((c n + r n : ℕ) : ℝ) / root (T n) ^ 4) atTop (𝓝 s)) (hr :
    Tendsto (fun n ↦ (r n : ℝ) / root (T n) ^ 3) atTop (𝓝 t)) : Tendsto (fun n ↦ joint (N n) (c n)
    (r n)) atTop (𝓝 (Real.exp (-(s ^ 3 / 6) - t ^ 2 / 2))) := by
  have sh := hr.mul (tendsto_inv_atTop_zero.comp (root_inf lT))
  rw [mul_zero] at sh
  have cc := hm.sub sh
  rw [sub_zero] at cc
  have cs : Tendsto (fun n ↦ (c n : ℝ) / root (T n) ^ 4) atTop (𝓝 s) := by
    apply cc.congr'
    filter_upwards [lT.eventually_gt_atTop 0] with n hn
    have pos : 0 < root (T n) := by
      unfold root
      positivity
    push_cast
    dsimp only [Function.comp_apply]
    field_simp
    ring
  have frac := frac_old add lT (small_frac lT hm)
  have lN := older_large lT frac
  have G1 := G_lim (z := (0 : ℝ)) lN (transfer 4 lT frac cs) le_rfl zero_le_one
  have G2 := pgf_total add lT hm (z := (0 : ℝ)) le_rfl zero_le_one
  have V := void_lim (N := fun n ↦ N n + c n) (fun n ↦ (Nat.add_assoc ..).trans (add n)) lT hr
  have upper := G1.mul V
  have lower := upper.sub (G1.sub G2)
  rw [sub_self, sub_zero] at lower
  rw [show - (s ^ 3 / 6) - t ^ 2 / 2 = ((0 : ℝ) - 1) * s ^ 3 / 6 + (-t ^ 2 / 2) by ring,
    Real.exp_add]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper _ _ <;>
      filter_upwards [lN.eventually_gt_atTop 0] with n hn <;>
      first | exact (joint_bd hn ..).1 | exact (joint_bd hn ..).2

/-! ## From suffix growth to the full tree -/

private lemma full_restrict (a m : ℕ) (F : ℕ → ℕ → ℝ) :
    average (fun h : History 1 (a + m) ↦ F (branches (1 + a) h) (edges (1 + a) h))=
      average (fun h : History (1 + a) m ↦ F (branches (1 + a) h) (edges (1 + a) h)) := by
  rw [joined_avg]
  simp_rw [(ignore_prefix _ _ le_rfl).1, (ignore_prefix _ _ le_rfl).2]
  exact constA (by decide) a _

private lemma full_restrict' {n m} (fit : m ≤ n) (F : ℕ → ℕ → ℝ) :
    average (fun h : History 1 n ↦ F (branches (n + 1 - m) h) (edges (n + 1 - m) h))=
      average (fun h : History (n + 1 - m) m ↦ F (branches (n + 1 - m) h) (edges (n +
          1 - m) h)) := by
  generalize e : n - m = a
  have eq : n = a + m := by
    omega
  subst n
  rw [show a + m + 1 - m = 1 + a by omega]
  exact full_restrict ..

private lemma full_joint (a c r : ℕ) :
    average (fun h : History 1 (a + (c + r)) ↦ if branches (1 + a) h = 0 ∧ edges (1 + a + c) h =
        0 then (1 : ℝ) else 0) = joint (1 + a) c r := by
  rw [joined_avg]
  have row (h : History 1 a) (w : History (1 + a) (c + r)) :
      (if branches (1 + a) (join 1 a (c + r) (h, w)) = 0 ∧ edges (1 + a + c) (join 1 a (c + r) (h,
          w)) = 0 then (1 : ℝ) else 0) = zeroI (branches (1 + a) w) * zeroI (edges (1 + a +
          c) w) := by
    rw [(ignore_prefix _ _ le_rfl).2, (ignore_prefix _ _ (Nat.le_add_right ..)).1]
    simp only [zeroI]
    split_ifs <;> simp_all
  simp_rw [row]
  exact constA (by decide) a _

private lemma full_joint' {n m r : ℕ} (fit : max m r ≤ n) :
    average (fun h : History 1 n ↦ if branches (n + 1 - m) h = 0 ∧ edges (n + 1 - r) h =
        0 then (1 : ℝ) else 0) = joint (n + 1 - max m r) (max m r - r) r := by
  let M := max m r
  have eq (h : History 1 n) : (branches (n + 1 - m) h = 0 ∧ edges (n + 1 - r) h = 0) ↔
      (branches (n + 1 - M) h = 0 ∧ edges (n + 1 - r) h = 0) := by
    rcases le_total r m with l | l
    · simp [M, max_eq_left l]
    · rw [show M = r from max_eq_right l]
      by_cases v : edges (n + 1 - r) h = 0
      · have z : (parents h).filter (n + 1 - r ≤ ·)=[] := List.length_eq_zero_iff.mp v
        have no (b : ℕ) (le : n + 1 - r ≤ b) : branches b h = 0 := by
          have e : (parents h).filter (b ≤ ·)=[] := by
            apply List.filter_eq_nil_iff.mpr
            intro i hi
            have ho := List.filter_eq_nil_iff.mp z i hi
            simp at ho ⊢
            omega
          simp [branches, e]
        simp [no _ (by omega : n + 1 - r ≤ n + 1 - m), no _ le_rfl, v]
      · simp [v]
  simp_rw [eq]
  generalize ha : n - M = a
  generalize hc : M - r = c
  have hn : n = a + (c + r) := by
    dsimp [M] at *
    omega
  have h1 : n + 1 - M = 1 + a := by
    omega
  have h2 : n + 1 - r = 1 + a + c := by
    dsimp [M] at *
    omega
  change _ = joint (n + 1 - M) c r
  rw [h1, h2, hn]
  exact full_joint ..

private lemma lg : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop := tendsto_add_atTop_nat 1

private lemma fit_eventually {m : ℕ → ℕ} (l : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n +
    1 : ℕ)) atTop (𝓝 0)) : ∀ᶠ n in atTop, m n ≤ n := by
  filter_upwards [(tendsto_order.mp l).2 1 zero_lt_one] with n hn
  rw [div_lt_one (by positivity)] at hn
  exact Nat.le_of_lt_succ (Nat.cast_lt.mp hn)

private lemma root_scale {m : ℕ → ℕ} {s : ℝ} (h : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n +
    1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 s)) : Tendsto (fun n : ℕ ↦ (m n : ℝ) / root (n +
    1) ^ 4) atTop (𝓝 s) := by
  simpa only [root4]

private lemma short_scale {r : ℕ → ℕ} {t : ℝ} (h : Tendsto (fun n : ℕ ↦ (r n : ℝ) / Real.sqrt (n +
    1 : ℕ)) atTop (𝓝 t)) : Tendsto (fun n : ℕ ↦ (r n : ℝ) / root (n + 1) ^ 3) atTop (𝓝 t) := by
  simpa only [root3]

/-- **Marked no-branch probability on a full recursive tree.** On $n+1$ vertices take a
suffix of length $m \le n$, so $N=n+1-m$ older labels remain. For $0 \le j \le m$, the
probability of no branching parent in this suffix and exactly $j$ edges with a parent
in this suffix is
$S(m,m-j)N^{m-j}/N^{\overline m}$, using second-kind Stirling numbers.

Source: derived here by exposing the terminal block after the older tree. -/
public theorem marked_probability {n m j : ℕ} (fit : m ≤ n) (hj : j ≤ m) :
    average (fun h : History 1 n ↦
      if branches (n + 1 - m) h = 0 ∧ edges (n + 1 - m) h = j then (1 : ℝ) else 0) =
      (Nat.stirlingSecond m (m - j) * (n + 1 - m) ^ (m - j) : ℕ) /
        ((n + 1 - m).ascFactorial m : ℝ) := by
  exact (full_restrict' fit (fun b e ↦ if b = 0 ∧ e = j then 1 else 0)).trans (marked_no_branch hj)

/-- **Poisson generating function for late branching vertices.** On $N=n+1$ labels, if
$m/N^{2/3}\to s$, let $B$ count distinct parents in the last $m$ labels with at least two
children. For each fixed $0 \le z \le 1$, the generating function $\mathbb E[z^B]$ tends
to $\exp((z-1)s^3/6)$, the generating function of a Poisson variable of mean $s^3/6$.
In particular at $z=0$ this is the limiting no-branch probability.

Source: derived here from the one-step branching probability and its accumulated error. -/
public theorem branch_pgf {m : ℕ → ℕ} {s z : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 s))
    (hz : 0 ≤ z) (h1 : z ≤ 1) :
    Tendsto (fun n ↦ average (fun h : History 1 n ↦ z ^ branches (n + 1 - m n) h))
      atTop (𝓝 (Real.exp ((z - 1) * s ^ 3 / 6))) := by
  have win := root_scale hm
  have fit := fit_eventually (small_frac lg win)
  let old := fun n ↦ n + 1 - m n
  have rat : Tendsto (fun n ↦ (old n : ℝ) / (n + 1 : ℕ)) atTop (𝓝 1) := by
    have g := (tendsto_const_nhds (x := (1 : ℝ))).sub (small_frac lg win)
    rw [sub_zero] at g
    apply g.congr'
    filter_upwards [fit] with n hn
    dsimp [old]
    rw [Nat.cast_sub (by omega : m n ≤ n + 1)]
    field_simp
  apply (G_lim (older_large lg rat) (transfer 4 lg rat win) hz h1).congr'
  filter_upwards [fit] with n hn
  exact (full_restrict' hn (fun b _ ↦ z ^ b)).symm

/-- **Weibull survival of the youngest branching-parent gap.** When $m/(n+1)^{2/3}$
tends to $s$, the probability of finding no label with at least two children among the last
$m$ vertices tends to $e^{-s^3/6}$. A tree with no branching label satisfies this event.

Source: the zero argument of the branching-count generating function derived here. -/
public theorem branch_void {m : ℕ → ℕ} {s : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 s)) :
    Tendsto (fun n ↦ average (fun h : History 1 n ↦
      if branches (n + 1 - m n) h = 0 then (1 : ℝ) else 0)) atTop (𝓝 (Real.exp (-s ^ 3 / 6))) := by
  simpa only [pow_zeroI, zeroI, zero_sub, neg_one_mul] using
    branch_pgf hm (z := (0 : ℝ)) le_rfl zero_le_one

/-- **Rayleigh survival of the youngest-parent gap.** If the terminal length divided by
$\sqrt{n+1}$ tends to $t$, the probability that no label there has a child tends to
$e^{-t^2/2}$. This tests parents of edges, not just the degree of the newest vertex.

Source: derived here by multiplying the independent chances of choosing older parents. -/
public theorem parent_void {r : ℕ → ℕ} {t : ℝ}
    (hr : Tendsto (fun n : ℕ ↦ (r n : ℝ) / Real.sqrt (n + 1 : ℕ)) atTop (𝓝 t)) :
    Tendsto (fun n ↦ average (fun h : History 1 n ↦
      if edges (n + 1 - r n) h = 0 then (1 : ℝ) else 0)) atTop (𝓝 (Real.exp (-t ^ 2 / 2))) := by
  have win := short_scale hr
  have fit := fit_eventually (short_frac lg win)
  let old := fun n ↦ n + 1 - r n
  let T := fun n ↦ old n + r n
  have same : T =ᶠ[atTop] (fun n ↦ n + 1) := by
    filter_upwards [fit] with n hn
    dsimp [T, old]
    omega
  have W : Tendsto (fun n ↦ (r n : ℝ) / root (T n) ^ 3) atTop (𝓝 t) :=
      win.congr' (same.mono (fun n e ↦ by dsimp only; rw [e]))
  apply (void_lim (fun _ ↦ rfl) (lg.congr' same.symm) W (N := old)).congr'
  filter_upwards [fit] with n hn
  exact (full_restrict' hn (fun _ e ↦ zeroI e)).symm

/-- **Independent limits for the two youngest-parent gaps.** Assume the scaled branching-parent
window $m/(n+1)^{2/3}$ tends to $s$ and the scaled ordinary-parent window
$r/\sqrt{n+1}$ tends to $t$. Both limits may be zero. The probability that both windows
are void tends to $e^{-s^3/6-t^2/2}$. A branchless tree satisfies the branching-window
condition, but must still satisfy the ordinary-parent condition.
No convention for the maximum of an empty set is required.

Source: derived here by exposing the shorter terminal window separately. -/
public theorem joint_void {m r : ℕ → ℕ} {s t : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 s))
    (hr : Tendsto (fun n : ℕ ↦ (r n : ℝ) / Real.sqrt (n + 1 : ℕ)) atTop (𝓝 t)) :
    Tendsto (fun n ↦ average (fun h : History 1 n ↦
      if branches (n + 1 - m n) h = 0 ∧ edges (n + 1 - r n) h = 0 then (1 : ℝ) else 0))
      atTop (𝓝 (Real.exp (-(s ^ 3 / 6) - t ^ 2 / 2))) := by
  have a := root_scale hm
  have b := short_scale hr
  let M := fun n ↦ max (m n) (r n)
  let N := fun n ↦ n + 1 - M n
  let c := fun n ↦ M n - r n
  have rs := b.mul (tendsto_inv_atTop_zero.comp (root_inf lg))
  rw [mul_zero] at rs
  have rs' : Tendsto (fun n ↦ (r n : ℝ) / root (n + 1) ^ 4) atTop (𝓝 0) := by
    apply rs.congr
    intro n
    have pos : 0 < root (n + 1) := by
      unfold root
      positivity
    dsimp only [Function.comp_apply]
    field_simp
  have sp := ge_of_tendsto' a (fun n ↦ (show 0 ≤ (m n : ℝ) / root (n +
      1) ^ 4 by unfold root; positivity))
  have w := a.max rs'
  rw [max_eq_left sp] at w
  have W : Tendsto (fun n ↦ (M n : ℝ) / root (n + 1) ^ 4) atTop (𝓝 s) := by
    apply w.congr
    intro n
    dsimp [M]
    rw [Nat.cast_max]
    have d : 0 ≤ root (n + 1) ^ 4 := by
      positivity
    rcases le_total (m n : ℝ) (r n) with l | l
    · rw [max_eq_right l, max_eq_right (div_le_div_of_nonneg_right l d)]
    · rw [max_eq_left l, max_eq_left (div_le_div_of_nonneg_right l d)]
  have fit := fit_eventually (small_frac lg W)
  let T := fun n ↦ N n + (c n + r n)
  have cut (n) : c n + r n = M n := Nat.sub_add_cancel (le_max_right ..)
  have same : T =ᶠ[atTop] (fun n ↦ n + 1) := by
    filter_upwards [fit] with n hn
    dsimp [T, N]
    rw [cut]
    omega
  have wm : Tendsto (fun n ↦ ((c n + r n : ℕ) : ℝ) / root (T n) ^ 4) atTop (𝓝 s) :=
      W.congr' (same.mono (fun n e ↦ by dsimp only; rw [e, cut]))
  have wr : Tendsto (fun n ↦ (r n : ℝ) / root (T n) ^ 3) atTop (𝓝 t) :=
      b.congr' (same.mono (fun n e ↦ by dsimp only; rw [e]))
  apply (joint_limit (fun _ ↦ rfl) (lg.congr' same.symm) wm wr (N := N)).congr'
  filter_upwards [fit] with n hn
  exact (full_joint' hn).symm

end
end MathlibExt.Probability.RecursiveTreeYoungestBranch
