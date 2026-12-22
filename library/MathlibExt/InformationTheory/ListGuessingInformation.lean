/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# Optimal list guessing with side information

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1)–(3), p. 206. The problem asks about optimal guessing with one guess, average
min-entropy in bits, and tail and support bounds. The general list game, its adaptive optimum and
equality under stochastic processing are proved here.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.ListGuessingInformation

open Finset Real

variable {X Y Z S : Type*}

private lemma candidates [Fintype Y] (limit : ℕ) :
    ((univ : Finset Y).powersetCard (min limit (Fintype.card Y))).Nonempty := by
  rw [powersetCard_nonempty]; simp

/-- **A best list for one observation.** Choose a subset of exactly the budgeted size (or the
whole alphabet if smaller) maximizing the sum of its entries in this row. Ties may be broken
arbitrarily. At zero budget the chosen list is empty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.7(1), p. 206, asks about optimal single-symbol guessing. The choice among fixed-size
subsets is made here for the list extension. -/
noncomputable def best [Fintype Y] (limit : ℕ) (r : Y → ℝ) : Finset Y :=
  (exists_max_image ((univ : Finset Y).powersetCard (min limit (Fintype.card Y)))
    (fun L ↦ ∑ y ∈ L, r y) (by rw [powersetCard_nonempty]; simp)).choose

private lemma best_spec [Fintype Y] (k : ℕ) (r : Y → ℝ) :
    best k r ∈ univ.powersetCard (min k (Fintype.card Y)) ∧
    ∀ L ∈ univ.powersetCard (min k (Fintype.card Y)), (∑ y ∈ L, r y) ≤ ∑ y ∈ best k r, r y :=
  (exists_max_image _ (fun L ↦ ∑ y ∈ L, r y) (candidates (Y := Y) k)).choose_spec

private lemma size_best [Fintype Y] (k : ℕ) (r : Y → ℝ) :
    (best k r).card = min k (Fintype.card Y) := (mem_powersetCard.mp (best_spec k r).1).2

private lemma dominates [Fintype Y] {r : Y → ℝ} (hr : ∀ y, 0 ≤ r y) {k : ℕ}
    (L : Finset Y) (hl : L.card ≤ k) : ∑ y ∈ L, r y ≤ ∑ y ∈ best k r, r y := by
  classical
  obtain ⟨T,hLT,hTu,ht⟩ := exists_subsuperset_card_eq (subset_univ L) (le_min hl (card_le_univ L))
    (by simp : min k (Fintype.card Y) ≤ (univ : Finset Y).card)
  exact (sum_le_sum_of_subset_of_nonneg hLT (fun y _ _ ↦ hr y)).trans
    ((best_spec k r).2 T (mem_powersetCard.mpr ⟨hTu,ht⟩))

/-- **The maximizing list contains the largest entries.** No unselected entry can be larger
than a selected one, including in the presence of ties. This rank property and the exact
cardinality identify the row score as the sum of the top entries rather than a relaxation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.7(1), p. 206, asks for the one-guess identity. The exchange argument for a list of
arbitrary size is given here. -/
theorem ranked [Fintype Y] (r : Y → ℝ) (limit : ℕ) :
    (best limit r).card = min limit (Fintype.card Y) ∧
      ∀ y ∈ best limit r, ∀ z ∉ best limit r, r z ≤ r y := by
  classical
  refine ⟨size_best .., ?_⟩; intro y hy z hz
  let L := best limit r
  have hn : z ∉ L.erase y := fun h ↦ hz (mem_of_mem_erase h)
  have hcount : (insert z (L.erase y)).card = min limit (Fintype.card Y) := by
    rw [card_insert_of_notMem hn, card_erase_of_mem hy, ← size_best limit r]
    have := card_pos.mpr ⟨y, hy⟩; omega
  have h := (best_spec limit r).2 _ (mem_powersetCard.mpr ⟨subset_univ _,hcount⟩)
  rw [sum_insert hn] at h; linarith [sum_erase_add L r hy]

/-- **Success mass with a list budget.** Sum the top entries separately in every joint row.
For a normalized table this is a success probability, with the displayed best-list rule itself
attaining the sum. No division by a zero-probability observation is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.7(1), p. 206, asks for the maximum over deterministic single predictions. This is the
finite-list analogue in joint-mass form. -/
noncomputable def value [Fintype X] [Fintype Y] (k : ℕ) (v : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y ∈ best k (v x), v x y

/-- **Sequential equality guesses.** A strategy may stop, or query one symbol and choose a
continuation from the true or false reply. Success means that at least one query hits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.7(1), p. 206, asks about one deterministic guess. This finite tree describes the more
general equality-query model analyzed here. -/
inductive Queries (Y : Type*) where
  | stop
  | ask (symbol : Y) (next : Bool → Queries Y)

/-- **Number of guesses on the longest path.** Both reply branches count for this worst-case
budget; a stopped strategy costs zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.7(1), p. 206, fixes one prediction; this tree budget is local. -/
def Queries.depth : Queries Y → ℕ
  | .stop => 0
  | .ask _ next => max (next false).depth (next true).depth + 1

/-- **A hit anywhere along the actual replies.** A query is answered by equality to the hidden
symbol, and its reply selects the next subtree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.7(1), p. 206, uses the event of a correct prediction. This recursive success predicate
is defined here. -/
def Queries.hits [DecidableEq Y] : Queries Y → Y → Bool
  | .stop, _ => false
  | .ask symbol next, y => decide (symbol = y) || (next (decide (symbol = y))).hits y

private def misses [DecidableEq Y] : Queries Y → Finset Y
  | .stop => ∅
  | .ask symbol next => insert symbol (misses (next false))

private lemma miss_spec [DecidableEq Y] (t : Queries Y) : (misses t).card ≤ t.depth ∧
    ∀ y, t.hits y = true ↔ y ∈ misses t := by
  induction t with
  | stop => simp [misses, Queries.hits, Queries.depth]
  | ask a next ih =>
    refine ⟨(card_insert_le ..).trans (Nat.add_le_add_right
      ((ih false).1.trans (le_max_left _ _)) 1), ?_⟩
    intro y; by_cases h : a = y <;> simp [Queries.hits, misses, h, (ih false).2, eq_comm]

private def sequence : List Y → Queries Y
  | [] => .stop
  | a :: l => .ask a fun _ ↦ sequence l

private lemma seq_spec [DecidableEq Y] (l : List Y) : (sequence l).depth = l.length ∧
    misses (sequence l) = l.toFinset := by
  induction l with
  | nil => simp [sequence, misses, Queries.depth]
  | cons a l ih => simp [sequence, misses, Queries.depth, ih.1, ih.2]

/-- **Randomized adaptive guesses achieve exactly the top-list bound.**
For finite observation, seed and symbol sets, each observed row selects a private random seed
from its own normalized law, independent of the hidden symbol given that row. Any family of
seed-indexed trees of depth at most the budget succeeds with mass at most the top-list sum. A
single deterministic tree per row attains equality.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.7(1), p. 206, asks about deterministic single guesses. The sharp extension to private
randomization and adaptive equality queries is proved here. -/
theorem adaptive [Fintype X] [Fintype S] [Fintype Y] [DecidableEq Y] (k : ℕ) (v : X → Y → ℝ)
    (hv : ∀ x y, 0 ≤ v x y) (coin : X → S → ℝ) (hn : ∀ x s, 0 ≤ coin x s)
    (hs : ∀ x, ∑ s, coin x s = 1) :
    (∀ t : X → S → Queries Y, (∀ x s, (t x s).depth ≤ k) →
      (∑ x, ∑ s, coin x s * ∑ y ∈ univ.filter ((t x s).hits ·), v x y) ≤ value k v) ∧
    ∃ t : X → Queries Y, (∀ x, (t x).depth ≤ k) ∧
      (∑ x, ∑ y ∈ univ.filter ((t x).hits ·), v x y) = value k v := by
  classical
  have hit (t : Queries Y) : univ.filter (t.hits ·) = misses t := by ext y; simp [(miss_spec t).2]
  constructor
  · intro t ht; apply sum_le_sum; intro x _; simp_rw [hit]
    calc
      _ ≤ ∑ s, coin x s * ∑ y ∈ best k (v x), v x y := sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (dominates (hv x) _ ((miss_spec _).1.trans (ht x s))) (hn x s)
      _ = _ := by rw [← sum_mul, hs x, one_mul]
  · refine ⟨fun x ↦ sequence (best k (v x)).toList, fun x ↦ ?_, ?_⟩
    · rw [(seq_spec _).1, length_toList, size_best]; exact min_le_left ..
    · simp only [hit, (seq_spec _).2, toList_toFinset, value]

/-- **Garble the observed row.** For a real table $v$ on $X\times Y$ and a real kernel $g$ on
$X\times Z$, the garbled table on $Z\times Y$ has entry $\sum_x g(x,z)\,v(x,y)$, a mix of the
parent rows. For a nonnegative kernel whose rows sum to one, this is the joint table obtained by
passing the observation through that channel independently of the hidden symbol.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.7(3), p. 206, asks about forgetting side information. This definition allows arbitrary
finite stochastic processing of it. -/
noncomputable def garble [Fintype X] (v : X → Y → ℝ) (kernel : X → Z → ℝ) (z : Z) (y : Y) :=
  ∑ x, kernel x z * v x y

private lemma gap [Fintype X] [Fintype Y] [Fintype Z] (v : X → Y → ℝ) (k : ℕ)
    (g : X → Z → ℝ) (hg : ∀ x, ∑ z, g x z = 1) (L : Z → Finset Y) :
    value k v - (∑ z, ∑ y ∈ L z, garble v g z y) =
      ∑ z, ∑ x, g x z * ((∑ y ∈ best k (v x), v x y) - ∑ y ∈ L z, v x y) := by
  have ha z : (∑ y ∈ L z, garble v g z y) = ∑ x, g x z * ∑ y ∈ L z, v x y := by
    simp only [garble, mul_sum]; rw [sum_comm]
  simp_rw [ha, mul_sub, sum_sub_distrib]; congr 1
  rw [sum_comm]; simp only [← sum_mul, hg, one_mul, value]

/-- **Garbling and the exact equality criterion.**
For finite input, output and symbol sets, stochastic processing cannot improve list guessing.
Equality holds exactly when each output observation admits a single legal list that is optimal in
every contributing parent row. A zero kernel weight imposes no restriction; a zero-mass parent
row ties on all lists. Different output observations may use different lists.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.7(3), p. 206, asks for the one-guess entropy comparison when information is forgotten.
Stochastic list processing and its equality case are proved here. -/
theorem processing [Fintype X] [Fintype Y] [Fintype Z] (v : X → Y → ℝ) (k : ℕ)
    (hv : ∀ x y, 0 ≤ v x y) (g : X → Z → ℝ) (hn : ∀ x z, 0 ≤ g x z) (hs : ∀ x, ∑ z, g x z = 1) :
    value k (garble v g) ≤ value k v ∧ (value k (garble v g) = value k v ↔
      ∀ z, ∃ L : Finset Y, L.card ≤ k ∧ ∀ x, 0 < g x z →
        (∑ y ∈ L, v x y) = ∑ y ∈ best k (v x), v x y) := by
  let b z := best k (garble v g z)
  have hb z : (b z).card ≤ k := (size_best ..).le.trans (min_le_left ..)
  let loss z x := g x z * ((∑ y ∈ best k (v x), v x y) - ∑ y ∈ b z, v x y)
  have hpos z x : 0 ≤ loss z x := mul_nonneg (hn x z) (sub_nonneg.mpr (dominates (hv x) _ (hb z)))
  have he : value k v - value k (garble v g) = ∑ z, ∑ x, loss z x := gap v k g hs b
  have hle : value k (garble v g) ≤ value k v := sub_nonneg.mp (he ▸
    sum_nonneg fun z _ ↦ sum_nonneg fun x _ ↦ hpos z x)
  refine ⟨hle, ?_, ?_⟩
  · intro eqv z; refine ⟨b z, hb z, ?_⟩; intro x hx
    have hzero : ∑ z, ∑ x, loss z x = 0 := by linarith
    have hxle : loss z x ≤ ∑ i, loss z i := single_le_sum (fun i _ ↦ hpos z i) (mem_univ x)
    have hzle : (∑ i, loss z i) ≤ ∑ j, ∑ i, loss j i := single_le_sum
      (fun j _ ↦ sum_nonneg fun i _ ↦ hpos j i) (mem_univ z)
    have hz := (hxle.trans (hzle.trans_eq hzero)).antisymm (hpos z x)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hx.ne')).symm
  · intro h; choose L hl hc using h
    have hterm z x : g x z * ((∑ y ∈ best k (v x), v x y) - ∑ y ∈ L z, v x y) = 0 := by
      rcases (hn x z).eq_or_lt with hz | hz
      · rw [← hz, zero_mul]
      · rw [hc z x hz, sub_self, mul_zero]
    have ht := gap v k g hs L
    simp only [hterm, sum_const_zero, sub_eq_zero] at ht
    refine hle.antisymm (ht ▸ sum_le_sum fun z _ ↦ dominates ?_ _ (hl z))
    exact fun y ↦ sum_nonneg fun x _ ↦ mul_nonneg (hn x z) (hv x y)

private lemma single_best [Fintype Y] [Nonempty Y] (r : Y → ℝ) :
    ∃ a : Y, best 1 r = {a} := by
  apply card_eq_one.mp; rw [size_best, min_eq_left Fintype.card_pos]

/-- **Average min-entropy from conditional peaks.** For a finite real table $v$, let
$m_x=\sum_y v(x,y)$ be the mass of row $x$. Weight the largest entry of the row $v(x,\cdot)/m_x$
by $m_x$, sum over rows, and take minus the binary logarithm of the sum. Division by zero is read
as zero, so a null row contributes zero. For a nonnegative table of total mass one, this is the
average min-entropy $H_\infty(Y\mid X)$ of the source; for a general table it is minus the binary
logarithm of the mass-weighted row peaks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.7, p. 206, defines average conditional min-entropy using the expectation of the largest
conditional atom. Here this is written for finite joint tables. -/
noncomputable def average [Fintype X] [Fintype Y] (v : X → Y → ℝ) : ℝ :=
  -logb 2 (∑ x, (∑ y, v x y) * ∑ y ∈ best 1 (fun a ↦ v x a / ∑ b, v x b), v x y / ∑ b, v x b)

private lemma peak_mass [Fintype Y] (r : Y → ℝ) (hr : ∀ y, 0 ≤ r y) :
    let m := ∑ y, r y
    m * (∑ y ∈ best 1 (fun a ↦ r a / m), r y / m) = ∑ y ∈ best 1 r, r y := by
  dsimp only; let m := ∑ y, r y
  have hm : 0 ≤ m := sum_nonneg fun y _ ↦ hr y
  rcases hm.eq_or_lt with hz | hz
  · have he y : r y = 0 :=
      ((single_le_sum (fun i _ ↦ hr i) (mem_univ y)).trans_eq hz.symm).antisymm (hr y)
    simp [he]
  · let q y := r y / m
    have liftScore (L : Finset Y) : m * (∑ y ∈ L, q y) = ∑ y ∈ L, r y := by
      rw [mul_sum]; apply sum_congr rfl; intro y _; dsimp [q]; field_simp
    change m * (∑ y ∈ best 1 q, q y) = _
    apply le_antisymm
    · rw [liftScore]; exact dominates hr _ ((size_best ..).le.trans (min_le_left ..))
    · rw [← liftScore]; apply mul_le_mul_of_nonneg_left _ hm
      exact dominates (fun y ↦ div_nonneg (hr y) hm) _ ((size_best ..).le.trans (min_le_left ..))

/-- **One-guess entropy identity with attainment.**
For finite observation and symbol sets, the symbol set nonempty, the logarithm of the reciprocal
of optimal guessing success equals average min-entropy. One predictor attains that success and
none does better. The probability interpretation is for joint mass one; the mass identities also
hold before normalization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.7(1), p. 206, asks for this identity for deterministic single-symbol predictions. Here
a maximizing predictor is supplied including on null rows. -/
theorem guessing_identity [Fintype X] [Fintype Y] [Nonempty Y] (v : X → Y → ℝ)
    (hv : ∀ x y, 0 ≤ v x y) : average v = logb 2 (1 / value 1 v) ∧
      ∃ predict : X → Y, (∑ x, v x (predict x)) = value 1 v ∧
        ∀ other : X → Y, (∑ x, v x (other x)) ≤ value 1 v := by
  classical
  choose a ha using fun x ↦ single_best (v x)
  constructor
  · simp only [average, peak_mass _ (hv _), value, one_div, logb_inv]
  · refine ⟨a, ?_, fun other ↦ sum_le_sum fun x _ ↦ ?_⟩
    · simp [value, ha]
    · simpa using dominates (hv x) {other x} (k := 1) (by simp)

/-- **Tail and support bounds for guessing.**
For a finite nonnegative joint table, if total list success is at most $a$, the mass of
observations on which conditional list success exceeds $a/e$ is at most $e$ for $a,e>0$. If each
joint atom is at most $b\ge0$, success is at most $|\mathrm{Supp}(X)|\,k\,b$ for the list
budget $k$. For one guess and a table of total mass one, $a=2^{-t}$ gives the tail threshold
$2^{-(t-\log_2(1/e))}$, and the support factor costs at most $\log_2|\mathrm{Supp}(X)|$ bits
relative to joint min-entropy. Neither estimate charges null rows. The tail event is written
in joint masses to avoid conditioning on such rows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.7(2)–(3), p. 206, asks for a typical-row entropy bound and a support-loss inequality
for one guess. The atom forms for an arbitrary list budget are proved here. -/
theorem tail_support [Fintype X] [Fintype Y] (v : X → Y → ℝ) (k : ℕ) (hv : ∀ x y, 0 ≤ v x y)
    {a e b : ℝ} (ha : 0 < a) (he : 0 < e) (hs : value k v ≤ a) (hb : ∀ x y, v x y ≤ b)
    (hb0 : 0 ≤ b) :
    let mass x := ∑ y, v x y
    let bad := univ.filter (fun x ↦ mass x * (a / e) < ∑ y ∈ best k (v x), v x y)
    (∑ x ∈ bad, mass x) ≤ e ∧ value k v ≤ (#{x | 0 < mass x} : ℝ) * (k * b) := by
  classical
  intro mass bad; constructor
  · have ht : (∑ x ∈ bad, mass x) * (a / e) ≤ value k v := by
      rw [sum_mul]; refine (sum_le_sum fun x hx ↦ (mem_filter.mp hx).2.le).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ sum_nonneg fun y _ ↦ hv x y
    apply (le_div_iff₀ (div_pos ha he)).mpr at ht
    calc
      _ ≤ _ := ht
      _ ≤ a / (a / e) := div_le_div_of_nonneg_right hs (div_pos ha he).le
      _ = e := by field_simp
  · let supp := univ.filter fun x ↦ 0 < mass x
    calc
      value k v = ∑ x ∈ supp, ∑ y ∈ best k (v x), v x y := by
        symm; apply sum_subset (subset_univ _); intro x _ hx
        have hm : mass x ≤ 0 := le_of_not_gt fun h ↦ hx (mem_filter.mpr ⟨mem_univ _,h⟩)
        apply le_antisymm _ (sum_nonneg fun y _ ↦ hv x y)
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ ↦ hv x y)).trans hm
      _ ≤ ∑ _x ∈ supp, (k * b) := sum_le_sum fun x _ ↦ by
        calc
          _ ≤ ∑ _y ∈ best k (v x), b := sum_le_sum fun y _ ↦ hb x y
          _ ≤ _ := by
            simp only [sum_const, nsmul_eq_mul, size_best]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left ..)) hb0
      _ = _ := by simp [supp]

end MathlibExt.InformationTheory.ListGuessingInformation
