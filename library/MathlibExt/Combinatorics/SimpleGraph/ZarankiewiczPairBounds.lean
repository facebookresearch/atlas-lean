/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Zarankiewicz
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pair-count bounds for the Zarankiewicz problem

Double-count the pairs in the column neighborhoods. The secant of the integer function
$d\mapsto\binom d2$ between $k$ and $k+1$ gives Roman's bound. Equality requires both
full pair coverage and column sizes on that secant. Repeated pair columns and singleton
columns give an explicit extremal graph in Čulík's unbalanced range.
-/

namespace SimpleGraph

open Finset

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P]

private abbrev coverage (B : L → Finset P) (s : Finset P) := #{j | s ⊆ B j}

private lemma pair_count (B : L → Finset P) :
    (∑ j, (B j).card.choose 2) = ∑ s ∈ (univ : Finset P).powersetCard 2, coverage B s := by
  let pairs := (univ : Finset P).powersetCard 2
  have row (j) : (B j).card.choose 2 = ∑ s ∈ pairs, if s ⊆ B j then 1 else 0 := by
    rw [sum_boole, ← card_powersetCard]; congr 1; ext s; simp [pairs, and_comm]
  simp_rw [row]; rw [sum_comm]; simp [pairs, sum_boole]

-- The difference between the binomial coefficient and its secant is nonnegative on
-- integers, and vanishes at precisely two consecutive arguments.
private lemma twice_choose (d : ℕ) : 2 * d.choose 2 + d = d * d := by
  rw [Nat.choose_two_right]; have := (Nat.even_mul_pred_self d).two_dvd
  rw [Nat.mul_div_cancel' this]; cases d <;> simp; ring

private lemma secant (k d : ℕ) : 2 * k * d ≤ 2 * d.choose 2 + k * (k + 1) := by
  have ident : (2 : ℤ) * (d.choose 2 : ℤ) + d = (d : ℤ) * d := by exact_mod_cast twice_choose d
  have sign : 0 ≤ ((d : ℤ) - k) * ((d : ℤ) - (k + 1)) := by
    rcases le_or_gt d k with h | h
    · apply mul_nonneg_of_nonpos_of_nonpos <;> omega
    · apply mul_nonneg <;> omega
  exact_mod_cast (show (2 : ℤ) * k * d ≤ 2 * (d.choose 2 : ℤ) + k * (k + 1) by
    nlinarith only [ident, sign])

private lemma secant_eq (k d : ℕ) :
    2 * k * d = 2 * d.choose 2 + k * (k + 1) ↔ d = k ∨ d = k + 1 := by
  have h := twice_choose d
  constructor
  · intro eq
    have z : ((d : ℤ) - k) * ((d : ℤ) - (k + 1)) = 0 := by
      have l : (2 : ℤ) * k * d = 2 * (d.choose 2 : ℤ) + k * (k + 1) := by exact_mod_cast eq
      have r : (2 : ℤ) * (d.choose 2 : ℤ) + d = (d : ℤ) * d := by exact_mod_cast h
      nlinarith only [l, r]
    rcases mul_eq_zero.mp z with z | z <;> omega
  · rintro (rfl | rfl) <;> nlinarith

private lemma roman_steps (B : L → Finset P) (k t : ℕ)
    (bound : ∀ s : Finset P, s.card = 2 → coverage B s ≤ t) :
    2 * k * (∑ j, (B j).card) ≤ 2 * (∑ j, (B j).card.choose 2) + Fintype.card L * (k * (k + 1)) ∧
    (∑ j, (B j).card.choose 2) ≤ t * (Fintype.card P).choose 2 := by
  constructor
  · simpa only [mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] using
      (sum_le_sum (s := univ) (fun j _ => secant k (B j).card))
  · rw [pair_count]; simpa [Nat.mul_comm t] using
      (sum_le_sum (s := (univ : Finset P).powersetCard 2)
        (fun s hs => bound s (mem_powersetCard.mp hs).2))

/-- **Roman's pair bound and its equality conditions.** In a zero–one incidence matrix
on $m$ rows and $n$ columns, suppose each pair of rows occurs together in at most $t$ columns.
If $e$ is the number of ones, then for each natural $k$,
$2ke\le 2t\binom m2+nk(k+1)$. Equality holds exactly when each row pair occurs $t$ times
and every column has size $k$ or $k+1$.

Source: G. Chen, D. Horsley and A. Mammoliti, *Exact values for some unbalanced Zarankiewicz
numbers*, [§1, pp. 1–2](https://arxiv.org/pdf/2202.05507v2#page=2), for Roman's bound
$A_t^k$ with positive parameters, [§2, p. 5](https://arxiv.org/pdf/2202.05507v2#page=5), for
its translation into pair coverage, and
[§2, Lemma 2.5 and its proof, p. 7](https://arxiv.org/pdf/2202.05507v2#page=7), for the bound
with its equality conditions: columns of sizes $k$ and $k+1$ only, and equality in the total
pair count. Restating that equality as exact coverage of every row pair, and the cases $k=0$
or $t=0$, are derived here. -/
public theorem roman_pair_bound (B : L → Finset P) {t k : ℕ}
    (cap : ∀ s : Finset P, s.card = 2 → #{j | s ⊆ B j} ≤ t) :
    let E := ∑ j, (B j).card
    let U := 2 * t * (Fintype.card P).choose 2 + Fintype.card L * k * (k + 1)
    2 * k * E ≤ U ∧ (2 * k * E = U ↔ (∀ s : Finset P, s.card = 2 → #{j | s ⊆ B j} = t) ∧
      ∀ j, (B j).card = k ∨ (B j).card = k + 1) := by
  classical
  dsimp only
  obtain ⟨l, r⟩ := roman_steps B k t cap
  let A (j : L) := 2 * k * (B j).card
  let C (j : L) := 2 * (B j).card.choose 2 + k * (k + 1)
  have each (j) : A j ≤ C j := secant ..
  have lsum : ∑ j, A j = 2 * k*∑ j, (B j).card := by simp [A, mul_sum]
  have rsum : ∑ j, C j = 2 * (∑ j, (B j).card.choose 2) + Fintype.card L * (k * (k + 1)) := by
    simp [C, mul_sum, sum_add_distrib]
  have total := pair_count B
  let S := (univ : Finset P).powersetCard 2
  have ssum : ∑ _s ∈ S, t = t * (Fintype.card P).choose 2 := by simp [S, Nat.mul_comm]
  constructor
  · nlinarith only [l, r]
  constructor
  · intro eq
    have leq : ∑ j, A j = ∑ j, C j := by rw [lsum, rsum]; nlinarith only [eq, l, r]
    have req : ∑ s ∈ S, coverage B s = ∑ _s ∈ S, t := by
      rw [ssum, ← total]; nlinarith only [eq, l, r]
    have col := (sum_eq_sum_iff_of_le (fun j _ => each j)).mp leq
    have pair := (sum_eq_sum_iff_of_le (fun s hs => cap s (mem_powersetCard.mp hs).2)).mp req
    exact ⟨fun s hs => pair s (mem_powersetCard.mpr ⟨subset_univ _, hs⟩),
      fun j => (secant_eq ..).mp (col j (mem_univ _))⟩
  · rintro ⟨pair, cols⟩
    have leq := sum_congr (s₁ := univ) rfl (fun j _ => (secant_eq ..).mpr (cols j))
    change ∑ j, A j = ∑ j, C j at leq
    have req := sum_congr (s₁ := S) rfl (fun s hs => pair s (mem_powersetCard.mp hs).2)
    rw [lsum, rsum] at leq; change ∑ s ∈ S, coverage B s = ∑ _s ∈ S, t at req
    rw [ssum, ← total] at req; nlinarith only [leq, req]

-- The ordinary graph Zarankiewicz function permits copies with either orientation of
-- the bipartition. Checking common-neighbor counts on *both* sides handles this convention.
private def inc (B : L → Finset P) : SimpleGraph (P ⊕ L) where
  Adj
    | .inl x, .inr j | .inr j, .inl x => x ∈ B j
    | _, _ => False
  symm.symm := by rintro (x | j) (y | k) <;> exact id
  loopless.irrefl := by rintro (x | j) <;> exact id

private instance (B : L → Finset P) : DecidableRel (inc B).Adj := by
  rintro (x | j) (y | k) <;> first | exact isFalse id | exact inferInstanceAs (Decidable (_ ∈ _))

omit [Fintype P] [Fintype L] [DecidableEq P] in
private lemma inc_le (B : L → Finset P) : inc B ≤ completeBipartiteGraph P L := by
  rintro (x | j) (y | k) h <;> first | exact h.elim | simp

private lemma inc_card (B : L → Finset P) : (inc B).edgeFinset.card = ∑ j, (B j).card := by
  classical
  let left := (univ : Finset P).map (Function.Embedding.inl : P ↪ P ⊕ L)
  let right := (univ : Finset L).map (Function.Embedding.inr : L ↪ P ⊕ L)
  have full := IsBipartiteWith.completeBipartiteGraph P L
  have bip : (inc B).IsBipartiteWith left right := by
    simpa [left, right] using
      (show (inc B).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) from
      ⟨full.disjoint, fun {_ _} h => full.mem_of_adj (inc_le B h)⟩)
  have deg (j) : (inc B).degree (.inr j) = (B j).card := by
    have e : (inc B).neighborFinset (.inr j) = (B j).map Function.Embedding.inl := by
      ext (x | k) <;> rw [(inc B).mem_neighborFinset] <;> simp [inc]
    rw [← card_neighborFinset_eq_degree, e, card_map]
  rw [← isBipartiteWith_sum_degrees_eq_card_edges bip.symm, show right = _ from rfl, sum_map]
  exact sum_congr rfl (fun j _ => deg j)

private lemma free_two_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) : (completeBipartiteGraph (Fin 2) (Fin (t + 1))).Free G ↔
      ∀ x y : V, x ≠ y → #{v | G.Adj x v ∧ G.Adj y v} ≤ t := by
  classical
  constructor
  · intro free x y ne; by_contra! many
    obtain ⟨s, sub, size⟩ := exists_subset_card_eq many
    apply free; apply completeBipartiteGraph_isContained_iff.mpr
    refine ⟨{x, y}, s, by simp [ne], by simpa using size, ?_⟩
    intro a ha v hv
    obtain ⟨xv, yv⟩ := (mem_filter.mp (sub hv)).2
    rcases mem_insert.mp ha with rfl | hy
    · exact xv
    · exact mem_singleton.mp hy ▸ yv
  · intro bound copy; obtain ⟨u, s, cu, cs, adj⟩ := completeBipartiteGraph_isContained_iff.mp copy
    obtain ⟨x, y, ne, rfl⟩ := card_eq_two.mp (by simpa using cu)
    have sub : s ⊆ univ.filter (fun v => G.Adj x v ∧ G.Adj y v) := fun v hv =>
      mem_filter.mpr ⟨mem_univ _, adj (by simp) hv, adj (by simp) hv⟩
    have le := (card_le_card sub).trans (bound x y ne); simp only [Fintype.card_fin] at cs; omega

private lemma left_count (B : L → Finset P) (x y : P) :
    #{v | (inc B).Adj (.inl x) v ∧ (inc B).Adj (.inl y) v} = coverage B {x, y} := by
  classical
  let T := univ.filter fun j => ({x, y} : Finset P) ⊆ B j
  have eq : (univ.filter fun v => (inc B).Adj (.inl x) v ∧ (inc B).Adj (.inl y) v) =
      T.map Function.Embedding.inr := by
    ext (a | j) <;> rw [mem_filter] <;> simp [inc, T, insert_subset_iff]
  rw [eq, card_map]

private lemma right_count (B : L → Finset P) (i j : L) :
    #{v | (inc B).Adj (.inr i) v ∧ (inc B).Adj (.inr j) v} = (B i ∩ B j).card := by
  classical
  have eq : (univ.filter fun v => (inc B).Adj (.inr i) v ∧ (inc B).Adj (.inr j) v) =
      (B i ∩ B j).map Function.Embedding.inl := by
    ext (a | k) <;> rw [mem_filter] <;> simp [inc]
  rw [eq, card_map]

omit [Fintype P] in
private lemma inc_free [Finite P] (B : L → Finset P) (t : ℕ)
    (pts : ∀ x y, x ≠ y → coverage B {x, y} ≤ t)
    (lines : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ t) :
    (completeBipartiteGraph (Fin 2) (Fin (t + 1))).Free (inc B) := by
  classical
  let := Fintype.ofFinite P
  apply (free_two_iff ..).mpr; rintro (x | i) (y | j) ne
  · rw [left_count]; exact pts _ _ (fun eq => ne (congrArg Sum.inl eq))
  · have eq : (univ.filter fun v => (inc B).Adj (.inl x) v ∧ (inc B).Adj (.inr j) v) = ∅ := by
      ext (a | k) <;> rw [mem_filter] <;> simp [inc]
    rw [eq]; exact Nat.zero_le _
  · have eq : (univ.filter fun v => (inc B).Adj (.inr i) v ∧ (inc B).Adj (.inl y) v) = ∅ := by
      ext (a | k) <;> rw [mem_filter] <;> simp [inc]
    rw [eq]; exact Nat.zero_le _
  · rw [right_count]; exact lines _ _ (fun eq => ne (congrArg Sum.inr eq))

private lemma block_rep {m n t : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n)) [DecidableRel G.Adj]
    (le : G ≤ completeBipartiteGraph _ _)
    (free : (completeBipartiteGraph (Fin 2) (Fin (t + 1))).Free G) :
    ∃ B : Fin n → Finset (Fin m), G.edgeFinset.card = ∑ j, (B j).card ∧
      ∀ s : Finset (Fin m), s.card = 2 → coverage B s ≤ t := by
  classical
  let B (j : Fin n) := univ.filter fun x : Fin m => G.Adj (.inl x) (.inr j)
  have eq : G = inc B := by
    ext (x | i) (y | j) <;> simp only [inc, B, mem_filter, mem_univ, true_and] <;>
      first | exact G.adj_comm .. | (exact iff_false_intro (fun e => by simpa using le e))
  have size : G.edgeFinset.card = ∑ j, (B j).card := by
    calc
      _ = (inc B).edgeFinset.card := by congr 1; exact SimpleGraph.edgeFinset_inj.mpr eq
      _ = _ := inc_card B
  have cap (s : Finset (Fin m)) (hs : s.card = 2) : coverage B s ≤ t := by
    obtain ⟨x, y, ne, rfl⟩ := card_eq_two.mp hs
    rw [← left_count]; apply (free_two_iff ..).mp (eq ▸ free); exact fun h => ne (Sum.inl.inj h)
  exact ⟨B, size, cap⟩

/-- **Roman's upper bounds for graph Zarankiewicz numbers.** For positive $k$, a bipartite
graph with $m$ and $n$ vertices on its two sides and no copy of $K_{2,t+1}$ has at most
$((k+1)n)/2 + (t/k)\binom m2$ edges. The bound is written without denominators.

Source: G. Chen, D. Horsley and A. Mammoliti, *Exact values for some unbalanced Zarankiewicz
numbers*, [§1, pp. 1–2](https://arxiv.org/pdf/2202.05507v2#page=2), for Roman's bound with
positive parameters and a specified orientation of the forbidden subgraph. Excluding both
orientations, as in Mathlib, implies that hypothesis. The zero cases are not stated there
and are proved here. -/
public theorem zarankiewicz_roman_pair_le (m n t k : ℕ) :
    2 * k * zarankiewicz m n 2 (t + 1) ≤ 2 * t * m.choose 2 + n * k * (k + 1) := by
  classical
  by_cases zero : k = 0; · simp [zero]
  rw [Nat.mul_comm (2 * k), ← Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)]
  apply (zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n) (Fintype.card_fin 2)
    (Fintype.card_fin (t + 1)) _).mpr
  intro G _ le free
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)]
  obtain ⟨B, size, cap⟩ := block_rep G le free
  have res := (roman_pair_bound (k := k) B cap).1
  simpa only [Fintype.card_fin, ← size, Nat.mul_comm (2 * k)] using res

/-- **Incidence certificate for a graph Zarankiewicz lower bound.** Take $n$ indexed subsets
of an $m$-point set. If each pair of distinct points occurs together at most $t$ times and
the subsets at any two distinct indices intersect in at most $t$ points, their total size
is a lower bound for $z(m,n;2,t+1)$ with either orientation of the forbidden subgraph.

Source: G. Chen, D. Horsley and A. Mammoliti, *Exact values for some unbalanced Zarankiewicz
numbers*, [§2, p. 5](https://arxiv.org/pdf/2202.05507v2#page=5), in the incidence-graph
paragraph before Definition 2.1, for the specified-side incidence formulation. The two-sided
certificate for ordinary graph containment is not stated there and is proved here. -/
public theorem sum_card_le_zarankiewicz_of_pair_cap (B : L → Finset P) (t : ℕ)
    (pts : ∀ x y : P, x ≠ y → #{j | x ∈ B j ∧ y ∈ B j} ≤ t)
    (lines : ∀ i j : L, i ≠ j → (B i ∩ B j).card ≤ t) :
    (∑ j, (B j).card) ≤ zarankiewicz (Fintype.card P) (Fintype.card L) 2 (t + 1) := by
  classical
  have no := inc_free B t
    (fun x y ne => by simpa [coverage, insert_subset_iff] using pts x y ne) lines
  by_contra! lt
  apply (lt_irrefl _ : ¬zarankiewicz (Fintype.card P) (Fintype.card L) 2 (t + 1) < _)
  exact (lt_zarankiewicz_iff (V := P) (W := L) rfl rfl
    (Fintype.card_fin 2) (Fintype.card_fin (t + 1)) _).mpr
      ⟨inc B, inferInstance, inc_le B, no, by rwa [inc_card]⟩

/-- **Čulík's unbalanced pair case.** For $m\ge1$, $t\ge1$ and $n\ge t\binom m2$,
the extremal number of edges in a bipartite graph with parts of sizes $m,n$ and no
$K_{2,t+1}$ is $n+t\binom m2$. Copies in either orientation are excluded.

Source: G. Chen, D. Horsley and A. Mammoliti, *Exact values for some unbalanced Zarankiewicz
numbers*, [§1, p. 1](https://arxiv.org/pdf/2202.05507v2#page=1), attributing the specified-side
formula to K. Čulík. The construction is checked here against the second orientation,
including the vacuous zero-column case not stated there. -/
public theorem zarankiewicz_eq_of_many_columns {m n t : ℕ} (hm : 0 < m) (ht : 0 < t)
    (many : t * m.choose 2 ≤ n) : zarankiewicz m n 2 (t + 1) = n + t * m.choose 2 := by
  classical
  apply le_antisymm
  · have h := zarankiewicz_roman_pair_le m n t 1; nlinarith only [h]
  let S := (univ : Finset (Fin m)).powersetCard 2
  -- One column per copy of a row pair; every spare column contains a single point.
  let Y := (Fin t × S) ⊕ Fin (n - t * m.choose 2)
  let B : Y → Finset (Fin m) := Sum.elim (fun j => j.2.val) (fun _ => {⟨0, hm⟩})
  have count : Fintype.card S = m.choose 2 := by simp [S]
  have sy : Fintype.card Y = n := by simp [Y, count, Nat.add_sub_of_le many]
  have size (s : S) : s.val.card = 2 := (mem_powersetCard.mp s.property).2
  have total : ∑ j, (B j).card = n + t * m.choose 2 := by
    change (∑ j : (Fin t × S) ⊕ _, (B j).card) = _
    rw [Fintype.sum_sum_type]; simp [B, size, count]; omega
  have pts (x y : Fin m) (ne : x ≠ y) : #{j | x ∈ B j ∧ y ∈ B j} ≤ t := by
    let pair : S := ⟨{x, y}, mem_powersetCard.mpr ⟨subset_univ _, card_pair ne⟩⟩
    have iff (s : S) : x ∈ s.val ∧ y ∈ s.val ↔ s = pair := by
      constructor
      · rintro ⟨hx, hy⟩; apply Subtype.ext; symm; apply eq_of_subset_of_card_le
        · exact insert_subset hx (singleton_subset_iff.mpr hy)
        · rw [size, size]
      · rintro rfl; simp [pair]
    have f : (univ.filter fun j => x ∈ B j ∧ y ∈ B j) = (univ : Finset (Fin t)).image
        (fun i => (Sum.inl (i, pair) : Y)) := by
      ext (⟨i, s⟩ | r)
      · rw [mem_filter, mem_image]; constructor
        · intro h; have eq := (iff s).mp h.2; exact ⟨i, mem_univ _, eq ▸ rfl⟩
        · rintro ⟨a, _, eq⟩; have eq' := congrArg Prod.snd (Sum.inl.inj eq)
          exact ⟨mem_univ _, (iff s).mpr eq'.symm⟩
      · simp [B]; grind
    exact f ▸ (card_image_le.trans (by simp))
  have lines (i j : Y) (ne : i ≠ j) : (B i ∩ B j).card ≤ t := by
    rcases i with ⟨u, s⟩ | i <;> rcases j with ⟨v, q⟩ | j
    · change (s.val ∩ q.val).card ≤ _
      have le := card_le_card (inter_subset_left (s₂ := q.val) (s₁ := s.val))
      by_contra! big
      have eqSize : (s.val ∩ q.val).card = 2 := by rw [size] at le; omega
      have h₁ := eq_of_subset_of_card_le (inter_subset_left (s₂ := q.val) (s₁ := s.val))
        (by rw [eqSize, size])
      have h₂ := eq_of_subset_of_card_le (inter_subset_right (s₂ := q.val) (s₁ := s.val))
        (by rw [eqSize, size])
      have same : s = q := Subtype.ext (h₁.symm.trans h₂)
      have one : t = 1 := by omega
      have uv : u = v := Fin.ext (by have := u.isLt; have := v.isLt; omega)
      exact ne (by rw [uv, same])
    · exact (card_le_card inter_subset_right).trans (by simpa [B] using (show 1 ≤ t by omega))
    · exact (card_le_card inter_subset_left).trans (by simpa [B] using (show 1 ≤ t by omega))
    · exact (card_le_card inter_subset_left).trans (by simpa [B] using (show 1 ≤ t by omega))
  have cert := sum_card_le_zarankiewicz_of_pair_cap B t pts lines
  simpa only [total, Fintype.card_fin, sy] using cert

/-- **Steiner designs at a critical Zarankiewicz parameter.** Suppose $n>0$, $k\ge2$ and
$n\binom k2=\binom m2$. Then $z(m,n;2,2)=nk$ exactly when there are $n$ indexed $k$-subsets
of an $m$-point set such that every pair of points belongs to exactly one subset.

Source: G. Chen, D. Horsley and A. Mammoliti, *Exact values for some unbalanced Zarankiewicz
numbers*, [§1, p. 2, paragraph following Corollary 1.2](https://arxiv.org/pdf/2202.05507v2#page=2),
for the criterion at integral critical parameters, which they attribute to I. Reiman,
specialized to pair multiplicity one. -/
public theorem zarankiewicz_fourCycle_eq_iff_design {m n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (critical : n * k.choose 2 = m.choose 2) : zarankiewicz m n 2 2 = n * k ↔
      ∃ B : Fin n → Finset (Fin m), (∀ j, (B j).card = k) ∧
        ∀ s : Finset (Fin m), s.card = 2 → #{j | s ⊆ B j} = 1 := by
  classical
  have arithmetic := congrArg (n * ·) (twice_choose k)
  have upper := zarankiewicz_roman_pair_le m n 1 k
  change 2 * k * zarankiewicz m n 2 2 ≤ _ at upper
  have capval : 2 * k * (n * k) = 2 * 1 * m.choose 2 + n * k * (k + 1) := by
    rw [← critical]; nlinarith only [arithmetic]
  have limit : zarankiewicz m n 2 2 ≤ n * k := by nlinarith only [upper, capval, hk]
  constructor
  · intro eq
    have pos := Nat.mul_pos hn (by omega : 0 < k)
    have lt : n * k - 1 < zarankiewicz m n 2 2 := by omega
    obtain ⟨G, _, sub, no, big⟩ := (lt_zarankiewicz_iff (Fintype.card_fin m) (Fintype.card_fin n)
      (Fintype.card_fin 2) (Fintype.card_fin 2) _).mp lt
    obtain ⟨B, cnt, cap⟩ := block_rep (t := 1) G sub no
    have h := roman_pair_bound (k := k) B cap
    simp only [Fintype.card_fin] at h
    have exactSize : ∑ j, (B j).card = n * k := by
      have lower : n * k ≤ ∑ j, (B j).card := by omega
      exact lower.antisymm' ((Nat.mul_le_mul_left_iff (by omega : 0 < 2 * k)).mp
        (h.1.trans_eq capval.symm))
    obtain ⟨pairs, cols⟩ := h.2.mp (exactSize ▸ capval)
    refine ⟨B, ?_, pairs⟩
    have sums : (∑ _j : Fin n, k) = ∑ j, (B j).card := by simp [exactSize]
    have lo (j) : k ≤ (B j).card := by rcases cols j with h | h <;> omega
    have all := (sum_eq_sum_iff_of_le (fun j _ => lo j)).mp sums
    exact fun j => (all j (mem_univ _)).symm
  · rintro ⟨B, uniform, pairs⟩; apply limit.antisymm
    have pts (x y : Fin m) (ne : x ≠ y) : #{j | x ∈ B j ∧ y ∈ B j} ≤ 1 := by
      simpa [insert_subset_iff] using (pairs {x, y} (card_pair ne)).le
    have lines (i j : Fin n) (ne : i ≠ j) : (B i ∩ B j).card ≤ 1 := by
      apply card_le_one.mpr; intro x hx y hy; by_contra xy
      have pair := card_le_one.mp (pts x y xy)
      have mem (q) (xq : x ∈ B q) (yq : y ∈ B q) :
          q ∈ univ.filter (fun j => x ∈ B j ∧ y ∈ B j) := by simp [xq, yq]
      exact ne (pair i (mem i (mem_inter.mp hx).1 (mem_inter.mp hy).1) j
        (mem j (mem_inter.mp hx).2 (mem_inter.mp hy).2))
    simpa [uniform] using sum_card_le_zarankiewicz_of_pair_cap B 1 pts lines

/-- **A divisibility obstruction at a critical pair bound.** Suppose $m,n>0$, $k\ge2$,
and $n\binom k2=\binom m2$. If $k-1$ does not divide $m-1$, then $z(m,n;2,2)<nk$.

Source: G. Chen, D. Horsley and A. Mammoliti, *Exact values for some unbalanced Zarankiewicz
numbers*, [§1, p. 2, following Corollary 1.2](https://arxiv.org/pdf/2202.05507v2#page=2),
for the critical design criterion at pair multiplicity one. The strict inequality also follows
from their Theorem 1.1 together with their remark on p. 2 that $B^k_\lambda$ improves on
$A^k_\lambda$ around such a critical value; the proof here by counting the subsets through a
point is derived here. -/
public theorem zarankiewicz_lt_of_replication_obstruction {m n k : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hk : 2 ≤ k) (crit : n * k.choose 2 = m.choose 2) (bad : ¬(k - 1) ∣ (m - 1)) :
    zarankiewicz m n 2 2 < n * k := by
  classical
  have ub := zarankiewicz_roman_pair_le m n 1 k
  have arithmetic := congrArg (n * ·) (twice_choose k)
  rw [← crit] at ub
  have le : zarankiewicz m n 2 2 ≤ n * k := by nlinarith only [ub, arithmetic, hk]
  apply le.lt_of_ne; intro eq
  obtain ⟨B, uniform, pairs⟩ := (zarankiewicz_fourCycle_eq_iff_design hn hk crit).mp eq
  let x : Fin m := ⟨0, hm⟩
  let T := (univ : Finset (Fin m)).erase x
  let F := univ.filter fun j => x ∈ B j
  have count (y) (hy : y ∈ T) : #{j | x ∈ B j ∧ y ∈ B j} = 1 := by
    simpa [insert_subset_iff] using pairs {x, y} (card_pair (mem_erase.mp hy).1.symm)
  have per (j) : (∑ y ∈ T, if x ∈ B j ∧ y ∈ B j then 1 else 0) =
      if x ∈ B j then k - 1 else 0 := by
    by_cases hx : x ∈ B j
    · simp only [hx, true_and, ite_true, sum_boole]
      have h : T.filter (· ∈ B j) = (B j).erase x := by ext; simp [T, and_comm]
      rw [h, card_erase_of_mem hx, uniform]; rfl
    · simp [hx]
  have cnt : T.card = F.card * (k - 1) := calc
    _ = ∑ y ∈ T, #{j | x ∈ B j ∧ y ∈ B j} := by
      symm; exact sum_const_nat (fun y hy => count y hy) |>.trans (Nat.mul_one _)
    _ = ∑ j, ∑ y ∈ T, if x ∈ B j ∧ y ∈ B j then 1 else 0 := by
      simp only [card_filter]; rw [sum_comm]
    _ = _ := by simp_rw [per]; rw [← sum_filter]; simp [F]
  have card : T.card = m - 1 := by simp [T, card_erase_of_mem]
  exact bad ⟨F.card, by rw [← card, cnt, Nat.mul_comm]⟩

end SimpleGraph
