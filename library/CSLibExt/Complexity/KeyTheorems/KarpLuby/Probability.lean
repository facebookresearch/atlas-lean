/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Karp-Luby: accuracy of the estimator
-/
module

public import CSLibExt.Complexity.KeyTheorems.KarpLuby.Spec
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Field.Basic

/-!
# Karp-Luby: accuracy of the estimator

For a DNF formula $\varphi = C_0 \vee \dots \vee C_{M-1}$ over the variables
$0, \dots, m - 1$ with $N$ satisfying assignments and a precision $n \ge 1$, the Karp-Luby
estimate is within $N / n$ of $N$ for at least two thirds of the random bit strings. The proof
is the classical second-moment analysis.

* *Terms.* For a consistent term $C$ with $k$ variables, the drawn assignment is a
  $2^k$-to-one map from $\{0,1\}^m$ onto the $2^{m-k}$ assignments satisfying $C$.
* *Unbiasedness.* Counting each satisfying assignment at the first term it satisfies, the
  number of hitting draws $h_i$ for $C_i$ satisfies $\sum_i 2^{m-k_i} h_i = 2^m N$, and
  $2^{m-k_i} \le N$ whenever $h_i > 0$.
* *Independence.* The estimate reads $M 2^t$ disjoint blocks of $m$ bits, which are
  independent and uniform. The centered weighted hit indicators are therefore pairwise
  uncorrelated, and the summed squared deviation of the weighted hit count $W$ from
  $2^t N$ is at most $2^{\text{bits}} \cdot M 2^t N^2 / 4$.
* *Chebyshev.* Since $2^t \ge 4 M n^2$, at most a quarter of the bit strings have
  $\lvert W / 2^t - N \rvert > N / (2n)$.
* *Rounding.* Rounding $W / 2^t$ to the nearest integer then stays within $N / n$ of $N$.

## References

* R. M. Karp and M. Luby, *Monte-Carlo algorithms for enumeration and reliability problems*,
  FOCS 1983, 56-64.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.KarpLuby

open Finset

/-! ## Terms and their satisfying assignments -/

/-- The assignment of booleans to the natural numbers extending $a$ by false. -/
private def toAssign (m : ℕ) (a : Fin m → Bool) (v : ℕ) : Bool :=
  if h : v < m then a ⟨v, h⟩ else false

/-- The assignment drawn for a term $C$ from a block $s$ of $m$ bits, on the variables below
$m$. -/
private def draw (m : ℕ) (C : List (ℕ × Bool)) (s : Fin m → Bool) : Fin m → Bool :=
  fun v => forcedAssign C (List.ofFn s) v

private lemma termSat_iff (a : ℕ → Bool) (C : List (ℕ × Bool)) :
    termSat a C = true ↔ ∀ l ∈ C, a l.1 = l.2 := by
  simp [termSat]

private lemma forcedAssign_of_mem {C : List (ℕ × Bool)} {s : List Bool} {v : ℕ}
    (hv : v ∈ C.map Prod.fst) : ∃ l ∈ C, l.1 = v ∧ forcedAssign C s v = l.2 := by
  unfold forcedAssign
  cases h : C.find? (fun l => l.1 == v) with
  | none =>
    simp only [List.find?_eq_none, beq_iff_eq] at h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hv
    exact absurd rfl (h l hl)
  | some l =>
    have hl := List.mem_of_find?_eq_some h
    have := List.find?_some h
    simp only [beq_iff_eq] at this
    exact ⟨l, hl, this, rfl⟩

private lemma forcedAssign_of_not_mem {C : List (ℕ × Bool)} {s : List Bool} {v : ℕ}
    (hv : v ∉ C.map Prod.fst) : forcedAssign C s v = s.getD v false := by
  unfold forcedAssign
  have : C.find? (fun l => l.1 == v) = none := by
    simp only [List.find?_eq_none, beq_iff_eq]
    intro l hl h
    exact hv (List.mem_map.2 ⟨l, hl, h⟩)
  rw [this]

private lemma termConsistent_iff (C : List (ℕ × Bool)) :
    termConsistent C = true ↔ ∀ l ∈ C, ∀ l' ∈ C, l.1 = l'.1 → l.2 = l'.2 := by
  simp only [termConsistent, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  refine forall₂_congr fun l _ => forall₂_congr fun l' _ => ?_
  tauto

/-- A consistent term is satisfied by every forced assignment. -/
private lemma termSat_forcedAssign {C : List (ℕ × Bool)} (hc : termConsistent C = true)
    (s : List Bool) : termSat (forcedAssign C s) C = true := by
  rw [termSat_iff]
  intro l hl
  obtain ⟨l', hl', he, hf⟩ :=
    forcedAssign_of_mem (s := s) (List.mem_map_of_mem (f := Prod.fst) hl)
  rw [hf]
  exact (termConsistent_iff C).1 hc l' hl' l hl he

/-- No assignment satisfies an inconsistent term. -/
private lemma termSat_of_not_consistent {C : List (ℕ × Bool)} (hc : termConsistent C = false)
    (a : ℕ → Bool) : termSat a C = false := by
  by_contra h
  rw [Bool.not_eq_false, termSat_iff] at h
  have : termConsistent C = true := by
    rw [termConsistent_iff]
    intro l hl l' hl' he
    rw [← h l hl, ← h l' hl', he]
  simp_all

section Term

variable {m : ℕ} {C : List (ℕ × Bool)}

private lemma forcedAssign_ofFn (hC : ∀ l ∈ C, l.1 < m) (s : Fin m → Bool) :
    forcedAssign C (List.ofFn s) = toAssign m (draw m C s) := by
  funext v
  by_cases hv : v < m
  · simp [toAssign, draw, hv]
  · have hv' : v ∉ C.map Prod.fst := by
      simp only [List.mem_map, not_exists, not_and]
      rintro l hl rfl
      exact hv (hC l hl)
    rw [forcedAssign_of_not_mem hv']
    simp [toAssign, hv, List.getD_eq_getElem?_getD]

/-- The draws giving an assignment $a$ that satisfies $C$ are the blocks agreeing with $a$ off
the variables of $C$. -/
private lemma draw_eq_iff {a s : Fin m → Bool} (ha : termSat (toAssign m a) C = true) :
    draw m C s = a ↔ ∀ v : Fin m, (v : ℕ) ∉ C.map Prod.fst → s v = a v := by
  constructor
  · rintro rfl v hv
    simp [draw, forcedAssign_of_not_mem hv]
  · intro h
    funext v
    by_cases hv : (v : ℕ) ∈ C.map Prod.fst
    · obtain ⟨l, hl, he, hf⟩ := forcedAssign_of_mem (s := List.ofFn s) hv
      have := (termSat_iff _ _).1 ha l hl
      simp [draw, hf, ← this, toAssign, he]
    · rw [← h v hv]
      simp [draw, forcedAssign_of_not_mem hv]

private lemma card_vars (hC : ∀ l ∈ C, l.1 < m) :
    #{v : Fin m | (v : ℕ) ∈ C.map Prod.fst} = termVars C := by
  rw [termVars, ← List.card_toFinset, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, List.mem_toFinset]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    exact ⟨⟨l.1, hC l hl⟩, hx, rfl⟩

private lemma termVars_le (hC : ∀ l ∈ C, l.1 < m) : termVars C ≤ m := by
  rw [← card_vars hC]
  exact (Finset.card_le_univ _).trans (by simp)

/-- Each assignment satisfying a term $C$ with $k$ variables is drawn from exactly $2^k$
blocks. -/
private lemma card_draw_eq (hC : ∀ l ∈ C, l.1 < m) {a : Fin m → Bool}
    (ha : termSat (toAssign m a) C = true) : #{s | draw m C s = a} = 2 ^ termVars C := by
  have : ({s | draw m C s = a} : Finset (Fin m → Bool)) =
      Fintype.piFinset fun v : Fin m => if (v : ℕ) ∈ C.map Prod.fst then univ else {a v} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      draw_eq_iff ha]
    refine forall_congr' fun v => ?_
    split_ifs with hv <;> simp [hv]
  rw [this, Fintype.card_piFinset, ← card_vars hC]
  simp only [apply_ite Finset.card, Finset.card_univ, Fintype.card_bool, Finset.card_singleton]
  rw [Finset.prod_ite]
  simp

private lemma termSat_draw (hC : ∀ l ∈ C, l.1 < m) (hc : termConsistent C = true)
    (s : Fin m → Bool) : termSat (toAssign m (draw m C s)) C = true := by
  rw [← forcedAssign_ofFn hC]
  exact termSat_forcedAssign hc _

/-- Counting draws through their assignments: for a consistent term $C$ with $k$ variables,
the number of blocks whose draw has a property $Q$ is $2^k$ times the number of assignments
satisfying $C$ with property $Q$. -/
private lemma card_draw_filter (hC : ∀ l ∈ C, l.1 < m) (hc : termConsistent C = true)
    (Q : (Fin m → Bool) → Prop) [DecidablePred Q] :
    #{s | Q (draw m C s)} = 2 ^ termVars C * #{a | termSat (toAssign m a) C = true ∧ Q a} := by
  rw [Finset.card_eq_sum_card_fiberwise (f := draw m C)
    (t := ({a | termSat (toAssign m a) C = true ∧ Q a} : Finset _))]
  · rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [← card_draw_eq hC ha.1]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact ha.2
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hs ⊢
    exact ⟨termSat_draw hC hc s, hs⟩

/-- A consistent term with $k$ variables, all below $m$, has $2^{m-k}$ satisfying
assignments. -/
private lemma card_termSat (hC : ∀ l ∈ C, l.1 < m) (hc : termConsistent C = true) :
    #{a : Fin m → Bool | termSat (toAssign m a) C = true} = 2 ^ (m - termVars C) := by
  have h := card_draw_filter hC hc (fun _ => True)
  simp only [and_true, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  have hk := termVars_le hC
  have h2 : 2 ^ m = 2 ^ termVars C * 2 ^ (m - termVars C) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [h2] at h
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) h).symm

end Term

/-! ## The first-term decomposition -/

section Formula

variable {m : ℕ} {φ : List (List (ℕ × Bool))}

private lemma vars_getD (hφ : varsBelow m φ = true) (i : ℕ) : ∀ l ∈ φ.getD i [], l.1 < m := by
  intro l hl
  simp only [varsBelow, List.all_eq_true, decide_eq_true_eq] at hφ
  rcases lt_or_ge i φ.length with h | h
  · rw [List.getD_eq_getElem _ _ h] at hl
    exact hφ _ (List.getElem_mem h) l hl
  · rw [List.getD_eq_default _ _ h] at hl
    simp at hl

private lemma hit_iff {i : ℕ} (hi : i < φ.length) (s : List Bool) :
    hit φ i s = true ↔ termConsistent (φ.getD i []) = true ∧
      ∀ i' < i, termSat (forcedAssign (φ.getD i []) s) (φ.getD i' []) = false := by
  simp only [hit, hitTerm, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.mem_take_iff_getElem]
  refine and_congr_right fun _ => ⟨fun h i' hi' => ?_, fun h C ⟨j, hj, hC⟩ => ?_⟩
  · rw [List.getD_eq_getElem _ _ (show i' < φ.length by omega)]
    exact h _ ⟨i', by omega, rfl⟩
  · rw [← hC, ← List.getD_eq_getElem _ []]
    exact h j (by omega)

/-- The number of models as the number of assignments satisfying some term. -/
private lemma satCount_eq : satCount m φ =
    #{a : Fin m → Bool | ∃ i < φ.length, termSat (toAssign m a) (φ.getD i []) = true} := by
  rw [satCount, ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, dnfSat,
    termSat_iff]
  constructor
  · rintro ⟨C, hC, h⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hC
    exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]; exact h⟩
  · rintro ⟨i, hi, h⟩
    rw [List.getD_eq_getElem _ _ hi] at h
    exact ⟨_, List.getElem_mem hi, h⟩

/-- Counting a union by the first index: the elements satisfying some $P_i$, $i < M$, are
counted once, at the first such $i$. -/
private lemma card_exists_eq_sum {α : Type*} [Fintype α] (P : ℕ → α → Prop)
    [∀ i, DecidablePred (P i)] (M : ℕ) :
    #{x | ∃ i < M, P i x} = ∑ i ∈ range M, #{x | P i x ∧ ∀ i' < i, ¬P i' x} := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih,
      ← Finset.card_filter_add_card_filter_not (fun x => ∃ i < M, P i x),
      Finset.filter_filter, Finset.filter_filter]
    congr 2 <;> ext x <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · exact ⟨fun h => h.2, fun ⟨i, hi, h⟩ => ⟨⟨i, by omega, h⟩, ⟨i, hi, h⟩⟩⟩
    · constructor
      · rintro ⟨⟨i, hi, h⟩, hn⟩
        push Not at hn
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact absurd h (hn i hi)
        · exact ⟨h, hn⟩
      · rintro ⟨h, hn⟩
        exact ⟨⟨M, by omega, h⟩, fun ⟨i, hi, h'⟩ => hn i hi h'⟩

/-- The number $h_i$ of blocks that are hits for the term $C_i$. -/
private def hitCount (m : ℕ) (φ : List (List (ℕ × Bool))) (i : ℕ) : ℕ :=
  #{s : Fin m → Bool | hit φ i (List.ofFn s) = true}

/-- One draw: $h_i = 2^{k_i} c_i$, where $c_i$ counts the assignments whose first satisfied
term is $C_i$. -/
private lemma hitCount_eq (hφ : varsBelow m φ = true) {i : ℕ} (hi : i < φ.length) :
    hitCount m φ i = 2 ^ termVars (φ.getD i []) * #{a : Fin m → Bool |
      termSat (toAssign m a) (φ.getD i []) = true ∧
        ∀ i' < i, ¬termSat (toAssign m a) (φ.getD i' []) = true} := by
  have hC := vars_getD hφ i
  rw [hitCount]
  cases hc : termConsistent (φ.getD i []) with
  | true =>
    rw [← card_draw_filter hC hc]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hit_iff hi, forcedAssign_ofFn hC]
    simp only [hc, true_and, Bool.not_eq_true]
  | false =>
    have h1 : ({s : Fin m → Bool | hit φ i (List.ofFn s) = true} : Finset _) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [hit_iff hi, hc]
      simp
    have h2 : ({a : Fin m → Bool | termSat (toAssign m a) (φ.getD i []) = true ∧
        ∀ i' < i, ¬termSat (toAssign m a) (φ.getD i' []) = true} : Finset _) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [termSat_of_not_consistent hc]
      simp
    rw [h1, h2]
    simp

/-- Unbiasedness: $\sum_i 2^{m-k_i} h_i = 2^m N$. -/
private lemma sum_weight_mul_hitCount (hφ : varsBelow m φ = true) :
    ∑ i ∈ range φ.length, 2 ^ (m - termVars (φ.getD i [])) * hitCount m φ i =
      2 ^ m * satCount m φ := by
  rw [satCount_eq, card_exists_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [hitCount_eq hφ hi, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel (termVars_le (vars_getD hφ i))]

/-- A term with a hit has weight $2^{m-k_i} \le N$: its satisfying assignments are models. -/
private lemma weight_le (hφ : varsBelow m φ = true) {i : ℕ} (hi : i < φ.length) :
    hitCount m φ i = 0 ∨ 2 ^ (m - termVars (φ.getD i [])) ≤ satCount m φ := by
  cases hc : termConsistent (φ.getD i []) with
  | true =>
    right
    rw [← card_termSat (vars_getD hφ i) hc, satCount_eq]
    exact Finset.card_le_card fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨i, hi, ha⟩
  | false =>
    left
    rw [hitCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _
    rw [hit_iff hi, hc]
    simp

end Formula

/-! ## Independent blocks -/

/-- Second moment of a sum of independent centered coordinates: for functions $Z_c$ on a finite
set $S$ with $\sum_s Z_c(s) = 0$, the sum over all families $B \in S^\iota$ of
$(\sum_c Z_c(B_c))^2$, times $\lvert S \rvert$, is
$\lvert S \rvert^{\lvert \iota \rvert} \sum_c \sum_s Z_c(s)^2$. -/
private lemma sum_sq_sum_eq {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    (Z : ι → S → ℚ) (hZ : ∀ c, ∑ s, Z c s = 0) :
    (Fintype.card S : ℚ) * ∑ B : ι → S, (∑ c, Z c (B c)) ^ 2 =
      (Fintype.card S : ℚ) ^ Fintype.card ι * ∑ c, ∑ s, Z c s ^ 2 := by
  have key : ∀ c c' : ι, (Fintype.card S : ℚ) * ∑ B : ι → S, Z c (B c) * Z c' (B c') =
      if c = c' then (Fintype.card S : ℚ) ^ Fintype.card ι * ∑ s, Z c s ^ 2 else 0 := by
    intro c c'
    have hprod : ∀ B : ι → S, Z c (B c) * Z c' (B c') =
        ∏ d, ((if d = c then Z c (B d) else 1) * (if d = c' then Z c' (B d) else 1)) := by
      intro B
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
      simp
    simp_rw [hprod]
    rw [← Fintype.prod_sum
      (fun d s => (if d = c then Z c s else 1) * (if d = c' then Z c' s else 1))]
    split_ifs with h
    · subst h
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
      have : ∀ d ∈ univ.erase c, (∑ s : S, (if d = c then Z c s else 1) *
          (if d = c then Z c s else 1)) = Fintype.card S := by
        intro d hd
        simp [Finset.ne_of_mem_erase hd]
      have hk : Fintype.card ι = #(univ.erase c) + 1 := by
        rw [Finset.card_erase_add_one (Finset.mem_univ c), Finset.card_univ]
      rw [Finset.prod_congr rfl this, Finset.prod_const, hk, pow_succ]
      simp only [ite_true, ← sq]
      ring
    · rw [Finset.prod_eq_zero (Finset.mem_univ c)]
      · simp
      · simp [h, hZ]
  calc (Fintype.card S : ℚ) * ∑ B : ι → S, (∑ c, Z c (B c)) ^ 2
      = ∑ c, ∑ c', (Fintype.card S : ℚ) * ∑ B : ι → S, Z c (B c) * Z c' (B c') := by
        simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        simp_rw [key, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]

/-! ## One draw: mean and variance -/

section Moments

variable {m : ℕ} {φ : List (List (ℕ × Bool))}

/-- The hit indicator of the term $C_i$ on a block. -/
private def hitInd (φ : List (List (ℕ × Bool))) (i : ℕ) (s : Fin m → Bool) : ℚ :=
  if hit φ i (List.ofFn s) = true then 1 else 0

/-- The weight $2^{m - k_i}$ of the term $C_i$. -/
private def weight (m : ℕ) (φ : List (List (ℕ × Bool))) (i : ℕ) : ℕ :=
  2 ^ (m - termVars (φ.getD i []))

/-- The centered weighted hit indicator of the term $C_i$ on a block. -/
private def centered (m : ℕ) (φ : List (List (ℕ × Bool))) (i : ℕ) (s : Fin m → Bool) : ℚ :=
  (weight m φ i : ℚ) * (hitInd φ i s - hitCount m φ i / 2 ^ m)

private lemma sum_hitInd (i : ℕ) : ∑ s : Fin m → Bool, hitInd φ i s = hitCount m φ i := by
  simp only [hitInd, Finset.sum_boole, hitCount]

private lemma sum_centered (i : ℕ) : ∑ s : Fin m → Bool, centered m φ i s = 0 := by
  simp only [centered, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_hitInd, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

private lemma sum_centered_sq (i : ℕ) :
    ∑ s : Fin m → Bool, centered m φ i s ^ 2 =
      (weight m φ i : ℚ) ^ 2 * hitCount m φ i * (2 ^ m - hitCount m φ i) / 2 ^ m := by
  have h : ∀ s, centered m φ i s ^ 2 = (weight m φ i : ℚ) ^ 2 *
      ((1 - 2 * hitCount m φ i / 2 ^ m) * hitInd φ i s + (hitCount m φ i / 2 ^ m) ^ 2) := by
    intro s
    simp only [centered, hitInd]
    split_ifs <;> ring
  simp only [h, ← Finset.mul_sum, Finset.sum_add_distrib, sum_hitInd, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- The variance of one weighted draw is at most $N^2 / 4$. -/
private lemma sum_centered_sq_le (hφ : varsBelow m φ = true) {i : ℕ} (hi : i < φ.length) :
    ∑ s : Fin m → Bool, centered m φ i s ^ 2 ≤ 2 ^ m * (satCount m φ : ℚ) ^ 2 / 4 := by
  rw [sum_centered_sq]
  have ha : (0 : ℚ) < 2 ^ m := by positivity
  rcases weight_le hφ hi with h0 | hw
  · rw [h0]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div]
    positivity
  · have hle : (hitCount m φ i : ℚ) ≤ 2 ^ m := by
      have := Finset.card_le_univ ({s : Fin m → Bool | hit φ i (List.ofFn s) = true} :
        Finset _)
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
      exact_mod_cast this
    have h0 : (0 : ℚ) ≤ hitCount m φ i := by positivity
    have h1 : (hitCount m φ i : ℚ) * (2 ^ m - hitCount m φ i) ≤ (2 ^ m) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((2 : ℚ) ^ m - 2 * hitCount m φ i)]
    have h2 : (weight m φ i : ℚ) ^ 2 ≤ (satCount m φ : ℚ) ^ 2 := by
      have : (weight m φ i : ℚ) ≤ satCount m φ := by exact_mod_cast hw
      exact pow_le_pow_left₀ (by positivity) this 2
    rw [div_le_iff₀ ha]
    calc (weight m φ i : ℚ) ^ 2 * hitCount m φ i * (2 ^ m - hitCount m φ i)
        = (weight m φ i : ℚ) ^ 2 * (hitCount m φ i * (2 ^ m - hitCount m φ i)) := by ring
      _ ≤ (satCount m φ : ℚ) ^ 2 * ((2 ^ m) ^ 2 / 4) :=
        mul_le_mul h2 h1 (by nlinarith) (by positivity)
      _ = _ := by ring

end Moments

/-! ## Splitting the random bits into blocks -/

section Blocks

/-- The random bits as the $M T$ blocks of $m$ bits read by the estimator, block $(i, j)$ at
positions $(i T + j) m, \dots, (i T + j) m + m - 1$, and the unread rest. -/
private def blockEquiv (m M T P : ℕ) (h : M * T * m ≤ P) :
    (Fin P → Bool) ≃ (Fin M × Fin T → Fin m → Bool) × (Fin (P - M * T * m) → Bool) :=
  ((((finCongr (Nat.add_sub_cancel' h).symm).trans finSumFinEquiv.symm).trans
    (Equiv.sumCongr (finProdFinEquiv.symm.trans
      (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))) (Equiv.refl _))).arrowCongr
    (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr (Equiv.curry _ _ _)
      (Equiv.refl _)))

private lemma blockEquiv_apply {m M T P : ℕ} (h : M * T * m ≤ P) (r : Fin P → Bool)
    (i : Fin M) (j : Fin T) (v : Fin m) :
    (blockEquiv m M T P h r).1 (i, j) v =
      r ⟨(i * T + j) * m + v, by
        have h1 : (i : ℕ) * T + j + 1 ≤ M * T := by nlinarith [i.isLt, j.isLt]
        nlinarith [v.isLt]⟩ := by
  refine congrArg r (Fin.ext ?_)
  simp [finProdFinEquiv_apply_val]
  ring

private lemma block_ofFn {m P : ℕ} (r : Fin P → Bool) (k : ℕ) (hk : (k + 1) * m ≤ P) :
    block m k (List.ofFn r) =
      List.ofFn fun v : Fin m => r ⟨k * m + v, by nlinarith [v.isLt]⟩ := by
  apply List.ext_getElem
  · simp only [block, List.length_take, List.length_drop, List.length_ofFn]
    have : m ≤ P - k * m := by rw [add_mul, one_mul] at hk; omega
    omega
  · intro n h1 h2
    simp [block]

private lemma length_filter_range (T : ℕ) (p : ℕ → Bool) :
    ((List.range T).filter p).length = ∑ j : Fin T, if p j = true then 1 else 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases h : p T <;> simp [h]

end Blocks

/-! ## The second moment of the weighted hit count -/

section Estimate

variable {m : ℕ} {φ : List (List (ℕ × Bool))}

/-- Weighted number of hits read from a family of blocks. -/
private def blockHits (m : ℕ) (φ : List (List (ℕ × Bool))) (T : ℕ)
    (B : Fin φ.length × Fin T → Fin m → Bool) : ℕ :=
  ∑ c, (if hit φ c.1 (List.ofFn (B c)) = true then 1 else 0) * weight m φ c.1

/-- The weighted hit count reads only the blocks. -/
private lemma weightedHits_eq {t P : ℕ} (h : φ.length * 2 ^ t * m ≤ P) (r : Fin P → Bool) :
    weightedHits m t φ (List.ofFn r) =
      blockHits m φ (2 ^ t) (blockEquiv m φ.length (2 ^ t) P h r).1 := by
  rw [weightedHits, blockHits, Fintype.sum_prod_type, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hits, length_filter_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb : ((i : ℕ) * 2 ^ t + j + 1) * m ≤ P := by
    have h1 : (i : ℕ) * 2 ^ t + j + 1 ≤ φ.length * 2 ^ t := by nlinarith [i.isLt, j.isLt]
    exact (Nat.mul_le_mul_right m h1).trans h
  rw [block_ofFn r _ hb, weight,
    show (fun v : Fin m => r ⟨((i : ℕ) * 2 ^ t + j) * m + v, _⟩) =
      (blockEquiv m φ.length (2 ^ t) P h r).1 (i, j) from
      funext fun v => (blockEquiv_apply h r i j v).symm]

/-- The deviation $W - T N$ is the sum of the centered weighted hit indicators. -/
private lemma blockHits_sub (hφ : varsBelow m φ = true) (T : ℕ)
    (B : Fin φ.length × Fin T → Fin m → Bool) :
    (blockHits m φ T B : ℚ) - T * satCount m φ = ∑ c, centered m φ c.1 (B c) := by
  have hU : (∑ i : Fin φ.length, (weight m φ i : ℚ) * hitCount m φ i) =
      2 ^ m * satCount m φ := by
    rw [← Finset.sum_range (fun i => (weight m φ i : ℚ) * hitCount m φ i)]
    exact_mod_cast sum_weight_mul_hitCount hφ
  have h2 : (∑ c : Fin φ.length × Fin T, (weight m φ c.1 : ℚ) * (hitCount m φ c.1 / 2 ^ m)) =
      T * satCount m φ := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, hU]
    field_simp
  simp only [centered, mul_sub, Finset.sum_sub_distrib, h2, blockHits, hitInd]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- Second moment: summed over all block families, $(W - T N)^2$ is at most the number of
families times $M T N^2 / 4$. -/
private lemma sum_sq_blockHits_le (hφ : varsBelow m φ = true) (T : ℕ) :
    ∑ B : Fin φ.length × Fin T → Fin m → Bool,
        ((blockHits m φ T B : ℚ) - T * satCount m φ) ^ 2 ≤
      (2 ^ m) ^ (φ.length * T) * (φ.length * T) * (satCount m φ : ℚ) ^ 2 / 4 := by
  have h := sum_sq_sum_eq (fun (c : Fin φ.length × Fin T) s => centered m φ c.1 s)
    (fun c => sum_centered _)
  have hS : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  have hI : Fintype.card (Fin φ.length × Fin T) = φ.length * T := by simp
  rw [hS, hI] at h
  push_cast at h
  simp_rw [blockHits_sub hφ]
  have hle : (∑ c : Fin φ.length × Fin T, ∑ s : Fin m → Bool, centered m φ c.1 s ^ 2) ≤
      ∑ _c : Fin φ.length × Fin T, 2 ^ m * (satCount m φ : ℚ) ^ 2 / 4 :=
    Finset.sum_le_sum fun c _ => sum_centered_sq_le hφ c.1.isLt
  rw [Finset.sum_const, Finset.card_univ, hI, nsmul_eq_mul] at hle
  push_cast at hle
  have hpos : (0 : ℚ) < 2 ^ m := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  rw [h]
  calc ((2 : ℚ) ^ m) ^ (φ.length * T) * _ ≤ ((2 : ℚ) ^ m) ^ (φ.length * T) *
      ((φ.length * T) * (2 ^ m * (satCount m φ : ℚ) ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by ring

end Estimate

/-! ## Rounding -/

section Rounding

/-- Rounding to the nearest integer moves by at most one half. -/
private lemma abs_round_sub_le (W t : ℕ) (ht : 1 ≤ t) :
    |(((W + 2 ^ (t - 1)) / 2 ^ t : ℕ) : ℚ) - W / 2 ^ t| ≤ 1 / 2 := by
  have hT : (2 : ℕ) ^ t = 2 * 2 ^ (t - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h1 := Nat.div_mul_le_self (W + 2 ^ (t - 1)) (2 ^ t)
  have h2 := Nat.lt_div_mul_add (a := W + 2 ^ (t - 1)) (b := 2 ^ t) (by positivity)
  set e := (W + 2 ^ (t - 1)) / 2 ^ t
  rw [hT] at h1 h2
  have h1' : (e : ℚ) * (2 * 2 ^ (t - 1)) ≤ W + 2 ^ (t - 1) := by exact_mod_cast h1
  have h2' : (W : ℚ) + 2 ^ (t - 1) < e * (2 * 2 ^ (t - 1)) + 2 * 2 ^ (t - 1) := by
    exact_mod_cast h2
  have hT' : (2 : ℚ) ^ t = 2 * 2 ^ (t - 1) := by exact_mod_cast hT
  have hp : (0 : ℚ) < 2 ^ (t - 1) := by positivity
  have key : (e : ℚ) - W / (2 * 2 ^ (t - 1)) = (e * (2 * 2 ^ (t - 1)) - W) / (2 * 2 ^ (t - 1)) :=
    by field_simp
  rw [hT', key, abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith

private lemma eq_of_abs_sub_lt_one {a b : ℕ} (h : |(a : ℚ) - b| < 1) : a = b := by
  rw [abs_lt] at h
  rcases lt_trichotomy a b with hab | hab | hab
  · have : (a : ℚ) + 1 ≤ b := by exact_mod_cast hab
    linarith
  · exact hab
  · have : (b : ℚ) + 1 ≤ a := by exact_mod_cast hab
    linarith

/-- If the unrounded estimate is within relative error $1/(2n)$, the rounded one is within
$1/n$. -/
private lemma round_good {W t N n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n)
    (h : ((W : ℚ) - 2 ^ t * N) ^ 2 ≤ (2 ^ t * N / (2 * n)) ^ 2) :
    |(((W + 2 ^ (t - 1)) / 2 ^ t : ℕ) : ℚ) - N| ≤ N / n := by
  have hT : (0 : ℚ) < 2 ^ t := by positivity
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have h1 : |(W : ℚ) - 2 ^ t * N| ≤ 2 ^ t * N / (2 * n) :=
    abs_le_of_sq_le_sq h (by positivity)
  have h2 : |(W : ℚ) / 2 ^ t - N| ≤ N / (2 * n) := by
    have : (W : ℚ) / 2 ^ t - N = (W - 2 ^ t * N) / 2 ^ t := by field_simp
    rw [this, abs_div, abs_of_pos hT, div_le_iff₀ hT]
    calc |(W : ℚ) - 2 ^ t * N| ≤ 2 ^ t * N / (2 * n) := h1
      _ = N / (2 * n) * 2 ^ t := by ring
  have h3 := abs_round_sub_le W t ht
  have h4 := abs_sub_le (((W + 2 ^ (t - 1)) / 2 ^ t : ℕ) : ℚ) (W / 2 ^ t) N
  by_cases hN : (1 : ℚ) / 2 ≤ N / (2 * n)
  · calc _ ≤ 1 / 2 + (N : ℚ) / (2 * n) := by linarith
      _ ≤ (N : ℚ) / (2 * n) + N / (2 * n) := by linarith
      _ = N / n := by field_simp; ring
  · rw [eq_of_abs_sub_lt_one (a := (W + 2 ^ (t - 1)) / 2 ^ t) (b := N) (by linarith),
      sub_self, abs_zero]
    positivity

end Rounding

/-! ## Chebyshev's inequality in counting form -/

section Counting

/-- Markov's inequality for a sum of squares. -/
private lemma card_filter_lt_mul_le {α : Type*} [Fintype α] (f : α → ℚ) (θ : ℚ) :
    (#{x | θ < f x ^ 2} : ℚ) * θ ≤ ∑ x, f x ^ 2 := by
  calc (#{x | θ < f x ^ 2} : ℚ) * θ = ∑ x ∈ {x | θ < f x ^ 2}, θ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ {x | θ < f x ^ 2}, f x ^ 2 :=
        Finset.sum_le_sum fun x hx => (Finset.mem_filter.1 hx).2.le
    _ ≤ ∑ x, f x ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

/-- The number of draws per term is at least $4 M n^2$. -/
private lemma four_mul_le_pow (M n : ℕ) : 4 * M * n ^ 2 ≤ 2 ^ sampleExp M n := by
  have h1 : n ≤ 2 ^ n.size := (Nat.lt_size_self n).le
  have h2 : M ≤ 2 ^ M.size := (Nat.lt_size_self M).le
  have : 2 ^ sampleExp M n = 4 * 2 ^ M.size * (2 ^ n.size) ^ 2 := by
    rw [sampleExp, ← pow_mul, pow_add, pow_add, mul_comm n.size 2]
    ring
  rw [this]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 h2) (Nat.pow_le_pow_left h1 2)

/-- The arithmetic of Chebyshev's bound: the bad fraction is at most $M n^2 / T \le 1/4$. -/
private lemma four_mul_bad_le {b U M T N n : ℚ} (hT : 0 < T) (hN : 0 < N) (hn : 0 < n)
    (hU : 0 ≤ U) (hMT : 4 * M * n ^ 2 ≤ T)
    (h : b * (T * N / (2 * n)) ^ 2 ≤ U * (M * T) * N ^ 2 / 4) : 4 * b ≤ U := by
  have hpos : 0 < T * N ^ 2 / (4 * n ^ 2) := by positivity
  have h1 : b * T ≤ U * M * n ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hpos
    have e1 : b * T * (T * N ^ 2 / (4 * n ^ 2)) = b * (T * N / (2 * n)) ^ 2 := by
      field_simp
      ring
    have e2 : U * M * n ^ 2 * (T * N ^ 2 / (4 * n ^ 2)) = U * (M * T) * N ^ 2 / 4 := by
      field_simp
    rw [e1, e2]
    exact h
  refine le_of_mul_le_mul_right ?_ hT
  nlinarith

variable {m : ℕ} {φ : List (List (ℕ × Bool))}

/-- Chebyshev's inequality in counting form: at least two thirds of the block families give a
rounded estimate within relative error $1/n$. -/
private lemma card_good_blocks (hφ : varsBelow m φ = true) {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (hMT : 4 * φ.length * n ^ 2 ≤ 2 ^ t) :
    2 * (2 ^ m) ^ (φ.length * 2 ^ t) ≤ 3 * #{B : Fin φ.length × Fin (2 ^ t) → Fin m → Bool |
      |(((blockHits m φ (2 ^ t) B + 2 ^ (t - 1)) / 2 ^ t : ℕ) : ℚ) - satCount m φ| ≤
        satCount m φ / n} := by
  have hvar := sum_sq_blockHits_le hφ (2 ^ t)
  set N := satCount m φ
  set f : (Fin φ.length × Fin (2 ^ t) → Fin m → Bool) → ℚ :=
    fun B => (blockHits m φ (2 ^ t) B : ℚ) - (2 ^ t : ℕ) * N
  set θ : ℚ := ((2 : ℚ) ^ t * N / (2 * n)) ^ 2
  have hgood : #{B | ¬θ < f B ^ 2} ≤ #{B : Fin φ.length × Fin (2 ^ t) → Fin m → Bool |
      |(((blockHits m φ (2 ^ t) B + 2 ^ (t - 1)) / 2 ^ t : ℕ) : ℚ) - N| ≤ N / n} := by
    refine Finset.card_le_card fun B hB => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hB ⊢
    refine round_good ht hn ?_
    simpa [f, θ] using hB
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun B => θ < f B ^ 2)
  rw [Finset.card_univ] at hsplit
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    at hsplit
  have hbad : 4 * #{B | θ < f B ^ 2} ≤ (2 ^ m) ^ (φ.length * 2 ^ t) := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · have hzero : ∀ B, f B ^ 2 = 0 := by
        have hle : ∑ B, f B ^ 2 ≤ 0 := by simpa [f, hN] using hvar
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun B _ => sq_nonneg (f B))).1
          (le_antisymm hle (Finset.sum_nonneg fun B _ => sq_nonneg (f B)))
        exact fun B => this B (Finset.mem_univ B)
      have : ({B | θ < f B ^ 2} : Finset _) = ∅ := by
        ext B
        simp [θ, hzero, hN]
      rw [this]
      simp
    · have h := (card_filter_lt_mul_le f θ).trans (by simpa [f] using hvar)
      have hMT' : 4 * (φ.length : ℚ) * n ^ 2 ≤ 2 ^ t := by exact_mod_cast hMT
      have := four_mul_bad_le (by positivity) (by exact_mod_cast hN)
        (by exact_mod_cast (show 0 < n by omega)) (by positivity) hMT' h
      exact_mod_cast this
  omega

/-- Counting through an equivalence with a product, for a property of the first factor. -/
private lemma ncard_comp_fst {α β γ : Type*} [Fintype β] [Fintype γ] (e : α ≃ β × γ)
    (q : β → Prop) [DecidablePred q] :
    Set.ncard {a | q (e a).1} = #{b | q b} * Fintype.card γ := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr ((e.subtypeEquiv (p := fun a => a ∈ {a | q (e a).1})
    (q := fun x => q x.1) fun a => Iff.rfl).trans Equiv.prodSubtypeFstEquivSubtypeProd),
    Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card]

end Counting

public section

/-- **Accuracy of the Karp-Luby estimate.** For a DNF formula $\varphi$ with $M$ terms over the
variables $0, \dots, m - 1$ with $N$ satisfying assignments, a precision $n \ge 1$, and
$P \ge M 2^t m$ random bits, where $2^t$ is the number of draws per term (so the estimator reads
at most $P$ bits), the estimate lies within $N / n$ of $N$ for at least two thirds of the $2^P$
random bit strings. -/
theorem estimate_good_ncard (m : ℕ) (φ : List (List (ℕ × Bool)))
    (hφ : varsBelow m φ = true) (n : ℕ) (hn : 1 ≤ n) (P : ℕ)
    (hP : φ.length * 2 ^ sampleExp φ.length n * m ≤ P) :
    3 * Set.ncard {r : Fin P → Bool |
      |(estimate m φ n (List.ofFn r) : ℚ) - (satCount m φ : ℚ)| ≤ (satCount m φ : ℚ) / (n : ℚ)} ≥
      2 * 2 ^ P := by
  set t := sampleExp φ.length n
  have ht : 1 ≤ t := by simp only [t, sampleExp]; omega
  have hcount := card_good_blocks hφ hn ht (four_mul_le_pow φ.length n)
  have hest : ∀ r : Fin P → Bool, estimate m φ n (List.ofFn r) =
      (blockHits m φ (2 ^ t) (blockEquiv m φ.length (2 ^ t) P hP r).1 + 2 ^ (t - 1)) / 2 ^ t :=
    fun r => by rw [estimate, weightedHits_eq hP]
  have hc := ncard_comp_fst (blockEquiv m φ.length (2 ^ t) P hP)
    (fun B => |(((blockHits m φ (2 ^ t) B + 2 ^ (t - 1)) / 2 ^ t : ℕ) : ℚ) -
      satCount m φ| ≤ satCount m φ / n)
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hc
  simp_rw [hest]
  rw [hc]
  have hP' : 2 ^ P = (2 ^ m) ^ (φ.length * 2 ^ t) * 2 ^ (P - φ.length * 2 ^ t * m) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    rw [mul_comm m]
    omega
  rw [hP', ge_iff_le, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hcount

end

end MetaMathlibExt.Complexity.KeyTheorems.KarpLuby
