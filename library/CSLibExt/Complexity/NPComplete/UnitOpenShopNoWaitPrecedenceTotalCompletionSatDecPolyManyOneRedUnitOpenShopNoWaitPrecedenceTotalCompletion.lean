/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletionDefs
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to NO-WAIT OPEN SHOP O|p_ij=1;prec;no-wait|ΣC_i

`satDec_polyManyOneRed_unitOpenShopNoWaitPrecedenceTotalCompletion`: a polynomial-time many-one
reduction from SAT to `O|p_ij=1;prec;no-wait|ΣC_i`.

With `m > 0` machines, a no-wait job occupies `m` consecutive unit slots and uses one machine in each
of them, so at most `m` jobs are in progress at any time. Hence a no-wait open-shop schedule with
window starts `s_j` gives a schedule of unit jobs on `m` parallel machines with start times
`⌊s_j / m⌋`: the jobs with `⌊s_j / m⌋ = u` are all in progress at time `u·m + m - 1`. Conversely,
unit jobs started at time `t_j`, with at most `m` per time, become no-wait jobs filling the block
`[m·t_j, m·t_j + m)`. A job of rank `r` uses machine `k` at offset `(k + r) mod m`.
This construction multiplies total completion time by `m`. In the other direction, rounding
starts down gives a total completion time at most the original total divided by `m`. Thus the
parallel-machine bound `K` corresponds to the no-wait bound `m·K`.

The reduction first applies the library's reduction from SAT to 3-COLOR. A graph `H` on `n`
vertices is then sent to the instance of the clique construction of Lenstra and Rinnooy Kan with
`m = 9n² + 3n + 1` machines and exactly `3m` jobs, applied to the graph whose `n`-cliques are the
3-colorings of `H`: vertex jobs `(v, a)`, a pair job for every ordered pair of vertex jobs (an
edge job after its two vertex jobs when they are compatible, otherwise a dummy job in the last
slot), and three blocks of filler jobs. On the parallel-machine side the bound `6m` forces every
job to start by time `2`, and the vertex jobs in the first slot then form a 3-coloring. Every job
here has `m` unit operations and the bound is `m · 6m`. Malformed 3-COLOR inputs are sent to an instance
with no machines. The instance is emitted with bounded loops over unary counters.

Source:
J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence
constraints", Operations Research 26 (1978), 22-35, doi:10.1287/opre.26.1.22;
P. Brucker and S. Knust, *Complexity results for scheduling problems*, classification tables
(class "Open-shop problems with no-wait", where `O | p_ij = 1; prec; no-wait | Σ C_i` is listed as
strongly NP-hard and credited to Lenstra and Rinnooy Kan (1978)).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletion

open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
  (UnitFlowShopPrecedenceMakespanInstance WellFormed)
open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)

section Helpers

open ComplexityTheory BitstringEncoding Computability Turing Function TM2Program
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private abbrev Bits := List Bool

/-! ### The target instance -/

private def adj (es : List (ℕ × ℕ)) (u v : ℕ) : Bool := decide ((u, v) ∈ es ∨ (v, u) ∈ es)

-- Whether the pair job of the vertex jobs `(v, a)` and `(w, b)` is an edge job.
private def gadj (es : List (ℕ × ℕ)) (v w a b : ℕ) : Bool :=
  if a = b then !decide (w = v) && !adj es v w else !decide (w = v)

private def bB (n : ℕ) : ℕ := 9 * (n * n) + 3 * n

private def bL (n : ℕ) : ℕ := 18 * (n * n) + (5 * n + 1)

private def bT (n : ℕ) : ℕ := 26 * (n * n) + (7 * n + 2)

private def tot (n : ℕ) : ℕ := 27 * (n * n) + (9 * n + 3)

private def procs (n : ℕ) : ℕ := 9 * (n * n) + (3 * n + 1)

private def jobJ (n v w a b : ℕ) : ℕ := 3 * n + (9 * (v * n + w) + (3 * a + b))

private def topPreds (n y : ℕ) : List (ℕ × ℕ) :=
  (List.range (3 * n)).map (fun x => (x, y)) ++
    (List.range (17 * (n * n) + (4 * n + 2))).map fun j => (bB n + j, y)

private def abList : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

private def jobPairs (n : ℕ) (es : List (ℕ × ℕ)) (v w a b : ℕ) : List (ℕ × ℕ) :=
  if gadj es v w a b then [(3 * v + a, jobJ n v w a b), (3 * w + b, jobJ n v w a b)]
  else topPreds n (jobJ n v w a b)

private def pairPart (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun v => (List.range n).flatMap fun w =>
    abList.flatMap fun p => jobPairs n es v w p.1 p.2

private def topPart (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (1 * (n * n) + (2 * n + 1))).flatMap fun j => topPreds n (bT n + j)

private def blockPart (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (9 * (n * n) + (2 * n + 1))).flatMap fun a =>
    (List.range (8 * (n * n) + (2 * n + 1))).map fun b => (bB n + a, bL n + b)

private def prs (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  pairPart n es ++ (topPart n ++ blockPart n)

private def oinst (n : ℕ) (es : List (ℕ × ℕ)) : UnitFlowShopPrecedenceMakespanInstance :=
  (procs n, List.replicate (tot n) (List.replicate (procs n) 1), prs n es,
    procs n * (54 * (n * n) + (18 * n + 6)))

/-! ### The precedence relation -/

private def Low (n x : ℕ) : Prop := x < 3 * n ∨ (bB n ≤ x ∧ x < bT n)

private def Top (n : ℕ) (es : List (ℕ × ℕ)) (y : ℕ) : Prop :=
  (bT n ≤ y ∧ y < tot n) ∨ ∃ v w a b, v < n ∧ w < n ∧ a < 3 ∧ b < 3 ∧
    y = jobJ n v w a b ∧ gadj es v w a b = false

private def Pr (n : ℕ) (es : List (ℕ × ℕ)) (x y : ℕ) : Prop :=
  (bB n ≤ x ∧ x < bL n ∧ bL n ≤ y ∧ y < bT n) ∨ (Low n x ∧ Top n es y) ∨
    ∃ v w a b, v < n ∧ w < n ∧ a < 3 ∧ b < 3 ∧ y = jobJ n v w a b ∧
      gadj es v w a b = true ∧ (x = 3 * v + a ∨ x = 3 * w + b)

private theorem mem_topPreds {n y x z : ℕ} : (x, z) ∈ topPreds n y ↔ z = y ∧ Low n x := by
  simp only [topPreds, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq, Low, bB, bT]
  constructor
  · rintro (⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩)
    · exact ⟨h2.symm, Or.inl (by omega)⟩
    · exact ⟨h2.symm, Or.inr ⟨by omega, by omega⟩⟩
  · rintro ⟨rfl, h | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨x, h, rfl, rfl⟩
    · exact Or.inr ⟨x - (9 * (n * n) + 3 * n), by omega, by omega, rfl⟩

private theorem mem_abList {a b : ℕ} : (a, b) ∈ abList ↔ a < 3 ∧ b < 3 := by
  simp only [abList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  omega

private theorem mem_jobPairs {n : ℕ} {es : List (ℕ × ℕ)} {v w a b x z : ℕ} :
    (x, z) ∈ jobPairs n es v w a b ↔ z = jobJ n v w a b ∧
      ((gadj es v w a b = true ∧ (x = 3 * v + a ∨ x = 3 * w + b)) ∨
        (gadj es v w a b = false ∧ Low n x)) := by
  cases h : gadj es v w a b
  · simp only [jobPairs, h, Bool.false_eq_true, ↓reduceIte, mem_topPreds, false_and, true_and,
      false_or]
  · simp only [jobPairs, h, ↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false, true_and, Bool.true_eq_false, false_and, or_false]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h2, Or.inl h1⟩
      · exact ⟨h2, Or.inr h1⟩
    · rintro ⟨h2, h1 | h1⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩

private theorem mem_pairPart {n : ℕ} {es : List (ℕ × ℕ)} {x z : ℕ} :
    (x, z) ∈ pairPart n es ↔ ∃ v w a b, v < n ∧ w < n ∧ a < 3 ∧ b < 3 ∧
      (x, z) ∈ jobPairs n es v w a b := by
  simp only [pairPart, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨v, hv, w, hw, ⟨a, b⟩, hab, h⟩
    rw [mem_abList] at hab
    exact ⟨v, w, a, b, hv, hw, hab.1, hab.2, h⟩
  · rintro ⟨v, w, a, b, hv, hw, ha, hb, h⟩
    exact ⟨v, hv, w, hw, (a, b), mem_abList.2 ⟨ha, hb⟩, h⟩

private theorem mem_topPart {n x z : ℕ} :
    (x, z) ∈ topPart n ↔ bT n ≤ z ∧ z < tot n ∧ Low n x := by
  simp only [topPart, List.mem_flatMap, List.mem_range, mem_topPreds]
  constructor
  · rintro ⟨j, hj, rfl, hl⟩
    exact ⟨by omega, by unfold tot bT; omega, hl⟩
  · rintro ⟨h1, h2, hl⟩
    exact ⟨z - bT n, by unfold tot bT at *; omega, by omega, hl⟩

private theorem mem_blockPart {n x z : ℕ} :
    (x, z) ∈ blockPart n ↔ bB n ≤ x ∧ x < bL n ∧ bL n ≤ z ∧ z < bT n := by
  simp only [blockPart, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, h1, h2⟩
    unfold bB bL bT at *
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨x - bB n, by unfold bB bL at *; omega, z - bL n, by unfold bL bT at *; omega,
      by omega, by omega⟩

private theorem mem_prs {n : ℕ} {es : List (ℕ × ℕ)} {x y : ℕ} :
    (x, y) ∈ prs n es ↔ Pr n es x y := by
  rw [prs, List.mem_append, List.mem_append, mem_pairPart, mem_topPart, mem_blockPart]
  constructor
  · rintro (⟨v, w, a, b, hv, hw, ha, hb, h⟩ | ⟨h1, h2, hl⟩ | h)
    · rw [mem_jobPairs] at h
      obtain ⟨rfl, ⟨hg, hx⟩ | ⟨hg, hl⟩⟩ := h
      · exact Or.inr (Or.inr ⟨v, w, a, b, hv, hw, ha, hb, rfl, hg, hx⟩)
      · exact Or.inr (Or.inl ⟨hl, Or.inr ⟨v, w, a, b, hv, hw, ha, hb, rfl, hg⟩⟩)
    · exact Or.inr (Or.inl ⟨hl, Or.inl ⟨h1, h2⟩⟩)
    · exact Or.inl h
  · rintro (h | ⟨hl, ⟨h1, h2⟩ | ⟨v, w, a, b, hv, hw, ha, hb, rfl, hg⟩⟩ |
      ⟨v, w, a, b, hv, hw, ha, hb, rfl, hg, hx⟩)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl ⟨h1, h2, hl⟩)
    · exact Or.inl ⟨v, w, a, b, hv, hw, ha, hb, mem_jobPairs.2 ⟨rfl, Or.inr ⟨hg, hl⟩⟩⟩
    · exact Or.inl ⟨v, w, a, b, hv, hw, ha, hb, mem_jobPairs.2 ⟨rfl, Or.inl ⟨hg, hx⟩⟩⟩

/-! ### Arithmetic of the pair jobs -/

private theorem vw_lt {n v w : ℕ} (hv : v < n) (hw : w < n) : v * n + w < n * n := by
  have h : (v + 1) * n ≤ n * n := Nat.mul_le_mul_right n hv
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

private theorem jobJ_lt {n v w a b : ℕ} (hv : v < n) (hw : w < n) (ha : a < 3) (hb : b < 3) :
    3 * n ≤ jobJ n v w a b ∧ jobJ n v w a b < bB n := by
  have := vw_lt hv hw
  unfold jobJ bB
  omega

private theorem vw_inj {n v w v' w' : ℕ} (hw : w < n) (hw' : w' < n)
    (h : v * n + w = v' * n + w') : v = v' ∧ w = w' := by
  have hn : 0 < n := by omega
  have h1 : (v * n + w) / n = v := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hw, Nat.zero_add]
  have h2 : (v' * n + w') / n = v' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hw', Nat.zero_add]
  have hv : v = v' := by rw [← h1, ← h2, h]
  subst hv
  omega

private theorem jobJ_inj {n v w a b v' w' a' b' : ℕ} (hw : w < n) (hw' : w' < n)
    (ha : a < 3) (hb : b < 3) (ha' : a' < 3) (hb' : b' < 3)
    (h : jobJ n v w a b = jobJ n v' w' a' b') : v = v' ∧ w = w' ∧ a = a' ∧ b = b' := by
  unfold jobJ at h
  have h1 : v * n + w = v' * n + w' := by omega
  obtain ⟨rfl, rfl⟩ := vw_inj hw hw' h1
  omega

private theorem jobJ_surj {n y : ℕ} (h1 : 3 * n ≤ y) (h2 : y < bB n) :
    ∃ v w a b, v < n ∧ w < n ∧ a < 3 ∧ b < 3 ∧ y = jobJ n v w a b := by
  unfold bB at h2
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at h2
    · exact h
  obtain ⟨q, hq⟩ : ∃ q, q = (y - 3 * n) / 9 := ⟨_, rfl⟩
  have hqn : q < n * n := by omega
  refine ⟨q / n, q % n, (y - 3 * n) % 9 / 3, (y - 3 * n) % 9 % 3, Nat.div_lt_of_lt_mul hqn,
    Nat.mod_lt _ hn, by omega, by omega, ?_⟩
  have h3 : q / n * n + q % n = q := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod q n
  unfold jobJ
  rw [h3]
  omega

/-! ### Well-formedness -/

private theorem Pr_bounds {n : ℕ} {es : List (ℕ × ℕ)} {x y : ℕ} (h : Pr n es x y) :
    x < tot n ∧ y < tot n := by
  have hB : bB n ≤ tot n := by unfold bB tot; omega
  rcases h with h | ⟨hl, ht⟩ | ⟨v, w, a, b, hv, hw, ha, hb, rfl, -, hx⟩
  · unfold bB bL bT tot at *
    omega
  · have hx : x < tot n := by
      unfold Low bB bT tot at *
      omega
    rcases ht with ht | ⟨v, w, a, b, hv, hw, ha, hb, rfl, -⟩
    · exact ⟨hx, ht.2⟩
    · exact ⟨hx, by have := jobJ_lt hv hw ha hb; omega⟩
  · have := jobJ_lt hv hw ha hb
    constructor <;> omega

private theorem Pr_right {n : ℕ} {es : List (ℕ × ℕ)} {x y : ℕ} (h : Pr n es x y) :
    3 * n ≤ y ∧ ¬ (bB n ≤ y ∧ y < bL n) := by
  rcases h with h | ⟨-, ht⟩ | ⟨v, w, a, b, hv, hw, ha, hb, rfl, -, -⟩
  · unfold bB bL bT at *
    omega
  · rcases ht with ht | ⟨v, w, a, b, hv, hw, ha, hb, rfl, -⟩
    · unfold bB bL bT at *
      omega
    · have := jobJ_lt hv hw ha hb
      omega
  · have := jobJ_lt hv hw ha hb
    omega

private theorem Pr_left {n : ℕ} {es : List (ℕ × ℕ)} {x y : ℕ} (h : Pr n es x y) : Low n x := by
  rcases h with h | ⟨hl, -⟩ | ⟨v, w, a, b, hv, hw, ha, hb, rfl, -, hx⟩
  · unfold Low bB bL bT at *
    omega
  · exact hl
  · left
    omega

private theorem Pr_mid {n : ℕ} {es : List (ℕ × ℕ)} {x y : ℕ} (h : Pr n es x y)
    (h1 : bL n ≤ y) (h2 : y < bT n) : bB n ≤ x ∧ x < bL n := by
  rcases h with h | ⟨-, ht⟩ | ⟨v, w, a, b, hv, hw, ha, hb, rfl, -, -⟩
  · exact ⟨h.1, h.2.1⟩
  · rcases ht with ht | ⟨v, w, a, b, hv, hw, ha, hb, rfl, -⟩
    · omega
    · have := jobJ_lt hv hw ha hb
      unfold bB bL at *
      omega
  · have := jobJ_lt hv hw ha hb
    unfold bB bL at *
    omega

private theorem Pr_mid' {n : ℕ} {es : List (ℕ × ℕ)} {y z : ℕ} (h : Pr n es y z)
    (h1 : bL n ≤ y) : Top n es z := by
  rcases h with h | ⟨-, ht⟩ | ⟨v, w, a, b, hv, hw, ha, hb, rfl, -, hx⟩
  · omega
  · exact ht
  · unfold bL at h1
    omega

private theorem Pr_irrefl {n : ℕ} {es : List (ℕ × ℕ)} (x : ℕ) : ¬ Pr n es x x := by
  intro h
  have hr := Pr_right h
  have hl := Pr_left h
  unfold Low at hl
  have hb : bL n ≤ x ∧ x < bT n := by omega
  have := Pr_mid h hb.1 hb.2
  omega

private theorem Pr_trans {n : ℕ} {es : List (ℕ × ℕ)} {x y z : ℕ} (hxy : Pr n es x y)
    (hyz : Pr n es y z) : Pr n es x z := by
  have hr := Pr_right hxy
  have hl := Pr_left hyz
  unfold Low at hl
  have hb : bL n ≤ y ∧ y < bT n := by omega
  have hx := Pr_mid hxy hb.1 hb.2
  have hz := Pr_mid' hyz hb.1
  refine Or.inr (Or.inl ⟨Or.inr ⟨hx.1, ?_⟩, hz⟩)
  have := hx.2
  unfold bL bT at *
  omega

/-! ### No-wait open-shop schedules as parallel-machine schedules -/

private theorem window_image {m n : ℕ} (σ : Fin m → Fin n → ℕ) (j : Fin n) (s : ℕ)
    (hinj : Function.Injective fun k => σ k j)
    (hwindow : ∀ k, s ≤ σ k j ∧ σ k j < s + m) :
    Finset.univ.image (fun k => σ k j) = Finset.Ico s (s + m) := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_Ico.mpr (hwindow k)
  · simp [Finset.card_image_of_injective _ hinj]

private theorem window_hit {m n : ℕ} (σ : Fin m → Fin n → ℕ) (j : Fin n) (s : ℕ)
    (hinj : Function.Injective fun k => σ k j)
    (hwindow : ∀ k, s ≤ σ k j ∧ σ k j < s + m) {t : ℕ} (h1 : s ≤ t) (h2 : t < s + m) :
    ∃ k, σ k j = t := by
  classical
  have ht : t ∈ Finset.univ.image (fun k => σ k j) := by
    rw [window_image σ j s hinj hwindow]
    exact Finset.mem_Ico.mpr ⟨h1, h2⟩
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ht
  exact ⟨k, hk⟩

private theorem noWait_completion_eq {m n : ℕ} (hm : 0 < m)
    (σ : Fin m → Fin n → ℕ) (j : Fin n) (s : ℕ)
    (hinj : Function.Injective fun k => σ k j)
    (hwindow : ∀ k, s ≤ σ k j ∧ σ k j < s + m) :
    Finset.univ.sup (fun k => σ k j + 1) = s + m := by
  obtain ⟨k, hk⟩ := window_hit σ j s hinj hwindow (t := s + m - 1) (by omega) (by omega)
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro k _
    have := (hwindow k).2
    omega
  · have h := Finset.le_sup (f := fun k => σ k j + 1) (Finset.mem_univ k)
    omega

private theorem mul_add_inj {m a b x y : ℕ} (hx : x < m) (hy : y < m)
    (h : m * a + x = m * b + y) : a = b ∧ x = y := by
  have hm : 0 < m := by omega
  have ha : (m * a + x) / m = a := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hx, Nat.zero_add]
  have hb : (m * b + y) / m = b := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hy, Nat.zero_add]
  have hab : a = b := by rw [← ha, ← hb, h]
  subst hab
  exact ⟨rfl, by omega⟩

private theorem add_mod_cancel_left {m k a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (k + a) % m = (k + b) % m) : a = b := by
  have h' : a ≡ b [MOD m] := Nat.ModEq.add_left_cancel' k h
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

private theorem add_mod_cancel_right {m r a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (a + r) % m = (b + r) % m) : a = b := by
  have h' : a ≡ b [MOD m] := Nat.ModEq.add_right_cancel' r h
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

-- The number of earlier jobs with the same start time.
private def rank {N : ℕ} (f : Fin N → ℕ) (j : Fin N) : ℕ :=
  (Finset.univ.filter fun j' => f j' = f j ∧ j' < j).card

private theorem rank_lt {N m : ℕ} (f : Fin N → ℕ)
    (hcap : ∀ u, (Finset.univ.filter fun j => f j = u).card ≤ m) (j : Fin N) :
    rank f j < m := by
  refine lt_of_lt_of_le (Finset.card_lt_card ?_) (hcap (f j))
  refine (Finset.ssubset_iff_of_subset fun j' hj' => ?_).2 ⟨j, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
    exact hj'.1
  · simp
  · simp

private theorem rank_strict {N : ℕ} (f : Fin N → ℕ) {j j' : Fin N} (hf : f j = f j')
    (hlt : j < j') : rank f j < rank f j' := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2 ⟨j, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1.trans hf, hx.2.trans hlt⟩
  · simp [hf, hlt]
  · simp

private theorem rank_inj {N : ℕ} (f : Fin N → ℕ) {j j' : Fin N} (hf : f j = f j')
    (hr : rank f j = rank f j') : j = j' := by
  rcases lt_trichotomy j j' with h | h | h
  · exact absurd hr (rank_strict f hf h).ne
  · exact h
  · exact absurd hr (rank_strict f hf.symm h).ne'

private theorem noWait_iff {m N : ℕ} (B : ℕ) (hm : 0 < m) (A : List (ℕ × ℕ)) :
    (∃ σ : Fin m → Fin N → ℕ, IsUnitOpenShopSchedule m N A σ ∧
      (∀ j, ∃ s, ∀ k, s ≤ σ k j ∧ σ k j < s + m) ∧
      ∑ j, Finset.univ.sup (fun k => σ k j + 1) ≤ m * B) ↔
    ∃ f : Fin N → ℕ, (∀ u, (Finset.univ.filter fun j => f j = u).card ≤ m) ∧
      (∀ i j, UnitFlowShopPrecedenceMakespan.Prec A i j → f i + 1 ≤ f j) ∧
      ∑ j, (f j + 1) ≤ B := by
  classical
  constructor
  · rintro ⟨σ, ⟨hmach, hjob, hprec⟩, hwait, hsum⟩
    choose s hs using hwait
    refine ⟨fun j => s j / m, fun u => ?_, fun i j hij => ?_, ?_⟩
    · have hhit : ∀ j ∈ Finset.univ.filter (fun j => s j / m = u),
          ∃ k, σ k j = u * m + (m - 1) := by
        intro j hj
        rw [Finset.mem_filter] at hj
        have h1 := Nat.div_mul_le_self (s j) m
        have h2 := Nat.lt_div_mul_add (a := s j) hm
        rw [hj.2] at h1 h2
        exact window_hit σ j (s j) (hjob j) (hs j) (by omega) (by omega)
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      choose! g hg using hhit
      calc (Finset.univ.filter fun j => s j / m = u).card
          ≤ (Finset.univ : Finset (Fin m)).card :=
            Finset.card_le_card_of_injOn g (fun _ _ => by simp) fun j hj j' hj' he => by
              have h1 := hg j hj
              have h2 := hg j' hj'
              rw [← he] at h2
              exact hmach (g j) (h1.trans h2.symm)
        _ = m := by simp
    · obtain ⟨k, hk⟩ := window_hit σ i (s i) (hjob i) (hs i) (t := s i + (m - 1))
        (by omega) (by omega)
      obtain ⟨k', hk'⟩ := window_hit σ j (s j) (hjob j) (hs j) (t := s j) le_rfl (by omega)
      have h := hprec i j hij k k'
      rw [hk, hk'] at h
      have h3 : (s i + m) / m ≤ s j / m := Nat.div_le_div_right (by omega)
      rw [Nat.add_div_right _ hm] at h3
      change s i / m + 1 ≤ s j / m
      omega
    · have hC : ∀ j, Finset.univ.sup (fun k => σ k j + 1) = s j + m := fun j =>
        noWait_completion_eq hm σ j (s j) (hjob j) (hs j)
      simp only [hC] at hsum
      have hle : m * ∑ j, (s j / m + 1) ≤ m * B := by
        refine le_trans ?_ hsum
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have := Nat.div_mul_le_self (s j) m
        rw [Nat.mul_add, Nat.mul_comm m (s j / m)]
        omega
      exact Nat.le_of_mul_le_mul_left hle hm
  · rintro ⟨f, hcap, hprec, hsum⟩
    refine ⟨fun k j => m * f j + ((k : ℕ) + rank f j) % m, ⟨fun k j j' h => ?_,
      fun j k k' h => ?_, fun i j hij k k' => ?_⟩,
      fun j => ⟨m * f j, fun k => ⟨Nat.le_add_right _ _,
        Nat.add_lt_add_left (Nat.mod_lt _ hm) _⟩⟩, ?_⟩
    · obtain ⟨h1, h2⟩ := mul_add_inj (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) h
      exact rank_inj f h1 (add_mod_cancel_left (rank_lt f hcap j) (rank_lt f hcap j') h2)
    · obtain ⟨-, h2⟩ := mul_add_inj (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) h
      exact Fin.ext (add_mod_cancel_right k.isLt k'.isLt h2)
    · have h1 := Nat.mod_lt ((k : ℕ) + rank f i) hm
      have h2 := Nat.mul_le_mul_left m (hprec i j hij)
      rw [Nat.mul_add, Nat.mul_one] at h2
      change m * f i + ((k : ℕ) + rank f i) % m + 1 ≤ m * f j + ((k' : ℕ) + rank f j) % m
      omega
    · calc ∑ j, Finset.univ.sup (fun k : Fin m => m * f j + ((k : ℕ) + rank f j) % m + 1)
          ≤ ∑ j, m * (f j + 1) := Finset.sum_le_sum fun j _ => Finset.sup_le fun k _ => by
            have := Nat.mod_lt ((k : ℕ) + rank f j) hm
            rw [Nat.mul_add, Nat.mul_one]
            omega
        _ = m * ∑ j, (f j + 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ m * B := Nat.mul_le_mul_left m hsum

/-! ### The target instance is well formed -/

private theorem procs_pos (n : ℕ) : 0 < procs n := by
  unfold procs
  omega

private theorem wellFormed_oinst (n : ℕ) (es : List (ℕ × ℕ)) : WellFormed (oinst n es) := by
  have htg : ∀ {a b : Fin (oinst n es).2.1.length},
      Relation.TransGen (UnitFlowShopPrecedenceMakespan.Prec (prs n es)) a b →
        Pr n es a.1 b.1 := by
    intro a b hab
    induction hab with
    | single h => exact mem_prs.1 h
    | tail _ h ih => exact Pr_trans ih (mem_prs.1 h)
  refine ⟨procs_pos n, fun job hjob => ?_, fun a ha => ?_, fun j hj => Pr_irrefl _ (htg hj)⟩
  · have := List.eq_of_mem_replicate hjob
    subst this
    exact ⟨List.length_replicate, fun p hp => List.eq_of_mem_replicate hp⟩
  · have h := Pr_bounds (mem_prs.1 ha)
    change a.1 < (List.replicate (tot n) (List.replicate (procs n) 1)).length ∧
      a.2 < (List.replicate (tot n) (List.replicate (procs n) 1)).length
    rw [List.length_replicate]
    exact h

private def FeasN (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  ∃ σ : ℕ → ℕ, (∀ u, ((Finset.range (tot n)).filter fun t => σ t = u).card ≤ procs n) ∧
    (∀ t < tot n, σ t ≤ 2) ∧ ∀ x y, Pr n es x y → σ x + 1 ≤ σ y

private theorem sum_le_of_le_two {α : Type} [Fintype α] (f : α → ℕ) (m : ℕ)
    (hcap : ∀ u, (Finset.univ.filter fun t => f t = u).card ≤ m) (h : ∀ t, f t ≤ 2) :
    ∑ t, f t ≤ 3 * m := by
  have h1 := hcap 1
  have h2 := hcap 2
  rw [Finset.card_filter] at h1 h2
  have he : ∑ t, f t =
      ∑ t, ((if f t = 1 then 1 else 0) + 2 * (if f t = 2 then 1 else 0)) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    have := h t
    split_ifs <;> omega
  rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  omega

private theorem le_two_of_sum_le {α : Type} [Fintype α] (f : α → ℕ) (m : ℕ)
    (hcard : Fintype.card α = 3 * m)
    (hcap : ∀ u, (Finset.univ.filter fun t => f t = u).card ≤ m) (hsum : ∑ t, f t ≤ 3 * m)
    (t₀ : α) : f t₀ ≤ 2 := by
  have h0 := hcap 0
  have h1 := hcap 1
  rw [Finset.card_filter] at h0 h1
  have hpt : ∀ t, min (f t) 2 +
      (2 * (if f t = 0 then 1 else 0) + (if f t = 1 then 1 else 0)) = 2 := by
    intro t
    split_ifs <;> omega
  have hA : ∑ t, min (f t) 2 + (2 * ∑ t, (if f t = 0 then 1 else 0) +
      ∑ t, (if f t = 1 then 1 else 0)) = 2 * (3 * m) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun t _ => hpt t, Finset.sum_const, Finset.card_univ, hcard,
      smul_eq_mul, mul_comm]
  have hB : ∑ t, f t = ∑ t, min (f t) 2 + ∑ t, (f t - min (f t) 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by omega
  have hC : f t₀ - min (f t₀) 2 ≤ ∑ t, (f t - min (f t) 2) :=
    Finset.single_le_sum (f := fun t => f t - min (f t) 2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t₀)
  omega

private def extF {N : ℕ} (f : Fin N → ℕ) (t : ℕ) : ℕ := if h : t < N then f ⟨t, h⟩ else 0

private theorem extF_fin {N : ℕ} (f : Fin N → ℕ) (t : Fin N) : extF f t = f t := by
  simp [extF]

private theorem slots_iff_feasN (n : ℕ) (es : List (ℕ × ℕ)) {N : ℕ} (hN : N = tot n) :
    (∃ f : Fin N → ℕ, (∀ u, (Finset.univ.filter fun j => f j = u).card ≤ procs n) ∧
      (∀ i j, UnitFlowShopPrecedenceMakespan.Prec (prs n es) i j → f i + 1 ≤ f j) ∧
      ∑ j, (f j + 1) ≤ 54 * (n * n) + (18 * n + 6)) ↔ FeasN n es := by
  subst hN
  have hcard : Fintype.card (Fin (tot n)) = 3 * procs n := by
    rw [Fintype.card_fin]
    unfold tot procs
    omega
  have hK : 3 * procs n + 3 * procs n = 54 * (n * n) + (18 * n + 6) := by
    unfold procs
    omega
  have hsum : ∀ f : Fin (tot n) → ℕ, ∑ j, (f j + 1) = ∑ j, f j + 3 * procs n := by
    intro f
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul,
      mul_one]
  have hfilt : ∀ (f : ℕ → ℕ) u, (Finset.univ.filter fun j : Fin (tot n) => f j = u).card =
      ((Finset.range (tot n)).filter fun t => f t = u).card := by
    intro f u
    rw [Finset.card_filter, Finset.card_filter,
      ← Fin.sum_univ_eq_sum_range (fun t => if f t = u then 1 else 0)]
  constructor
  · rintro ⟨f, hcap, hprec, hs⟩
    have hfin : ∀ t, f t ≤ 2 :=
      le_two_of_sum_le f (procs n) hcard hcap (by rw [hsum] at hs; omega)
    refine ⟨extF f, fun u => ?_, fun t ht => ?_, fun x y hxy => ?_⟩
    · exact (hfilt (extF f) u).symm.trans_le (by simpa only [extF_fin] using hcap u)
    · have h := extF_fin f ⟨t, ht⟩
      rw [h]
      exact hfin _
    · obtain ⟨hx, hy⟩ := Pr_bounds hxy
      have h := hprec ⟨x, hx⟩ ⟨y, hy⟩ (mem_prs.2 hxy)
      have ex := extF_fin f ⟨x, hx⟩
      have ey := extF_fin f ⟨y, hy⟩
      rw [ex, ey]
      exact h
  · rintro ⟨σ, hcap, hfin, hprec⟩
    have hc : ∀ u, (Finset.univ.filter fun j : Fin (tot n) => σ j = u).card ≤ procs n :=
      fun u => (hfilt σ u).trans_le (hcap u)
    refine ⟨fun j => σ j, hc, fun i j hij => hprec i j (mem_prs.1 hij), ?_⟩
    rw [hsum]
    have := sum_le_of_le_two (fun j : Fin (tot n) => σ j) (procs n) hc (fun t => hfin t t.isLt)
    omega

private theorem feasible_iff (n : ℕ) (es : List (ℕ × ℕ)) :
    UnitOpenShopNoWaitPrecedenceTotalCompletionFeasible (oinst n es) ↔ FeasN n es :=
  (noWait_iff (54 * (n * n) + (18 * n + 6)) (procs_pos n) (prs n es)).trans
    (slots_iff_feasN n es List.length_replicate)

/-! ### Counting tasks per time slot -/

private theorem count3 (σ : ℕ → ℕ) (s : Finset ℕ) (h : ∀ t ∈ s, σ t ≤ 2) :
    (s.filter fun t => σ t = 0).card + (s.filter fun t => σ t = 1).card +
      (s.filter fun t => σ t = 2).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun t ht => ?_
  have := h t ht
  split_ifs <;> omega

private theorem card_split (p : ℕ → Prop) [DecidablePred p] {a b c : ℕ} (hab : a ≤ b)
    (hbc : b ≤ c) : ((Finset.Ico a c).filter p).card =
      ((Finset.Ico a b).filter p).card + ((Finset.Ico b c).filter p).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Finset.sum_Ico_consecutive _ hab hbc]

private theorem card_const {σ : ℕ → ℕ} {a b c : ℕ} (h : ∀ t, a ≤ t → t < b → σ t = c)
    (u : ℕ) : ((Finset.Ico a b).filter fun t => σ t = u).card = if c = u then b - a else 0 := by
  split_ifs with hc
  · rw [Finset.filter_true_of_mem, Nat.card_Ico]
    intro t ht
    rw [Finset.mem_Ico] at ht
    rw [h t ht.1 ht.2, hc]
  · rw [Finset.filter_false_of_mem, Finset.card_empty]
    intro t ht
    rw [Finset.mem_Ico] at ht
    rw [h t ht.1 ht.2]
    exact hc

private theorem card_none {σ : ℕ → ℕ} {a b u : ℕ} (h : ∀ t, a ≤ t → t < b → σ t ≠ u) :
    ((Finset.Ico a b).filter fun t => σ t = u).card = 0 := by
  rw [Finset.filter_false_of_mem, Finset.card_empty]
  intro t ht
  rw [Finset.mem_Ico] at ht
  exact h t ht.1 ht.2

private theorem card_slots (n : ℕ) (σ : ℕ → ℕ) (u : ℕ) :
    ((Finset.range (tot n)).filter fun t => σ t = u).card =
      ((Finset.Ico 0 (3 * n)).filter fun t => σ t = u).card +
      ((Finset.Ico (3 * n) (bB n)).filter fun t => σ t = u).card +
      ((Finset.Ico (bB n) (bL n)).filter fun t => σ t = u).card +
      ((Finset.Ico (bL n) (bT n)).filter fun t => σ t = u).card +
      ((Finset.Ico (bT n) (tot n)).filter fun t => σ t = u).card := by
  have h1 : 3 * n ≤ bB n := by unfold bB; omega
  have h2 : bB n ≤ bL n := by unfold bB bL; omega
  have h3 : bL n ≤ bT n := by unfold bL bT; omega
  have h4 : bT n ≤ tot n := by unfold bT tot; omega
  rw [Finset.range_eq_Ico, card_split _ (Nat.zero_le _) (h1.trans (h2.trans (h3.trans h4))),
    card_split _ h1 (h2.trans (h3.trans h4)), card_split _ h2 (h3.trans h4),
    card_split _ h3 h4]
  omega

/-! ### From a schedule to a 3-coloring -/

private theorem gadj_ne {es : List (ℕ × ℕ)} {v w a b : ℕ} (h : gadj es v w a b = true) :
    w ≠ v := by
  unfold gadj at h
  split_ifs at h <;> simp_all

private theorem colorable_of_feasN {n : ℕ} {es : List (ℕ × ℕ)} (hf : FeasN n es) :
    (edgeGraph n es).Colorable 3 := by
  obtain ⟨σ, hcap, hfin, hprec⟩ := hf
  have o1 : 3 * n ≤ bB n := by unfold bB; omega
  have o2 : bB n < bL n := by unfold bB bL; omega
  have o3 : bL n < bT n := by unfold bL bT; omega
  have o4 : bT n < tot n := by unfold bT tot; omega
  have hlowB : ∀ t, bB n ≤ t → t < bT n → Low n t := fun t h1 h2 => Or.inr ⟨h1, h2⟩
  have htopT : ∀ t, bT n ≤ t → t < tot n → Top n es t := fun t h1 h2 => Or.inl ⟨h1, h2⟩
  have hz := hprec (bL n) (bT n) (Or.inr (Or.inl ⟨hlowB _ (by omega) o3, htopT _ le_rfl o4⟩))
  have hxy := hprec (bB n) (bL n) (Or.inl ⟨le_rfl, o2, le_rfl, o3⟩)
  have hz2 := hfin (bT n) o4
  have s1 : σ (bL n) = 1 := by omega
  -- pinned blocks
  have p0 : ∀ t, bB n ≤ t → t < bL n → σ t = 0 := by
    intro t h1 h2
    have := hprec t (bL n) (Or.inl ⟨h1, h2, le_rfl, o3⟩)
    omega
  have p1 : ∀ t, bL n ≤ t → t < bT n → σ t = 1 := by
    intro t h1 h2
    have := hprec (bB n) t (Or.inl ⟨le_rfl, o2, h1, h2⟩)
    have := hprec t (bT n) (Or.inr (Or.inl ⟨hlowB _ (by omega) h2, htopT _ le_rfl o4⟩))
    omega
  have p2 : ∀ t, bT n ≤ t → t < tot n → σ t = 2 := by
    intro t h1 h2
    have := hprec (bL n) t (Or.inr (Or.inl ⟨hlowB _ (by omega) o3, htopT _ h1 h2⟩))
    have := hfin t h2
    omega
  have pv : ∀ t, 0 ≤ t → t < 3 * n → σ t ≠ 2 := by
    intro t _ h2
    have := hprec t (bT n) (Or.inr (Or.inl ⟨Or.inl h2, htopT _ le_rfl o4⟩))
    omega
  have pp : ∀ t, 3 * n ≤ t → t < bB n → σ t ≠ 0 := by
    intro t h1 h2
    obtain ⟨v, w, a, b, hv, hw, ha, hb, rfl⟩ := jobJ_surj h1 h2
    cases hg : gadj es v w a b
    · have := hprec (bL n) _ (Or.inr (Or.inl ⟨hlowB _ (by omega) o3,
        Or.inr ⟨v, w, a, b, hv, hw, ha, hb, rfl, hg⟩⟩))
      omega
    · have := hprec (3 * v + a) _ (Or.inr (Or.inr ⟨v, w, a, b, hv, hw, ha, hb, rfl, hg,
        Or.inl rfl⟩))
      omega
  -- counting
  have hbound : ∀ t ∈ Finset.range (tot n), σ t ≤ 2 := fun t ht =>
    hfin t (Finset.mem_range.1 ht)
  have htot := count3 σ _ hbound
  rw [Finset.card_range] at htot
  have c0 := hcap 0
  have c1 := hcap 1
  have c2 := hcap 2
  have e0 := card_slots n σ 0
  have e2 := card_slots n σ 2
  rw [card_none pp, card_const p0, card_const p1, card_const p2] at e0
  rw [card_none pv, card_const p0, card_const p1, card_const p2] at e2
  simp only [↓reduceIte, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, one_ne_zero,
    OfNat.one_ne_ofNat] at e0 e2
  have hpairs := count3 σ (Finset.Ico (3 * n) (bB n)) (fun t ht => by
    rw [Finset.mem_Ico] at ht
    exact hfin t (by omega))
  rw [card_none pp, Nat.card_Ico] at hpairs
  set V0 := (Finset.Ico 0 (3 * n)).filter fun t => σ t = 0 with hV0
  set P1 := (Finset.Ico (3 * n) (bB n)).filter fun t => σ t = 1 with hP1
  have hV0c : V0.card = n := by unfold tot procs bB bL bT at *; omega
  have hP1c : P1.card = n * n - n := by unfold tot procs bB bL bT at *; omega
  have memV0 : ∀ g, g < 3 * n → σ g = 0 → g ∈ V0 := fun g h1 h2 =>
    Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨Nat.zero_le _, h1⟩, h2⟩
  let cond : ℕ × ℕ → Prop := fun p => gadj es (p.1 / 3) (p.2 / 3) (p.1 % 3) (p.2 % 3) = true
  have hsub : P1 ⊆ (V0.offDiag.filter cond).image
      fun p => jobJ n (p.1 / 3) (p.2 / 3) (p.1 % 3) (p.2 % 3) := by
    intro y hy
    rw [hP1, Finset.mem_filter, Finset.mem_Ico] at hy
    obtain ⟨⟨h1, h2⟩, hσ⟩ := hy
    obtain ⟨v, w, a, b, hv, hw, ha, hb, rfl⟩ := jobJ_surj h1 h2
    cases hg : gadj es v w a b
    · have := hprec (bL n) _ (Or.inr (Or.inl ⟨hlowB _ (by omega) o3,
        Or.inr ⟨v, w, a, b, hv, hw, ha, hb, rfl, hg⟩⟩))
      omega
    · have hx := hprec (3 * v + a) _ (Or.inr (Or.inr ⟨v, w, a, b, hv, hw, ha, hb, rfl, hg,
        Or.inl rfl⟩))
      have hy := hprec (3 * w + b) _ (Or.inr (Or.inr ⟨v, w, a, b, hv, hw, ha, hb, rfl, hg,
        Or.inr rfl⟩))
      have hne := gadj_ne hg
      have e1 : (3 * v + a) / 3 = v := by omega
      have e2 : (3 * w + b) / 3 = w := by omega
      have e3 : (3 * v + a) % 3 = a := by omega
      have e4 : (3 * w + b) % 3 = b := by omega
      rw [Finset.mem_image]
      refine ⟨(3 * v + a, 3 * w + b), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_offDiag]
        refine ⟨⟨memV0 (3 * v + a) (by omega) (by omega), memV0 (3 * w + b) (by omega)
          (by omega), by omega⟩, ?_⟩
        change gadj es ((3 * v + a) / 3) ((3 * w + b) / 3) ((3 * v + a) % 3)
          ((3 * w + b) % 3) = true
        rw [e1, e2, e3, e4]
        exact hg
      · simp only [e1, e2, e3, e4]
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hoff : V0.offDiag.card = n * n - n := by rw [Finset.offDiag_card, hV0c]
  have hall : ∀ p ∈ V0.offDiag, cond p := by
    apply Finset.filter_card_eq
    have := Finset.card_le_card (Finset.filter_subset cond V0.offDiag)
    omega
  have hdiff : ∀ g ∈ V0, ∀ h ∈ V0, g ≠ h → g / 3 ≠ h / 3 ∧
      (g % 3 ≠ h % 3 ∨ adj es (g / 3) (h / 3) = false) := by
    intro g hg h hh hne
    have hc : cond (g, h) := hall (g, h) (Finset.mem_offDiag.2 ⟨hg, hh, hne⟩)
    change gadj es (g / 3) (h / 3) (g % 3) (h % 3) = true at hc
    refine ⟨fun he => gadj_ne hc he.symm, ?_⟩
    unfold gadj at hc
    by_cases hm : g % 3 = h % 3
    · simp only [hm, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      exact Or.inr hc.2
    · exact Or.inl hm
  have hinj : Set.InjOn (fun g => g / 3) V0 := by
    intro g hg h hh he
    by_contra hne
    exact (hdiff g hg h hh hne).1 he
  have himg : V0.image (fun g => g / 3) = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨g, hg, rfl⟩ := hv
      rw [hV0, Finset.mem_filter, Finset.mem_Ico] at hg
      rw [Finset.mem_range]
      omega
    · rw [Finset.card_image_of_injOn hinj, hV0c, Finset.card_range]
  have hex : ∀ v : Fin n, ∃ g, g ∈ V0 ∧ g / 3 = v := by
    intro v
    have : (v : ℕ) ∈ V0.image (fun g => g / 3) := by
      rw [himg, Finset.mem_range]
      exact v.isLt
    rw [Finset.mem_image] at this
    exact this
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => ⟨Classical.choose (hex v) % 3, Nat.mod_lt _ (by norm_num)⟩) ?_⟩
  intro v w hvw heq
  rw [edgeGraph, SimpleGraph.fromRel_adj] at hvw
  obtain ⟨hne, hr⟩ := hvw
  obtain ⟨hgv, hgv'⟩ := Classical.choose_spec (hex v)
  obtain ⟨hgw, hgw'⟩ := Classical.choose_spec (hex w)
  have hm : Classical.choose (hex v) % 3 = Classical.choose (hex w) % 3 := congrArg Fin.val heq
  have hgne : Classical.choose (hex v) ≠ Classical.choose (hex w) := by
    intro h
    apply hne
    apply Fin.ext
    rw [← hgv', ← hgw', h]
  obtain ⟨-, h2⟩ := hdiff _ hgv _ hgw hgne
  rw [hgv', hgw'] at h2
  rcases h2 with h2 | h2
  · exact h2 hm
  · simp only [adj, decide_eq_false_iff_not, not_or] at h2
    rcases hr with hr | hr
    · exact h2.1 hr
    · exact h2.2 hr

/-! ### From a 3-coloring to a schedule -/

private def sched (n : ℕ) (c : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t < 3 * n then (if c (t / 3) = t % 3 then 0 else 1)
  else if t < bB n then
    (if ∃ v < n, ∃ w < n, w ≠ v ∧ t = jobJ n v w (c v) (c w) then 1 else 2)
  else if t < bL n then 0 else if t < bT n then 1 else 2

private theorem card_diag (c : ℕ → ℕ) (hc : ∀ v, c v < 3) (k : ℕ) :
    ((Finset.Ico 0 (3 * k)).filter fun t => c (t / 3) = t % 3).card = k := by
  have he : ((Finset.Ico 0 (3 * k)).filter fun t => c (t / 3) = t % 3) =
      (Finset.range k).image fun v => 3 * v + c v := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨-, ht⟩, h⟩
      refine ⟨t / 3, by omega, ?_⟩
      rw [h]
      omega
    · rintro ⟨v, hv, rfl⟩
      have h3 := hc v
      have e1 : (3 * v + c v) / 3 = v := by omega
      have e2 : (3 * v + c v) % 3 = c v := by omega
      refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
      rw [e1, e2]
  rw [he, Finset.card_image_of_injOn, Finset.card_range]
  intro v _ w _ h
  have := hc v
  have := hc w
  simp only at h
  omega

private theorem feasN_of_colorable {n : ℕ} {es : List (ℕ × ℕ)}
    (hcol : (edgeGraph n es).Colorable 3) : FeasN n es := by
  obtain ⟨C⟩ := hcol
  let c : ℕ → ℕ := fun v => if h : v < n then (C ⟨v, h⟩ : ℕ) else 0
  have hc3 : ∀ v, c v < 3 := by
    intro v
    simp only [c]
    split
    · exact (C _).isLt
    · norm_num
  have hprop : ∀ v w, v < n → w < n → w ≠ v → adj es v w = true → c v ≠ c w := by
    intro v w hv hw hne ha
    have hadj : (edgeGraph n es).Adj ⟨v, hv⟩ ⟨w, hw⟩ := by
      rw [edgeGraph, SimpleGraph.fromRel_adj]
      refine ⟨fun h => hne (congrArg Fin.val h).symm, ?_⟩
      simpa [adj] using ha
    have h := C.valid hadj
    simp only [c, hv, hw, ↓reduceDIte]
    exact fun he => h (Fin.ext he)
  have hgc : ∀ v w, v < n → w < n → w ≠ v → gadj es v w (c v) (c w) = true := by
    intro v w hv hw hne
    unfold gadj
    split_ifs with he
    · cases ha : adj es v w
      · simp [hne]
      · exact absurd he (hprop v w hv hw hne ha)
    · simp [hne]
  have o1 : 3 * n ≤ bB n := by unfold bB; omega
  have o2 : bB n < bL n := by unfold bB bL; omega
  have o3 : bL n < bT n := by unfold bL bT; omega
  have o4 : bT n < tot n := by unfold bT tot; omega
  set σ := sched n c with hσ
  have sv : ∀ t, t < 3 * n → σ t = if c (t / 3) = t % 3 then 0 else 1 := by
    intro t ht
    simp only [hσ, sched, ht, ↓reduceIte]
  have sp : ∀ t, 3 * n ≤ t → t < bB n → σ t =
      if ∃ v < n, ∃ w < n, w ≠ v ∧ t = jobJ n v w (c v) (c w) then 1 else 2 := by
    intro t h1 h2
    simp only [hσ, sched, show ¬ t < 3 * n by omega, h2, ↓reduceIte]
  have s0 : ∀ t, bB n ≤ t → t < bL n → σ t = 0 := by
    intro t h1 h2
    simp only [hσ, sched, show ¬ t < 3 * n by omega, show ¬ t < bB n by omega, h2, ↓reduceIte]
  have s1 : ∀ t, bL n ≤ t → t < bT n → σ t = 1 := by
    intro t h1 h2
    simp only [hσ, sched, show ¬ t < 3 * n by omega, show ¬ t < bB n by omega,
      show ¬ t < bL n by omega, h2, ↓reduceIte]
  have s2 : ∀ t, bT n ≤ t → σ t = 2 := by
    intro t h1
    simp only [hσ, sched, show ¬ t < 3 * n by omega, show ¬ t < bB n by omega,
      show ¬ t < bL n by omega, show ¬ t < bT n by omega, ↓reduceIte]
  have hle2 : ∀ t, σ t ≤ 2 := by
    intro t
    simp only [hσ, sched]
    split_ifs <;> omega
  have slow : ∀ x, Low n x → σ x ≤ 1 := by
    rintro x (hx | ⟨h1, h2⟩)
    · rw [sv x hx]
      split_ifs <;> omega
    · by_cases h : x < bL n
      · rw [s0 x h1 h]; omega
      · rw [s1 x (by omega) h2]
  have stop : ∀ y, Top n es y → σ y = 2 := by
    rintro y (⟨h1, -⟩ | ⟨v, w, a, b, hv, hw, ha, hb, rfl, hg⟩)
    · exact s2 y h1
    · obtain ⟨j1, j2⟩ := jobJ_lt hv hw ha hb
      rw [sp _ j1 j2]
      split_ifs with hex
      · obtain ⟨v', hv', w', hw', hne, he⟩ := hex
        obtain ⟨rfl, rfl, rfl, rfl⟩ := jobJ_inj hw hw' ha hb (hc3 _) (hc3 _) he
        rw [hgc v w hv hw hne] at hg
        exact Bool.noConfusion hg
      · rfl
  refine ⟨σ, fun u => ?_, fun t _ => hle2 t, fun x y hxy => ?_⟩
  · -- the slot counts
    have hV : ∀ t ∈ Finset.Ico 0 (3 * n), (σ t = 0 ↔ c (t / 3) = t % 3) := by
      intro t ht
      rw [Finset.mem_Ico] at ht
      rw [sv t ht.2]
      split_ifs with h <;> simp [h]
    have hV0 : ((Finset.Ico 0 (3 * n)).filter fun t => σ t = 0).card = n := by
      rw [Finset.filter_congr hV, card_diag c hc3]
    have hV2 : ((Finset.Ico 0 (3 * n)).filter fun t => σ t = 2).card = 0 := by
      apply card_none
      intro t _ ht
      rw [sv t ht]
      split_ifs <;> omega
    have hV1 := count3 σ (Finset.Ico 0 (3 * n)) (fun t _ => hle2 t)
    rw [hV0, hV2, Nat.card_Ico] at hV1
    have hP0 : ((Finset.Ico (3 * n) (bB n)).filter fun t => σ t = 0).card = 0 := by
      apply card_none
      intro t h1 h2
      rw [sp t h1 h2]
      split_ifs <;> omega
    have hP1 : ((Finset.Ico (3 * n) (bB n)).filter fun t => σ t = 1) =
        (Finset.range n).offDiag.image fun p => jobJ n p.1 p.2 (c p.1) (c p.2) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_offDiag,
        Finset.mem_range]
      constructor
      · rintro ⟨⟨h1, h2⟩, hs⟩
        rw [sp y h1 h2] at hs
        by_cases hex : ∃ v < n, ∃ w < n, w ≠ v ∧ y = jobJ n v w (c v) (c w)
        · obtain ⟨v, hv, w, hw, hne, rfl⟩ := hex
          exact ⟨(v, w), ⟨hv, hw, Ne.symm hne⟩, rfl⟩
        · simp [hex] at hs
      · rintro ⟨⟨v, w⟩, ⟨hv, hw, hne⟩, rfl⟩
        obtain ⟨j1, j2⟩ := jobJ_lt hv hw (hc3 v) (hc3 w)
        refine ⟨⟨j1, j2⟩, ?_⟩
        rw [sp _ j1 j2]
        split_ifs with hex
        · rfl
        · exact absurd ⟨v, hv, w, hw, Ne.symm hne, rfl⟩ hex
    have hP1c : ((Finset.Ico (3 * n) (bB n)).filter fun t => σ t = 1).card = n * n - n := by
      rw [hP1, Finset.card_image_of_injOn, Finset.offDiag_card, Finset.card_range]
      rintro ⟨v, w⟩ hp ⟨v', w'⟩ hp' he
      simp only [Finset.mem_coe, Finset.mem_offDiag, Finset.mem_range] at hp hp'
      obtain ⟨rfl, rfl, -, -⟩ := jobJ_inj hp.2.1 hp'.2.1 (hc3 _) (hc3 _) (hc3 _) (hc3 _) he
      rfl
    have e0 := card_slots n σ 0
    have e1 := card_slots n σ 1
    rw [hV0, hP0, card_const s0, card_const s1, card_const (fun t h1 _ => s2 t h1)] at e0
    rw [hP1c, card_const s0, card_const s1, card_const (fun t h1 _ => s2 t h1)] at e1
    simp only [↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, zero_ne_one,
      OfNat.ofNat_ne_one] at e0 e1
    have htot := count3 σ (Finset.range (tot n)) (fun t _ => hle2 t)
    rw [Finset.card_range] at htot
    have hsq := Nat.le_mul_self n
    rcases Nat.lt_or_ge u 3 with hu | hu
    · interval_cases u
      · unfold tot procs bB bL bT at *; omega
      · unfold tot procs bB bL bT at *; omega
      · unfold tot procs bB bL bT at *; omega
    · rw [Finset.filter_false_of_mem, Finset.card_empty]
      · exact Nat.zero_le _
      · intro t _
        have := hle2 t
        omega
  · rcases hxy with ⟨h1, h2, h3, h4⟩ | ⟨hl, ht⟩ | ⟨v, w, a, b, hv, hw, ha, hb, rfl, hg, hx⟩
    · rw [s0 x h1 h2, s1 y h3 h4]
    · rw [stop y ht]
      have := slow x hl
      omega
    · have hxl : σ x ≤ 1 := slow x (Or.inl (by omega))
      obtain ⟨j1, j2⟩ := jobJ_lt hv hw ha hb
      rw [sp _ j1 j2]
      split_ifs with hex
      · obtain ⟨v', hv', w', hw', -, he⟩ := hex
        obtain ⟨rfl, rfl, ha', hb'⟩ := jobJ_inj hw hw' ha hb (hc3 _) (hc3 _) he
        have hx0 : σ x = 0 := by
          rcases hx with rfl | rfl
          · have e1 : (3 * v + a) / 3 = v := by omega
            have e2 : (3 * v + a) % 3 = a := by omega
            rw [sv _ (by omega), e1, e2, ha']
            simp
          · have e1 : (3 * w + b) / 3 = w := by omega
            have e2 : (3 * w + b) % 3 = b := by omega
            rw [sv _ (by omega), e1, e2, hb']
            simp
        omega
      · omega

private theorem decision_bitEncode (i : UnitFlowShopPrecedenceMakespanInstance) :
    unitOpenShopNoWaitPrecedenceTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitOpenShopNoWaitPrecedenceTotalCompletionFeasible i := by
  simp [unitOpenShopNoWaitPrecedenceTotalCompletionDec, bitDecode_bitEncode]

private theorem target_iff (n : ℕ) (es : List (ℕ × ℕ)) :
    unitOpenShopNoWaitPrecedenceTotalCompletionDec (bitEncode (oinst n es)) = true ↔
      (edgeGraph n es).Colorable 3 := by
  rw [decision_bitEncode, and_iff_right (wellFormed_oinst n es), feasible_iff]
  exact ⟨colorable_of_feasN, feasN_of_colorable⟩

private def noInst : UnitFlowShopPrecedenceMakespanInstance := (0, [], [], 0)

private theorem dec_noInst :
    unitOpenShopNoWaitPrecedenceTotalCompletionDec (bitEncode noInst) = false := by
  rw [Bool.eq_false_iff, ne_eq, decision_bitEncode]
  rintro ⟨⟨h, -⟩, -⟩
  exact absurd h (lt_irrefl 0)

/-! ### Bounded loops and reading graphs -/

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyIter {f : Bits → Bits} (hf : IsPolyTime f) (c : ℕ)
    (h : ∀ x, (f x).length ≤ x.length + c) :
    IsPolyTime (fun x => f^[(bitEncode x).length + 1] x) :=
  IsPolyTime.iterate hf (3 * c) fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := h x
    omega

-- Delete one bit of the reserve for each bit emitted.
private def trim (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem trim_run (a b : Bits) (k : ℕ) (hk : a.length ≤ k) :
    afterFrame (trim^[k] (delimit a ++ b)) = b.drop a.length := by
  induction a generalizing b k with
  | nil =>
    rw [iterate_fixed (show trim (delimit [] ++ b) = delimit [] ++ b by simp [trim])]
    simp
  | cons x a ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [iterate_succ_apply, show trim (delimit (x :: a) ++ b) = delimit a ++ b.tail by
        simp [trim], ih _ _ (by simpa using hk)]
      simp

private theorem polyDrop {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (b x).drop (a x).length) := by
  have ht : IsPolyTime trim := polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := polyIter ht 1 fun s => by
    have := length_frames s
    unfold trim
    split
    · omega
    simp only [List.length_append, length_delimit, List.length_tail]
    omega
  convert ((polyPack ha hb).comp hi).comp polyAfterFrame using 2 with x
  exact (trim_run _ _ _ (by
    rw [length_bitEncode_bits, List.length_append, length_delimit]
    omega)).symm

private def unary (i : ℕ) : Bits := List.replicate i false

private def collect (f : Bits → Bits) (n : ℕ) (x : Bits) : Bits :=
  (List.range n).flatMap fun i => f (delimit (unary i) ++ x)

-- The state stores a unary countdown, the unchanged context, a reserve and the output.
private def state (c x p a : Bits) : Bits := delimit c ++ (delimit x ++ (delimit p ++ a))

private def step (f : Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let x := firstFrame (afterFrame s)
  let p := firstFrame (afterFrame (afterFrame s))
  let a := afterFrame (afterFrame (afterFrame s))
  let y := f (delimit c.tail ++ x)
  if c.isEmpty then s else
    if decide (y.length ≤ p.length) then state c.tail x (p.drop y.length) (y ++ a) else s

private theorem polyStep {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (step f) := by
  have hc := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hp := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hy := (polyPack hc hx).comp hf
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyIte ((polyPair hp hy).comp polyLengthLe)
      (polyPack hc (polyPack hx (polyPack (polyDrop hy hp) (polyAppend hy ha)))) polyId)

private theorem length_step (f : Bits → Bits) (s : Bits) :
    (step f s).length ≤ s.length + 3 := by
  have := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  simp only [step, decide_eq_true_eq]
  split
  · omega
  split
  · simp only [state, List.length_append, length_delimit, List.length_tail, List.length_drop]
    omega
  · omega

private def output (s : Bits) := afterFrame (afterFrame (afterFrame s))

private theorem step_run (f : Bits → Bits) (x : Bits) (m : ℕ) (n k : ℕ) (p a : Bits)
    (hf : ∀ i < n, (f (delimit (unary i) ++ x)).length ≤ m)
    (hp : n * m ≤ p.length) (hk : n ≤ k) :
    output ((step f)^[k] (state (unary n) x p a)) = collect f n x ++ a := by
  induction n generalizing k p a with
  | zero =>
    rw [iterate_fixed (show step f (state (unary 0) x p a) = state (unary 0) x p a by
      simp [step, state, unary])]
    simp [output, state, collect]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      let y := f (delimit (unary n) ++ x)
      have hy : y.length ≤ m := hf n (by omega)
      rw [Nat.succ_mul] at hp
      have h : y.length ≤ p.length := by omega
      have hs : step f (state (unary (n + 1)) x p a) =
          state (unary n) x (p.drop y.length) (y ++ a) := by
        rw [show unary (n + 1) = false :: unary n from List.replicate_succ]
        simp [step, state, ← show y = f (delimit (unary n) ++ x) from rfl, h]
      rw [iterate_succ_apply, hs, ih _ _ _ (fun i hi => hf i (by omega))
        (by rw [List.length_drop]; omega) (by omega)]
      simp [collect, List.range_succ, y]

private theorem polyCollect {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => collect f (firstFrame s).length (afterFrame s)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let r := Polynomial.X * q.comp (Polynomial.X + 1)
  have hu : IsPolyTime (fun x : Bits => unary x.length) := by
    simpa [unary] using polySize Polynomial.X
  have hinit := polyPack (polyFirstFrame.comp hu)
    (polyPack polyAfterFrame (polyPack (polySize r) (polyConst [])))
  have hi := polyIter (polyStep hf) 3 (length_step f)
  convert (hinit.comp hi).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
    using 2 with s
  symm
  have hs := length_frames s
  refine (step_run f (afterFrame s) (q.eval (s.length + 1)) (firstFrame s).length
    _ (unary (r.eval s.length)) [] ?_ ?_ ?_).trans (List.append_nil _)
  · intro i hi
    apply (hq _).trans
    apply TM2Composition.eval_mono
    simp only [List.length_append, length_delimit, unary, List.length_replicate]
    omega
  · simp only [unary, List.length_replicate, r, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ (by omega)
  · simp only [length_bitEncode_bits, List.length_append, length_delimit, unary,
      List.length_replicate, comp_apply]
    omega

private theorem polyNumber : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  let c := PolynomialEncoding.UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

/-! ### Reading the unary graph format -/

-- Reframe the unary graph as a count followed by a list of pairs of unary words.
private def readBit : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [true, false])
  | none, false => (some false, [false])
  | some false, true => (some false, [true, true, true, false])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, false])
  | some true, false => (some false, [false])

private def readGraph := scan readBit (fun _ => [])

private def rawPair (e : ℕ × ℕ) : Bits := delimit (unary e.1) ++ unary e.2

private def rawEdges (es : List (ℕ × ℕ)) : Bits := ((es.map rawPair).map delimit).flatten

private theorem readSecond (v : ℕ) (r : Bits) :
    readGraph (some true) (List.replicate v true ++ false :: r) =
      delimit (unary v) ++ readGraph (some false) r := by
  induction v with
  | zero => rfl
  | succ v ih =>
    unfold readGraph unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

private theorem readPair (u v : ℕ) (r : Bits) :
    readGraph (some false) (List.replicate u true ++ false ::
      (List.replicate v true ++ false :: r)) =
      delimit (rawPair (u, v)) ++ readGraph (some false) r := by
  induction u with
  | zero => exact congrArg (fun l => true :: false :: l) (readSecond v r)
  | succ u ih =>
    unfold readGraph rawPair unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

private theorem read_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    readGraph none (encodeE n es) = delimit (unary n) ++ rawEdges es := by
  induction n with
  | zero =>
    suffices h : readGraph (some false) (es.flatMap fun e =>
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
        rawEdges es from congrArg (false :: ·) h
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨u, v⟩ := e
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [readPair, ih]
      rfl
  | succ n ih =>
    unfold encodeE readGraph unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

/-! ### Checking the unary graph format -/

-- `none`: inside a number that ends a pair (or the vertex count); `some false`: between pairs
-- (accepting); `some true`: inside the first number of a pair.
private def fmtStep : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [])
  | none, false => (some false, [])
  | some _, true => (some true, [])
  | some _, false => (none, [])

private def fmtFin (q : Option Bool) : Bits := [q == some false]

private def fmt (x : Bits) : Bool := (scan fmtStep fmtFin none x).headD false

private theorem scan_fmt_cons (q : Option Bool) (b : Bool) (x : Bits) :
    scan fmtStep fmtFin q (b :: x) = scan fmtStep fmtFin (fmtStep q b).1 x := by
  rw [scan]
  rcases q with _ | _ | _ <;> cases b <;> rfl

private theorem edgeBits_cons (u v : ℕ) (es : List (ℕ × ℕ)) :
    edgeBits ((u, v) :: es) =
      List.replicate u true ++ false :: (List.replicate v true ++ false :: edgeBits es) := by
  simp [edgeBits]

private def Good : Option Bool → Bits → Prop
  | none, x => ∃ v es, x = List.replicate v true ++ false :: edgeBits es
  | some false, x => ∃ es, x = edgeBits es
  | some true, x => ∃ u v es,
      x = List.replicate u true ++ false :: (List.replicate v true ++ false :: edgeBits es)

private theorem fmt_sound : ∀ (x : Bits) (q : Option Bool),
    (scan fmtStep fmtFin q x).headD false = true → Good q x
  | [], q, h => by
    rcases q with _ | _ | _
    · simp [scan, fmtFin] at h
    · exact ⟨[], rfl⟩
    · simp [scan, fmtFin] at h
  | b :: x, q, h => by
    rw [scan_fmt_cons] at h
    have ih := fmt_sound x _ h
    rcases q with _ | _ | _ <;> cases b <;> simp only [fmtStep, Good] at ih ⊢
    · obtain ⟨es, rfl⟩ := ih
      exact ⟨0, es, rfl⟩
    · obtain ⟨v, es, rfl⟩ := ih
      exact ⟨v + 1, es, rfl⟩
    · obtain ⟨v, es, rfl⟩ := ih
      exact ⟨(0, v) :: es, by rw [edgeBits_cons]; rfl⟩
    · obtain ⟨u, v, es, rfl⟩ := ih
      exact ⟨(u + 1, v) :: es, by rw [edgeBits_cons]; rfl⟩
    · obtain ⟨v, es, rfl⟩ := ih
      exact ⟨0, v, es, rfl⟩
    · obtain ⟨u, v, es, rfl⟩ := ih
      exact ⟨u + 1, v, es, rfl⟩

private theorem scan_fmt_last (v : ℕ) (r : Bits) :
    scan fmtStep fmtFin none (List.replicate v true ++ false :: r) =
      scan fmtStep fmtFin (some false) r := by
  induction v with
  | zero => exact scan_fmt_cons _ _ _
  | succ v ih => rw [List.replicate_succ, List.cons_append, scan_fmt_cons]; exact ih

private theorem scan_fmt_first (u : ℕ) (r : Bits) : ∀ c : Bool,
    scan fmtStep fmtFin (some c) (List.replicate u true ++ false :: r) =
      scan fmtStep fmtFin none r := by
  induction u with
  | zero => intro c; exact scan_fmt_cons _ _ _
  | succ u ih => intro c; rw [List.replicate_succ, List.cons_append, scan_fmt_cons]; exact ih true

private theorem scan_fmt_edgeBits (es : List (ℕ × ℕ)) :
    scan fmtStep fmtFin (some false) (edgeBits es) = [true] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    rw [edgeBits_cons, scan_fmt_first, scan_fmt_last, ih]

private theorem fmt_encodeE (n : ℕ) (es : List (ℕ × ℕ)) : fmt (encodeE n es) = true := by
  rw [fmt, encodeE_eq, scan_fmt_last, scan_fmt_edgeBits]
  rfl

private theorem encodeE_of_fmt {x : Bits} (h : fmt x = true) : ∃ n es, x = encodeE n es := by
  obtain ⟨n, es, rfl⟩ := fmt_sound x none h
  exact ⟨n, es, rfl⟩

/-! ### Checking the endpoint bounds -/

private def inRange (c b : Bits) : Bool :=
  !decide (c.length ≤ (firstFrame b).length) && !decide (c.length ≤ (afterFrame b).length)

private def valid (x : Bits) : Bool :=
  fmt x && allF inRange (firstFrame (readGraph none x)) (afterFrame (readGraph none x))

private theorem valid_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    valid (encodeE n es) = true ↔ ∀ e ∈ es, e.1 < n ∧ e.2 < n := by
  simp only [valid, fmt_encodeE, read_encodeE, firstFrame_delimit, afterFrame_delimit,
    Bool.true_and, allF, rawEdges, undelimitBlocks_flatten_delimit, List.all_map,
    List.all_eq_true, Function.comp_apply, inRange, rawPair, unary, List.length_replicate,
    Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_le]

private def equalSize (x y : Bits) : Bool :=
  decide (x.length ≤ y.length) && decide (y.length ≤ x.length)

private theorem polyEqualSize {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => equalSize (a s) (b s)) :=
  IsPolyTime.combine Bool.and ((polyPair hb ha).comp polyLengthLe)
    ((polyPair ha hb).comp polyLengthLe)

private def sameEdge (c b : Bits) : Bool :=
  (equalSize (firstFrame c) (firstFrame b) && equalSize (afterFrame c) (afterFrame b)) ||
  (equalSize (firstFrame c) (afterFrame b) && equalSize (afterFrame c) (firstFrame b))

private theorem polySameEdge :
    IsPolyTime (fun s => sameEdge (firstFrame s) (afterFrame s)) := by
  have hu := polyFirstFrame.comp polyFirstFrame
  have hv := polyFirstFrame.comp polyAfterFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  exact IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.and (polyEqualSize hu ha) (polyEqualSize hv hb))
    (IsPolyTime.combine Bool.and (polyEqualSize hu hb) (polyEqualSize hv ha))

private theorem hasEdge (u v : ℕ) (es : List (ℕ × ℕ)) :
    anyF sameEdge (rawPair (u, v)) (rawEdges es) = adj es u v := by
  rw [Bool.eq_iff_iff, adj, decide_eq_true_iff]
  simp only [anyF, rawEdges, undelimitBlocks_flatten_delimit, List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨b, ⟨⟨i, j⟩, he, rfl⟩, h⟩
    simp only [sameEdge, rawPair, firstFrame_delimit, afterFrame_delimit, equalSize, unary,
      List.length_replicate, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · left
      rwa [show u = i by omega, show v = j by omega]
    · right
      rwa [show v = i by omega, show u = j by omega]
  · rintro (h | h)
    · exact ⟨_, ⟨_, h, rfl⟩, by simp [sameEdge, equalSize]⟩
    · exact ⟨_, ⟨_, h, rfl⟩, by simp [sameEdge, rawPair, equalSize]⟩

private theorem encode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  change (((xs ++ ys).map bitEncode).map delimit).flatten = _
  rw [List.map_append, List.map_append, List.flatten_append]
  rfl


/-! ### Emitting the target instance -/

private theorem length_unary (i : ℕ) : (unary i).length = i := List.length_replicate

private theorem firstFrame_delimit' (p : Bits) : firstFrame (delimit p) = p := by
  simpa using firstFrame_delimit p []

private theorem encode_flatMap {α β : Type} [BitstringEncoding β] (l : List α)
    (g : α → List β) : bitEncode (l.flatMap g) = l.flatMap fun a => bitEncode (g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, encode_append, ih, List.flatMap_cons]

private theorem encode_map {α β : Type} [BitstringEncoding β] (l : List α) (g : α → β) :
    bitEncode (l.map g) = l.flatMap fun a => delimit (bitEncode (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.flatMap_cons, ← ih]
    rfl

private theorem length_collect (f : Bits → Bits) (n : ℕ) (x : Bits) (c : ℕ)
    (h : ∀ i, (f (delimit (unary i) ++ x)).length = c) : (collect f n x).length = n * c := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    simp only [collect, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append] at ih ⊢
    rw [ih, h, Nat.succ_mul]

-- The arc from vertex `|a|` to vertex `|b|`.
private def arcBits (a b : Bits) : Bits :=
  delimit (delimit (bitEncode a.length) ++ bitEncode b.length)

private theorem polyArcBits {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => arcBits (a s) (b s)) :=
  (polyPack (ha.comp polyNumber) (hb.comp polyNumber)).comp polyDelimit

private def rep (c : ℕ) (a : Bits → Bits) (s : Bits) : Bits := (List.replicate c (a s)).flatten

private theorem polyRep (c : ℕ) {a : Bits → Bits} (ha : IsPolyTime a) : IsPolyTime (rep c a) := by
  induction c with
  | zero => exact polyConst []
  | succ c ih => exact polyAppend ha ih

private theorem length_rep (c : ℕ) (a : Bits → Bits) (s : Bits) :
    (rep c a s).length = c * (a s).length := by
  induction c with
  | zero => simp [rep]
  | succ c ih =>
    simp only [rep, List.replicate_succ, List.flatten_cons, List.length_append] at ih ⊢
    rw [ih, Nat.succ_mul, Nat.add_comm]

-- `|a s|` copies of `b s`.
private def mulF (a b : Bits → Bits) (s : Bits) : Bits :=
  collect (fun t => b (afterFrame t)) (a s).length s

private theorem polyMulF {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (mulF a b) := by
  have h := (polyPack ha polyId).comp (polyCollect (polyAfterFrame.comp hb))
  unfold mulF
  simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using h

private theorem length_mulF (a b : Bits → Bits) (s : Bits) :
    (mulF a b s).length = (a s).length * (b s).length :=
  length_collect _ _ _ _ fun i => by rw [afterFrame_delimit]


/-! ### Emitting the target instance

The base context is `delimit (unary n) ++ rawEdges es`. A loop over `j` puts `delimit (unary j)`
in front of the current context. -/

private theorem polyLoopB {b f : Bits → Bits} (hb : IsPolyTime b) (hf : IsPolyTime f) :
    IsPolyTime (fun s => collect f (b s).length s) := by
  have h := (polyPack hb polyId).comp (polyCollect hf)
  simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using h

private theorem encode_pair (x y : ℕ) : bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y :=
  rfl

private theorem encode_two (p q : ℕ × ℕ) :
    bitEncode [p, q] = delimit (bitEncode p) ++ delimit (bitEncode q) := by
  change (([p, q].map bitEncode).map delimit).flatten = _
  simp

private theorem equalSize_unary (a b : ℕ) : equalSize (unary a) (unary b) = decide (a = b) := by
  rw [Bool.eq_iff_iff]
  simp only [equalSize, length_unary, Bool.and_eq_true, decide_eq_true_eq]
  omega

-- `a·n² + b·n + c` for the base context.
private def quad (a b c : ℕ) (s : Bits) : Bits :=
  rep a (mulF firstFrame firstFrame) s ++ (rep b firstFrame s ++ unary c)

private theorem polyQuad (a b c : ℕ) : IsPolyTime (quad a b c) := by
  change IsPolyTime fun s => rep a (mulF firstFrame firstFrame) s ++ (rep b firstFrame s ++ unary c)
  exact polyAppend (polyRep a (polyMulF polyFirstFrame polyFirstFrame))
    (polyAppend (polyRep b polyFirstFrame) (polyConst _))

private theorem length_quad (a b c n : ℕ) (r : Bits) :
    (quad a b c (delimit (unary n) ++ r)).length = a * (n * n) + (b * n + c) := by
  simp only [quad, List.length_append, length_rep, length_mulF, firstFrame_delimit, length_unary]

-- The pairs `(x, |Y r|)` for every `x` with `Low n x`, where `Base r` is the base context.
private def topEmit (Y Base : Bits → Bits) (r : Bits) : Bits :=
  collect (fun t => arcBits (firstFrame t) (Y (afterFrame t)))
      (rep 3 (fun r => firstFrame (Base r)) r).length r ++
    collect (fun t => arcBits (quad 9 3 0 (Base (afterFrame t)) ++ firstFrame t) (Y (afterFrame t)))
      (quad 17 4 2 (Base r)).length r

private theorem polyTopEmit {Y Base : Bits → Bits} (hY : IsPolyTime Y) (hB : IsPolyTime Base) :
    IsPolyTime (topEmit Y Base) := by
  change IsPolyTime fun r => collect (fun t => arcBits (firstFrame t) (Y (afterFrame t)))
      (rep 3 (fun r => firstFrame (Base r)) r).length r ++
    collect (fun t => arcBits (quad 9 3 0 (Base (afterFrame t)) ++ firstFrame t) (Y (afterFrame t)))
      (quad 17 4 2 (Base r)).length r
  exact polyAppend
    (polyLoopB (polyRep 3 (hB.comp polyFirstFrame))
      (polyArcBits polyFirstFrame (polyAfterFrame.comp hY)))
    (polyLoopB (hB.comp (polyQuad 17 4 2))
      (polyArcBits (polyAppend ((polyAfterFrame.comp hB).comp (polyQuad 9 3 0)) polyFirstFrame)
        (polyAfterFrame.comp hY)))

private theorem topEmit_eq (Y Base : Bits → Bits) (r rest : Bits) (n y : ℕ)
    (hB : Base r = delimit (unary n) ++ rest) (hY : (Y r).length = y) :
    topEmit Y Base r = bitEncode (topPreds n y) := by
  rw [topEmit, topPreds, encode_append, encode_map, encode_map]
  simp only [collect, afterFrame_delimit, firstFrame_delimit, hB, length_rep, length_unary,
    length_quad, arcBits, List.length_append, hY, encode_pair, bB, Nat.add_zero]

-- The context `r` is `delimit (unary w) ++ (delimit (unary v) ++ base)`.
private def vF (r : Bits) : Bits := firstFrame (afterFrame r)

private def baseF (r : Bits) : Bits := afterFrame (afterFrame r)

private theorem polyVF : IsPolyTime vF := polyAfterFrame.comp polyFirstFrame

private theorem polyBaseF : IsPolyTime baseF := polyAfterFrame.comp polyAfterFrame

private def jF (a b : ℕ) (r : Bits) : Bits :=
  rep 3 (fun r => firstFrame (baseF r)) r ++
    (rep 9 (fun r => mulF vF (fun r => firstFrame (baseF r)) r ++ firstFrame r) r ++
      unary (3 * a + b))

private theorem polyJF (a b : ℕ) : IsPolyTime (jF a b) := by
  change IsPolyTime fun r => rep 3 (fun r => firstFrame (baseF r)) r ++
    (rep 9 (fun r => mulF vF (fun r => firstFrame (baseF r)) r ++ firstFrame r) r ++
      unary (3 * a + b))
  exact polyAppend (polyRep 3 (polyBaseF.comp polyFirstFrame))
    (polyAppend (polyRep 9 (polyAppend (polyMulF polyVF (polyBaseF.comp polyFirstFrame))
      polyFirstFrame)) (polyConst _))

private def gF (a : ℕ) (r : Bits) : Bits := rep 3 vF r ++ unary a

private def hF (b : ℕ) (r : Bits) : Bits := rep 3 firstFrame r ++ unary b

private def gadjF (a b : ℕ) (r : Bits) : Bool :=
  if a = b then !equalSize (firstFrame r) (vF r) &&
    !anyF sameEdge (delimit (vF r) ++ firstFrame r) (afterFrame (baseF r))
  else !equalSize (firstFrame r) (vF r)

private theorem polyGadjF (a b : ℕ) : IsPolyTime (gadjF a b) := by
  have hne : IsPolyTime fun r : Bits => !equalSize (firstFrame r) (vF r) :=
    polyNotB (polyEqualSize polyFirstFrame polyVF)
  by_cases h : a = b
  · have he : gadjF a b = fun r => !equalSize (firstFrame r) (vF r) &&
        !anyF sameEdge (delimit (vF r) ++ firstFrame r) (afterFrame (baseF r)) :=
      funext fun r => by simp only [gadjF, h, ↓reduceIte]
    rw [he]
    exact IsPolyTime.combine Bool.and hne (polyNotB (polyAnyF polySameEdge
      (polyPack polyVF polyFirstFrame) (polyBaseF.comp polyAfterFrame)))
  · have he : gadjF a b = fun r => !equalSize (firstFrame r) (vF r) :=
      funext fun r => by simp only [gadjF, h, ↓reduceIte]
    rw [he]
    exact hne

private def jobEmit (a b : ℕ) (r : Bits) : Bits :=
  if gadjF a b r then arcBits (gF a r) (jF a b r) ++ arcBits (hF b r) (jF a b r)
  else topEmit (jF a b) baseF r

private theorem polyJobEmit (a b : ℕ) : IsPolyTime (jobEmit a b) := by
  have hg : IsPolyTime (gF a) := polyAppend (polyRep 3 polyVF) (polyConst _)
  have hh : IsPolyTime (hF b) := polyAppend (polyRep 3 polyFirstFrame) (polyConst _)
  exact polyIte (polyGadjF a b)
    (polyAppend (polyArcBits hg (polyJF a b)) (polyArcBits hh (polyJF a b)))
    (polyTopEmit (polyJF a b) polyBaseF)

private theorem jobEmit_eq (n v w a b : ℕ) (es : List (ℕ × ℕ)) :
    jobEmit a b (delimit (unary w) ++ (delimit (unary v) ++ (delimit (unary n) ++ rawEdges es))) =
      bitEncode (jobPairs n es v w a b) := by
  have hg : gadjF a b (delimit (unary w) ++ (delimit (unary v) ++
      (delimit (unary n) ++ rawEdges es))) = gadj es v w a b := by
    have h := hasEdge v w es
    unfold rawPair at h
    simp only [gadjF, gadj, vF, baseF, firstFrame_delimit, afterFrame_delimit, equalSize_unary, h]
  have hJ : (jF a b (delimit (unary w) ++ (delimit (unary v) ++
      (delimit (unary n) ++ rawEdges es)))).length = jobJ n v w a b := by
    simp only [jF, jobJ, vF, baseF, List.length_append, length_rep, length_mulF,
      firstFrame_delimit, afterFrame_delimit, length_unary]
  unfold jobEmit jobPairs
  rw [hg]
  cases gadj es v w a b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact topEmit_eq _ _ _ (rawEdges es) n _ (by simp only [baseF, afterFrame_delimit]) hJ
  · simp only [↓reduceIte]
    rw [encode_two, arcBits, arcBits, hJ]
    simp only [gF, hF, vF, List.length_append, length_rep, firstFrame_delimit,
      afterFrame_delimit, length_unary, encode_pair]

private def catL (L : List (Bits → Bits)) (s : Bits) : Bits := (L.map fun f => f s).flatten

private theorem polyCatL : ∀ L : List (Bits → Bits), (∀ f ∈ L, IsPolyTime f) →
    IsPolyTime (catL L)
  | [], _ => polyConst []
  | f :: L, h => polyAppend (h f (by simp)) (polyCatL L fun g hg => h g (List.mem_cons_of_mem _ hg))

private def pairF (s : Bits) : Bits :=
  collect (fun r => collect (catL (abList.map fun p => jobEmit p.1 p.2))
    (firstFrame (afterFrame r)).length r) (firstFrame s).length s

private def topF (s : Bits) : Bits :=
  collect (topEmit (fun r => quad 26 7 2 (afterFrame r) ++ firstFrame r) afterFrame)
    (quad 1 2 1 s).length s

private def blockF (s : Bits) : Bits :=
  collect (fun r => collect (fun t => arcBits
      (quad 9 3 0 (afterFrame (afterFrame t)) ++ firstFrame (afterFrame t))
      (quad 18 5 1 (afterFrame (afterFrame t)) ++ firstFrame t))
    (quad 8 2 1 (afterFrame r)).length r) (quad 9 2 1 s).length s
-- `tot n` jobs, each listing `procs n` unit operations.
private def jobsF (s : Bits) : Bits :=
  collect (fun t => delimit (collect (fun _ => delimit (bitEncode (1 : ℕ)))
    (quad 9 3 1 (afterFrame t)).length t)) (quad 27 9 3 s).length s

private def convert (s : Bits) : Bits :=
  delimit (bitEncode (quad 9 3 1 s).length) ++
    (delimit (jobsF s) ++
      (delimit (pairF s ++ (topF s ++ blockF s)) ++
        bitEncode (mulF (quad 9 3 1) (quad 54 18 6) s).length))

private theorem polyConvert : IsPolyTime convert := by
  have hjobs : ∀ f ∈ abList.map (fun p => jobEmit p.1 p.2), IsPolyTime f := by
    intro f hf
    rw [List.mem_map] at hf
    obtain ⟨p, -, rfl⟩ := hf
    exact polyJobEmit p.1 p.2
  have hpair : IsPolyTime pairF := by
    have h := polyLoopB polyFirstFrame
      (polyLoopB (polyAfterFrame.comp polyFirstFrame) (polyCatL _ hjobs))
    exact h
  have htop : IsPolyTime topF := polyLoopB (polyQuad 1 2 1)
    (polyTopEmit (polyAppend (polyAfterFrame.comp (polyQuad 26 7 2)) polyFirstFrame)
      polyAfterFrame)
  have hblock : IsPolyTime blockF := polyLoopB (polyQuad 9 2 1)
    (polyLoopB (polyAfterFrame.comp (polyQuad 8 2 1))
      (polyArcBits
        (polyAppend ((polyAfterFrame.comp polyAfterFrame).comp (polyQuad 9 3 0))
          (polyAfterFrame.comp polyFirstFrame))
        (polyAppend ((polyAfterFrame.comp polyAfterFrame).comp (polyQuad 18 5 1))
          polyFirstFrame)))
  have hjobsF : IsPolyTime jobsF := by
    have h := polyLoopB (polyQuad 27 9 3)
      ((polyLoopB (polyAfterFrame.comp (polyQuad 9 3 1))
        (polyConst (delimit (bitEncode (1 : ℕ))))).comp polyDelimit)
    exact h
  exact polyPack ((polyQuad 9 3 1).comp polyNumber)
    (polyPack hjobsF
      (polyPack (polyAppend hpair (polyAppend htop hblock))
        ((polyMulF (polyQuad 9 3 1) (polyQuad 54 18 6)).comp polyNumber)))

/-! #### The emitted string -/

private theorem encode_replicate {α : Type} [BitstringEncoding α] (T : ℕ) (a : α) (s : Bits) :
    bitEncode (List.replicate T a) = collect (fun _ => delimit (bitEncode a)) T s := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [List.replicate_succ', encode_append, ih, collect, collect, List.range_succ,
      List.flatMap_append]
    rfl

private theorem collect_congr {f g : Bits → Bits} (c : ℕ) (s : Bits)
    (h : ∀ i, f (delimit (unary i) ++ s) = g (delimit (unary i) ++ s)) :
    collect f c s = collect g c s :=
  congrArg (fun φ => (List.range c).flatMap φ) (funext h)

private theorem jobsF_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    jobsF (delimit (unary n) ++ rawEdges es) =
      bitEncode (List.replicate (tot n) (List.replicate (procs n) (1 : ℕ))) := by
  rw [encode_replicate (tot n) _ (delimit (unary n) ++ rawEdges es), jobsF, length_quad]
  refine collect_congr _ _ fun i => ?_
  rw [afterFrame_delimit, length_quad,
    encode_replicate (procs n) (1 : ℕ) (delimit (unary i) ++ (delimit (unary n) ++ rawEdges es))]
  rfl

private theorem pairF_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    pairF (delimit (unary n) ++ rawEdges es) = bitEncode (pairPart n es) := by
  rw [pairF, pairPart, encode_flatMap, firstFrame_delimit, length_unary, collect]
  refine congrArg (fun g => (List.range _).flatMap g) (funext fun v => ?_)
  rw [encode_flatMap, afterFrame_delimit, firstFrame_delimit, length_unary, collect]
  refine congrArg (fun g => (List.range _).flatMap g) (funext fun w => ?_)
  simp only [catL, abList, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_cons, List.flatMap_nil, encode_append, jobEmit_eq]
  rfl

private theorem topF_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    topF (delimit (unary n) ++ rawEdges es) = bitEncode (topPart n) := by
  rw [topF, topPart, encode_flatMap, length_quad, collect]
  refine congrArg (fun g => (List.range _).flatMap g) (funext fun j => ?_)
  refine topEmit_eq _ _ _ (rawEdges es) n _ (afterFrame_delimit _ _) ?_
  simp only [afterFrame_delimit, firstFrame_delimit, List.length_append, length_quad,
    length_unary, bT]

private theorem blockF_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    blockF (delimit (unary n) ++ rawEdges es) = bitEncode (blockPart n) := by
  rw [blockF, blockPart, encode_flatMap, length_quad, collect]
  refine congrArg (fun g => (List.range _).flatMap g) (funext fun a => ?_)
  rw [encode_map, afterFrame_delimit, length_quad, collect]
  refine congrArg (fun g => (List.range _).flatMap g) (funext fun b => ?_)
  simp only [arcBits, afterFrame_delimit, firstFrame_delimit, List.length_append, length_quad,
    length_unary, encode_pair, bB, bL, Nat.add_zero]

private theorem convert_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    convert (delimit (unary n) ++ rawEdges es) = bitEncode (oinst n es) := by
  have ht : bitEncode (oinst n es) = delimit (bitEncode (procs n)) ++
      (delimit (bitEncode (List.replicate (tot n) (List.replicate (procs n) (1 : ℕ)))) ++
        (delimit (bitEncode (prs n es)) ++
          bitEncode (procs n * (54 * (n * n) + (18 * n + 6))))) :=
    rfl
  rw [ht, convert, prs, encode_append, encode_append, pairF_eq, topF_eq, blockF_eq, jobsF_eq]
  simp only [length_mulF, length_quad]
  rfl

/-! ### The reduction -/

private def reduce (x : Bits) : Bits :=
  if valid x then convert (readGraph none x) else bitEncode noInst

private theorem polyReduce : IsPolyTime reduce := by
  have hread : IsPolyTime (readGraph none) := polyScan readBit (fun _ => []) none
  have hfmt : IsPolyTime fmt := polyHead (polyScan fmtStep fmtFin none)
  have h₁ := (polyPair (polyAfterFrame.comp polyFirstFrame) polyFirstFrame).comp polyLengthLe
  have h₂ := (polyPair (polyAfterFrame.comp polyAfterFrame) polyFirstFrame).comp polyLengthLe
  have hin : IsPolyTime fun s => inRange (firstFrame s) (afterFrame s) :=
    IsPolyTime.combine Bool.and (polyNotB h₁) (polyNotB h₂)
  have hvalid : IsPolyTime valid := IsPolyTime.combine Bool.and hfmt
    (polyAllF hin (hread.comp polyFirstFrame) (hread.comp polyAfterFrame))
  exact polyIte hvalid (hread.comp polyConvert) (polyConst _)

private theorem reduce_correct (x : Bits) :
    col3Dec x = unitOpenShopNoWaitPrecedenceTotalCompletionDec (reduce x) := by
  cases hf : fmt x with
  | false =>
    have hv : valid x = false := by simp [valid, hf]
    simp only [reduce, hv, Bool.false_eq_true, ↓reduceIte]
    rw [dec_noInst, Bool.eq_false_iff, ne_eq]
    simp only [col3Dec, decide_eq_true_eq]
    rintro ⟨n, es, rfl, -⟩
    exact absurd (fmt_encodeE n es) (by simp [hf])
  | true =>
    obtain ⟨n, es, rfl⟩ := encodeE_of_fmt hf
    by_cases hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n
    · simp only [reduce, (valid_encodeE n es).2 hb, ↓reduceIte]
      rw [read_encodeE, convert_eq, Bool.eq_iff_iff, target_iff, col3Dec_encodeE_eq_true,
        and_iff_right hb]
    · have hv : valid (encodeE n es) = false := by
        simpa using mt (valid_encodeE n es).1 hb
      simp only [reduce, hv, Bool.false_eq_true, ↓reduceIte]
      rw [dec_noInst, Bool.eq_false_iff, ne_eq, col3Dec_encodeE_eq_true]
      exact fun h => hb h.1


end Helpers

/-- **SAT reduces to NO-WAIT OPEN SHOP O|p_ij=1;prec;no-wait|ΣC_i.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification (strongly NP-hard),
citing Lenstra and Rinnooy Kan (1978). For the membership certificate see
`UnitOpenShopNoWaitPrecedenceTotalCompletionMemNP.lean`, line 442. -/
public theorem satDec_polyManyOneRed_unitOpenShopNoWaitPrecedenceTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitOpenShopNoWaitPrecedenceTotalCompletionDec
    := ⟨fun x => reduce (Cslib.Complexity.Karp.reduceCol x),
    Cslib.Complexity.Karp.isPolyTime_reduceCol.comp polyReduce,
    fun x => (Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol x).trans (reduce_correct _)⟩

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceTotalCompletion
