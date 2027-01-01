/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.SandpileTermination

/-!
# Sandpile stabilization and least action

Legal stabilizations have the same endpoint, length and toppling counts. The counts are
coordinatewise least among nonnegative firing vectors satisfying the strict degree bounds.
Stabilizing before adding more chips does not change the final stabilization.
-/

open Matrix MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted

namespace MathlibExt.Dynamics.AbelianSandpileWanted

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (s : V) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)

local notation "Site" => {v : V // v ≠ s}
local notation "Δ" => reducedLaplacian G s
local notation "rule" => abelianSandpile G s hconn hcard

/-- On a finite connected simple graph with at least two vertices and sink $s$, a legal run
from a nonnegative chip configuration $c$ follows a finite list of non-sink vertices in order.
The empty list leaves $c$ unchanged. Each step topples a vertex with at least its degree in
chips, sending one chip to each neighbour and discarding any chip sent to the sink. The last
configuration need not be stable. -/
public inductive TopplingRun (c : SandpileConfig s) : List Site → SandpileConfig s → Prop where
  | nil : TopplingRun c [] c
  | snoc {xs : List Site} {d : SandpileConfig s} (run : TopplingRun c xs d)
      (v : {w : Site // IsUnstable G s d w}) :
      TopplingRun c (xs ++ [v.val]) ((rule).val d v)

local notation "Run" => TopplingRun G s hconn hcard

private theorem exists_stable_run (c : SandpileConfig s) :
    ∃ d xs, Run c xs d ∧ ∀ v, ¬ IsUnstable G s d v := by
  classical
  let step (d : SandpileConfig s) :=
    if h : ∃ v, IsUnstable G s d v then (rule).val d ⟨h.choose, h.choose_spec⟩ else d
  let f (n : ℕ) := step^[n] c
  have legal (n : ℕ) (h : ∃ v, IsUnstable G s (f n) v) :
      IsLegalToppling G s hconn hcard (f n) (f (n + 1)) := by
    rw [show f (n + 1) = step (f n) from Function.iterate_succ_apply' step n c]
    refine ⟨⟨h.choose, h.choose_spec⟩, ?_⟩
    simp only [step, dite_eq_left h]
  obtain ⟨k, _, hk, hs⟩ := (sandpile_finite_termination G s hconn hcard f).2 (fun n _ => legal n)
  have runPrefix (m : ℕ) (hm : m ≤ k) : ∃ xs, Run c xs (f m) := by
    induction m with
    | zero => exact ⟨[], .nil⟩
    | succ m ih =>
      obtain ⟨xs, hxs⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨v, hv⟩ := hk m hm
      rw [← hv]
      exact ⟨_, hxs.snoc v⟩
  obtain ⟨xs, hxs⟩ := runPrefix k le_rfl
  exact ⟨f k, xs, hxs, hs⟩

variable {G s hconn hcard} {c d e : SandpileConfig s} {xs ys : List {v : V // v ≠ s}}

private theorem TopplingRun.balance (h : Run c xs d) (i : Site) :
    (d i : ℤ) = (c i : ℤ) - (Δ *ᵥ fun j => (xs.count j : ℤ)) i := by
  induction h with
  | nil => simp [mulVec, dotProduct]
  | @snoc xs d _ v ih =>
    have symm : (Δ).IsSymm := by
      rw [reducedLaplacian_eq_lapMatrix_submatrix]
      exact (G.isSymm_lapMatrix ℤ).submatrix _
    have add : (fun j => ((xs ++ [v.val]).count j : ℤ)) =
        (fun j => (xs.count j : ℤ)) + Pi.single v.val (1 : ℤ) := by
      funext j
      by_cases hj : v.val = j
      · subst j; simp [List.count_append]
      · simp [List.count_append, hj, Ne.symm hj]
    rw [(rule).property d v i, ih, add, mulVec_add, mulVec_single, Pi.add_apply,
      symm.apply i v.val, sub_sub]
    simp

private theorem TopplingRun.least (h : Run c xs d) (hs : ∀ i, ¬ IsUnstable G s d i) :
    IsLeast {w : SandpileConfig s | ∀ i, (c i : ℤ) - (Δ *ᵥ fun j => (w j : ℤ)) i < G.degree i}
      (fun i => xs.count i) := by
  constructor
  · intro i
    rw [← h.balance i]
    exact_mod_cast lt_of_not_ge (hs i)
  intro w hw
  clear hs
  induction h with
  | nil => intro i; simp
  | @snoc xs d run v ih =>
    intro i
    simp only [List.count_append, List.count_singleton, beq_iff_eq]
    split_ifs with hi
    · subst i
      -- At a saturated coordinate the off-diagonal entries can only lower the product.
      by_contra! he
      have heq : xs.count v.val = w v.val := le_antisymm (ih _) (Nat.le_of_lt_succ he)
      have cmp : (Δ *ᵥ fun j => (w j : ℤ)) v.val ≤ (Δ *ᵥ fun j => (xs.count j : ℤ)) v.val := by
        apply Finset.sum_le_sum
        intro j _
        change Δ v.val j * (w j : ℤ) ≤ Δ v.val j * (xs.count j : ℤ)
        by_cases hj : v.val = j
        · subst j; rw [heq]
        have hne : v.val.val ≠ j.val := fun h => hj (Subtype.ext h)
        apply mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr (ih j))
        simp only [reducedLaplacian, laplacianInt, of_apply, hne, ite_false]
        split <;> decide
      have hu : G.degree v.val.val ≤ d v.val := v.property
      have hb := run.balance v.val
      have hwv := hw v.val
      omega
    · simpa using ih i

private theorem TopplingRun.unique (h : Run c xs d) (hs : ∀ i, ¬ IsUnstable G s d i)
    (h' : Run c ys e) (hs' : ∀ i, ¬ IsUnstable G s e i) :
    d = e ∧ (∀ i, xs.count i = ys.count i) ∧ xs.length = ys.length := by
  have heq := (h.least hs).unique (h'.least hs')
  have counts : ∀ i, xs.count i = ys.count i := congrFun heq
  refine ⟨?_, counts, (List.perm_iff_count.mpr counts).length_eq⟩
  funext i
  apply Nat.cast_injective (R := ℤ)
  rw [h.balance i, h'.balance i]
  simp only [counts]

private theorem TopplingRun.add (h : Run c xs d) (a : SandpileConfig s) :
    Run (c + a) xs (d + a) := by
  induction h with
  | nil => exact .nil
  | @snoc xs d _ v ih =>
    let u : {w : Site // IsUnstable G s (d + a) w} :=
      ⟨v.val, le_trans v.property (Nat.le_add_right _ _)⟩
    have heq : (rule).val d v + a = (rule).val (d + a) u := by
      funext i
      apply Nat.cast_injective (R := ℤ)
      rw [Pi.add_apply, Nat.cast_add, (rule).property, (rule).property, Pi.add_apply, Nat.cast_add]
      change (d i : ℤ) - Δ v.val i + a i = (d i : ℤ) + a i - Δ v.val i
      omega
    rw [heq]
    exact ih.snoc u

private theorem TopplingRun.append (h : Run c xs d) (h' : Run d ys e) :
    Run c (xs ++ ys) e := by
  induction h' with
  | nil => simpa using h
  | snoc _ v ih => rw [← List.append_assoc]; exact ih.snoc v

variable (G s hconn hcard)

/-- **Abelian confluence and odometer invariance of sandpile stabilization.** On a finite
connected simple graph with at least two vertices and sink $s$, every nonnegative chip
configuration $c$ on the non-sink vertices admits a legal run to a stable configuration
$\operatorname{stab}(c)$, with fewer chips than the degree at each vertex. All such runs
have the same endpoint, length and vector $u$ of occurrence counts. With $\Delta_s$ the
reduced Laplacian, $\operatorname{stab}(c) = c - \Delta_s u$, and $u$ is coordinatewise least
among nonnegative integer vectors $w$ with $c - \Delta_s w < \deg_G$ at every non-sink vertex,
even if some resulting entries are negative. For any nonnegative configuration $a$,
$\operatorname{stab}(\operatorname{stab}(c) + a) = \operatorname{stab}(c + a)$.

Source: [D. Dhar, *Self-organized critical state of sandpile automaton models* (pp. 1613–1616)
(not read; unverified)][dhar1990sandpile]; [A. Björner, L. Lovász and P. W. Shor, *Chip-firing
games on graphs* (Lemma 2.1) (not read; unverified)][bjorner1991chipfiring]; [C. J. Klivans,
*The Mathematics of Chip-Firing* (Chapter 2, Theorem 2.2.2 and Section 2.6)
(not read; unverified)][klivans2018chipfiring]. -/
public theorem sandpile_abelian_confluence_and_odometer :
    ∃ stab : SandpileConfig s → SandpileConfig s,
      (∀ c, ∃ xs, Run c xs (stab c) ∧ (∀ i, ¬ IsUnstable G s (stab c) i) ∧
        (∀ ys d, Run c ys d → (∀ i, ¬ IsUnstable G s d i) →
          stab c = d ∧ (∀ i, xs.count i = ys.count i) ∧ xs.length = ys.length) ∧
        (∀ i, (stab c i : ℤ) = (c i : ℤ) - (Δ *ᵥ fun j => (xs.count j : ℤ)) i) ∧
        IsLeast {w : SandpileConfig s | ∀ i,
          (c i : ℤ) - (Δ *ᵥ fun j => (w j : ℤ)) i < G.degree i} (fun i => xs.count i)) ∧
      ∀ c a, stab (stab c + a) = stab (c + a) := by
  choose stab seq run stable using exists_stable_run G s hconn hcard
  refine ⟨stab, fun c => ⟨seq c, run c, stable c, fun _ _ => (run c).unique (stable c),
    (run c).balance, (run c).least (stable c)⟩, fun c a => ?_⟩
  have h := ((run c).add a).append (run (stab c + a))
  exact (h.unique (stable _) (run (c + a)) (stable _)).1

end MathlibExt.Dynamics.AbelianSandpileWanted
