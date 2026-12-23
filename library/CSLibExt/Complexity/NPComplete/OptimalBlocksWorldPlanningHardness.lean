/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OptimalBlocksWorldPlanningDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to OPTIMAL BLOCKS-WORLD PLANNING

This module proves `satDec_polyManyOneRed_optimalBlocksWorldPlanning`: SAT
(`Cslib.CookLevin.satDec`) has a polynomial-time many-one reduction to OPTIMAL BLOCKS-WORLD PLANNING
(`optimalBlocksWorldPlanningDec`).

INSTANCE: an initial state and a completely specified goal state of the same finite set of blocks,
and an integer `L > 0`.
QUESTION: does some plan of at most `L` moves lead from the initial state to the goal state?

Every block sits on the table or on one other block, and at most one block sits on each block. A
move takes a block with nothing on it, either from another block to the table or from any place onto
another block with nothing on it. A state of the blocks `0, …, n - 1` is written as a list of `n`
numbers: entry `b` is `0` if block `b` is on the table and `d + 1` if it is on block `d`. In a
well-formed instance both lists describe such stacks, without cycles. Instances are encoded as bit
strings by `MetaMathlibExt.BitstringEncoding`, and a bit string that does not encode a well-formed
instance is a no-instance.

The reduction is derived here. The source of the problem is recorded in
`CSLibExt.Complexity.NPComplete.OptimalBlocksWorldPlanningDefs`. Membership in NP is proved in
`CSLibExt.Complexity.NPComplete.OptimalBlocksWorldPlanningOptimalBlocksWorldPlanningMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OptimalBlocksWorldPlanning

/-! ### Plans and the order of their moves -/

-- The list `m` of the blocks moved by a plan, in order. A block that changes its place is in `m`.
-- The first move of a block comes after the first move of the block initially on top of it. If a
-- block moves, then so does the block on top of it in the goal, and if that one moves only once,
-- it does so after the first move of the block below it.
private theorem move_order {N : ℕ} {G : State N} (ps : List (State N)) (I : State N)
    (hc : (I :: ps).IsChain Move) (hg : (I :: ps).getLast (List.cons_ne_nil _ _) = G) :
    ∃ m : List (Fin N), m.length = ps.length ∧ (∀ b, I b ≠ G b → b ∈ m) ∧
      (∀ a b, I a = some b → b ∈ m → m.idxOf a < m.idxOf b) ∧
      ∀ b d, G b = some d → d ∈ m → b ∈ m ∧ (m.count b ≤ 1 → m.idxOf d < m.idxOf b) := by
  induction ps generalizing I with
  | nil => exact ⟨[], rfl, fun b h => (h (congrFun hg b)).elim, by simp, by simp⟩
  | cons s ps ih =>
    obtain ⟨⟨c, clear, step⟩, hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨m, hl, hm, hI, hG⟩ := ih s hc (by simpa using hg)
    -- The move of `c` leaves the other blocks in place and nothing on `c`.
    have keep (b : Fin N) (hb : b ≠ c) : s b = I b := by
      rcases step with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact Function.update_of_ne hb ..
    have leave (b : Fin N) : s b ≠ some c := by
      rcases step with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> grind [Clear, Function.update_apply]
    refine ⟨c :: m, by simp [hl], ?_, ?_, ?_⟩
    · grind
    · intro a b hab hb
      have := clear a
      grind
    · intro b d hbd hd
      have := leave b
      have := hm b
      have := hG b d hbd
      have : b ∈ m → 0 < m.count b := List.count_pos_iff.mpr
      grind

-- If the times `r₁` increase down the initial towers and the times `r₂ ≥ r₁` increase up the goal
-- towers, then some plan has at most one move for each block and one more for each block whose two
-- times differ: that block goes to the table at the time `r₁` and to its goal at the time `r₂`.
private theorem plan_of_times {N : ℕ} {I G : State N} (r₁ r₂ : Fin N → ℕ)
    (hr : ∀ b, r₁ b ≤ r₂ b) (hI : ∀ a b, I a = some b → r₁ a < r₁ b)
    (hG : ∀ a b, G a = some b → r₂ b < r₂ a)
    (inj : ∀ a b d, G a = some d → G b = some d → a = b) :
    ∃ ps : List (State N), ps.length ≤ N + (Finset.univ.filter fun b => r₁ b ≠ r₂ b).card ∧
      (I :: ps).IsChain Move ∧ (I :: ps).getLast (List.cons_ne_nil _ _) = G := by
  -- The moves to the goal are marked `true`, the earlier moves to the table `false`.
  let time (e : Fin N × Bool) := if e.2 then r₂ e.1 else r₁ e.1
  let E : Finset (Fin N × Bool) := Finset.univ.filter fun e => e.2 = true ∨ r₁ e.1 ≠ r₂ e.1
  -- The state after the moves in `A`.
  let stage (A : Finset (Fin N × Bool)) : State N := fun b =>
    if (b, true) ∈ A then G b else if (b, false) ∈ A then none else I b
  have hE (b : Fin N) (l : Bool) : (b, l) ∈ E ↔ l = true ∨ r₁ b ≠ r₂ b := by simp [E]
  have run (n : ℕ) : ∀ A ⊆ E, (E \ A).card = n →
      (∀ e ∈ A, ∀ f ∈ E, time f < time e → f ∈ A) →
      ∃ ps : List (State N), ps.length ≤ n ∧ (stage A :: ps).IsChain Move ∧
        (stage A :: ps).getLast (List.cons_ne_nil _ _) = G := by
    induction n with
    | zero =>
      intro A _ hA _
      refine ⟨[], le_rfl, .singleton _, funext fun b => ?_⟩
      have := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hA)
      grind
    | succ n ih =>
      intro A hAE hA down
      obtain ⟨⟨b, l⟩, he, least⟩ := (E \ A).exists_min_image time (Finset.card_pos.mp (by omega))
      have before (a : Fin N) (l' : Bool) (ha : (a, l') ∈ E) (h : time (a, l') < time (b, l)) :
          (a, l') ∈ A := by
        by_contra hn
        exact (least _ (Finset.mem_sdiff.mpr ⟨ha, hn⟩)).not_gt h
      obtain ⟨ps, hl, hc, hg⟩ := ih (insert (b, l) A) (by grind) (by grind) (by grind)
      have hu : stage (insert (b, l) A) =
          Function.update (stage A) b (if l then G b else none) := by
        funext a
        have := hE b true
        have := hr b
        grind [Function.update_apply]
      have clear (d : Fin N) (hd : r₁ d ≤ time (b, l)) (top : ∀ a, G a = some d → (a, true) ∉ A) :
          Clear (stage A) d := by
        intro a ha
        have := before a true
        have := before a false
        have := hI a d
        grind
      have hb : Clear (stage A) b := by
        have := hr b
        refine clear b (by grind) fun a ha h => ?_
        have := hG a b ha
        have := down _ h (b, l) (by grind) (by grind)
        grind
      by_cases hs : stage (insert (b, l) A) = stage A
      · exact ⟨ps, by omega, hs ▸ hc, by simpa only [hs] using hg⟩
      refine ⟨_ :: ps, Nat.succ_le_succ hl, List.isChain_cons_cons.mpr ⟨⟨b, hb, ?_⟩, hc⟩, hg⟩
      cases h : if l then G b else none with
      | none => exact .inl ⟨fun h' => hs (by rw [hu, h, ← h', Function.update_eq_self]), h ▸ hu⟩
      | some d =>
        have := hG b d (by grind)
        have := hr d
        exact .inr ⟨d, by grind, clear d (by grind) fun a ha => by grind, h ▸ hu⟩
  obtain ⟨ps, hl, h⟩ := run _ ∅ (Finset.empty_subset _) rfl (by simp)
  have hc : E ⊆ Finset.univ.image (·, true) ∪
      (Finset.univ.filter fun b => r₁ b ≠ r₂ b).image (·, false) := by
    grind
  refine ⟨ps, hl.trans ?_, h⟩
  rw [Finset.sdiff_empty]
  exact (Finset.card_le_card hc).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans (Finset.card_fin N).le) Finset.card_image_le))

/-! ### The blocks and their towers -/

-- The blocks for a graph on `n` vertices; `(2, u, n)` stands for the vertex `u`. From top to
-- bottom, the initial towers are `(1, u, n), (2, u, n), (0, u, 0), …, (0, u, n)` for each `u` and
-- `(2, u, v), (1, v, u)` for all `u, v < n`. The goal towers are
-- `(0, u, n), (2, u, n), (1, u, 0), …, (1, u, n)` for each `u`, `(2, u, v), (0, u, v)` for adjacent
-- `u` and `v`, and the single blocks `(2, u, v)` and `(0, u, v)` for all other `u, v < n`.
private abbrev Block (n : ℕ) := Fin 3 × Fin n × Fin (n + 1)

-- The number of blocks.
private abbrev size (n : ℕ) : ℕ := 3 * (n * (n + 1))

private def initialOn (n : ℕ) : Block n → Option (Block n)
  | (0, u, v) => if h : v.val < n then some (0, u, ⟨v + 1, Nat.succ_lt_succ h⟩) else none
  | (1, u, v) => if v.val < n then none else some (2, u, v)
  | (2, u, v) => if h : v.val < n then some (1, ⟨v, h⟩, u.castSucc) else some (0, u, 0)

section Blocks

variable {n : ℕ} (adj : Fin n → Fin n → Prop) [DecidableRel adj]

private def goalOn : Block n → Option (Block n)
  | (0, u, v) => if v.val < n then none else some (2, u, v)
  | (1, u, v) => if h : v.val < n then some (1, u, ⟨v + 1, Nat.succ_lt_succ h⟩) else none
  | (2, u, v) => if h : v.val < n then if adj u ⟨v, h⟩ then some (0, u, v) else none
      else some (1, u, 0)

-- The times of the first and the last move of each block, given a vertex cover `S`. They differ for
-- the blocks `(2, u, n)` with `u ∈ S` only.
private def time (S : Finset (Fin n)) (last : Bool) : Block n → ℕ
  | (0, u, v) => if v.val < n then (if u ∈ S then 2 else 6) * (n + 1) + v else 10 * (n + 1)
  | (1, u, v) => if v.val < n then (if u ∈ S then 8 else 4) * (n + 1) + (n - v) else 0
  | (2, u, v) => if h : v.val < n then (if u ∈ S ∨ ¬adj u ⟨v, h⟩ then 3 else 7) * (n + 1)
      else (if u ∈ S then if last then 9 else 1 else 5) * (n + 1)

variable {adj}

private theorem time_initialOn {S : Finset (Fin n)} (hS : ∀ u v, adj u v → u ∈ S ∨ v ∈ S) :
    ∀ a b : Block n, initialOn n a = some b → time adj S false a < time adj S false b
  | (0, _, _), _, h | (1, _, _), _, h | (2, _, _), _, h => by grind [initialOn, time]

private theorem time_goalOn (S : Finset (Fin n)) :
    ∀ a b : Block n, goalOn adj a = some b → time adj S true b < time adj S true a
  | (0, _, _), _, h | (1, _, _), _, h | (2, _, _), _, h => by grind [goalOn, time]

private theorem time_le (S : Finset (Fin n)) : ∀ a : Block n, time adj S false a ≤ time adj S true a
  | (0, _, _) | (1, _, _) | (2, _, _) => by grind [time]

private theorem exists_of_time_ne {S : Finset (Fin n)} :
    ∀ {a : Block n}, time adj S false a ≠ time adj S true a → ∃ u ∈ S, (2, u, Fin.last n) = a
  | (0, _, _), h | (1, _, _), h | (2, _, _), h => by grind [time]

private theorem initialOn_ne_goalOn : ∀ a : Block n, initialOn n a ≠ goalOn adj a
  | (0, _, _) | (1, _, _) | (2, _, _) => by grind [initialOn, goalOn]

private theorem initialOn_inj :
    ∀ a b d : Block n, initialOn n a = some d → initialOn n b = some d → a = b
  | (0, _, _), (t, _, _), _, ha, hb
  | (1, _, _), (t, _, _), _, ha, hb
  | (2, _, _), (t, _, _), _, ha, hb => by fin_cases t <;> grind [initialOn]

private theorem goalOn_inj :
    ∀ a b d : Block n, goalOn adj a = some d → goalOn adj b = some d → a = b
  | (0, _, _), (t, _, _), _, ha, hb
  | (1, _, _), (t, _, _), _, ha, hb
  | (2, _, _), (t, _, _), _, ha, hb => by fin_cases t <;> grind [goalOn]

/-! ### The two states as lists -/

-- The number of the block `(t, u, v)`.
private def index (n t u v : ℕ) : ℕ := v + (n + 1) * u + n * (n + 1) * t

private def code (n : ℕ) : Block n ≃ Fin (size n) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

private theorem code_val (b : Block n) : (code n b).val = index n b.1 b.2.1 b.2.2 := rfl

private def entry : Option (Block n) → ℕ
  | none => 0
  | some b => (code n b).val + 1

private def stateList (f : Block n → Option (Block n)) : List ℕ :=
  List.ofFn fun x => entry (f ((code n).symm x))

private theorem length_stateList (f : Block n → Option (Block n)) :
    (stateList f).length = size n := List.length_ofFn

private theorem decode_stateList (f : Block n → Option (Block n)) (a : Block n) :
    decodeState (size n) (stateList f) (code n a) = (f a).map (code n) := by
  have h : (stateList f).getD (code n a) 0 = entry (f a) := by
    simp [stateList, List.getD_eq_getElem?_getD]
  rw [decodeState, h]
  cases f a <;> simp [entry]

private theorem decode_eq_some_iff {f : Block n → Option (Block n)} {a b : Fin (size n)} :
    decodeState _ (stateList f) a = some b ↔ f ((code n).symm a) = some ((code n).symm b) := by
  obtain ⟨a, rfl⟩ := (code n).surjective a
  obtain ⟨b, rfl⟩ := (code n).surjective b
  simp [decode_stateList]

private theorem isConfiguration {α : Type*} [Preorder α] {f : Block n → Option (Block n)}
    (r : Block n → α) (hr : ∀ a b, f a = some b → r a < r b)
    (inj : ∀ a b d, f a = some d → f b = some d → a = b) :
    IsConfiguration (size n) (stateList f) := by
  refine ⟨length_stateList f, fun v hv => ?_, fun a b d ha hb => ?_, fun b hb => ?_⟩
  · obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hv
    cases f ((code n).symm x) with
    | none => exact Nat.zero_le _
    | some b => exact (code n b).isLt
  · exact (code n).symm.injective
      (inj _ _ _ (decode_eq_some_iff.mp ha) (decode_eq_some_iff.mp hb))
  · have h := hb.lift (p := (· < ·)) (r ∘ (code n).symm)
      fun x y h => hr _ _ (decode_eq_some_iff.mp h)
    rw [Relation.transGen_eq_self] at h
    exact h.false

private theorem wellFormed {L : ℕ} (hL : 0 < L) :
    WellFormed (stateList (initialOn n), stateList (goalOn adj), L) := by
  unfold WellFormed
  dsimp only
  rw [length_stateList]
  exact ⟨isConfiguration (time adj Finset.univ false) (time_initialOn (by simp)) initialOn_inj,
    isConfiguration (OrderDual.toDual ∘ time adj Finset.univ true) (time_goalOn _)
      goalOn_inj, hL⟩

private theorem feasible_iff {N L : ℕ} {l g : List ℕ} (hN : l.length = N) :
    OptimalBlocksWorldPlanningFeasible (l, g, L) ↔ ∃ ps : List (State N), ps.length ≤ L ∧
      (decodeState N l :: ps).IsChain Move ∧
      (decodeState N l :: ps).getLast (List.cons_ne_nil _ _) = decodeState N g := by
  subst hN
  rfl

private theorem feasible_of_cover {S : Finset (Fin n)} (hS : ∀ u v, adj u v → u ∈ S ∨ v ∈ S)
    {L : ℕ} (hL : size n + S.card ≤ L) :
    OptimalBlocksWorldPlanningFeasible (stateList (initialOn n), stateList (goalOn adj), L) := by
  obtain ⟨ps, hl, h⟩ := plan_of_times (time adj S false ∘ (code n).symm)
    (time adj S true ∘ (code n).symm) (fun _ => time_le _ _)
    (fun _ _ h => time_initialOn hS _ _ (decode_eq_some_iff.mp h))
    (fun _ _ h => time_goalOn _ _ _ (decode_eq_some_iff.mp h))
    (fun _ _ _ ha hb => (code n).symm.injective
      (goalOn_inj _ _ _ (decode_eq_some_iff.mp ha) (decode_eq_some_iff.mp hb)))
  refine (feasible_iff (length_stateList _)).mpr
    ⟨ps, hl.trans ((Nat.add_le_add_left ?_ _).trans hL), h⟩
  refine (Finset.card_le_card (t := S.image fun u => code n (2, u, Fin.last n))
    fun x hx => ?_).trans Finset.card_image_le
  obtain ⟨u, hu, h⟩ := exists_of_time_ne (Finset.mem_filter.mp hx).2
  exact Finset.mem_image.mpr ⟨u, hu, (code n).eq_symm_apply.mp h⟩

private theorem cover_of_feasible {k : ℕ} (symm : ∀ u v, adj u v → adj v u)
    (h : OptimalBlocksWorldPlanningFeasible
      (stateList (initialOn n), stateList (goalOn adj), size n + k)) :
    ∃ S : Finset (Fin n), S.card ≤ k ∧ ∀ u v, adj u v → u ∈ S ∨ v ∈ S := by
  obtain ⟨ps, hk, hc, hg⟩ := (feasible_iff (length_stateList _)).mp h
  obtain ⟨m, hm, all, hI, hG⟩ := move_order ps _ hc hg
  replace all (b) : b ∈ m := by
    obtain ⟨a, rfl⟩ := (code n).surjective b
    refine all _ fun h => initialOn_ne_goalOn (adj := adj) a ?_
    exact Option.map_injective (code n).injective (by rwa [decode_stateList, decode_stateList] at h)
  -- The vertices `u` with a block `(_, u, _)` that moves more than once form a cover.
  let T := Finset.univ.filter fun b => 1 < m.count b
  let S := T.image fun b => ((code n).symm b).2.1
  refine ⟨S, Finset.card_image_le.trans ?_, fun u v huv => ?_⟩
  · have hT : size n + T.card ≤ m.length := calc
      _ = ∑ b, (1 + if 1 < m.count b then 1 else 0) := by simp [Finset.sum_add_distrib, T]
      _ ≤ ∑ b, m.count b := Finset.sum_le_sum fun b _ => by
        have := List.one_le_count_iff.mpr (all b)
        split <;> omega
      _ = m.length := by
        simpa using Multiset.sum_count_eq_card (s := Finset.univ) (m := .ofList m) (by simp)
    omega
  · by_contra! h
    have once {w : Fin n} (hw : w ∉ S) (t : Fin 3) (x : Fin (n + 1)) :
        m.count (code n (t, w, x)) ≤ 1 := by
      by_contra hc
      exact hw (Finset.mem_image.mpr ⟨code n (t, w, x),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, by simp⟩)
    let τ (b : Block n) := m.idxOf (code n b)
    have up (a b : Block n) (h : initialOn n a = some b) : τ a < τ b :=
      hI _ _ (by simp [decode_stateList, h]) (all _)
    have down {w : Fin n} (hw : w ∉ S) (t : Fin 3) (x : Fin (n + 1)) (d : Block n)
        (h : goalOn adj (t, w, x) = some d) : τ d < τ (t, w, x) :=
      (hG _ _ (by simp [decode_stateList, h]) (all _)).2 (once hw t x)
    -- For an edge with no end in `S`, the block of either end moves before that of the other.
    have path {u v : Fin n} (h : adj u v) (hu : u ∉ S) (hv : v ∉ S) :
        τ (2, u, Fin.last n) < τ (2, v, Fin.last n) := by
      have h₁ := up (2, u, Fin.last n) (0, u, 0) (by simp [initialOn])
      have h₂ (x : ℕ) (hx : x < n + 1) : τ (0, u, 0) ≤ τ (0, u, ⟨x, hx⟩) := by
        induction x with
        | zero => exact le_rfl
        | succ x ih =>
          exact (ih (by omega)).trans (up (0, u, ⟨x, by omega⟩) _
            (by simp [initialOn, show x < n by omega])).le
      have h₃ := down hu 2 v.castSucc (0, u, v.castSucc) (by simp [goalOn, h])
      have h₄ := up (2, u, v.castSucc) (1, v, u.castSucc) (by simp [initialOn])
      have h₅ (x : ℕ) (hx : x < n + 1) : τ (1, v, ⟨x, hx⟩) ≤ τ (1, v, 0) := by
        induction x with
        | zero => exact le_rfl
        | succ x ih =>
          exact (down hv 1 ⟨x, by omega⟩ _
            (by simp [goalOn, show x < n by omega])).le.trans (ih (by omega))
      have h₆ := down hv 2 (Fin.last n) (1, v, 0) (by simp [goalOn])
      have : τ (0, u, 0) ≤ τ (0, u, v.castSucc) := h₂ v (by omega)
      have : τ (1, v, u.castSucc) ≤ τ (1, v, 0) := h₅ u (by omega)
      omega
    exact (path huv h.1 h.2).asymm (path (symm u v huv) h.2 h.1)

end Blocks

/-! ### The target instance -/

open MetaMathlibExt.BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect

-- The blocks in the order of their numbers.
private def triples (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range 3).flatMap fun t => (List.range n).flatMap fun u =>
    (List.range (n + 1)).map fun v => (t, u, v)

private theorem stateList_eq_map {n : ℕ} {g : Block n → Option (Block n)} {f : ℕ × ℕ × ℕ → ℕ}
    (h : ∀ (t : Fin 3) (u : Fin n) (v : Fin (n + 1)), entry (g (t, u, v)) = f (t, u, v)) :
    stateList g = (triples n).map f := by
  have hc (t : Fin 3) (u : Fin n) (v : Fin (n + 1)) (hx) :
      (code n).symm ⟨t * (n * (n + 1)) + (u * (n + 1) + v), hx⟩ = (t, u, v) := by
    rw [Equiv.symm_apply_eq, Fin.ext_iff, code_val]
    simp only [index]
    ring
  have hr (a : ℕ) {α : Type} (f : ℕ → α) :
      (List.range a).map f = List.ofFn fun i : Fin a => f i := by
    apply List.ext_getElem <;> simp
  simp only [stateList, List.ofFn_mul, hc, h, triples, List.flatMap, hr, List.map_flatten,
    List.map_ofFn, Function.comp_def]

-- Whether `(u, v)` or `(v, u)` is in the list.
private def linked (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  decide (0 < (es.flatMap fun e => if e = (u, v) ∨ e = (v, u) then [true] else []).length)

private theorem linked_iff {es : List (ℕ × ℕ)} {u v : ℕ} :
    linked es u v = true ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  simp only [linked, decide_eq_true_eq, List.length_pos_iff, ne_eq, List.flatMap_eq_nil_iff]
  grind

private def initialEntry (n : ℕ) (b : ℕ × ℕ × ℕ) : ℕ :=
  if b.1 = 0 then if b.2.2 < n then index n 0 b.2.1 (b.2.2 + 1) + 1 else 0
  else if b.1 = 1 then if b.2.2 < n then 0 else index n 2 b.2.1 b.2.2 + 1
  else if b.2.2 < n then index n 1 b.2.2 b.2.1 + 1 else index n 0 b.2.1 0 + 1

private def goalEntry (es : List (ℕ × ℕ)) (n : ℕ) (b : ℕ × ℕ × ℕ) : ℕ :=
  if b.1 = 0 then if b.2.2 < n then 0 else index n 2 b.2.1 b.2.2 + 1
  else if b.1 = 1 then if b.2.2 < n then index n 1 b.2.1 (b.2.2 + 1) + 1 else 0
  else if b.2.2 < n then if linked es b.2.1 b.2.2 then index n 0 b.2.1 b.2.2 + 1 else 0
  else index n 1 b.2.1 0 + 1

private def target (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) : OptimalBlocksWorldPlanningInstance :=
  ((triples n).map (initialEntry n), (triples n).map (goalEntry es n), size n + k)

private theorem target_eq (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) : target n es k =
    (stateList (initialOn n), stateList (goalOn fun u v : Fin n => linked es u v = true),
      size n + k) := by
  rw [target, stateList_eq_map (f := initialEntry n), stateList_eq_map (f := goalEntry es n)]
  · intro t u v
    fin_cases t <;> simp only [goalOn, goalEntry] <;> split_ifs <;> simp_all [entry, code_val]
  · intro t u v
    fin_cases t <;> simp only [initialOn, initialEntry] <;> split_ifs <;> simp_all [entry, code_val]

private theorem target_correct {n : ℕ} (hn : 0 < n) (es : List (ℕ × ℕ)) (k : ℕ) :
    optimalBlocksWorldPlanningDec (bitEncode (target n es k)) = true ↔
      ∃ S : Finset (Fin n), S.card ≤ k ∧ ∀ u v : Fin n, (u.val, v.val) ∈ es → u ∈ S ∨ v ∈ S := by
  simp only [optimalBlocksWorldPlanningDec, bitDecode_bitEncode, decide_eq_true_eq, target_eq]
  rw [and_iff_right (wellFormed (Nat.add_pos_left (by positivity) k))]
  refine ⟨fun h => ?_, fun ⟨S, hS, hc⟩ => ?_⟩
  · obtain ⟨S, hS, hc⟩ := cover_of_feasible (fun u v => by simp only [linked_iff]; exact Or.symm) h
    exact ⟨S, hS, fun u v h => hc u v (linked_iff.mpr (.inl h))⟩
  · refine feasible_of_cover (S := S) (fun u v h => ?_) (Nat.add_le_add_left hS _)
    exact (linked_iff.mp h).elim (hc u v) fun h => (hc v u h).symm

/-! ### Computing the target instance in polynomial time -/

section Poly

open PolyRaw

variable {α : Type} [BitstringEncoding α]

private theorem polyIf {β : Type} [BitstringEncoding β] {p : α → Prop} [DecidablePred p]
    {f g : α → β} (hp : PolyRaw fun a => decide (p a)) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => if p a then f a else g a := by
  simpa only [decide_eq_true_eq] using hp.ite hf hg

private theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp natLt

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp natEq

private theorem polyEqPair {f g : α → ℕ × ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := by
  simpa only [Prod.ext_iff, Bool.decide_and] using
    boolOp Bool.and (polyEq (hf.comp fst) (hg.comp fst)) (polyEq (hf.comp snd) (hg.comp snd))

private theorem polyIndex {n t u v : α → ℕ} (hn : PolyRaw n) (ht : PolyRaw t) (hu : PolyRaw u)
    (hv : PolyRaw v) : PolyRaw fun a => index (n a) (t a) (u a) (v a) + 1 :=
  (((hv.natAdd ((hn.comp succ).natMul hu)).natAdd ((hn.natMul (hn.comp succ)).natMul ht))).comp succ

private theorem polyLinked {es : α → List (ℕ × ℕ)} {u v : α → ℕ} (he : PolyRaw es)
    (hu : PolyRaw u) (hv : PolyRaw v) : PolyRaw fun a => linked (es a) (u a) (v a) := by
  refine polyLt (const 0) ((he.listFlatMap (polyIf ?_ (const [true]) nil)).comp length)
  simpa only [Bool.decide_or] using boolOp Bool.or
    (polyEqPair snd (fst.comp (hu.pair hv))) (polyEqPair snd (fst.comp (hv.pair hu)))

private theorem polyTriples {l : α → List Bool} (hl : PolyRaw l) :
    PolyRaw fun a => triples (l a).length := by
  have h₁ : PolyRaw fun p : α × ℕ => List.range (l p.1).length := (fst.comp hl).comp rangeLength
  have h₂ : PolyRaw fun p : (α × ℕ) × ℕ => List.range ((l p.1.1).length + 1) :=
    ((const true).cons ((fst.comp fst).comp hl)).comp rangeLength
  exact (const (List.range 3)).listFlatMap (h₁.listFlatMap
    (h₂.listMap ((fst.comp (fst.comp snd)).pair ((fst.comp snd).pair snd))))

section Entries

variable {n : α → ℕ} {b : α → ℕ × ℕ × ℕ} (hn : PolyRaw n) (hb : PolyRaw b)

include hn hb

private theorem polyInitialEntry : PolyRaw fun a => initialEntry (n a) (b a) := by
  have ht := hb.comp fst
  have hu := hb.comp snd_fst
  have hv := hb.comp snd_snd
  exact polyIf (polyEq ht (const 0))
    (polyIf (polyLt hv hn) (polyIndex hn (const 0) hu (hv.comp succ)) (const 0))
    (polyIf (polyEq ht (const 1)) (polyIf (polyLt hv hn) (const 0) (polyIndex hn (const 2) hu hv))
      (polyIf (polyLt hv hn) (polyIndex hn (const 1) hv hu) (polyIndex hn (const 0) hu (const 0))))

private theorem polyGoalEntry {es : α → List (ℕ × ℕ)} (he : PolyRaw es) :
    PolyRaw fun a => goalEntry (es a) (n a) (b a) := by
  have ht := hb.comp fst
  have hu := hb.comp snd_fst
  have hv := hb.comp snd_snd
  exact polyIf (polyEq ht (const 0))
    (polyIf (polyLt hv hn) (const 0) (polyIndex hn (const 2) hu hv))
    (polyIf (polyEq ht (const 1))
      (polyIf (polyLt hv hn) (polyIndex hn (const 1) hu (hv.comp succ)) (const 0))
      (polyIf (polyLt hv hn) ((polyLinked he hu hv).ite (polyIndex hn (const 0) hu hv) (const 0))
        (polyIndex hn (const 1) hu (const 0))))

end Entries

private theorem polyTarget {l : α → List Bool} {es : α → List (ℕ × ℕ)} {k : α → ℕ}
    (hl : PolyRaw l) (he : PolyRaw es) (hk : PolyRaw k) :
    PolyRaw fun a => target (l a).length (es a) (k a) := by
  have hn := hl.comp length
  have hc := (const 3).natMul (hn.natMul (hn.comp succ))
  exact ((polyTriples hl).listMap (polyInitialEntry (fst.comp hn) snd)).pair
    (((polyTriples hl).listMap (polyGoalEntry (fst.comp hn) snd (fst.comp he))).pair (hc.natAdd hk))

end Poly

/-! ### The reduction from VERTEX COVER -/

open MetaMathlibExt.ComplexityTheory FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

-- The graph may be given any number `N ≥ n` of vertices: those outside its edges do not matter.
private theorem vertexCoverDec_eq_true_iff {k n N : ℕ} {bits : List Bool} (hN : n ≤ N) :
    vertexCoverDec (encodeKG k n bits) = true ↔ bits.length = (pairs n).length ∧ k ≤ n ∧
      ∃ S : Finset (Fin N), S.card ≤ k ∧
        ∀ u v : Fin N, (u.val, v.val) ∈ edgesOfBits n bits → u ∈ S ∨ v ∈ S := by
  rw [vertexCoverDec, kgDec_encodeKG_eq_true]
  refine and_congr_right fun hb => ⟨?_, ?_⟩
  · rintro ⟨s, rfl, hc⟩
    refine ⟨by simpa using s.card_le_univ, s.map (Fin.castLEEmb hN), by simp, fun u v h => ?_⟩
    obtain ⟨huv, hv⟩ := edge_increasing h
    have := hc (v := ⟨u, huv.trans hv⟩) (w := ⟨v, hv⟩)
      ⟨Fin.ne_of_val_ne huv.ne, (mem_edges hb huv hv).mp h⟩
    exact this.imp (fun h => Finset.mem_map.mpr ⟨_, h, rfl⟩) fun h => Finset.mem_map.mpr ⟨_, h, rfl⟩
  · rintro ⟨hk, S, hS, hc⟩
    let s := Finset.univ.filter fun i : Fin n => Fin.castLE hN i ∈ S
    have hs : s.card ≤ k := (Finset.card_le_card_of_injOn (Fin.castLE hN)
      (fun i hi => (Finset.mem_filter.mp hi).2) (Fin.castLE_injective hN).injOn).trans hS
    obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hs (by simpa using hk)
    have edge (u v : Fin n) (huv : u < v) (h : (toGraph n bits).Adj u v) : u ∈ t ∨ v ∈ t :=
      (hc (Fin.castLE hN u) (Fin.castLE hN v) ((mem_edges hb huv v.isLt).mpr h.2)).imp
        (fun h => hst (by simpa [s] using h)) fun h => hst (by simpa [s] using h)
    exact ⟨t, ht, fun u v h => (lt_or_gt_of_ne h.ne).elim (fun huv => edge u v huv h)
      fun huv => (edge v u huv h.symm).symm⟩

private theorem vertexCoverDec_polyManyOneRed :
    PolyManyOneRed vertexCoverDec optimalBlocksWorldPlanningDec := by
  -- An input with `n < k` has no cover of `k` vertices; it goes to a malformed instance. All others
  -- get as many vertices as the input has bits, a number that is known in unary.
  let f (a : List Bool × ℕ × List (ℕ × ℕ) × ℕ × ℕ) : OptimalBlocksWorldPlanningInstance :=
    if decide (a.2.1 < a.2.2.2.1) then ([], [], 0) else target a.1.length a.2.2.1 a.2.2.2.1
  obtain ⟨F, hF, hFe⟩ : PolyRaw f := by
    have h : PolyRaw fun a : List Bool × ℕ × List (ℕ × ℕ) × ℕ × ℕ => a.2.2 := .snd_snd
    have hk := h.comp .snd_fst
    exact (polyLt .snd_fst hk).ite (.const _) (polyTarget .fst (h.comp .fst) hk)
  refine ⟨fun x => if (cliqueToDensest x).isEmpty then [] else
    F (delimit (bitEncode x) ++ cliqueToDensest x), polyIte
      (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst [])
      ((polyPack polyEncode isPolyTime_cliqueToDensest).comp hF), fun x => ?_⟩
  have no : optimalBlocksWorldPlanningDec [] = false := rfl
  cases hx : decodeKG x with
  | none => rw [vertexCoverDec, kgDec_of_decodeKG_eq_none hx]; simp [cliqueToDensest, hx, no]
  | some y =>
    obtain ⟨k, n, bits⟩ := y
    obtain rfl := decodeKG_eq_some_iff.mp hx
    have hl : (encodeKG k n bits).length = k + (n + bits.length + 1) + 1 := by
      simp [encodeKG, Nat.add_assoc]
    rw [Bool.eq_iff_iff, vertexCoverDec_eq_true_iff (N := (encodeKG k n bits).length) (by omega)]
    by_cases hb : bits.length = (pairs n).length
    swap
    · simp [cliqueToDensest, hb, no]
    have hy : cliqueToDensest (encodeKG k n bits) =
        bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by simp [cliqueToDensest, hb]
    have he : (bitEncode (n, edgesOfBits n bits, k, k.choose 2)).isEmpty = false := by
      rw [PolyRaw.encode_pair]
      cases bitEncode n <;> rfl
    simp only [hy, he, Bool.false_eq_true, ↓reduceIte, ← PolyRaw.encode_pair, hFe, f]
    by_cases hk : n < k
    · simp [hk, optimalBlocksWorldPlanningDec, WellFormed]
    · simp only [hk, hb, decide_false, Bool.false_eq_true, ↓reduceIte, true_and]
      rw [target_correct (by omega), and_iff_right (by omega)]

/-- **SAT reduces to OPTIMAL BLOCKS-WORLD PLANNING.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Gupta and Nau (1992). -/
public theorem satDec_polyManyOneRed_optimalBlocksWorldPlanning :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec optimalBlocksWorldPlanningDec :=
  ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans vertexCoverDec_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.OptimalBlocksWorldPlanning
