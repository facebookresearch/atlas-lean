/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.TM2MultiTapeFinite
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SpaceInclusions
import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Geography is PSPACE-complete

Geography is the two-player game of moving a token along directed edges without revisiting
vertices. The start vertex is marked visited at the outset, and a player who cannot move loses. An
instance `(n, E, s)` consists of a number of vertices, a list of directed edges and a start vertex,
where the endpoints of every edge and the start vertex must be less than `n`.

## Main definitions

* `MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.GeoWins`: the player to move wins,
  with a bound on the number of moves.
* `MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.geographyDec`: the decision
  problem.

## Main results

* `MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.geography_pspace_complete`: the
  Geography decision problem is in `PSPACE`, and every decision problem in `PSPACE` has a
  polynomial-time many-one reduction to it.

## Proof

Membership: a depth-first search of the game keeps the current play, with the edges still to try at
each of its vertices. The vertices of a play are distinct, so a state has polynomial size, and one
step of the search is a polynomial-time map. A language decided by iterating a polynomial-time map
on words of polynomial length is in `PSPACE`: a multi-tape machine runs the machine of the map again
and again on the same tapes.

Hardness: let a machine decide a language in space polynomial in the input length, and so within
`2 ^ T` steps for a polynomial `T`. Its configurations, written relative to the head positions, are
bit strings on which one step is a local rule. In the squaring game one player names the
configurations at the two ends and in the middle of a run of `2 ^ i` steps and the other player
picks a half, until one step is left. The final condition of this game is a list of clauses. The two
players set the variables of the clauses in turn by passing one gadget for each variable; then one
player picks a clause and the other a literal of it, and the literal decides who can still move.
The first player wins this Geography instance exactly when the machine accepts.

Source: proof derived here for the theorem stated in
`CSLibExt.Complexity.KeyTheorems.GeographyPSPACEComplete` (T. J. Schaefer, "On the complexity of
some two-person perfect-information games", Journal of Computer and System Sciences 16 (1978),
185-225 (not read; unverified)).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- **Winning positions in Geography.** Let $E$ be a list of pairs of natural numbers, read as
directed edges, let $v$ be a natural number (the current vertex) and let $V$ be a list of natural
numbers (the visited vertices). For a natural number $k$ (the fuel), the predicate
$\mathrm{GeoWins}(k, E, v, V)$ is defined by recursion on $k$: $\mathrm{GeoWins}(0, E, v, V)$ is
false, and $\mathrm{GeoWins}(k + 1, E, v, V)$ holds exactly when there is a natural number $w$
with $(v, w) \in E$ and $w \notin V$ such that $\mathrm{GeoWins}(k, E, w, V')$ is false, where
$V'$ is the list $V$ with $w$ added at the front.

Read as a game, the player to move wins when they can move the token along an edge of $E$ to a
vertex not in $V$ from which the opponent does not win; a player with no such move, or with no
fuel left, loses. -/
def GeoWins : ℕ → List (ℕ × ℕ) → ℕ → List ℕ → Prop
  | 0, _, _, _ => False
  | fuel + 1, edges, pos, visited =>
    ∃ nxt, (pos, nxt) ∈ edges ∧ nxt ∉ visited ∧ ¬ GeoWins fuel edges nxt (nxt :: visited)

open Classical in
/-- **Geography as a decision problem.** The Geography decision problem accepts a bitstring $x$
exactly when $x$ decodes, under the canonical bitstring encoding of triples $(n, E, s)$ of a
natural number, a list of pairs of natural numbers and a natural number, to a triple with
$s < n$, with both entries of every pair in $E$ less than $n$, and with
$\mathrm{GeoWins}(n + 1, E, s, [s])$, where $[s]$ is the list whose only entry is $s$.
Bitstrings that do not decode are rejected.

A play never revisits one of the $n$ vertices, so the fuel $n + 1$ never runs out: the condition
says that the player who moves first wins Geography on the directed graph with vertices
$0, \ldots, n - 1$ and edge list $E$, with the token starting on $s$ and $s$ marked visited. -/
noncomputable def geographyDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ℕ × List (ℕ × ℕ) × ℕ) x with
  | some i => decide (i.2.2 < i.1 ∧
      (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1) ∧
      GeoWins (i.1 + 1) i.2.1 i.2.2 [i.2.2])
  | none => false

end MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete

end

/-! ### Two-stack programs on parallel binary tapes -/

namespace MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Loop
open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Recursive

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

/-! ### Stacks as parallel bit planes -/

section Planes
variable (tm : FinTM2) (W : tm.K → ℕ) (bit : ∀ k, Fin (W k) → tm.Γ k → Bool)

/-- A binary tape: a stack and a bit position of its symbols. -/
private abbrev Pl := Σ k, Fin (W k)
/-- The number of binary tapes. -/
private abbrev num := Fintype.card (Pl tm W)
/-- The binary tapes in a fixed order. -/
private noncomputable def idx : Pl tm W ≃ Fin (num tm W) := Fintype.equivFin _
/-- bits read so far, on every plane -/
private abbrev Buf := Pl tm W → Option Bool
/-- Statements of the program on binary tapes, with the read bits in the state. -/
private abbrev PS := Cslib.Complexity.TM2ToMultiTape.Stmt (num tm W) tm.Λ (tm.σ × Buf tm W)

/-- The symbol whose bits were read, if there is one. -/
private noncomputable def dec (k : tm.K) (u : Buf tm W) : Option (tm.Γ k) := by
  classical exact
  if h : ∃ a ∈ relevant tm k, ∀ j, u ⟨k, j⟩ = some (bit k j a) then some h.choose else none

/-- The contents of the binary tapes that hold the stacks. -/
private def plp (S : ∀ k, List (tm.Γ k)) : Pl tm W → List Bool := fun p => (S p.1).map (bit p.1 p.2)

/-- Push the bits of a symbol on the tapes of a stack. -/
private noncomputable def pushAll (k : tm.K) (f : tm.σ → tm.Γ k) (q : PS tm W) :
    List (Fin (W k)) → PS tm W
  | [] => q
  | j :: l => .push (idx tm W ⟨k, j⟩) (fun s => bit k j (f s.1)) (pushAll k f q l)

/-- Pop one bit from each tape of a stack. -/
private noncomputable def popAll (k : tm.K) (q : PS tm W) : List (Fin (W k)) → PS tm W
  | [] => q
  | j :: l => .pop (idx tm W ⟨k, j⟩) (fun s o => (s.1, update s.2 ⟨k, j⟩ o)) (popAll k q l)

/-- Read one bit from each tape of a stack. -/
private noncomputable def peekAll (k : tm.K) (q : PS tm W) : List (Fin (W k)) → PS tm W
  | [] => q
  | j :: l => .peek (idx tm W ⟨k, j⟩) (fun s o => (s.1, update s.2 ⟨k, j⟩ o)) (peekAll k q l)

/-- Update the state with the symbol whose bits were read. -/
private noncomputable def use (k : tm.K) (f : tm.σ → Option (tm.Γ k) → tm.σ) (q : PS tm W) : PS tm
    W :=
  .load (fun s => (f s.1 (dec tm W bit k s.2), fun _ => none)) q

/-- The translation of a statement to binary tapes. -/
private noncomputable def tr : tm.Stmt → PS tm W
  | .push k f q => pushAll tm W bit k f (tr q) (List.finRange _)
  | .peek k f q => peekAll tm W k (use tm W bit k f (tr q)) (List.finRange _)
  | .pop k f q => popAll tm W k (use tm W bit k f (tr q)) (List.finRange _)
  | .load f q => .load (fun s => (f s.1, s.2)) (tr q)
  | .branch f q r => .branch (fun s => f s.1) (tr q) (tr r)
  | .goto f => .goto (fun s => f s.1)
  | .halt => .halt

/-- The configuration on binary tapes of a configuration. -/
private noncomputable def pcfg (c : tm.Cfg) :
    Cslib.Complexity.TM2ToMultiTape.StackCfg (num tm W) tm.Λ (tm.σ × Buf tm W) :=
  ⟨c.l, (c.var, fun _ => none), plp tm W bit c.stk ∘ (idx tm W).symm⟩

variable {tm W}

private theorem upd (P : Pl tm W → List Bool) (p : Pl tm W) (x : List Bool) :
    update (P ∘ (idx tm W).symm) (idx tm W p) x = update P p x ∘ (idx tm W).symm := by
  funext i
  obtain ⟨p', rfl⟩ := (idx tm W).surjective i
  by_cases h : p' = p
  · subst h; simp
  · simp [h]

private theorem ne_of_notMem {k : tm.K} {j : Fin (W k)} {l : List (Fin (W k))} (h : j ∉ l) :
    ∀ j' ∈ l, (⟨k, j⟩ : Pl tm W) ≠ ⟨k, j'⟩ := by
  rintro j' hj' he
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at he
  exact h (he ▸ hj')

private theorem pushAll_aux (k : tm.K) (f : tm.σ → tm.Γ k) (q : PS tm W) (s : tm.σ × Buf tm W) :
    ∀ (l : List (Fin (W k))), l.Nodup → ∀ P : Pl tm W → List Bool,
    ∃ P' : Pl tm W → List Bool, TM2.stepAux (pushAll tm W bit k f q l) s (P ∘ (idx tm W).symm) =
        TM2.stepAux q s (P' ∘ (idx tm W).symm) ∧
      (∀ j ∈ l, P' ⟨k, j⟩ = bit k j (f s.1) :: P ⟨k, j⟩) ∧
      ∀ p, (∀ j ∈ l, p ≠ ⟨k, j⟩) → P' p = P p
  | [], _, P => ⟨P, rfl, by simp, fun _ _ => rfl⟩
  | j :: l, hl, P => by
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨P', h1, h2, h3⟩ := pushAll_aux k f q s l hl
      (update P ⟨k, j⟩ (bit k j (f s.1) :: P ⟨k, j⟩))
    refine ⟨P', ?_, ?_, ?_⟩
    · rw [← h1, pushAll]
      simp only [TM2.stepAux, comp_apply, Equiv.symm_apply_apply]
      rw [upd]
    · intro j' hj'
      rcases List.mem_cons.mp hj' with rfl | hj'
      · rw [h3 _ (ne_of_notMem hj), update_self]
      · rw [h2 _ hj', update_of_ne]
        exact (ne_of_notMem hj j' hj').symm
    · intro p hp
      rw [h3 p fun j' hj' => hp j' (List.mem_cons_of_mem _ hj'),
        update_of_ne (hp j List.mem_cons_self)]

private theorem popAll_aux (k : tm.K) (q : PS tm W) (v : tm.σ) :
    ∀ (l : List (Fin (W k))), l.Nodup → ∀ (u : Buf tm W) (P : Pl tm W → List Bool),
    ∃ (u' : Buf tm W) (P' : Pl tm W → List Bool),
      TM2.stepAux (popAll tm W k q l) (v, u) (P ∘ (idx tm W).symm) =
        TM2.stepAux q (v, u') (P' ∘ (idx tm W).symm) ∧
      (∀ j ∈ l, u' ⟨k, j⟩ = (P ⟨k, j⟩).head? ∧ P' ⟨k, j⟩ = (P ⟨k, j⟩).tail) ∧
      ∀ p, (∀ j ∈ l, p ≠ ⟨k, j⟩) → u' p = u p ∧ P' p = P p
  | [], _, u, P => ⟨u, P, rfl, by simp, fun _ _ => ⟨rfl, rfl⟩⟩
  | j :: l, hl, u, P => by
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨u', P', h1, h2, h3⟩ := popAll_aux k q v l hl
      (update u ⟨k, j⟩ (P ⟨k, j⟩).head?) (update P ⟨k, j⟩ (P ⟨k, j⟩).tail)
    refine ⟨u', P', ?_, ?_, ?_⟩
    · rw [← h1, popAll]
      simp only [TM2.stepAux, comp_apply, Equiv.symm_apply_apply]
      rw [upd]
    · intro j' hj'
      rcases List.mem_cons.mp hj' with rfl | hj'
      · have := h3 _ (ne_of_notMem hj)
        rw [this.1, this.2, update_self, update_self]; exact ⟨rfl, rfl⟩
      · rw [(h2 _ hj').1, (h2 _ hj').2, update_of_ne]
        · exact ⟨rfl, rfl⟩
        · exact (ne_of_notMem hj j' hj').symm
    · intro p hp
      have := h3 p fun j' hj' => hp j' (List.mem_cons_of_mem _ hj')
      rw [this.1, this.2, update_of_ne (hp j List.mem_cons_self),
        update_of_ne (hp j List.mem_cons_self)]
      exact ⟨rfl, rfl⟩

private theorem peekAll_aux (k : tm.K) (q : PS tm W) (v : tm.σ) (P : Pl tm W → List Bool) :
    ∀ (l : List (Fin (W k))), l.Nodup → ∀ (u : Buf tm W),
    ∃ u' : Buf tm W, TM2.stepAux (peekAll tm W k q l) (v, u) (P ∘ (idx tm W).symm) =
        TM2.stepAux q (v, u') (P ∘ (idx tm W).symm) ∧
      (∀ j ∈ l, u' ⟨k, j⟩ = (P ⟨k, j⟩).head?) ∧ ∀ p, (∀ j ∈ l, p ≠ ⟨k, j⟩) → u' p = u p
  | [], _, u => ⟨u, rfl, by simp, fun _ _ => rfl⟩
  | j :: l, hl, u => by
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨u', h1, h2, h3⟩ := peekAll_aux k q v P l hl (update u ⟨k, j⟩ (P ⟨k, j⟩).head?)
    refine ⟨u', ?_, ?_, ?_⟩
    · rw [← h1, peekAll]
      simp only [TM2.stepAux, comp_apply, Equiv.symm_apply_apply]
    · intro j' hj'
      rcases List.mem_cons.mp hj' with rfl | hj'
      · rw [h3 _ (ne_of_notMem hj), update_self]
      · exact h2 _ hj'
    · intro p hp
      rw [h3 p fun j' hj' => hp j' (List.mem_cons_of_mem _ hj'),
        update_of_ne (hp j List.mem_cons_self)]

/-- The planes separate the relevant symbols. -/
private def Sep (tm : FinTM2) (W : tm.K → ℕ) (bit : ∀ k, Fin (W k) → tm.Γ k → Bool) : Prop :=
  ∀ k, ∀ a ∈ relevant tm k, 0 < W k ∧ ∀ b, (∀ j, bit k j a = bit k j b) → a = b

variable {bit}

private theorem dec_eq (hb : Sep tm W bit) {k : tm.K} {xs : List (tm.Γ k)}
    (hx : ∀ a ∈ xs, a ∈ relevant tm k)
    {u : Buf tm W} (hu : ∀ j, u ⟨k, j⟩ = (xs.map (bit k j)).head?) :
    dec tm W bit k u = xs.head? := by
  classical
  cases xs with
  | nil =>
    rw [dec, dite_eq_right]
    · rfl
    · rintro ⟨a, ha, h⟩
      have := h ⟨0, (hb k a ha).1⟩
      rw [hu] at this; simp at this
  | cons a xs =>
    have ha := hx a List.mem_cons_self
    have h : ∃ b ∈ relevant tm k, ∀ j, u ⟨k, j⟩ = some (bit k j b) :=
      ⟨a, ha, fun j => by rw [hu]; simp⟩
    rw [dec, dite_eq_left h, List.head?_cons]
    congr 1
    refine ((hb k a ha).2 _ fun j => ?_).symm
    have := h.choose_spec.2 j
    rw [hu] at this
    simpa using this

private theorem tr_aux (hb : Sep tm W bit) (q : tm.Stmt) (v : tm.σ) (S : ∀ k, List (tm.Γ k))
    (hq : ∀ k, pushes tm k q ⊆ relevant tm k) (hS : Relevant tm S) :
    TM2.stepAux (tr tm W bit q) (v, fun _ => none) (plp tm W bit S ∘ (idx tm W).symm) =
      pcfg tm W bit (TM2.stepAux q v S) := by
  induction q generalizing S v with
  | push k f q ih =>
    have hq' := fun k' => (Set.subset_union_right (s := _) (t := pushes tm k' q)).trans (hq k')
    have ha : f v ∈ relevant tm k := hq k <| Set.mem_union_left _ (by simp)
    have hS' := relevant_update tm hS (k := k) (l := f v :: S k) (fun a h =>
      (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hS k a))
    obtain ⟨P', h1, h2, h3⟩ := pushAll_aux bit k f (tr tm W bit q) (v, fun _ => none)
      (List.finRange (W k)) (List.nodup_finRange _) (plp tm W bit S)
    have hP : P' = plp tm W bit (update S k (f v :: S k)) := by
      funext ⟨k', j⟩
      by_cases h : k' = k
      · subst h; rw [h2 j (List.mem_finRange j)]; simp [plp]
      · rw [h3 _ fun j' _ he => h (congrArg Sigma.fst he)]; simp [plp, h]
    rw [tr, h1, hP]
    exact ih v _ hq' hS'
  | peek k f q ih =>
    obtain ⟨u', h1, h2, -⟩ := peekAll_aux k (use tm W bit k f (tr tm W bit q)) v (plp tm W bit S)
      (List.finRange (W k)) (List.nodup_finRange _) (fun _ => none)
    have hd := dec_eq hb (hS k) (u := u') fun j => h2 j (List.mem_finRange j)
    rw [tr, h1, use]
    simp only [TM2.stepAux, hd]
    exact ih _ S hq hS
  | pop k f q ih =>
    obtain ⟨u', P', h1, h2, h3⟩ := popAll_aux k (use tm W bit k f (tr tm W bit q)) v
      (List.finRange (W k)) (List.nodup_finRange _) (fun _ => none) (plp tm W bit S)
    have hd := dec_eq hb (hS k) (u := u') fun j => (h2 j (List.mem_finRange j)).1
    have hS' := relevant_update tm hS (k := k) (l := (S k).tail) fun a h =>
      hS k a (List.mem_of_mem_tail h)
    have hP : P' = plp tm W bit (update S k (S k).tail) := by
      funext ⟨k', j⟩
      by_cases h : k' = k
      · subst h; rw [(h2 j (List.mem_finRange j)).2]; simp [plp, List.map_tail]
      · rw [(h3 _ fun j' _ he => h (congrArg Sigma.fst he)).2]; simp [plp, h]
    rw [tr, h1, use, hP]
    simp only [TM2.stepAux, hd]
    exact ih _ _ hq hS'
  | load f q ih => exact ih _ S hq hS
  | branch f q r ih₁ ih₂ =>
    cases h : f v
    · simpa only [tr, TM2.stepAux, h, Bool.cond_false]
        using ih₂ v S (fun k => Set.subset_union_right.trans (hq k)) hS
    · simpa only [tr, TM2.stepAux, h, Bool.cond_true]
        using ih₁ v S (fun k => Set.subset_union_left.trans (hq k)) hS
  | goto => rfl
  | halt => rfl

private theorem tr_run (hb : Sep tm W bit) {n : ℕ} {s t : tm.Cfg} (hs : Relevant tm s.stk)
    (h : Run tm.m n s t) :
    Run (fun l => tr tm W bit (tm.m l)) n (pcfg tm W bit s) (pcfg tm W bit t) ∧
      Relevant tm t.stk := by
  induction n generalizing s with
  | zero =>
    obtain rfl : s = t := Option.some.inj h
    exact ⟨Run.zero _, hs⟩
  | succ n ih =>
    unfold Run at h
    rw [iterate_succ_apply] at h
    obtain ⟨l, v, S⟩ := s
    cases l with
    | none =>
      change (flip bind (TM2.step tm.m))^[n] none = some t at h
      rw [MetaMathlibExt.TM2Program.iter_none (TM2.step tm.m) n] at h
      cases h
    | some l =>
      have hq (k) : pushes tm k (tm.m l) ⊆ relevant tm k :=
        (Set.subset_iUnion (fun l => pushes tm k (tm.m l)) l).trans Set.subset_union_left
      have hnext := (stepAuxC_enc tm _ hq v hs).2
      obtain ⟨h1, h2⟩ := ih hnext h
      exact ⟨Run.head (congrArg some (tr_aux hb (tm.m l) v S hq hs)) h1, h2⟩

end Planes
end MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Loop

/-! ### Iterating a polynomial-time map -/

namespace MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Loop
open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Recursive
open MetaMathlibExt.TM2Iteration
open MetaMathlibExt.TM2Composition (X)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (M : FinTM2) (ein : X M ≃ Bool) (eo : M.Γ M.k₁ ≃ Bool)

/-- Run `M`; when its output starts with `true` output the next bit, otherwise drop the first bit
and run `M` again. The counter stack holds the raw input and the raw output. -/
private def lprog : IΛ M → TM2.Stmt (IΓ M) (IΛ M) (Iσ M)
  | .inl l => lift M (M.m l)
  | .inr (.inl none) =>
      .pop (ctr M) (fun s o => (s.1, o))
        (.goto fun s => match s.2 with
          | some x => cntP M x
          | none => rst M)
  | .inr (.inl (some x)) => .push (scr M) (fun _ => ein.symm true) (.push (scr M) (fun _ => x)
      (.push (scr M) (fun _ => ein.symm false) (.goto fun _ => cnt M)))
  | .inr (.inr (.inl none)) =>
      .pop (scr M) (fun s o => (s.1, o))
        (.goto fun s => match s.2 with
          | some x => rstP M x
          | none => .inl M.main)
  | .inr (.inr (.inl (some x))) => .push (.inl M.k₀) (fun _ => x) (.goto fun _ => rst M)
  | .inr (.inr (.inr (.inl none))) =>
      .pop (.inl M.k₁) (fun s o => (s.1, o.map fun y => ein.symm (eo y)))
        (.goto fun s => match s.2 with
          | some x => cpP M x
          | none => rst M)
  | .inr (.inr (.inr (.inl (some x)))) => .push (scr M) (fun _ => x) (.goto fun _ => cp M)
  | .inr (.inr (.inr (.inr ()))) =>
      .pop (.inl M.k₁) (fun s _ => s) <|
      .pop (.inl M.k₁) (fun s o => (s.1, o.map fun y => ein.symm (eo y))) <|
      .pop (.inl M.k₁) (fun s _ => s) <|
        .branch (fun s => s.2.any ein)
          (.pop (.inl M.k₁) (fun s _ => s) <|
            .pop (.inl M.k₁) (fun s o => (s.1, o.map fun y => ein.symm (eo y))) <|
            .pop (.inl M.k₁) (fun s _ => s) <|
            .push (ctr M) (fun s => s.2.getD (ein.symm true)) (.load (fun s => (s.1, none)) .halt))
          (.goto fun _ => cp M)

/-- The machine that iterates the machine `M`. -/
private noncomputable def loopTM : FinTM2 where
  K := IK M
  k₀ := ctr M
  k₁ := ctr M
  Γ := IΓ M
  Λ := IΛ M
  main := cntP M (ein.symm true)
  σ := Iσ M
  initialState := (M.initialState, none)
  Γk₀Fin := M.Γk₀Fin
  m := lprog M ein eo

/-- Configurations of the looping machine. -/
private abbrev LC := TM2.Cfg (IΓ M) (IΛ M) (Iσ M)

variable {M}

/-- The framing of one bit. -/
private def trip (x : X M) : List (X M) := [ein.symm true, x, ein.symm false]

private theorem cnt_run (v : M.σ) (S : ∀ k, List (M.Γ k)) (c : List (X M)) :
    ∀ (o : Option (X M)) (t : List (X M)), Run (lprog M ein eo) (2 * c.length + 1)
      ⟨some (cnt M), (v, o), mkStk M S t c⟩ ⟨some (rst M), (v, none),
        mkStk M S ((c.flatMap (trip ein)).reverse ++ t) []⟩ := by
  induction c with
  | nil =>
    intro o t
    refine Run.head ?_ (Run.zero _)
    simp [TM2.step, lprog, TM2.stepAux, mkStk, update_mkStk_ctr]
  | cons x c ih =>
    intro o t
    have h1 : TM2.step (lprog M ein eo) ⟨some (cnt M), (v, o), mkStk M S t (x :: c)⟩ =
        some ⟨some (cntP M x), (v, some x), mkStk M S t c⟩ := by
      simp [TM2.step, lprog, TM2.stepAux, mkStk, update_mkStk_ctr]
    have h2 : TM2.step (lprog M ein eo) ⟨some (cntP M x), (v, some x), mkStk M S t c⟩ =
        some ⟨some (cnt M), (v, some x), mkStk M S ((trip ein x).reverse ++ t) c⟩ := by
      simp [TM2.step, lprog, TM2.stepAux, mkStk, update_mkStk_scr, trip]
    have := (Run.head h1 (Run.head h2 (ih (some x) ((trip ein x).reverse ++ t)))).of_eq
      (m := 2 * (x :: c).length + 1) (by simp only [List.length_cons]; omega)
    simpa using this

private theorem rst_run (v : M.σ) (t c : List (X M)) :
    ∀ (o : Option (X M)) (S : ∀ k, List (M.Γ k)), Run (lprog M ein eo) (2 * t.length + 1)
      ⟨some (rst M), (v, o), mkStk M S t c⟩
      ⟨some (.inl M.main), (v, none), mkStk M (update S M.k₀ (t.reverse ++ S M.k₀)) [] c⟩ := by
  induction t with
  | nil =>
    intro o S
    refine Run.head ?_ (Run.zero _)
    simp [TM2.step, lprog, TM2.stepAux, mkStk, update_mkStk_scr]
  | cons x t ih =>
    intro o S
    have h1 : TM2.step (lprog M ein eo) ⟨some (rst M), (v, o), mkStk M S (x :: t) c⟩ =
        some ⟨some (rstP M x), (v, some x), mkStk M S t c⟩ := by
      simp [TM2.step, lprog, TM2.stepAux, mkStk, update_mkStk_scr]
    have h2 : TM2.step (lprog M ein eo) ⟨some (rstP M x), (v, some x), mkStk M S t c⟩ =
        some ⟨some (rst M), (v, some x), mkStk M (update S M.k₀ (x :: S M.k₀)) t c⟩ := by
      simp [TM2.step, lprog, TM2.stepAux, mkStk, update_mkStk_inl]
    have := (Run.head h1 (Run.head h2 (ih (some x) _))).of_eq
      (m := 2 * (x :: t).length + 1) (by simp only [List.length_cons]; omega)
    simpa [update_idem] using this

private theorem cp_run (v : M.σ) (c : List (X M)) (ys : List (M.Γ M.k₁)) :
    ∀ (o : Option (X M)) (S : ∀ k, List (M.Γ k)) (t : List (X M)), S M.k₁ = ys →
      Run (lprog M ein eo) (2 * ys.length + 1) ⟨some (cp M), (v, o), mkStk M S t c⟩
      ⟨some (rst M), (v, none), mkStk M (update S M.k₁ [])
        ((ys.map fun y => ein.symm (eo y)).reverse ++ t) c⟩ := by
  induction ys with
  | nil =>
    intro o S t hS
    refine Run.head ?_ (Run.zero _)
    simp [TM2.step, lprog, TM2.stepAux, mkStk, update_mkStk_inl, hS]
  | cons y ys ih =>
    intro o S t hS
    have h1 : TM2.step (lprog M ein eo) ⟨some (cp M), (v, o), mkStk M S t c⟩ =
        some ⟨some (cpP M (ein.symm (eo y))), (v, some (ein.symm (eo y))),
          mkStk M (update S M.k₁ ys) t c⟩ := by
      simp [TM2.step, lprog, TM2.stepAux, mkStk, update_mkStk_inl, hS]
    have h2 : TM2.step (lprog M ein eo) ⟨some (cpP M (ein.symm (eo y))),
          (v, some (ein.symm (eo y))), mkStk M (update S M.k₁ ys) t c⟩ =
        some ⟨some (cp M), (v, some (ein.symm (eo y))),
          mkStk M (update S M.k₁ ys) (ein.symm (eo y) :: t) c⟩ := by
      simp [TM2.step, lprog, TM2.stepAux, mkStk, update_mkStk_scr]
    have := (Run.head h1 (Run.head h2 (ih _ _ _ (update_self _ _ _)))).of_eq
      (m := 2 * (y :: ys).length + 1) (by simp only [List.length_cons]; omega)
    simpa [update_idem] using this

private theorem emb_run {n : ℕ} {a b : M.Cfg} (h : Run M.m n a b) :
    Run (lprog M ein eo) n (emb [] a) (emb [] b) := by
  induction n generalizing a with
  | zero =>
    obtain rfl : a = b := Option.some.inj h
    exact Run.zero _
  | succ n ih =>
    unfold Run at h
    rw [iterate_succ_apply] at h
    obtain ⟨l, v, S⟩ := a
    cases l with
    | none =>
      change (flip bind (TM2.step M.m))^[n] none = some b at h
      rw [MetaMathlibExt.TM2Program.iter_none (TM2.step M.m) n] at h
      cases h
    | some l =>
      refine Run.head ?_ (ih h)
      simp only [emb, lab, TM2.step, lprog]
      rw [stepAux_lift]
      rfl

/-- The start of a round on the word `w`. -/
private def st (w : List Bool) : LC M :=
  ⟨some (.inl M.main), (M.initialState, none),
    mkStk M (update (fun _ => []) M.k₀ (w.map ein.symm)) [] []⟩

private theorem init_stk (l : List (M.Γ M.k₀)) : (initList M l).stk = update (fun _ => []) M.k₀ l
    := by
  funext k
  by_cases h : k = M.k₀
  · subst h; simp [initList]
  · simp [initList, h]

private theorem halt_stk (l : List (M.Γ M.k₁)) : (haltList M l).stk = update (fun _ => []) M.k₁ l
    := by
  funext k
  by_cases h : k = M.k₁
  · subst h; simp [haltList]
  · simp [haltList, h]

private theorem upd_nil (k : M.K) : update (fun k => ([] : List (M.Γ k))) k [] = fun _ => [] :=
  update_eq_self k _

private theorem to_head {n : ℕ} {w w' : List Bool}
    (h : Run M.m n (initList M (w.map ein.symm)) (haltList M (w'.map eo.symm))) :
    Run (lprog M ein eo) n (st ein w) ⟨some (head M), (M.initialState, none),
      mkStk M (update (fun _ => []) M.k₁ (w'.map eo.symm)) [] []⟩ := by
  have := emb_run ein eo h
  unfold emb at this
  rw [init_stk, halt_stk] at this
  exact this

private theorem round_false {n : ℕ} {w z : List Bool}
    (h : Run M.m n (initList M (w.map ein.symm)) (haltList M
        ((true :: false :: false :: z).map eo.symm))) :
    Run (lprog M ein eo) (n + (4 * z.length + 3)) (st ein w) (st ein z) := by
  refine (to_head ein eo h).trans ?_
  have h1 : TM2.step (lprog M ein eo) ⟨some (head M), (M.initialState, none),
      mkStk M (update (fun _ => []) M.k₁ ((true :: false :: false :: z).map eo.symm)) [] []⟩ =
      some ⟨some (cp M), (M.initialState, some (ein.symm false)),
        mkStk M (update (fun _ => []) M.k₁ (z.map eo.symm)) [] []⟩ := by
    simp [TM2.step, lprog, TM2.stepAux, mkStk, update_mkStk_inl, update_idem]
  have h2 := cp_run ein eo M.initialState [] (z.map eo.symm) (some (ein.symm false))
    (update (fun _ => []) M.k₁ (z.map eo.symm)) [] (update_self _ _ _)
  have h3 := rst_run ein eo M.initialState
    (((z.map eo.symm).map fun y => ein.symm (eo y)).reverse ++ []) [] none
    (update (update (fun _ => []) M.k₁ (z.map eo.symm)) M.k₁ [])
  have := (Run.head h1 (h2.trans h3)).of_eq (m := 4 * z.length + 3) (by simp; omega)
  rw [update_idem, upd_nil] at this
  have hz : (z.map eo.symm).map (fun y => ein.symm (eo y)) = z.map ein.symm := by simp
  rw [hz] at this
  simpa [st] using this

private theorem round_true {n : ℕ} {w : List Bool} {b : Bool}
    (h : Run M.m n (initList M (w.map ein.symm)) (haltList M
        ([true, true, false, true, b, false].map eo.symm))) :
    Run (lprog M ein eo) (n + 1) (st ein w)
      ⟨none, (M.initialState, none), mkStk M (fun _ => []) [] [ein.symm b]⟩ := by
  refine (to_head ein eo h).trans (Run.head ?_ (Run.zero _))
  simp [TM2.step, lprog, TM2.stepAux, mkStk, update_mkStk_inl, update_mkStk_ctr, update_idem]

private theorem flatMap_trip (x : List Bool) : (x.map ein.symm).flatMap (trip ein) =
    (x.flatMap fun b => [true, b, false]).map ein.symm := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.map_cons, List.flatMap_cons, ih, List.flatMap_cons, List.map_append]
    rfl

private theorem length_trip (x : List Bool) :
    (x.flatMap fun b => [true, b, false]).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

private theorem start_run (x : List Bool) :
    Run (lprog M ein eo) (8 * x.length + 9)
      ⟨some (cntP M (ein.symm true)), (M.initialState, none),
        mkStk M (fun _ => []) [] (x.map ein.symm)⟩
      (st ein (true :: true :: false :: x.flatMap fun b => [true, b, false])) := by
  have h1 : TM2.step (lprog M ein eo) ⟨some (cntP M (ein.symm true)), (M.initialState, none),
        mkStk M (fun _ => []) [] (x.map ein.symm)⟩ =
      some ⟨some (cnt M), (M.initialState, none),
        mkStk M (fun _ => []) (trip ein (ein.symm true)).reverse (x.map ein.symm)⟩ := by
    simp [TM2.step, lprog, TM2.stepAux, mkStk, update_mkStk_scr, trip]
  have h2 := cnt_run ein eo M.initialState (fun _ => []) (x.map ein.symm) none
    (trip ein (ein.symm true)).reverse
  have h3 := rst_run ein eo M.initialState (((x.map ein.symm).flatMap (trip ein)).reverse ++
    (trip ein (ein.symm true)).reverse) [] none (fun _ => [])
  have hx := flatMap_trip ein x
  have hl := length_trip x
  rw [hx] at h2 h3
  have := (Run.head h1 (h2.trans h3)).of_eq (m := 8 * x.length + 9) (by
    simp only [List.length_append, List.length_reverse, List.length_map, hl, trip,
      List.length_cons, List.length_nil]; omega)
  simpa [st, trip] using this

private theorem init_loop (l : List (X M)) : initList (loopTM M ein eo) l =
    ⟨some (cntP M (ein.symm true)), (M.initialState, none), mkStk M (fun _ => []) [] l⟩ := by
  simp only [initList]
  congr 1
  funext k
  rcases k with k | _ | _ <;> simp [mkStk, loopTM]
  rfl

/-- The planes of the looping program. -/
private noncomputable def lW : (loopTM M ein eo).K → ℕ
  | .inl k => (symList (loopTM M ein eo) (.inl k)).length
  | .inr _ => 1

/-- The bits of the stack symbols of the looping machine. -/
private noncomputable def lbit : ∀ k, Fin (lW ein eo k) → (loopTM M ein eo).Γ k → Bool
  | .inl k => fun j a => by
      classical exact decide ((symList (loopTM M ein eo) (.inl k))[(j : ℕ)]? = some a)
  | .inr _ => fun _ a => ein a

private theorem lsep : Sep (loopTM M ein eo) (lW ein eo) (lbit ein eo) := by
  classical
  rintro (k | b) a ha
  · have ha' : a ∈ symList (loopTM M ein eo) (.inl k) := by simpa [symList] using ha
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem ha'
    refine ⟨(Nat.zero_le i).trans_lt hi, fun b h => ?_⟩
    have := h ⟨i, hi⟩
    simp only [lbit, List.getElem?_eq_getElem hi, he] at this
    simpa using this
  · exact ⟨Nat.one_pos, fun b h => ein.injective (h ⟨0, Nat.one_pos⟩)⟩

end MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Loop

/-! ### The space of a simulated run -/

namespace MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Space
open _root_.Turing Function Cslib.Turing Cslib.Complexity.TM2ToMultiTape
open Cslib.Complexity.ClosestWorkTape MetaMathlibExt.TM2Program

variable {k : ℕ} {Λ σ : Type} {Q : Type} {input : List Bool}
variable (M : Λ → Stmt k Λ σ) (start : Λ) (initial : σ) (iIn iOut : Fin k)

/-- The tapes hold the stacks, with heads at a fixed offset from the stack heights. -/
private def Rep (K : Fin k → ℤ) (S : Fin k → List Bool) (c : Cfg k Bool Q input) : Prop :=
  ∀ i, Holds (S i) (c.workTapePos i) (c.workTapes i) ∧ c.workTapePos i = K i + (S i).length

private theorem step_tr {c : Cfg k Bool (Control k Λ σ) input} {q : Control k Λ σ}
    (h : c.state = some q) : (machine M start initial iIn iOut).step c =
      (tr M start initial iIn iOut q c.inputSymbol c.workTapeSymbols).apply c := by
  rw [machine, MultiTapeTM.step_of_state h, MultiTapeTM.tr_ofTr]

private theorem run_step (tm : MultiTapeTM k Bool Q) (c : Cfg k Bool Q input) (t : ℕ) :
    tm.runFrom c (t + 1) = tm.runFrom (tm.step c) t := iterate_succ_apply tm.step t c

private theorem pos_lip (tm : MultiTapeTM k Bool Q) (i : Fin k) (t : ℕ) (c : Cfg k Bool Q input) :
    |(tm.runFrom c t).workTapePos i - c.workTapePos i| ≤ t := by
  induction t generalizing c with
  | zero => simp [MultiTapeTM.runFrom]
  | succ t ih =>
    rw [run_step]
    have h1 := ih (tm.step c)
    have h2 : |(tm.step c).workTapePos i - c.workTapePos i| ≤ 1 := by
      cases hq : c.state with
      | none => rw [MultiTapeTM.step_of_halt hq]; simp
      | some q => rw [MultiTapeTM.step_of_state hq]; exact workTapePos_apply_le _ _ _
    push_cast
    have h3 := abs_add_le ((tm.runFrom (tm.step c) t).workTapePos i - (tm.step c).workTapePos i)
      ((tm.step c).workTapePos i - c.workTapePos i)
    rw [sub_add_sub_cancel] at h3
    omega

variable {K : Fin k → ℤ} {S : Fin k → List Bool}

private theorem low_sym {c : Cfg k Bool Q input} (hs : Rep K S c) (i : Fin k) (q : Option Q) :
    ((⟨0, workAction i none .neg, none, q⟩ : Action k Bool Q).apply c).workTapeSymbols i =
      (S i).head? := by
  have := read_top (hs i).1
  simpa [Cfg.workTapeSymbols, Action.apply, workAction, sub_eq_add_neg] using this

private theorem back_rep {c : Cfg k Bool Q input} (hs : Rep K S c) (i : Fin k) (q q' : Option Q) :
    Rep K S ((⟨0, workAction i none .pos, none, q'⟩ : Action k Bool Q).apply
      ((⟨0, workAction i none .neg, none, q⟩ : Action k Bool Q).apply c)) := by
  intro j
  by_cases hji : j = i
  · subst hji
    simpa [Action.apply, workAction] using hs j
  · simpa [Action.apply, workAction, update_of_ne hji] using hs j

private theorem pop_rep {c : Cfg k Bool Q input} (hs : Rep K S c) (i : Fin k) (q q' : Option Q) :
    Rep K (update S i (S i).tail) ((⟨0, workAction i (finishPop (S i).head?).1
      (finishPop (S i).head?).2, none, q'⟩ : Action k Bool Q).apply
      ((⟨0, workAction i none .neg, none, q⟩ : Action k Bool Q).apply c)) := by
  cases hi : S i with
  | nil =>
    have hu : update S i ([] : List Bool) = S := by rw [← hi, update_eq_self]
    simpa only [List.head?_nil, List.tail_nil, finishPop, hu] using back_rep hs i q q'
  | cons b xs =>
    intro j
    by_cases hji : j = i
    · subst hji
      obtain ⟨h1, h2⟩ := hs j
      rw [hi] at h1 h2
      refine ⟨?_, ?_⟩
      · simpa [Action.apply, workAction, finishPop, sub_eq_add_neg] using pop h1
      · simp [Action.apply, workAction, finishPop, h2]
        omega
    · simpa [Action.apply, workAction, update_of_ne hji] using hs j

private theorem push_rep {c : Cfg k Bool Q input} (hs : Rep K S c) (i : Fin k) (b : Bool)
    (q : Option Q) :
    Rep K (update S i (b :: S i))
      ((⟨0, workAction i (some (some b)) .pos, none, q⟩ : Action k Bool Q).apply c) := by
  intro j
  by_cases hji : j = i
  · subst hji
    refine ⟨by simpa [Action.apply, workAction] using push (hs j).1 b, ?_⟩
    simp [Action.apply, workAction, (hs j).2, add_assoc]
  · simpa [Action.apply, workAction, update_of_ne hji] using hs j

private theorem jump_rep {c : Cfg k Bool Q input} (hs : Rep K S c) (q : Option Q) :
    Rep K S ((jump q).apply c) := fun j => by simpa [Action.apply, jump] using hs j

private theorem stmt_run (s : Stmt k Λ σ) : ∀ (v : σ) (S : Fin k → List Bool)
    (c : Cfg k Bool (Control k Λ σ) input), c.state = some (.eval s v) → Rep K S c →
    ∃ t ≤ cost s, ((machine M start initial iIn iOut).runFrom c t).state =
        some (entry M (TM2.stepAux s v S).l (TM2.stepAux s v S).var) ∧
      Rep K (TM2.stepAux s v S).stk ((machine M start initial iIn iOut).runFrom c t) ∧
      ((machine M start initial iIn iOut).runFrom c t).output = c.output := by
  induction s with
  | push i f s ih =>
    intro v S c hq hs
    have h1 := step_tr M start initial iIn iOut hq
    rw [tr] at h1
    obtain ⟨t, ht, a1, a2, a3⟩ := ih v _ ((machine M start initial iIn iOut).step c)
      (by rw [h1]; rfl) (by rw [h1]; exact push_rep hs i (f v) _)
    refine ⟨t + 1, by simp only [cost]; omega, ?_⟩
    rw [run_step]
    exact ⟨a1, a2, a3.trans (by rw [h1]; simp [Action.apply])⟩
  | peek i f s ih =>
    intro v S c hq hs
    have h1 := step_tr M start initial iIn iOut hq
    rw [tr] at h1
    have hq2 : ((machine M start initial iIn iOut).step c).state =
      some (.read (.peek i f s) v) := by rw [h1]; rfl
    have h2 := step_tr M start initial iIn iOut hq2
    rw [tr, h1, low_sym hs] at h2
    obtain ⟨t, ht, a1, a2, a3⟩ := ih (f v (S i).head?) S ((machine M start initial iIn iOut).step
      ((machine M start initial iIn iOut).step c))
      (by rw [h1, h2]; rfl) (by rw [h1, h2]; exact back_rep hs i _ _)
    refine ⟨t + 1 + 1, by simp only [cost]; omega, ?_⟩
    rw [run_step, run_step]
    exact ⟨a1, a2, a3.trans (by rw [h1, h2]; simp [Action.apply])⟩
  | pop i f s ih =>
    intro v S c hq hs
    have h1 := step_tr M start initial iIn iOut hq
    rw [tr] at h1
    have hq2 : ((machine M start initial iIn iOut).step c).state =
      some (.read (.pop i f s) v) := by rw [h1]; rfl
    have h2 := step_tr M start initial iIn iOut hq2
    rw [tr, h1, low_sym hs] at h2
    obtain ⟨t, ht, a1, a2, a3⟩ := ih (f v (S i).head?) (update S i (S i).tail)
      ((machine M start initial iIn iOut).step ((machine M start initial iIn iOut).step c))
      (by rw [h1, h2]; rfl) (by rw [h1, h2]; exact pop_rep hs i _ _)
    refine ⟨t + 1 + 1, by simp only [cost]; omega, ?_⟩
    rw [run_step, run_step]
    exact ⟨a1, a2, a3.trans (by rw [h1, h2]; simp [Action.apply])⟩
  | load f s ih =>
    intro v S c hq hs
    have h1 := step_tr M start initial iIn iOut hq
    rw [tr] at h1
    obtain ⟨t, ht, a1, a2, a3⟩ := ih (f v) S ((machine M start initial iIn iOut).step c)
      (by rw [h1]; rfl) (by rw [h1]; exact jump_rep hs _)
    refine ⟨t + 1, by simp only [cost]; omega, ?_⟩
    rw [run_step]
    exact ⟨a1, a2, a3.trans (by rw [h1]; simp [Action.apply, jump])⟩
  | branch f s s' ih ih' =>
    intro v S c hq hs
    have h1 := step_tr M start initial iIn iOut hq
    rw [tr] at h1
    have : ∃ t ≤ max (cost s) (cost s'),
        ((machine M start initial iIn iOut).runFrom
          ((machine M start initial iIn iOut).step c) t).state =
          some (entry M (TM2.stepAux (.branch f s s') v S).l
              (TM2.stepAux (.branch f s s') v S).var) ∧
        Rep K (TM2.stepAux (.branch f s s') v S).stk ((machine M start initial iIn iOut).runFrom
          ((machine M start initial iIn iOut).step c) t) ∧
        ((machine M start initial iIn iOut).runFrom
          ((machine M start initial iIn iOut).step c) t).output =
            ((machine M start initial iIn iOut).step c).output := by
      cases hf : f v with
      | true =>
        obtain ⟨t, ht, a⟩ := ih v S ((machine M start initial iIn iOut).step c)
          (by rw [h1, hf]; rfl) (by rw [h1]; exact jump_rep hs _)
        exact ⟨t, ht.trans (le_max_left _ _), by simpa only [TM2.stepAux, hf, Bool.cond_true] using
            a⟩
      | false =>
        obtain ⟨t, ht, a⟩ := ih' v S ((machine M start initial iIn iOut).step c)
          (by rw [h1, hf]; rfl) (by rw [h1]; exact jump_rep hs _)
        exact ⟨t, ht.trans (le_max_right _ _), by simpa only [TM2.stepAux, hf, Bool.cond_false]
            using a⟩
    obtain ⟨t, ht, a1, a2, a3⟩ := this
    refine ⟨t + 1, by simp only [cost]; omega, ?_⟩
    rw [run_step]
    exact ⟨a1, a2, a3.trans (by rw [h1]; simp [Action.apply, jump])⟩
  | goto f =>
    intro v S c hq hs
    have h1 := step_tr M start initial iIn iOut hq
    rw [tr] at h1
    refine ⟨0 + 1, le_rfl, ?_⟩
    rw [run_step, h1]
    exact ⟨rfl, jump_rep hs _, by simp [MultiTapeTM.runFrom, Action.apply, jump]⟩
  | halt =>
    intro v S c hq hs
    have h1 := step_tr M start initial iIn iOut hq
    rw [tr] at h1
    refine ⟨0 + 1, le_rfl, ?_⟩
    rw [run_step, h1]
    exact ⟨rfl, jump_rep hs _, by simp [MultiTapeTM.runFrom, Action.apply, jump]⟩

private theorem prog_run [Fintype Λ] {n : ℕ} : ∀ {d e : StackCfg k Λ σ}, Run M n d e →
    ∀ c : Cfg k Bool (Control k Λ σ) input, c.state = some (entry M d.l d.var) → Rep K d.stk c →
    ∃ t ≤ cycleBound M * n, ((machine M start initial iIn iOut).runFrom c t).state =
        some (entry M e.l e.var) ∧ Rep K e.stk ((machine M start initial iIn iOut).runFrom c t) ∧
      ((machine M start initial iIn iOut).runFrom c t).output = c.output := by
  induction n with
  | zero =>
    intro d e h c h1 h2
    obtain rfl : d = e := Option.some.inj h
    exact ⟨0, Nat.zero_le _, h1, h2, rfl⟩
  | succ n ih =>
    intro d e h c h1 h2
    unfold Run at h
    rw [iterate_succ_apply] at h
    obtain ⟨l, v, S⟩ := d
    cases l with
    | none =>
      change (flip bind (TM2.step M))^[n] none = some e at h
      rw [MetaMathlibExt.TM2Program.iter_none (TM2.step M) n] at h
      cases h
    | some l =>
      obtain ⟨t, ht, a1, a2, a3⟩ := stmt_run M start initial iIn iOut (M l) v S c h1 h2
      obtain ⟨t', ht', b1, b2, b3⟩ := ih h _ a1 a2
      have hc : cost (M l) ≤ cycleBound M :=
        Finset.le_sup (f := fun l => cost (M l)) (Finset.mem_univ l)
      refine ⟨t + t', by rw [Nat.mul_succ]; omega, ?_⟩
      rw [MultiTapeTM.runFrom_add c t t']
      exact ⟨b1, b2, b3.trans a3⟩

end MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Space

/-! ### The space of a chain of runs -/

namespace MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Space
open _root_.Turing Function Cslib.Turing Cslib.Complexity.TM2ToMultiTape
open Cslib.Complexity.ClosestWorkTape MetaMathlibExt.TM2Program

variable {k : ℕ} {Λ σ : Type}

private theorem multi [Fintype Λ] [Finite σ] (M : Λ → Stmt k Λ σ) (start : Λ) (initial : σ)
    (io : Fin k) :
    ∃ (N : ℕ) (tm : MultiTapeTM k Bool (Fin N)), ∀ (x : List Bool) (n T B : ℕ)
      (d : ℕ → StackCfg k Λ σ) (b : Bool), d 0 = ⟨some start, initial, loaded io x⟩ →
      (∀ i < n, RunLe M T (d i) (d (i + 1))) → (d n).l = none → (d n).stk io = [b] →
      (∀ i ≤ n, ∀ j, ((d i).stk j).length ≤ B) →
      tm.Computes x [b] ∧
        tm.RunsInSpace x (k * (2 * (5 * x.length + 8 + B + cycleBound M * T) + 1)) ∧
        ∃ τ, tm.RunsInTime x τ := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (Live M)
  refine ⟨N, finMachine M start initial io io e, fun x n T B d b h0 hd hn hb hB => ?_⟩
  let m := machine M start initial io io
  let c₀ : Cfg k Bool (Control k Λ σ) x := m.initCfg x
  obtain ⟨CT, hCT⟩ : ∃ CT, CT = cycleBound M * T := ⟨_, rfl⟩
  have hload := load_input M start initial io io (input := x)
  obtain ⟨A, hA⟩ : ∃ A, A = x.length + 1 + (x.length + 1) := ⟨_, rfl⟩
  rw [← hA] at hload
  obtain ⟨hr, ho⟩ := hload
  obtain ⟨K, hKd⟩ : ∃ K : Fin k → ℤ, ∀ i, K i = (m.runFrom c₀ A).workTapePos i -
    ((loaded io x i).length : ℤ) := ⟨_, fun _ => rfl⟩
  have hadd : ∀ τ r, m.runFrom c₀ (τ + r) = m.runFrom (m.runFrom c₀ τ) r :=
    fun τ r => MultiTapeTM.runFrom_add c₀ τ r
  have hp0 : ∀ s i, |(m.runFrom c₀ s).workTapePos i| ≤ s := fun s i => by
    have := pos_lip m i s c₀
    have h0 : c₀.workTapePos i = 0 := rfl
    rwa [h0, sub_zero] at this
  have hlen : ∀ i, (loaded io x i).length ≤ x.length := by
    intro i
    by_cases h : i = io
    · subst h; simp [loaded]
    · simp [loaded, h]
  have hK : ∀ i, |K i| ≤ 3 * x.length + 2 := by
    intro i
    have h1 := hp0 A i
    have h2 := hlen i
    have h3 := hKd i
    rw [abs_le] at *
    omega
  have key : ∀ i ≤ n, ∃ τ, (m.runFrom c₀ τ).state = some (entry M (d i).l (d i).var) ∧
      Rep K (d i).stk (m.runFrom c₀ τ) ∧ (m.runFrom c₀ τ).output = [] ∧
      ∀ s ≤ τ, ∀ j, |(m.runFrom c₀ s).workTapePos j| ≤ ((5 * x.length + 4 + B + CT : ℕ) : ℤ) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨A, by rw [h0]; exact hr.1, ?_, ho, fun s hs j => ?_⟩
      · rw [h0]; exact fun j => ⟨hr.2 j, by rw [hKd]; simp⟩
      · exact (hp0 s j).trans (by omega)
    | succ i ih =>
      intro hi
      obtain ⟨τ, a1, a2, a3, a4⟩ := ih (by omega)
      obtain ⟨t', ht', hrun⟩ := hd i (by omega)
      obtain ⟨t, ht, b1, b2, b3⟩ := prog_run M start initial io io hrun _ a1 a2
      refine ⟨τ + t, by rw [hadd]; exact b1, by rw [hadd]; exact b2, by
        rw [hadd]; exact b3.trans a3, fun s hs j => ?_⟩
      rcases le_total s τ with h | h
      · exact a4 s h j
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
        have h1 := pos_lip m j r (m.runFrom c₀ τ)
        rw [← hadd] at h1
        have h2 := (a2 j).2
        have h3 := hB i (by omega) j
        have h4 := hK j
        have h5 : t ≤ CT := hCT ▸ ht.trans (Nat.mul_le_mul_left _ ht')
        rw [abs_le] at *
        omega
  obtain ⟨τ, a1, a2, a3, a4⟩ := key n le_rfl
  have hq : (m.runFrom c₀ τ).state = some .flush := by rw [a1, hn]; rfl
  obtain ⟨f1, f2⟩ := flush_output M start initial io io (d n).stk [b] _ hq (fun j => (a2 j).1) hb
  have f1' : (m.runFrom c₀ (τ + 4)).Halted := by rw [hadd]; exact f1
  have f2' : (m.runFrom c₀ (τ + 4)).output = [b] := by
    rw [hadd]; exact f2.trans (by rw [a3]; rfl)
  have hfour : ∀ r ≤ 4, ∀ j, |(m.runFrom c₀ (τ + r)).workTapePos j| ≤
      ((5 * x.length + 8 + B + CT : ℕ) : ℤ) := by
    intro r hr j
    have h1 := pos_lip m j r (m.runFrom c₀ τ)
    rw [← hadd] at h1
    have h2 := a4 τ le_rfl j
    rw [abs_le] at *
    omega
  have hall : ∀ s j, |(m.runFrom c₀ s).workTapePos j| ≤ ((5 * x.length + 8 + B + CT : ℕ) : ℤ) := by
    intro s j
    rcases le_total s τ with h | h
    · exact (a4 s h j).trans (by omega)
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
      rcases le_total r 4 with hr | hr
      · exact hfour r hr j
      · rw [MultiTapeTM.runFrom_eq_of_halt m c₀ (by omega : τ + 4 ≤ τ + r) f1']
        exact hfour 4 le_rfl j
  have hf := fun t => forget_run M start initial io io e x t
  have hhalt : ((finMachine M start initial io io e).runFrom
      ((finMachine M start initial io io e).initCfg x) (τ + 4)).Halted := by
    have hs := congrArg Cfg.state (hf (τ + 4))
    rw [show ((machine M start initial io io).runFrom _ (τ + 4)).state = none from f1'] at hs
    exact Option.map_eq_none_iff.mp hs
  refine ⟨⟨τ + 4, hhalt, (congrArg Cfg.output (hf (τ + 4))).trans f2'⟩, ?_,
    τ + 4, MultiTapeTM.runsInTime_of_halted hhalt⟩
  intro p
  rw [← hCT]
  refine (MultiTapeNTM.RunPath.space_le_sum_card p.toRunPath
    (S := fun _ => window (5 * x.length + 8 + B + CT)) ?_).trans (by simp [card_window])
  intro c hc i
  obtain ⟨t, rfl⟩ := hc
  rw [MultiTapeTM.runPath_apply_eq_runFrom, p.head_eq, mem_window]
  have h1 := hall t i
  have h2 : ((finMachine M start initial io io e).runFrom
      ((finMachine M start initial io io e).initCfg x) t).workTapePos i =
      (m.runFrom c₀ t).workTapePos i := congrArg (fun c => Cfg.workTapePos c i) (hf t)
  rw [h2]
  rw [abs_le] at h1
  omega

end MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Space

/-! ### Bounded iteration of a polynomial-time map is in polynomial space -/

namespace MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Loop
open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Recursive
open MetaMathlibExt.TM2Iteration MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.TM2Composition (X eval_mono)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

private theorem poly_le (p : Polynomial ℕ) : ∃ c d : ℕ, ∀ n, p.eval n ≤ c * n ^ d + c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c, d, h⟩ := hp
    obtain ⟨c', d', h'⟩ := hq
    refine ⟨2 * (c + c'), d + d', fun n => ?_⟩
    have key : ∀ a b : ℕ, n ^ a ≤ n ^ (a + b) + 1 := by
      intro a b
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rcases Nat.eq_zero_or_pos a with rfl | ha
        · simp
        · simp [Nat.zero_pow ha]
      · exact (Nat.pow_le_pow_right hn (Nat.le_add_right a b)).trans (Nat.le_succ _)
    have h1 := Nat.mul_le_mul_left c (key d d')
    have h2 := Nat.mul_le_mul_left c' (key d' d)
    rw [add_comm d' d] at h2
    have h3 := h n
    have h4 := h' n
    rw [Polynomial.eval_add]
    generalize n ^ (d + d') = Z at *
    generalize c * n ^ d = u at *
    generalize c' * n ^ d' = v at *
    have h5 : 2 * (c + c') * Z = c * Z + c' * Z + (c * Z + c' * Z) := by ring
    rw [Nat.mul_add] at h1 h2
    omega
  | monomial d c => exact ⟨c, d, fun n => by simp⟩

/-- The canonical encoding of a word: each bit is framed. -/
private def enc (w : List Bool) : List Bool := w.flatMap fun b => [true, b, false]

private theorem enc_eq (w : List Bool) : MetaMathlibExt.BitstringEncoding.bitEncode w = enc w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change true :: b :: false :: MetaMathlibExt.BitstringEncoding.bitEncode w = _
    rw [ih]; rfl

private theorem length_enc (w : List Bool) : (enc w).length = 3 * w.length := length_trip w

private theorem mem_PSPACE_of_loop {L : DecisionProblem} {f : List Bool → List Bool}
    (hf : IsPolyTime f)
    (q : Polynomial ℕ)
    (h : ∀ x, ∃ (n : ℕ) (g : ℕ → List Bool), g 0 = true :: x ∧
      (∀ i < n, f (g i) = false :: g (i + 1)) ∧ f (g n) = [true, L x] ∧
      ∀ i ≤ n, (g i).length ≤ q.eval x.length) :
    L ∈ Cslib.Complexity.Classes.PSPACE := by
  obtain ⟨m⟩ := hf
  let M := m.tm
  let ein : X M ≃ Bool := m.inputAlphabet
  let eo : M.Γ M.k₁ ≃ Bool := m.outputAlphabet
  have hrun : ∀ w, ∃ n ≤ m.time.eval (3 * w.length),
      Run M.m n (initList M ((enc w).map ein.symm)) (haltList M ((enc (f w)).map eo.symm)) := by
    intro w
    have h1 : (m.outputsFun w).steps ≤
      m.time.eval (MetaMathlibExt.BitstringEncoding.bitEncode w).length :=
          (m.outputsFun w).steps_le_m
    have h2 : Run M.m (m.outputsFun w).steps
      (initList M ((MetaMathlibExt.BitstringEncoding.bitEncode w).map ein.symm))
      (haltList M ((MetaMathlibExt.BitstringEncoding.bitEncode (f w)).map eo.symm)) :=
        (m.outputsFun w).evals_in_steps
    rw [enc_eq, length_enc] at h1
    rw [enc_eq, enc_eq] at h2
    exact ⟨_, h1, h2⟩
  let tm := loopTM M ein eo
  let W := lW ein eo
  let bit := lbit ein eo
  let io : Fin (num tm W) := idx tm W ⟨.inr true, ⟨0, Nat.one_pos⟩⟩
  obtain ⟨N, T, hT⟩ := Space.multi (fun l => tr tm W bit (tm.m l)) tm.main
    (tm.initialState, fun _ => none) io
  let CB := Cslib.Complexity.TM2ToMultiTape.cycleBound (fun l => tr tm W bit (tm.m l))
  -- the run on one input
  have main : ∀ x, T.Computes x [L x] ∧
      T.RunsInSpace x (num tm W * (2 * (5 * x.length + 8 + (3 * q.eval x.length + 1) +
        CB * (m.time.eval (3 * q.eval x.length) + (12 * q.eval x.length + 9))) + 1)) ∧
      ∃ τ, T.RunsInTime x τ := by
    intro x
    obtain ⟨n, g, g0, g1, g2, g3⟩ := h x
    let D : ℕ → tm.Cfg := fun j => if j = 0 then initList tm (x.map ein.symm) else
      if j ≤ n + 1 then st ein (enc (g (j - 1))) else
        ⟨none, (M.initialState, none), mkStk M (fun _ => []) [] [ein.symm (L x)]⟩
    have D0 : D 0 = initList tm (x.map ein.symm) := rfl
    have D1 : ∀ j ≤ n, D (j + 1) = st ein (enc (g j)) := fun j hj =>
      (ite_eq_right (Nat.succ_ne_zero j)).trans (ite_eq_left (by omega))
    have D2 : D (n + 2) = ⟨none, (M.initialState, none),
      mkStk M (fun _ => []) [] [ein.symm (L x)]⟩ :=
      (ite_eq_right (Nat.succ_ne_zero _)).trans (ite_eq_right (by omega))
    have hinit : initList tm (x.map ein.symm) = ⟨some (cntP M (ein.symm true)),
      (M.initialState, none), mkStk M (fun _ => []) [] (x.map ein.symm)⟩ := init_loop ein eo _
    have hx : x.length + 1 ≤ q.eval x.length := by
      have := g3 0 (Nat.zero_le _); rw [g0] at this; simpa using this
    have hstep : ∀ j < n + 2, RunLe tm.m (m.time.eval (3 * q.eval x.length) +
        (12 * q.eval x.length + 9)) (D j) (D (j + 1)) := by
      intro j hj
      rcases j with _ | j
      · rw [D0, D1 0 (Nat.zero_le _), g0, hinit]
        exact ⟨_, by omega, start_run ein eo x⟩
      · rw [D1 j (by omega)]
        obtain ⟨s, hs, hr⟩ := hrun (g j)
        have hs' := hs.trans (eval_mono m.time (Nat.mul_le_mul_left 3 (g3 j (by omega))))
        rcases Nat.lt_or_ge j n with hjn | hjn
        · rw [D1 (j + 1) hjn]
          rw [g1 j hjn] at hr
          have := g3 (j + 1) hjn
          exact ⟨_, by rw [length_enc]; omega, round_false ein eo hr⟩
        · obtain rfl : j = n := by omega
          rw [D2]
          rw [g2] at hr
          exact ⟨_, by omega, round_true ein eo hr⟩
    have hrel : ∀ j ≤ n + 2, Relevant tm (D j).stk := by
      intro j
      induction j with
      | zero => intro _; rw [D0]; exact relevant_initList tm _
      | succ j ih =>
        intro hj
        obtain ⟨s, -, hr⟩ := hstep j (by omega)
        exact (tr_run (lsep ein eo) (ih (by omega)) hr).2
    have hend : pcfg tm W bit (D (n + 2)) = ⟨none, ((M.initialState, none), fun _ => none),
        plp tm W bit (mkStk M (fun _ => []) [] [ein.symm (L x)]) ∘ (idx tm W).symm⟩ := by
      rw [D2]; rfl
    refine hT x (n + 2) _ (3 * q.eval x.length + 1) (fun j => pcfg tm W bit (D j)) (L x) ?_ ?_ ?_
        ?_ ?_
    · rw [D0, hinit]
      refine congrArg (fun S => (⟨some tm.main, (tm.initialState, fun _ => none), S⟩ :
        Cslib.Complexity.TM2ToMultiTape.StackCfg (num tm W) tm.Λ (tm.σ × Buf tm W)))
        (?_ : plp tm W bit (mkStk M (fun _ => []) [] (x.map ein.symm)) ∘ (idx tm W).symm =
          Cslib.Complexity.TM2ToMultiTape.loaded io x)
      funext i
      obtain ⟨⟨k, j⟩, rfl⟩ := (idx tm W).surjective i
      by_cases hk : (⟨k, j⟩ : Pl tm W) = ⟨.inr true, ⟨0, Nat.one_pos⟩⟩
      · rw [hk]
        rw [comp_apply, Equiv.symm_apply_apply, Cslib.Complexity.TM2ToMultiTape.loaded, update_self]
        change (x.map ein.symm).map (fun a => ein a) = x
        simp
      · rw [Cslib.Complexity.TM2ToMultiTape.loaded, update_of_ne ((idx tm W).injective.ne hk)]
        rw [comp_apply, Equiv.symm_apply_apply]
        rcases k with k | _ | _
        · rfl
        · rfl
        · exact absurd (by
            obtain ⟨j, hj⟩ := j
            have hj' : j < 1 := hj
            obtain rfl : j = 0 := by omega
            rfl) hk
    · intro j hj
      obtain ⟨s, hs, hr⟩ := hstep j hj
      exact ⟨s, hs, (tr_run (lsep ein eo) (hrel j (by omega)) hr).1⟩
    · rw [hend]
    · rw [hend]
      change plp tm W bit (mkStk M (fun _ => []) [] [ein.symm (L x)])
        ((idx tm W).symm (idx tm W ⟨.inr true, ⟨0, Nat.one_pos⟩⟩)) = _
      rw [Equiv.symm_apply_apply]
      change [ein (ein.symm (L x))] = _
      rw [Equiv.apply_symm_apply]
    · intro j hj i
      change (plp tm W bit (D j).stk ((idx tm W).symm i)).length ≤ _
      rw [plp, List.length_map]
      generalize ((idx tm W).symm i).1 = k
      rcases j with _ | j
      · rw [D0, hinit]
        rcases k with k | _ | _
        · exact Nat.zero_le _
        · exact Nat.zero_le _
        · change (x.map ein.symm).length ≤ _
          rw [List.length_map]; omega
      · rcases Nat.lt_or_ge n j with hjn | hjn
        · obtain rfl : j = n + 1 := by omega
          rw [D2]
          rcases k with k | _ | _
          · exact Nat.zero_le _
          · exact Nat.zero_le _
          · change [ein.symm (L x)].length ≤ _
            simp
        · rw [D1 j hjn]
          rcases k with k | _ | _
          · change (update (fun _ => []) M.k₀ ((enc (g j)).map ein.symm) k).length ≤ _
            by_cases hk : k = M.k₀
            · subst hk; rw [update_self, List.length_map, length_enc]; have := g3 j hjn; omega
            · rw [update_of_ne hk]; exact Nat.zero_le _
          · exact Nat.zero_le _
          · exact Nat.zero_le _
  choose hc hs τ hτ using main
  let S : Polynomial ℕ := Polynomial.C (num tm W) * (Polynomial.C 2 * (Polynomial.C 5 * Polynomial.X
    + Polynomial.C 8 + (Polynomial.C 3 * q + Polynomial.C 1) + Polynomial.C CB *
        (m.time.comp (Polynomial.C 3 * q) +
      (Polynomial.C 12 * q + Polynomial.C 9))) + Polynomial.C 1)
  obtain ⟨c, d, hcd⟩ := poly_le S
  refine Set.mem_iUnion.mpr ⟨d, Cslib.Turing.MultiTapeTM.mem_DSPACE_iff.mpr
    ⟨c, c, num tm W, Fin N, inferInstance, T, fun w => ?_, fun w => (hs w).mono ?_,
      fun n => Finset.univ.sup fun v : List.Vector Bool n => τ v.toList, fun w => (hτ w).mono ?_⟩⟩
  · have : _root_.Turing.MultiTapeTM.indicator (Cslib.Complexity.Classes.langOf L) w = L w := by
      cases hL : L w <;>
        simp [_root_.Turing.MultiTapeTM.indicator, Cslib.Complexity.Classes.langOf, hL]
    rw [this]; exact hc w
  · refine le_trans (le_of_eq ?_) (hcd w.length)
    simp only [S, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_comp]
  · exact Finset.le_sup (f := fun v : List.Vector Bool w.length => τ v.toList)
      (Finset.mem_univ ⟨w, rfl⟩)

end MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Loop

/-! ### The squaring game -/

namespace MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Game
open Function

/-- The player who sets variable `v` wins the game in which the two players set the `r` variables
`v, v + 1, ...` in turn and the player to move at the end wins when `Φ` fails. -/
private def Val (Φ : (ℕ → Bool) → Prop) : ℕ → ℕ → (ℕ → Bool) → Prop
  | 0, _, σ => ¬ Φ σ
  | r + 1, v, σ => ∃ b, ¬ Val Φ r (v + 1) (update σ v b)

/-- The second player wins when `r` pairs of variables, from pair `p` on, are still to be set. -/
private def Good (Φ : (ℕ → Bool) → Prop) (r p : ℕ) (σ : ℕ → Bool) : Prop := ¬ Val Φ (2 * r) (2 * p)
    σ

/-- Two assignments agree below `v`. -/
private def Agr (v : ℕ) (σ τ : ℕ → Bool) : Prop := ∀ u < v, σ u = τ u

variable {Φ : (ℕ → Bool) → Prop}

private theorem good_zero {p : ℕ} {σ : ℕ → Bool} : Good Φ 0 p σ ↔ Φ σ := not_not

private theorem good_succ {r p : ℕ} {σ : ℕ → Bool} : Good Φ (r + 1) p σ ↔
    ∀ b, ∃ b', Good Φ r (p + 1) (update (update σ (2 * p) b) (2 * p + 1) b') := by
  change ¬ (∃ b, ¬ ∃ b', ¬ Val Φ (2 * r) (2 * p + 1 + 1) _) ↔ _
  rw [not_exists]
  exact forall_congr' fun b => not_not

private theorem play (r : ℕ) {s p : ℕ} {σ : ℕ → Bool} (h : Good Φ (r + s) p σ) (b : ℕ → Bool) :
    ∃ τ, Agr (2 * p) σ τ ∧ (∀ q, p ≤ q → q < p + r → τ (2 * q) = b q) ∧ Good Φ s (p + r) τ := by
  induction r generalizing p σ with
  | zero => exact ⟨σ, fun _ _ => rfl, fun q h1 h2 => by omega, by simpa using h⟩
  | succ r ih =>
    rw [show r + 1 + s = r + s + 1 by omega, good_succ] at h
    obtain ⟨b', h⟩ := h (b p)
    obtain ⟨τ, h1, h2, h3⟩ := ih h
    refine ⟨τ, fun u hu => ?_, fun q hq hq' => ?_, by rwa [show p + (r + 1) = p + 1 + r by omega]⟩
    · rw [← h1 u (by omega), update_of_ne (by omega), update_of_ne (by omega)]
    · rcases Nat.eq_or_lt_of_le hq with rfl | hq
      · rw [← h1 _ (by omega), update_of_ne (by omega), update_self]
      · exact h2 q hq (by omega)

private theorem force (r : ℕ) {s p : ℕ} {σ : ℕ → Bool} (u : ℕ → Bool)
    (H : ∀ τ, Agr (2 * p) σ τ → (∀ q, p ≤ q → q < p + r → τ (2 * q + 1) = u q) →
      Good Φ s (p + r) τ) : Good Φ (r + s) p σ := by
  induction r generalizing p σ with
  | zero => simpa using H σ (fun _ _ => rfl) (fun q h1 h2 => by omega)
  | succ r ih =>
    rw [show r + 1 + s = r + s + 1 by omega, good_succ]
    refine fun b => ⟨u p, ih fun τ h1 h2 => ?_⟩
    rw [show p + 1 + r = p + (r + 1) by omega]
    refine H τ (fun x hx => ?_) fun q hq hq' => ?_
    · rw [← h1 x (by omega), update_of_ne (by omega), update_of_ne (by omega)]
    · rcases Nat.eq_or_lt_of_le hq with rfl | hq
      · rw [← h1 _ (by omega), update_self]
      · exact h2 q hq (by omega)

private theorem forceBlock {r s p : ℕ} {σ : ℕ → Bool} (hr : 0 < r)
    (H : ∀ b, ∃ u : ℕ → Bool, ∀ τ, Agr (2 * p) σ τ → τ (2 * p) = b →
      (∀ q, p ≤ q → q < p + r → τ (2 * q + 1) = u q) → Good Φ s (p + r) τ) :
    Good Φ (r + s) p σ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [show r.succ + s = r + s + 1 by omega, good_succ]
  intro b
  obtain ⟨u, hu⟩ := H b
  refine ⟨u p, force r u fun τ h1 h2 => ?_⟩
  rw [show p + 1 + r = p + r.succ by omega]
  refine hu τ (fun x hx => ?_) ?_ fun q hq hq' => ?_
  · rw [← h1 x (by omega), update_of_ne (by omega), update_of_ne (by omega)]
  · rw [← h1 _ (by omega), update_of_ne (by omega), update_self]
  · rcases Nat.eq_or_lt_of_le hq with rfl | hq
    · rw [← h1 _ (by omega), update_self]
    · exact h2 q hq (by omega)

/-! ### Repeated squaring as a game -/

/-- The variable of the second player at offset `o` of block `i`. -/
private def gv (N i o : ℕ) : ℕ := 2 * (i * (3 * N) + o) + 1

/-- The variable of the first player that selects a half in block `i`. -/
private def fv (N i : ℕ) : ℕ := 2 * (i * (3 * N))

/-- The link between blocks `i` and `i + 1` at bit `j`. -/
private def Link (N : ℕ) (σ : ℕ → Bool) (i j : ℕ) : Prop :=
  σ (gv N (i + 1) j) = (if σ (fv N (i + 1)) then σ (gv N i (2 * N + j)) else σ (gv N i j)) ∧
    σ (gv N (i + 1) (N + j)) =
      if σ (fv N (i + 1)) then σ (gv N i (N + j)) else σ (gv N i (2 * N + j))

/-- The final condition of the squaring game. -/
private def Phi (N T : ℕ) (G : (ℕ → Bool) → ℕ → Bool) (init : ℕ → Bool) (acc : ℕ) (σ : ℕ → Bool) :
    Prop :=
  (∀ j < N, σ (gv N 0 j) = init j) ∧ σ (gv N 0 (N + acc)) = false ∧
    (∀ i < T, ∀ j < N, Link N σ i j) ∧
    ∀ j < N, σ (gv N T (N + j)) = G (fun x => σ (gv N T x)) j

variable {N T : ℕ} {G : (ℕ → Bool) → ℕ → Bool} {init : ℕ → Bool} {acc : ℕ}

private theorem iter_congr (hG : ∀ c d : ℕ → Bool, (∀ j < N, c j = d j) → ∀ j < N, G c j = G d j)
    (m : ℕ) {c d : ℕ → Bool} (h : ∀ j < N, c j = d j) : ∀ j < N, G^[m] c j = G^[m] d j := by
  induction m generalizing c d with
  | zero => exact h
  | succ m ih => exact ih (hG c d h)

private theorem gv_lt {i i' o : ℕ} (hi : i < i') (ho : o < 3 * N) : gv N i o < 2 * (i' * (3 * N))
    := by
  have h : (i + 1) * (3 * N) ≤ i' * (3 * N) := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at h
  unfold gv
  omega

private theorem fv_lt {i i' : ℕ} (hi : i < i') (hN : 0 < N) : fv N i < 2 * (i' * (3 * N)) := by
  have h : (i + 1) * (3 * N) ≤ i' * (3 * N) := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at h
  unfold fv
  omega

private theorem link_congr {σ τ : ℕ → Bool} {i i' j : ℕ} (h : Agr (2 * (i' * (3 * N))) σ τ)
    (hi : i + 1 < i') (hj : j < N) : Link N σ i j ↔ Link N τ i j := by
  unfold Link
  rw [h _ (gv_lt hi (by omega)), h _ (gv_lt hi (by omega)), h _ (fv_lt hi (by omega)),
    h _ (gv_lt (Nat.lt_of_succ_lt hi) (by omega)), h _ (gv_lt (Nat.lt_of_succ_lt hi) (by omega)),
    h _ (gv_lt (Nat.lt_of_succ_lt hi) (by omega))]

private theorem finish {s p : ℕ} {σ : ℕ → Bool} (h : Good Φ s p σ) : ∃ τ, Agr (2 * p) σ τ ∧ Φ τ :=
    by
  obtain ⟨τ, h1, -, h3⟩ := play s (s := 0) h (fun _ => false)
  exact ⟨τ, h1, good_zero.mp h3⟩

private theorem sound (hN : 0 < N)
    (hG : ∀ c d : ℕ → Bool, (∀ j < N, c j = d j) → ∀ j < N, G c j = G d j) :
    ∀ (k i : ℕ) (σ : ℕ → Bool), i + k = T →
      Good (Phi N T G init acc) (k * (3 * N)) ((i + 1) * (3 * N)) σ →
      ∀ j < N, G^[2 ^ k] (fun x => σ (gv N i x)) j = σ (gv N i (N + j)) := by
  intro k
  induction k with
  | zero =>
    intro i σ hi h j hj
    rw [Nat.zero_mul, good_zero] at h
    obtain rfl : i = T := by omega
    exact (h.2.2.2 j hj).symm
  | succ k ih =>
    intro i σ hi h
    rw [show (k + 1) * (3 * N) = 3 * N + k * (3 * N) by ring] at h
    have key : ∀ b : Bool, ∀ j < N,
        G^[2 ^ k] (fun x => if b then σ (gv N i (2 * N + x)) else σ (gv N i x)) j =
          if b then σ (gv N i (N + j)) else σ (gv N i (2 * N + j)) := by
      intro b
      obtain ⟨τ, h1, h2, h3⟩ := play _ h (fun _ => b)
      have hb : τ (fv N (i + 1)) = b := h2 ((i + 1) * (3 * N)) le_rfl (by omega)
      rw [show (i + 1) * (3 * N) + 3 * N = (i + 1 + 1) * (3 * N) by ring] at h3
      obtain ⟨ρ, g1, g2⟩ := finish h3
      have hl : ∀ j < N, Link N τ i j := fun j hj =>
        (link_congr g1 (Nat.lt_succ_self _) hj).mpr (g2.2.2.1 i (by omega) j hj)
      have hr : ∀ o < 3 * N, σ (gv N i o) = τ (gv N i o) := fun o ho =>
        h1 _ (gv_lt (Nat.lt_succ_self _) ho)
      intro j hj
      rw [hr _ (by omega), hr _ (by omega)]
      have e := (hl j hj).2
      rw [hb] at e
      rw [← e, ← ih (i + 1) τ (by omega) h3 j hj]
      refine iter_congr hG _ (fun x hx => ?_) j hj
      have e := (hl x hx).1
      rw [hb] at e
      rw [e, hr _ (by omega), hr _ (by omega)]
    intro j hj
    have h0 := key false
    have h1 := key true
    simp only [Bool.false_eq_true, ite_false, ite_true] at h0 h1
    rw [pow_succ, Nat.mul_two, iterate_add_apply, ← h1 j hj]
    exact iter_congr hG _ h0 j hj

private theorem complete (hN : 0 < N)
    (hG : ∀ c d : ℕ → Bool, (∀ j < N, c j = d j) → ∀ j < N, G c j = G d j) (ha : acc < N) :
    ∀ (k i : ℕ) (σ : ℕ → Bool), i + k = T → (∀ j < N, σ (gv N 0 j) = init j) →
      σ (gv N 0 (N + acc)) = false → (∀ i' < i, ∀ j < N, Link N σ i' j) →
      (∀ j < N, G^[2 ^ k] (fun x => σ (gv N i x)) j = σ (gv N i (N + j))) →
      (0 < k → ∀ j < N, σ (gv N i (2 * N + j)) = G^[2 ^ (k - 1)] (fun x => σ (gv N i x)) j) →
      Good (Phi N T G init acc) (k * (3 * N)) ((i + 1) * (3 * N)) σ := by
  intro k
  induction k with
  | zero =>
    intro i σ hi c1 c2 c3 c4 _
    obtain rfl : i = T := by omega
    rw [Nat.zero_mul, good_zero]
    exact ⟨c1, c2, c3, fun j hj => (c4 j hj).symm⟩
  | succ k ih =>
    intro i σ hi c1 c2 c3 c4 c5
    rw [show (k + 1) * (3 * N) = 3 * N + k * (3 * N) by ring]
    refine forceBlock (by omega) fun b => ?_
    obtain ⟨L, hL⟩ : ∃ L : ℕ → Bool, L = fun x => if b then σ (gv N i (2 * N + x)) else
      σ (gv N i x) := ⟨_, rfl⟩
    refine ⟨fun q => if q - (i + 1) * (3 * N) < N then L (q - (i + 1) * (3 * N)) else
      if q - (i + 1) * (3 * N) < 2 * N then
        (if b then σ (gv N i (N + (q - (i + 1) * (3 * N) - N))) else
          σ (gv N i (2 * N + (q - (i + 1) * (3 * N) - N)))) else
        G^[2 ^ (k - 1)] L (q - (i + 1) * (3 * N) - 2 * N), fun τ h1 h2 h3 => ?_⟩
    have hs : ∀ i' ≤ i, ∀ o < 3 * N, τ (gv N i' o) = σ (gv N i' o) := fun i' hi' o ho =>
      (h1 _ (gv_lt (Nat.lt_succ_of_le hi') ho)).symm
    have t1 : ∀ j < N, τ (gv N (i + 1) j) = L j := fun j hj => by
      have := h3 ((i + 1) * (3 * N) + j) (by omega) (by omega)
      beta_reduce at this
      rw [Nat.add_sub_cancel_left, ite_eq_left hj] at this
      exact this
    have t2 : ∀ j < N, τ (gv N (i + 1) (N + j)) =
        if b then σ (gv N i (N + j)) else σ (gv N i (2 * N + j)) := fun j hj => by
      have := h3 ((i + 1) * (3 * N) + (N + j)) (by omega) (by omega)
      beta_reduce at this
      rw [Nat.add_sub_cancel_left, ite_eq_right (by omega), ite_eq_left (by omega),
        Nat.add_sub_cancel_left] at this
      exact this
    have t3 : ∀ j < N, τ (gv N (i + 1) (2 * N + j)) = G^[2 ^ (k - 1)] L j := fun j hj => by
      have := h3 ((i + 1) * (3 * N) + (2 * N + j)) (by omega) (by omega)
      beta_reduce at this
      rw [Nat.add_sub_cancel_left, ite_eq_right (by omega), ite_eq_right (by omega),
        Nat.add_sub_cancel_left] at this
      exact this
    have hc : ∀ m, ∀ j < N, G^[m] (fun x => τ (gv N (i + 1) x)) j = G^[m] L j := fun m =>
      iter_congr hG m t1
    rw [show (i + 1) * (3 * N) + 3 * N = (i + 1 + 1) * (3 * N) by ring]
    refine ih (i + 1) τ (by omega) (fun j hj => ?_) ?_ (fun i' hi' j hj => ?_) (fun j hj => ?_)
      fun hk j hj => ?_
    · rw [hs 0 (Nat.zero_le _) _ (by omega), c1 j hj]
    · rw [hs 0 (Nat.zero_le _) _ (by omega), c2]
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi') with rfl | hi'
      · have hb : τ (fv N (i' + 1)) = b := h2
        unfold Link
        rw [t1 j hj, t2 j hj, hb, hs i' le_rfl _ (by omega), hs i' le_rfl _ (by omega),
          hs i' le_rfl _ (by omega), hL]
        exact ⟨rfl, rfl⟩
      · exact (link_congr h1 (by omega) hj).mp (c3 i' hi' j hj)
    · rw [hc _ j hj, t2 j hj, hL]
      have c6 := c5 (Nat.succ_pos k)
      rw [Nat.succ_sub_one] at c6
      cases b with
      | false => simpa using (c6 j hj).symm
      | true =>
        simp only [ite_true]
        rw [← c4 j hj, pow_succ, Nat.mul_two, iterate_add_apply]
        exact iter_congr hG _ c6 j hj
    · rw [hc _ j hj, t3 j hj]

private theorem good_iff (hN : 0 < N)
    (hG : ∀ c d : ℕ → Bool, (∀ j < N, c j = d j) → ∀ j < N, G c j = G d j) (ha : acc < N)
    (σ : ℕ → Bool) : Good (Phi N T G init acc) ((T + 1) * (3 * N)) 0 σ ↔
      G^[2 ^ T] init acc = false := by
  rw [show (T + 1) * (3 * N) = 3 * N + T * (3 * N) by ring]
  constructor
  · intro h
    obtain ⟨τ, -, -, h3⟩ := play _ h (fun _ => false)
    rw [show 0 + 3 * N = (0 + 1) * (3 * N) by ring] at h3
    obtain ⟨ρ, g1, g2⟩ := finish h3
    have hr : ∀ o < 3 * N, τ (gv N 0 o) = ρ (gv N 0 o) := fun o ho =>
      g1 _ (gv_lt (Nat.lt_succ_self _) ho)
    have := sound hN hG T 0 τ (Nat.zero_add _) h3 acc ha
    rw [hr _ (by omega), g2.2.1] at this
    rw [← this]
    refine iter_congr hG _ (fun j hj => ?_) acc ha
    rw [hr _ (by omega), g2.1 j hj]
  · intro h
    refine force _ (fun q => if q < N then init q else if q < 2 * N then G^[2 ^ T] init (q - N) else
      G^[2 ^ (T - 1)] init (q - 2 * N)) fun τ _ h2 => ?_
    have hg : ∀ o < 3 * N, τ (gv N 0 o) = if o < N then init o else if o < 2 * N then
        G^[2 ^ T] init (o - N) else G^[2 ^ (T - 1)] init (o - 2 * N) := fun o ho => by
      rw [← h2 o (Nat.zero_le _) (by omega), gv, Nat.zero_mul, Nat.zero_add]
    have t1 : ∀ j < N, τ (gv N 0 j) = init j := fun j hj => by
      rw [hg j (by omega), ite_eq_left hj]
    have t2 : ∀ j < N, τ (gv N 0 (N + j)) = G^[2 ^ T] init j := fun j hj => by
      rw [hg _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    rw [show 0 + 3 * N = (0 + 1) * (3 * N) by ring]
    refine complete hN hG ha T 0 τ (Nat.zero_add _) t1 (by rw [t2 _ ha, h])
      (fun i hi => absurd hi (Nat.not_lt_zero _)) (fun j hj => ?_) fun _ j hj => ?_
    · rw [t2 j hj]; exact iter_congr hG _ t1 j hj
    · rw [hg _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        Nat.add_sub_cancel_left]
      exact (iter_congr hG _ t1 j hj).symm

end MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Game

/-! ### Geography on the graph of a clause list -/

namespace MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Game
open Function MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete

/-- The assignment `σ` satisfies the clauses `C`. -/
private def Sat (C : List (List (ℕ × Bool))) (σ : ℕ → Bool) : Prop := ∀ c ∈ C, ∃ l ∈ c, σ l.1 = l.2

/-- The vertex of value `b` of variable `v`. -/
private def node (v : ℕ) (b : Bool) : ℕ := 4 * v + if b then 1 else 2

/-- The edges of the gadget of variable `v`. -/
private def varE (v : ℕ) : List (ℕ × ℕ) :=
  [(4 * v, 4 * v + 1), (4 * v, 4 * v + 2), (4 * v + 1, 4 * v + 3), (4 * v + 2, 4 * v + 3),
    (4 * v + 3, 4 * v + 4)]

/-- The edges at the vertex of clause number `p.2`, whose literals are `p.1`. -/
private def clE (M : ℕ) (p : List (ℕ × Bool) × ℕ) : List (ℕ × ℕ) :=
  (4 * M, 4 * M + 1 + p.2) :: p.1.map fun l => (4 * M + 1 + p.2, node l.1 (!l.2))

/-- The edges of the graph of the clauses `C` over `M` variables. -/
private def edges (M : ℕ) (C : List (List (ℕ × Bool))) : List (ℕ × ℕ) :=
  (List.range M).flatMap varE ++ C.zipIdx.flatMap (clE M)

variable {M : ℕ} {C : List (List (ℕ × Bool))}

private theorem mem_edges {p q : ℕ} : (p, q) ∈ edges M C ↔ (∃ v < M, (p, q) ∈ varE v) ∨
    ∃ j c, C[j]? = some c ∧
      ((p = 4 * M ∧ q = 4 * M + 1 + j) ∨ ∃ l ∈ c, p = 4 * M + 1 + j ∧ q = node l.1 (!l.2)) := by
  simp only [edges, List.mem_append, List.mem_flatMap, List.mem_range, Prod.exists,
    List.mem_zipIdx_iff_getElem?, clE, List.mem_cons, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨c, j, h, h' | ⟨a, b, h1, h2, h3⟩⟩)
    · exact .inl h
    · exact .inr ⟨j, c, h, .inl h'⟩
    · exact .inr ⟨j, c, h, .inr ⟨a, b, h1, h2.symm, h3.symm⟩⟩
  · rintro (h | ⟨j, c, h, h' | ⟨a, b, h1, h2, h3⟩⟩)
    · exact .inl h
    · exact .inr ⟨c, j, h, .inl h'⟩
    · exact .inr ⟨c, j, h, .inr ⟨a, b, h1, h2.symm, h3.symm⟩⟩

private theorem mem_varE {p q v : ℕ} : (p, q) ∈ varE v ↔ (p = 4 * v ∧ ∃ b, q = node v b) ∨
    ((∃ b, p = node v b) ∧ q = 4 * v + 3) ∨ (p = 4 * v + 3 ∧ q = 4 * v + 4) := by
  simp only [varE, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, Bool.exists_bool, node,
    Bool.false_eq_true, ite_false, ite_true]
  omega

private theorem node_bd (v : ℕ) (b : Bool) : 4 * v < node v b ∧ node v b < 4 * v + 3 := by
  cases b <;> simp [node]

private theorem node_inj {u v : ℕ} {b c : Bool} (h : node u b = node v c) : u = v ∧ b = c := by
  cases b <;> cases c <;> simp only [node, Bool.false_eq_true, ite_false, ite_true] at h <;>
    first | exact ⟨by omega, rfl⟩ | omega

private theorem edge_a {v q : ℕ} (hv : v < M) : (4 * v, q) ∈ edges M C ↔ ∃ b, q = node v b := by
  rw [mem_edges]
  constructor
  · rintro (⟨u, hu, h⟩ | ⟨j, c, -, h | ⟨l, -, h, -⟩⟩)
    · rcases mem_varE.mp h with ⟨h1, b, h2⟩ | ⟨⟨b, h1⟩, -⟩ | ⟨h1, -⟩
      · obtain rfl : v = u := by omega
        exact ⟨b, h2⟩
      · have := node_bd u b; omega
      · omega
    · omega
    · omega
  · rintro ⟨b, rfl⟩
    exact .inl ⟨v, hv, mem_varE.mpr (.inl ⟨rfl, b, rfl⟩)⟩

private theorem edge_n {v q : ℕ} {b : Bool} (hv : v < M) :
    (node v b, q) ∈ edges M C ↔ q = 4 * v + 3 := by
  have h0 := node_bd v b
  rw [mem_edges]
  constructor
  · rintro (⟨u, hu, h⟩ | ⟨j, c, -, h | ⟨l, -, h, -⟩⟩)
    · rcases mem_varE.mp h with ⟨h1, -⟩ | ⟨⟨c, h1⟩, h2⟩ | ⟨h1, -⟩
      · omega
      · rw [(node_inj h1).1]; exact h2
      · omega
    · omega
    · omega
  · rintro rfl
    exact .inl ⟨v, hv, mem_varE.mpr (.inr (.inl ⟨⟨b, rfl⟩, rfl⟩))⟩

private theorem edge_c {v q : ℕ} (hv : v < M) : (4 * v + 3, q) ∈ edges M C ↔ q = 4 * v + 4 := by
  rw [mem_edges]
  constructor
  · rintro (⟨u, hu, h⟩ | ⟨j, c, -, h | ⟨l, -, h, -⟩⟩)
    · rcases mem_varE.mp h with ⟨h1, -⟩ | ⟨⟨b, h1⟩, -⟩ | ⟨h1, h2⟩
      · omega
      · have := node_bd u b; omega
      · omega
    · omega
    · omega
  · rintro rfl
    exact .inl ⟨v, hv, mem_varE.mpr (.inr (.inr ⟨rfl, rfl⟩))⟩

private theorem edge_z {q : ℕ} : (4 * M, q) ∈ edges M C ↔ ∃ j c, C[j]? = some c ∧ q = 4 * M + 1 + j
    := by
  rw [mem_edges]
  constructor
  · rintro (⟨u, hu, h⟩ | ⟨j, c, hc, h | ⟨l, -, h, -⟩⟩)
    · rcases mem_varE.mp h with ⟨h1, -⟩ | ⟨⟨b, h1⟩, -⟩ | ⟨h1, h2⟩
      · omega
      · have := node_bd u b; omega
      · omega
    · exact ⟨j, c, hc, h.2⟩
    · omega
  · rintro ⟨j, c, hc, rfl⟩
    exact .inr ⟨j, c, hc, .inl ⟨rfl, rfl⟩⟩

private theorem edge_d {j q : ℕ} {c : List (ℕ × Bool)} (hc : C[j]? = some c) :
    (4 * M + 1 + j, q) ∈ edges M C ↔ ∃ l ∈ c, q = node l.1 (!l.2) := by
  rw [mem_edges]
  constructor
  · rintro (⟨u, hu, h⟩ | ⟨i, d, hd, h | ⟨l, hl, h, h'⟩⟩)
    · rcases mem_varE.mp h with ⟨h1, -⟩ | ⟨⟨b, h1⟩, -⟩ | ⟨h1, h2⟩
      · omega
      · have := node_bd u b; omega
      · omega
    · omega
    · obtain rfl : j = i := by omega
      rw [hc] at hd
      cases hd
      exact ⟨l, hl, h'⟩
  · rintro ⟨l, hl, rfl⟩
    exact .inr ⟨j, c, hc, .inr ⟨l, hl, rfl, rfl⟩⟩

private theorem wins_single {E : List (ℕ × ℕ)} {f p q : ℕ} {V : List ℕ}
    (h : ∀ x, (p, x) ∈ E ↔ x = q)
    (hq : q ∉ V) : GeoWins (f + 1) E p V ↔ ¬ GeoWins f E q (q :: V) := by
  rw [GeoWins]
  constructor
  · rintro ⟨x, h1, -, h3⟩
    obtain rfl := (h x).mp h1
    exact h3
  · exact fun h3 => ⟨q, (h q).mpr rfl, hq, h3⟩

private theorem wins_iff (hC : ∀ c ∈ C, ∀ l ∈ c, l.1 < M) : ∀ (r v f : ℕ) (σ : ℕ → Bool)
    (V : List ℕ),
    v + r = M → 3 * r + 3 ≤ f → (∀ u < v, ∀ b, node u b ∈ V ↔ σ u = b) →
    (∀ u < v, 4 * u + 3 ∈ V) → (∀ x ∈ V, x ≤ 4 * v) →
    (GeoWins f (edges M C) (4 * v) V ↔ Val (Sat C) r v σ) := by
  intro r
  induction r with
  | zero =>
    intro v f σ V hv hf h1 h2 h3
    obtain rfl : v = M := by omega
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 + 1 + 1 := ⟨f - 3, by omega⟩
    have key : ∀ j c, C[j]? = some c →
        (GeoWins (f + 1 + 1) (edges v C) (4 * v + 1 + j) ((4 * v + 1 + j) :: V) ↔
          ∃ l ∈ c, σ l.1 = l.2) := by
      intro j c hc
      have hm := List.mem_of_getElem? hc
      rw [GeoWins]
      constructor
      · rintro ⟨x, hx, hx', -⟩
        obtain ⟨l, hl, rfl⟩ := (edge_d hc).mp hx
        have := mt (h1 _ (hC c hm l hl) (!l.2)).mpr fun h => hx' (List.mem_cons_of_mem _ h)
        exact ⟨l, hl, by simpa using this⟩
      · rintro ⟨l, hl, h⟩
        have hlt := hC c hm l hl
        refine ⟨node l.1 (!l.2), (edge_d hc).mpr ⟨l, hl, rfl⟩, ?_, ?_⟩
        · rw [List.mem_cons, h1 _ hlt, h]
          have := node_bd l.1 (!l.2)
          rintro (h | h)
          · omega
          · simp at h
        · rw [GeoWins]
          rintro ⟨x, hx, hx', -⟩
          rw [(edge_n hlt).mp hx] at hx'
          exact hx' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h2 _ hlt)))
    rw [GeoWins, Val, Sat]
    constructor
    · rintro ⟨x, hx, -, hx'⟩ hs
      obtain ⟨j, c, hc, rfl⟩ := edge_z.mp hx
      exact hx' ((key j c hc).mpr (hs c (List.mem_of_getElem? hc)))
    · intro hs
      push Not at hs
      obtain ⟨c, hc, h⟩ := hs
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
      refine ⟨4 * v + 1 + j, edge_z.mpr ⟨j, c, hj, rfl⟩, fun h => ?_, fun h' => ?_⟩
      · have := h3 _ h; omega
      · obtain ⟨l, hl, h'⟩ := (key j c hj).mp h'
        exact h l hl h'
  | succ r ih =>
    intro v f σ V hv hf h1 h2 h3
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 + 1 + 1 := ⟨f - 3, by omega⟩
    have hv' : v < M := by omega
    have key : ∀ b, GeoWins (f + 1 + 1) (edges M C) (node v b) (node v b :: V) ↔
        Val (Sat C) r (v + 1) (update σ v b) := by
      intro b
      have hb := node_bd v b
      have n1 : 4 * v + 3 ∉ node v b :: V := by
        rw [List.mem_cons]
        rintro (h | h)
        · omega
        · have := h3 _ h; omega
      have n2 : 4 * v + 4 ∉ (4 * v + 3) :: node v b :: V := by
        rw [List.mem_cons, List.mem_cons]
        rintro (h | h | h)
        · omega
        · omega
        · have := h3 _ h; omega
      rw [wins_single (fun x => edge_n hv') n1, wins_single (fun x => edge_c hv') n2, not_not]
      refine ih (v + 1) f _ _ (by omega) (by omega) (fun u hu c => ?_) (fun u hu => ?_) fun x hx =>
          ?_
      · have hu' := node_bd u c
        simp only [List.mem_cons]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
        · rw [update_of_ne hu.ne, ← h1 u hu c]
          exact ⟨fun h => by rcases h with h | h | h | h <;> omega,
            fun h => .inr (.inr (.inr h))⟩
        · rw [update_self]
          constructor
          · rintro (h | h | h | h)
            · omega
            · omega
            · exact (node_inj h).2.symm
            · have := h3 _ h; omega
          · rintro rfl
            exact .inr (.inr (.inl rfl))
      · simp only [List.mem_cons]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
        · exact .inr (.inr (.inr (h2 u hu)))
        · exact .inr (.inl rfl)
      · simp only [List.mem_cons] at hx
        rcases hx with h | h | h | h
        · omega
        · omega
        · omega
        · have := h3 _ h; omega
    rw [GeoWins, Val]
    constructor
    · rintro ⟨x, hx, -, h⟩
      obtain ⟨b, rfl⟩ := (edge_a hv').mp hx
      exact ⟨b, fun h' => h ((key b).mpr h')⟩
    · rintro ⟨b, h⟩
      refine ⟨node v b, (edge_a hv').mpr ⟨b, rfl⟩, fun h => ?_, fun h' => h ((key b).mp h')⟩
      have := h3 _ h
      have := node_bd v b
      omega

private theorem edges_lt (hC : ∀ c ∈ C, ∀ l ∈ c, l.1 < M) : ∀ e ∈ edges M C,
    e.1 < 4 * M + 1 + C.length ∧ e.2 < 4 * M + 1 + C.length := by
  rintro ⟨p, q⟩ h
  rcases mem_edges.mp h with ⟨v, hv, h⟩ | ⟨j, c, hc, h⟩
  · rcases mem_varE.mp h with ⟨h1, b, h2⟩ | ⟨⟨b, h1⟩, h2⟩ | ⟨h1, h2⟩
    · have := node_bd v b; dsimp only; omega
    · have := node_bd v b; dsimp only; omega
    · dsimp only; omega
  · obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp hc
    rcases h with ⟨h1, h2⟩ | ⟨l, hl, h1, h2⟩
    · dsimp only; omega
    · have := node_bd l.1 (!l.2)
      have := hC c (List.mem_of_getElem? hc) l hl
      dsimp only; omega

private theorem geo_iff (hC : ∀ c ∈ C, ∀ l ∈ c, l.1 < M) (hM : 0 < M) (σ : ℕ → Bool) :
    GeoWins (4 * M + 1 + C.length + 1) (edges M C) 0 [0] ↔ Val (Sat C) M 0 σ :=
  wins_iff hC M 0 _ σ [0] (Nat.zero_add _) (by omega) (fun u hu => absurd hu (Nat.not_lt_zero _))
    (fun u hu => absurd hu (Nat.not_lt_zero _)) (by simp)

end MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Game

/-! ### Machine steps as a local rule on bit strings -/

namespace MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Game
open Turing Function

/-! ### Head-centred configurations -/

/-- Tape symbols: a blank, a bit, and the two ends of the input. -/
private inductive Sy
  | bl
  | s (b : Bool)
  | L
  | R
deriving DecidableEq, Fintype, Inhabited

/-- What a machine reads on a symbol. -/
private def Sy.rd : Sy → Option Bool
  | .s b => some b
  | _ => none

/-- The symbol of a work-tape cell. -/
private def Sy.wr : Option Bool → Sy
  | some b => .s b
  | none => .bl

private theorem Sy.rd_wr (o : Option Bool) : (Sy.wr o).rd = o := by cases o <;> rfl

/-- The tapes: `none` is the input tape. -/
private abbrev Tp (k : ℕ) := Option (Fin k)

/-- The control: a state and the last symbol written on the output. -/
private abbrev Ct (S : Type) := Option S × Option Bool

/-- A control with tapes whose heads are at position zero. -/
private abbrev Nc (k : ℕ) (S : Type) := Ct S × (Tp k → ℤ → Sy)

/-- The input tape at an absolute position. -/
private def inp (x : List Bool) (p : ℤ) : Sy :=
  if p = 0 then .L else if p = x.length + 1 then .R else
    if 0 < p ∧ p < x.length + 1 then .s (x.getD (p - 1).toNat false) else .bl

variable {k : ℕ} {S : Type} {x : List Bool} (M : MultiTapeTM k Bool S)

/-- The move of the input head, which stops at the ends of the input. -/
private def mv (a : Sy) (d : SignType) : SignType :=
  if (a = .L ∧ d = .neg) ∨ (a = .R ∧ d = .pos) then .zero else d

/-- The local rule of the machine on scanned symbols: new control, written symbols, moves. -/
private noncomputable def delta : Ct S → (Tp k → Sy) → Ct S × (Tp k → Sy × SignType)
  | (none, o), r => ((none, o), fun t => (r t, 0))
  | (some q, o), r =>
    ((((M.tr q (r none).rd fun i => (r (some i)).rd)).state,
      ((M.tr q (r none).rd fun i => (r (some i)).rd)).output.or o), fun t => match t with
      | none => (r none, mv (r none) (M.tr q (r none).rd fun i => (r (some i)).rd).inputTape)
      | some i => (((M.tr q (r none).rd fun i => (r (some i)).rd).workTapes i).1.elim (r (some i))
          Sy.wr, ((M.tr q (r none).rd fun i => (r (some i)).rd).workTapes i).2))

/-- The new symbol at `z` when `a` is written under the head and the head then moves by `m`. -/
private def shf (T : ℤ → Sy) (a : Sy) (m z : ℤ) : Sy := if z + m = 0 then a else T (z + m)

/-- One step on head-centred configurations: write under the heads, then shift the tapes. -/
private noncomputable def nstep (c : Nc k S) : Nc k S :=
  ((delta M c.1 fun t => c.2 t 0).1, fun t =>
    shf (c.2 t) ((delta M c.1 fun t => c.2 t 0).2 t).1 ((delta M c.1 fun t => c.2 t 0).2 t).2)

/-- The head-centred form of a configuration. -/
private def view (c : Cfg k Bool S x) : Nc k S :=
  ((c.state, c.output.getLast?), fun t z => t.elim (inp x (c.inputPos.val + z)) fun i =>
    Sy.wr (c.workTapes i (c.workTapePos i + z)))

private theorem inp_L {p : ℤ} : inp x p = .L ↔ p = 0 := by
  unfold inp; split_ifs <;> simp_all

private theorem inp_R {p : ℤ} : inp x p = .R ↔ p = x.length + 1 := by
  unfold inp; split_ifs <;> simp_all; omega

private theorem inp_rd (c : Cfg k Bool S x) : (inp x (c.inputPos.val + 0)).rd = c.inputSymbol := by
  have hlt := c.inputPos.isLt
  rw [add_zero]
  rcases Nat.eq_zero_or_pos c.inputPos.val with h | h
  · rw [inputSymbol_eq_none_of_boundary (.inl h), h]; rfl
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with h' | h'
    · rw [inputSymbol_eq_none_of_boundary (.inr h'), h', inp_R.mpr (by push_cast; rfl)]; rfl
    · rw [inputSymbolInner (c.inputPos.val - 1) (by omega) (by omega), inp, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
      have : ((c.inputPos.val : ℤ) - 1).toNat = c.inputPos.val - 1 := by omega
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl

private theorem mv_eq (c : Cfg k Bool S x) (d : SignType) :
    min ((x.length : ℤ) + 1) (max 0 ((c.inputPos.val : ℤ) + (d : ℤ))) =
      c.inputPos.val + ((mv (inp x (c.inputPos.val + 0)) d : SignType) : ℤ) := by
  have hlt := c.inputPos.isLt
  unfold mv
  simp only [inp_L, inp_R, add_zero]
  have h0 : (0 : ℤ) ≤ c.inputPos.val := Int.natCast_nonneg _
  have h1 : (c.inputPos.val : ℤ) ≤ x.length + 1 := by omega
  generalize (c.inputPos.val : ℤ) = p at h0 h1
  rcases d with _ | _ | _
  · simp; omega
  · by_cases h : p = 0 <;> simp [h] <;> omega
  · by_cases h : p = x.length + 1 <;> simp [h]; omega

private theorem apply_work (a : Action k Bool S) (c : Cfg k Bool S x) (i : Fin k) (z : ℤ) :
    (a.apply c).workTapes i z = if z = c.workTapePos i then
      (a.workTapes i).1.elim (c.workTapes i z) fun o => o else c.workTapes i z := by
  rw [Action.apply_workTapes]
  cases h : (a.workTapes i).1 with
  | none => simp [h]
  | some o => simp [h, update_apply]

private theorem view_step (c : Cfg k Bool S x) : view (M.step c) = nstep M (view c) := by
  cases h : c.state with
  | none =>
    rw [MultiTapeTM.step_of_halt h]
    unfold nstep view
    simp only [h, delta]
    refine Prod.ext rfl ?_
    funext t z
    by_cases hz : z = 0 <;> simp [hz, shf]
  | some q =>
    rw [MultiTapeTM.step_of_state h]
    have hr : (fun i => ((view c).2 (some i) 0).rd) = c.workTapeSymbols := by
      funext i
      simp only [view, Option.elim_some, Sy.rd_wr, add_zero]
      rfl
    have hi : ((view c).2 none 0).rd = c.inputSymbol := inp_rd c
    have hc : (view c).1 = (some q, c.output.getLast?) := by rw [view, h]
    unfold nstep
    rw [hc]
    simp only [delta, hr, hi]
    generalize M.tr q c.inputSymbol c.workTapeSymbols = a
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · change (c.output ++ a.output.toList).getLast? = a.output.or c.output.getLast?
      cases a.output <;> simp
    · funext t z
      cases t with
      | none =>
        simp only [view, Option.elim_none, Action.apply_inputPos]
        rw [val_moveInputPos_eq, mv_eq]
        generalize mv (inp x (c.inputPos.val + 0)) a.inputTape = d
        unfold shf
        by_cases hz : z + (d : ℤ) = 0
        · rw [ite_eq_left hz]; congr 1; omega
        · rw [ite_eq_right hz]; congr 1; omega
      | some i =>
        simp only [view, Option.elim_some, apply_work, Action.apply_workTapePos, shf]
        by_cases hz : z + ((a.workTapes i).2 : ℤ) = 0
        · have h1 : c.workTapePos i + ((a.workTapes i).2 : ℤ) + z = c.workTapePos i := by omega
          rw [ite_eq_left hz, h1, ite_eq_left rfl, add_zero]
          cases (a.workTapes i).1 <;> rfl
        · have h1 : c.workTapePos i + ((a.workTapes i).2 : ℤ) + z =
            c.workTapePos i + (z + (a.workTapes i).2) := by omega
          rw [ite_eq_right hz, h1, ite_eq_right (by omega)]

/-- All cells at distance at least `w` from the heads are blank. -/
private def Fit (w : ℕ) (c : Nc k S) : Prop := ∀ t z, w ≤ z.natAbs → c.2 t z = .bl

private theorem fit_run {s : ℕ} (hs : M.RunsInSpace x s) (t : ℕ) :
    Fit (2 * s + x.length + 2) (view (M.runFrom (M.initCfg x) t)) := by
  let p := MultiTapeNTM.ComputationPath.ofDeterministic M x t
  have hp : p.last = M.runFrom (M.initCfg x) t := MultiTapeTM.computationPath_last_eq_runFrom p
  have hf := p.storage_fitsIn
  rw [hp] at hf
  intro tp z hz
  cases tp with
  | none =>
    have := (M.runFrom (M.initCfg x) t).inputPos.isLt
    simp only [view, Option.elim_none, inp]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  | some i =>
    have h1 : p.spaceUsedByTape i ≤ s :=
      (Finset.single_le_sum (f := fun i => p.spaceUsedByTape i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans (hs p)
    have h2 := hf.pos_le i
    simp only [view, Option.elim_some]
    have h3 : (M.runFrom (M.initCfg x) t).workTapes i
        ((M.runFrom (M.initCfg x) t).workTapePos i + z) = none := by
      by_contra h
      have := hf.cell_le i _ h
      simp only [Cfg.storage] at h2 this
      omega
    rw [h3]; rfl

/-! ### Configurations as bit strings -/

section Bits
variable [Fintype S] [DecidableEq S]

variable (k S) in
/-- Number of control bits. -/
private def RQ : ℕ := Fintype.card (Ct S)
variable (k) in
/-- Number of bits of one position. -/
private def WC : ℕ := Fintype.card (Tp k × Sy)

/-- The controls in a fixed order. -/
private noncomputable def eQ : Ct S ≃ Fin (RQ S) := Fintype.equivFin _

/-- The tapes and symbols in a fixed order. -/
private noncomputable def eC : Tp k × Sy ≃ Fin (WC k) := Fintype.equivFin _

/-- The bit of a control. -/
private noncomputable def aQ (q : Ct S) : ℕ := eQ q

/-- The bit of a tape and symbol at a position. -/
private noncomputable def aC (S : Type) [Fintype S] (j : ℕ) (u : Tp k × Sy) : ℕ :=
  RQ S + j * WC k + eC u

private theorem WC_pos : 0 < WC k := Fintype.card_pos (α := Tp k × Sy)

/-- A bit string given by its control bits and its tape bits. -/
private noncomputable def ofBits (f : Ct S → Bool) (g : ℕ → Tp k × Sy → Bool) (n : ℕ) : Bool :=
  if h : n < RQ S then f ((eQ (S := S)).symm ⟨n, h⟩)
  else g ((n - RQ S) / WC k) ((eC (k := k)).symm
    ⟨(n - RQ S) % WC k, Nat.mod_lt _ WC_pos⟩)

omit [DecidableEq S] in
private theorem ofBits_aQ (f : Ct S → Bool) (g : ℕ → Tp k × Sy → Bool) (q : Ct S) :
    ofBits f g (aQ q) = f q := by
  rw [ofBits, dite_eq_left (show aQ q < RQ S from (eQ q).isLt)]
  simp [aQ]

omit [DecidableEq S] in
private theorem ofBits_aC (f : Ct S → Bool) (g : ℕ → Tp k × Sy → Bool) (j : ℕ) (u : Tp k × Sy) :
    ofBits f g (aC S j u) = g j u := by
  have hu := (eC u).isLt
  have h1 : aC S j u - RQ S = eC u + WC k * j := by
    unfold aC; rw [Nat.mul_comm (WC k)]; omega
  have h2 : (aC S j u - RQ S) / WC k = j := by
    rw [h1, Nat.add_mul_div_left _ _ WC_pos, Nat.div_eq_of_lt hu, Nat.zero_add]
  have h3 : (aC S j u - RQ S) % WC k = eC u := by
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  rw [ofBits, dite_eq_right (by unfold aC; omega), h2]
  simp [h3]

/-- The number of bits of a configuration with positions `0, ..., 2 * c`. -/
private def NN (k : ℕ) (S : Type) [Fintype S] (c : ℕ) : ℕ := RQ S + (2 * c + 1) * WC k

omit [DecidableEq S] in
private theorem bit_cases {c n : ℕ} (h : n < NN k S c) :
    (∃ q : Ct S, n = aQ q) ∨ ∃ j ≤ 2 * c, ∃ u : Tp k × Sy, n = aC S j u := by
  rcases Nat.lt_or_ge n (RQ S) with h' | h'
  · exact .inl ⟨(eQ (S := S)).symm ⟨n, h'⟩, by simp [aQ]⟩
  · have hd := Nat.div_add_mod (n - RQ S) (WC k)
    refine .inr ⟨(n - RQ S) / WC k, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul WC_pos).mpr ?_),
      (eC (k := k)).symm ⟨(n - RQ S) % WC k, Nat.mod_lt _ WC_pos⟩, ?_⟩
    · have : n - RQ S < (2 * c + 1) * WC k := by unfold NN at h; omega
      exact this
    · unfold aC
      rw [Equiv.apply_symm_apply, Nat.mul_comm]
      dsimp only
      omega

omit [DecidableEq S] in
private theorem aQ_lt (c : ℕ) (q : Ct S) : aQ q < NN k S c :=
  (eQ q).isLt.trans_le (Nat.le_add_right _ _)

omit [DecidableEq S] in
private theorem aC_lt {c j : ℕ} (hj : j ≤ 2 * c) (u : Tp k × Sy) : aC S j u < NN k S c := by
  have h1 := (eC u).isLt
  have h2 : (j + 1) * WC k ≤ (2 * c + 1) * WC k := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h2
  unfold aC NN
  omega

/-- Reading a one-hot code. -/
private noncomputable def dec {A : Type} [Inhabited A] (f : A → Bool) : A := by
  classical exact if h : ∃ a, f a = true then h.choose else default

private theorem dec_eq {A : Type} [Inhabited A] [DecidableEq A] (a : A) :
    dec (fun b => decide (a = b)) = a := by
  have h : ∃ b, decide (a = b) = true := ⟨a, by simp⟩
  unfold dec
  rw [dite_eq_left h]
  have := h.choose_spec
  exact (of_decide_eq_true this).symm

/-- The bits read by the local rule: the control, and the head position and the positions `j - 1`,
`j` and `j + 1`, in this order. -/
private abbrev Y (k : ℕ) (S : Type) := Ct S ⊕ (Fin 4 × (Tp k × Sy))

/-- The positions read by the local rule at position `j`. -/
private def pos (c j : ℕ) (i : Fin 4) : ℕ :=
  if i = 0 then c else if i = 1 then j - 1 else if i = 2 then j else j + 1

/-- The addresses of the bits read by the local rule. -/
private noncomputable def adr (c j : ℕ) : Y k S → ℕ
  | .inl q => aQ q
  | .inr (i, u) => aC S (pos c j i) u

/-- The scanned symbols and the control determine the action. -/
private noncomputable def act (α : Y k S → Bool) : Ct S × (Tp k → Sy × SignType) :=
  delta M (dec fun q => α (.inl q)) fun t => dec fun a => α (.inr (0, (t, a)))

/-- The flags of a position: border, and the head one to the right, here, or one to the left. -/
private def flg (c j : ℕ) : Bool × Bool × Bool × Bool :=
  (decide (j = 0) || decide (j = 2 * c), decide (j + 1 = c), decide (j = c), decide (j = c + 1))

/-- The symbol that moves to a position. -/
private noncomputable def cel (f : Bool × Bool × Bool × Bool) (α : Y k S → Bool) (t : Tp k) : Sy :=
  if f.1 then .bl else match ((act M α).2 t).2 with
    | .pos => if f.2.1 then ((act M α).2 t).1 else dec fun a => α (.inr (3, (t, a)))
    | .zero => if f.2.2.1 then ((act M α).2 t).1 else dec fun a => α (.inr (2, (t, a)))
    | .neg => if f.2.2.2 then ((act M α).2 t).1 else dec fun a => α (.inr (1, (t, a)))

/-- One step of the machine on bit strings. -/
private noncomputable def GG (c : ℕ) (β : ℕ → Bool) : ℕ → Bool :=
  ofBits (fun q => decide ((act M fun y => β (adr c c y)).1 = q)) fun j u =>
    decide (cel M (flg c j) (fun y => β (adr c j y)) u.1 = u.2)

/-- The bit string of a head-centred configuration. -/
private noncomputable def enc (c : ℕ) (d : Nc k S) : ℕ → Bool :=
  ofBits (fun q => decide (d.1 = q)) fun j u => decide (d.2 u.1 ((j : ℤ) - c) = u.2)

private theorem GG_aQ (c : ℕ) (β : ℕ → Bool) (q : Ct S) : GG M c β (aQ q) =
    decide ((act M fun y => β (adr c c y)).1 = q) := ofBits_aQ _ _ _

private theorem GG_aC (c : ℕ) (β : ℕ → Bool) (j : ℕ) (u : Tp k × Sy) : GG M c β (aC S j u) =
    decide (cel M (flg c j) (fun y => β (adr c j y)) u.1 = u.2) := ofBits_aC _ _ _ _

private theorem enc_aQ (c : ℕ) (d : Nc k S) (q : Ct S) : enc c d (aQ q) = decide (d.1 = q) :=
  ofBits_aQ _ _ _

private theorem enc_aC (c : ℕ) (d : Nc k S) (j : ℕ) (u : Tp k × Sy) :
    enc c d (aC S j u) = decide (d.2 u.1 ((j : ℤ) - c) = u.2) := ofBits_aC _ _ _ _

private theorem GG_congr {c : ℕ} (hc : 0 < c) (β γ : ℕ → Bool) (h : ∀ n < NN k S c, β n = γ n) :
    ∀ n < NN k S c, GG M c β n = GG M c γ n := by
  have h0 : ∀ j, act M (fun y => β (adr c j y)) = act M (fun y => γ (adr c j y)) := by
    intro j
    unfold act
    congr 1
    · congr 1; funext q; exact h _ (aQ_lt c q)
    · funext t; congr 1; funext a; exact h _ (aC_lt (by simp [pos]; omega) _)
  intro n hn
  rcases bit_cases hn with ⟨q, rfl⟩ | ⟨j, hj, u, rfl⟩
  · rw [GG_aQ, GG_aQ, h0]
  · rw [GG_aC, GG_aC]
    congr 2
    unfold cel
    rw [h0]
    by_cases hb : (flg c j).1 = true
    · rw [ite_eq_left hb, ite_eq_left hb]
    · rw [ite_eq_right hb, ite_eq_right hb]
      have hb' : j ≠ 0 ∧ j ≠ 2 * c := by simpa [flg] using hb
      have hd : ∀ i, (dec fun a => β (adr (S := S) c j (.inr (i, (u.1, a))))) =
          dec fun a => γ (adr (S := S) c j (.inr (i, (u.1, a)))) := by
        intro i
        congr 1; funext a
        refine h _ (aC_lt ?_ _)
        unfold pos
        split_ifs <;> omega
      rw [hd, hd, hd]

private theorem GG_enc {c : ℕ} {d : Nc k S} (h1 : Fit c (nstep M d)) :
    ∀ n < NN k S c, GG M c (enc c d) n = enc c (nstep M d) n := by
  have h0 : ∀ j, act M (fun y => enc c d (adr c j y)) = delta M d.1 fun t => d.2 t 0 := by
    intro j
    unfold act
    congr 1
    · simp only [adr, enc_aQ]; exact dec_eq _
    · funext t
      simp only [adr, enc_aC, pos, ite_true, sub_self]
      exact dec_eq _
  intro n hn
  rcases bit_cases hn with ⟨q, rfl⟩ | ⟨j, hj, u, rfl⟩
  · rw [GG_aQ, enc_aQ, h0]; rfl
  · rw [GG_aC, enc_aC]
    congr 2
    unfold cel
    rw [h0]
    by_cases hb : (flg c j).1 = true
    · rw [ite_eq_left hb]
      have hb' : j = 0 ∨ j = 2 * c := by simpa [flg] using hb
      exact (h1 _ _ (by omega)).symm
    · rw [ite_eq_right hb]
      have hb' : j ≠ 0 ∧ j ≠ 2 * c := by simpa [flg] using hb
      have hd : ∀ i, (dec fun a => enc c d (adr (S := S) c j (.inr (i, (u.1, a))))) =
          d.2 u.1 ((pos c j i : ℕ) - (c : ℤ)) := by
        intro i
        simp only [adr, enc_aC]
        exact dec_eq _
      rw [hd, hd, hd]
      simp only [nstep, shf]
      generalize (delta M d.1 fun t => d.2 t 0).2 u.1 = w
      obtain ⟨a, m⟩ := w
      cases m
      · have e : ((j : ℤ) - c + ((SignType.zero : SignType) : ℤ) = 0) ↔ j = c := by simp; omega
        simp only [e, flg, decide_eq_true_eq]
        split_ifs
        · rfl
        · simp [pos]
      · have e : ((j : ℤ) - c + ((SignType.neg : SignType) : ℤ) = 0) ↔ j = c + 1 := by simp; omega
        simp only [e, flg, decide_eq_true_eq]
        split_ifs
        · rfl
        · refine congrArg (d.2 u.1) ?_
          change _ = (j : ℤ) - c + -1
          change (((j - 1 : ℕ) : ℤ)) - c = _
          omega
      · have e : ((j : ℤ) - c + ((SignType.pos : SignType) : ℤ) = 0) ↔ j + 1 = c := by simp; omega
        simp only [e, flg, decide_eq_true_eq]
        split_ifs
        · rfl
        · refine congrArg (d.2 u.1) ?_
          change _ = (j : ℤ) - c + 1
          change (((j + 1 : ℕ) : ℤ)) - c = _
          omega

private theorem GG_run {c s : ℕ} (hs : M.RunsInSpace x s) (hc : c = 2 * s + x.length + 2) (m : ℕ) :
    ∀ n < NN k S c, (GG M c)^[m] (enc c (view (M.initCfg x))) n =
      enc c (view (M.runFrom (M.initCfg x) m)) n := by
  subst hc
  induction m with
  | zero => exact fun _ _ => rfl
  | succ m ih =>
    intro n hn
    rw [iterate_succ_apply', GG_congr M (by omega) _ _ ih n hn, MultiTapeTM.runFrom_succ, view_step]
    refine GG_enc M ?_ n hn
    rw [← view_step, ← MultiTapeTM.runFrom_succ]
    exact fit_run M hs _

/-- The bit of the accepting control after enough steps is the output of the machine. -/
private theorem GG_accept {c s m : ℕ} {b : Bool} (hs : M.RunsInSpace x s)
    (hc : c = 2 * s + x.length + 2)
    (hh : (M.runFrom (M.initCfg x) m).Halted) (ho : M.Computes x [b]) :
    (GG M c)^[m] (enc c (view (M.initCfg x))) (aQ ((none, some true) : Ct S)) = b := by
  rw [GG_run M hs hc m _ (aQ_lt c _), enc_aQ]
  have h2 : (M.runFrom (M.initCfg x) m).output = [b] :=
    (Cslib.Turing.MultiTapeTM.computes_iff_output_of_runsInTime
      (Cslib.Turing.MultiTapeTM.runsInTime_iff_halted.mpr hh)).mp ho
  simp only [view, h2, show (M.runFrom (M.initCfg x) m).state = none from hh]
  cases b <;> simp

end Bits

end MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Game

/-! ### The clauses of a computation -/

namespace MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Game
open Turing Function

/-! ### Clauses -/

private theorem sat_append {A B : List (List (ℕ × Bool))} {σ : ℕ → Bool} :
    Sat (A ++ B) σ ↔ Sat A σ ∧ Sat B σ := List.forall_mem_append

private theorem sat_flatMap {ι : Type} {l : List ι} {f : ι → List (List (ℕ × Bool))} {σ : ℕ → Bool}
    :
    Sat (l.flatMap f) σ ↔ ∀ a ∈ l, Sat (f a) σ := List.forall_mem_flatMap

/-- The clause that fixes one variable. -/
private def unit (v : ℕ) (b : Bool) : List (List (ℕ × Bool)) := [[(v, b)]]

private theorem sat_unit {v : ℕ} {b : Bool} {σ : ℕ → Bool} : Sat (unit v b) σ ↔ σ v = b := by
  simp [Sat, unit]

/-- Two variables are equal when variable `g` has value `b`. -/
private def eqIf (g : ℕ) (b : Bool) (u v : ℕ) : List (List (ℕ × Bool)) :=
  [[(g, !b), (u, true), (v, false)], [(g, !b), (u, false), (v, true)]]

private theorem sat_eqIf {g u v : ℕ} {b : Bool} {σ : ℕ → Bool} :
    Sat (eqIf g b u v) σ ↔ (σ g = b → σ u = σ v) := by
  simp only [Sat, eqIf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left]
  cases σ g <;> cases b <;> cases σ u <;> cases σ v <;> simp

/-- The clauses of the link between two blocks. -/
private def linkC (N i j : ℕ) : List (List (ℕ × Bool)) :=
  eqIf (fv N (i + 1)) true (gv N (i + 1) j) (gv N i (2 * N + j)) ++
    (eqIf (fv N (i + 1)) false (gv N (i + 1) j) (gv N i j) ++
      (eqIf (fv N (i + 1)) true (gv N (i + 1) (N + j)) (gv N i (N + j)) ++
        eqIf (fv N (i + 1)) false (gv N (i + 1) (N + j)) (gv N i (2 * N + j))))

private theorem sat_linkC {N i j : ℕ} {σ : ℕ → Bool} : Sat (linkC N i j) σ ↔ Link N σ i j := by
  simp only [linkC, sat_append, sat_eqIf, Link]
  cases σ (fv N (i + 1)) <;> simp

/-- The clauses of a Boolean function given by its truth table. -/
private noncomputable def tbl {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) (v : ℕ)
    (a : ι → ℕ) : List (List (ℕ × Bool)) :=
  (Finset.univ : Finset (ι → Bool)).toList.map fun α =>
    (v, f α) :: (Finset.univ : Finset ι).toList.map fun y => (a y, !α y)

private theorem sat_tbl {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Bool} {v : ℕ}
    {a : ι → ℕ}
    {σ : ℕ → Bool} : Sat (tbl f v a) σ ↔ σ v = f fun y => σ (a y) := by
  unfold Sat tbl
  constructor
  · intro h
    obtain ⟨l, hl, h⟩ := h _ (List.mem_map_of_mem (Finset.mem_toList.mpr
      (Finset.mem_univ fun y => σ (a y))))
    rcases List.mem_cons.mp hl with rfl | hl
    · exact h
    · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hl
      simp at h
  · intro h cl hcl
    obtain ⟨α, -, rfl⟩ := List.mem_map.mp hcl
    by_cases hα : ∃ y, σ (a y) = !α y
    · obtain ⟨y, hy⟩ := hα
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem (Finset.mem_toList.mpr
        (Finset.mem_univ y))), hy⟩
    · refine ⟨_, List.mem_cons_self, h.trans (congrArg f (funext fun y => ?_))⟩
      have := not_exists.mp hα y
      cases h1 : σ (a y) <;> cases h2 : α y <;> simp_all

/-! ### The clauses of a computation -/

section
variable {k : ℕ} {S : Type} [Fintype S] [DecidableEq S] (M : MultiTapeTM k Bool S)

/-- The initial symbol of a tape at position `j`, tested against a symbol. -/
private def inb (x : List Bool) (c j : ℕ) : Tp k × Sy → Bool
  | (some _, a) => decide (Sy.bl = a)
  | (none, .L) => decide (j + 1 = c)
  | (none, .R) => decide (j = c + x.length)
  | (none, .s b) => (decide (c < j + 1) && decide (j < c + x.length)) &&
      (x.getD (j - c) false == b)
  | (none, .bl) => decide (j + 1 < c) || decide (c + x.length < j)

omit [Fintype S] [DecidableEq S] in
private theorem inb_eq (x : List Bool) (c j : ℕ) (u : Tp k × Sy) :
    inb x c j u = decide ((view (M.initCfg x)).2 u.1 ((j : ℤ) - c) = u.2) := by
  obtain ⟨t, a⟩ := u
  cases t with
  | some i => rfl
  | none =>
    have hv : (view (M.initCfg x)).2 none ((j : ℤ) - c) = inp x (1 + ((j : ℤ) - c)) := by
      change inp x (((1 : Fin (x.length + 2)).val : ℤ) + _) = _
      rw [Fin.val_one]; rfl
    dsimp only
    rw [hv]
    unfold inp
    cases a with
    | L => simp only [inb]; congr 1; apply propext; split_ifs <;> simp <;> omega
    | R => simp only [inb]; congr 1; apply propext; split_ifs <;> simp <;> omega
    | bl =>
      simp only [inb]
      rw [← Bool.decide_or]
      congr 1; apply propext
      split_ifs <;> simp <;> omega
    | s b =>
      simp only [inb]
      have hn : (1 + ((j : ℤ) - c) - 1).toNat = j - c := by omega
      rw [hn]
      generalize x.getD (j - c) false = u
      by_cases h1 : c < j + 1 ∧ j < c + x.length
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
          decide_eq_true h1.1, decide_eq_true h1.2]
        cases u <;> cases b <;> rfl
      · have h2 : (decide (c < j + 1) && decide (j < c + x.length)) = false := by simpa using h1
        rw [h2, Bool.false_and]
        split_ifs
        · rfl
        · rfl
        · omega
        · rfl

/-- The clauses that say that the machine, started on `x`, does not accept within `2 ^ T` steps. -/
private noncomputable def cnf (x : List Bool) (c T : ℕ) : List (List (ℕ × Bool)) :=
  ((Finset.univ : Finset (Ct S)).toList.flatMap fun q =>
    unit (gv (NN k S c) 0 (aQ q)) (decide ((some M.q₀, none) = q))) ++
  (((List.range (2 * c + 1)).flatMap fun j => (Finset.univ : Finset (Tp k × Sy)).toList.flatMap
    fun u => unit (gv (NN k S c) 0 (aC S j u)) (inb x c j u)) ++
  (unit (gv (NN k S c) 0 (NN k S c + aQ ((none, some true) : Ct S))) false ++
  (((List.range T).flatMap fun i => (List.range (NN k S c)).flatMap fun j =>
    linkC (NN k S c) i j) ++
  (((Finset.univ : Finset (Ct S)).toList.flatMap fun q =>
    tbl (fun α => decide ((act M α).1 = q)) (gv (NN k S c) T (NN k S c + aQ q))
      fun y => gv (NN k S c) T (adr c c y)) ++
  ((List.range (2 * c + 1)).flatMap fun j => (Finset.univ : Finset (Tp k × Sy)).toList.flatMap
    fun u => tbl (fun α => decide (cel M (flg c j) α u.1 = u.2))
      (gv (NN k S c) T (NN k S c + aC S j u)) fun y => gv (NN k S c) T (adr c j y))))))

omit [DecidableEq S] in
private theorem forall_bits {c : ℕ} {P : ℕ → Prop} : (∀ n < NN k S c, P n) ↔
    (∀ q : Ct S, P (aQ q)) ∧ ∀ j < 2 * c + 1, ∀ u : Tp k × Sy, P (aC S j u) := by
  constructor
  · exact fun h => ⟨fun q => h _ (aQ_lt c q), fun j hj u => h _ (aC_lt (by omega) u)⟩
  · rintro ⟨h1, h2⟩ n hn
    rcases bit_cases hn with ⟨q, rfl⟩ | ⟨j, hj, u, rfl⟩
    · exact h1 q
    · exact h2 j (by omega) u

private theorem sat_cnf (x : List Bool) (c T : ℕ) : Sat (cnf M x c T) = Phi (NN k S c) T (GG M c)
    (enc c (view (M.initCfg x))) (aQ ((none, some true) : Ct S)) := by
  funext σ
  apply propext
  simp only [cnf, sat_append, sat_flatMap, sat_unit, sat_linkC, sat_tbl, Finset.mem_toList,
    Finset.mem_univ, true_imp_iff, List.mem_range, Phi, forall_bits, GG_aQ, GG_aC, enc_aQ, enc_aC,
    inb_eq M, and_assoc]
  rfl

private theorem cnf_lt (x : List Bool) (c T : ℕ) : ∀ cl ∈ cnf M x c T, ∀ l ∈ cl,
    l.1 < 2 * ((T + 1) * (3 * NN k S c)) := by
  have hN : 0 < NN k S c := (Nat.zero_le _).trans_lt (aQ_lt c ((none, none) : Ct S))
  have hW : WC k ≤ NN k S c := by unfold NN; rw [Nat.add_mul, Nat.one_mul]; omega
  have h1 : ∀ i ≤ T, ∀ o < 3 * NN k S c, gv (NN k S c) i o < 2 * ((T + 1) * (3 * NN k S c)) :=
    fun i hi o ho => gv_lt (Nat.lt_succ_of_le hi) ho
  have h2 : ∀ i ≤ T, fv (NN k S c) i < 2 * ((T + 1) * (3 * NN k S c)) := fun i hi =>
    fv_lt (Nat.lt_succ_of_le hi) hN
  have h3 : ∀ q : Ct S, aQ q < NN k S c := aQ_lt c
  have h4 : ∀ j ≤ 2 * c + 1, ∀ u : Tp k × Sy, aC S j u < 2 * NN k S c := fun j hj u => by
    have h5 := (eC u).isLt
    have h6 : j * WC k ≤ (2 * c + 1) * WC k := Nat.mul_le_mul_right _ hj
    unfold aC
    unfold NN at hW ⊢
    omega
  have h5 : ∀ j ≤ 2 * c, ∀ y : Y k S, adr c j y < 2 * NN k S c := by
    rintro j hj (q | ⟨i, u⟩)
    · have := h3 q
      change aQ q < _
      omega
    · refine h4 _ ?_ u
      unfold pos
      split_ifs <;> omega
  have hu : ∀ v b, v < 2 * ((T + 1) * (3 * NN k S c)) → ∀ cl ∈ unit v b, ∀ l ∈ cl,
      l.1 < 2 * ((T + 1) * (3 * NN k S c)) := by
    intro v b hv cl hcl l hl
    rw [List.mem_singleton.mp hcl] at hl
    rw [List.mem_singleton.mp hl]
    exact hv
  have he : ∀ g b u v, g < 2 * ((T + 1) * (3 * NN k S c)) → u < 2 * ((T + 1) * (3 * NN k S c)) →
      v < 2 * ((T + 1) * (3 * NN k S c)) → ∀ cl ∈ eqIf g b u v, ∀ l ∈ cl,
      l.1 < 2 * ((T + 1) * (3 * NN k S c)) := by
    intro g b u v hg hu hv
    simp only [eqIf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨hg, hu, hv⟩, hg, hu, hv⟩
  have ht : ∀ (f : (Y k S → Bool) → Bool) v (a : Y k S → ℕ), v < 2 * ((T + 1) * (3 * NN k S c)) →
      (∀ y, a y < 2 * ((T + 1) * (3 * NN k S c))) → ∀ cl ∈ tbl f v a, ∀ l ∈ cl,
      l.1 < 2 * ((T + 1) * (3 * NN k S c)) := by
    intro f v a hv ha
    simp only [tbl, List.forall_mem_map, List.forall_mem_cons]
    exact fun α _ => ⟨hv, fun y _ => ha y⟩
  simp only [cnf, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range,
    Finset.mem_toList, Finset.mem_univ, true_imp_iff]
  refine ⟨fun q => hu _ _ (h1 _ (Nat.zero_le _) _ ?_), fun j hj u => hu _ _
    (h1 _ (Nat.zero_le _) _ ?_), hu _ _ (h1 _ (Nat.zero_le _) _ ?_), fun i hi j hj => ?_,
    fun q => ht _ _ _ (h1 _ le_rfl _ ?_) fun y => h1 _ le_rfl _ ?_,
    fun j hj u => ht _ _ _ (h1 _ le_rfl _ ?_) fun y => h1 _ le_rfl _ ?_⟩
  · have := h3 q; omega
  · have := h4 j (by omega) u; omega
  · have := h3 (none, some true); omega
  · simp only [linkC, List.forall_mem_append]
    exact ⟨he _ _ _ _ (h2 _ hi) (h1 _ hi _ (by omega)) (h1 _ hi.le _ (by omega)),
      he _ _ _ _ (h2 _ hi) (h1 _ hi _ (by omega)) (h1 _ hi.le _ (by omega)),
      he _ _ _ _ (h2 _ hi) (h1 _ hi _ (by omega)) (h1 _ hi.le _ (by omega)),
      he _ _ _ _ (h2 _ hi) (h1 _ hi _ (by omega)) (h1 _ hi.le _ (by omega))⟩
  · have := h3 q; omega
  · have := h5 c (by omega) y; omega
  · have := aC_lt (S := S) (c := c) (j := j) (by omega) u; omega
  · have := h5 j (by omega) y; omega

end
end MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Game

/-! ### Geography by depth-first search -/

namespace MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Game
open Function MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete

/-! ### The fuel does not matter once it is large enough -/

private theorem card_lt {E : List (ℕ × ℕ)} {V : List ℕ} {w : ℕ} (hw : w ∈ E.map Prod.snd)
    (hw' : w ∉ V) :
    ((E.map Prod.snd).toFinset \ (w :: V).toFinset).card <
      ((E.map Prod.snd).toFinset \ V.toFinset).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨w, ?_, ?_⟩)
  · refine Finset.sdiff_subset_sdiff le_rfl fun a ha => ?_
    simp only [List.mem_toFinset, List.mem_cons] at ha ⊢
    exact .inr ha
  · simp only [Finset.mem_sdiff, List.mem_toFinset]
    exact ⟨hw, hw'⟩
  · simp

private theorem wins_fuel {E : List (ℕ × ℕ)} : ∀ (f g v : ℕ) (V : List ℕ),
    ((E.map Prod.snd).toFinset \ V.toFinset).card < f →
    ((E.map Prod.snd).toFinset \ V.toFinset).card < g → (GeoWins f E v V ↔ GeoWins g E v V) := by
  intro f
  induction f with
  | zero => intro g v V h; omega
  | succ f ih =>
    intro g v V h h'
    obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
    rw [GeoWins, GeoWins]
    refine exists_congr fun w => and_congr_right fun hw => and_congr_right fun hw' => not_congr ?_
    have hlt := card_lt (show w ∈ E.map Prod.snd from List.mem_map_of_mem hw) hw'
    exact ih g w _ (by omega) (by omega)

/-- Winning with enough fuel. -/
private def Wn (E : List (ℕ × ℕ)) (V : List ℕ) (v : ℕ) : Prop := GeoWins (E.length + 1) E v V

private theorem card_le (E : List (ℕ × ℕ)) (V : List ℕ) :
    ((E.map Prod.snd).toFinset \ V.toFinset).card ≤ E.length := by
  refine (Finset.card_le_card Finset.sdiff_subset).trans ((List.toFinset_card_le _).trans ?_)
  simp

private theorem wn_iff {E : List (ℕ × ℕ)} {V : List ℕ} {v : ℕ} : Wn E V v ↔
    ∃ w, (v, w) ∈ E ∧ w ∉ V ∧ ¬ Wn E (w :: V) w := by
  have h : Wn E V v ↔ GeoWins (E.length + 1 + 1) E v V :=
    wins_fuel _ _ _ _ (Nat.lt_succ_of_le (card_le E V))
      (Nat.lt_succ_of_lt (Nat.lt_succ_of_le (card_le E V)))
  rw [h, GeoWins]
  rfl

/-- The fuel of the decision problem is enough. -/
private theorem wn_of_bound {E : List (ℕ × ℕ)} {n s : ℕ} (h : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    GeoWins (n + 1) E s [s] ↔ Wn E [s] s := by
  refine wins_fuel _ _ _ _ (Nat.lt_succ_of_le ?_) (Nat.lt_succ_of_le (card_le E _))
  refine (Finset.card_le_card (t := Finset.range n) fun a ha => ?_).trans (by simp)
  simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_map] at ha
  obtain ⟨⟨e, he, rfl⟩, -⟩ := ha
  exact Finset.mem_range.mpr (h e he).2

/-! ### Depth-first search -/

/-- A state of the search: whether a value is being returned, the value, and the frames, each a
vertex with the edges still to try. The vertices of the frames are the visited ones. -/
private abbrev St := (Bool × Bool) × List (ℕ × List (ℕ × ℕ))

/-- One step of the depth-first search in the graph `E`. -/
private def dstep (E : List (ℕ × ℕ)) : St → St
  | (m, []) => (m, [])
  | ((true, true), (v, R) :: F) => ((false, false), (v, R) :: F)
  | ((true, false), _ :: F) => ((true, true), F)
  | ((false, _), (_, []) :: F) => ((true, false), F)
  | ((false, b), (v, e :: R) :: F) =>
    if e.1 = v ∧ e.2 ∉ (v :: F.map Prod.fst) then ((false, b), (e.2, E) :: (v, R) :: F)
    else ((false, b), (v, R) :: F)

/-- Some edge of `R` leads from `v` to an unvisited vertex from which the opponent loses. -/
private def Rw (E R : List (ℕ × ℕ)) (V : List ℕ) (v : ℕ) : Prop :=
  ∃ w, (v, w) ∈ R ∧ w ∉ V ∧ ¬ Wn E (w :: V) w

/-- The vertices that can occur on the stack of the search. -/
private def Inv (E : List (ℕ × ℕ)) (s : ℕ) (c : St) : Prop :=
  (c.2.map Prod.fst).Nodup ∧ (∀ p ∈ c.2, p.1 ∈ s :: E.map Prod.snd) ∧ ∀ p ∈ c.2, p.2 <:+ E

private theorem inv_step {E : List (ℕ × ℕ)} {s : ℕ} {c : St} (h : Inv E s c) : Inv E s (dstep E c)
    := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold dstep
  split
  · exact ⟨h1, h2, h3⟩
  · exact ⟨h1, h2, h3⟩
  · simp only [List.map_cons, List.nodup_cons, List.forall_mem_cons] at h1 h2 h3
    exact ⟨h1.2, h2.2, h3.2⟩
  · simp only [List.map_cons, List.nodup_cons, List.forall_mem_cons] at h1 h2 h3
    exact ⟨h1.2, h2.2, h3.2⟩
  · rename_i b v e R F
    simp only [List.map_cons, List.forall_mem_cons] at h1 h2 h3
    have hR : R <:+ E := (List.suffix_cons e R).trans h3.1
    split_ifs with he
    · refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_cons]
        exact List.nodup_cons.mpr ⟨he.2, h1⟩
      · simp only [List.forall_mem_cons]
        exact ⟨List.mem_cons_of_mem _ (List.mem_map_of_mem (h3.1.subset List.mem_cons_self)), h2⟩
      · simp only [List.forall_mem_cons]
        exact ⟨List.suffix_refl _, hR, h3.2⟩
    · refine ⟨h1, ?_, ?_⟩
      · simp only [List.forall_mem_cons]; exact h2
      · simp only [List.forall_mem_cons]; exact ⟨hR, h3.2⟩

private theorem rw_cons {E R : List (ℕ × ℕ)} {V : List ℕ} {v : ℕ} {e : ℕ × ℕ} : Rw E (e :: R) V v ↔
    (e.1 = v ∧ e.2 ∉ V ∧ ¬ Wn E (e.2 :: V) e.2) ∨ Rw E R V v := by
  unfold Rw
  constructor
  · rintro ⟨w, h1, h2⟩
    rcases List.mem_cons.mp h1 with rfl | h1
    · exact .inl ⟨rfl, h2⟩
    · exact .inr ⟨w, h1, h2⟩
  · rintro (⟨rfl, h2⟩ | ⟨w, h1, h2⟩)
    · exact ⟨e.2, List.mem_cons_self, h2⟩
    · exact ⟨w, List.mem_cons_of_mem _ h1, h2⟩

/-- The search leads from one state to another. -/
private def Rch (E : List (ℕ × ℕ)) (a b : St) : Prop := ∃ n, (dstep E)^[n] a = b

private theorem Rch.head {E : List (ℕ × ℕ)} {a b c : St} (h : dstep E a = b) (h' : Rch E b c) :
    Rch E a c := by
  obtain ⟨n, rfl⟩ := h'
  exact ⟨n + 1, by rw [iterate_succ_apply, h]⟩

private theorem Rch.trans {E : List (ℕ × ℕ)} {a b c : St} (h : Rch E a b) (h' : Rch E b c) :
    Rch E a c := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨m, rfl⟩ := h'
  exact ⟨m + n, iterate_add_apply _ _ _ _⟩

/-- The search returns whether the player to move wins along the edges still to try. -/
private theorem search {E : List (ℕ × ℕ)} : ∀ (f : ℕ) (R : List (ℕ × ℕ)) (v : ℕ)
    (F : List (ℕ × List (ℕ × ℕ))), R ⊆ E →
    ((E.map Prod.snd).toFinset \ (v :: F.map Prod.fst).toFinset).card = f →
    ∃ b, Rch E ((false, false), (v, R) :: F) ((true, b), F) ∧
      (b = true ↔ Rw E R (v :: F.map Prod.fst) v) := by
  intro f
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro R
    induction R with
    | nil => exact fun v F _ _ => ⟨false, ⟨1, rfl⟩, by simp [Rw]⟩
    | cons e R ihR =>
      intro v F hR hF
      have hR' : R ⊆ E := fun a ha => hR (List.mem_cons_of_mem _ ha)
      obtain ⟨b, h1, h2⟩ := ihR v F hR' hF
      have hs : dstep E ((false, false), (v, e :: R) :: F) =
        if e.1 = v ∧ e.2 ∉ (v :: F.map Prod.fst) then ((false, false), (e.2, E) :: (v, R) :: F)
        else ((false, false), (v, R) :: F) := rfl
      by_cases he : e.1 = v ∧ e.2 ∉ (v :: F.map Prod.fst)
      · rw [ite_eq_left he] at hs
        have hw := card_lt (List.mem_map_of_mem (f := Prod.snd) (hR List.mem_cons_self)) he.2
        rw [hF] at hw
        obtain ⟨b', g1, g2⟩ := ih _ hw E e.2 ((v, R) :: F) (List.Subset.refl _) rfl
        have g3 : b' = true ↔ Wn E (e.2 :: v :: F.map Prod.fst) e.2 := g2.trans wn_iff.symm
        cases b' with
        | true =>
          refine ⟨b, .head hs (g1.trans (.head rfl h1)), h2.trans ?_⟩
          rw [rw_cons]
          exact ⟨.inr, fun h => h.resolve_left fun h => h.2.2 (g3.mp rfl)⟩
        | false =>
          refine ⟨true, .head hs (g1.trans ⟨1, rfl⟩), ?_⟩
          rw [rw_cons]
          exact ⟨fun _ => .inl ⟨he.1, he.2, fun h => Bool.false_ne_true (g3.mpr h)⟩, fun _ => rfl⟩
      · rw [ite_eq_right he] at hs
        refine ⟨b, .head hs h1, h2.trans ?_⟩
        rw [rw_cons]
        exact ⟨.inr, fun h => h.resolve_left fun h => he ⟨h.1, h.2.1⟩⟩

private theorem search_start (E : List (ℕ × ℕ)) (s : ℕ) :
    ∃ b, Rch E ((false, false), [(s, E)]) ((true, b), []) ∧ (b = true ↔ Wn E [s] s) := by
  obtain ⟨b, h1, h2⟩ := search _ E s [] (List.Subset.refl _) rfl
  exact ⟨b, h1, h2.trans wn_iff.symm⟩

private theorem inv_start (E : List (ℕ × ℕ)) (s : ℕ) (n : ℕ) :
    Inv E s ((dstep E)^[n] ((false, false), [(s, E)])) := by
  induction n with
  | zero => exact ⟨by simp, by simp, by simp⟩
  | succ n ih => rw [iterate_succ_apply']; exact inv_step ih

end MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Game

/-! ### Raw polynomial-time maps -/

namespace MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Game
open MetaMathlibExt ComplexityTheory BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)
open MetaMathlibExt.TM2Composition (eval_mono)

variable {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  [BitstringEncoding δ]

/-- A finite family of raw polynomial-time maps gives a raw polynomial-time list. -/
private theorem raw_finMap {ι : Type} (l : List ι) {f : ι → α → β} (h : ∀ i, PolyRaw (f i)) :
    PolyRaw fun a => l.map fun i => f i a := by
  induction l with
  | nil => exact PolyRaw.nil
  | cons i l ih => exact PolyRaw.cons (h i) ih

private theorem raw_finFlat {ι : Type} (l : List ι) {f : ι → α → List β} (h : ∀ i, PolyRaw (f i)) :
    PolyRaw fun a => l.flatMap fun i => f i a := by
  induction l with
  | nil => exact PolyRaw.nil
  | cons i l ih => exact (PolyRaw.append (h i) ih).congr fun a => by rw [List.flatMap_cons]

/-- Every map from the Booleans is raw polynomial-time. -/
private theorem raw_bool (F : Bool → β) {p : α → Bool} (hp : PolyRaw p) : PolyRaw fun a => F (p a)
    :=
  (PolyRaw.ite hp (PolyRaw.const (F true)) (PolyRaw.const (F false))).congr fun a => by
    cases p a <;> rfl

private theorem raw_bool4 (F : Bool × Bool × Bool × Bool → β) {p q r s : α → Bool} (hp : PolyRaw p)
    (hq : PolyRaw q) (hr : PolyRaw r) (hs : PolyRaw s) :
    PolyRaw fun a => F (p a, q a, r a, s a) := by
  have h1 : ∀ u v w, PolyRaw fun a => F (u, v, w, s a) := fun u v w =>
    raw_bool (fun b => F (u, v, w, b)) hs
  have h2 : ∀ u v, PolyRaw fun a => F (u, v, r a, s a) := fun u v =>
    (PolyRaw.ite hr (h1 u v true) (h1 u v false)).congr fun a => by cases r a <;> rfl
  have h3 : ∀ u, PolyRaw fun a => F (u, q a, r a, s a) := fun u =>
    (PolyRaw.ite hq (h2 u true) (h2 u false)).congr fun a => by cases q a <;> rfl
  exact (PolyRaw.ite hp (h3 true) (h3 false)).congr fun a => by cases p a <;> rfl

/-- A case distinction on a list. -/
private def lcase (l : List δ) (f : β) (g : δ → List δ → β) : β :=
  match l with
  | [] => f
  | d :: l => g d l

private theorem raw_lcase {h : α → List δ} {f : α → β} {g : α × δ × List δ → β} (hh : PolyRaw h)
    (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => lcase (h a) (f a) fun d l => g (a, d, l) := by
  obtain ⟨H, hH, hHe⟩ := hh
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨G, hG, hGe⟩ := hg
  refine ⟨fun x => if (H x).isEmpty then F x else
    G (delimit x ++ (delimit (firstFrame (H x)) ++ afterFrame (H x))),
    polyIte (hH.comp polyIsEmpty) hF ((polyPack polyId (polyPack (hH.comp polyFirstFrame)
      (hH.comp polyAfterFrame))).comp hG), fun a => ?_⟩
  beta_reduce
  rw [hHe]
  cases h a with
  | nil => exact hFe a
  | cons d l =>
    rw [PolyRaw.encode_cons]
    have : (delimit (bitEncode d) ++ bitEncode l).isEmpty = false := by
      cases bitEncode d <;> rfl
    rw [this, firstFrame_delimit, afterFrame_delimit]
    exact hGe (a, d, l)

/-- The canonical encoding is itself raw polynomial-time. -/
private theorem raw_encode : PolyRaw (bitEncode : α → List Bool) :=
    ⟨bitEncode, polyEncode, fun _ => rfl⟩

private theorem raw_eqn {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp PolyRaw.natEq

private theorem raw_ltn {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp PolyRaw.natLt

/-- Whether some element of a list passes a test. -/
private theorem raw_any {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun q : α × δ => p q.1 q.2) : PolyRaw fun a => (h a).any (p a) := by
  have h1 : PolyRaw fun a => (h a).flatMap fun d => if p a d then [true] else [] :=
    PolyRaw.listFlatMap (f := fun a d => if p a d then [true] else []) hh
      (PolyRaw.ite hp (PolyRaw.const [true]) PolyRaw.nil)
  refine (raw_lcase (g := fun _ => true) h1 (PolyRaw.const false) (PolyRaw.const true)).congr
    fun a => ?_
  induction h a with
  | nil => rfl
  | cons d l ih =>
    rw [List.flatMap_cons, List.any_cons]
    cases p a d
    · simpa using ih
    · rfl

/-- The bit of a list at a binary index. -/
private theorem raw_getD {f : α → List Bool} {i : α → ℕ} (hf : PolyRaw f) (hi : PolyRaw i) :
    PolyRaw fun a => (f a).getD (i a) false := by
  refine (raw_lcase (g := fun q => q.2.1) ((hf.pair hi).comp PolyRaw.dropTakeOne)
    (PolyRaw.const false) (PolyRaw.snd.comp PolyRaw.fst)).congr fun a => ?_
  dsimp only
  generalize f a = l
  generalize i a = n
  induction l generalizing n with
  | nil => simp [lcase]
  | cons b l ih =>
    cases n with
    | zero => rfl
    | succ n => simpa using ih n

end MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Game

/-! ### The reduction -/

namespace MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Game
open MetaMathlibExt ComplexityTheory BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete
open MetaMathlibExt.TM2Composition (eval_mono)
open Turing Function

variable {α : Type} [BitstringEncoding α]

/-! ### The clauses in polynomial time -/

private theorem raw_gv {f g h : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) (hh : PolyRaw h) :
    PolyRaw fun a => gv (f a) (g a) (h a) :=
  PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) (PolyRaw.natAdd
    (PolyRaw.natMul hg (PolyRaw.natMul (PolyRaw.const 3) hf)) hh)) (PolyRaw.const 1)

private theorem raw_fv {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => fv (f a) (g a) :=
  PolyRaw.natMul (PolyRaw.const 2) (PolyRaw.natMul hg (PolyRaw.natMul (PolyRaw.const 3) hf))

private theorem raw_unit {v : α → ℕ} {b : α → Bool} (hv : PolyRaw v) (hb : PolyRaw b) :
    PolyRaw fun a => unit (v a) (b a) :=
  PolyRaw.singleton (PolyRaw.singleton (hv.pair hb))

private theorem raw_eqIf {g u v : α → ℕ} (b : Bool) (hg : PolyRaw g) (hu : PolyRaw u)
    (hv : PolyRaw v) :
    PolyRaw fun a => eqIf (g a) b (u a) (v a) :=
  PolyRaw.cons (PolyRaw.cons (hg.pair (PolyRaw.const _)) (PolyRaw.cons (hu.pair (PolyRaw.const _))
    (PolyRaw.singleton (hv.pair (PolyRaw.const _))))) (PolyRaw.singleton
      (PolyRaw.cons (hg.pair (PolyRaw.const _)) (PolyRaw.cons (hu.pair (PolyRaw.const _))
        (PolyRaw.singleton (hv.pair (PolyRaw.const _))))))

private theorem raw_linkC {f g h : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) (hh : PolyRaw h) :
    PolyRaw fun a => linkC (f a) (g a) (h a) := by
  have g1 := PolyRaw.natAdd hg (PolyRaw.const 1)
  have h1 := PolyRaw.natAdd hf hh
  have h2 := PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) hf) hh
  exact PolyRaw.append (raw_eqIf _ (raw_fv hf g1) (raw_gv hf g1 hh) (raw_gv hf hg h2))
    (PolyRaw.append (raw_eqIf _ (raw_fv hf g1) (raw_gv hf g1 hh) (raw_gv hf hg hh))
      (PolyRaw.append (raw_eqIf _ (raw_fv hf g1) (raw_gv hf g1 h1) (raw_gv hf hg h1))
        (raw_eqIf _ (raw_fv hf g1) (raw_gv hf g1 h1) (raw_gv hf hg h2))))

private theorem raw_tbl {ι : Type} [Fintype ι] [DecidableEq ι] {f : α → (ι → Bool) → Bool}
    {v : α → ℕ}
    {d : α → ι → ℕ} (hf : ∀ β, PolyRaw fun a => f a β) (hv : PolyRaw v)
    (hd : ∀ y, PolyRaw fun a => d a y) : PolyRaw fun a => tbl (f a) (v a) (d a) :=
  raw_finMap _ fun β => PolyRaw.cons (hv.pair (hf β))
    (raw_finMap _ fun y => (hd y).pair (PolyRaw.const _))

section
variable {k : ℕ} {S : Type} [Fintype S] [DecidableEq S] (M : MultiTapeTM k Bool S)

omit [DecidableEq S] in
private theorem raw_aC {j : α → ℕ} (hj : PolyRaw j) (u : Tp k × Sy) : PolyRaw fun a => aC S (j a) u
    :=
  PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.const _) (PolyRaw.natMul hj (PolyRaw.const _)))
    (PolyRaw.const _)

private theorem raw_pos {c j : α → ℕ} (hc : PolyRaw c) (hj : PolyRaw j) (i : Fin 4) :
    PolyRaw fun a => pos (c a) (j a) i := by
  unfold pos
  split_ifs
  · exact hc
  · exact PolyRaw.natSub hj (PolyRaw.const 1)
  · exact hj
  · exact PolyRaw.natAdd hj (PolyRaw.const 1)

omit [DecidableEq S] in
private theorem raw_adr {c j : α → ℕ} (hc : PolyRaw c) (hj : PolyRaw j) (y : Y k S) :
    PolyRaw fun a => adr (c a) (j a) y := by
  rcases y with q | ⟨i, u⟩
  · exact PolyRaw.const _
  · exact raw_aC (raw_pos hc hj i) u

omit [DecidableEq S] in
private theorem raw_NN {c : α → ℕ} (hc : PolyRaw c) : PolyRaw fun a => NN k S (c a) :=
  PolyRaw.natAdd (PolyRaw.const _) (PolyRaw.natMul (PolyRaw.natAdd
    (PolyRaw.natMul (PolyRaw.const 2) hc) (PolyRaw.const 1)) (PolyRaw.const _))

private theorem raw_inb {x : α → List Bool} {c j : α → ℕ} (hx : PolyRaw x) (hc : PolyRaw c)
    (hj : PolyRaw j) (u : Tp k × Sy) : PolyRaw fun a => inb (x a) (c a) (j a) u := by
  have hj1 := PolyRaw.natAdd hj (PolyRaw.const 1)
  have hcx := PolyRaw.natAdd hc (hx.comp PolyRaw.length)
  obtain ⟨t, a⟩ := u
  cases t with
  | some i => exact PolyRaw.const _
  | none =>
    cases a with
    | L => exact raw_eqn hj1 hc
    | R => exact raw_eqn hj hcx
    | bl => exact PolyRaw.boolOp (· || ·) (raw_ltn hj1 hc) (raw_ltn hcx hj)
    | s b =>
      exact PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) (raw_ltn hc hj1) (raw_ltn hj hcx))
        (raw_bool (fun t => t == b) (raw_getD hx (PolyRaw.natSub hj hc)))

/-- A range of polynomial length in the length of a bit string. -/
private theorem raw_rng (q : Polynomial ℕ) : PolyRaw fun x : List Bool => List.range
    (q.eval x.length) :=
  PolyRaw.range (PolyRaw.polyEval q PolyRaw.length) q fun x =>
    eval_mono q (PolyRaw.length_le_encode_list x)

private theorem raw_cnf (cp Tp : Polynomial ℕ) : PolyRaw fun x : List Bool =>
    cnf M x (cp.eval x.length) (Tp.eval x.length) := by
  have hc : PolyRaw fun x : List Bool => cp.eval x.length := PolyRaw.polyEval cp PolyRaw.length
  have hT : PolyRaw fun x : List Bool => Tp.eval x.length := PolyRaw.polyEval Tp PolyRaw.length
  have hN : PolyRaw fun x : List Bool => NN k S (cp.eval x.length) := raw_NN hc
  have r1 : PolyRaw fun x : List Bool => List.range (2 * cp.eval x.length + 1) :=
    (raw_rng (Polynomial.C 2 * cp + Polynomial.C 1)).congr fun x => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  have r2 : PolyRaw fun x : List Bool => List.range (NN k S (cp.eval x.length)) :=
    (raw_rng (Polynomial.C (RQ S) + (Polynomial.C 2 * cp + Polynomial.C 1) *
      Polynomial.C (WC k))).congr fun x => by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, NN]
  have hc' : PolyRaw fun p : List Bool × ℕ => cp.eval p.1.length := PolyRaw.fst.comp hc
  have hN' : PolyRaw fun p : List Bool × ℕ => NN k S (cp.eval p.1.length) := PolyRaw.fst.comp hN
  have hT' : PolyRaw fun p : List Bool × ℕ => Tp.eval p.1.length := PolyRaw.fst.comp hT
  have hj : PolyRaw fun p : List Bool × ℕ => p.2 := PolyRaw.snd
  unfold cnf
  refine PolyRaw.append (raw_finFlat _ fun q => raw_unit (raw_gv hN (PolyRaw.const _)
    (PolyRaw.const _)) (PolyRaw.const _)) (PolyRaw.append ?_ (PolyRaw.append
      (raw_unit (raw_gv hN (PolyRaw.const _) (PolyRaw.natAdd hN (PolyRaw.const _)))
        (PolyRaw.const _)) (PolyRaw.append ?_ (PolyRaw.append ?_ ?_))))
  · refine PolyRaw.listFlatMap (f := fun (x : List Bool) (j : ℕ) =>
      (Finset.univ : Finset (Game.Tp k × Sy)).toList.flatMap fun u =>
        unit (gv (NN k S (cp.eval x.length)) 0 (aC S j u)) (inb x (cp.eval x.length) j u)) r1 ?_
    exact raw_finFlat _ fun u => raw_unit (raw_gv hN' (PolyRaw.const _) (raw_aC hj u))
      (raw_inb PolyRaw.fst hc' hj u)
  · refine PolyRaw.listFlatMap (f := fun (x : List Bool) (i : ℕ) =>
      (List.range (NN k S (cp.eval x.length))).flatMap fun j =>
        linkC (NN k S (cp.eval x.length)) i j) (raw_rng Tp) ?_
    refine PolyRaw.listFlatMap (α := List Bool × ℕ) (f := fun p j =>
      linkC (NN k S (cp.eval p.1.length)) p.2 j) (PolyRaw.fst.comp r2) ?_
    exact raw_linkC (PolyRaw.fst.comp hN') (PolyRaw.fst.comp hj) PolyRaw.snd
  · exact raw_finFlat _ fun q => raw_tbl (fun β => PolyRaw.const _)
      (raw_gv hN hT (PolyRaw.natAdd hN (PolyRaw.const _)))
      fun y => raw_gv hN hT (raw_adr hc hc y)
  · refine PolyRaw.listFlatMap (f := fun (x : List Bool) (j : ℕ) =>
      (Finset.univ : Finset (Game.Tp k × Sy)).toList.flatMap fun u =>
        tbl (fun β => decide (cel M (flg (cp.eval x.length) j) β u.1 = u.2))
          (gv (NN k S (cp.eval x.length)) (Tp.eval x.length)
            (NN k S (cp.eval x.length) + aC S j u))
          fun y => gv (NN k S (cp.eval x.length)) (Tp.eval x.length)
            (adr (cp.eval x.length) j y)) r1 ?_
    refine raw_finFlat _ fun u => raw_tbl (fun β => ?_)
      (raw_gv hN' hT' (PolyRaw.natAdd hN' (raw_aC hj u)))
      fun y => raw_gv hN' hT' (raw_adr hc' hj y)
    exact raw_bool4 (fun f => decide (cel M f β u.1 = u.2))
      (PolyRaw.boolOp (· || ·) (raw_eqn hj (PolyRaw.const 0))
        (raw_eqn hj (PolyRaw.natMul (PolyRaw.const 2) hc')))
      (raw_eqn (PolyRaw.natAdd hj (PolyRaw.const 1)) hc') (raw_eqn hj hc')
      (raw_eqn hj (PolyRaw.natAdd hc' (PolyRaw.const 1)))

end

/-! ### The graph in polynomial time -/

private theorem raw_varE : PolyRaw varE := by
  have h : ∀ i, PolyRaw fun v : ℕ => 4 * v + i := fun i =>
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) PolyRaw.id) (PolyRaw.const i)
  have h0 : PolyRaw fun v : ℕ => 4 * v := PolyRaw.natMul (PolyRaw.const 4) PolyRaw.id
  exact PolyRaw.cons (h0.pair (h 1)) (PolyRaw.cons (h0.pair (h 2)) (PolyRaw.cons
    ((h 1).pair (h 3)) (PolyRaw.cons ((h 2).pair (h 3)) (PolyRaw.singleton ((h 3).pair (h 4))))))

private theorem raw_edges (q : Polynomial ℕ) {C : List Bool → List (List (ℕ × Bool))}
    (hC : PolyRaw C) :
    PolyRaw fun x : List Bool => edges (q.eval x.length) (C x) := by
  have hq : PolyRaw fun x : List Bool => q.eval x.length := PolyRaw.polyEval q PolyRaw.length
  refine PolyRaw.append (PolyRaw.listFlatMap (f := fun (_ : List Bool) v => varE v) (raw_rng q)
    (PolyRaw.snd.comp raw_varE)) ?_
  refine PolyRaw.listFlatMapIdx (f := fun (x : List Bool) p => clE (q.eval x.length) p) hC ?_
  have hM : PolyRaw fun p : List Bool × (List (ℕ × Bool) × ℕ) => 4 * q.eval p.1.length :=
    PolyRaw.natMul (PolyRaw.const 4) (PolyRaw.fst.comp hq)
  have hd : PolyRaw fun p : List Bool × (List (ℕ × Bool) × ℕ) =>
      4 * q.eval p.1.length + 1 + p.2.2 :=
    PolyRaw.natAdd (PolyRaw.natAdd hM (PolyRaw.const 1)) (PolyRaw.snd.comp PolyRaw.snd)
  refine PolyRaw.cons (hM.pair hd) (PolyRaw.listMap (α := List Bool × (List (ℕ × Bool) × ℕ))
    (f := fun p l => (4 * q.eval p.1.length + 1 + p.2.2, node l.1 (!l.2)))
    (PolyRaw.snd.comp PolyRaw.fst) ?_)
  exact (PolyRaw.fst.comp hd).pair (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4)
    (PolyRaw.snd.comp PolyRaw.fst)) (raw_bool (fun b => if !b then 1 else 2)
      (PolyRaw.snd.comp PolyRaw.snd)))

/-! ### The reduction -/

private theorem geo_encode (i : ℕ × List (ℕ × ℕ) × ℕ) (h : i.2.2 < i.1)
    (h' : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1) :
    geographyDec (bitEncode i) = true ↔ GeoWins (i.1 + 1) i.2.1 i.2.2 [i.2.2] := by
  unfold geographyDec
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  exact ⟨fun h => h.2.2, fun h3 => ⟨h, h', h3⟩⟩

private theorem hard {L : DecisionProblem} (hL : L ∈ Cslib.Complexity.Classes.PSPACE) :
    Cslib.CookLevin.PolyManyOneRed L geographyDec := by
  classical
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hL
  obtain ⟨c₁, c₂, k, S, hS, M, hdec, hs, -⟩ := Cslib.Turing.MultiTapeTM.mem_DSPACE_iff.mp hd
  obtain ⟨D, A, B, ht⟩ := hs.exists_exponential_timeBoundedBy hdec
  let instLocalAuto1 : Fintype S := Fintype.ofFinite S
  let cp : Polynomial ℕ := Polynomial.C 2 * (Polynomial.C c₁ * Polynomial.X ^ d +
    Polynomial.C c₂) + Polynomial.X + Polynomial.C 2
  let Tq : Polynomial ℕ := Polynomial.X ^ D + Polynomial.C (A + B)
  let Mp : Polynomial ℕ := Polynomial.C 2 * ((Tq + Polynomial.C 1) * (Polynomial.C 3 *
    (Polynomial.C (RQ S) + (Polynomial.C 2 * cp + Polynomial.C 1) * Polynomial.C (WC k))))
  have hcp : ∀ n, cp.eval n = 2 * (c₁ * n ^ d + c₂) + n + 2 := fun n => by
    simp only [cp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
  have hTq : ∀ n, Tq.eval n = n ^ D + (A + B) := fun n => by
    simp only [Tq, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  have hMp : ∀ n, Mp.eval n = 2 * ((Tq.eval n + 1) * (3 * NN k S (cp.eval n))) := fun n => by
    simp only [Mp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, NN]
  let C : List Bool → List (List (ℕ × Bool)) := fun x =>
    cnf M x (cp.eval x.length) (Tq.eval x.length)
  have hC : PolyRaw C := raw_cnf M cp Tq
  let G : List Bool → ℕ × List (ℕ × ℕ) × ℕ := fun x =>
    (4 * Mp.eval x.length + 1 + (C x).length, edges (Mp.eval x.length) (C x), 0)
  have hG : PolyRaw G := (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4)
    (PolyRaw.polyEval Mp PolyRaw.length)) (PolyRaw.const 1)) (hC.comp PolyRaw.length)).pair
      ((raw_edges Mp hC).pair (PolyRaw.const 0))
  refine ⟨fun x => bitEncode (G x), (hG.comp raw_encode).isPolyTime, fun x => ?_⟩
  have hlt : ∀ c ∈ C x, ∀ l ∈ c, l.1 < Mp.eval x.length := by
    rw [hMp]; exact cnf_lt M x _ _
  have hN : 0 < NN k S (cp.eval x.length) :=
    (Nat.zero_le _).trans_lt (aQ_lt _ ((none, none) : Ct S))
  have hM0 : 0 < Mp.eval x.length := by
    rw [hMp]; exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hgeo : geographyDec (bitEncode (G x)) = true ↔ Val (Sat (C x)) (Mp.eval x.length) 0
      fun _ => false := by
    rw [geo_encode (G x) (by change 0 < 4 * _ + 1 + _; omega) (edges_lt hlt)]
    exact geo_iff hlt hM0 _
  have hcx := hcp x.length
  have hgood := good_iff (T := Tq.eval x.length) (G := GG M (cp.eval x.length))
    (init := enc (cp.eval x.length) (view (M.initCfg x))) (acc := aQ ((none, some true) : Ct S)) hN
    (fun β γ h => GG_congr M (by omega) β γ h) (aQ_lt _ _) fun _ => false
  have hval : Val (Sat (C x)) (Mp.eval x.length) 0 (fun _ => false) ↔
      (GG M (cp.eval x.length))^[2 ^ Tq.eval x.length]
        (enc (cp.eval x.length) (view (M.initCfg x))) (aQ ((none, some true) : Ct S)) = true := by
    rw [← Bool.not_eq_false, ← hgood, Good, not_not, hMp, ← sat_cnf]
  have hle : A * 2 ^ (x.length ^ D) + B ≤ 2 ^ Tq.eval x.length := by
    rw [hTq, Nat.pow_add]
    have h1 : A + B < 2 ^ (A + B) := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ (x.length ^ D) := Nat.pow_pos (by omega)
    have h3 := Nat.mul_le_mul_left (2 ^ (x.length ^ D)) h1.le
    rw [Nat.mul_add, Nat.mul_comm _ A] at h3
    have h4 : B ≤ 2 ^ (x.length ^ D) * B := Nat.le_mul_of_pos_left _ h2
    omega
  have hacc := GG_accept M (hs x) hcx
    (Cslib.Turing.MultiTapeTM.runsInTime_iff_halted.mp ((ht x).mono hle)) (hdec x)
  rw [hacc] at hval
  have hind : MultiTapeTM.indicator (Cslib.Complexity.Classes.langOf L) x = L x := by
    cases hLx : L x <;> simp [MultiTapeTM.indicator, Cslib.Complexity.Classes.langOf, hLx]
  rw [hind] at hval
  exact Bool.eq_iff_iff.mpr (hgeo.trans hval).symm

end MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Game

/-! ### Geography is in polynomial space -/

namespace MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Game
open MetaMathlibExt ComplexityTheory BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete
open MetaMathlibExt.TM2Composition (eval_mono)
open Function

variable {α : Type} [BitstringEncoding α]

/-! ### The search step in polynomial time -/

/-- The search step that tries the edge `e` of the top frame, with the edges `R` left. -/
private def dnext (E : List (ℕ × ℕ)) (b : Bool) (p : ℕ × List (ℕ × ℕ)) (F : List (ℕ × List (ℕ × ℕ)))
    (e : ℕ × ℕ) (R : List (ℕ × ℕ)) : St :=
  if decide (e.1 = p.1) && !((p.1 :: F.map Prod.fst).any fun v => decide (e.2 = v)) then
    ((false, b), (e.2, E) :: (p.1, R) :: F) else ((false, b), (p.1, R) :: F)

/-- The search step on a nonempty stack. -/
private def dcase (E : List (ℕ × ℕ)) (m b : Bool) (p : ℕ × List (ℕ × ℕ))
    (F : List (ℕ × List (ℕ × ℕ))) :
    St :=
  if m then (if b then ((false, false), p :: F) else ((true, true), F))
  else lcase p.2 ((true, false), F) fun e R => dnext E b p F e R

private theorem dstep_cons (E : List (ℕ × ℕ)) (m b : Bool) (p : ℕ × List (ℕ × ℕ))
    (F : List (ℕ × List (ℕ × ℕ))) : dstep E ((m, b), p :: F) = dcase E m b p F := by
  obtain ⟨v, R⟩ := p
  cases m with
  | true => cases b <;> rfl
  | false =>
    cases R with
    | nil => rfl
    | cons e R =>
      have h : (e.1 = v ∧ e.2 ∉ (v :: F.map Prod.fst)) ↔
          (decide (e.1 = v) && !((v :: F.map Prod.fst).any fun w => decide (e.2 = w))) = true := by
        rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true,
          List.any_eq_true]
        refine and_congr_right fun _ => not_congr ⟨fun h => ⟨_, h, by simp⟩, ?_⟩
        rintro ⟨w, h1, h2⟩
        rwa [of_decide_eq_true h2]
      change (if e.1 = v ∧ e.2 ∉ (v :: F.map Prod.fst) then _ else _) =
        (if (decide (e.1 = v) && !((v :: F.map Prod.fst).any fun w => decide (e.2 = w))) = true
          then _ else _)
      by_cases h' : e.1 = v ∧ e.2 ∉ (v :: F.map Prod.fst)
      · rw [ite_eq_left h', ite_eq_left (h.mp h')]
      · rw [ite_eq_right h', ite_eq_right (fun g => h' (h.mpr g))]

private theorem raw_dnext {E : α → List (ℕ × ℕ)} {b : α → Bool} {p : α → ℕ × List (ℕ × ℕ)}
    {F : α → List (ℕ × List (ℕ × ℕ))} {e : α → ℕ × ℕ} {R : α → List (ℕ × ℕ)} (hE : PolyRaw E)
    (hb : PolyRaw b) (hp : PolyRaw p) (hF : PolyRaw F) (he : PolyRaw e) (hR : PolyRaw R) :
    PolyRaw fun a => dnext (E a) (b a) (p a) (F a) (e a) (R a) := by
  have v : PolyRaw fun a => (p a).1 := hp.comp PolyRaw.fst
  have e2 : PolyRaw fun a => (e a).2 := he.comp PolyRaw.snd
  have st : PolyRaw fun a => ((p a).1, R a) :: F a := PolyRaw.cons (PolyRaw.pair v hR) hF
  have fb : PolyRaw fun a => (false, b a) := PolyRaw.pair (PolyRaw.const false) hb
  have vs : PolyRaw fun a => (p a).1 :: (F a).map Prod.fst :=
    PolyRaw.cons v (PolyRaw.listMap (f := fun _ d => d.1) hF (PolyRaw.snd.comp PolyRaw.fst))
  have ht : PolyRaw fun a => ((p a).1 :: (F a).map Prod.fst).any fun w => decide ((e a).2 = w) :=
    raw_any (p := fun a w => decide ((e a).2 = w)) vs
      (raw_eqn (PolyRaw.fst.comp e2) PolyRaw.snd)
  have hc : PolyRaw fun a => decide ((e a).1 = (p a).1) &&
      !(((p a).1 :: (F a).map Prod.fst).any fun w => decide ((e a).2 = w)) :=
    PolyRaw.boolOp (fun x y => x && !y) (raw_eqn (he.comp PolyRaw.fst) v) ht
  have h1 : PolyRaw fun a => ((false, b a), ((e a).2, E a) :: ((p a).1, R a) :: F a) :=
    PolyRaw.pair fb (PolyRaw.cons (PolyRaw.pair e2 hE) st)
  exact PolyRaw.ite hc h1 (PolyRaw.pair fb st)

private theorem raw_dcase {E : α → List (ℕ × ℕ)} {m b : α → Bool} {p : α → ℕ × List (ℕ × ℕ)}
    {F : α → List (ℕ × List (ℕ × ℕ))} (hE : PolyRaw E) (hm : PolyRaw m) (hb : PolyRaw b)
    (hp : PolyRaw p) (hF : PolyRaw F) :
    PolyRaw fun a => dcase (E a) (m a) (b a) (p a) (F a) := by
  have h1 : PolyRaw fun a => ((false, false), p a :: F a) :=
    PolyRaw.pair (PolyRaw.const (false, false)) (PolyRaw.cons hp hF)
  have h2 : PolyRaw fun a => ((true, true), F a) := PolyRaw.pair (PolyRaw.const (true, true)) hF
  have h3 : PolyRaw fun a => ((true, false), F a) := PolyRaw.pair (PolyRaw.const (true, false)) hF
  have h4 : PolyRaw fun q : α × (ℕ × ℕ) × List (ℕ × ℕ) =>
      dnext (E q.1) (b q.1) (p q.1) (F q.1) q.2.1 q.2.2 :=
    raw_dnext (PolyRaw.fst.comp hE) (PolyRaw.fst.comp hb) (PolyRaw.fst.comp hp)
      (PolyRaw.fst.comp hF) (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.snd)
  have h5 : PolyRaw fun a => lcase (p a).2 ((true, false), F a) fun d l =>
      dnext (E a) (b a) (p a) (F a) d l := raw_lcase (hp.comp PolyRaw.snd) h3 h4
  exact PolyRaw.ite hm (PolyRaw.ite hb h1 h2) h5

/-- One round on a decoded state: stop with the value when the stack is empty. -/
private def rnd (p : List (ℕ × ℕ) × St) : List Bool :=
  lcase p.2.2 [true, p.2.1.2] fun d F =>
    false :: false :: bitEncode (p.1, dcase p.1 p.2.1.1 p.2.1.2 d F)

/-- The first round on a decoded instance. -/
private def fst0 (i : ℕ × List (ℕ × ℕ) × ℕ) : List Bool :=
  if decide (i.2.2 < i.1) && !(i.2.1.any fun e => !(decide (e.1 < i.1) && decide (e.2 < i.1))) then
    false :: false :: bitEncode (i.2.1, (((false, false), [(i.2.2, i.2.1)]) : St))
  else [true, false]

private theorem raw_rnd : PolyRaw rnd := by
  have E : PolyRaw fun p : List (ℕ × ℕ) × St => p.1 := PolyRaw.fst
  have c : PolyRaw fun p : List (ℕ × ℕ) × St => p.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have F : PolyRaw fun p : List (ℕ × ℕ) × St => p.2.2 := PolyRaw.snd.comp PolyRaw.snd
  refine raw_lcase (g := fun q => false :: false :: bitEncode (q.1.1,
    dcase q.1.1 q.1.2.1.1 q.1.2.1.2 q.2.1 q.2.2)) F ((PolyRaw.const true).cons
      (c.comp PolyRaw.snd).singleton) ((PolyRaw.const false).cons ((PolyRaw.const false).cons
        (PolyRaw.comp (PolyRaw.pair (PolyRaw.fst.comp E) (raw_dcase (PolyRaw.fst.comp E)
          (PolyRaw.fst.comp (c.comp PolyRaw.fst)) (PolyRaw.fst.comp (c.comp PolyRaw.snd))
          (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.snd))) raw_encode)))

private theorem raw_fst0 : PolyRaw fst0 := by
  have n : PolyRaw fun i : ℕ × List (ℕ × ℕ) × ℕ => i.1 := PolyRaw.fst
  have E : PolyRaw fun i : ℕ × List (ℕ × ℕ) × ℕ => i.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have s : PolyRaw fun i : ℕ × List (ℕ × ℕ) × ℕ => i.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have h : PolyRaw fun i : ℕ × List (ℕ × ℕ) × ℕ =>
      i.2.1.any fun e => !(decide (e.1 < i.1) && decide (e.2 < i.1)) :=
    raw_any (p := fun i e => !(decide (e.1 < i.1) && decide (e.2 < i.1))) E
      (PolyRaw.boolOp (fun x y => !(x && y))
        (raw_ltn (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp n))
        (raw_ltn (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.fst.comp n)))
  exact PolyRaw.ite (PolyRaw.boolOp (fun x y => x && !y) (raw_ltn s n) h)
    ((PolyRaw.const false).cons ((PolyRaw.const false).cons (PolyRaw.comp (E.pair
      ((PolyRaw.const (false, false)).pair (s.pair E).singleton)) raw_encode)))
    (PolyRaw.const [true, false])

/-- The iterated map of the decision procedure. -/
private def rndB (w : List Bool) : List Bool :=
  lcase w [true, false] fun d l =>
    if d then (bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ) l).elim [true, false] fst0
    else (bitDecode (α := List (ℕ × ℕ) × St) l).elim [true, false] rnd

private theorem polyCanonical_edges : PolyCanonical (List (ℕ × ℕ)) :=
  polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)

private theorem polyDecodable_edges : PolyDecodable (List (ℕ × ℕ)) :=
  polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)

private theorem polyCanonical_inst : PolyCanonical (ℕ × List (ℕ × ℕ) × ℕ) :=
  polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_edges polyCanonical_nat)

private theorem poly_rndB : IsPolyTime rndB := by
  have h1 : IsPolyTime fun x : List Bool =>
      (bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ) x).elim [true, false] fst0 :=
    PolyRaw.decodeElim polyCanonical_inst (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_edges polyDecodable_nat)) raw_fst0 _
  have h2 : IsPolyTime fun x : List Bool =>
      (bitDecode (α := List (ℕ × ℕ) × St) x).elim [true, false] rnd :=
    PolyRaw.decodeElim (polyCanonical_prod polyCanonical_edges (polyCanonical_prod
        (polyCanonical_prod polyCanonical_bool polyCanonical_bool)
        (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_edges))))
      (polyDecodable_prod polyDecodable_edges (polyDecodable_prod
        (polyDecodable_prod polyDecodable_bool polyDecodable_bool)
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_edges))))
      raw_rnd _
  have t : PolyRaw fun q : List Bool × Bool × List Bool => q.2.2 := PolyRaw.snd.comp PolyRaw.snd
  exact (raw_lcase (g := fun q : List Bool × Bool × List Bool =>
      if q.2.1 then (bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ) q.2.2).elim [true, false] fst0
      else (bitDecode (α := List (ℕ × ℕ) × St) q.2.2).elim [true, false] rnd) PolyRaw.id
    (PolyRaw.const _) (PolyRaw.ite (PolyRaw.snd.comp PolyRaw.fst)
      (t.comp (PolyRaw.of_bits h1)) (t.comp (PolyRaw.of_bits h2)))).isPolyTime

private theorem rndB_true (l : List Bool) : rndB (true :: l) =
    (bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ) l).elim [true, false] fst0 := rfl

private theorem rndB_false (p : List (ℕ × ℕ) × St) : rndB (false :: bitEncode p) = rnd p := by
  change (bitDecode (α := List (ℕ × ℕ) × St) (bitEncode p)).elim [true, false] rnd = _
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  rfl

private theorem rnd_nil (E : List (ℕ × ℕ)) (c : Bool × Bool) : rnd (E, c, []) = [true, c.2] := rfl

private theorem rnd_cons (E : List (ℕ × ℕ)) (c : St) (h : c.2 ≠ []) :
    rnd (E, c) = false :: false :: bitEncode (E, dstep E c) := by
  obtain ⟨⟨m, b⟩, F⟩ := c
  cases F with
  | nil => exact absurd rfl h
  | cons p F => rw [dstep_cons]; rfl

/-! ### The size of a state -/

private theorem len_pair {β : Type} [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  rw [PolyRaw.encode_pair, List.length_append, length_delimit]

private theorem len_list {l : List α} {B : ℕ} (h : ∀ a ∈ l, (bitEncode a).length ≤ B) :
    (bitEncode l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [PolyRaw.encode_nil]
  | cons a l ih =>
    rw [PolyRaw.encode_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

private theorem len_mem {l : List α} {a : α} (h : a ∈ l) : (bitEncode a).length ≤
    (bitEncode l).length := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  rw [PolyRaw.encode_append, PolyRaw.encode_cons]
  simp only [List.length_append, length_delimit]
  omega

private theorem len_suffix {l m : List α} (h : l <:+ m) :
    (bitEncode l).length ≤ (bitEncode m).length := by
  obtain ⟨s, rfl⟩ := h
  rw [PolyRaw.encode_append, List.length_append]
  omega

private theorem len_state {E : List (ℕ × ℕ)} {s B : ℕ} {c : St} (hE : (bitEncode E).length ≤ B)
    (hs : (bitEncode s).length ≤ B) (h : Inv E s c) :
    (bitEncode (E, c)).length ≤ 2 * B + 10 + (B + 1) * (2 * (3 * B + 1) + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨⟨m, b⟩, F⟩ := c
  dsimp only at h1 h2 h3
  have hv : ∀ v ∈ s :: E.map Prod.snd, (bitEncode v).length ≤ B := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hs
    · obtain ⟨⟨a, b⟩, he, rfl⟩ := List.mem_map.mp hv
      have h4 := len_mem he
      rw [len_pair] at h4
      dsimp only
      omega
  have hF : F.length ≤ B + 1 := by
    have h4 := h1.length_le_of_subset (l₂ := s :: E.map Prod.snd) (l₁ := F.map Prod.fst) fun v hv
        => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact h2 p hp
    have h5 := PolyRaw.length_le_encode_list E
    simp only [List.length_map, List.length_cons] at h4
    omega
  have hl : (bitEncode F).length ≤ F.length * (2 * (3 * B + 1) + 1) := len_list fun p hp => by
    obtain ⟨v, R⟩ := p
    rw [len_pair]
    have h4 := hv v (h2 _ hp)
    have h5 := len_suffix (h3 _ hp)
    dsimp only at h5
    omega
  have h6 := Nat.mul_le_mul_right (2 * (3 * B + 1) + 1) hF
  have h7 : (bitEncode (m, b)).length = 4 := by rw [len_pair]; rfl
  rw [len_pair, len_pair, h7]
  omega

/-! ### Geography is in polynomial space -/

private theorem first_empty (f : St → St) (c : St) {n : ℕ} (h : (f^[n] c).2 = []) :
    ∃ m ≤ n, (f^[m] c).2 = [] ∧ ∀ i < m, (f^[i] c).2 ≠ [] := by
  classical
  have h' : ∃ n, (f^[n] c).2 = [] := ⟨n, h⟩
  exact ⟨Nat.find h', Nat.find_min' h' h, Nat.find_spec h', fun i hi => Nat.find_min h' hi⟩

private theorem iter_nil (E : List (ℕ × ℕ)) (c : St) (h : c.2 = []) (n : ℕ) : (dstep E)^[n] c = c
    := by
  obtain ⟨m, F⟩ := c
  obtain rfl : F = [] := h
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply]; exact ih

private theorem geo_mem : geographyDec ∈ Cslib.Complexity.Classes.PSPACE := by
  obtain ⟨C, hC, hCe⟩ := polyCanonical_inst
  obtain ⟨p, hp⟩ := hC.length_bound
  let W : Polynomial ℕ := Polynomial.C 2 * p + Polynomial.C 11 + (p + Polynomial.C 1) *
    (Polynomial.C 2 * (Polynomial.C 3 * p + Polynomial.C 1) + Polynomial.C 1) + Polynomial.X
  have hW : ∀ n, W.eval n = 2 * p.eval n + 11 + (p.eval n + 1) * (2 * (3 * p.eval n + 1) + 1) + n :=
    fun n => by simp only [W, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  refine Loop.mem_PSPACE_of_loop poly_rndB W fun x => ?_
  have h0 : (true :: x).length ≤ W.eval x.length := by rw [hW, List.length_cons]; omega
  have stop : rndB (true :: x) = [true, geographyDec x] →
      ∃ (n : ℕ) (g : ℕ → List Bool), g 0 = true :: x ∧
        (∀ i < n, rndB (g i) = false :: g (i + 1)) ∧ rndB (g n) = [true, geographyDec x] ∧
        ∀ i ≤ n, (g i).length ≤ W.eval x.length := fun h =>
    ⟨0, fun _ => true :: x, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), h, fun _ _ => h0⟩
  cases hx : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ) x with
  | none =>
    refine stop ?_
    rw [rndB_true, hx]
    unfold geographyDec
    rw [hx]
    rfl
  | some i =>
    obtain ⟨n, E, s⟩ := i
    have hdec : geographyDec x = true ↔ s < n ∧ (∀ e ∈ E, e.1 < n ∧ e.2 < n) ∧
        GeoWins (n + 1) E s [s] := by
      unfold geographyDec
      rw [hx]
      simp only [decide_eq_true_eq]
    have hg : (decide (s < n) && !(E.any fun e => !(decide (e.1 < n) && decide (e.2 < n)))) = true ↔
        s < n ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false,
        Bool.not_eq_false]
    have h1 : rndB (true :: x) = fst0 (n, E, s) := by rw [rndB_true, hx]; rfl
    by_cases hb : s < n ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n
    · have h2 : rndB (true :: x) =
          false :: false :: bitEncode (E, (((false, false), [(s, E)]) : St)) := by
        rw [h1]; exact ite_eq_left (hg.mpr hb)
      obtain ⟨b, ⟨N, hN⟩, hbw⟩ := search_start E s
      obtain ⟨m, hm, hm1, hm2⟩ := first_empty (dstep E) ((false, false), [(s, E)]) (n := N)
        (by rw [hN])
      have hm3 : (dstep E)^[m] ((false, false), [(s, E)]) = ((true, b), []) := by
        rw [← hN, show N = (N - m) + m by omega, iterate_add_apply, iter_nil _ _ hm1]
      have hb2 : b = geographyDec x := by
        refine Bool.eq_iff_iff.mpr (hbw.trans ?_)
        rw [hdec, ← wn_of_bound hb.2]
        exact ⟨fun h => ⟨hb.1, hb.2, h⟩, fun h => h.2.2⟩
      let g : ℕ → List Bool := fun j => Nat.casesOn j (true :: x) fun j =>
        false :: bitEncode (E, (dstep E)^[j] ((false, false), [(s, E)]))
      refine ⟨m + 1, g, rfl, fun i hi => ?_, ?_, fun i _ => ?_⟩
      · rcases i with _ | i
        · exact h2
        · change rndB (false :: bitEncode _) = false :: false :: bitEncode _
          rw [rndB_false, rnd_cons _ _ (hm2 i (by omega)), iterate_succ_apply']
      · change rndB (false :: bitEncode _) = _
        rw [rndB_false, hm3, rnd_nil, hb2]
      · rcases i with _ | i
        · exact h0
        · have hlen := hp x
          rw [hCe x _ hx, len_pair, len_pair] at hlen
          have h3 := len_state (B := p.eval x.length) (by omega) (by omega) (inv_start E s i)
          change (false :: bitEncode _).length ≤ _
          rw [hW, List.length_cons]
          omega
    · refine stop ?_
      have h2 : geographyDec x = false := by
        rw [← Bool.not_eq_true, hdec]
        exact fun h => hb ⟨h.1, h.2.1⟩
      rw [h1, h2]
      exact ite_eq_right fun h => hb (hg.mp h)

end MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete.Game

namespace MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- **Geography is PSPACE-complete.** The Geography decision problem belongs to PSPACE, and every
decision problem in PSPACE has a polynomial-time many-one reduction to it.

Source: T. J. Schaefer, "On the complexity of some two-
person perfect-information games", Journal of Computer and System Sciences 16 (1978),
185-225. -/
public theorem geography_pspace_complete :
    geographyDec ∈ PSPACE ∧ ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ PSPACE → Cslib.CookLevin.PolyManyOneRed L geographyDec :=
  ⟨Game.geo_mem, fun _ hL => Game.hard hL⟩

end MetaMathlibExt.Complexity.KeyTheorems.GeographyPSPACEComplete
