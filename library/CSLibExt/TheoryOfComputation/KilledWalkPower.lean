/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCP.DinurGraphPowering
public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Lean.Elab.Tactic.Omega

/-!
# Killed-walk powers of constraint graphs

`KilledWalkPowerWanted.distanceGraph` and `KilledWalkPowerWanted.Neighborhood` describe
the metric neighborhoods, represented by `KilledWalkPowerWanted.Coordinates` in
`KilledWalkPowerWanted.Alphabet` and read by `KilledWalkPowerWanted.opinion`.
`KilledWalkPowerWanted.WalkLabel` and `KilledWalkPowerWanted.PowerEdge` retain edge identity.
`KilledWalkPowerWanted.killedRun`, `KilledWalkPowerWanted.walkVertex` and
`KilledWalkPowerWanted.FirstKill` describe stopping, and `KilledWalkPowerWanted.powerHead`
and `KilledWalkPowerWanted.powerConstraint` use `KilledWalkPowerWanted.localTest`.
`KilledWalkPowerWanted.uniformProb` and `KilledWalkPowerWanted.outgoingCount` count strings.

## Main results

* `KilledWalkPowerWanted.killed_walk_power_wanted`: coordinates, killed walks, edge counts
  and probability laws.

Source: J. Radhakrishnan and M. Sudan, "On Dinur's Proof of the PCP Theorem", Bulletin of the AMS
44(1), 2007. See also J. Radhakrishnan, "Gap Amplification in PCPs Using Lazy Random Walks",
ICALP 2006, LNCS 4051, and I. Dinur, "The PCP Theorem by Gap Amplification",
Journal of the ACM 54(3), 2007.
-/

@[expose] public section

namespace KilledWalkPowerWanted

open DinurGraphPowering
open scoped BigOperators

/-- The simple graph on `V` in which two distinct vertices `u` and `w` are adjacent when some port
joins them, that is, `(G.graph.rot (u, j)).1 = w` or `(G.graph.rot (w, j)).1 = u` for some port
`j`; loops and parallel ports are forgotten. Its graph distance defines the radius-`t`
neighbourhoods. -/
def distanceGraph {V Symbol : Type*} {d : ℕ} (G : ConstraintGraph V d Symbol) : SimpleGraph V :=
  EndpointMapMultigraph.underlyingGraph (fun e : V × Fin d => e.1)
    (fun e => (G.graph.rot e).1)

abbrev Neighborhood {V Symbol : Type*} {d : ℕ} (G : ConstraintGraph V d Symbol)
    (t : ℕ) (a : V) :=
  {w : V // (distanceGraph G).edist a w ≤ (t : ℕ∞)}

abbrev Alphabet (Symbol : Type*) (d t : ℕ) := Fin ((d + 1) ^ t) → Symbol

abbrev WalkLabel (d t : ℕ) := Fin (5 * t) → Fin d × Fin t

abbrev PowerEdge (V : Type*) (d t : ℕ) := V × WalkLabel d t

abbrev Coordinates {V Symbol : Type*} {d : ℕ} (G : ConstraintGraph V d Symbol) (t : ℕ) :=
  (a : V) → Neighborhood G t a ↪ Fin ((d + 1) ^ t)

noncomputable def opinion {V Symbol : Type*} {d t : ℕ} (G : ConstraintGraph V d Symbol)
    (c : Coordinates G t) (a : V) (A : Alphabet Symbol d t) (w : V) : Option Symbol := by
  classical
  exact if h : (distanceGraph G).edist a w ≤ (t : ℕ∞) then
    some (A (c a ⟨w, h⟩)) else none

/-- Two partial assignments `A` and `B` pass the test at the port `j` of `u`, with
`v = (G.graph.rot (u, j)).1`, when one of `A u`, `A v`, `B u`, `B v` is `none`, or when
`A u = B u = some x`, `A v = B v = some y` and `G.constraint (u, j) x y` holds. -/
def localTest {V Symbol : Type*} {d : ℕ} (G : ConstraintGraph V d Symbol)
    (A B : V → Option Symbol) (e : V × Fin d) : Prop :=
  A e.1 = none ∨ A ((G.graph.rot e).1) = none ∨
    B e.1 = none ∨ B ((G.graph.rot e).1) = none ∨
    ∃ x y : Symbol, A e.1 = some x ∧ B e.1 = some x ∧
      A ((G.graph.rot e).1) = some y ∧ B ((G.graph.rot e).1) = some y ∧
      G.constraint e x y

/-- Starting at `a`, follow the ports `j` of a list of pairs `(j, s)`, one step per entry, and stop
right after the first entry with `s = 0`. The result is `some (b, edges)`, where `b` is the vertex
reached and `edges` lists the traversed pairs (vertex, port) in order, or `none` when no entry has
`s = 0`. The value `0` of `s` marks the stop. -/
def killedRun {V Symbol : Type*} {d t : ℕ} (G : ConstraintGraph V d Symbol) (a : V) :
    List (Fin d × Fin t) → Option (V × List (V × Fin d))
  | [] => none
  | (j, s) :: rest =>
    let b := (G.graph.rot (a, j)).1
    if s.val = 0 then some (b, [(a, j)]) else
      match killedRun G b rest with
      | none => none
      | some (z, edges) => some (z, (a, j) :: edges)

/-- The vertex sequence of the walk from `a` along the ports `(τ i).1`, ignoring the stop symbols,
constant after step `5t`. -/
def walkVertex {V Symbol : Type*} {d t : ℕ} (G : ConstraintGraph V d Symbol)
    (a : V) (τ : WalkLabel d t) : ℕ → V
  | 0 => a
  | n + 1 => if h : n < 5 * t then
      (G.graph.rot (walkVertex G a τ n, (τ ⟨n, h⟩).1)).1 else walkVertex G a τ n

def FirstKill {d t : ℕ} (τ : WalkLabel d t) (k : Fin (5 * t)) : Prop :=
  (τ k).2.val = 0 ∧ ∀ i : Fin (5 * t), i.val < k.val → (τ i).2.val ≠ 0

def powerHead {V Symbol : Type*} {d t : ℕ} (G : ConstraintGraph V d Symbol)
    (e : PowerEdge V d t) : V :=
  match killedRun G e.1 (List.ofFn e.2) with
  | none => e.1
  | some (b, _) => b

noncomputable def powerConstraint {V Symbol : Type*} {d t : ℕ} (G : ConstraintGraph V d Symbol)
    (c : Coordinates G t) (e : PowerEdge V d t) (A B : Alphabet Symbol d t) : Prop :=
  match killedRun G e.1 (List.ofFn e.2) with
  | none => True
  | some (b, edges) => ∀ f ∈ edges,
      localTest G (opinion G c e.1 A) (opinion G c b B) f

/-- `#{x : P x} / #X` for a finite type `X` (`0` when `X` is empty). -/
noncomputable def uniformProb {X : Type*} [Fintype X] (P : X → Prop) : ℚ := by
  classical
  exact ((Finset.univ.filter P).card : ℚ) / Fintype.card X

noncomputable def outgoingCount {V : Type*} [Fintype V] (d t : ℕ) (a : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : PowerEdge V d t => e.1 = a)).card

private def lazyEndpoint {V Symbol : Type*} {d : ℕ} (G : ConstraintGraph V d Symbol)
    (a : V) : (n : ℕ) → (Fin n → Option (Fin d)) → V
  | 0, _ => a
  | n + 1, f => lazyEndpoint G (match f 0 with
      | none => a
      | some j => (G.graph.rot (a, j)).1) n (Fin.tail f)

private lemma lazyEndpoint_none {V Symbol : Type*} {d : ℕ}
    (G : ConstraintGraph V d Symbol) (a : V) (n : ℕ) :
    lazyEndpoint G a n (fun _ => none) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change lazyEndpoint G a n (fun _ => none) = a
    exact ih

private lemma adjacent_port {V Symbol : Type*} {d : ℕ}
    (G : ConstraintGraph V d Symbol) {a b : V} (h : (distanceGraph G).Adj a b) :
    ∃ j : Fin d, (G.graph.rot (a, j)).1 = b := by
  obtain ⟨_, e, he⟩ := (EndpointMapMultigraph.underlyingGraph_adj _ _).mp h
  rcases he with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact ⟨e.2, by simpa [← ha] using hb⟩
  · refine ⟨(G.graph.rot e).2, ?_⟩
    have hrot : G.graph.rot (a, (G.graph.rot e).2) = e := by
      simpa [← ha] using G.graph.rot_rot e
    exact (congrArg Prod.fst hrot).trans hb

private lemma walk_encoded {V Symbol : Type*} {d : ℕ}
    (G : ConstraintGraph V d Symbol) {a b : V} (p : (distanceGraph G).Walk a b)
    (n : ℕ) (hn : p.length ≤ n) :
    ∃ f : Fin n → Option (Fin d), lazyEndpoint G a n f = b := by
  induction p generalizing n with
  | nil => exact ⟨fun _ => none, lazyEndpoint_none G _ n⟩
  | @cons a u b h p ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      obtain ⟨j, hj⟩ := adjacent_port G h
      obtain ⟨f, hf⟩ := ih n (by simpa using hn)
      exact ⟨Fin.cons (some j) f, by simpa [lazyEndpoint, hj] using hf⟩

private lemma coordinates_exist {V Symbol : Type*} [Finite V] {d : ℕ}
    (G : ConstraintGraph V d Symbol) (t : ℕ) : Nonempty (Coordinates G t) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  refine ⟨fun a => Classical.choice (Function.Embedding.nonempty_of_card_le ?_)⟩
  have h (w : Neighborhood G t a) :
      ∃ f : Fin t → Option (Fin d), lazyEndpoint G a t f = w.val := by
    have htop : (distanceGraph G).edist a w.val ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) w.property
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
    exact walk_encoded G p t (by exact_mod_cast hp ▸ w.property)
  let e : Neighborhood G t a ↪ (Fin t → Option (Fin d)) :=
    ⟨fun w => Classical.choose (h w), fun x y hxy => Subtype.ext <|
      (Classical.choose_spec (h x)).symm.trans <|
        (congrArg (lazyEndpoint G a t) hxy).trans (Classical.choose_spec (h y))⟩
  simpa [Fintype.card_fun] using Fintype.card_le_of_embedding e

private lemma opinions {V Symbol : Type*} {d t : ℕ}
    (G : ConstraintGraph V d Symbol) (c : Coordinates G t)
    (a : V) (A : Alphabet Symbol d t) (w : V) :
    (opinion G c a A w = none ↔ ¬ (distanceGraph G).edist a w ≤ (t : ℕ∞)) ∧
    (∀ h : (distanceGraph G).edist a w ≤ (t : ℕ∞),
      opinion G c a A w = some (A (c a ⟨w, h⟩))) := by
  classical
  constructor
  · simp [opinion]
  · intro h
    simp [opinion, h]

private lemma realize {V Symbol : Type*} {d t : ℕ}
    (G : ConstraintGraph V d Symbol) (c : Coordinates G t)
    (a : V) (p : Neighborhood G t a → Symbol) :
    ∃ A : Alphabet Symbol d t, ∀ w : Neighborhood G t a,
      opinion G c a A w.val = some (p w) := by
  classical
  let center : Neighborhood G t a := ⟨a, by simp⟩
  let A : Alphabet Symbol d t := fun i =>
    if h : ∃ w, c a w = i then p (Classical.choose h) else p center
  refine ⟨A, fun w => ?_⟩
  rw [(opinions G c a A w.val).2 w.property]
  have h : ∃ v, c a v = c a w := ⟨w, rfl⟩
  simp only [A, dite_eq_left h]
  exact congrArg (fun v => some (p v)) ((c a).injective (Classical.choose_spec h))

private lemma killedRun_none {V Symbol : Type*} {d t : ℕ}
    (G : ConstraintGraph V d Symbol) (a : V) (l : List (Fin d × Fin t)) :
    killedRun G a l = none ↔ ∀ e ∈ l, e.2.val ≠ 0 := by
  induction l generalizing a with
  | nil => simp [killedRun]
  | cons e l ih =>
    rcases e with ⟨j, s⟩
    by_cases hs : s.val = 0
    · simp [killedRun, hs]
    · simp only [killedRun, hs, ↓reduceIte, List.forall_mem_cons]
      rw [← ih (G.graph.rot (a, j)).1]
      cases killedRun G (G.graph.rot (a, j)).1 l <;> simp [hs]

private lemma outgoing_count {V : Type*} [Fintype V] (d t : ℕ) (a : V) :
    outgoingCount d t a = (d * t) ^ (5 * t) := by
  classical
  have h : (Finset.univ.filter (fun e : PowerEdge V d t => e.1 = a)) =
      Finset.univ.map (⟨fun τ : WalkLabel d t => (a, τ),
        fun _ _ h => congrArg Prod.snd h⟩ : WalkLabel d t ↪ PowerEdge V d t) := by
    ext ⟨b, τ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    change b = a ↔ ∃ σ : WalkLabel d t, (a, σ) = (b, τ)
    simp [Prod.mk.injEq, eq_comm]
  simp [outgoingCount, h, WalkLabel]

private lemma run_first {V Symbol : Type*} {d t N : ℕ}
    (G : ConstraintGraph V d Symbol) (τ : Fin N → Fin d × Fin t) (v : ℕ → V)
    (hv : ∀ i : Fin N, v (i.val + 1) = (G.graph.rot (v i.val, (τ i).1)).1)
    (k : Fin N) (hk : (τ k).2.val = 0)
    (hpre : ∀ i : Fin N, i.val < k.val → (τ i).2.val ≠ 0) :
    killedRun G (v 0) (List.ofFn τ) =
      some (v (k.val + 1), List.ofFn (fun i : Fin (k.val + 1) =>
        (v i.val, (τ (i.castLE (by omega))).1))) := by
  induction N generalizing v with
  | zero => exact k.elim0
  | succ N ih =>
    revert hk hpre
    refine Fin.cases ?_ (fun k => ?_) k
    · intro hk hpre
      rw [List.ofFn_succ]
      simp only [killedRun, hk, ↓reduceIte]
      have hv0 : v 1 = (G.graph.rot (v 0, (τ 0).1)).1 := hv 0
      rw [← hv0]
      simp [List.ofFn_succ]
      rfl
    · intro hk hpre
      have hzero : (τ 0).2.val ≠ 0 := hpre 0 (by simp)
      have hv' (i : Fin N) : v (i.val + 1 + 1) =
          (G.graph.rot (v (i.val + 1), (τ i.succ).1)).1 := hv i.succ
      have hpre' (i : Fin N) (hi : i.val < k.val) : (τ i.succ).2.val ≠ 0 :=
        hpre i.succ (by simpa using hi)
      have hr := ih (fun i => τ i.succ) (fun n => v (n + 1)) hv' k hk hpre'
      rw [List.ofFn_succ]
      have hv0 : (G.graph.rot (v 0, (τ 0).1)).1 = v (0 + 1) := (hv 0).symm
      simp only [killedRun, hzero, ↓reduceIte, hv0, hr]
      apply congrArg some
      apply Prod.ext
      · rfl
      · conv_rhs => rw [List.ofFn_succ]
        rfl

private lemma walk_recurrence {V Symbol : Type*} {d t : ℕ}
    (G : ConstraintGraph V d Symbol) (a : V) (τ : WalkLabel d t)
    (i : Fin (5 * t)) : walkVertex G a τ (i.val + 1) =
      (G.graph.rot (walkVertex G a τ i.val, (τ i).1)).1 := by
  simp [walkVertex, i.isLt]

private lemma walk_properties {V Symbol : Type*} {d t : ℕ}
    (G : ConstraintGraph V d Symbol) (c : Coordinates G t) (a : V) (τ : WalkLabel d t) :
    walkVertex G a τ 0 = a ∧
    (∀ i : Fin (5 * t), walkVertex G a τ (i.val + 1) =
      (G.graph.rot (walkVertex G a τ i.val, (τ i).1)).1) ∧
    (killedRun G a (List.ofFn τ) = none ↔
      ∀ i : Fin (5 * t), (τ i).2.val ≠ 0) ∧
    ((∀ i : Fin (5 * t), (τ i).2.val ≠ 0) →
      powerHead G (a, τ) = a ∧
        ∀ A B : Alphabet Symbol d t, powerConstraint G c (a, τ) A B) ∧
    (∀ k : Fin (5 * t), FirstKill τ k →
      powerHead G (a, τ) = walkVertex G a τ (k.val + 1) ∧
      ∀ A B : Alphabet Symbol d t,
        powerConstraint G c (a, τ) A B ↔
          ∀ i : Fin (5 * t), i.val ≤ k.val →
            localTest G (opinion G c a A)
              (opinion G c (walkVertex G a τ (k.val + 1)) B)
              (walkVertex G a τ i.val, (τ i).1)) := by
  have hn : killedRun G a (List.ofFn τ) = none ↔
      ∀ i : Fin (5 * t), (τ i).2.val ≠ 0 := by
    rw [killedRun_none]
    simp [List.mem_ofFn]
  refine ⟨rfl, walk_recurrence G a τ, hn, ?_, ?_⟩
  · intro h
    simp [powerHead, powerConstraint, hn.mpr h]
  · intro k hk
    have hr := run_first G τ (walkVertex G a τ) (walk_recurrence G a τ) k hk.1 hk.2
    change killedRun G a (List.ofFn τ) = _ at hr
    refine ⟨by simp [powerHead, hr], fun A B => ?_⟩
    simp only [powerConstraint, hr, List.mem_ofFn]
    constructor
    · intro h i hi
      exact h _ ⟨⟨i.val, by omega⟩, rfl⟩
    · intro h f hf
      obtain ⟨i, rfl⟩ := hf
      exact h (i.castLE (by omega)) (by simp; omega)

private lemma uniform_pi {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I]
    (P : I → X → Prop) :
    uniformProb (fun f : I → X => ∀ i, P i (f i)) =
      ∏ i, uniformProb (P i) := by
  classical
  have h : @Finset.filter (I → X) (fun f => ∀ i, P i (f i))
      (fun f => Classical.propDecidable _) Finset.univ =
      Fintype.piFinset (fun i => Finset.univ.filter (P i)) := by
    ext f
    simp
  unfold uniformProb
  rw [h]
  simp [Finset.prod_div_distrib]

private lemma uniform_prod {X Y : Type*} [Fintype X] [Fintype Y]
    (P : X → Prop) (Q : Y → Prop) :
    uniformProb (fun e : X × Y => P e.1 ∧ Q e.2) = uniformProb P * uniformProb Q := by
  classical
  have h : @Finset.filter (X × Y) (fun e => P e.1 ∧ Q e.2)
      (fun e => Classical.propDecidable _) Finset.univ =
      (Finset.univ.filter P) ×ˢ (Finset.univ.filter Q) := by
    ext e
    simp
  unfold uniformProb
  rw [h]
  simp only [Finset.card_product, Nat.cast_mul, Fintype.card_prod]
  exact (div_mul_div_comm (α := ℚ) _ _ _ _).symm

private lemma uniform_true {X : Type*} [Fintype X] (h : Fintype.card X ≠ 0) :
    uniformProb (fun _ : X => True) = 1 := by
  classical
  simp [uniformProb, h]

private lemma uniform_eq {X : Type*} [Fintype X] (x : X) :
    uniformProb (fun y : X => y = x) = (Fintype.card X : ℚ)⁻¹ := by
  classical
  have h : Finset.univ.filter (fun y : X => y = x) = {x} := by
    ext y
    simp
  unfold uniformProb
  rw [h]
  simp

private lemma uniform_not {X : Type*} [Fintype X] (P : X → Prop)
    (h : Fintype.card X ≠ 0) : uniformProb (fun x => ¬ P x) = 1 - uniformProb P := by
  classical
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  have hc' : ((Finset.univ.filter P).card : ℚ) +
      ((Finset.univ.filter (fun x => ¬ P x)).card : ℚ) = Fintype.card X := by
    exact_mod_cast hc
  have hfilter : @Finset.filter X (fun x => ¬ P x)
      (fun x => Classical.propDecidable _) Finset.univ =
      Finset.univ.filter (fun x => ¬ P x) := by
    ext x
    simp
  unfold uniformProb
  rw [hfilter]
  have hn : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast h
  apply (eq_sub_iff_add_eq).mpr
  rw [← add_div, add_comm, hc', div_self hn]

private lemma uniform_zero (t : ℕ) (ht : 0 < t) :
    uniformProb (fun s : Fin t => s.val = 0) = (t : ℚ)⁻¹ := by
  have h : (fun s : Fin t => s.val = 0) = (fun s => s = ⟨0, ht⟩) := by
    funext s
    simp [Fin.ext_iff]
  rw [h, uniform_eq, Fintype.card_fin]

private lemma uniform_nonzero (t : ℕ) (ht : 0 < t) :
    uniformProb (fun s : Fin t => s.val ≠ 0) = 1 - (t : ℚ)⁻¹ := by
  rw [uniform_not (fun s : Fin t => s.val = 0) (by simp; omega), uniform_zero t ht]

private lemma joint_law (d t : ℕ) (hd : 0 < d) (ht : 0 < t)
    (J S : Finset (Fin (5 * t))) (η : WalkLabel d t) :
    uniformProb (fun τ : WalkLabel d t =>
      (∀ i ∈ J, (τ i).1 = (η i).1) ∧ (∀ i ∈ S, (τ i).2 = (η i).2)) =
      (d : ℚ)⁻¹ ^ J.card * (t : ℚ)⁻¹ ^ S.card := by
  classical
  have hp : (fun τ : WalkLabel d t =>
      (∀ i ∈ J, (τ i).1 = (η i).1) ∧ (∀ i ∈ S, (τ i).2 = (η i).2)) =
      (fun τ => ∀ i, (i ∈ J → (τ i).1 = (η i).1) ∧
        (i ∈ S → (τ i).2 = (η i).2)) := by
    funext τ
    exact propext ⟨fun h i => ⟨h.1 i, h.2 i⟩,
      fun h => ⟨fun i hi => (h i).1 hi, fun i hi => (h i).2 hi⟩⟩
  rw [hp, uniform_pi (fun i (e : Fin d × Fin t) =>
    (i ∈ J → e.1 = (η i).1) ∧ (i ∈ S → e.2 = (η i).2))]
  have he (i : Fin (5 * t)) :
      uniformProb (fun e : Fin d × Fin t =>
        (i ∈ J → e.1 = (η i).1) ∧ (i ∈ S → e.2 = (η i).2)) =
      (if i ∈ J then (d : ℚ)⁻¹ else 1) * (if i ∈ S then (t : ℚ)⁻¹ else 1) := by
    rw [uniform_prod (fun j : Fin d => i ∈ J → j = (η i).1)
      (fun s : Fin t => i ∈ S → s = (η i).2)]
    by_cases hJ : i ∈ J <;> by_cases hS : i ∈ S <;>
      simp [hJ, hS, uniform_eq, uniform_true (by simp; omega : Fintype.card (Fin d) ≠ 0),
        uniform_true (by simp; omega : Fintype.card (Fin t) ≠ 0)]
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  simp

private lemma marginal_laws (d t : ℕ) (hd : 0 < d) (ht : 0 < t)
    (i : Fin (5 * t)) :
    (∀ j : Fin d, uniformProb (fun τ : WalkLabel d t => (τ i).1 = j) = (d : ℚ)⁻¹) ∧
    uniformProb (fun τ : WalkLabel d t => (τ i).2.val = 0) = (t : ℚ)⁻¹ := by
  classical
  constructor
  · intro j
    simpa using joint_law d t hd ht {i} ∅ (fun _ => (j, ⟨0, ht⟩))
  · have h := joint_law d t hd ht ∅ {i} (fun _ => (⟨0, hd⟩, ⟨0, ht⟩))
    have hp : (fun τ : WalkLabel d t =>
        (∀ j ∈ (∅ : Finset (Fin (5 * t))), (τ j).1 = (⟨0, hd⟩ : Fin d)) ∧
          (∀ j ∈ ({i} : Finset (Fin (5 * t))), (τ j).2 = (⟨0, ht⟩ : Fin t))) =
        (fun τ => (τ i).2.val = 0) := by
      funext τ
      apply propext
      constructor
      · intro h
        exact congrArg Fin.val (h.2 i (by simp))
      · intro h
        refine ⟨by simp, fun j hj => ?_⟩
        have he : j = i := by simpa using hj
        subst j
        exact Fin.ext h
    rw [hp] at h
    simpa using h

private lemma survival_law (d t : ℕ) (hd : 0 < d) (ht : 0 < t) :
    uniformProb (fun τ : WalkLabel d t => ∀ i, (τ i).2.val ≠ 0) =
      (1 - (t : ℚ)⁻¹) ^ (5 * t) := by
  have he : uniformProb (fun e : Fin d × Fin t => e.2.val ≠ 0) =
      1 - (t : ℚ)⁻¹ := by
    have h := uniform_prod (fun _ : Fin d => True) (fun s : Fin t => s.val ≠ 0)
    simpa [uniform_true (by simp; omega : Fintype.card (Fin d) ≠ 0),
      uniform_nonzero t ht] using h
  rw [uniform_pi (fun _ (e : Fin d × Fin t) => e.2.val ≠ 0)]
  simp [he]

private lemma first_law (d t : ℕ) (hd : 0 < d) (ht : 0 < t) (k : Fin (5 * t)) :
    uniformProb (fun τ : WalkLabel d t => FirstKill τ k) =
      (1 - (t : ℚ)⁻¹) ^ k.val * (t : ℚ)⁻¹ := by
  classical
  have hp : (fun τ : WalkLabel d t => FirstKill τ k) =
      (fun τ => ∀ i, (i = k → (τ i).2.val = 0) ∧
        (i.val < k.val → (τ i).2.val ≠ 0)) := by
    funext τ
    exact propext ⟨fun h i => ⟨fun hi => hi ▸ h.1, h.2 i⟩,
      fun h => ⟨(h k).1 rfl, fun i hi => (h i).2 hi⟩⟩
  rw [hp, uniform_pi (fun i (e : Fin d × Fin t) =>
    (i = k → e.2.val = 0) ∧ (i.val < k.val → e.2.val ≠ 0))]
  have he (i : Fin (5 * t)) : uniformProb (fun e : Fin d × Fin t =>
      (i = k → e.2.val = 0) ∧ (i.val < k.val → e.2.val ≠ 0)) =
      if i = k then (t : ℚ)⁻¹ else if i.val < k.val then 1 - (t : ℚ)⁻¹ else 1 := by
    have hf (Q : Fin t → Prop) : uniformProb (fun e : Fin d × Fin t => Q e.2) =
        uniformProb Q := by
      simpa [uniform_true (by simp; omega : Fintype.card (Fin d) ≠ 0)] using
        uniform_prod (fun _ : Fin d => True) Q
    rw [hf (fun s : Fin t => (i = k → s.val = 0) ∧ (i.val < k.val → s.val ≠ 0))]
    by_cases hi : i = k
    · subst i
      simp [uniform_zero t ht]
    · by_cases hl : i.val < k.val
      · simp [hi, hl, uniform_nonzero t ht]
      · simp [hi, hl, uniform_true (by simp; omega : Fintype.card (Fin t) ≠ 0)]
  simp_rw [he]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  have hcard : (Finset.univ.filter (fun i : Fin (5 * t) => i.val < k.val)).card = k.val := by
    have hset : Finset.univ.filter (fun i : Fin (5 * t) => i.val < k.val) = Finset.Iio k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
    rw [hset]
    simp
  have hprod : (∏ i ∈ Finset.univ.erase k,
      if i.val < k.val then 1 - (t : ℚ)⁻¹ else 1) =
      (1 - (t : ℚ)⁻¹) ^ k.val := by
    rw [← Finset.prod_filter]
    have hset : (Finset.univ.erase k).filter (fun i : Fin (5 * t) => i.val < k.val) =
        Finset.univ.filter (fun i : Fin (5 * t) => i.val < k.val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · exact fun h => h.2
      · intro hi
        exact ⟨by intro h; subst i; omega, hi⟩
    rw [hset, Finset.prod_const, hcard]
  have hrest : (∏ i ∈ Finset.univ.erase k,
      if i = k then (t : ℚ)⁻¹ else if i.val < k.val then 1 - (t : ℚ)⁻¹ else 1) =
      (1 - (t : ℚ)⁻¹) ^ k.val := by
    calc
      _ = ∏ i ∈ Finset.univ.erase k,
          if i.val < k.val then 1 - (t : ℚ)⁻¹ else 1 := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [ite_eq_right (Finset.mem_erase.mp hi).1]
      _ = _ := hprod
  rw [hrest]
  simp

/-- **Properties of the killed-walk power of a constraint graph.** Let `G` be a constraint graph
on a finite vertex set with `d` ports per vertex, and let `t ≥ 1`. There are coordinates `c`
that inject each radius-`t` neighbourhood into `Fin ((d + 1) ^ t)` such that:
* the opinion of an alphabet symbol `A` at `a` about `w` is `some (A (c a w))` when `w` lies within
  distance `t` of `a`, and `none` otherwise, and every assignment to a neighbourhood is the opinion
  of some symbol;
* powered edges `(a, τ)`, with `τ` a string of `5t` pairs of a port and a value in `Fin t`, are
  equal exactly when their starts and strings are;
* the walk from `a` follows the ports of `τ`; the killed run is `none` exactly when no value of `τ`
  is `0`, and then the powered edge is an always-accepting loop at `a`; if step `k` is the first
  with value `0`, the powered edge ends at the walk's vertex after `k + 1` steps, and its constraint
  holds exactly when the local test passes at every traversed port up to step `k`, between the
  opinions of the two endpoints;
* every vertex has `(dt)^(5t)` outgoing powered edges, and there are `|V| (dt)^(5t)` in all;
* when `d > 0`, under a uniformly random string the ports and values of any sets `J` and `S` of
  steps take given values with probability `d^(-|J|) t^(-|S|)`, each port is uniform and each value
  is `0` with probability `1/t`, the first `0` is at step `k` with probability
  `(1 - 1/t)^k / t`, and no value is `0` with probability `(1 - 1/t)^(5t)`.

Source: J. Radhakrishnan and M. Sudan, "On Dinur's Proof of the PCP Theorem", Bulletin of the AMS
44(1), 2007. They give the construction with its opinions, test and edge counts (Section 5.6 and
Definition 5.13), the walk's steps, each along a uniformly chosen port and stopping with
probability `1/t` (Section 5.6), and the upper bound `(1 - 1/t)^(5t)` on the probability that
the walk survives `5t` steps (Section 5.8). The product formula over `J` and `S`, the law of the
first `0` and the exact survival probability follow from the uniform string by counting. They
take a finite alphabet and a self-loop as its own reverse edge, while here the alphabet is any
type and a loop may pair two ports. See also J. Radhakrishnan, "Gap Amplification in PCPs Using
Lazy Random Walks", ICALP 2006, LNCS 4051, and I. Dinur, "The PCP Theorem by Gap Amplification",
Journal of the ACM 54(3), 2007. -/
public theorem killed_walk_power_wanted
    {V Symbol : Type*} [Fintype V] (d t : ℕ) (G : ConstraintGraph V d Symbol) (ht : 1 ≤ t) :
    ∃ c : Coordinates G t,
      (∀ (a : V) (A : Alphabet Symbol d t) (w : V),
        (opinion G c a A w = none ↔ ¬ (distanceGraph G).edist a w ≤ (t : ℕ∞)) ∧
        (∀ h : (distanceGraph G).edist a w ≤ (t : ℕ∞),
          opinion G c a A w = some (A (c a ⟨w, h⟩)))) ∧
      (∀ (a : V) (p : Neighborhood G t a → Symbol),
        ∃ A : Alphabet Symbol d t, ∀ w : Neighborhood G t a,
          opinion G c a A w.val = some (p w)) ∧
      (∀ (a b : V) (τ σ : WalkLabel d t),
        ((a, τ) : PowerEdge V d t) = (b, σ) ↔ a = b ∧ τ = σ) ∧
      (∀ (a : V) (τ : WalkLabel d t),
        walkVertex G a τ 0 = a ∧
        (∀ i : Fin (5 * t), walkVertex G a τ (i.val + 1) =
          (G.graph.rot (walkVertex G a τ i.val, (τ i).1)).1) ∧
        (killedRun G a (List.ofFn τ) = none ↔
          ∀ i : Fin (5 * t), (τ i).2.val ≠ 0) ∧
        ((∀ i : Fin (5 * t), (τ i).2.val ≠ 0) →
          powerHead G (a, τ) = a ∧
            ∀ A B : Alphabet Symbol d t, powerConstraint G c (a, τ) A B) ∧
        (∀ k : Fin (5 * t), FirstKill τ k →
          powerHead G (a, τ) = walkVertex G a τ (k.val + 1) ∧
          ∀ A B : Alphabet Symbol d t,
            powerConstraint G c (a, τ) A B ↔
              ∀ i : Fin (5 * t), i.val ≤ k.val →
                localTest G (opinion G c a A)
                  (opinion G c (walkVertex G a τ (k.val + 1)) B)
                  (walkVertex G a τ i.val, (τ i).1))) ∧
      (∀ a : V, outgoingCount d t a = (d * t) ^ (5 * t)) ∧
      Fintype.card (PowerEdge V d t) = Fintype.card V * (d * t) ^ (5 * t) ∧
      (0 < d →
        (∀ (J S : Finset (Fin (5 * t))) (η : WalkLabel d t),
          uniformProb (fun τ : WalkLabel d t =>
            (∀ i ∈ J, (τ i).1 = (η i).1) ∧ (∀ i ∈ S, (τ i).2 = (η i).2)) =
              (d : ℚ)⁻¹ ^ J.card * (t : ℚ)⁻¹ ^ S.card) ∧
        (∀ i : Fin (5 * t),
          (∀ j : Fin d, uniformProb (fun τ : WalkLabel d t => (τ i).1 = j) =
            (d : ℚ)⁻¹) ∧
          uniformProb (fun τ : WalkLabel d t => (τ i).2.val = 0) = (t : ℚ)⁻¹) ∧
        (∀ k : Fin (5 * t), uniformProb (fun τ : WalkLabel d t => FirstKill τ k) =
          (1 - (t : ℚ)⁻¹) ^ k.val * (t : ℚ)⁻¹) ∧
        uniformProb (fun τ : WalkLabel d t =>
          ∀ i : Fin (5 * t), (τ i).2.val ≠ 0) = (1 - (t : ℚ)⁻¹) ^ (5 * t))
    := by
  classical
  let c : Coordinates G t := Classical.choice (coordinates_exist G t)
  refine ⟨c, opinions G c, realize G c, ?_, walk_properties G c,
    outgoing_count d t, ?_, fun hd => ?_⟩
  · intro a b τ σ
    simp
  · simp [PowerEdge, WalkLabel]
  · exact ⟨joint_law d t hd (by omega), marginal_laws d t hd (by omega),
      first_law d t hd (by omega), survival_law d t hd (by omega)⟩

end KilledWalkPowerWanted
