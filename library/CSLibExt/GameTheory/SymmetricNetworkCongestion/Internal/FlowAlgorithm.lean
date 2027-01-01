/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.GameTheory.SymmetricNetworkCongestion.Internal.CheapestWalk
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum-cost flow by cheapest augmentation

The algorithm keeps the load of every arc, that is, the number of units on it. `augment` sends one
more unit along a cheapest walk in the residual arcs: every arc below its capacity can be used
forwards, and every loaded arc backwards, at the negative of the cost of its last unit. `peel` takes
one unit off a path of loaded arcs without repeated vertices. `compute` augments once per player,
starting from the zero flow, and then peels off one path per player.

The integer costs are multiplied by a scale larger than twice the number of arcs, and every residual
arc costs one more than that. The extra ones make all reduced costs positive, so that cheapest walks
repeat no vertex, and they never outweigh a difference between two costs.

`Network.IsMinCost x i` states that the loads `x` form a flow of value `i` with a residual
potential. Augmenting preserves it, with `i + 1` for `i`.

This module is internal to `CSLibExt.GameTheory.SymmetricNetworkCongestion`. Its declarations are
public only because modules cannot share private ones.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SymmetricNetworkCongestion.Internal

open MathlibExt.Combinatorics.Graph.ArcNetwork Finset

/-! ### The algorithm -/

-- An arc while the algorithm runs: its index, tail and head, the costs of its first, second, …
-- unit, and its load.
abbrev ArcState := ℕ × ℕ × ℕ × List ℕ × ℕ

-- Residual arcs, tagged by the index of the arc and by `true` if they run forwards.
def residualArcs (S : List ArcState) : List Arc := S.flatMap fun r =>
  (((r.2.2.2.1.drop r.2.2.2.2).take 1).map fun c => (r.2.1, r.2.2.1, (c + 1, 0), (r.1, true))) ++
    if 0 < r.2.2.2.2 then
      ((r.2.2.2.1.drop (r.2.2.2.2 - 1)).take 1).map fun c =>
        (r.2.2.1, r.2.1, (1, c), (r.1, false))
    else []

-- The loaded arcs at unit cost, tagged as arcs that lose a unit.
def loadedArcs (S : List ArcState) : List Arc := S.flatMap fun r =>
  if 0 < r.2.2.2.2 then [(r.2.1, r.2.2.1, (1, 0), (r.1, false))] else []

def uses (W : List Arc) (e : ℕ) (forwards : Bool) : Bool := decide ((e, forwards) ∈ W.map arcTag)

-- The load of arc `e` after a unit is sent along `W`, if it was `n` before.
def newLoad (W : List Arc) (e n : ℕ) : ℕ :=
  n + (if uses W e true then 1 else 0) - (if uses W e false then 1 else 0)

def reroute (W : List Arc) (S : List ArcState) : List ArcState :=
  S.map fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, newLoad W r.1 r.2.2.2.2)

def augment (s t : ℕ) (S : List ArcState) : List ArcState :=
  reroute (cheapestWalk (residualArcs S) s t) S

def peel (s t : ℕ) (q : List ArcState × List (List ℕ)) : List ArcState × List (List ℕ) :=
  (reroute (cheapestWalk (loadedArcs q.1) s t) q.1,
    q.2 ++ [(cheapestWalk (loadedArcs q.1) s t).map fun a => (arcTag a).1])

-- One path per player; only the length of the list `K` of players matters.
def playerPaths (s t : ℕ) (K : List Bool) (S : List ArcState) : List (List ℕ) :=
  (K.foldl (fun q _ => peel s t q) (K.foldl (fun S _ => augment s t S) S, [])).2

-- An input arc: its tail, its head, and a table of numerators and denominators.
abbrev RawArc := ℕ × ℕ × List (ℕ × ℕ)

def commonDenominator (A : List RawArc) : ℕ :=
  ((A.flatMap fun a => a.2.2).map fun c => c.2).foldl (fun d n => d * n) 1

def initialStates (A : List RawArc) : List ArcState := A.zipIdx.map fun p =>
  (p.2, p.1.1, p.1.2.1,
    p.1.2.2.map fun c => c.1 * (commonDenominator A / c.2) * (2 * A.length + 1), 0)

-- For each of `m` arcs, a one for each path through it and then a zero for each other path.
def flowValues (m : ℕ) (Ps : List (List ℕ)) : List ℕ := (List.range m).flatMap fun e =>
  ((Ps.filter fun P => decide (e ∈ P)).map fun _ => 1) ++
    (Ps.filter fun P => !decide (e ∈ P)).map fun _ => 0

def compute (s t : ℕ) (K : List Bool) (A : List RawArc) : List ℕ × List (List ℕ) :=
  (flowValues A.length (playerPaths s t K (initialStates A)), playerPaths s t K (initialStates A))

/-! ### Walks under maps, and potentials from cheapest walks -/

section General

variable {V E V' E' : Type*} {tail head : E → V} {tail' head' : E' → V'}

theorem walk_map (φ : E' → E) (ψ : V' → V) {v : V'} : ∀ {l : List E'} {u : V'},
    (∀ e ∈ l, tail (φ e) = ψ (tail' e)) → (∀ e ∈ l, head (φ e) = ψ (head' e)) →
    IsArcWalk tail' head' u v l → IsArcWalk tail head (ψ u) (ψ v) (l.map φ)
  | [], _, _, _, h => by rw [h.1 rfl]; exact walk_nil
  | a :: l, u, ht, hh, h => by
    obtain ⟨hu, hl⟩ := walk_cons_pair h
    refine walk_cons_mk (by rw [ht a List.mem_cons_self, hu]) ?_
    rw [hh a List.mem_cons_self]
    exact walk_map φ ψ (fun e he => ht e (List.mem_cons_of_mem _ he))
      (fun e he => hh e (List.mem_cons_of_mem _ he)) hl

theorem walk_of_map (φ : E' → E) {v : V} : ∀ {l : List E'} {u : V},
    IsArcWalk tail head u v (l.map φ) → IsArcWalk (tail ∘ φ) (head ∘ φ) u v l
  | [], _, h => by rw [h.1 rfl]; exact walk_nil
  | a :: l, u, h => by
    obtain ⟨hu, hl⟩ := walk_cons_pair h
    exact walk_cons_mk hu (walk_of_map φ hl)

-- The distance from `s`, capped at the length of a shortest walk `W` from `s` to `t`, is a
-- potential for the arc lengths `ρ`, and the arcs of `W` are tight for it.
theorem exists_tight_potential {A : List E} {ρ : E → ℤ} (hρ : ∀ a ∈ A, 0 ≤ ρ a) {s t : V}
    {W : List E} (hW : W ⊆ A) (hw : IsArcWalk tail head s t W)
    (hmin : ∀ l ⊆ A, IsArcWalk tail head s t l → (W.map ρ).sum ≤ (l.map ρ).sum) :
    ∃ g : V → ℤ, (∀ a ∈ A, g (head a) ≤ g (tail a) + ρ a) ∧
      ∀ a ∈ W, g (head a) = g (tail a) + ρ a := by
  classical
  have hΔ : 0 ≤ (W.map ρ).sum := List.sum_nonneg fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact hρ a (hW ha)
  let P (v : V) (n : ℕ) : Prop := (n : ℤ) = (W.map ρ).sum ∨
    ∃ l ⊆ A, IsArcWalk tail head s v l ∧ (l.map ρ).sum = n
  have hex : ∀ v, ∃ n, P v n := fun v => ⟨(W.map ρ).sum.toNat, Or.inl (Int.toNat_of_nonneg hΔ)⟩
  let g (v : V) : ℕ := Nat.find (hex v)
  have hcap : ∀ v, (g v : ℤ) ≤ (W.map ρ).sum := fun v => by
    have : g v ≤ (W.map ρ).sum.toNat := Nat.find_min' (hex v) (Or.inl (Int.toNat_of_nonneg hΔ))
    omega
  have hs : g s = 0 := (Nat.find_eq_zero (hex s)).2
    (Or.inr ⟨[], List.nil_subset _, walk_nil, rfl⟩)
  have ht : (g t : ℤ) = (W.map ρ).sum := by
    rcases Nat.find_spec (hex t) with h | ⟨l, hl, hwl, h⟩
    · exact h
    · exact le_antisymm (hcap t) (h ▸ hmin l hl hwl)
  have hstep : ∀ a ∈ A, (g (head a) : ℤ) ≤ g (tail a) + ρ a := fun a ha => by
    have h₀ := hρ a ha
    rcases Nat.find_spec (hex (tail a)) with h | ⟨l, hl, hwl, h⟩
    · have := hcap (head a)
      change (g (tail a) : ℤ) = _ at h
      omega
    · have : g (head a) ≤ g (tail a) + (ρ a).toNat := by
        refine Nat.find_min' (hex (head a)) (Or.inr ⟨l ++ [a], ?_, walk_snoc hwl rfl, ?_⟩)
        · exact List.append_subset.2 ⟨hl, List.cons_subset.2 ⟨ha, List.nil_subset _⟩⟩
        · change (l.map ρ).sum = (g (tail a) : ℤ) at h
          rw [List.map_append, List.sum_append, h]
          simp [Int.toNat_of_nonneg h₀]
      omega
  refine ⟨fun v => g v, hstep, fun a ha => ?_⟩
  -- The slacks along `W` are nonnegative and add up to zero.
  have h₁ := sum_map_reducedCost ρ (fun v => (g v : ℤ)) hw
  have h₂ := List.single_le_sum (l := W.map fun a => ρ a + (g (tail a) : ℤ) - g (head a))
    (fun x hx => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      have := hstep b (hW hb)
      omega) _ (List.mem_map.2 ⟨a, ha, rfl⟩)
  have h₃ := hstep a (hW ha)
  simp only [hs, ht] at h₁
  push_cast at h₁
  change (g (head a) : ℤ) = g (tail a) + ρ a
  omega

end General

/-! ### Networks with integer costs -/

-- Arcs are the numbers below `arcs`. `cost e j` is the cost of raising the load of `e` from `j`
-- to `j + 1`, for `j < players`.
structure Network where
  arcs : ℕ
  players : ℕ
  scale : ℕ
  source : ℕ
  sink : ℕ
  tail : ℕ → ℕ
  head : ℕ → ℕ
  cost : ℕ → ℕ → ℕ

namespace Network

variable (N : Network)

structure IsValid : Prop where
  mono : ∀ e < N.arcs, ∀ i j, i ≤ j → j < N.players → N.cost e i ≤ N.cost e j
  lt_scale : 2 * N.arcs < N.scale
  exists_walk : ∃ p : List ℕ, (∀ e ∈ p, e < N.arcs) ∧
    IsArcWalk N.tail N.head N.source N.sink p

-- The states of the arcs with loads `x`.
def states (x : ℕ → ℕ) : List ArcState := (List.range N.arcs).map fun e =>
  (e, N.tail e, N.head e, (List.range N.players).map fun j => N.cost e j * N.scale, x e)

def forwardArc (e j : ℕ) : Arc := (N.tail e, N.head e, (N.cost e j * N.scale + 1, 0), (e, true))
def backwardArc (e j : ℕ) : Arc := (N.head e, N.tail e, (1, N.cost e j * N.scale), (e, false))
def loadedArc (e : ℕ) : Arc := (N.tail e, N.head e, (1, 0), (e, false))

-- The loads `x` form a flow of value `i` from the source to the sink: conservation is tested
-- against every potential at once.
def HasValue (x : ℕ → ℕ) (i : ℕ) : Prop := ∀ π : ℕ → ℤ,
  ∑ e ∈ range N.arcs, (x e : ℤ) * (π (N.head e) - π (N.tail e)) = i * (π N.sink - π N.source)

-- A flow of value `i` with a residual potential.
structure IsMinCost (x : ℕ → ℕ) (i : ℕ) : Prop where
  le : ∀ e < N.arcs, x e ≤ i
  hasValue : N.HasValue x i
  exists_potential : ∃ π : ℕ → ℤ, ∀ e < N.arcs,
    (x e < N.players → π (N.head e) ≤ π (N.tail e) + N.cost e (x e)) ∧
    (0 < x e → π (N.tail e) + N.cost e (x e - 1) ≤ π (N.head e))

def IsPath (P : List ℕ) : Prop := (∀ e ∈ P, e < N.arcs) ∧
  IsArcWalk N.tail N.head N.source N.sink P ∧ (N.source :: P.map N.head).Nodup

variable {N} {x : ℕ → ℕ}

theorem reroute_states (W : List Arc) (x : ℕ → ℕ) :
    reroute W (N.states x) = N.states fun e => newLoad W e (x e) := by
  simp [reroute, states, Function.comp_def]

theorem take_one_costs (e j : ℕ) :
    (((List.range N.players).map fun j => N.cost e j * N.scale).drop j).take 1 =
      if j < N.players then [N.cost e j * N.scale] else [] := by
  split_ifs with h
  · rw [List.drop_eq_getElem_cons (by simpa using h)]
    simp
  · rw [List.drop_eq_nil_of_le (by simpa using h)]
    rfl

theorem mem_residualArcs (hx : ∀ e < N.arcs, x e ≤ N.players) {a : Arc} :
    a ∈ residualArcs (N.states x) ↔ ∃ e < N.arcs,
      (x e < N.players ∧ a = N.forwardArc e (x e)) ∨
        (0 < x e ∧ a = N.backwardArc e (x e - 1)) := by
  simp only [residualArcs, states, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_append,
    exists_exists_and_eq_and, take_one_costs]
  refine exists_congr fun e => and_congr_right fun he => or_congr ?_ ?_
  · split_ifs with h <;> simp [h, forwardArc, eq_comm]
  · have := hx e he
    split_ifs with h h' <;> first | omega | simp [h, backwardArc]

-- With the loads fixed, a residual arc is determined by its tag.
theorem residualArcs_ext (hx : ∀ e < N.arcs, x e ≤ N.players) {a b : Arc}
    (ha : a ∈ residualArcs (N.states x)) (hb : b ∈ residualArcs (N.states x))
    (h : arcTag a = arcTag b) : a = b := by
  obtain ⟨e, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := (mem_residualArcs hx).1 ha <;>
    obtain ⟨e', -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := (mem_residualArcs hx).1 hb <;>
    simp only [forwardArc, backwardArc, arcTag, Prod.mk.injEq, and_true, and_false,
      reduceCtorEq] at h <;> rw [h]

theorem mem_loadedArcs {a : Arc} :
    a ∈ loadedArcs (N.states x) ↔ ∃ e < N.arcs, 0 < x e ∧ a = N.loadedArc e := by
  simp only [loadedArcs, states, List.mem_flatMap, List.mem_map, List.mem_range,
    exists_exists_and_eq_and]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  split_ifs with h <;> simp [h, loadedArc]

theorem length_residualArcs_le (S : List ArcState) : (residualArcs S).length ≤ 2 * S.length := by
  induction S with
  | nil => simp [residualArcs]
  | cons r S ih =>
    rw [residualArcs, List.flatMap_cons, List.length_append, List.length_append, List.length_map,
      List.length_cons]
    have h₁ := List.length_take_le 1 (r.2.2.2.1.drop r.2.2.2.2)
    have h₂ := List.length_take_le 1 (r.2.2.2.1.drop (r.2.2.2.2 - 1))
    rw [residualArcs] at ih
    split_ifs
    · rw [List.length_map]; omega
    · rw [List.length_nil]; omega

theorem uses_iff {W : List Arc} {e : ℕ} {b : Bool} :
    uses W e b = true ↔ ∃ a ∈ W, arcTag a = (e, b) := by
  simp [uses]

theorem nodup_arcTag {s : ℕ} {W : List Arc} (hs : (s :: W.map arcHead).Nodup)
    (h : ∀ a ∈ W, ∀ b ∈ W, arcTag a = arcTag b → a = b) : (W.map arcTag).Nodup :=
  List.Nodup.map_on h (List.Nodup.of_map arcHead (List.nodup_cons.1 hs).2)

-- A sum over the tags of a walk, collected arc by arc of the network.
theorem sum_map_arcTag (F : ℕ × Bool → ℤ) {m : ℕ} {W : List Arc} (hW : (W.map arcTag).Nodup)
    (hm : ∀ a ∈ W, (arcTag a).1 < m) : (W.map fun a => F (arcTag a)).sum =
      ∑ e ∈ range m, ((if uses W e true then F (e, true) else 0) +
        if uses W e false then F (e, false) else 0) := by
  have hsub : (W.map arcTag).toFinset ⊆ range m ×ˢ (univ : Finset Bool) := fun i hi => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
    simpa using hm a ha
  have h : (W.map fun a => F (arcTag a)) = (W.map arcTag).map F := by simp [Function.comp_def]
  rw [h, ← List.sum_toFinset F hW, ← inter_eq_right.2 hsub, ← sum_ite_mem, sum_product]
  refine sum_congr rfl fun e _ => ?_
  simp only [Fintype.sum_bool, uses, List.mem_toFinset, decide_eq_true_eq]

/-! ### Augmenting -/

-- One augmentation raises the value of a minimum-cost flow by one.
theorem augment_states (hN : N.IsValid) {i : ℕ} (hi : i < N.players) (h : N.IsMinCost x i) :
    ∃ y, augment N.source N.sink (N.states x) = N.states y ∧ N.IsMinCost y (i + 1) := by
  obtain ⟨hle, hval, π, hπ⟩ := h
  refine ⟨_, reroute_states _ x, ?_⟩
  have hlt : ∀ e < N.arcs, x e < N.players := fun e he => (hle e he).trans_lt hi
  have hlenA := length_residualArcs_le (N.states x)
  have hmemA := fun a => mem_residualArcs (a := a) fun e he => (hlt e he).le
  have hextA := fun a b => residualArcs_ext (a := a) (b := b) fun e he => (hlt e he).le
  generalize residualArcs (N.states x) = A at hlenA hmemA hextA ⊢
  -- The cost of a residual arc before scaling, read off its tag.
  let c (a : Arc) : ℤ := if (arcTag a).2 then (N.cost (arcTag a).1 (x (arcTag a).1) : ℤ) else
    -(N.cost (arcTag a).1 (x (arcTag a).1 - 1) : ℤ)
  have hcost : ∀ a ∈ A, arcCost a = N.scale * c a + 1 := fun a ha => by
    obtain ⟨e, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := (hmemA a).1 ha <;>
      simp only [c, arcCost, costVal, forwardArc, backwardArc, arcTag, Bool.false_eq_true,
        ↓reduceIte] <;> push_cast <;> ring
  have hred : ∀ a ∈ A, 0 ≤ c a + π (arcTail a) - π (arcHead a) := fun a ha => by
    obtain ⟨e, he, ⟨hx, rfl⟩ | ⟨hx, rfl⟩⟩ := (hmemA a).1 ha
    · have := (hπ e he).1 hx
      simp only [c, forwardArc, arcTag, arcTail, arcHead, ↓reduceIte]
      omega
    · have := (hπ e he).2 hx
      simp only [c, backwardArc, arcTag, arcTail, arcHead, Bool.false_eq_true, ↓reduceIte]
      omega
  -- A cheapest walk exists, because every arc of the network can still be used forwards.
  obtain ⟨p, hp, hpw⟩ := hN.exists_walk
  have hw₀ : IsArcWalk arcTail arcHead N.source N.sink (p.map fun e => N.forwardArc e (x e)) :=
    walk_map _ id (fun _ _ => rfl) (fun _ _ => rfl) hpw
  obtain ⟨hWA, hW, hWs, hmin⟩ := cheapestWalk_spec_of_scaled (M := N.scale) (by
      have := hN.lt_scale
      rw [states, List.length_map, List.length_range] at hlenA
      omega) hcost hred (fun a ha => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      exact (hmemA _).2 ⟨e, hp e he, Or.inl ⟨hlt e (hp e he), rfl⟩⟩) hw₀
  generalize cheapestWalk A N.source N.sink = W at hWA hW hWs hmin ⊢
  -- The new potential adds the capped distance from the source; the arcs of `W` are tight for it.
  obtain ⟨g, hg, hgW⟩ := exists_tight_potential hred hWA hW hmin
  have hforward : ∀ e, uses W e true = true →
      π (N.head e) + g (N.head e) = π (N.tail e) + g (N.tail e) + N.cost e (x e) := by
    intro e he
    obtain ⟨a, ha, hae⟩ := uses_iff.1 he
    have h₁ := hgW a ha
    obtain ⟨e', -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := (hmemA a).1 (hWA ha)
    · obtain rfl : e' = e := congrArg Prod.fst hae
      simp only [c, forwardArc, arcTag, arcTail, arcHead, ↓reduceIte] at h₁
      omega
    · exact absurd (congrArg Prod.snd hae) Bool.false_ne_true
  have hbackward : ∀ e, uses W e false = true → 0 < x e ∧
      π (N.tail e) + g (N.tail e) + N.cost e (x e - 1) = π (N.head e) + g (N.head e) := by
    intro e he
    obtain ⟨a, ha, hae⟩ := uses_iff.1 he
    have h₁ := hgW a ha
    obtain ⟨e', -, ⟨-, rfl⟩ | ⟨hx, rfl⟩⟩ := (hmemA a).1 (hWA ha)
    · exact absurd (congrArg Prod.snd hae).symm Bool.false_ne_true
    · obtain rfl : e' = e := congrArg Prod.fst hae
      simp only [c, backwardArc, arcTag, arcTail, arcHead, Bool.false_eq_true, ↓reduceIte] at h₁
      exact ⟨hx, by omega⟩
  refine ⟨fun e he => ?_, fun π' => ?_, fun v => π v + g v, fun e he => ?_⟩
  · have := hle e he
    simp only [newLoad]
    split_ifs <;> omega
  · have h₁ : (W.map fun a => π' (arcHead a) - π' (arcTail a)) = W.map fun a =>
        (if (arcTag a).2 then 1 else -1) * (π' (N.head (arcTag a).1) - π' (N.tail (arcTag a).1)) :=
      List.map_congr_left fun a ha => by
        obtain ⟨e, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := (hmemA a).1 (hWA ha) <;>
          simp [forwardArc, backwardArc, arcTag, arcTail, arcHead]
    have h₂ := sum_map_sub_walk π' hW
    rw [h₁, sum_map_arcTag (fun i => (if i.2 then 1 else -1) *
      (π' (N.head i.1) - π' (N.tail i.1))) (nodup_arcTag hWs fun a ha b hb =>
        hextA a b (hWA ha) (hWA hb)) (m := N.arcs) fun a ha => by
        obtain ⟨e, he, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := (hmemA a).1 (hWA ha) <;> exact he] at h₂
    push_cast
    rw [add_mul, one_mul, ← hval π', ← h₂, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    have h₃ := hbackward e
    simp only [newLoad, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
    split_ifs with h₄ h₅ h₅
    · rw [Nat.add_sub_cancel]; ring
    · push_cast; ring
    · rw [Nat.add_zero, Nat.cast_sub (h₃ h₅).1]; push_cast; ring
    · simp
  · have h₁ : π (N.head e) + g (N.head e) ≤ π (N.tail e) + g (N.tail e) + N.cost e (x e) := by
      have := hg _ ((hmemA _).2 ⟨e, he, Or.inl ⟨hlt e he, rfl⟩⟩)
      simp only [c, forwardArc, arcTag, arcTail, arcHead, ↓reduceIte] at this
      omega
    have h₂ : 0 < x e →
        π (N.tail e) + g (N.tail e) + N.cost e (x e - 1) ≤ π (N.head e) + g (N.head e) := by
      intro hx
      have := hg _ ((hmemA _).2 ⟨e, he, Or.inr ⟨hx, rfl⟩⟩)
      simp only [c, backwardArc, arcTag, arcTail, arcHead, Bool.false_eq_true, ↓reduceIte] at this
      omega
    have h₃ := hforward e
    have h₄ := hbackward e
    have hx := hlt e he
    cases h₅ : uses W e true <;> cases h₆ : uses W e false <;>
      simp only [newLoad, h₅, h₆, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero,
        Nat.add_sub_cancel]
    · exact ⟨fun _ => h₁, h₂⟩
    · obtain ⟨h₇, h₈⟩ := h₄ h₆
      refine ⟨fun _ => by omega, fun h₉ => ?_⟩
      have := hN.mono e he (x e - 1 - 1) (x e - 1) (by omega) (by omega)
      omega
    · refine ⟨fun h₇ => ?_, fun _ => (h₃ h₅).ge⟩
      have := hN.mono e he (x e) (x e + 1) (by omega) h₇
      have := h₃ h₅
      omega
    · exact ⟨fun _ => h₁, h₂⟩

theorem isMinCost_zero : N.IsMinCost (fun _ => 0) 0 :=
  ⟨fun _ _ => le_rfl, fun π => by simp, fun _ => 0, fun e _ =>
    ⟨fun _ => by simp, fun h => absurd h (lt_irrefl 0)⟩⟩

theorem iterate_augment (hN : N.IsValid) : ∀ (K : List Bool) (x : ℕ → ℕ) (i : ℕ),
    N.IsMinCost x i → i + K.length ≤ N.players →
      ∃ y, K.foldl (fun S _ => augment N.source N.sink S) (N.states x) = N.states y ∧
        N.IsMinCost y (i + K.length)
  | [], x, i, h, _ => ⟨x, rfl, h⟩
  | _ :: K, x, i, h, hi => by
    rw [List.length_cons] at hi ⊢
    obtain ⟨y, h₁, h₂⟩ := augment_states hN (by omega) h
    obtain ⟨z, h₃, h₄⟩ := iterate_augment hN K y (i + 1) h₂ (by omega)
    exact ⟨z, by rw [List.foldl_cons, h₁, h₃], by rwa [Nat.add_right_comm] at h₄⟩

/-! ### Peeling -/

-- A flow of positive value has a walk of loaded arcs from the source to the sink.
theorem exists_walk_loadedArcs {i : ℕ} (hval : N.HasValue x i) (hi : 0 < i) :
    ∃ l ⊆ loadedArcs (N.states x), IsArcWalk arcTail arcHead N.source N.sink l := by
  classical
  by_contra hcon
  -- Otherwise test conservation against the set of vertices reached from the source.
  let R (v : ℕ) : Prop := ∃ l ⊆ loadedArcs (N.states x), IsArcWalk arcTail arcHead N.source v l
  have hs : R N.source := ⟨[], List.nil_subset _, walk_nil⟩
  have ht : ¬R N.sink := hcon
  have h₁ := hval fun v => if R v then 1 else 0
  have h₂ : 0 ≤ ∑ e ∈ range N.arcs, (x e : ℤ) * ((if R (N.head e) then 1 else 0) -
      (if R (N.tail e) then 1 else 0)) := by
    refine sum_nonneg fun e he => ?_
    rcases Nat.eq_zero_or_pos (x e) with h₀ | h₀
    · simp [h₀]
    · have hstep : R (N.tail e) → R (N.head e) := fun ⟨l, hl, hw⟩ =>
        ⟨l ++ [N.loadedArc e], List.append_subset.2 ⟨hl, List.cons_subset.2
          ⟨mem_loadedArcs.2 ⟨e, mem_range.1 he, h₀, rfl⟩, List.nil_subset _⟩⟩, walk_snoc hw rfl⟩
      refine mul_nonneg (Int.natCast_nonneg _) ?_
      by_cases h : R (N.tail e)
      · simp [h, hstep h]
      · split_ifs <;> simp
  simp only [hs, ht, ↓reduceIte] at h₁
  omega

theorem peel_states {i : ℕ} (hval : N.HasValue x (i + 1)) (Ps : List (List ℕ)) :
    ∃ y P, peel N.source N.sink (N.states x, Ps) = (N.states y, Ps ++ [P]) ∧ N.IsPath P ∧
      N.HasValue y i ∧ ∀ e < N.arcs, y e + (if e ∈ P then 1 else 0) = x e := by
  obtain ⟨l, hl, hwl⟩ := exists_walk_loadedArcs hval (Nat.succ_pos i)
  obtain ⟨hWA, hW, hWs, -⟩ := cheapestWalk_spec (fun _ => 0) (fun a ha => by
    obtain ⟨e, -, -, rfl⟩ := mem_loadedArcs.1 ha
    simp [loadedArc, arcCost, costVal]) hl hwl
  have hpeel : peel N.source N.sink (N.states x, Ps) =
      (N.states fun e => newLoad (cheapestWalk (loadedArcs (N.states x)) N.source N.sink) e (x e),
        Ps ++ [(cheapestWalk (loadedArcs (N.states x)) N.source N.sink).map
          fun a => (arcTag a).1]) := by
    rw [peel, reroute_states]
  generalize cheapestWalk (loadedArcs (N.states x)) N.source N.sink = W at hWA hW hWs hpeel
  have hmem : ∀ a ∈ W, ∃ e < N.arcs, 0 < x e ∧ a = N.loadedArc e :=
    fun a ha => mem_loadedArcs.1 (hWA ha)
  have hforward : ∀ e, uses W e true = false := fun e => by
    rw [← Bool.not_eq_true, uses_iff]
    rintro ⟨a, ha, hae⟩
    obtain ⟨e', -, -, rfl⟩ := hmem a ha
    exact absurd (congrArg Prod.snd hae) Bool.false_ne_true
  have huses : ∀ e, uses W e false = true ↔ e ∈ W.map fun a => (arcTag a).1 := fun e => by
    rw [uses_iff, List.mem_map]
    refine exists_congr fun a => and_congr_right fun ha => ?_
    obtain ⟨e', -, -, rfl⟩ := hmem a ha
    simp [loadedArc, arcTag]
  have hpos : ∀ e, uses W e false = true → 0 < x e := fun e he => by
    obtain ⟨a, ha, hae⟩ := uses_iff.1 he
    obtain ⟨e', -, hx, rfl⟩ := hmem a ha
    obtain rfl : e' = e := congrArg Prod.fst hae
    exact hx
  refine ⟨_, _, hpeel, ⟨fun e he => ?_, ?_, ?_⟩, fun π => ?_, fun e _ => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    obtain ⟨e', he', -, rfl⟩ := hmem a ha
    exact he'
  · refine walk_map (fun a => (arcTag a).1) id (fun a ha => ?_) (fun a ha => ?_) hW <;>
      obtain ⟨e', -, -, rfl⟩ := hmem a ha <;> rfl
  · have : (W.map fun a => (arcTag a).1).map N.head = W.map arcHead := by
      rw [List.map_map]
      refine List.map_congr_left fun a ha => ?_
      obtain ⟨e', -, -, rfl⟩ := hmem a ha
      rfl
    rwa [this]
  · -- The path carries one unit, so the value drops by one.
    have h₁ : (W.map fun a => π (arcHead a) - π (arcTail a)) =
        W.map fun a => π (N.head (arcTag a).1) - π (N.tail (arcTag a).1) :=
      List.map_congr_left fun a ha => by
        obtain ⟨e', -, -, rfl⟩ := hmem a ha
        rfl
    have h₂ := sum_map_sub_walk π hW
    rw [h₁, sum_map_arcTag (fun i => π (N.head i.1) - π (N.tail i.1))
      (nodup_arcTag hWs fun a ha b hb hab => by
        obtain ⟨e₁, -, -, rfl⟩ := hmem a ha
        obtain ⟨e₂, -, -, rfl⟩ := hmem b hb
        exact congrArg N.loadedArc (congrArg Prod.fst hab)) (m := N.arcs) fun a ha => by
        obtain ⟨e', he', -, rfl⟩ := hmem a ha
        exact he'] at h₂
    have h₃ := hval π
    push_cast at h₃
    rw [add_mul, one_mul] at h₃
    rw [← sub_eq_iff_eq_add.2 h₃, ← h₂, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    have h₄ := hpos e
    simp only [newLoad, hforward, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
    split_ifs with h₅
    · rw [Nat.cast_sub (h₄ h₅)]; push_cast; ring
    · simp
  · have h₄ := hpos e
    simp only [newLoad, hforward, Bool.false_eq_true, ↓reduceIte, add_zero, ← huses e]
    split_ifs with h₅
    · have := h₄ h₅; omega
    · omega

theorem iterate_peel : ∀ (K : List Bool) (x : ℕ → ℕ) (Ps : List (List ℕ)),
    N.HasValue x K.length → ∃ y Qs,
      K.foldl (fun q _ => peel N.source N.sink q) (N.states x, Ps) = (N.states y, Ps ++ Qs) ∧
      Qs.length = K.length ∧ (∀ P ∈ Qs, N.IsPath P) ∧
      ∀ e < N.arcs, y e + Qs.countP (fun P => decide (e ∈ P)) = x e
  | [], x, Ps, _ => ⟨x, [], by simp, rfl, by simp, fun _ _ => rfl⟩
  | _ :: K, x, Ps, hval => by
    obtain ⟨y, P, h₁, h₂, h₃, h₄⟩ := peel_states hval Ps
    obtain ⟨z, Qs, h₅, h₆, h₇, h₈⟩ := iterate_peel K y (Ps ++ [P]) h₃
    refine ⟨z, P :: Qs, by rw [List.foldl_cons, h₁, h₅, List.append_assoc]; rfl, by simp [h₆],
      List.forall_mem_cons.2 ⟨h₂, h₇⟩, fun e he => ?_⟩
    have := h₄ e he
    have := h₈ e he
    simp only [List.countP_cons, decide_eq_true_eq]
    omega

-- The computed paths load each arc no more than some minimum-cost flow does.
theorem playerPaths_spec (hN : N.IsValid) {K : List Bool} (hK : K.length = N.players) :
    (playerPaths N.source N.sink K (N.states fun _ => 0)).length = N.players ∧
    (∀ P ∈ playerPaths N.source N.sink K (N.states fun _ => 0), N.IsPath P) ∧
    ∃ x, N.IsMinCost x N.players ∧ ∀ e < N.arcs,
      (playerPaths N.source N.sink K (N.states fun _ => 0)).countP (fun P => decide (e ∈ P)) ≤
        x e := by
  obtain ⟨x, h₁, h₂⟩ := iterate_augment hN K _ 0 isMinCost_zero (by omega)
  rw [Nat.zero_add, hK] at h₂
  obtain ⟨y, Qs, h₃, h₄, h₅, h₆⟩ := iterate_peel K x [] (hK ▸ h₂.hasValue)
  have h₇ : playerPaths N.source N.sink K (N.states fun _ => 0) = Qs := by
    rw [playerPaths, h₁, h₃]
    rfl
  rw [h₇]
  exact ⟨h₄.trans hK, h₅, x, h₂, fun e he => by have := h₆ e he; omega⟩

end Network

/-! ### Reading the input and writing the flow -/

def networkOf (s t k : ℕ) (A : List RawArc) : Network where
  arcs := A.length
  players := k
  scale := 2 * A.length + 1
  source := s
  sink := t
  tail e := (A.getD e (0, 0, [])).1
  head e := (A.getD e (0, 0, [])).2.1
  cost e j := ((A.getD e (0, 0, [])).2.2.getD j (0, 1)).1 *
    (commonDenominator A / ((A.getD e (0, 0, [])).2.2.getD j (0, 1)).2)

theorem commonDenominator_eq_prod (A : List RawArc) :
    commonDenominator A = ((A.flatMap fun a => a.2.2).map fun c => c.2).prod :=
  List.prod_eq_foldl.symm

theorem dvd_commonDenominator {A : List RawArc} {a : RawArc} (ha : a ∈ A) {c : ℕ × ℕ}
    (hc : c ∈ a.2.2) : c.2 ∣ commonDenominator A := by
  rw [commonDenominator_eq_prod]
  exact List.dvd_prod (List.mem_map.2 ⟨c, List.mem_flatMap.2 ⟨a, ha, hc⟩, rfl⟩)

theorem commonDenominator_pos {A : List RawArc} (h : ∀ a ∈ A, ∀ c ∈ a.2.2, 0 < c.2) :
    0 < commonDenominator A := by
  rw [commonDenominator_eq_prod]
  refine List.prod_pos fun n hn => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hn
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
  exact h a ha c hc

theorem initialStates_eq (s t k : ℕ) {A : List RawArc} (h : ∀ a ∈ A, a.2.2.length = k) :
    initialStates A = (networkOf s t k A).states fun _ => 0 := by
  refine List.ext_getElem (by simp [initialStates, Network.states, networkOf]) fun e h₁ h₂ => ?_
  have he : e < A.length := by simpa [initialStates] using h₁
  have hk := h _ (List.getElem_mem he)
  simp only [initialStates, Network.states, networkOf, List.getElem_map, List.getElem_zipIdx,
    List.getElem_range, List.getD_eq_getElem _ _ he, Nat.zero_add]
  congr 4
  refine List.ext_getElem (by simpa using hk) fun j h₃ h₄ => ?_
  have hj : j < A[e].2.2.length := by simpa using h₃
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hj]

theorem flowValues_eq {m k : ℕ} {Ps : List (List ℕ)} (h : Ps.length = k) :
    flowValues m Ps = (List.ofFn fun e : Fin m => List.ofFn fun j : Fin k =>
      if j.val < Ps.countP (fun P => decide (e.val ∈ P)) then 1 else 0).flatten := by
  have h₁ : ∀ e : ℕ, ((Ps.filter fun P => decide (e ∈ P)).map fun _ => 1) ++
      ((Ps.filter fun P => !decide (e ∈ P)).map fun _ => 0) = List.ofFn fun j : Fin k =>
        if j.val < Ps.countP (fun P => decide (e ∈ P)) then 1 else 0 := by
    intro e
    have h₂ := Ps.length_eq_countP_add_countP fun P => decide (e ∈ P)
    have h₃ : Ps.countP (fun P => !decide (e ∈ P)) =
        Ps.countP fun P => decide ¬decide (e ∈ P) = true := by simp
    rw [List.map_const', List.map_const', ← List.countP_eq_length_filter,
      ← List.countP_eq_length_filter, h₃]
    refine List.ext_getElem (by simp; omega) fun j _ _ => ?_
    rw [List.getElem_append]
    simp only [List.length_replicate, List.getElem_replicate, List.getElem_ofFn]
    split_ifs <;> rfl
  rw [flowValues, List.ofFn_eq_map, List.flatten_eq_flatMap, List.flatMap_map]
  simp only [h₁, id_eq]
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

end MathlibExt.GameTheory.SymmetricNetworkCongestion.Internal
