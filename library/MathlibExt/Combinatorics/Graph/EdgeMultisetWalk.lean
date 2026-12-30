/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Logic.Relation
public import MathlibExt.Combinatorics.Graph.ArcNetworkWalk
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge multisets realizable as a single s-t walk or trail

Directed graphs are finite sets of ordered pairs `(u, v)` (edges from `u` to `v`) on a finite
node type. Walks reuse the arc walks of `MathlibExt.Combinatorics.Graph.ArcNetworkWalk`, with the
pairs themselves as arcs: `ArcNetwork.IsArcWalk Prod.fst Prod.snd s t l`. A finite multiset `W` of
edges is realizable as an `s`-`t` walk when some nonempty such walk `l` from `s` to `t` traverses
each edge `(u, v)` exactly `W.count (u, v)` times.

- `isWalkRealizable_iff`: for `s ≠ t`, `W` is realizable as an `s`-`t` walk if and only if the
  balance condition (B) holds (excess `0` off `{s, t}`, `1` at `t`, `-1` at `s`) and every node
  of `W` is reachable from `s` using only edges of `W`.
- `isTrailRealizable_iff`: for `s ≠ t` and a finite set `W` with no edge leaving `t`, `W` is
  realizable as an `s`-`t` trail if and only if (B) holds and every strongly connected component
  `C ≠ {t}` of the graph of `W` has an edge of `W` leaving `C`.
- `isReachILP_feasible_iff`: for a multiset `W` of edges of a finite edge set `E` in which no
  edge ends at `s`, the reachability constraints with node labels `d` and in-edge selectors `y`
  are feasible for the traversal counts of `W` if and only if `W` is empty or satisfies (B) and
  the reachability condition.
- `FlowNetwork.decompositionILP_walk_iff` and `FlowNetwork.decompositionILP_trail_iff`: the
  integer program made of `k` copies of these constraints, positive weights and the flow
  equations `∑ᵢ wᵢ xᵢ(u, v) = f(u, v)` is feasible exactly when the flow network has a flow
  decomposition into at most `k` `s`-`t` walks (respectively trails).

The flow-network setting follows Definitions 1–4 of the source; the standing weak-connectivity
assumption of its Section 2.1 is not imposed. The integer programs here keep their products of
decision variables, `y (u, v) * (d v - d u)` in the reachability constraints and `wᵢ * xᵢ(u, v)`
in the flow equations, so they are nonlinear integer programs; the linearizations of these
products are not formalized.

Source: F. H. C. Dias, L. Williams, B. Mumey and A. I. Tomescu, "Minimum flow decomposition in
graphs with cycles using integer linear programming", arXiv:2209.00042 (2022), Section 2
(Definitions 1–4) and Section 3 (Lemmas 1–3), <https://doi.org/10.48550/arXiv.2209.00042>.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MathlibExt.Combinatorics.Graph.EdgeMultisetWalk

open Finset
open ArcNetwork (IsArcWalk)

variable {V : Type*}

/-! ## Walks, excess, reachability -/

/-- **Excess of an edge multiset at a node.** For a finite multiset `W` of ordered pairs and a
node `v`, `excess W v` is the number of elements of `W` with second coordinate `v` minus the
number of elements with first coordinate `v`, computed in `ℤ` (in-multiplicity minus
out-multiplicity). A loop `(v, v)` counts once on each side.

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Lemmas 1–2, condition 1. -/
def excess [DecidableEq V] (W : Multiset (V × V)) (v : V) : ℤ :=
  (W.countP (fun e => e.2 = v) : ℤ) - W.countP (fun e => e.1 = v)

/-- **Balance condition (B).** `IsSTBalanced W s t` says `excess W v = 0` for every node `v` with
`v ≠ s` and `v ≠ t`, `excess W t = 1` and `excess W s = -1`.

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Lemmas 1–2, condition 1. -/
def IsSTBalanced [DecidableEq V] (W : Multiset (V × V)) (s t : V) : Prop :=
  (∀ v, v ≠ s → v ≠ t → excess W v = 0) ∧ excess W t = 1 ∧ excess W s = -1

/-- **Reachability using the edges of a multiset.** `ReachableIn W u v` holds when there are
nodes `u = x₀, x₁, …, xₙ = v` with `n ≥ 0` and `(xᵢ, xᵢ₊₁) ∈ W` for every `i < n`.

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Lemma 2, condition 2. -/
def ReachableIn (W : Multiset (V × V)) : V → V → Prop :=
  Relation.ReflTransGen fun x y => (x, y) ∈ W

/-- **Node of an edge multiset.** `IsNodeOf W v` says that `v` is an end of some element of `W`:
there is `e ∈ W` with `e.1 = v` or `e.2 = v`.

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Lemma 2, condition 2. -/
def IsNodeOf (W : Multiset (V × V)) (v : V) : Prop :=
  ∃ e ∈ W, e.1 = v ∨ e.2 = v

/-- **Reachability condition.** `AllReachableFrom W s` says `ReachableIn W s v` for every node
`v` with `IsNodeOf W v`.

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Lemma 2, condition 2. -/
def AllReachableFrom (W : Multiset (V × V)) (s : V) : Prop :=
  ∀ v, IsNodeOf W v → ReachableIn W s v

/-- **Mutual-reachability class.** `scc W v` is the set of nodes `u` with `ReachableIn W v u`
and `ReachableIn W u v`.

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Section 2.1 and Lemma 1. -/
def scc (W : Multiset (V × V)) (v : V) : Set V :=
  {u | ReachableIn W v u ∧ ReachableIn W u v}

/-- **Exit condition.** `HasExitEdges W t` says: for every node `v` with `IsNodeOf W v` and
`scc W v ≠ {t}`, some `e ∈ W` has `e.1 ∈ scc W v` and `e.2 ∉ scc W v`.

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Lemma 1, condition 2. -/
def HasExitEdges (W : Multiset (V × V)) (t : V) : Prop :=
  ∀ v, IsNodeOf W v → scc W v ≠ {t} → ∃ e ∈ W, e.1 ∈ scc W v ∧ e.2 ∉ scc W v

/-- **Realizable as one walk.** `IsWalkRealizable s t W` says that some list `l` of ordered pairs
satisfies `ArcNetwork.IsArcWalk Prod.fst Prod.snd s t l` (an arc walk from `s` to `t` whose arcs
are the pairs themselves, with tail `e.1` and head `e.2`), `l ≠ []` and
`(l : Multiset (V × V)) = W`, so `l` traverses each `(u, v)` exactly `W.count (u, v)` times.

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Lemma 2. -/
def IsWalkRealizable (s t : V) (W : Multiset (V × V)) : Prop :=
  ∃ l : List (V × V), IsArcWalk Prod.fst Prod.snd s t l ∧ l ≠ [] ∧
    (l : Multiset (V × V)) = W

/-- **Realizable as one trail.** For a finite set `W` of ordered pairs,
`IsTrailRealizable s t W` is `IsWalkRealizable s t W.val`: some nonempty edge-list walk from `s`
to `t` lists every element of `W` exactly once and no other pair.

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Lemma 1. -/
def IsTrailRealizable (s t : V) (W : Finset (V × V)) : Prop :=
  IsWalkRealizable s t W.val

/-! ### Elementary facts -/

private theorem excess_cons [DecidableEq V] (a : V × V) (W : Multiset (V × V)) (v : V) :
    excess (a ::ₘ W) v =
      excess W v + (if a.2 = v then 1 else 0) - (if a.1 = v then 1 else 0) := by
  simp only [excess, Multiset.countP_cons]
  split_ifs <;> push_cast <;> ring

private theorem excess_add [DecidableEq V] (A B : Multiset (V × V)) (v : V) :
    excess (A + B) v = excess A v + excess B v := by
  simp only [excess, Multiset.countP_add]
  push_cast
  ring

private theorem sum_excess [DecidableEq V] (S : Finset V) (W : Multiset (V × V)) :
    ∑ v ∈ S, excess W v =
      (W.countP (fun e => e.2 ∈ S) : ℤ) - W.countP (fun e => e.1 ∈ S) := by
  induction W using Multiset.induction_on with
  | empty => simp [excess]
  | cons a W ih =>
    simp only [excess_cons, Finset.sum_sub_distrib, Finset.sum_add_distrib, ih,
      Finset.sum_ite_eq, Multiset.countP_cons]
    split_ifs <;> push_cast <;> ring

/-- On a node type `V` with decidable equality, suppose the excess of `W` is the indicator
of `t` minus that of `s`, no edge of `W` leaves the finite set `S`, and `t ∈ S` implies `s ∈ S`.
Then `s` and `t` lie on the same side of the cut and no walk in `W` enters `S` from outside. -/
private theorem cut_balance [dec : DecidableEq V] {W : Multiset (V × V)} {s t : V} (S : Finset V)
    (hb : ∀ v, excess W v = (if t = v then 1 else 0) - (if s = v then 1 else 0))
    (closed : ∀ e ∈ W, e.1 ∈ S → e.2 ∈ S) (hts : t ∈ S → s ∈ S) :
    (s ∈ S ↔ t ∈ S) ∧ ∀ ⦃x y⦄, ReachableIn W x y → y ∈ S → x ∈ S := by
  have hle : W.filter (fun e => e.1 ∈ S) ≤ W.filter (fun e => e.2 ∈ S) :=
    Multiset.le_filter.2 ⟨Multiset.filter_le _ _, fun e he =>
      closed e (Multiset.mem_filter.1 he).1 (Multiset.mem_filter.1 he).2⟩
  have hsum := sum_excess S W
  rw [Finset.sum_congr rfl (fun v _ => hb v), Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq, Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter] at hsum
  have hmem : s ∈ S ↔ t ∈ S := by
    refine ⟨fun hs => ?_, hts⟩
    by_contra ht
    have := Multiset.card_le_card hle
    simp only [hs, ht, ↓reduceIte] at hsum
    omega
  simp only [hmem, sub_self] at hsum
  have heq := Multiset.eq_of_le_of_card_le hle (by omega)
  have noEnter := (Multiset.le_filter.1 heq.ge).2
  refine ⟨hmem, ?_⟩
  intro x y h
  induction h with
  | refl => exact id
  | tail _ hbc ih => exact fun hc => ih (noEnter _ (Multiset.mem_filter.2 ⟨hbc, hc⟩))

private theorem bal_of [DecidableEq V] {W : Multiset (V × V)} {s t : V} (hst : s ≠ t)
    (hb : IsSTBalanced W s t) (v : V) :
    excess W v = (if t = v then 1 else 0) - (if s = v then 1 else 0) := by
  obtain ⟨h0, ht, hs⟩ := hb
  by_cases hvt : t = v
  · subst hvt
    simp [ht, hst]
  · by_cases hvs : s = v
    · subst hvs
      simp [hs, hvt]
    · simp [hvt, hvs, h0 v (Ne.symm hvs) (Ne.symm hvt)]

private theorem ne_of_balanced [DecidableEq V] {W : Multiset (V × V)} {s t : V}
    (hb : IsSTBalanced W s t) : s ≠ t := by
  rintro rfl
  have := hb.2.1.symm.trans hb.2.2
  norm_num at this

/-- For nodes in `V` with decidable equality, if `l` is an arc walk of ordered pairs from `u`
to `w`, its excess is the indicator of `w` minus that of `u`, and every incident node is
reachable from `u` using the edges of `l`. -/
private theorem excess_and_reach_of_walk [dec : DecidableEq V] {u w : V} {l : List (V × V)}
    (h : IsArcWalk Prod.fst Prod.snd u w l) :
    (∀ v, excess (l : Multiset (V × V)) v = (if w = v then 1 else 0) - (if u = v then 1 else 0)) ∧
      AllReachableFrom (l : Multiset (V × V)) u := by
  induction l generalizing u with
  | nil =>
    refine ⟨fun v => by simp [excess, h.1 rfl], ?_⟩
    rintro x ⟨e, he, -⟩
    simp at he
  | cons a l ih =>
    obtain ⟨rfl, htail⟩ := ArcNetwork.walk_cons_pair h
    obtain ⟨hb, hr⟩ := ih htail
    rw [← Multiset.cons_coe]
    refine ⟨fun v => ?_, ?_⟩
    · rw [excess_cons, hb]
      ring
    · rintro x ⟨e, he, hx⟩
      have hstep := Multiset.mem_cons_self a (l : Multiset (V × V))
      rcases Multiset.mem_cons.1 he with rfl | he'
      · rcases hx with rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single hstep
      · exact Relation.ReflTransGen.head hstep (Relation.ReflTransGen.mono
          (fun _ _ h => Multiset.mem_cons_of_mem h) _ _ (hr x ⟨e, he', hx⟩))

/-! ### Sufficiency: splicing walks -/

/-- On a finite node type `V` with decidable equality, if the excess of `W` is the indicator of
`t` minus that of `s` and all incident nodes are reachable from `s` in `W`, some arc walk from
`s` to `t` has edge multiset `W`. The walk may be empty. -/
private theorem exists_walk_aux [fin : Finite V] [dec : DecidableEq V] (W : Multiset (V × V)) :
    ∀ s t : V, (∀ v, excess W v = (if t = v then 1 else 0) - (if s = v then 1 else 0)) →
      AllReachableFrom W s →
      ∃ l, IsArcWalk Prod.fst Prod.snd s t l ∧ (l : Multiset (V × V)) = W := by
  classical
  have : Fintype V := Fintype.ofFinite V
  induction W using Multiset.strongInductionOn with
  | _ W ih =>
    intro s t hb hr
    by_cases hW : W = 0
    · subst hW
      have h := hb t
      have hst : s = t := by
        by_contra hne
        simp [excess, hne] at h
      subst hst
      exact ⟨[], ArcNetwork.walk_nil, rfl⟩
    obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hW
    obtain ⟨v, hsv⟩ : ∃ v, (s, v) ∈ W := by
      rcases Relation.ReflTransGen.cases_head (hr e.1 ⟨e, he, Or.inl rfl⟩) with h | ⟨c, hc, -⟩
      · exact ⟨e.2, by rw [h]; exact he⟩
      · exact ⟨c, hc⟩
    obtain ⟨W', rfl⟩ : ∃ W', (s, v) ::ₘ W' = W := ⟨_, Multiset.cons_erase hsv⟩
    have hlt := Multiset.lt_cons_self W' (s, v)
    have hb' : ∀ x, excess W' x = (if t = x then 1 else 0) - (if v = x then 1 else 0) := by
      intro x
      have h1 := hb x
      rw [excess_cons] at h1
      linarith
    set R : Finset V := Finset.univ.filter (fun x => ReachableIn W' v x) with hR
    have memR : ∀ x, x ∈ R ↔ ReachableIn W' v x := by intro x; simp [hR]
    have hvR : v ∈ R := (memR v).2 Relation.ReflTransGen.refl
    have closed : ∀ e ∈ W', e.1 ∈ R → e.2 ∈ R := fun e he h1 =>
      (memR _).2 (Relation.ReflTransGen.tail ((memR _).1 h1) he)
    obtain ⟨hmem, back⟩ := cut_balance R hb' closed (fun _ => hvR)
    have htR := hmem.mp hvR
    have noEnter : ∀ e ∈ W', e.2 ∈ R → e.1 ∈ R :=
      fun e he => back (Relation.ReflTransGen.single he)
    set A := W'.filter (fun e => e.1 ∈ R) with hA
    set B := W'.filter (fun e => ¬ e.1 ∈ R) with hB
    have hAB : A + B = W' := Multiset.filter_add_not _ W'
    have hbA : ∀ x, excess A x = (if t = x then 1 else 0) - (if v = x then 1 else 0) := by
      intro x
      simp only [excess, hA, Multiset.countP_filter]
      by_cases hx : x ∈ R
      · have c1 : W'.countP (fun e => e.2 = x ∧ e.1 ∈ R) = W'.countP (fun e => e.2 = x) :=
          Multiset.countP_congr rfl fun e he =>
            propext ⟨fun h => h.1, fun h => ⟨h, noEnter e he (by rw [h]; exact hx)⟩⟩
        have c2 : W'.countP (fun e => e.1 = x ∧ e.1 ∈ R) = W'.countP (fun e => e.1 = x) :=
          Multiset.countP_congr rfl fun e _ =>
            propext ⟨fun h => h.1, fun h => ⟨h, by rw [h]; exact hx⟩⟩
        rw [c1, c2]
        exact hb' x
      · have c1 : W'.countP (fun e => e.2 = x ∧ e.1 ∈ R) = 0 :=
          Multiset.countP_eq_zero.2 fun e he h => hx (h.1 ▸ closed e he h.2)
        have c2 : W'.countP (fun e => e.1 = x ∧ e.1 ∈ R) = 0 :=
          Multiset.countP_eq_zero.2 fun e _ h => hx (h.1 ▸ h.2)
        have htx : t ≠ x := fun h => hx (h ▸ htR)
        have hvx : v ≠ x := fun h => hx (h ▸ hvR)
        rw [c1, c2]
        simp [htx, hvx]
    have hbB : ∀ x, excess B x = (if s = x then 1 else 0) - (if s = x then 1 else 0) := by
      intro x
      have h1 := excess_add A B x
      rw [hAB, hb' x, hbA x] at h1
      rw [sub_self]
      linarith
    have reachA : ∀ x, ReachableIn W' v x → ReachableIn A v x := by
      intro x hx
      induction hx with
      | refl => exact Relation.ReflTransGen.refl
      | tail hyz hzw ih =>
        exact Relation.ReflTransGen.tail ih (Multiset.mem_filter.2 ⟨hzw, (memR _).2 hyz⟩)
    have allA : AllReachableFrom A v := by
      rintro x ⟨e, he, hx⟩
      obtain ⟨heW, he1⟩ := Multiset.mem_filter.1 he
      rcases hx with rfl | rfl
      · exact reachA _ ((memR _).1 he1)
      · exact reachA _ ((memR _).1 (closed e heW he1))
    have claim : ∀ z, ReachableIn ((s, v) ::ₘ W') s z → z ∈ R ∨ ReachableIn B s z := by
      intro z hz
      induction hz with
      | refl => exact Or.inr Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        rcases Multiset.mem_cons.1 hbc with h | h
        · left
          have hcv : c = v := congrArg Prod.snd h
          rw [hcv]
          exact hvR
        · by_cases hbR : b ∈ R
          · exact Or.inl (closed _ h hbR)
          · rcases ih with ih | ih
            · exact absurd ih hbR
            · exact Or.inr (Relation.ReflTransGen.tail ih (Multiset.mem_filter.2 ⟨h, hbR⟩))
    have allB : AllReachableFrom B s := by
      rintro x ⟨e, he, hx⟩
      obtain ⟨heW, he1⟩ := Multiset.mem_filter.1 he
      have he2 : e.2 ∉ R := fun h2 => he1 (noEnter e heW h2)
      have hxR : x ∉ R := by rcases hx with rfl | rfl <;> assumption
      have hnode : IsNodeOf ((s, v) ::ₘ W') x := ⟨e, Multiset.mem_cons_of_mem heW, hx⟩
      rcases claim x (hr x hnode) with h | h
      · exact absurd h hxR
      · exact h
    obtain ⟨lA, hlA, hlAe⟩ := ih A (lt_of_le_of_lt (Multiset.filter_le _ _) hlt) v t hbA allA
    obtain ⟨lB, hlB, hlBe⟩ := ih B (lt_of_le_of_lt (Multiset.filter_le _ _) hlt) s s hbB allB
    refine ⟨lB ++ (s, v) :: lA, ArcNetwork.walk_append_mk hlB (ArcNetwork.walk_cons_mk rfl hlA), ?_⟩
    rw [← Multiset.coe_add, ← Multiset.cons_coe, hlAe, hlBe, ← hAB, Multiset.add_cons, add_comm]

/-- **Edge multisets realizable as one s-t walk (Lemma 2).** Let `V` be a finite node type, let
`s ≠ t` be nodes and let `W` be a finite multiset of ordered pairs `(u, v)` (edges from `u` to
`v`). Then some nonempty edge-list walk from `s` to `t` traverses each `(u, v)` exactly
`W.count (u, v)` times if and only if `W` satisfies the balance condition (B) (excess `0` at every
node other than `s` and `t`, `1` at `t` and `-1` at `s`) and every node that is an end of an
element of `W` is reachable from `s` using only elements of `W`.

Source: F. H. C. Dias, L. Williams, B. Mumey and A. I. Tomescu, "Minimum flow decomposition in
graphs with cycles using integer linear programming", arXiv:2209.00042 (2022), Lemma 2. -/
theorem isWalkRealizable_iff [Finite V] [DecidableEq V] {s t : V} (hst : s ≠ t)
    (W : Multiset (V × V)) :
    IsWalkRealizable s t W ↔ IsSTBalanced W s t ∧ AllReachableFrom W s := by
  constructor
  · rintro ⟨l, hl, -, rfl⟩
    obtain ⟨hb, hr⟩ := excess_and_reach_of_walk hl
    refine ⟨⟨fun v hvs hvt => ?_, ?_, ?_⟩, hr⟩
    · simp [hb, Ne.symm hvs, Ne.symm hvt]
    · simp [hb, hst]
    · simp [hb, Ne.symm hst]
  · rintro ⟨hb, hr⟩
    obtain ⟨l, hl, hle⟩ := exists_walk_aux W s t (bal_of hst hb) hr
    exact ⟨l, hl, fun hnil => hst (hl.1 hnil), hle⟩

/-! ### Trails -/

private theorem exit_of_reach [Finite V] [DecidableEq V] {W : Multiset (V × V)} {s t : V}
    (hst : s ≠ t) (hb : IsSTBalanced W s t) (ht : ∀ e ∈ W, e.1 ≠ t)
    (hr : AllReachableFrom W s) : HasExitEdges W t := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro v hv hC
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  have fromT : ∀ u, ReachableIn W t u → u = t :=
    fun _ => (Relation.reflTransGen_iff_eq (fun b h => ht (t, b) h rfl)).mp
  have htC : t ∉ scc W v := by
    intro htC
    apply hC
    have hvt : v = t := fromT v htC.2
    ext u
    constructor
    · intro hu
      exact fromT u (hvt ▸ hu.1)
    · intro hu
      rw [Set.mem_singleton_iff] at hu
      rw [hu, ← hvt]
      exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  set C : Finset V := Finset.univ.filter (fun x => x ∈ scc W v) with hCdef
  have memC : ∀ x, x ∈ C ↔ x ∈ scc W v := by intro x; simp [hCdef]
  have closed : ∀ e ∈ W, e.1 ∈ C → e.2 ∈ C := fun e he h1 =>
    (memC _).2 (hno e he ((memC _).1 h1))
  have htC' : t ∉ C := fun h => htC ((memC t).1 h)
  obtain ⟨hmem, back⟩ := cut_balance C (bal_of hst hb) closed (fun h => (htC' h).elim)
  have hvC : v ∈ C := (memC v).2 ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  exact htC' (hmem.mp (back (hr v hv) hvC))

private theorem reach_of_exit [Finite V] [DecidableEq V] {W : Multiset (V × V)} {s t : V}
    (hst : s ≠ t) (hb : IsSTBalanced W s t) (hx : HasExitEdges W t) :
    AllReachableFrom W s := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_contra hno
  simp only [AllReachableFrom, not_forall] at hno
  obtain ⟨v, hv, hnv⟩ := hno
  set U : Finset V := Finset.univ.filter (fun x => ReachableIn W s x) with hUdef
  have memU : ∀ x, x ∈ U ↔ ReachableIn W s x := by intro x; simp [hUdef]
  have hsU : s ∈ U := (memU s).2 Relation.ReflTransGen.refl
  have closed : ∀ e ∈ W, e.1 ∈ U → e.2 ∈ U := fun e he h1 =>
    (memU _).2 (Relation.ReflTransGen.tail ((memU _).1 h1) he)
  obtain ⟨hmem, noEnter⟩ := cut_balance U (bal_of hst hb) closed (fun _ => hsU)
  have htU := hmem.mp hsU
  have nodeOrSelf : ∀ x y, ReachableIn W x y → y = x ∨ IsNodeOf W y := by
    intro x y hxy
    rcases Relation.ReflTransGen.cases_tail hxy with h | ⟨b, -, hb⟩
    · exact Or.inl h
    · exact Or.inr ⟨(b, y), hb, Or.inr rfl⟩
  set X : Finset V := Finset.univ.filter (fun x => IsNodeOf W x ∧ x ∉ U) with hXdef
  have memX : ∀ x, x ∈ X ↔ IsNodeOf W x ∧ x ∉ U := by intro x; simp [hXdef]
  have hvX : v ∈ X := (memX v).2 ⟨hv, fun h => hnv ((memU v).1 h)⟩
  obtain ⟨x, hxX, hmin⟩ := Finset.exists_min_image X
    (fun x => (Finset.univ.filter (fun y => ReachableIn W x y)).card) ⟨v, hvX⟩
  obtain ⟨hxN, hxU⟩ := (memX x).1 hxX
  have back : ∀ y, ReachableIn W x y → ReachableIn W y x := by
    intro y hy
    have hyX : y ∈ X := by
      refine (memX y).2 ⟨?_, fun hyU => hxU (noEnter hy hyU)⟩
      rcases nodeOrSelf x y hy with h | h
      · rw [h]; exact hxN
      · exact h
    have hsub : Finset.univ.filter (fun z => ReachableIn W y z) ⊆
        Finset.univ.filter (fun z => ReachableIn W x z) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hy.trans hz
    have heq := Finset.eq_of_subset_of_card_le hsub (hmin y hyX)
    have hxx : x ∈ Finset.univ.filter (fun z => ReachableIn W x z) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Relation.ReflTransGen.refl
    rw [← heq] at hxx
    simpa using hxx
  have hxscc : x ∈ scc W x := ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  have hne : scc W x ≠ {t} := by
    intro h
    rw [h, Set.mem_singleton_iff] at hxscc
    exact hxU (hxscc ▸ htU)
  obtain ⟨e, he, h1, h2⟩ := hx x hxN hne
  have hxe2 : ReachableIn W x e.2 := Relation.ReflTransGen.tail h1.1 he
  exact h2 ⟨hxe2, back _ hxe2⟩

/-- **Edge sets realizable as one s-t trail (Lemma 1).** Let `V` be a finite node type, let
`s ≠ t` be nodes and let `W` be a finite set of ordered pairs `(u, v)` (edges from `u` to `v`) no
element of which has first coordinate `t`. Then some nonempty edge-list walk from `s` to `t`
lists every element of `W` exactly once and no other pair if and only if `W` satisfies the
balance condition (B) (excess `0` at every node other than `s` and `t`, `1` at `t` and `-1` at
`s`) and, for every node `v` of `W` whose mutual-reachability class `C = scc W.val v` is not
`{t}`, some element `(a, b)` of `W` has `a ∈ C` and `b ∉ C`.

Source: F. H. C. Dias, L. Williams, B. Mumey and A. I. Tomescu, "Minimum flow decomposition in
graphs with cycles using integer linear programming", arXiv:2209.00042 (2022), Lemma 1. -/
theorem isTrailRealizable_iff [Finite V] [DecidableEq V] {s t : V} (hst : s ≠ t)
    (W : Finset (V × V)) (ht : ∀ e ∈ W, e.1 ≠ t) :
    IsTrailRealizable s t W ↔ IsSTBalanced W.val s t ∧ HasExitEdges W.val t := by
  unfold IsTrailRealizable
  rw [isWalkRealizable_iff hst]
  constructor
  · rintro ⟨hb, hr⟩
    exact ⟨hb, exit_of_reach hst hb (fun e he => ht e he) hr⟩
  · rintro ⟨hb, hx⟩
    exact ⟨hb, reach_of_exit hst hb hx⟩

/-! ## The reachability constraints of one walk -/

/-- **Reachability constraints for one walk.** For a finite edge set `E`, nodes `s`, `t`,
traversal counts `x : V × V → ℕ`, node labels `d : V → ℕ` and selectors `y : V × V → ℕ`, write
`inflow v = ∑_{(u, v) ∈ E} x (u, v)` and `outflow v = ∑_{(v, w) ∈ E} x (v, w)`. The constraints
are: `outflow s ≤ 1`; `inflow v = outflow v` for `v ≠ s`, `v ≠ t`; `d s = 1`; `d v = 0` whenever
`v ≠ s` and `inflow v = 0`; `y e ≤ 1` for every `e`; `1 ≤ x e` whenever `e ∈ E` and `y e = 1`;
and, for every `v ≠ s` with `1 ≤ inflow v`, `∑_{(u, v) ∈ E} y (u, v) = 1` and
`1 ≤ ∑_{(u, v) ∈ E} y (u, v) * (d v - d u)`, computed in `ℤ`. The last constraint multiplies the
decision variables `y` and `d`, so the system is a nonlinear integer program. Values of `x` off
`E` do not occur in the constraints.

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Section 3.3, constraints of
Lemma 3. -/
structure IsReachILP [DecidableEq V] (E : Finset (V × V)) (s t : V) (x : V × V → ℕ) (d : V → ℕ)
    (y : V × V → ℕ) : Prop where
  out_s : ∑ e ∈ E.filter (fun e => e.1 = s), x e ≤ 1
  conserve : ∀ v, v ≠ s → v ≠ t →
    ∑ e ∈ E.filter (fun e => e.2 = v), x e = ∑ e ∈ E.filter (fun e => e.1 = v), x e
  d_s : d s = 1
  d_zero : ∀ v, v ≠ s → ∑ e ∈ E.filter (fun e => e.2 = v), x e = 0 → d v = 0
  y_le : ∀ e, y e ≤ 1
  y_sel : ∀ e ∈ E, y e = 1 → 1 ≤ x e
  y_one : ∀ v, v ≠ s → 1 ≤ ∑ e ∈ E.filter (fun e => e.2 = v), x e →
    ∑ e ∈ E.filter (fun e => e.2 = v), y e = 1
  y_rise : ∀ v, v ≠ s → 1 ≤ ∑ e ∈ E.filter (fun e => e.2 = v), x e →
    1 ≤ ∑ e ∈ E.filter (fun e => e.2 = v), (y e : ℤ) * ((d v : ℤ) - d e.1)

private theorem sum_count_eq_countP [DecidableEq V] {E : Finset (V × V)} {W : Multiset (V × V)}
    (hW : ∀ e ∈ W, e ∈ E) (p : V × V → Prop) [DecidablePred p] :
    ∑ e ∈ E.filter p, W.count e = W.countP p := by
  rw [Finset.sum_filter, Multiset.countP_eq_card_filter,
    ← Multiset.sum_count_eq_card (s := E) (m := W.filter p)
      (fun e he => hW e (Multiset.mem_filter.1 he).1)]
  simp only [Multiset.count_filter]

private def reachWithin (W : Multiset (V × V)) (s : V) : ℕ → V → Prop
  | 0, v => v = s
  | n + 1, v => reachWithin W s n v ∨ ∃ u, reachWithin W s n u ∧ (u, v) ∈ W

private theorem reachWithin_of_reachable {W : Multiset (V × V)} {s v : V}
    (h : ReachableIn W s v) : ∃ n, reachWithin W s n v := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, Or.inr ⟨_, hn, hbc⟩⟩

private theorem reachable_of_reachWithin {W : Multiset (V × V)} {s : V} :
    ∀ n v, reachWithin W s n v → ReachableIn W s v
  | 0, v, h => by
    change v = s at h
    rw [h]
    exact Relation.ReflTransGen.refl
  | n + 1, v, h => by
    rcases h with h | ⟨u, hu, huv⟩
    · exact reachable_of_reachWithin n v h
    · exact Relation.ReflTransGen.tail (reachable_of_reachWithin n u hu) huv

/-- **Feasibility of the reachability constraints (Lemma 3).** Let `V` be a finite node type, let
`E` be a finite set of ordered pairs (edges) such that no edge of `E` ends at `s`, let `t` be a
node and let `W` be a finite multiset of elements of `E`. Then the reachability constraints
`IsReachILP E s t x d y` with traversal counts `x (u, v) = W.count (u, v)` have a solution in node
labels `d` and selectors `y` if and only if `W` is empty, or `W` satisfies the balance condition
(B) for `s` and `t` and every node that is an end of an element of `W` is reachable from `s`
using only elements of `W`.

Source: F. H. C. Dias, L. Williams, B. Mumey and A. I. Tomescu, "Minimum flow decomposition in
graphs with cycles using integer linear programming", arXiv:2209.00042 (2022), Lemma 3. -/
theorem isReachILP_feasible_iff [Finite V] [DecidableEq V] {E : Finset (V × V)} {s t : V}
    (hs : ∀ u, (u, s) ∉ E) (W : Multiset (V × V)) (hW : ∀ e ∈ W, e ∈ E) :
    (∃ d y, IsReachILP E s t (fun e => W.count e) d y) ↔
      W = 0 ∨ (IsSTBalanced W s t ∧ AllReachableFrom W s) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have inS0 : W.countP (fun e => e.2 = s) = 0 :=
    Multiset.countP_eq_zero.2 fun e he h => hs e.1 (by rw [← h]; exact hW e he)
  have hglobal : ∑ v, excess W v = 0 := by
    rw [sum_excess]
    simp
  have hsplit2 : ∀ a b : V, a ≠ b → (∀ v, v ≠ a → v ≠ b → excess W v = 0) →
      excess W a + excess W b = 0 := by
    intro a b hab h0
    rw [← hglobal, Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab
      (fun c _ hc => h0 c hc.1 hc.2)]
  constructor
  · rintro ⟨d, y, h⟩
    by_cases hW0 : W = 0
    · exact Or.inl hW0
    right
    have hcons : ∀ v, v ≠ s → v ≠ t →
        W.countP (fun e => e.2 = v) = W.countP (fun e => e.1 = v) := by
      intro v hvs hvt
      rw [← sum_count_eq_countP hW, ← sum_count_eq_countP hW]
      exact h.conserve v hvs hvt
    have hint : ∀ v, v ≠ s → v ≠ t → excess W v = 0 := by
      intro v hvs hvt
      simp [excess, hcons v hvs hvt]
    have C1 : ∀ u, u ≠ s → (∃ e ∈ W, e.1 = u) → 0 < W.countP (fun e => e.2 = u) := by
      rintro u hus ⟨e, he, heu⟩
      by_contra hsel
      have hin : W.countP (fun e => e.2 = u) = 0 := by omega
      have hout : 0 < W.countP (fun e => e.1 = u) := Multiset.countP_pos.2 ⟨e, he, heu⟩
      by_cases hut : u = t
      · subst hut
        have h2 := hsplit2 s u (Ne.symm hus) hint
        simp only [excess, inS0, hin] at h2
        push_cast at h2
        omega
      · have := hcons u hus hut
        omega
    have chain : ∀ n, ∀ v, d v = n → v ≠ s → 0 < W.countP (fun e => e.2 = v) →
        ReachableIn W s v := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        intro v hdv hvs hsel
        have hsel' : 1 ≤ ∑ e ∈ E.filter (fun e => e.2 = v), W.count e := by
          rw [sum_count_eq_countP hW]
          omega
        have hr := h.y_rise v hvs hsel'
        have hlt : ∑ e ∈ E.filter (fun e => e.2 = v), (0 : ℤ) <
            ∑ e ∈ E.filter (fun e => e.2 = v), (y e : ℤ) * ((d v : ℤ) - d e.1) := by
          rw [Finset.sum_const_zero]
          omega
        obtain ⟨e, he, hpos⟩ := Finset.exists_lt_of_sum_lt hlt
        obtain ⟨heE, he2⟩ := Finset.mem_filter.1 he
        have hy1 : y e = 1 := by
          have hle := h.y_le e
          rcases Nat.eq_zero_or_pos (y e) with h0 | h0
          · simp [h0] at hpos
          · omega
        rw [hy1] at hpos
        simp only [Nat.cast_one, one_mul] at hpos
        have hcount := h.y_sel e heE hy1
        have heW : e ∈ W := Multiset.count_pos.1 hcount
        have hstep : (e.1, v) ∈ W := by rw [← he2]; exact heW
        by_cases he1 : e.1 = s
        · rw [← he1]
          exact Relation.ReflTransGen.single hstep
        · have hsel1 := C1 e.1 he1 ⟨e, heW, rfl⟩
          have hlt' : d e.1 < n := by omega
          exact Relation.ReflTransGen.tail (ihn _ hlt' e.1 rfl he1 hsel1) hstep
    have reach2 : ∀ e ∈ W, ReachableIn W s e.2 := by
      intro e he
      have hes : e.2 ≠ s := fun h' => hs e.1 (by rw [← h']; exact hW e he)
      exact chain _ e.2 rfl hes (Multiset.countP_pos.2 ⟨e, he, rfl⟩)
    obtain ⟨e₀, he₀⟩ := Multiset.exists_mem_of_ne_zero hW0
    have hout1 : W.countP (fun e => e.1 = s) = 1 := by
      have hpos : 0 < W.countP (fun e => e.1 = s) := by
        have hes : s ≠ e₀.2 := fun h' => hs e₀.1 (by rw [h']; exact hW e₀ he₀)
        rcases Relation.ReflTransGen.cases_head (reach2 e₀ he₀) with h' | ⟨c, hc, -⟩
        · exact absurd h' hes
        · exact Multiset.countP_pos.2 ⟨(s, c), hc, rfl⟩
      have hle : W.countP (fun e => e.1 = s) ≤ 1 := by
        rw [← sum_count_eq_countP hW]
        exact h.out_s
      omega
    have hexs : excess W s = -1 := by simp [excess, inS0, hout1]
    have hst : s ≠ t := by
      rintro rfl
      have h1 : ∑ v, excess W v = excess W s :=
        Finset.sum_eq_single s (fun b _ hb => hint b hb hb)
          (fun h' => absurd (Finset.mem_univ s) h')
      rw [hglobal, hexs] at h1
      norm_num at h1
    have hext : excess W t = 1 := by
      have := hsplit2 s t hst hint
      omega
    refine ⟨⟨hint, hext, hexs⟩, ?_⟩
    rintro x ⟨e, he, hx | hx⟩
    · by_cases hxs : x = s
      · rw [hxs]
        exact Relation.ReflTransGen.refl
      · exact chain _ x rfl hxs (C1 x hxs ⟨e, he, hx⟩)
    · rw [← hx]
      exact reach2 e he
  · rintro (rfl | ⟨hb, hr⟩)
    · refine ⟨fun v => if v = s then 1 else 0, fun _ => 0, ?_⟩
      refine ⟨by simp, fun v _ _ => by simp, by simp, fun v hv _ => by simp [hv], fun _ => by simp,
        fun e _ h => by simp at h, fun v _ h => by simp at h, fun v _ h => by simp at h⟩
    · have hreach : ∀ v, 0 < W.countP (fun e => e.2 = v) → ∃ n, reachWithin W s n v := by
        intro v hv
        obtain ⟨e, he, rfl⟩ := Multiset.countP_pos.1 hv
        exact reachWithin_of_reachable (hr _ ⟨e, he, Or.inr rfl⟩)
      set d : V → ℕ := fun v => if v = s then 1 else
        if h : 0 < W.countP (fun e => e.2 = v) then Nat.find (hreach v h) + 1 else 0 with hd
      have d_le : ∀ m u, reachWithin W s m u → d u ≤ m + 1 := by
        intro m u hu
        simp only [hd]
        split_ifs with h1 h2
        · omega
        · have := Nat.find_min' (hreach u h2) hu
          omega
        · omega
      have hpar : ∀ v, v ≠ s → 0 < W.countP (fun e => e.2 = v) →
          ∃ u, (u, v) ∈ W ∧ d u + 1 ≤ d v := by
        intro v hvs hsel
        have hdv : d v = Nat.find (hreach v hsel) + 1 := by simp [hd, hvs, hsel]
        obtain ⟨m, hm⟩ : ∃ m, Nat.find (hreach v hsel) = m + 1 := by
          rcases h0 : Nat.find (hreach v hsel) with _ | m
          · have := Nat.find_spec (hreach v hsel)
            rw [h0] at this
            exact absurd this hvs
          · exact ⟨m, rfl⟩
        have hspec := Nat.find_spec (hreach v hsel)
        rw [hm] at hspec
        have hnot : ¬ reachWithin W s m v := Nat.find_min (hreach v hsel) (by omega)
        rcases hspec with h' | ⟨u, hu, huv⟩
        · exact absurd h' hnot
        · exact ⟨u, huv, by have := d_le m u hu; omega⟩
      have : Nonempty V := ⟨s⟩
      choose! par hparW hpard using hpar
      refine ⟨d, fun e => if e.2 ≠ s ∧ 0 < W.countP (fun e' => e'.2 = e.2) ∧ e.1 = par e.2
        then 1 else 0, ?_⟩
      have hy : ∀ v, v ≠ s → 0 < W.countP (fun e => e.2 = v) → ∀ e ∈ E.filter (fun e => e.2 = v),
          (if e.2 ≠ s ∧ 0 < W.countP (fun e' => e'.2 = e.2) ∧ e.1 = par e.2 then 1 else 0) =
            if e = (par v, v) then 1 else 0 := by
        intro v hvs hsel e he
        obtain ⟨-, he2⟩ := Finset.mem_filter.1 he
        have key : (e.2 ≠ s ∧ 0 < W.countP (fun e' => e'.2 = e.2) ∧ e.1 = par e.2) ↔
            e = (par v, v) := by
          constructor
          · rintro ⟨-, -, h1⟩
            exact Prod.ext (by rw [h1, he2]) he2
          · intro h'
            refine ⟨by rw [he2]; exact hvs, by rw [he2]; exact hsel, by rw [h']⟩
        split_ifs with h1 h2 h2 <;>
          first | rfl | exact absurd (key.1 h1) h2 | exact absurd (key.2 h2) h1
      have hmem : ∀ v, v ≠ s → 0 < W.countP (fun e => e.2 = v) →
          (par v, v) ∈ E.filter (fun e => e.2 = v) :=
        fun v hvs hsel => Finset.mem_filter.2 ⟨hW _ (hparW v hvs hsel), rfl⟩
      have hin : ∀ v, ∑ e ∈ E.filter (fun e => e.2 = v), W.count e =
          W.countP (fun e => e.2 = v) := fun v => sum_count_eq_countP hW _
      have hout : ∀ v, ∑ e ∈ E.filter (fun e => e.1 = v), W.count e =
          W.countP (fun e => e.1 = v) := fun v => sum_count_eq_countP hW _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hout]
        have := hb.2.2
        simp only [excess, inS0] at this
        omega
      · intro v hvs hvt
        rw [hin, hout]
        have := hb.1 v hvs hvt
        simp only [excess] at this
        omega
      · simp [hd]
      · intro v hvs h0
        rw [hin] at h0
        simp [hd, hvs, h0]
      · intro e
        split_ifs <;> omega
      · intro e _ h1
        split_ifs at h1 with hc
        · obtain ⟨hcs, hcp, hc1⟩ := hc
          have hmemW : e ∈ W := by
            have := hparW e.2 hcs hcp
            rw [← hc1] at this
            exact this
          exact Multiset.count_pos.2 hmemW
      · intro v hvs h1
        rw [hin] at h1
        rw [Finset.sum_congr rfl (hy v hvs h1), Finset.sum_ite_eq']
        simp only [hmem v hvs h1, ↓reduceIte]
      · intro v hvs h1
        rw [hin] at h1
        rw [Finset.sum_eq_single_of_mem (par v, v) (hmem v hvs h1)]
        · rw [hy v hvs h1 _ (hmem v hvs h1)]
          have := hpard v hvs h1
          simp only [↓reduceIte, Nat.cast_one, one_mul]
          omega
        · intro e he hne
          rw [hy v hvs h1 e he]
          simp [hne]

/-! ## Flow networks, flow decompositions and the decomposition program -/

/-- **Flow network (Definition 1).** A flow network on a node type `V` consists of a finite set
`E` of ordered pairs (edges, `E ⊆ V × V`), nodes `s` and `t` such that a node has no incoming
edge exactly when it is `s` and has no outgoing edge exactly when it is `t`, and flow values
`f : V × V → ℕ` with `0 < f e` for every `e ∈ E` and conservation of flow
`∑_{(u, v) ∈ E} f (u, v) = ∑_{(v, w) ∈ E} f (v, w)` at every node `v` with `v ≠ s` and
`v ≠ t`. Values of `f` off `E` are not used.

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Section 2.2, Definition 1. -/
structure FlowNetwork (V : Type*) [DecidableEq V] where
  E : Finset (V × V)
  s : V
  t : V
  noIn_iff : ∀ v, (∀ u, (u, v) ∉ E) ↔ v = s
  noOut_iff : ∀ v, (∀ w, (v, w) ∉ E) ↔ v = t
  f : V × V → ℕ
  pos : ∀ e ∈ E, 0 < f e
  conservation : ∀ v, v ≠ s → v ≠ t →
    ∑ e ∈ E.filter (fun e => e.2 = v), f e = ∑ e ∈ E.filter (fun e => e.1 = v), f e

/-- **Walk of a flow network.** `N.IsWalk l` says that `l ≠ []`, that
`ArcNetwork.IsArcWalk Prod.fst Prod.snd u w l` holds for some nodes `u` and `w`, and that every
element of `l` lies in `N.E`.

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Section 2.1. -/
def FlowNetwork.IsWalk [DecidableEq V] (N : FlowNetwork V) (l : List (V × V)) : Prop :=
  l ≠ [] ∧ (∃ u w, IsArcWalk Prod.fst Prod.snd u w l) ∧ ∀ e ∈ l, e ∈ N.E

/-- **Flow decomposition (Definition 2).** A list `D` of pairs `(Wᵢ, wᵢ)` is a flow
decomposition of `N` of size `D.length` when every `Wᵢ` satisfies `N.IsWalk Wᵢ`, every weight
satisfies `0 < wᵢ`, and `∑ᵢ wᵢ * Wᵢ.count e = N.f e` for every edge `e ∈ N.E`, where
`Wᵢ.count e` is the number of times `Wᵢ` traverses `e`.

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Section 2.2, Definition 2. -/
def FlowNetwork.IsFlowDecomposition [DecidableEq V] (N : FlowNetwork V)
    (D : List (List (V × V) × ℕ)) : Prop :=
  (∀ p ∈ D, N.IsWalk p.1 ∧ 0 < p.2) ∧
    ∀ e ∈ N.E, (D.map fun p => p.2 * p.1.count e).sum = N.f e

/-- **Element kinds (Definition 3).** `pathOrCycle` stands for `s`-`t` paths or cycles (k-FDPC),
`trail` for `s`-`t` trails (k-FDT) and `walk` for `s`-`t` walks (k-FDW).

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Section 2.2, Definition 3. -/
inductive ElementKind
  | pathOrCycle
  | trail
  | walk

/-- **Admissible elements (Definition 3).** For a flow network `N` and an edge list `l`, write
`A u w` for `ArcNetwork.IsArcWalk Prod.fst Prod.snd u w l`. Then `pathOrCycle` admits `l` when
either `A N.s N.t`, `l ≠ []` and the node list `N.s :: l.map Prod.snd` has no duplicate (an
`s`-`t` path), or, for some node `u`, `A u u`, `l ≠ []` and `l.map Prod.snd` has no duplicate (a
cycle). `trail` admits `l` when `A N.s N.t`, `l ≠ []` and `l` has no duplicate edge. `walk`
admits `l` when `A N.s N.t` and `l ≠ []`.

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Section 2.1 and
Definition 3. -/
def ElementKind.Admits [DecidableEq V] (K : ElementKind) (N : FlowNetwork V)
    (l : List (V × V)) : Prop :=
  match K with
  | .pathOrCycle =>
      (IsArcWalk Prod.fst Prod.snd N.s N.t l ∧ l ≠ [] ∧ (N.s :: l.map Prod.snd).Nodup) ∨
        ∃ u, IsArcWalk Prod.fst Prod.snd u u l ∧ l ≠ [] ∧ (l.map Prod.snd).Nodup
  | .trail => IsArcWalk Prod.fst Prod.snd N.s N.t l ∧ l ≠ [] ∧ l.Nodup
  | .walk => IsArcWalk Prod.fst Prod.snd N.s N.t l ∧ l ≠ []

/-- **k-flow decomposition problems (Definition 3).** `N.HasDecomposition K k` says that `N` has
a flow decomposition `D` with `D.length ≤ k` all of whose walks are admitted by `K`.

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Section 2.2, Definition 3. -/
def FlowNetwork.HasDecomposition [DecidableEq V] (N : FlowNetwork V) (K : ElementKind)
    (k : ℕ) : Prop :=
  ∃ D, N.IsFlowDecomposition D ∧ D.length ≤ k ∧ ∀ p ∈ D, K.Admits N p.1

/-- **Minimum flow decomposition (Definition 4).** `N.IsMinimumDecomposition K D` says that `D`
is a flow decomposition of `N` whose walks are admitted by `K`, and that every flow
decomposition `D'` of `N` whose walks are admitted by `K` satisfies `D.length ≤ D'.length`.

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Section 2.2, Definition 4. -/
def FlowNetwork.IsMinimumDecomposition [DecidableEq V] (N : FlowNetwork V) (K : ElementKind)
    (D : List (List (V × V) × ℕ)) : Prop :=
  N.IsFlowDecomposition D ∧ (∀ p ∈ D, K.Admits N p.1) ∧
    ∀ D', N.IsFlowDecomposition D' → (∀ p ∈ D', K.Admits N p.1) → D.length ≤ D'.length

/-- **Variables of one walk.** Traversal counts `x`, node labels `d`, in-edge selectors `y` and
the weight `w` of one element of the decomposition program.

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Section 3.3. -/
structure WalkVars (V : Type*) where
  x : V × V → ℕ
  d : V → ℕ
  y : V × V → ℕ
  w : ℕ

/-- **Decomposition program.** For a flow network `N`, a list `S` of walk variables satisfies
the decomposition program with `k` walks when `S.length = k`; every `q ∈ S` satisfies
`IsReachILP N.E N.s N.t q.x q.d q.y` and `1 ≤ q.w`, together with `q.x e ≤ 1` for every `e` when
`binary = true`; and `∑_{q ∈ S} q.w * q.x e = N.f e` for every edge `e ∈ N.E`. The flow
equations multiply the decision variables `q.w` and `q.x`, so the program is a nonlinear integer
program.

Source: Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Sections 2.3 and 3.3. -/
def FlowNetwork.IsDecompositionILP [DecidableEq V] (N : FlowNetwork V) (k : ℕ) (binary : Bool)
    (S : List (WalkVars V)) : Prop :=
  S.length = k ∧
    (∀ q ∈ S, IsReachILP N.E N.s N.t q.x q.d q.y ∧ 1 ≤ q.w ∧ (binary = true → ∀ e, q.x e ≤ 1)) ∧
    ∀ e ∈ N.E, (S.map fun q => q.w * q.x e).sum = N.f e

private def ofCounts (E : Finset (V × V)) (x : V × V → ℕ) : Multiset (V × V) :=
  E.val.bind fun e => Multiset.replicate (x e) e

private theorem count_ofCounts [DecidableEq V] (E : Finset (V × V)) (x : V × V → ℕ)
    (a : V × V) : (ofCounts E x).count a = if a ∈ E then x a else 0 := by
  rw [ofCounts, Multiset.count_bind]
  change ∑ e ∈ E, (Multiset.replicate (x e) e).count a = _
  simp [Multiset.count_replicate]

private theorem mem_ofCounts {E : Finset (V × V)} {x : V × V → ℕ} {e : V × V}
    (h : e ∈ ofCounts E x) : e ∈ E := by
  obtain ⟨a, ha, he⟩ := Multiset.mem_bind.1 h
  rw [Multiset.eq_of_mem_replicate he]
  exact ha

private theorem IsReachILP.congr' [DecidableEq V] {E : Finset (V × V)} {s t : V}
    {x x' : V × V → ℕ} {d : V → ℕ} {y : V × V → ℕ} (hx : ∀ e ∈ E, x e = x' e)
    (h : IsReachILP E s t x d y) : IsReachILP E s t x' d y := by
  have hs : ∀ (p : V × V → Prop) [DecidablePred p],
      ∑ e ∈ E.filter p, x e = ∑ e ∈ E.filter p, x' e :=
    fun p _ => Finset.sum_congr rfl fun e he => hx e (Finset.mem_filter.1 he).1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, h3, ?_, h5, ?_, ?_, ?_⟩
  · rw [← hs]
    exact h1
  · intro v hvs hvt
    rw [← hs, ← hs]
    exact h2 v hvs hvt
  · intro v hvs h0
    exact h4 v hvs (by rw [hs]; exact h0)
  · intro e he hy
    rw [← hx e he]
    exact h6 e he hy
  · intro v hvs h0
    exact h7 v hvs (by rw [hs]; exact h0)
  · intro v hvs h0
    exact h8 v hvs (by rw [hs]; exact h0)

/-- If no edge of the finite set `E` ends at `s`, a nonempty arc walk `l` from `s` to `t`
using only edges of `E` has `s ≠ t`. -/
private theorem ne_of_walk_source {E : Finset (V × V)} {s t : V}
    (hs : ∀ u, (u, s) ∉ E) {l : List (V × V)} (hl : IsArcWalk Prod.fst Prod.snd s t l)
    (hne : l ≠ []) (hE : ∀ e ∈ l, e ∈ E) : s ≠ t := by
  rintro rfl
  have hlast := hl.2.2.2 _ (List.getLast_mem_getLast? hne)
  apply hs (l.getLast hne).1
  rw [← hlast]
  exact hE _ (List.getLast_mem hne)

private theorem decompositionILP_iff [Finite V] [DecidableEq V] (N : FlowNetwork V) (k : ℕ)
    (b : Bool) (K : ElementKind)
    (hK : ∀ l, K.Admits N l ↔
      IsArcWalk Prod.fst Prod.snd N.s N.t l ∧ l ≠ [] ∧ (b = true → l.Nodup)) :
    (∃ S, N.IsDecompositionILP k b S) ↔ N.HasDecomposition K k := by
  classical
  have hs : ∀ u, (u, N.s) ∉ N.E := (N.noIn_iff N.s).2 rfl
  constructor
  · rintro ⟨S, hlen, hS, hflow⟩
    have key : ∀ q ∈ S, ofCounts N.E q.x ≠ 0 →
        IsWalkRealizable N.s N.t (ofCounts N.E q.x) := by
      intro q hq hne
      obtain ⟨hilp, -, -⟩ := hS q hq
      have h' : IsReachILP N.E N.s N.t (fun e => (ofCounts N.E q.x).count e) q.d q.y :=
        hilp.congr' fun e he => by rw [count_ofCounts]; simp [he]
      rcases (isReachILP_feasible_iff hs _ (fun e he => mem_ofCounts he)).1
        ⟨q.d, q.y, h'⟩ with h0 | ⟨hb, hr⟩
      · exact absurd h0 hne
      · exact (isWalkRealizable_iff (ne_of_balanced hb) _).2 ⟨hb, hr⟩
    unfold IsWalkRealizable at key
    choose! F hF using key
    let φ : WalkVars V → Option (List (V × V) × ℕ) := fun q =>
      if ofCounts N.E q.x = 0 then none else some (F q, q.w)
    have hmem : ∀ p ∈ S.filterMap φ, (N.IsWalk p.1 ∧ 0 < p.2) ∧ K.Admits N p.1 := by
      intro p hp
      obtain ⟨q, hq, hqp⟩ := List.mem_filterMap.1 hp
      simp only [φ] at hqp
      split_ifs at hqp with h0
      obtain rfl := Option.some.inj hqp
      obtain ⟨hw, hne, hm⟩ := hF q hq h0
      constructor
      · refine ⟨⟨hne, ⟨_, _, hw⟩, fun e he => mem_ofCounts (x := q.x) ?_⟩, (hS q hq).2.1⟩
        rw [← hm]
        exact Multiset.mem_coe.2 he
      · refine (hK _).2 ⟨hw, hne, fun hb => ?_⟩
        rw [← Multiset.coe_nodup, hm, Multiset.nodup_iff_count_le_one]
        intro a
        rw [count_ofCounts]
        split_ifs
        · exact (hS q hq).2.2 hb a
        · omega
    refine ⟨S.filterMap φ, ⟨fun p hp => (hmem p hp).1, ?_⟩,
      (List.length_filterMap_le _ _).trans hlen.le, fun p hp => (hmem p hp).2⟩
    · intro e he
      have hsum : ∀ L : List (WalkVars V), (∀ q ∈ L, q ∈ S) →
          ((L.filterMap φ).map fun p => p.2 * p.1.count e).sum =
            (L.map fun q => q.w * q.x e).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons q L ih =>
          intro hL
          have hq := hL q List.mem_cons_self
          have ih' := ih (fun q' hq' => hL q' (List.mem_cons_of_mem _ hq'))
          have hx : q.x e = (ofCounts N.E q.x).count e := by rw [count_ofCounts]; simp [he]
          by_cases h0 : ofCounts N.E q.x = 0
          · have hφ : φ q = none := by simp [φ, h0]
            rw [List.filterMap_cons_none hφ, ih', List.map_cons, List.sum_cons, hx, h0]
            simp
          · have hφ : φ q = some (F q, q.w) := by simp [φ, h0]
            obtain ⟨-, -, hm⟩ := hF q hq h0
            simp only [List.filterMap_cons_some hφ, List.map_cons, List.sum_cons]
            rw [ih', hx, ← hm]
            simp
      rw [hsum S (fun q hq => hq)]
      exact hflow e he
  · rintro ⟨D, ⟨hDw, hDf⟩, hlen, hDK⟩
    have hpk : ∀ p ∈ D,
        IsArcWalk Prod.fst Prod.snd N.s N.t p.1 ∧ p.1 ≠ [] ∧ (b = true → p.1.Nodup) :=
      fun p hp => (hK _).1 (hDK p hp)
    have feas : ∀ p ∈ D,
        ∃ d y, IsReachILP N.E N.s N.t (fun e => (p.1 : Multiset (V × V)).count e) d y := by
      intro p hp
      obtain ⟨hw, hne, -⟩ := hpk p hp
      have hE : ∀ e ∈ p.1, e ∈ N.E := (hDw p hp).1.2.2
      have hst := ne_of_walk_source hs hw hne hE
      exact (isReachILP_feasible_iff hs _ (fun e he => hE e (Multiset.mem_coe.1 he))).2
        (Or.inr ((isWalkRealizable_iff hst _).1 ⟨p.1, hw, hne, rfl⟩))
    choose! d y hGilp using feas
    obtain ⟨d0, y0, h0⟩ :=
      (isReachILP_feasible_iff (t := N.t) hs 0 (by simp)).2 (Or.inl rfl)
    let G : List (V × V) × ℕ → WalkVars V := fun p =>
      ⟨fun e => (p.1 : Multiset (V × V)).count e, d p, y p, p.2⟩
    let z : WalkVars V := ⟨fun e => (0 : Multiset (V × V)).count e, d0, y0, 1⟩
    refine ⟨D.map G ++ List.replicate (k - D.length) z, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_map, List.length_replicate]
      omega
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
        refine ⟨hGilp p hp, (hDw p hp).2, fun hb e => ?_⟩
        exact Multiset.nodup_iff_count_le_one.1 (Multiset.coe_nodup.2 ((hpk p hp).2.2 hb)) e
      · rw [List.eq_of_mem_replicate hq]
        exact ⟨h0, le_rfl, fun _ e => by simp [z]⟩
    · intro e he
      rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, List.map_map]
      simpa [G, z, Function.comp_def] using hDf e he

/-- **Exact decomposition program for walks.** Let `N` be a flow network on a finite node type and
let `k` be a natural number. The decomposition program with `k` copies of the reachability
constraints, weights `1 ≤ wᵢ` and flow equations `∑ᵢ wᵢ * xᵢ e = N.f e` for `e ∈ N.E` (a
nonlinear integer program, with the products of decision variables kept) has a solution if and
only if `N` has a flow decomposition into at most `k` `s`-`t` walks.

Source: F. H. C. Dias, L. Williams, B. Mumey and A. I. Tomescu, "Minimum flow decomposition in
graphs with cycles using integer linear programming", arXiv:2209.00042 (2022), Section 3.3,
Lemmas 2 and 3. -/
theorem FlowNetwork.decompositionILP_walk_iff [Finite V] [DecidableEq V] (N : FlowNetwork V)
    (k : ℕ) : (∃ S, N.IsDecompositionILP k false S) ↔ N.HasDecomposition .walk k :=
  decompositionILP_iff N k false .walk fun l => by simp [ElementKind.Admits]

/-- **Exact decomposition program for trails.** Let `N` be a flow network on a finite node type
and let `k` be a natural number. The decomposition program with `k` copies of the reachability
constraints, binary traversal counts `xᵢ e ≤ 1`, weights `1 ≤ wᵢ` and flow equations
`∑ᵢ wᵢ * xᵢ e = N.f e` for `e ∈ N.E` (a nonlinear integer program, with the products of decision
variables kept) has a solution if and only if `N` has a flow decomposition into at most `k`
`s`-`t` trails.

Source: F. H. C. Dias, L. Williams, B. Mumey and A. I. Tomescu, "Minimum flow decomposition in
graphs with cycles using integer linear programming", arXiv:2209.00042 (2022), Section 3.3,
Lemmas 2 and 3. -/
theorem FlowNetwork.decompositionILP_trail_iff [Finite V] [DecidableEq V] (N : FlowNetwork V)
    (k : ℕ) : (∃ S, N.IsDecompositionILP k true S) ↔ N.HasDecomposition .trail k :=
  decompositionILP_iff N k true .trail fun l => by simp [ElementKind.Admits]

end MathlibExt.Combinatorics.Graph.EdgeMultisetWalk
