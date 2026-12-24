/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowUnitCapacityDefs
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to undirected two-commodity integral flow with unit capacities

`satDec_polyManyOneRed_undirectedTwoCommodityIntegralFlowUnitCapacity` composes the reduction
from SAT to 3-colorability with a network construction using three tracks per vertex.
The first commodity sends one unit along a track at each vertex. For each input edge and color,
the second commodity needs an unoccupied segment on the track of that color at one endpoint.

Sources: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory
of NP-Completeness*, W. H. Freeman (1979), p. 217, problem [ND39].
S. Even, A. Itai, and A. Shamir, "On the complexity of timetable and multicommodity flow
problems", SIAM Journal on Computing 5 (1976), 691-703.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowUnitCapacity

open scoped BigOperators

local notation "Color" => Fin 3

-- The signed amounts of the first and second commodity on a unit-capacity edge.
local notation "Amount" => ℤ × ℤ

private def redUnit : Amount := (1, 0)

private def blueUnit : Amount := (0, 1)

private def EdgeBound (a : Amount) : Prop :=
  -1 ≤ a.1 ∧ a.1 ≤ 1 ∧ -1 ≤ a.2 ∧ a.2 ≤ 1 ∧ (a.1 = 0 ∨ a.2 = 0)

private instance instDecidableEdgeBound (a : Amount) : Decidable (EdgeBound a) := by
  unfold EdgeBound
  infer_instance

private theorem EdgeBound.blue_zero {a : Amount} (h : EdgeBound a) (hr : a.1 = 1) :
    a.2 = 0 :=
  h.2.2.2.2.resolve_left (by omega)

private theorem red_zero_at_branch {a b : Amount} (ha : EdgeBound a) (hb : EdgeBound b)
    (h : a + b = blueUnit) : a.1 = 0 ∧ b.1 = 0 := by
  have hr : a.1 + b.1 = 0 := congrArg Prod.fst h
  have hc : a.2 + b.2 = 1 := congrArg Prod.snd h
  rcases ha.2.2.2.2 with ha | ha
  · omega
  · have hb' := hb.2.2.2.2
    omega

private abbrev Checks (n : ℕ) := Fin n → Option (Fin n × Fin n)

private def AtEndpoint {n : ℕ} (e : Option (Fin n × Fin n)) (u : Fin n) : Prop :=
  match e with
  | none => False
  | some (v, w) => u = v ∨ u = w

-- Terminal edges are already saturated. Each remaining conservation equation describes one
-- of the branching, merging, or track vertices of the construction.
private structure Routing {n : ℕ} (checks : Checks n) where
  link : Fin n → Color → Fin (n + 1) → Amount
  segment : Fin n → Color → Fin n → Amount
  enter : Fin n → Color → Fin n → Amount
  leave : Fin n → Color → Fin n → Amount
  bypass : Color → Fin n → Amount
  link_bound : ∀ u c k, EdgeBound (link u c k)
  segment_bound : ∀ u c k, EdgeBound (segment u c k)
  enter_bound : ∀ u c k, EdgeBound (enter u c k)
  leave_bound : ∀ u c k, EdgeBound (leave u c k)
  enter_support : ∀ u c k, ¬ AtEndpoint (checks k) u → enter u c k = 0
  leave_support : ∀ u c k, ¬ AtEndpoint (checks k) u → leave u c k = 0
  bypass_support : ∀ c k, checks k ≠ none → bypass c k = 0
  fork : ∀ u, ∑ c, link u c 0 = redUnit
  merge : ∀ u, ∑ c, link u c (Fin.last n) = redUnit
  segment_start : ∀ u c k, link u c k.castSucc + enter u c k = segment u c k
  segment_end : ∀ u c k, segment u c k = link u c k.succ + leave u c k
  check_start : ∀ c k, (∑ u, enter u c k) + bypass c k = blueUnit
  check_end : ∀ c k, (∑ u, leave u c k) + bypass c k = blueUnit

private def Proper {n : ℕ} (checks : Checks n) (color : Fin n → Color) : Prop :=
  ∀ k u v, checks k = some (u, v) → color u ≠ color v

private theorem sum_endpoints {n : ℕ} {u v : Fin n} (hne : u ≠ v)
    {f : Fin n → Amount} (h : ∀ w, w ≠ u → w ≠ v → f w = 0) :
    ∑ w, f w = f u + f v := by
  classical
  have hs : (∑ w ∈ ({u, v} : Finset (Fin n)), f w) = ∑ w, f w := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact h w hw.1 hw.2
  rw [← hs, Finset.sum_pair hne]

private theorem branch_red_zero {n : ℕ} {checks : Checks n}
    (hd : ∀ k u v, checks k = some (u, v) → u ≠ v)
    (f : Fin n → Color → Fin n → Amount) (g : Color → Fin n → Amount)
    (hb : ∀ u c k, EdgeBound (f u c k))
    (hf : ∀ u c k, ¬ AtEndpoint (checks k) u → f u c k = 0)
    (hg : ∀ c k, checks k ≠ none → g c k = 0)
    (hs : ∀ c k, (∑ u, f u c k) + g c k = blueUnit)
    (u : Fin n) (c : Color) (k : Fin n) : (f u c k).1 = 0 := by
  cases h : checks k with
  | none =>
    rw [hf u c k (by simp [h, AtEndpoint])]
    rfl
  | some e =>
    obtain ⟨a, b⟩ := e
    have hsum := hs c k
    rw [hg c k (by simp [h]), add_zero, sum_endpoints (hd k a b h)] at hsum
    · obtain ⟨ha, hb⟩ := red_zero_at_branch (hb a c k) (hb b c k) hsum
      by_cases hu : u = a ∨ u = b
      · rcases hu with rfl | rfl <;> assumption
      · rw [hf u c k (by simpa [h, AtEndpoint] using hu)]
        rfl
    · intro w hwa hwb
      exact hf w c k (by simp [h, AtEndpoint, hwa, hwb])

private theorem Routing.colorable {n : ℕ} {checks : Checks n} (r : Routing checks)
    (hd : ∀ k u v, checks k = some (u, v) → u ≠ v) :
    ∃ color, Proper checks color := by
  classical
  have hent := branch_red_zero hd r.enter r.bypass r.enter_bound r.enter_support
    r.bypass_support r.check_start
  have hleave := branch_red_zero hd r.leave r.bypass r.leave_bound r.leave_support
    r.bypass_support r.check_end
  have chooseColor (u : Fin n) : ∃ c, (r.link u c 0).1 = 1 := by
    by_contra! hn
    have hle : ∀ c ∈ (Finset.univ : Finset Color), (r.link u c 0).1 ≤ 0 := by
      intro c _
      have hne := hn c
      have := (r.link_bound u c 0).2.1
      omega
    have he := congrArg Prod.fst (r.fork u)
    simp only [Prod.fst_sum, redUnit] at he
    have := Finset.sum_nonpos hle
    omega
  choose color hc using chooseColor
  have propagate (u : Fin n) (k : Fin n) :
      r.link u (color u) k.castSucc = redUnit →
        r.segment u (color u) k = redUnit ∧ r.link u (color u) k.succ = redUnit := by
    intro hl
    have hs := congrArg Prod.fst (r.segment_start u (color u) k)
    have ht := congrArg Prod.fst (r.segment_end u (color u) k)
    simp only [Prod.fst_add, hl, redUnit, hent, hleave, add_zero] at hs ht
    have hmid : (r.segment u (color u) k).1 = 1 := hs.symm
    have hnext : (r.link u (color u) k.succ).1 = 1 := ht.symm.trans hmid
    exact ⟨Prod.ext hmid ((r.segment_bound u (color u) k).blue_zero hmid),
      Prod.ext hnext ((r.link_bound u (color u) k.succ).blue_zero hnext)⟩
  have links (u : Fin n) (j : Fin (n + 1)) : r.link u (color u) j = redUnit := by
    induction j using Fin.induction with
    | zero => exact Prod.ext (hc u) ((r.link_bound u (color u) 0).blue_zero (hc u))
    | succ k ih => exact (propagate u k ih).2
  have noEntry (u k : Fin n) : r.enter u (color u) k = 0 := by
    have he := r.segment_start u (color u) k
    rw [links, (propagate u k (links u k.castSucc)).1] at he
    exact add_left_cancel (he.trans (add_zero redUnit).symm)
  refine ⟨color, ?_⟩
  intro k u v hk heq
  have h := r.check_start (color u) k
  rw [r.bypass_support _ _ (by simp [hk]), add_zero, sum_endpoints (hd k u v hk)] at h
  · rw [noEntry u k, heq, noEntry v k, add_zero] at h
    have := congrArg Prod.snd h
    change (0 : ℤ) = 1 at this
    omega
  · intro w hwu hwv
    exact r.enter_support w _ _ (by simp [hk, AtEndpoint, hwu, hwv])

private def chosenEndpoint {n : ℕ} (color : Fin n → Color)
    (e : Option (Fin n × Fin n)) (c : Color) : Option (Fin n) :=
  e.map fun (u, v) => if color u = c then v else u

private theorem chosenEndpoint_spec {n : ℕ} {checks : Checks n}
    {color : Fin n → Color} (hp : Proper checks color) {k u : Fin n} {c : Color}
    (h : chosenEndpoint color (checks k) c = some u) :
    AtEndpoint (checks k) u ∧ color u ≠ c := by
  cases hk : checks k with
  | none => simp [hk, chosenEndpoint] at h
  | some e =>
    obtain ⟨v, w⟩ := e
    by_cases hv : color v = c
    · simp only [hk, chosenEndpoint, Option.map_some, hv, ↓reduceIte, Option.some.injEq] at h
      subst u
      exact ⟨by simp [AtEndpoint], fun hw => hp k v w hk (hv.trans hw.symm)⟩
    · simp only [hk, chosenEndpoint, Option.map_some, hv, ↓reduceIte, Option.some.injEq] at h
      subst u
      exact ⟨by simp [AtEndpoint], hv⟩

private def redTrack {n : ℕ} (color : Fin n → Color) (u : Fin n) (c : Color) : Amount :=
  if color u = c then redUnit else 0

private def blueTrack {n : ℕ} (checks : Checks n) (color : Fin n → Color)
    (u : Fin n) (c : Color) (k : Fin n) : Amount :=
  if chosenEndpoint color (checks k) c = some u then blueUnit else 0

private def route {n : ℕ} {checks : Checks n} {color : Fin n → Color}
    (hp : Proper checks color) : Routing checks where
  link u c _ := redTrack color u c
  segment u c k := redTrack color u c + blueTrack checks color u c k
  enter := blueTrack checks color
  leave := blueTrack checks color
  bypass c k := if checks k = none then blueUnit else 0
  link_bound u c _ := by
    unfold redTrack
    split <;> decide +revert
  segment_bound u c k := by
    unfold blueTrack
    split
    · rename_i h
      rw [redTrack, ite_eq_right (chosenEndpoint_spec hp h).2, zero_add]
      decide
    · rw [add_zero]
      unfold redTrack
      split <;> decide +revert
  enter_bound u c k := by
    unfold blueTrack
    split <;> decide +revert
  leave_bound u c k := by
    unfold blueTrack
    split <;> decide +revert
  enter_support u c k h := ite_eq_right (fun he => h (chosenEndpoint_spec hp he).1)
  leave_support u c k h := ite_eq_right (fun he => h (chosenEndpoint_spec hp he).1)
  bypass_support _ _ h := ite_eq_right h
  fork u := by simp [redTrack, Finset.sum_ite_eq]
  merge u := by simp [redTrack, Finset.sum_ite_eq]
  segment_start _ _ _ := rfl
  segment_end _ _ _ := rfl
  check_start c k := by
    cases hk : checks k with
    | none => simp [blueTrack, chosenEndpoint, hk]
    | some e =>
      obtain ⟨u, v⟩ := e
      simp [blueTrack, chosenEndpoint, hk, Finset.sum_ite_eq]
  check_end c k := by
    cases hk : checks k with
    | none => simp [blueTrack, chosenEndpoint, hk]
    | some e =>
      obtain ⟨u, v⟩ := e
      simp [blueTrack, chosenEndpoint, hk, Finset.sum_ite_eq]

open MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlow
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted

private structure Network where
  size : ℕ
  arcs : List (Fin size × Fin size)
  nodup : arcs.Nodup
  oriented : ∀ u v, (u, v) ∈ arcs → (v, u) ∉ arcs
  redSource : Fin size
  redSink : Fin size
  blueSource : Fin size
  blueSink : Fin size
  redDemand : ℕ
  blueDemand : ℕ
  redDemand_pos : 0 < redDemand
  blueDemand_pos : 0 < blueDemand

private abbrev Network.instanceOf (G : Network) : UndirectedTwoCommodityIntegralFlowInstance :=
  (G.size, G.arcs.map (fun (u, v) => (u.val, v.val, 1)),
    (G.redSource.val, G.redSink.val, G.redDemand),
    (G.blueSource.val, G.blueSink.val, G.blueDemand))

private def Network.HasEdge (G : Network) (u v : Fin G.size) : Prop :=
  (u, v) ∈ G.arcs ∨ (v, u) ∈ G.arcs

private theorem Network.endpoints_iff (G : Network) (u v : Fin G.size) :
    (u.val, v.val) ∈ endpoints G.instanceOf ↔ (u, v) ∈ G.arcs := by
  simp only [endpoints, List.map_map, Function.comp_def, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, h, hab⟩
    obtain ⟨ha, hb⟩ := Prod.mk.inj hab
    exact (Prod.ext (Fin.ext ha) (Fin.ext hb) : (a, b) = (u, v)) ▸ h
  · intro h
    exact ⟨(u, v), h, rfl⟩

private theorem Network.wellFormed (G : Network) : UnitWellFormed G.instanceOf := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ⟨G.redSource.isLt, G.redSink.isLt, G.redDemand_pos⟩,
    ⟨G.blueSource.isLt, G.blueSink.isLt, G.blueDemand_pos⟩⟩, ?_⟩
  · change (G.arcs.map (fun (u, v) => (u.val, v.val, 1)) |>.map
      (fun e => (e.1, e.2.1))).Nodup
    rw [List.map_map]
    apply G.nodup.map
    intro ⟨a, b⟩ ⟨u, v⟩ h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  · intro e he
    simp only [endpoints, List.map_map, Function.comp_def, List.mem_map] at he
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := he
    refine ⟨u.isLt, v.isLt, ?_, fun h => G.oriented u v huv ((G.endpoints_iff v u).mp h)⟩
    intro he
    have eq : u = v := Fin.ext he
    subst v
    exact G.oriented u u huv huv
  · intro e he
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp he
    exact Nat.zero_lt_one
  · intro e he
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp he
    rfl

private theorem Network.capacity_eq (G : Network) (u v : Fin G.size)
    [Decidable (G.HasEdge u v)] :
    capacity G.instanceOf u v = if G.HasEdge u v then 1 else 0 := by
  let matching : ℕ × ℕ × ℕ → Bool := fun e =>
    decide ((e.1 = u.val ∧ e.2.1 = v.val) ∨ (e.1 = v.val ∧ e.2.1 = u.val))
  let records := G.arcs.map fun (a, b) => (a.val, b.val, 1)
  have hr : ∀ e ∈ records, e.2.2 = 1 := by
    intro e he
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp he
    rfl
  have hm : (∃ e ∈ records, matching e = true) ↔ G.HasEdge u v := by
    constructor
    · rintro ⟨e, he, h⟩
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp he
      change decide ((a.val = u.val ∧ b.val = v.val) ∨
        (a.val = v.val ∧ b.val = u.val)) = true at h
      rcases of_decide_eq_true h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl (by simpa only [Fin.ext ha, Fin.ext hb] using hab)
      · exact Or.inr (by simpa only [Fin.ext ha, Fin.ext hb] using hab)
    · rintro (h | h)
      · exact ⟨(u.val, v.val, 1), List.mem_map.mpr ⟨(u, v), h, rfl⟩, by simp [matching]⟩
      · exact ⟨(v.val, u.val, 1), List.mem_map.mpr ⟨(v, u), h, rfl⟩, by simp [matching]⟩
  change ((records.find? matching).map fun e => e.2.2).getD 0 = _
  cases h : records.find? matching with
  | none =>
    have hn : ¬ G.HasEdge u v := by
      rintro he
      obtain ⟨e, he, ht⟩ := hm.mpr he
      simpa [ht] using (List.find?_eq_none.mp h e he)
    simp [hn]
  | some e =>
    have he := List.mem_of_find?_eq_some h
    have ht := List.find?_some h
    simp [hm.mp ⟨e, he, ht⟩, hr e he]

private theorem Network.adj_iff (G : Network) (u v : Fin G.size) :
    (Graph G.instanceOf).Adj u v ↔ G.HasEdge u v := by
  change (SimpleGraph.fromRel
    (fun (a b : Fin G.size) => (a.val, b.val) ∈ endpoints G.instanceOf)).Adj u v ↔ _
  simp only [SimpleGraph.fromRel_adj, G.endpoints_iff]
  refine ⟨fun h => h.2, ?_⟩
  intro h
  refine ⟨?_, h⟩
  rintro rfl
  obtain hl | hl := h <;> exact G.oriented _ _ hl hl

private def divergence {V : Type*} [Fintype V] (a : V → V → Amount) (v : V) : Amount :=
  (∑ w, a w v) - ∑ w, a v w

private structure SignedRouting (G : Network) where
  amount : Fin G.size → Fin G.size → Amount
  support : ∀ u v, (u, v) ∉ G.arcs → amount u v = 0
  bound : ∀ u v, EdgeBound (amount u v)
  red_balance : ∀ v, v ≠ G.redSource → v ≠ G.redSink → (divergence amount v).1 = 0
  blue_balance : ∀ v, v ≠ G.blueSource → v ≠ G.blueSink → (divergence amount v).2 = 0
  red_delivered : (G.redDemand : ℤ) ≤ (divergence amount G.redSink).1
  blue_delivered : (G.blueDemand : ℤ) ≤ (divergence amount G.blueSink).2

private theorem divergence_total {V : Type*} [Fintype V] (a : V → V → Amount) :
    ∑ v, divergence a v = 0 := by
  simp only [divergence, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun v w => a w v), sub_self]

private theorem signed_diff_sum {V : Type*} [Fintype V]
    {a : V → V → Amount} {f g : V → V → ℕ}
    (h : ∀ u v, a u v - a v u = ((f u v : ℤ) - f v u, (g u v : ℤ) - g v u))
    (v : V) :
    divergence a v =
      ((∑ w, (f w v : ℤ)) - ∑ w, (f v w : ℤ),
        (∑ w, (g w v : ℤ)) - ∑ w, (g v w : ℤ)) := by
  rw [divergence, ← Finset.sum_sub_distrib]
  apply Prod.ext
  · simp only [h, Prod.fst_sum, Finset.sum_sub_distrib]
  · simp only [h, Prod.snd_sum, Finset.sum_sub_distrib]

private theorem Network.signed_of_feasible (G : Network)
    (h : UndirectedTwoCommodityIntegralFlowFeasible G.instanceOf) :
    Nonempty (SignedRouting G) := by
  classical
  obtain ⟨f, g, hj, ⟨_, _, hf, hfval⟩, ⟨_, _, hg, hgval⟩⟩ := h
  let a (u v : Fin G.size) : Amount :=
    if (u, v) ∈ G.arcs then ((f u v : ℤ) - f v u, (g u v : ℤ) - g v u) else 0
  have hcap (u v : Fin G.size) :
      f u v + f v u + g u v + g v u ≤ (if G.HasEdge u v then 1 else 0) := by
    by_cases he : G.HasEdge u v
    · simpa [G.capacity_eq u v, he] using hj u v ((G.adj_iff u v).mpr he)
    · have he' : ¬ G.HasEdge v u := fun hs => he (hs.elim Or.inr Or.inl)
      have f₁ := hf.2.1 u v
      have f₂ := hf.2.1 v u
      have g₁ := hg.2.1 u v
      have g₂ := hg.2.1 v u
      simp only [G.capacity_eq, ite_eq_right he, ite_eq_right he', Nat.cast_zero] at f₁ f₂ g₁ g₂
      have hf₁ : f u v ≤ 0 := by exact_mod_cast f₁
      have hf₂ : f v u ≤ 0 := by exact_mod_cast f₂
      have hg₁ : g u v ≤ 0 := by exact_mod_cast g₁
      have hg₂ : g v u ≤ 0 := by exact_mod_cast g₂
      simp only [ite_eq_right he]
      omega
  have ha (u v : Fin G.size) :
      a u v - a v u = ((f u v : ℤ) - f v u, (g u v : ℤ) - g v u) := by
    by_cases h₁ : (u, v) ∈ G.arcs
    · simp [a, h₁, G.oriented u v h₁]
    by_cases h₂ : (v, u) ∈ G.arcs
    · simp [a, h₁, h₂, sub_eq_add_neg]
    · have hz := hcap u v
      simp only [Network.HasEdge, h₁, h₂, or_self, ite_false] at hz
      simp only [a, h₁, h₂, ite_false, sub_self, Prod.ext_iff]
      change (0 : ℤ) = (f u v : ℤ) - f v u ∧ (0 : ℤ) = (g u v : ℤ) - g v u
      omega
  refine ⟨⟨a, fun u v h => ite_eq_right h, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u v
    by_cases h : (u, v) ∈ G.arcs
    · have hc := hcap u v
      rw [ite_eq_left (show G.HasEdge u v from Or.inl h)] at hc
      simp only [a, ite_eq_left h, EdgeBound]
      omega
    · simpa only [a, ite_eq_right h] using (by decide : EdgeBound 0)
  · intro v hs ht
    rw [signed_diff_sum ha]
    have hEq := hf.2.2 v hs ht
    apply sub_eq_zero.mpr
    dsimp only at hEq
    exact_mod_cast hEq
  · intro v hs ht
    rw [signed_diff_sum ha]
    have hEq := hg.2.2 v hs ht
    apply sub_eq_zero.mpr
    dsimp only at hEq
    exact_mod_cast hEq
  · rw [signed_diff_sum ha]
    exact_mod_cast hfval
  · rw [signed_diff_sum ha]
    exact_mod_cast hgval

private theorem Network.feasible_of_signed (G : Network) (r : SignedRouting G) :
    UndirectedTwoCommodityIntegralFlowFeasible G.instanceOf := by
  classical
  let a (u v : Fin G.size) := r.amount u v - r.amount v u
  let f (u v : Fin G.size) := (a u v).1.toNat
  let g (u v : Fin G.size) := (a u v).2.toNat
  have hd (u v : Fin G.size) : a v u = -a u v := by
    simp [a, neg_sub]
  have hdiff (u v : Fin G.size) :
      a u v = ((f u v : ℤ) - f v u, (g u v : ℤ) - g v u) := by
    apply Prod.ext
    · simp only [f, hd u v, Prod.fst_neg]
      omega
    · simp only [g, hd u v, Prod.snd_neg]
      omega
  have hb (u v : Fin G.size) : EdgeBound (a u v) := by
    by_cases he : (u, v) ∈ G.arcs
    · simpa [a, r.support _ _ (G.oriented u v he)] using r.bound u v
    · have hr := r.bound v u
      change EdgeBound (r.amount u v - r.amount v u)
      rw [r.support u v he, zero_sub]
      simp only [EdgeBound, Prod.fst_neg, Prod.snd_neg] at hr ⊢
      omega
  have hc (u v : Fin G.size) :
      f u v + f v u + g u v + g v u ≤ capacity G.instanceOf u v := by
    rw [G.capacity_eq]
    by_cases he : G.HasEdge u v
    · have hab := hb u v
      simp only [EdgeBound] at hab
      simp only [ite_eq_left he, f, g, hd u v, Prod.fst_neg, Prod.snd_neg]
      omega
    · have hn₁ : (u, v) ∉ G.arcs := fun h => he (Or.inl h)
      have hn₂ : (v, u) ∉ G.arcs := fun h => he (Or.inr h)
      simp [he, f, g, a, r.support _ _ hn₁, r.support _ _ hn₂]
  have hdiv v := signed_diff_sum hdiff v
  refine ⟨f, g, fun u v _ => hc u v, ?_, ?_⟩
  · refine ⟨G.redSource.isLt, G.redSink.isLt,
      ⟨fun _ _ => Nat.cast_nonneg _, fun u v => ?_, fun v hs ht => ?_⟩, ?_⟩
    · have h := hc u v
      have hf : f u v ≤ capacity G.instanceOf u v := by omega
      change (f u v : ℝ) ≤ (capacity G.instanceOf u v : ℝ)
      exact_mod_cast hf
    · have h := r.red_balance v hs ht
      rw [hdiv] at h
      dsimp only
      exact_mod_cast sub_eq_zero.mp h
    · have h := r.red_delivered
      rw [hdiv] at h
      exact_mod_cast h
  · refine ⟨G.blueSource.isLt, G.blueSink.isLt,
      ⟨fun _ _ => Nat.cast_nonneg _, fun u v => ?_, fun v hs ht => ?_⟩, ?_⟩
    · have h := hc u v
      have hg : g u v ≤ capacity G.instanceOf u v := by omega
      change (g u v : ℝ) ≤ (capacity G.instanceOf u v : ℝ)
      exact_mod_cast hg
    · have h := r.blue_balance v hs ht
      rw [hdiv] at h
      dsimp only
      exact_mod_cast sub_eq_zero.mp h
    · have h := r.blue_delivered
      rw [hdiv] at h
      exact_mod_cast h

private abbrev Vertex (n : ℕ) :=
  Fin 4 ⊕ (Fin n × Fin 2) ⊕ (Fin n × Color × Fin n × Fin 2) ⊕ (Color × Fin n × Fin 2)

private abbrev Slot (n : ℕ) :=
  (Fin n × Fin 2) ⊕ (Color × Fin n × Fin 2) ⊕ (Fin n × Color × Fin (n + 1)) ⊕
    (Fin n × Color × Fin n) ⊕ (Fin n × Color × Fin n × Fin 2) ⊕ (Color × Fin n)

namespace Vertex

@[match_pattern] private abbrev terminal {n : ℕ} (p : Fin 4) : Vertex n := .inl p

@[match_pattern] private abbrev fork {n : ℕ} (u : Fin n) (s : Fin 2) : Vertex n :=
  .inr (.inl (u, s))

@[match_pattern] private abbrev track {n : ℕ} (u : Fin n) (c : Color) (k : Fin n) (s : Fin 2) :
    Vertex n := .inr (.inr (.inl (u, c, k, s)))

@[match_pattern] private abbrev check {n : ℕ} (c : Color) (k : Fin n) (s : Fin 2) :
    Vertex n := .inr (.inr (.inr (c, k, s)))

end Vertex

namespace Slot

@[match_pattern] private abbrev red {n : ℕ} (u : Fin n) (s : Fin 2) : Slot n :=
  .inl (u, s)

@[match_pattern] private abbrev blue {n : ℕ} (c : Color) (k : Fin n) (s : Fin 2) : Slot n :=
  .inr (.inl (c, k, s))

@[match_pattern] private abbrev link {n : ℕ} (u : Fin n) (c : Color) (k : Fin (n + 1)) :
    Slot n := .inr (.inr (.inl (u, c, k)))

@[match_pattern] private abbrev segment {n : ℕ} (u : Fin n) (c : Color) (k : Fin n) :
    Slot n := .inr (.inr (.inr (.inl (u, c, k))))

@[match_pattern] private abbrev branch {n : ℕ} (u : Fin n) (c : Color) (k : Fin n) (s : Fin 2) :
    Slot n := .inr (.inr (.inr (.inr (.inl (u, c, k, s)))))

@[match_pattern] private abbrev bypass {n : ℕ} (c : Color) (k : Fin n) : Slot n :=
  .inr (.inr (.inr (.inr (.inr (c, k)))))

end Slot

private def linkTail {n : ℕ} (u : Fin n) (c : Color) (k : Fin (n + 1)) : Vertex n :=
  if h : k.val = 0 then .fork u 0 else .track u c ⟨k.val - 1, by omega⟩ 1

private def linkHead {n : ℕ} (u : Fin n) (c : Color) (k : Fin (n + 1)) : Vertex n :=
  if h : k.val < n then .track u c ⟨k.val, h⟩ 0 else .fork u 1

private def tail {n : ℕ} : Slot n → Vertex n
  | .red u s => if s = 0 then .terminal 0 else .fork u 1
  | .blue c k s => if s = 0 then .terminal 2 else .check c k 1
  | .link u c k => linkTail u c k
  | .segment u c k => .track u c k 0
  | .branch u c k s => if s = 0 then .check c k 0 else .track u c k 1
  | .bypass c k => .check c k 0

private def head {n : ℕ} : Slot n → Vertex n
  | .red u s => if s = 0 then .fork u 0 else .terminal 1
  | .blue c k s => if s = 0 then .check c k 0 else .terminal 3
  | .link u c k => linkHead u c k
  | .segment u c k => .track u c k 1
  | .branch u c k s => if s = 0 then .track u c k 0 else .check c k 1
  | .bypass c k => .check c k 1

private def Active {n : ℕ} (checks : Checks n) : Slot n → Prop
  | .branch u _ k _ => AtEndpoint (checks k) u
  | .bypass _ k => checks k = none
  | _ => True

private instance instDecidableAtEndpoint {n : ℕ} (e : Option (Fin n × Fin n)) (u : Fin n) :
    Decidable (AtEndpoint e u) := by
  cases e with
  | none => exact isFalse id
  | some a => exact inferInstanceAs (Decidable (u = a.1 ∨ u = a.2))

private instance instDecidableActive {n : ℕ} (checks : Checks n) (a : Slot n) :
    Decidable (Active checks a) := by
  rcases a with a | a | a | a | a | a
  · exact isTrue trivial
  · exact isTrue trivial
  · exact isTrue trivial
  · exact isTrue trivial
  · exact inferInstanceAs (Decidable (AtEndpoint (checks a.2.2.1) a.1))
  · exact inferInstanceAs (Decidable (checks a.2 = none))

private def rank {n : ℕ} : Vertex n → ℕ
  | .terminal s => if s = 0 ∨ s = 2 then 0 else 2 * n + 3
  | .fork _ s | .check _ _ s => if s = 0 then 1 else 2 * n + 2
  | .track _ _ k s => 2 * k.val + s.val + 2

private theorem rank_increases {n : ℕ} (e : Slot n) : rank (tail e) < rank (head e) := by
  rcases e with ⟨u, s⟩ | ⟨c, k, s⟩ | ⟨u, c, k⟩ | ⟨u, c, k⟩ | ⟨u, c, k, s⟩ | ⟨c, k⟩
  · fin_cases s <;> simp [tail, head, rank]
  · fin_cases s <;> simp [tail, head, rank]
  · change rank (linkTail u c k) < rank (linkHead u c k)
    by_cases hz : k.val = 0 <;> by_cases hk : k.val < n <;>
      simp [linkTail, linkHead, hz, hk, Nat.zero_lt_of_lt u.isLt, rank] <;> omega
  · simp [tail, head, rank]
  · fin_cases s <;> simp [tail, head, rank]
    omega
  · simp [tail, head, rank]

private def recoverSlot {n : ℕ} : Vertex n × Vertex n → Option (Slot n)
  | (.terminal _, .fork u _) => some (.red u 0)
  | (.fork u _, .terminal _) => some (.red u 1)
  | (.terminal _, .check c k _) => some (.blue c k 0)
  | (.check c k _, .terminal _) => some (.blue c k 1)
  | (.fork u _, .track _ c _ _) => some (.link u c 0)
  | (.track u c k _, .fork _ _) => some (.link u c k.succ)
  | (.track u c k s, .track _ _ _ _) =>
    some (if s = 0 then .segment u c k else .link u c k.succ)
  | (.check c k _, .track u _ _ _) => some (.branch u c k 0)
  | (.track u c k _, .check _ _ _) => some (.branch u c k 1)
  | (.check c k _, .check _ _ _) => some (.bypass c k)
  | _ => none

private theorem recoverSlot_eq {n : ℕ} (e : Slot n) : recoverSlot (tail e, head e) = some e := by
  rcases e with ⟨u, s⟩ | ⟨c, k, s⟩ | ⟨u, c, k⟩ | ⟨u, c, k⟩ | ⟨u, c, k, s⟩ | ⟨c, k⟩
  · fin_cases s <;> simp [tail, head, recoverSlot]
  · fin_cases s <;> simp [tail, head, recoverSlot]
  · by_cases h : k.val = 0
    · have hk : k = 0 := Fin.ext h
      subst k
      simp [tail, head, linkTail, linkHead, recoverSlot,
        Nat.zero_lt_of_lt u.isLt]
    · have hk : (⟨k.val - 1, by omega⟩ : Fin n).succ = k := Fin.ext (by simp; omega)
      simp only [tail, head, linkTail, linkHead, dite_eq_right h]
      split <;> simp [recoverSlot, hk]
  · simp [tail, head, recoverSlot]
  · fin_cases s <;> simp [tail, head, recoverSlot]
  · simp [tail, head, recoverSlot]

private theorem slots_injective {n : ℕ} : Function.Injective
    (fun e : Slot n => (tail e, head e)) := by
  intro e f h
  exact Option.some.inj (by simpa only [recoverSlot_eq] using congrArg recoverSlot h)

private def vertexSize (n : ℕ) : ℕ := 4 + (n * 2 + (n * (3 * (n * 2)) + 3 * (n * 2)))

private def vertexNumber (n : ℕ) : Vertex n ≃ Fin (vertexSize n) :=
  Equiv.sumCongr (.refl _) (Equiv.sumCongr finProdFinEquiv
    (Equiv.sumCongr
      ((Equiv.prodCongr (.refl _) ((Equiv.prodCongr (.refl _) finProdFinEquiv).trans
        finProdFinEquiv)).trans finProdFinEquiv)
      ((Equiv.prodCongr (.refl _) finProdFinEquiv).trans finProdFinEquiv)))
    |>.trans ((Equiv.sumCongr (.refl _) ((Equiv.sumCongr (.refl _) finSumFinEquiv).trans
      finSumFinEquiv)).trans finSumFinEquiv)

private def grid {A B : Type*} (xs : List A) (ys : List B) : List (A × B) :=
  xs.flatMap fun a => ys.map (fun b => (a, b))

private theorem mem_grid {A B : Type*} {xs : List A} {ys : List B} {a : A} {b : B} :
    (a, b) ∈ grid xs ys ↔ a ∈ xs ∧ b ∈ ys := by
  simp [grid]

private theorem grid_nodup {A B : Type*} {xs : List A} {ys : List B}
    (hx : xs.Nodup) (hy : ys.Nodup) : (grid xs ys).Nodup := by
  rw [grid, List.nodup_flatMap]
  refine ⟨fun a _ => hy.map (fun _ _ h => congrArg Prod.snd h), ?_⟩
  apply hx.imp
  intro a b hab e ha hb
  rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
  rcases List.mem_map.mp hb with ⟨y, _, h⟩
  exact hab (congrArg Prod.fst h).symm

private def orderedSum {A B : Type*} (xs : List A) (ys : List B) : List (A ⊕ B) :=
  xs.map Sum.inl ++ ys.map Sum.inr

private theorem orderedSum_nodup {A B : Type*} {xs : List A} {ys : List B}
    (hx : xs.Nodup) (hy : ys.Nodup) : (orderedSum xs ys).Nodup := by
  rw [orderedSum, List.nodup_append]
  exact ⟨hx.map Sum.inl_injective, hy.map Sum.inr_injective, by simp⟩

private def slots (n : ℕ) : List (Slot n) :=
  let vars := List.finRange n
  let phases := List.finRange 2
  let tests := grid (List.finRange 3) vars
  orderedSum (grid vars phases) (orderedSum (grid (List.finRange 3) (grid vars phases))
    (orderedSum (grid vars (grid (List.finRange 3) (List.finRange (n + 1))))
      (orderedSum (grid vars tests)
        (orderedSum (grid vars (grid (List.finRange 3) (grid vars phases))) tests))))

private theorem slots_nodup (n : ℕ) : (slots n).Nodup := by
  unfold slots
  repeat' first | apply orderedSum_nodup | apply grid_nodup | apply List.nodup_finRange

private theorem mem_slots {n : ℕ} (e : Slot n) : e ∈ slots n := by
  rcases e with ⟨u, s⟩ | ⟨c, k, s⟩ | ⟨u, c, k⟩ | ⟨u, c, k⟩ | ⟨u, c, k, s⟩ | ⟨c, k⟩ <;>
    simp [slots, orderedSum, mem_grid]

private def arcs {n : ℕ} (checks : Checks n) : List (Fin (vertexSize n) × Fin (vertexSize n)) :=
  ((slots n).filter (fun e => decide (Active checks e))).map
    fun e => (vertexNumber n (tail e), vertexNumber n (head e))

private theorem mem_arcs {n : ℕ} {checks : Checks n} {u v : Fin (vertexSize n)} :
    (u, v) ∈ arcs checks ↔
      ∃ e, Active checks e ∧ vertexNumber n (tail e) = u ∧ vertexNumber n (head e) = v := by
  simp [arcs, mem_slots]

private abbrev network (n : ℕ) (hn : 0 < n) (checks : Checks n) : Network where
  size := vertexSize n
  arcs := arcs checks
  nodup := by
    apply ((slots_nodup n).filter _).map
    intro e f h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact slots_injective (Prod.ext ((vertexNumber n).injective h₁)
      ((vertexNumber n).injective h₂))
  oriented := by
    intro u v h₁ h₂
    obtain ⟨a, _, hta, hha⟩ := mem_arcs.mp h₁
    obtain ⟨b, _, htb, hhb⟩ := mem_arcs.mp h₂
    have ht := (vertexNumber n).injective (hta.trans hhb.symm)
    have hh := (vertexNumber n).injective (hha.trans htb.symm)
    have ha := rank_increases a
    have hb := rank_increases b
    rw [ht, hh] at ha
    omega
  redSource := vertexNumber n (.terminal 0)
  redSink := vertexNumber n (.terminal 1)
  blueSource := vertexNumber n (.terminal 2)
  blueSink := vertexNumber n (.terminal 3)
  redDemand := n
  blueDemand := 3 * n
  redDemand_pos := hn
  blueDemand_pos := by omega

private def pinNet {n : ℕ} (z : Slot n → Amount) (v : Vertex n) : Amount :=
  (∑ a, if head a = v then z a else 0) - ∑ a, if tail a = v then z a else 0

private def install {n : ℕ} (z : Slot n → Amount)
    (u v : Fin (vertexSize n)) : Amount :=
  ∑ e, if vertexNumber n (tail e) = u ∧ vertexNumber n (head e) = v then z e else 0

private theorem install_slot {n : ℕ} (z : Slot n → Amount) (e : Slot n) :
    install z (vertexNumber n (tail e)) (vertexNumber n (head e)) = z e := by
  unfold install
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ hf
    apply ite_eq_right
    rintro ⟨ht, hh⟩
    exact hf (slots_injective (Prod.ext ((vertexNumber n).injective ht)
      ((vertexNumber n).injective hh)))
  · simp

private theorem install_support {n : ℕ} {checks : Checks n} {z : Slot n → Amount}
    (hz : ∀ e, ¬ Active checks e → z e = 0) {u v : Fin (vertexSize n)}
    (h : (u, v) ∉ arcs checks) : install z u v = 0 := by
  unfold install
  apply Finset.sum_eq_zero
  intro e _
  split
  · rename_i he
    exact hz e (fun ha => h (mem_arcs.mpr ⟨e, ha, he.1, he.2⟩))
  · rfl

private theorem install_bound {n : ℕ} {checks : Checks n} {z : Slot n → Amount}
    (hz : ∀ e, ¬ Active checks e → z e = 0) (hb : ∀ e, EdgeBound (z e))
    (u v : Fin (vertexSize n)) : EdgeBound (install z u v) := by
  by_cases h : (u, v) ∈ arcs checks
  · obtain ⟨e, _, rfl, rfl⟩ := mem_arcs.mp h
    simpa only [install_slot] using hb e
  · rw [install_support hz h]
    decide

private theorem install_recover {n : ℕ} {checks : Checks n}
    {a : Fin (vertexSize n) → Fin (vertexSize n) → Amount}
    (h : ∀ u v, (u, v) ∉ arcs checks → a u v = 0) :
    install (fun e => a (vertexNumber n (tail e)) (vertexNumber n (head e))) = a := by
  funext u v
  by_cases he : (u, v) ∈ arcs checks
  · obtain ⟨e, _, rfl, rfl⟩ := mem_arcs.mp he
    exact install_slot _ e
  · rw [h u v he, install_support (checks := checks) (fun e hn => h _ _ ?_) he]
    intro hm
    obtain ⟨f, hf, ht, hh⟩ := mem_arcs.mp hm
    exact hn (slots_injective (Prod.ext ((vertexNumber n).injective ht)
      ((vertexNumber n).injective hh)) ▸ hf)

private theorem install_net {n : ℕ} (z : Slot n → Amount) (v : Vertex n) :
    divergence (install z) (vertexNumber n v) = pinNet z v := by
  unfold divergence install pinNet
  rw [Finset.sum_comm, Finset.sum_comm (f := fun w e =>
    if vertexNumber n (tail e) = vertexNumber n v ∧ vertexNumber n (head e) = w then z e else 0)]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    by_cases h : head e = v
    · simp [h, eq_comm]
    · simp [h]
  · apply Finset.sum_congr rfl
    intro e _
    by_cases h : tail e = v
    · simp [h, eq_comm]
    · simp [h]

private theorem sum_linkTail {n : ℕ} (z : Slot n → Amount)
    (u : Fin n) (c : Color) (v : Vertex n) :
    (∑ i, if linkTail u c i = v then z (.link u c i) else 0) =
      (if Vertex.fork u 0 = v then z (.link u c 0) else 0) +
        ∑ k : Fin n, if Vertex.track u c k 1 = v then z (.link u c k.succ) else 0 := by
  rw [Fin.sum_univ_succ]
  simp [linkTail]

private theorem sum_linkHead {n : ℕ} (z : Slot n → Amount)
    (u : Fin n) (c : Color) (v : Vertex n) :
    (∑ i, if linkHead u c i = v then z (.link u c i) else 0) =
      (∑ k : Fin n, if Vertex.track u c k 0 = v then z (.link u c k.castSucc) else 0) +
        (if Vertex.fork u 1 = v then z (.link u c (Fin.last n)) else 0) := by
  rw [Fin.sum_univ_castSucc]
  simp [linkHead]

-- Sum the six kinds of edges, with the contribution of the track links supplied separately.
private def slotTotal {n : ℕ} (f : Slot n → Amount) (links : Amount) : Amount :=
  (∑ u, ∑ s, f (.red u s)) + ((∑ c, ∑ k, ∑ s, f (.blue c k s)) +
    (links + ((∑ u, ∑ c, ∑ k, f (.segment u c k)) +
      ((∑ u, ∑ c, ∑ k, ∑ s, f (.branch u c k s)) + ∑ c, ∑ k, f (.bypass c k)))))

private theorem sum_slots {n : ℕ} (f : Slot n → Amount) (g : Fin n → Color → Amount)
    (hg : ∀ u c, (∑ i, f (.link u c i)) = g u c) :
    (∑ a, f a) = slotTotal f (∑ u, ∑ c, g u c) := by
  have heq : (∑ u, ∑ c, ∑ i, f (.link u c i)) = ∑ u, ∑ c, g u c :=
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun c _ => hg u c
  rw [← heq]
  simp only [slotTotal, Fintype.sum_sum_type, Fintype.sum_prod_type]

private theorem pinNet_parts {n : ℕ} (z : Slot n → Amount) (v : Vertex n) :
    pinNet z v =
      slotTotal (fun a => if head a = v then z a else 0)
        (∑ u, ∑ c, ((∑ k, if Vertex.track u c k 0 = v then z (.link u c k.castSucc) else 0) +
          (if Vertex.fork u 1 = v then z (.link u c (Fin.last n)) else 0))) -
      slotTotal (fun a => if tail a = v then z a else 0)
        (∑ u, ∑ c, ((if Vertex.fork u 0 = v then z (.link u c 0) else 0) +
          ∑ k, if Vertex.track u c k 1 = v then z (.link u c k.succ) else 0)) :=
  congrArg₂ (· - ·)
    (sum_slots (fun a => if head a = v then z a else 0) _ (fun u c => sum_linkHead z u c v))
    (sum_slots (fun a => if tail a = v then z a else 0) _ (fun u c => sum_linkTail z u c v))

private theorem pinNet_terminal {n : ℕ} (z : Slot n → Amount) :
    pinNet z (.terminal 0) = -(∑ u, z (.red u 0)) ∧
    pinNet z (.terminal 1) = ∑ u, z (.red u 1) ∧
    pinNet z (.terminal 2) = -(∑ c, ∑ k, z (.blue c k 0)) ∧
    pinNet z (.terminal 3) = ∑ c, ∑ k, z (.blue c k 1) := by
  simp [pinNet_parts, slotTotal, tail, head, Fin.sum_univ_two]

private theorem pinNet_fork {n : ℕ} (z : Slot n → Amount) (u : Fin n) :
    pinNet z (.fork u 0) = z (.red u 0) - ∑ c, z (.link u c 0) ∧
    pinNet z (.fork u 1) = (∑ c, z (.link u c (Fin.last n))) - z (.red u 1) := by
  simp [pinNet_parts, slotTotal, tail, head, Fin.sum_univ_two,
    Finset.sum_ite_irrel, Finset.sum_ite_eq']

private theorem pinNet_track {n : ℕ} (z : Slot n → Amount) (u : Fin n) (c : Color) (k : Fin n) :
    pinNet z (.track u c k 0) = z (.link u c k.castSucc) + z (.branch u c k 0) -
      z (.segment u c k) ∧
    pinNet z (.track u c k 1) = z (.segment u c k) -
      (z (.link u c k.succ) + z (.branch u c k 1)) := by
  simp [pinNet_parts, slotTotal, tail, head, Fin.sum_univ_two, ite_and,
    Finset.sum_ite_irrel, Finset.sum_ite_eq']

private theorem pinNet_check {n : ℕ} (z : Slot n → Amount) (c : Color) (k : Fin n) :
    pinNet z (.check c k 0) = z (.blue c k 0) -
      ((∑ u, z (.branch u c k 0)) + z (.bypass c k)) ∧
    pinNet z (.check c k 1) = (∑ u, z (.branch u c k 1)) + z (.bypass c k) -
      z (.blue c k 1) := by
  simp [pinNet_parts, slotTotal, tail, head, Fin.sum_univ_two, ite_and,
    Finset.sum_ite_irrel, Finset.sum_ite_eq']

private theorem source_value {V : Type*} [Fintype V]
    (a : V → V → Amount) (s t : V) (hst : s ≠ t)
    (f : Amount →+ ℤ)
    (hb : ∀ v, v ≠ s → v ≠ t → f (divergence a v) = 0) :
    f (divergence a s) + f (divergence a t) = 0 := by
  classical
  have hz : ∑ v, f (divergence a v) = 0 := by rw [← map_sum, divergence_total, map_zero]
  have he : (∑ v ∈ ({s, t} : Finset V), f (divergence a v)) =
      ∑ v, f (divergence a v) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact hb v hv.1 hv.2
  rwa [Finset.sum_pair hst, hz] at he

private theorem all_one {α : Type*} [Fintype α] (f : α → ℤ) (h : ∀ i, f i ≤ 1)
    (hs : (Fintype.card α : ℤ) ≤ ∑ i, f i) : ∀ i, f i = 1 := by
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have he : (∑ i, f i) = ∑ _ : α, (1 : ℤ) := by
    apply le_antisymm hu
    simpa using hs
  exact fun i => (Finset.sum_eq_sum_iff_of_le (fun j _ => h j)).mp he i (Finset.mem_univ _)

private theorem extract_routing {n : ℕ} {hn : 0 < n} {checks : Checks n}
    (r : SignedRouting (network n hn checks)) : Nonempty (Routing checks) := by
  let z (e : Slot n) :=
    r.amount (vertexNumber n (tail e)) (vertexNumber n (head e))
  have hzero (e : Slot n) (he : ¬ Active checks e) : z e = 0 := by
    apply r.support
    intro h
    obtain ⟨f, hf, ht, hh⟩ := mem_arcs.mp h
    exact he (slots_injective (Prod.ext ((vertexNumber n).injective ht)
      ((vertexNumber n).injective hh)) ▸ hf)
  have hnet (v : Vertex n) : divergence r.amount (vertexNumber n v) = pinNet z v := by
    rw [← install_recover r.support, install_net]
  have rb (v : Vertex n) (hs : v ≠ .terminal 0) (ht : v ≠ .terminal 1) :
      (pinNet z v).1 = 0 := by
    rw [← hnet]
    exact r.red_balance _ (fun h => hs ((vertexNumber n).injective h))
      (fun h => ht ((vertexNumber n).injective h))
  have bb (v : Vertex n) (hs : v ≠ .terminal 2) (ht : v ≠ .terminal 3) :
      (pinNet z v).2 = 0 := by
    rw [← hnet]
    exact r.blue_balance _ (fun h => hs ((vertexNumber n).injective h))
      (fun h => ht ((vertexNumber n).injective h))
  obtain ⟨hr0, hr1, hb0, hb1⟩ := pinNet_terminal z
  have rsource : (n : ℤ) ≤ ∑ u, (z (.red u 0)).1 := by
    have hs := source_value r.amount (vertexNumber n (.terminal 0))
      (vertexNumber n (.terminal 1)) (by simp) (AddMonoidHom.fst ℤ ℤ) r.red_balance
    have ht := r.red_delivered
    change (n : ℤ) ≤ (divergence r.amount (vertexNumber n (.terminal 1))).1 at ht
    change (divergence r.amount (vertexNumber n (.terminal 0))).1 +
      (divergence r.amount (vertexNumber n (.terminal 1))).1 = 0 at hs
    rw [hnet, hnet, hr0, hr1, Prod.fst_neg, Prod.fst_sum, Prod.fst_sum] at hs
    rw [hnet, hr1, Prod.fst_sum] at ht
    omega
  have bsource : (3 * n : ℤ) ≤ ∑ c, ∑ k, (z (.blue c k 0)).2 := by
    have hs := source_value r.amount (vertexNumber n (.terminal 2))
      (vertexNumber n (.terminal 3)) (by simp) (AddMonoidHom.snd ℤ ℤ) r.blue_balance
    have ht := r.blue_delivered
    change ((3 * n : ℕ) : ℤ) ≤ (divergence r.amount (vertexNumber n (.terminal 3))).2 at ht
    change (divergence r.amount (vertexNumber n (.terminal 2))).2 +
      (divergence r.amount (vertexNumber n (.terminal 3))).2 = 0 at hs
    simp only [hnet, hb0, hb1, Prod.snd_neg, Prod.snd_sum, Nat.cast_mul, Nat.cast_ofNat] at hs ht
    omega
  have rsink : (n : ℤ) ≤ ∑ u, (z (.red u 1)).1 := by
    have h := r.red_delivered
    change (n : ℤ) ≤ (divergence r.amount (vertexNumber n (.terminal 1))).1 at h
    simpa only [hnet, hr1, Prod.fst_sum] using h
  have bsink : (3 * n : ℤ) ≤ ∑ c, ∑ k, (z (.blue c k 1)).2 := by
    have h := r.blue_delivered
    change ((3 * n : ℕ) : ℤ) ≤ (divergence r.amount (vertexNumber n (.terminal 3))).2 at h
    simpa only [hnet, hb1, Prod.snd_sum, Nat.cast_mul, Nat.cast_ofNat] using h
  have hred (s : Fin 2) (u : Fin n) : z (.red u s) = redUnit := by
    have hp : (z (.red u s)).1 = 1 := by
      apply all_one (fun v => (z (.red v s)).1) (fun v => (r.bound _ _).2.1) _ u
      fin_cases s <;> simp [rsource, rsink]
    exact Prod.ext hp ((r.bound _ _).blue_zero hp)
  have hblue (s : Fin 2) (c : Color) (k : Fin n) : z (.blue c k s) = blueUnit := by
    have hp : (z (.blue c k s)).2 = 1 := by
      apply all_one (fun (p : Color × Fin n) => (z (.blue p.1 p.2 s)).2)
        (fun p => (r.bound _ _).2.2.2.1) _ (c, k)
      rw [Fintype.sum_prod_type]
      fin_cases s
      · simpa using bsource
      · simpa using bsink
    have h := (r.bound (vertexNumber n (tail (.blue c k s)))
      (vertexNumber n (head (.blue c k s)))).2.2.2.2
    change (z (.blue c k s)).1 = 0 ∨ (z (.blue c k s)).2 = 0 at h
    exact Prod.ext (h.resolve_right (by omega)) hp
  have balanced (v : Vertex n) (h : ∀ j, v ≠ .terminal j) : pinNet z v = 0 :=
    Prod.ext (rb v (h 0) (h 1)) (bb v (h 2) (h 3))
  refine ⟨{
    link u c k := z (.link u c k)
    segment u c k := z (.segment u c k)
    enter u c k := z (.branch u c k 0)
    leave u c k := z (.branch u c k 1)
    bypass c k := z (.bypass c k)
    link_bound _ _ _ := r.bound _ _
    segment_bound _ _ _ := r.bound _ _
    enter_bound _ _ _ := r.bound _ _
    leave_bound _ _ _ := r.bound _ _
    enter_support u c k h := hzero (.branch u c k 0) h
    leave_support u c k h := hzero (.branch u c k 1) h
    bypass_support c k h := hzero (.bypass c k) h
    fork u := ?_
    merge u := ?_
    segment_start u c k := ?_
    segment_end u c k := ?_
    check_start c k := ?_
    check_end c k := ?_ }⟩
  · have e := balanced (.fork u 0) (by simp)
    rwa [(pinNet_fork z u).1, hred, sub_eq_zero, eq_comm] at e
  · have e := balanced (.fork u 1) (by simp)
    rwa [(pinNet_fork z u).2, hred, sub_eq_zero] at e
  · have e := balanced (.track u c k 0) (by simp)
    rwa [(pinNet_track z u c k).1, sub_eq_zero] at e
  · have e := balanced (.track u c k 1) (by simp)
    rwa [(pinNet_track z u c k).2, sub_eq_zero] at e
  · have e := balanced (.check c k 0) (by simp)
    rwa [(pinNet_check z c k).1, hblue, sub_eq_zero, eq_comm] at e
  · have e := balanced (.check c k 1) (by simp)
    rwa [(pinNet_check z c k).2, hblue, sub_eq_zero] at e

private def amounts {n : ℕ} {checks : Checks n} (r : Routing checks) : Slot n → Amount
  | .red _ _ => redUnit
  | .blue _ _ _ => blueUnit
  | .link u c k => r.link u c k
  | .segment u c k => r.segment u c k
  | .branch u c k s => if s = 0 then r.enter u c k else r.leave u c k
  | .bypass c k => r.bypass c k

private def construct_signed {n : ℕ} {hn : 0 < n} {checks : Checks n} {color : Fin n → Color}
    (hp : Proper checks color) : SignedRouting (network n hn checks) := by
  let r := route hp
  let z := amounts r
  have support (e : Slot n) (h : ¬ Active checks e) : z e = 0 := by
    rcases e with _ | _ | _ | _ | ⟨u, c, k, s⟩ | ⟨c, k⟩
    · exact (h trivial).elim
    · exact (h trivial).elim
    · exact (h trivial).elim
    · exact (h trivial).elim
    · by_cases hs : s = 0
      · exact (ite_eq_left hs).trans (r.enter_support u c k h)
      · exact (ite_eq_right hs).trans (r.leave_support u c k h)
    · exact r.bypass_support c k h
  have bound (e : Slot n) : EdgeBound (z e) := by
    rcases e with _ | _ | ⟨u, c, k⟩ | ⟨u, c, k⟩ | ⟨u, c, k, s⟩ | ⟨c, k⟩
    · change EdgeBound redUnit
      decide
    · change EdgeBound blueUnit
      decide
    · exact r.link_bound u c k
    · exact r.segment_bound u c k
    · change EdgeBound (if s = 0 then r.enter u c k else r.leave u c k)
      split
      · exact r.enter_bound u c k
      · exact r.leave_bound u c k
    · change EdgeBound (if checks k = none then blueUnit else 0)
      split <;> decide +revert
  have nont (v : Vertex n) (hv : ∀ j, v ≠ .terminal j) : pinNet z v = 0 := by
    rcases v with j | ⟨u, s⟩ | ⟨u, c, k, s⟩ | ⟨c, k, s⟩
    · exact (hv j rfl).elim
    · fin_cases s
      · change pinNet z (.fork u 0) = 0
        rw [(pinNet_fork z u).1]
        simp only [z, amounts, r.fork, sub_self]
      · change pinNet z (.fork u 1) = 0
        rw [(pinNet_fork z u).2]
        simp only [z, amounts, r.merge, sub_self]
    · fin_cases s
      · change pinNet z (.track u c k 0) = 0
        rw [(pinNet_track z u c k).1]
        simp [z, amounts, r.segment_start]
      · change pinNet z (.track u c k 1) = 0
        rw [(pinNet_track z u c k).2]
        simp [z, amounts, r.segment_end]
    · fin_cases s
      · change pinNet z (.check c k 0) = 0
        rw [(pinNet_check z c k).1]
        simp [z, amounts, r.check_start]
      · change pinNet z (.check c k 1) = 0
        rw [(pinNet_check z c k).2]
        simp [z, amounts, r.check_end]
  obtain ⟨hr₀, hr₁, hb₀, hb₁⟩ := pinNet_terminal z
  refine ⟨install z, fun _ _ => install_support support, install_bound support bound,
    ?_, ?_, ?_, ?_⟩
  · intro v hs ht
    obtain ⟨w, rfl⟩ := (vertexNumber n).surjective v
    rw [install_net]
    rcases w with j | _ | _ | _
    · fin_cases j
      · exact (hs rfl).elim
      · exact (ht rfl).elim
      · simp [hb₀, z, amounts, blueUnit]
      · simp [hb₁, z, amounts, blueUnit]
    all_goals rw [nont _ (by simp)]; rfl
  · intro v hs ht
    obtain ⟨w, rfl⟩ := (vertexNumber n).surjective v
    rw [install_net]
    rcases w with j | _ | _ | _
    · fin_cases j
      · simp [hr₀, z, amounts, redUnit]
      · simp [hr₁, z, amounts, redUnit]
      · exact (hs rfl).elim
      · exact (ht rfl).elim
    all_goals rw [nont _ (by simp)]; rfl
  · change (n : ℤ) ≤ (divergence (install z) (vertexNumber n (.terminal 1))).1
    rw [install_net, hr₁]
    simp [z, amounts, redUnit]
  · change ((3 * n : ℕ) : ℤ) ≤ (divergence (install z) (vertexNumber n (.terminal 3))).2
    rw [install_net, hb₁]
    simp [z, amounts, blueUnit, mul_comm]

private theorem network_feasible {n : ℕ} (hn : 0 < n) (checks : Checks n)
    (hd : ∀ k u v, checks k = some (u, v) → u ≠ v) :
    UndirectedTwoCommodityIntegralFlowFeasible (network n hn checks).instanceOf ↔
      ∃ color, Proper checks color := by
  constructor
  · intro h
    obtain ⟨z⟩ := (network n hn checks).signed_of_feasible h
    obtain ⟨r⟩ := extract_routing z
    exact r.colorable hd
  · rintro ⟨color, hp⟩
    exact (network n hn checks).feasible_of_signed (construct_signed hp)

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polySize)

local notation "Bits" => List Bool

-- Each edge occupies one frame. Its two endpoint counts are unary payloads.
private def packInputEdge (e : ℕ × ℕ) : Bits :=
  delimit (List.replicate e.1 false) ++ true :: List.replicate e.2 false

private def parseStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, true => (0, [])
  | 0, false => (1, [])
  | 1, true => (1, [true, true, true, false])
  | 1, false => (2, [true, false, true, true])
  | _, true => (2, [true, false])
  | _, false => (1, [false])

private def edgeFrames : Bits → Bits := scan parseStep (fun _ => []) 0

private theorem scan_true (q : Fin 3) (out r : Bits)
    (h : parseStep q true = (q, out)) (j : ℕ) :
    scan parseStep (fun _ => []) q (List.replicate j true ++ r) =
      (List.replicate j out).flatten ++ scan parseStep (fun _ => []) q r := by
  induction j with
  | zero => simp
  | succ j ih => simp [List.replicate_succ, scan, h, ih, List.append_assoc]

private theorem edgeFrames_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    edgeFrames (encodeE n es) = (es.map (delimit ∘ packInputEdge)).flatten := by
  have aux : ∀ l, scan parseStep (fun _ => []) 1 (edgeBits l) =
      (l.map (delimit ∘ packInputEdge)).flatten := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      obtain ⟨u, v⟩ := e
      have hed : edgeBits ((u, v) :: l) =
          List.replicate u true ++ (false :: (List.replicate v true ++ false :: edgeBits l)) := by
        simp [edgeBits, List.append_assoc]
      rw [hed]
      clear hed
      rw [scan_true 1 [true, true, true, false] _ rfl]
      change (List.replicate u [true, true, true, false]).flatten ++
        ([true, false, true, true] ++ scan parseStep (fun _ => []) 2
          (List.replicate v true ++ false :: edgeBits l)) = _
      rw [scan_true 2 [true, false] _ rfl]
      change (List.replicate u [true, true, true, false]).flatten ++
        ([true, false, true, true] ++ ((List.replicate v [true, false]).flatten ++
          ([false] ++ scan parseStep (fun _ => []) 1 (edgeBits l)))) = _
      rw [ih]
      have h₁ : delimit (delimit (List.replicate u false) ++ true :: List.replicate v false) =
          (List.replicate u [true, true, true, false]).flatten ++
            ([true, false, true, true] ++
              ((List.replicate v [true, false]).flatten ++ [false])) := by
        have suffix (k : ℕ) : delimit (List.replicate k false) =
            (List.replicate k [true, false]).flatten ++ [false] := by
          induction k with
          | zero => rfl
          | succ k ihk => simp [List.replicate_succ, delimit, ihk]
        induction u with
        | zero =>
          change true :: false :: true :: true :: delimit (List.replicate v false) = _
          rw [suffix]
          rfl
        | succ u ihu =>
          simpa [List.replicate_succ, delimit, List.append_assoc] using
            congrArg (([true, true, true, false] : Bits) ++ ·) ihu
      simp [packInputEdge, h₁, List.append_assoc]
  rw [edgeFrames, encodeE_eq, scan_true 0 [] _ rfl]
  have h : (List.replicate n ([] : Bits)).flatten = [] := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  rw [h, List.nil_append]
  exact aux es

private def inputSize (x : Bits) : ℕ := x.length + 1

private def checkPayload (x : Bits) (k : ℕ) : Bits :=
  frameAt (bitEncode k) (edgeFrames x)

private def validPayload (x p : Bits) : Bool :=
  let left := (firstFrame p).length
  let right := (afterFrame p).tail.length
  let bound := inputSize x
  !p.isEmpty && (decide (left < bound) && (decide (right < bound) && !decide (left = right)))

private theorem validPayload_iff (x p : Bits) :
    validPayload x p = true ↔
      !p.isEmpty ∧ (firstFrame p).length < inputSize x ∧
        (afterFrame p).tail.length < inputSize x ∧
        (firstFrame p).length ≠ (afterFrame p).tail.length := by
  simp [validPayload]

private def readCheck (x : Bits) (p : Bits) : Option (Fin (inputSize x) × Fin (inputSize x)) :=
  if h : validPayload x p = true then
    some (⟨(firstFrame p).length, ((validPayload_iff x p).mp h).2.1⟩,
      ⟨(afterFrame p).tail.length, ((validPayload_iff x p).mp h).2.2.1⟩)
  else none

private def inputChecks (x : Bits) : Checks (inputSize x) :=
  fun k => readCheck x (checkPayload x k.val)

private theorem inputChecks_distinct (x : Bits) :
    ∀ k u v, inputChecks x k = some (u, v) → u ≠ v := by
  intro k u v h
  unfold inputChecks readCheck at h
  split at h
  · rename_i hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
    intro h
    exact ((validPayload_iff _ _).mp hp).2.2.2 (congrArg Fin.val h)
  · cases h

private theorem checkPayload_encode (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) :
    checkPayload (encodeE n es) k = ((es[k]?).map packInputEdge).getD [] := by
  unfold checkPayload frameAt
  rw [edgeFrames_encode, ← List.map_map, undelimitBlocks_flatten_delimit]
  simp [decode_encodeNat, List.getD_eq_getElem?_getD, List.getElem?_map]

private theorem inputSize_bounds (n : ℕ) (es : List (ℕ × ℕ)) :
    n < inputSize (encodeE n es) ∧ es.length < inputSize (encodeE n es) := by
  have h : es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      obtain ⟨a, b⟩ := e
      simp only [edgeBits, List.length_flatMap, List.map_cons, List.sum_cons,
        List.length_cons, List.length_append, List.length_replicate] at *
      omega
  simp only [inputSize, encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
  omega

private theorem checks_encode_spec {n : ℕ} {es : List (ℕ × ℕ)}
    (hg : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (k : Fin (inputSize (encodeE n es))) :
    (inputChecks (encodeE n es) k).map (fun (u, v) => (u.val, v.val)) = es[k.val]? := by
  unfold inputChecks
  rw [checkPayload_encode]
  cases he : es[k.val]? with
  | none => simp [readCheck, validPayload]
  | some e =>
    obtain ⟨u, v⟩ := e
    have ht := hg (u, v) (List.mem_of_getElem? he)
    have hn := (inputSize_bounds n es).1
    simp [readCheck, validPayload, packInputEdge, firstFrame_delimit, afterFrame_delimit,
      ht.1.trans hn, ht.2.1.trans hn, ht.2.2]

private theorem checks_colorable {n : ℕ} {es : List (ℕ × ℕ)}
    (hg : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∃ c, Proper (inputChecks (encodeE n es)) c) ↔ (edgeGraph n es).Colorable 3 := by
  let x := encodeE n es
  have hn := (inputSize_bounds n es).1
  rw [colorable_iff_exists_colProper hg]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun u => if h : u < inputSize x then c ⟨u, h⟩ else 0, ?_⟩
    intro e he
    obtain ⟨u, v⟩ := e
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp he
    let j : Fin (inputSize x) := ⟨k, hk.trans (inputSize_bounds n es).2⟩
    have eq := checks_encode_spec hg j
    simp only [j, List.getElem?_eq_getElem hk, heq] at eq
    cases h : inputChecks x j with
    | none =>
      change (inputChecks x j).map _ = some (u, v) at eq
      rw [h] at eq
      cases eq
    | some p =>
      obtain ⟨a, b⟩ := p
      change (inputChecks x j).map _ = _ at eq
      rw [h] at eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      simpa [a.isLt, b.isLt] using hc j a b h
  · rintro ⟨c, hc⟩
    refine ⟨fun u => c u.val, ?_⟩
    intro k u v h
    have eq := checks_encode_spec hg k
    rw [h] at eq
    exact hc (u.val, v.val) (List.mem_of_getElem? eq.symm)

private theorem reduceCol_shape (x : Bits) :
    ∃ n es, reduceCol x = encodeE n es ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  unfold reduceCol
  split
  · rename_i φ _
    refine ⟨_, _, rfl, ?_⟩
    intro e he
    have hm := List.mem_reverse.mp he
    exact (colGood_colSt φ).em_lt e hm
  · exact ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], rfl, by decide⟩

private def convertGraph (x : Bits) : Bits :=
  bitEncode (network (inputSize x) (by simp [inputSize]) (inputChecks x)).instanceOf

private theorem convertGraph_correct (x : Bits) :
    Cslib.CookLevin.satDec x = unitCapacityDec (convertGraph (reduceCol x)) := by
  classical
  rw [satDec_eq_col3Dec_reduceCol]
  obtain ⟨n, es, he, hg⟩ := reduceCol_shape x
  rw [he, Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  unfold convertGraph
  rw [unitCapacityDec, BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq]
  let w := encodeE n es
  have hn : 0 < inputSize w := Nat.zero_lt_succ _
  rw [and_iff_right ((network _ hn (inputChecks w)).wellFormed),
    network_feasible hn _ (inputChecks_distinct w), checks_colorable hg]
  exact and_iff_right (fun e he => ⟨(hg e he).1, (hg e he).2.1⟩)

open Cslib.Complexity (isPolyTime_id)

private theorem polyLength : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  have framed : IsPolyTime (fun x : Bits => delimit (encodeNat x.length) ++ []) := by
    apply Cslib.Complexity.Host.isPolyTime_reduction (c := UnaryNat.component true)
      (start := .emit .hv) (done := .done) (cX := .A) (cO := .O) (gX := fun _ => EmitSS.U)
      (Equiv.refl Bool) _ (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl
    intro word
    let initialTape := Function.update (fun k => ([] : List (EmitSS.Γ k))) .A
      (word.map fun _ => EmitSS.U)
    obtain ⟨output, steps, value, _⟩ := UnaryNat.run_framed word.length [] false initialTape
      (by simp [initialTape, TM2Program.cnt, List.map_const']) rfl rfl rfl
    exact ⟨false, output, by simpa [initialTape] using steps, by simpa using value⟩
  simpa only [Function.comp_def, BinaryNatEncoding.bitEncode_nat, firstFrame_delimit] using
    framed.comp polyFirstFrame

private abbrev PolyNat (f : Bits → ℕ) : Prop := IsPolyTime (fun x => bitEncode (f x))

private theorem polyNat_add {f g : Bits → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    PolyNat (fun x => f x + g x) := by
  simpa [PolyNat, BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using (polyEncodeAdd hf hg)

private theorem polyNat_mul {f g : Bits → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    PolyNat (fun x => f x * g x) := by
  simpa [PolyNat, BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using (polyEncodeMul hf hg)

private theorem polyNat_const (n : ℕ) : PolyNat (fun _ => n) := polyConst _

private theorem polyNat_lt {f g : Bits → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    IsPolyTime (fun x => decide (f x < g x)) := by
  simpa [decode_encodeNat] using (polyNatLt hf hg)

private theorem polyNat_eq {f g : Bits → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    IsPolyTime (fun x => decide (f x = g x)) := by
  simpa [decode_encodeNat] using (polyNatEq hf hg)

private theorem polyInputSize {f : Bits → Bits} (hf : IsPolyTime f) :
    PolyNat (fun x => inputSize (f x)) :=
  polyNat_add (hf.comp polyLength) (polyNat_const 1)

-- The length reserve decreases by at least the size of the block on each iteration. The
-- length guard also gives the bound required by bounded iteration on arbitrary input states.
private noncomputable def reserve (q : Polynomial ℕ) (x todo : Bits) : Bits :=
  List.replicate ((Polynomial.X * q).eval (delimit todo ++ x).length) false

private noncomputable def emitterState (q : Polynomial ℕ) (x todo out : Bits) : Bits :=
  delimit x ++ (delimit todo ++ (delimit (reserve q x todo) ++ out))

private noncomputable def emitStep (q : Polynomial ℕ) (f : Bits → Bits → Bits) (s : Bits) : Bits :=
  let x := firstFrame s
  let rest := afterFrame s
  let todo := firstFrame rest
  let next := emitterState q x todo.tail
    (f x todo.tail ++ afterFrame (afterFrame rest))
  if todo.isEmpty || decide (s.length < next.length) then s else next

private theorem emitterState_poly (q : Polynomial ℕ) {x todo out : Bits → Bits}
    (hx : IsPolyTime x) (ht : IsPolyTime todo) (ho : IsPolyTime out) :
    IsPolyTime (fun s => emitterState q (x s) (todo s) (out s)) := by
  have hp := (polyPack ht hx).comp (polySize (Polynomial.X * q))
  simpa only [emitterState, reserve, Function.comp_def] using
    (polyPack hx (polyPack ht (polyPack hp ho)))

private theorem emitStep_poly (q : Polynomial ℕ) {f : Bits → Bits → Bits}
    (hf : IsPolyTime (fun s => f (afterFrame s) (firstFrame s))) :
    IsPolyTime (emitStep q f) := by
  have hx := polyFirstFrame
  have hr := polyAfterFrame
  have ht := hr.comp polyFirstFrame
  have hw := ht.comp polyTail
  have ho := hr.comp (polyAfterFrame.comp polyAfterFrame)
  have hem : IsPolyTime (fun s => f (firstFrame s) (firstFrame (afterFrame s)).tail) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hw hx).comp hf
  have hn := emitterState_poly q hx hw (polyAppend hem ho)
  have tooLong := polyNotB ((polyPair (isPolyTime_id (α := Bits)) hn).comp polyLengthLe)
  have hlt : IsPolyTime (fun s =>
      decide (s.length < (emitterState q (firstFrame s) (firstFrame (afterFrame s)).tail
        (f (firstFrame s) (firstFrame (afterFrame s)).tail ++
          afterFrame (afterFrame (afterFrame s)))).length)) := by
    simpa only [Function.comp_def, id_eq, ← decide_not, not_le] using tooLong
  exact polyIte (IsPolyTime.combine Bool.or (ht.comp polyIsEmpty) hlt)
    (isPolyTime_id (α := Bits)) hn

private theorem emitterState_le (q : Polynomial ℕ) (x w o b : Bits) (t : Bool)
    (hb : b.length ≤ q.eval (delimit w ++ x).length) :
    (emitterState q x w (b ++ o)).length ≤ (emitterState q x (t :: w) o).length := by
  let m := (delimit w ++ x).length
  have h₁ : (delimit (t :: w) ++ x).length = m + 2 := by simp [m, length_delimit]; omega
  have hm := TM2Composition.eval_mono q (show m ≤ m + 2 by omega)
  have h₂ : m * q.eval m + b.length ≤ (m + 2) * q.eval (m + 2) := by
    calc
      _ ≤ (m + 1) * q.eval m := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_left hb _
      _ ≤ _ := Nat.mul_le_mul (by omega) hm
  simp only [emitterState, reserve, Polynomial.eval_mul, Polynomial.eval_X, h₁,
    List.length_append, length_delimit, List.length_replicate, List.length_cons]
  simp only [m, List.length_append, length_delimit] at h₂ ⊢
  omega

private theorem emitStep_run {q : Polynomial ℕ} {f : Bits → Bits → Bits}
    (hf : ∀ x w, (f x w).length ≤ q.eval (delimit w ++ x).length)
    (x : Bits) (j k : ℕ) (hjk : j ≤ k) (out : Bits) :
    (emitStep q f)^[k] (emitterState q x (List.replicate j false) out) =
      emitterState q x [] ((List.range j).flatMap
        (fun i => f x (List.replicate i false)) ++ out) := by
  induction j generalizing k out with
  | zero =>
    simpa using Function.iterate_fixed (f := emitStep q f)
      (by simp [emitStep, emitterState]) k
  | succ j ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Function.iterate_succ_apply, List.replicate_succ]
    have he : emitStep q f (emitterState q x (false :: List.replicate j false) out) =
        emitterState q x (List.replicate j false) (f x (List.replicate j false) ++ out) := by
      have hs := emitterState_le q x (List.replicate j false) out _ false (hf _ _)
      simp only [emitStep]
      simp only [emitterState, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
        Bool.false_or, List.tail_cons, decide_eq_true_eq] at hs ⊢
      exact ite_eq_right (not_lt.mpr hs)
    rw [he, ih k (by omega), List.range_succ, List.flatMap_append]
    simp [List.append_assoc]

private theorem polyFor {bound : Bits → Bits} (hb : IsPolyTime bound)
    {f : Bits → Bits → Bits} (hf : IsPolyTime (fun s => f (afterFrame s) (firstFrame s))) :
    IsPolyTime (fun x => (List.range (bound x).length).flatMap
      (fun i => f x (List.replicate i false))) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  have hhq (x w : Bits) := hq (delimit w ++ x)
  simp only [firstFrame_delimit, afterFrame_delimit] at hhq
  have hiter := (emitStep_poly q hf).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    dsimp only [emitStep]
    split
    · simp
    · rename_i h
      have hh := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h)
      simp only [decide_eq_false_iff_not, not_lt] at hh
      omega)
  have hz := hb.comp (polySize Polynomial.X)
  have hstate := emitterState_poly q (isPolyTime_id (α := Bits)) hz (polyConst [])
  have ht := (hstate.comp hiter).comp
    (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame))
  convert ht using 1
  funext x
  simp only [Function.comp_apply, Polynomial.eval_X, id_eq]
  rw [emitStep_run hhq]
  · simp [emitterState]
  · simp [length_bitEncode_bits, emitterState, length_delimit]
    omega

private def forkCode (u s : ℕ) : ℕ := 4 + (s + 2 * u)

private def trackCode (n u c k s : ℕ) : ℕ :=
  4 + (n * 2 + ((s + 2 * k) + (n * 2) * c + (3 * (n * 2)) * u))

private def checkCode (n c k s : ℕ) : ℕ :=
  4 + (n * 2 + (n * (3 * (n * 2)) + ((s + 2 * k) + (n * 2) * c)))

private theorem terminalCode_eq {n : ℕ} (p : Fin 4) :
    (vertexNumber n (.terminal p)).val = p.val := rfl

private theorem forkCode_eq {n : ℕ} (u : Fin n) (s : Fin 2) :
    (vertexNumber n (.fork u s)).val = forkCode u.val s.val := by rfl

private theorem trackCode_eq {n : ℕ} (u : Fin n) (c : Color) (k : Fin n) (s : Fin 2) :
    (vertexNumber n (.track u c k s)).val = trackCode n u.val c.val k.val s.val := by rfl

private theorem checkCode_eq {n : ℕ} (c : Color) (k : Fin n) (s : Fin 2) :
    (vertexNumber n (.check c k s)).val = checkCode n c.val k.val s.val := by rfl

private def emitArc (u v : ℕ) : Bits := delimit (bitEncode (u, v, (1 : ℕ)))

private def emitRed (u s : ℕ) : Bits :=
  if s = 0 then emitArc 0 (forkCode u 0) else emitArc (forkCode u 1) 1

private def emitBlue (n c k s : ℕ) : Bits :=
  if s = 0 then emitArc 2 (checkCode n c k 0) else emitArc (checkCode n c k 1) 3

private def emitLink (n u c k : ℕ) : Bits :=
  emitArc (if k = 0 then forkCode u 0 else trackCode n u c (k - 1) 1)
    (if k < n then trackCode n u c k 0 else forkCode u 1)

private def emitSegment (n u c k : ℕ) : Bits :=
  emitArc (trackCode n u c k 0) (trackCode n u c k 1)

private def emitBranch (n u c k s : ℕ) : Bits :=
  if s = 0 then emitArc (checkCode n c k 0) (trackCode n u c k 0)
  else emitArc (trackCode n u c k 1) (checkCode n c k 1)

private def emitBypass (n c k : ℕ) : Bits :=
  emitArc (checkCode n c k 0) (checkCode n c k 1)

private def testEndpoint (x : Bits) (k u : ℕ) : Bool :=
  let p := checkPayload x k
  validPayload x p &&
    (decide (u = (firstFrame p).length) || decide (u = (afterFrame p).tail.length))

private theorem testEndpoint_spec (x : Bits) (u k : Fin (inputSize x)) :
    testEndpoint x k.val u.val = true ↔ AtEndpoint (inputChecks x k) u := by
  unfold testEndpoint inputChecks readCheck
  split <;> simp_all [AtEndpoint, Fin.ext_iff]

private def skipCheck (x : Bits) (k : ℕ) : Bool :=
  !validPayload x (checkPayload x k)

private theorem skipCheck_spec (x : Bits) (k : Fin (inputSize x)) :
    skipCheck x k.val = true ↔ inputChecks x k = none := by
  unfold skipCheck inputChecks readCheck
  split <;> simp_all

private def rows (d : ℕ) (f : ℕ → Bits) : Bits := (List.range d).flatMap f

private def emitEdges (x : Bits) : Bits :=
  let n := inputSize x
  [rows n (fun u => rows 2 (emitRed u)),
   rows 3 (fun c => rows n (fun k => rows 2 (emitBlue n c k))),
   rows n (fun u => rows 3 (fun c => rows (n + 1) (emitLink n u c))),
   rows n (fun u => rows 3 (fun c => rows n (emitSegment n u c))),
   rows n (fun u => rows 3 (fun c => rows n (fun k => rows 2 (fun s =>
    if testEndpoint x k u then emitBranch n u c k s else [])))),
   rows 3 (fun c => rows n (fun k => if skipCheck x k then emitBypass n c k else []))].flatten

private theorem rows_fin (n : ℕ) (f : ℕ → Bits) :
    rows n f = (List.finRange n).flatMap (fun i => f i.val) := by
  rw [rows, ← List.map_coe_finRange_eq_range, List.flatMap_map]

private theorem serialize_slot (x : Bits) (e : Slot (inputSize x)) :
    (if Active (inputChecks x) e then
      emitArc (vertexNumber _ (tail e)).val (vertexNumber _ (head e)).val else []) =
      (match e with
        | .red u s => emitRed u.val s.val
        | .blue c k s => emitBlue (inputSize x) c.val k.val s.val
        | .link u c k => emitLink (inputSize x) u.val c.val k.val
        | .segment u c k => emitSegment (inputSize x) u.val c.val k.val
        | .branch u c k s =>
          if testEndpoint x k.val u.val then emitBranch (inputSize x) u.val c.val k.val s.val
          else []
        | .bypass c k =>
          if skipCheck x k.val then emitBypass (inputSize x) c.val k.val else []) := by
  rcases e with ⟨u, s⟩ | ⟨c, k, s⟩ | ⟨u, c, k⟩ | ⟨u, c, k⟩ | ⟨u, c, k, s⟩ | ⟨c, k⟩
  · fin_cases s <;> simp [Active, tail, head, emitRed, forkCode_eq, terminalCode_eq]
  · fin_cases s <;> simp [Active, tail, head, emitBlue, checkCode_eq, terminalCode_eq]
  · have hn : 0 < inputSize x := Nat.zero_lt_succ _
    by_cases h₀ : k.val = 0 <;> by_cases h₁ : k.val < inputSize x <;>
      simp [Active, tail, head, emitLink, linkTail, linkHead, h₀, h₁, forkCode_eq, trackCode_eq,
        hn]
  · simp [Active, tail, head, emitSegment, trackCode_eq]
  · simp only [Active, testEndpoint_spec]
    split <;> fin_cases s <;> simp_all [tail, head, emitBranch, trackCode_eq, checkCode_eq]
  · simp [Active, tail, head, skipCheck_spec, emitBypass, checkCode_eq]

private theorem flatMap_filter {A B : Type*} (l : List A) (p : A → Bool) (f : A → List B) :
    (l.filter p).flatMap f = l.flatMap (fun a => if p a then f a else []) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]

private theorem encodeArcList {n : ℕ} (es : List (Fin n × Fin n)) :
    bitEncode (es.map (fun (u, v) => (u.val, v.val, (1 : ℕ)))) =
      es.flatMap (fun (u, v) => emitArc u.val v.val) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change emitArc e.1.val e.2.val ++ bitEncode (es.map (fun (u, v) => (u.val, v.val, (1 : ℕ)))) =
      emitArc e.1.val e.2.val ++ es.flatMap _
    rw [ih]

private theorem serialize_edges (x : Bits) :
    bitEncode ((network _ (by simp [inputSize]) (inputChecks x)).instanceOf).2.1 =
      emitEdges x := by
  rw [show ((network _ (by simp [inputSize]) (inputChecks x)).instanceOf).2.1 =
    (arcs (inputChecks x)).map (fun (u, v) => (u.val, v.val, (1 : ℕ))) from rfl, encodeArcList]
  unfold arcs
  rw [List.flatMap_map]
  rw [flatMap_filter]
  simp only [decide_eq_true_eq]
  simp_rw [serialize_slot x]
  simp only [emitEdges, List.flatten_cons, List.flatten_nil, List.append_nil, rows_fin,
    slots, orderedSum, grid, List.flatMap_map,
    List.flatMap_append, List.flatMap_assoc]

private theorem polyRows {b : Bits → Bits} (hb : IsPolyTime b)
    {f : Bits → ℕ → Bits} (hf : IsPolyTime fun p => f (afterFrame p) (firstFrame p).length) :
    IsPolyTime (fun x => rows (b x).length (f x)) := by
  simpa [rows] using (polyFor hb (f := fun x i => f x i.length) hf)

private theorem polyForkCode {u s : Bits → ℕ} (hu : PolyNat u) (hs : PolyNat s) :
    PolyNat fun x => forkCode (u x) (s x) :=
  polyNat_add (polyNat_const 4) (polyNat_add hs (polyNat_mul (polyNat_const 2) hu))

private theorem polyTrackCode {n u c k s : Bits → ℕ}
    (hn : PolyNat n) (hu : PolyNat u) (hc : PolyNat c) (hk : PolyNat k) (hs : PolyNat s) :
    PolyNat fun x => trackCode (n x) (u x) (c x) (k x) (s x) := by
  have h := polyNat_mul hn (polyNat_const 2)
  exact polyNat_add (polyNat_const 4) (polyNat_add h (polyNat_add
    (polyNat_add (polyNat_add hs (polyNat_mul (polyNat_const 2) hk)) (polyNat_mul h hc))
    (polyNat_mul (polyNat_mul (polyNat_const 3) h) hu)))

private theorem polyCheckCode {n c k s : Bits → ℕ}
    (hn : PolyNat n) (hc : PolyNat c) (hk : PolyNat k) (hs : PolyNat s) :
    PolyNat fun x => checkCode (n x) (c x) (k x) (s x) := by
  have h := polyNat_mul hn (polyNat_const 2)
  exact polyNat_add (polyNat_const 4) (polyNat_add h
    (polyNat_add (polyNat_mul hn (polyNat_mul (polyNat_const 3) h))
      (polyNat_add (polyNat_add hs (polyNat_mul (polyNat_const 2) hk)) (polyNat_mul h hc))))

private theorem polyArc {u v : Bits → ℕ} (hu : PolyNat u) (hv : PolyNat v) :
    IsPolyTime fun x => emitArc (u x) (v x) :=
  (polyPack hu (polyPack hv (polyNat_const 1))).comp polyDelimit

private theorem polyRed {u s : Bits → ℕ} (hu : PolyNat u) (hs : PolyNat s) :
    IsPolyTime (fun x => emitRed (u x) (s x)) := by
  let z := polyNat_const 0
  let o := polyNat_const 1
  simpa [emitRed] using polyIte (polyNat_eq hs z)
    (polyArc z (polyForkCode hu z)) (polyArc (polyForkCode hu o) o)

private theorem polyBlue {n c k s : Bits → ℕ}
    (hn : PolyNat n) (hc : PolyNat c) (hk : PolyNat k) (hs : PolyNat s) :
    IsPolyTime (fun x => emitBlue (n x) (c x) (k x) (s x)) := by
  let z := polyNat_const 0
  let o := polyNat_const 1
  simpa [emitBlue] using polyIte (polyNat_eq hs z)
    (polyArc (polyNat_const 2) (polyCheckCode hn hc hk z))
    (polyArc (polyCheckCode hn hc hk o) (polyNat_const 3))

private theorem polyLink {n u c k : Bits → ℕ}
    (hn : PolyNat n) (hu : PolyNat u) (hc : PolyNat c) (hk : PolyNat k)
    (hp : PolyNat (fun x => k x - 1)) :
    IsPolyTime (fun x => emitLink (n x) (u x) (c x) (k x)) := by
  let z := polyNat_const 0
  let o := polyNat_const 1
  have h₁ : PolyNat (fun x => if k x = 0 then forkCode (u x) 0
      else trackCode (n x) (u x) (c x) (k x - 1) 1) := by
    simpa only [PolyNat, decide_eq_true_eq, apply_ite] using polyIte (polyNat_eq hk z)
      (polyForkCode hu z) (polyTrackCode hn hu hc hp o)
  have h₂ : PolyNat (fun x => if k x < n x then trackCode (n x) (u x) (c x) (k x) 0
      else forkCode (u x) 1) := by
    simpa only [PolyNat, decide_eq_true_eq, apply_ite] using polyIte (polyNat_lt hk hn)
      (polyTrackCode hn hu hc hk z) (polyForkCode hu o)
  exact polyArc h₁ h₂

private theorem polySegment {n u c k : Bits → ℕ}
    (hn : PolyNat n) (hu : PolyNat u) (hc : PolyNat c) (hk : PolyNat k) :
    IsPolyTime (fun x => emitSegment (n x) (u x) (c x) (k x)) :=
  polyArc (polyTrackCode hn hu hc hk (polyNat_const 0))
    (polyTrackCode hn hu hc hk (polyNat_const 1))

private theorem polyBranch {n u c k s : Bits → ℕ}
    (hn : PolyNat n) (hu : PolyNat u) (hc : PolyNat c) (hk : PolyNat k) (hs : PolyNat s) :
    IsPolyTime (fun x => emitBranch (n x) (u x) (c x) (k x) (s x)) := by
  let z := polyNat_const 0
  let o := polyNat_const 1
  simpa [emitBranch] using polyIte (polyNat_eq hs z)
    (polyArc (polyCheckCode hn hc hk z) (polyTrackCode hn hu hc hk z))
    (polyArc (polyTrackCode hn hu hc hk o) (polyCheckCode hn hc hk o))

private theorem polyBypass {n c k : Bits → ℕ}
    (hn : PolyNat n) (hc : PolyNat c) (hk : PolyNat k) :
    IsPolyTime (fun x => emitBypass (n x) (c x) (k x)) :=
  polyArc (polyCheckCode hn hc hk (polyNat_const 0)) (polyCheckCode hn hc hk (polyNat_const 1))

private theorem polyPayload {x : Bits → Bits} {k : Bits → ℕ}
    (hx : IsPolyTime x) (hk : PolyNat k) :
    IsPolyTime (fun s => checkPayload (x s) (k s)) :=
  polyFrameAt hk (hx.comp (polyScan parseStep (fun _ => []) 0))

private theorem polyPayload_valid {x p : Bits → Bits}
    (hx : IsPolyTime x) (hp : IsPolyTime p) :
    IsPolyTime (fun s => validPayload (x s) (p s)) := by
  have hu := hp.comp (polyFirstFrame.comp polyLength)
  have hv := hp.comp (polyAfterFrame.comp (polyTail.comp polyLength))
  have hn := polyInputSize hx
  exact IsPolyTime.combine Bool.and (polyNotB (hp.comp polyIsEmpty))
    (IsPolyTime.combine Bool.and (polyNat_lt hu hn)
      (IsPolyTime.combine Bool.and (polyNat_lt hv hn) (polyNotB (polyNat_eq hu hv))))

private theorem polyTestEndpoint {x : Bits → Bits} {k u : Bits → ℕ}
    (hx : IsPolyTime x) (hk : PolyNat k) (hu : PolyNat u) :
    IsPolyTime (fun s => testEndpoint (x s) (k s) (u s)) := by
  have hp := polyPayload hx hk
  have hleft := hp.comp (polyFirstFrame.comp polyLength)
  have hright := hp.comp (polyAfterFrame.comp (polyTail.comp polyLength))
  exact IsPolyTime.combine Bool.and (polyPayload_valid hx hp)
    (IsPolyTime.combine Bool.or (polyNat_eq hu hleft) (polyNat_eq hu hright))

private theorem polySkipCheck {x : Bits → Bits} {k : Bits → ℕ}
    (hx : IsPolyTime x) (hk : PolyNat k) :
    IsPolyTime (fun s => skipCheck (x s) (k s)) :=
  polyNotB (polyPayload_valid hx (polyPayload hx hk))

private theorem polyRowsConst (n : ℕ) {f : Bits → ℕ → Bits}
    (hf : IsPolyTime (fun s => f (afterFrame s) (firstFrame s).length)) :
    IsPolyTime (fun x => rows n (f x)) := by
  simpa only [List.length_replicate] using (polyRows (polyConst (List.replicate n false)) hf)

private theorem polyRowsInput {x : Bits → Bits} (hx : IsPolyTime x) (extra : ℕ)
    {f : Bits → ℕ → Bits}
    (hf : IsPolyTime (fun s => f (afterFrame s) (firstFrame s).length)) :
    IsPolyTime (fun s => rows (inputSize (x s) + extra) (f s)) := by
  have hs := hx.comp (polySize (Polynomial.X + Polynomial.C (1 + extra)))
  simpa only [Function.comp_apply, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, List.length_replicate, inputSize, Nat.add_assoc] using polyRows hs hf

private theorem polyEdges : IsPolyTime emitEdges := by
  let rest₁ := polyAfterFrame
  let rest₂ := rest₁.comp polyAfterFrame
  let rest₃ := rest₂.comp polyAfterFrame
  let rest₄ := rest₃.comp polyAfterFrame
  let index₀ := polyFirstFrame.comp polyLength
  let index₁ := rest₁.comp index₀
  let index₂ := rest₂.comp index₀
  let index₃ := rest₃.comp index₀
  change IsPolyTime (fun x => emitEdges x)
  simp only [emitEdges, List.flatten_cons, List.flatten_nil, List.append_nil]
  refine polyAppend ?_ (polyAppend ?_ (polyAppend ?_ (polyAppend ?_ (polyAppend ?_ ?_))))
  · apply polyRowsInput (isPolyTime_id (α := Bits)) 0
    apply polyRowsConst 2
    exact polyRed index₁ index₀
  · apply polyRowsConst 3
    apply polyRowsInput rest₁ 0
    apply polyRowsConst 2
    exact polyBlue (polyInputSize rest₃) index₂ index₁ index₀
  · apply polyRowsInput (isPolyTime_id (α := Bits)) 0
    apply polyRowsConst 3
    apply polyRowsInput rest₂ 1
    apply polyLink (polyInputSize rest₃) index₂ index₁ index₀
    simpa only [PolyNat, Function.comp_def, List.length_tail] using
      (polyFirstFrame.comp (polyTail.comp polyLength))
  · apply polyRowsInput (isPolyTime_id (α := Bits)) 0
    apply polyRowsConst 3
    apply polyRowsInput rest₂ 0
    exact polySegment (polyInputSize rest₃) index₂ index₁ index₀
  · apply polyRowsInput (isPolyTime_id (α := Bits)) 0
    apply polyRowsConst 3
    apply polyRowsInput rest₂ 0
    apply polyRowsConst 2
    exact polyIte (polyTestEndpoint rest₄ index₁ index₃)
      (polyBranch (polyInputSize rest₄) index₃ index₂ index₁ index₀) (polyConst [])
  · apply polyRowsConst 3
    apply polyRowsInput rest₁ 0
    exact polyIte (polySkipCheck rest₂ index₀)
      (polyBypass (polyInputSize rest₂) index₁ index₀) (polyConst [])

private theorem convertGraph_poly : IsPolyTime convertGraph := by
  let hn := polyInputSize (isPolyTime_id (α := Bits))
  let twice := polyNat_mul hn (polyNat_const 2)
  let checks := polyNat_mul (polyNat_const 3) twice
  have hsize : PolyNat (fun x => vertexSize (inputSize x)) :=
    polyNat_add (polyNat_const 4) (polyNat_add twice
      (polyNat_add (polyNat_mul hn checks) checks))
  have hred : IsPolyTime (fun x => bitEncode ((0 : ℕ), (1 : ℕ), inputSize x)) :=
    polyPack (polyNat_const 0) (polyPack (polyNat_const 1) hn)
  have hblue : IsPolyTime (fun x => bitEncode ((2 : ℕ), (3 : ℕ), 3 * inputSize x)) :=
    polyPack (polyNat_const 2) (polyPack (polyNat_const 3) (polyNat_mul (polyNat_const 3) hn))
  have hedges : IsPolyTime (fun x =>
      bitEncode ((network _ (Nat.zero_lt_succ _) (inputChecks x)).instanceOf).2.1) := by
    convert polyEdges using 1
    funext x
    exact serialize_edges x
  exact polyPack hsize (polyPack hedges (polyPack hred hblue))

/-- **SAT reduces to UNDIRECTED TWO-COMMODITY INTEGRAL FLOW when every capacity is `1`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND39], comment; Even, Itai, and
Shamir (1976). -/
public theorem satDec_polyManyOneRed_undirectedTwoCommodityIntegralFlowUnitCapacity :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitCapacityDec
    := by
  exact ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp convertGraph_poly,
    convertGraph_correct⟩

end MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowUnitCapacity
