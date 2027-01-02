/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CycleRankDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.VertexRankingDefs
import CSLibExt.Complexity.NPComplete.VertexRankingHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to CYCLE RANK

This module proves `satDec_polyManyOneRed_cycleRank`: SAT reduces to CYCLE RANK.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CycleRank

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open GraphColoring (GraphColoringInstance)
open VertexRanking (IsVertexRanking VertexRankingFeasible vertexRankingDec)

/-! ### Cycle rank of a symmetric digraph -/

section Symmetric

variable {n k : ℕ} {G : Digraph (Fin n)} {H : SimpleGraph (Fin n)} {S : Finset (Fin n)}
  {u v : Fin n}

private theorem mem_component :
    u ∈ component G S v ↔ u ∈ S ∧ ReachIn G S v u ∧ ReachIn G S u v := by
  simp [component]

private theorem component_eq (h : u ∈ component G S v) : component G S u = component G S v := by
  obtain ⟨-, hvu, huv⟩ := mem_component.mp h
  ext w
  simp only [mem_component]
  exact and_congr_right fun _ => ⟨fun ⟨h₁, h₂⟩ => ⟨hvu.trans h₁, h₂.trans huv⟩,
    fun ⟨h₁, h₂⟩ => ⟨huv.trans h₁, h₂.trans hvu⟩⟩

-- The digraph with both orientations of every edge of `H`.
private abbrev arcs (H : SimpleGraph (Fin n)) : Digraph (Fin n) := ⟨H.Adj⟩

private theorem walk_subset_component (p : H.Walk u v) (hp : ∀ w ∈ p.support, w ∈ S) :
    ∀ w ∈ p.support, w ∈ component (arcs H) S u := by
  induction p with
  | nil => simpa [mem_component] using ⟨hp _ (by simp), Relation.ReflTransGen.refl⟩
  | @cons a b _ h p ih =>
    have ha : a ∈ S := hp a (by simp)
    have hb : b ∈ S := hp b (by simp)
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact mem_component.mpr ⟨ha, .refl, .refl⟩
    obtain ⟨hS, h₁, h₂⟩ := mem_component.mp (ih (fun w hw => hp w (by simp [hw])) w hw)
    exact mem_component.mpr ⟨hS, h₁.head ⟨ha, hb, h⟩, h₂.tail ⟨hb, ha, h.symm⟩⟩

private theorem exists_walk (h : v ∈ component (arcs H) S u) :
    ∃ p : H.Walk u v, ∀ w ∈ p.support, w ∈ component (arcs H) S u := by
  obtain ⟨hv, huv, -⟩ := mem_component.mp h
  suffices ∃ p : H.Walk u v, ∀ w ∈ p.support, w ∈ S from this.imp walk_subset_component
  clear h
  induction huv with
  | refl => exact ⟨.nil, by simpa using hv⟩
  | tail _ hbc ih =>
    obtain ⟨p, hp⟩ := ih hbc.1
    refine ⟨p.concat hbc.2.2, fun w hw => ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
    exact hw.elim (hp w) fun h => h ▸ hv

private theorem isNontrivial_of_walk (p : H.Walk u v) (hp : ∀ w ∈ p.support, w ∈ S)
    (huv : u ≠ v) : IsNontrivial (arcs H) S := by
  obtain ⟨b, h, p, rfl⟩ := p.exists_eq_cons_of_ne huv
  exact ⟨u, hp u (by simp), b, hp b (by simp), h⟩

private theorem rankLE_of_ranking {K : ℕ} {c : Fin n → Fin K} (hc : IsVertexRanking H c)
    (hk : ∀ v ∈ S, (c v : ℕ) ≤ k) : RankLE (arcs H) k S := by
  -- Only one vertex of a component has its largest color.
  have top {S : Finset (Fin n)} {v : Fin n} (hn : IsNontrivial (arcs H) (component (arcs H) S v)) :
      ∃ x ∈ component (arcs H) S v, ∀ y ∈ component (arcs H) S v, y ≠ x → c y < c x := by
    obtain ⟨a, ha, -⟩ := hn
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image _ c ⟨a, ha⟩
    refine ⟨x, hx, fun y hy hne => (hmax y hy).lt_of_ne fun heq => ?_⟩
    rw [← component_eq hx] at hy hmax
    obtain ⟨p, hp⟩ := exists_walk hy
    obtain ⟨w, hw, hlt⟩ := hc p.bypass p.bypass_isPath hne.symm heq.symm
    exact (hmax w (hp w (p.support_bypass_subset_support hw))).not_gt hlt
  induction k generalizing S with
  | zero =>
    intro v _ hn
    obtain ⟨x, hx, hlt⟩ := top hn
    obtain ⟨a, ha, b, hb, hab⟩ := hn
    have h0 := hk x (mem_component.mp hx).1
    rcases hab.ne.ne_or_ne x with h | h
    · have := hlt a ha h
      omega
    · have := hlt b hb h
      omega
  | succ k ih =>
    intro v _ hn
    obtain ⟨x, hx, hlt⟩ := top hn
    refine ⟨x, hx, ih fun y hy => ?_⟩
    have := hlt y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
    have := hk x (mem_component.mp hx).1
    omega

/-- `c` ranks the vertices of `S` by colors up to `k`: every walk inside `S` between two distinct
vertices of the same color contains a vertex of larger color. -/
private def Ranks (H : SimpleGraph (Fin n)) (k : ℕ) (S : Finset (Fin n)) (c : Fin n → ℕ) : Prop :=
  (∀ v ∈ S, c v ≤ k) ∧ ∀ ⦃u v⦄ (p : H.Walk u v), (∀ w ∈ p.support, w ∈ S) → u ≠ v → c u = c v →
    ∃ w ∈ p.support, c u < c w

private theorem Ranks.update {c : Fin n → ℕ} {x : Fin n} (h : Ranks H k (S.erase x) c) :
    Ranks H (k + 1) S (Function.update c x (k + 1)) := by
  have low {v : Fin n} (hv : v ∈ S) (hne : v ≠ x) : c v < k + 1 :=
    Nat.lt_succ_of_le (h.1 v (Finset.mem_erase.mpr ⟨hne, hv⟩))
  refine ⟨fun v hv => ?_, fun u v p hp huv heq => ?_⟩
  · by_cases hvx : v = x
    · simp [hvx]
    · simpa [hvx] using (low hv hvx).le
  have hu := hp u p.start_mem_support
  have hv := hp v p.end_mem_support
  by_cases hx : x ∈ p.support
  · have hux : u ≠ x := by
      rintro rfl
      rw [Function.update_self, Function.update_of_ne huv.symm] at heq
      exact (low hv huv.symm).ne heq.symm
    exact ⟨x, hx, by simpa [hux] using low hu hux⟩
  · have off {w : Fin n} (hw : w ∈ p.support) : w ≠ x := fun h => hx (h ▸ hw)
    rw [Function.update_of_ne (off p.start_mem_support)] at heq ⊢
    rw [Function.update_of_ne (off p.end_mem_support)] at heq
    obtain ⟨w, hw, hlt⟩ := h.2 p (fun w hw => Finset.mem_erase.mpr ⟨off hw, hp w hw⟩) huv heq
    exact ⟨w, hw, by rwa [Function.update_of_ne (off hw)]⟩

private theorem exists_ranks (h : RankLE (arcs H) k S) : ∃ c, Ranks H k S c := by
  induction k generalizing S with
  | zero =>
    exact ⟨0, fun _ _ => le_rfl, fun u v p hp huv _ => absurd
      (isNontrivial_of_walk p (walk_subset_component p hp) huv) (h u (hp u p.start_mem_support))⟩
  | succ k ih =>
    -- Rank each component on its own.
    have each (C : Finset (Fin n)) (hC : ∃ v ∈ S, component (arcs H) S v = C) :
        ∃ c, Ranks H (k + 1) C c := by
      obtain ⟨v, hv, rfl⟩ := hC
      by_cases hn : IsNontrivial (arcs H) (component (arcs H) S v)
      · obtain ⟨x, -, hx⟩ := h v hv hn
        exact (ih hx).imp' _ fun _ => Ranks.update
      · exact ⟨0, fun _ _ => Nat.zero_le _, fun u v p hp huv _ =>
          absurd (isNontrivial_of_walk p hp huv) hn⟩
    choose! c hc using each
    refine ⟨fun v => c (component (arcs H) S v) v, fun v hv => (hc _ ⟨v, hv, rfl⟩).1 v
      (mem_component.mpr ⟨hv, .refl, .refl⟩), fun u v p hp huv heq => ?_⟩
    have hp' := walk_subset_component p hp
    have same {w : Fin n} (hw : w ∈ p.support) := component_eq (hp' w hw)
    dsimp only at heq ⊢
    rw [same p.end_mem_support] at heq
    obtain ⟨w, hw, hlt⟩ := (hc _ ⟨u, hp u p.start_mem_support, rfl⟩).2 p hp' huv heq
    exact ⟨w, hw, by rwa [same hw]⟩

/-- The digraph with both orientations of every edge of a graph has cycle rank at most `k` exactly
when the graph has a vertex ranking with `k + 1` colors. -/
private theorem rankLE_univ_iff :
    RankLE (arcs H) k Finset.univ ↔ ∃ c : Fin n → Fin (k + 1), IsVertexRanking H c := by
  constructor
  · intro h
    obtain ⟨c, hk, hc⟩ := exists_ranks h
    exact ⟨fun v => ⟨c v, Nat.lt_succ_of_le (hk v (Finset.mem_univ v))⟩, fun u v p _ huv heq =>
      hc p (fun _ _ => Finset.mem_univ _) huv (congrArg Fin.val heq)⟩
  · rintro ⟨c, hc⟩
    exact rankLE_of_ranking hc fun v _ => Nat.le_of_lt_succ (c v).isLt

end Symmetric

/-! ### From VERTEX RANKING to CYCLE RANK -/

-- A malformed instance: its arc leaves the empty vertex set.
private def noInstance : CycleRankInstance := (0, [(0, 0)], 0)

private theorem noInstance_malformed : ¬ WellFormed noInstance :=
  fun h => (h.2 _ List.mem_cons_self).1.false

-- Both orientations of every edge, with the bound `K - 1` for `K` colors, `0 < K ≤ n`.
private def orient (i : GraphColoringInstance) : CycleRankInstance :=
  if 0 < i.2.2 ∧ i.2.2 ≤ i.1 then (i.1, i.2.1 ++ i.2.1.map Prod.swap, i.2.2 - 1) else noInstance

private theorem wellFormed_iff {n k : ℕ} {E : List (ℕ × ℕ)} :
    WellFormed (n, E ++ E.map Prod.swap, k) ↔ GraphColoring.WellFormed (n, E, k + 1) := by
  simp only [WellFormed, GraphColoring.WellFormed, List.nodup_append, List.mem_append,
    List.nodup_map_iff Prod.swap_injective, List.mem_map]
  constructor
  · rintro ⟨⟨hE, -, hd⟩, hb⟩
    refine ⟨hE, fun e he => ⟨(hb e (.inl he)).1, (hb e (.inl he)).2, fun h => ?_, fun h => ?_⟩⟩
    · exact hd e he e ⟨e, he, Prod.ext h.symm h⟩ rfl
    · exact hd _ h _ ⟨e, he, rfl⟩ rfl
  · rintro ⟨hE, he⟩
    refine ⟨⟨hE, hE, ?_⟩, ?_⟩
    · rintro a ha _ ⟨b, hb, rfl⟩ rfl
      exact (he b hb).2.2.2 ha
    · rintro e (h | ⟨a, h, rfl⟩)
      · exact ⟨(he e h).1, (he e h).2.1⟩
      · exact ⟨(he a h).2.1, (he a h).1⟩

private theorem orient_correct (i : GraphColoringInstance) :
    VertexRanking.WellFormed i ∧ VertexRankingFeasible i ↔
      WellFormed (orient i) ∧ CycleRankFeasible (orient i) := by
  obtain ⟨n, E, K⟩ := i
  by_cases hK : 0 < K ∧ K ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.1.ne'
    rw [show orient (n, E, k + 1) = (n, E ++ E.map Prod.swap, k) from ite_eq_left hK,
      wellFormed_iff, VertexRanking.WellFormed, and_iff_left hK]
    refine and_congr_right fun hw => ?_
    have hG : Graph (n, E ++ E.map Prod.swap, k) = arcs (GraphColoring.Graph (n, E, k + 1)) := by
      ext a b
      have hs : (Graph (n, E ++ E.map Prod.swap, k)).Adj a b ↔
          (a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E := by simp [Graph]
      refine hs.trans (iff_and_self.mpr ?_)
      rintro (h | h) rfl <;> exact (hw.2 _ h).2.2.1 rfl
    rw [CycleRankFeasible, hG]
    exact rankLE_univ_iff.symm
  · rw [show orient (n, E, K) = noInstance from ite_eq_right hK]
    exact iff_of_false (fun h => hK h.1.2) fun h => noInstance_malformed h.1

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := GraphColoringInstance) x).elim noInstance orient)

private theorem reduce_correct (x : List Bool) : vertexRankingDec x = cycleRankDec (reduce x) := by
  classical
  rw [vertexRankingDec, cycleRankDec, reduce, bitDecode_bitEncode]
  cases bitDecode (α := GraphColoringInstance) x with
  | none => exact (decide_eq_false fun h => noInstance_malformed h.1).symm
  | some i => exact decide_eq_decide.mpr (orient_correct i)

private theorem polyOrient : PolyRaw orient := by
  have hE : PolyRaw fun i : GraphColoringInstance => i.2.1 := PolyRaw.snd_fst
  have hK : PolyRaw fun i : GraphColoringInstance => i.2.2 := PolyRaw.snd_snd
  have hswap : PolyRaw fun i : GraphColoringInstance => i.2.1.map Prod.swap :=
    PolyRaw.listMap (f := fun _ => Prod.swap) hE (PolyRaw.pair PolyRaw.snd_snd PolyRaw.snd_fst)
  exact (PolyRaw.ite (PolyRaw.boolOp (· && ·) (((PolyRaw.const 0).pair hK).comp PolyRaw.natLt)
    ((hK.pair (PolyRaw.fst.comp PolyRaw.succ)).comp PolyRaw.natLt))
    (PolyRaw.fst.pair ((hE.append hswap).pair (hK.natSub (PolyRaw.const 1))))
    (PolyRaw.const noInstance)).congr fun i => by simp [orient]

private theorem polyReduce : IsPolyTime reduce := by
  refine (PolyRaw.decodeElim ?_ ?_ polyOrient noInstance).comp KeyTheorems.PHCollapse.polyEncode
  · repeat' first
      | exact polyCanonical_nat
      | apply polyCanonical_prod
      | apply polyCanonical_list
  · repeat' first
      | exact FrameLoop.polyDecodable_nat
      | apply FrameLoop.polyDecodable_prod
      | apply FrameLoop.polyDecodable_list

/-- **SAT reduces to CYCLE RANK.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Gruber (2012), Theorem 10. -/
public theorem satDec_polyManyOneRed_cycleRank :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cycleRankDec :=
  VertexRanking.satDec_polyManyOneRed_vertexRanking.trans ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.CycleRank
