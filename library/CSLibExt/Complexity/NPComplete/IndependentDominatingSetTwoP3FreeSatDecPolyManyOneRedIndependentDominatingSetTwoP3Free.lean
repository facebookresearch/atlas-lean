/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3FreeDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to independent domination in 2P₃-free graphs

The theorem `satDec_polyManyOneRed_independentDominatingSetTwoP3Free` gives a polynomial-time
reduction from SAT. It uses disjoint four-vertex cliques for color choices and guards, and a clique
of constraint vertices. Dominating every guard uses the entire size budget. The constraint
vertices then enforce a proper three-coloring. Every induced three-vertex path meets the
constraint clique, so two such paths cannot form an induced disjoint union.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3Free

open Cslib.Complexity.Karp
open IndependentDominatingSet (IndependentDominatingSetInstance IndependentDominatingSetFeasible)

private abbrev Position := ℕ × Fin 8

private def number (p : Position) : ℕ := 8 * p.1 + p.2

private theorem number_injective : Function.Injective number := by
  have recover (p : Position) : (number p / 8, number p % 8) = (p.1, p.2.val) := by
    have := p.2.isLt
    apply Prod.ext <;> dsimp [number] <;> omega
  intro p q h
  have hc := (recover p).symm.trans
    ((congrArg (fun k => (k / 8, k % 8)) h).trans (recover q))
  exact Prod.ext (Prod.mk.inj hc).1 (Fin.ext (Prod.mk.inj hc).2)

private def incidence (es : List (ℕ × ℕ)) (p q : Position) : Prop :=
  p.2.val < 3 ∧ 4 ≤ q.2.val ∧
    if q.2.val = 7 then p.1 = 0 else
      match es[q.1]? with
      | none => p.1 = 0
      | some e => (p.1 = e.1 ∨ p.1 = e.2) ∧ p.2.val + 4 ≠ q.2.val

private instance instDecidableIncidence (es : List (ℕ × ℕ)) (p q : Position) :
    Decidable (incidence es p q) := by
  cases h : es[q.1]? <;> simp only [incidence, h] <;> infer_instance

private def related (es : List (ℕ × ℕ)) (p q : Position) : Prop :=
  (p.2.val < 4 ∧ q.2.val < 4 ∧ p.1 = q.1) ∨
    (4 ≤ p.2.val ∧ 4 ≤ q.2.val) ∨ incidence es p q ∨ incidence es q p

private instance instDecidableRelated (es : List (ℕ × ℕ)) (p q : Position) :
    Decidable (related es p q) := by unfold related; infer_instance

private theorem related_comm (es : List (ℕ × ℕ)) (p q : Position) :
    related es p q ↔ related es q p := by unfold related; tauto

private def positions (n : ℕ) : List Position := List.product (List.range n) (List.finRange 8)

private theorem mem_positions (n : ℕ) (p : Position) : p ∈ positions n ↔ p.1 < n := by
  rcases p with ⟨i, a⟩
  simp [positions]

private def edges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((List.product (positions n) (positions n)).filter fun pq =>
    number pq.1 < number pq.2 ∧ related es pq.1 pq.2).map fun pq =>
      (number pq.1, number pq.2)

private def target (n : ℕ) (es : List (ℕ × ℕ)) : IndependentDominatingSetInstance :=
  (n * 8, edges n es, n)

private theorem mem_edges (n : ℕ) (es : List (ℕ × ℕ)) (p q : Position) :
    (number p, number q) ∈ edges n es ↔
      p.1 < n ∧ q.1 < n ∧ number p < number q ∧ related es p q := by
  constructor
  · intro h
    obtain ⟨⟨r, s⟩, hm, heq⟩ := List.mem_map.mp h
    obtain ⟨hpos, hrel⟩ := List.mem_filter.mp hm
    have hpq := List.mem_product.mp hpos
    obtain ⟨he, hf⟩ := Prod.mk.inj heq
    obtain rfl := number_injective he
    obtain rfl := number_injective hf
    exact ⟨(mem_positions n r).mp hpq.1, (mem_positions n s).mp hpq.2,
      of_decide_eq_true hrel⟩
  · rintro ⟨hp, hq, hlt, hr⟩
    apply List.mem_map.mpr
    refine ⟨(p, q), ?_, rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_product.mpr
      ⟨(mem_positions n p).mpr hp, (mem_positions n q).mpr hq⟩,
      by simpa only [decide_eq_true_eq] using And.intro hlt hr⟩

private theorem target_simple (n : ℕ) (es : List (ℕ × ℕ)) :
    IndependentDominatingSet.WellFormed (target n es) := by
  constructor
  · apply List.Nodup.map
    · rintro ⟨p, q⟩ ⟨r, s⟩ h
      exact Prod.ext (number_injective (Prod.mk.inj h).1)
        (number_injective (Prod.mk.inj h).2)
    · exact ((List.nodup_range.product (List.nodup_finRange 8)).product
        (List.nodup_range.product (List.nodup_finRange 8))).filter _
  · rintro ⟨u, v⟩ he
    obtain ⟨⟨p, q⟩, hm, h⟩ := List.mem_map.mp he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hmem := (mem_edges n es p q).mp he
    have hp := p.2.isLt
    have hq := q.2.isLt
    refine ⟨by dsimp [target, number]; omega, by dsimp [target, number]; omega,
      Nat.ne_of_lt hmem.2.2.1, ?_⟩
    intro hr
    have := (mem_edges n es q p).mp hr
    omega

private def vertex {n : ℕ} (i : Fin n) (a : Fin 8) : Fin (n * 8) :=
  finProdFinEquiv (i, a)

private theorem vertex_val {n : ℕ} (i : Fin n) (a : Fin 8) :
    (vertex i a).val = number (i.val, a) := by simp [vertex, number, Nat.add_comm]

private theorem vertex_adj {n : ℕ} (es : List (ℕ × ℕ)) (i j : Fin n) (a b : Fin 8) :
    (IndependentDominatingSet.Graph (target n es)).Adj (vertex i a) (vertex j b) ↔
      (i ≠ j ∨ a ≠ b) ∧ related es (i.val, a) (j.val, b) := by
  simp only [IndependentDominatingSet.Graph, target, edgeGraph, SimpleGraph.fromRel_adj,
    vertex_val, mem_edges, i.isLt, j.isLt, true_and]
  have hn : vertex i a ≠ vertex j b ↔ i ≠ j ∨ a ≠ b := by
    simp only [vertex, ne_eq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    tauto
  rw [hn, related_comm es (j.val, b)]
  constructor
  · rintro ⟨h, h' | h'⟩ <;> exact ⟨h, h'.2⟩
  · rintro ⟨h, hr⟩
    refine ⟨h, ?_⟩
    have hne : number (i.val, a) ≠ number (j.val, b) := by
      intro he
      have he' := number_injective he
      simp only [Prod.mk.injEq] at he'
      exact h.elim (fun hi => hi (Fin.ext he'.1)) (fun ha => ha he'.2)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact .inl ⟨hlt, hr⟩
    · exact .inr ⟨hlt, hr⟩

private theorem guard_adj {n : ℕ} (es : List (ℕ × ℕ)) (i j : Fin n) (a : Fin 8) :
    (IndependentDominatingSet.Graph (target n es)).Adj (vertex j a) (vertex i 3) →
      j = i ∧ a.val < 4 := by
  rw [vertex_adj]
  simp only [related, incidence]
  intro h
  have : j.val = i.val ∧ a.val < 4 := by omega
  exact ⟨Fin.ext this.1, this.2⟩

private theorem forbidden (n : ℕ) (es : List (ℕ × ℕ)) :
    ¬ (SimpleGraph.pathGraph 3 ⊕g SimpleGraph.pathGraph 3).IsIndContained
      (IndependentDominatingSet.Graph (target n es)) := by
  rintro ⟨f⟩
  let coord (v : Fin (n * 8)) := (finProdFinEquiv (m := n) (n := 8)).symm v
  have repr (v : Fin (n * 8)) : vertex (coord v).1 (coord v).2 = v :=
    finProdFinEquiv.apply_symm_apply v
  have path (a b c : Fin (n * 8))
      (hab : (IndependentDominatingSet.Graph (target n es)).Adj a b)
      (hbc : (IndependentDominatingSet.Graph (target n es)).Adj b c)
      (hac : ¬ (IndependentDominatingSet.Graph (target n es)).Adj a c) (hne : a ≠ c) :
      4 ≤ (coord a).2.val ∨ 4 ≤ (coord b).2.val ∨ 4 ≤ (coord c).2.val := by
    by_contra! h
    rw [← repr a, ← repr b, vertex_adj] at hab
    rw [← repr b, ← repr c, vertex_adj] at hbc
    have e₁ : (coord a).1 = (coord b).1 := Fin.ext (by
      have := hab.2
      simp only [related, incidence] at this
      omega)
    have e₂ : (coord b).1 = (coord c).1 := Fin.ext (by
      have := hbc.2
      simp only [related, incidence] at this
      omega)
    apply hac
    rw [← repr a, ← repr c, vertex_adj]
    refine ⟨?_, .inl ⟨h.1, h.2.2, congrArg Fin.val (e₁.trans e₂)⟩⟩
    by_contra! he
    apply hne
    rw [← repr a, ← repr c, he.1, he.2]
  have left : ∃ i : Fin 3, 4 ≤ (coord (f (Sum.inl i))).2.val := by
    have h := path (f (.inl 0)) (f (.inl 1)) (f (.inl 2))
      (f.map_adj_iff.mpr (by
        change (SimpleGraph.pathGraph 3).Adj (0 : Fin 3) 1
        simp [SimpleGraph.pathGraph_adj]))
      (f.map_adj_iff.mpr (by
        change (SimpleGraph.pathGraph 3).Adj (1 : Fin 3) 2
        simp [SimpleGraph.pathGraph_adj]))
      (fun h => by
        have h' := f.map_adj_iff.mp h
        change (SimpleGraph.pathGraph 3).Adj (0 : Fin 3) 2 at h'
        simp [SimpleGraph.pathGraph_adj] at h')
      (fun h => (by decide : (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin 3) ≠ .inl 2)
        (f.injective h))
    rcases h with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  have right : ∃ i : Fin 3, 4 ≤ (coord (f (Sum.inr i))).2.val := by
    have h := path (f (.inr 0)) (f (.inr 1)) (f (.inr 2))
      (f.map_adj_iff.mpr (by
        change (SimpleGraph.pathGraph 3).Adj (0 : Fin 3) 1
        simp [SimpleGraph.pathGraph_adj]))
      (f.map_adj_iff.mpr (by
        change (SimpleGraph.pathGraph 3).Adj (1 : Fin 3) 2
        simp [SimpleGraph.pathGraph_adj]))
      (fun h => by
        have h' := f.map_adj_iff.mp h
        change (SimpleGraph.pathGraph 3).Adj (0 : Fin 3) 2 at h'
        simp [SimpleGraph.pathGraph_adj] at h')
      (fun h => (by decide : (Sum.inr (0 : Fin 3) : Fin 3 ⊕ Fin 3) ≠ .inr 2)
        (f.injective h))
    rcases h with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  obtain ⟨i, hi⟩ := left
  obtain ⟨j, hj⟩ := right
  have hne : f (.inl i) ≠ f (.inr j) := fun h => Sum.inl_ne_inr (f.injective h)
  have hadj : (IndependentDominatingSet.Graph (target n es)).Adj (f (.inl i)) (f (.inr j)) := by
    rw [← repr (f (.inl i)), ← repr (f (.inr j)), vertex_adj]
    refine ⟨?_, .inr (.inl ⟨hi, hj⟩)⟩
    by_contra! he
    apply hne
    rw [← repr (f (.inl i)), ← repr (f (.inr j)), he.1, he.2]
  have := f.map_adj_iff.mp hadj
  simp [SimpleGraph.sum_adj] at this

private theorem feasible_of_coloring {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {c : ℕ → Fin 3} (hc : ColProper c es) :
    IndependentDominatingSetFeasible (target n es) := by
  classical
  let tag (i : Fin n) : Fin 8 := ⟨(c i).val, by omega⟩
  let pick (i : Fin n) := vertex i (tag i)
  let S := Finset.univ.image pick
  have mem (i : Fin n) : pick i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  refine ⟨S, (Finset.card_image_le).trans (by simp [target]), ?_, ?_⟩
  · intro v
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective v
    change vertex i a ∈ S ∨ ∃ u ∈ S, _
    by_cases ha : a.val < 4
    · by_cases he : tag i = a
      · exact .inl (he ▸ mem i)
      · refine .inr ⟨pick i, mem i, ?_⟩
        exact (vertex_adj es i i _ _).mpr
          ⟨.inr he, .inl ⟨by dsimp [tag]; omega, ha, rfl⟩⟩
    · have clause (j : Fin n) (h : incidence es (j.val, tag j) (i.val, a)) :
          ∃ u ∈ S, (IndependentDominatingSet.Graph (target n es)).Adj u (vertex i a) := by
        refine ⟨pick j, mem j, (vertex_adj es j i _ _).mpr ⟨.inr ?_, .inr (.inr (.inl h))⟩⟩
        intro he
        have := congrArg Fin.val he
        dsimp [tag] at this
        omega
      apply Or.inr
      by_cases h7 : a.val = 7
      · apply clause ⟨0, hn⟩
        simp [incidence, h7, tag]
      · cases he : es[i.val]? with
        | none =>
          apply clause ⟨0, hn⟩
          simp [incidence, h7, he, tag, show 4 ≤ a.val by omega]
        | some e =>
          have hem : e ∈ es := List.mem_of_getElem? he
          obtain ⟨hu, hv⟩ := hb e hem
          have hne := hc e hem
          by_cases hu' : (c e.1).val + 4 ≠ a.val
          · apply clause ⟨e.1, hu⟩
            simp [incidence, h7, he, tag, hu', show 4 ≤ a.val by omega]
          · apply clause ⟨e.2, hv⟩
            have hv' : (c e.2).val + 4 ≠ a.val := by
              intro h
              apply hne
              apply Fin.ext
              omega
            simp [incidence, h7, he, tag, hv', show 4 ≤ a.val by omega]
  · intro u hu v hv hne hadj
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    have hr := ((vertex_adj es i j (tag i) (tag j)).mp hadj).2
    have he : i.val = j.val := by
      simp only [related, incidence] at hr
      dsimp [tag] at hr
      omega
    obtain rfl := Fin.ext he
    exact hne rfl

private theorem coloring_of_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (hlen : es.length ≤ n)
    (h : IndependentDominatingSetFeasible (target n es)) : ∃ c, ColProper c es := by
  classical
  obtain ⟨S, hsize, hdom, -⟩ := h
  have guarded (i : Fin n) : ∃ a : Fin 8, a.val < 4 ∧ vertex i a ∈ S := by
    rcases hdom (vertex i 3) with hm | ⟨u, hu, ha⟩
    · exact ⟨3, by decide, hm⟩
    · obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective u
      obtain ⟨rfl, ht⟩ := guard_adj es i j a ha
      exact ⟨a, ht, hu⟩
  choose t ht hm using guarded
  let picks := Finset.univ.image fun i => vertex i (t i)
  have hp : picks ⊆ S := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact hm i
  have hcard : picks.card = n := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j h
      exact (Prod.mk.inj (finProdFinEquiv.injective h)).1
  have hs : S = picks := (Finset.eq_of_subset_of_card_le hp (by
    rw [hcard]
    exact hsize)).symm
  let c (i : ℕ) : Fin 3 :=
    if hi : i < n then
      if ht : (t ⟨i, hi⟩).val < 3 then ⟨(t ⟨i, hi⟩).val, ht⟩ else 0
    else 0
  have ct (i : Fin n) (h : (t i).val < 3) : (c i.val).val = (t i).val := by
    simp [c, i.isLt, h]
  refine ⟨c, fun e he hsame => ?_⟩
  obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp he
  let idx : Fin n := ⟨j, by omega⟩
  let a : Fin 8 := ⟨(c e.1).val + 4, by have := (c e.1).isLt; omega⟩
  have hlookup : es[idx.val]? = some e := by simp [idx, hj, hj']
  have notmem : vertex idx a ∉ S := by
    rw [hs]
    intro h
    obtain ⟨i, -, heq⟩ := Finset.mem_image.mp h
    have heq' := (Prod.mk.inj (finProdFinEquiv.injective heq)).2
    have := ht i
    have := congrArg Fin.val heq'
    dsimp [a] at this
    omega
  obtain ⟨u, hu, hadj⟩ := (hdom (vertex idx a)).resolve_left notmem
  rw [hs] at hu
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
  have hr := ((vertex_adj es i idx (t i) a).mp hadj).2
  have hinc : incidence es (i.val, t i) (idx.val, a) := by
    rcases hr with h | h | h | h
    · have := h.2.1
      dsimp [a] at this
      omega
    · have := ht i
      dsimp only at h
      omega
    · exact h
    · have := h.1
      dsimp [a] at this
      omega
  have hat : a.val ≠ 7 := by dsimp [a]; have := (c e.1).isLt; omega
  simp only [incidence, hat, ↓reduceIte, hlookup] at hinc
  obtain ⟨hit, -, (hie | hie), hneq⟩ := hinc
  · have := ct i hit
    rw [hie] at this
    exact hneq (by dsimp [a]; omega)
  · have := ct i hit
    rw [hie, ← hsame] at this
    exact hneq (by dsimp [a]; omega)

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open GraphColoring.Hardness GraphColoring.Transducer

private theorem polyIdentity : IsPolyTime (id : List Bool → List Bool) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyEnumerate {f : List Bool → ℕ → List Bool}
    (hf : IsPolyTime fun z => f (firstFrame z) (afterFrame z).length)
    {ctx count : List Bool → List Bool} (hctx : IsPolyTime ctx) (hcount : IsPolyTime count) :
    IsPolyTime fun x => (List.range (count x).length).flatMap (f (ctx x)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let capacity := (Polynomial.X + 1) * q
  let pack (c t o : List Bool) := delimit t ++ (delimit c ++
    (delimit (List.replicate (capacity.eval (delimit c ++ t).length) false) ++ o))
  let output (s : List Bool) := afterFrame (afterFrame (afterFrame s))
  let next (s : List Bool) := pack (firstFrame (afterFrame s)) (firstFrame s).tail
    (f (firstFrame (afterFrame s)) (firstFrame s).tail.length ++ output s)
  let step (s : List Bool) := if (firstFrame s).isEmpty then s
    else if (next s).length ≤ s.length then next s else s
  have hp {c t o : List Bool → List Bool} (hc : IsPolyTime c) (ht : IsPolyTime t)
      (ho : IsPolyTime o) : IsPolyTime fun s => pack (c s) (t s) (o s) :=
    polyPack ht (polyPack hc (polyPack
      ((polyPack hc ht).comp (polySize capacity)) ho))
  have hout : IsPolyTime output :=
    (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hf' : IsPolyTime fun s =>
      f (firstFrame (afterFrame s)) (firstFrame s).tail.length := by
    simpa [Function.comp_def] using
      ((polyPack (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyTail)).comp hf)
  have hn : IsPolyTime next := hp (polyAfterFrame.comp polyFirstFrame)
    (polyFirstFrame.comp polyTail) (polyAppend hf' hout)
  have hs : IsPolyTime step := by
    convert polyIte (polyFirstFrame.comp polyIsEmpty) polyIdentity
      (polyIte ((polyPair polyIdentity hn).comp polyLengthLe) hn polyIdentity) using 2 with s
    simp [step]
  have hit := hs.iterate 0 (fun s => by
    simp only [length_bitEncode_bits, step, Nat.add_zero]
    split_ifs <;> omega)
  have run (c t o : List Bool) (k : ℕ) (hk : t.length ≤ k) :
      step^[k] (pack c t o) = pack c [] ((List.range t.length).flatMap (f c) ++ o) := by
    induction t generalizing k o with
    | nil =>
        simpa using Function.iterate_fixed (f := step)
          (show step (pack c [] o) = pack c [] o by simp [step, pack]) k
    | cons b t ih =>
        cases k with
        | zero => simp at hk
        | succ k =>
            have hnxt : next (pack c (b :: t) o) = pack c t (f c t.length ++ o) := by
              simp [next, pack, output]
            have hb := hq (delimit c ++ t)
            simp only [firstFrame_delimit, afterFrame_delimit] at hb
            let m := (delimit c ++ t).length
            have hmono := TM2Composition.eval_mono q (Nat.le_succ m)
            have hpay : (m + 1) * q.eval m + (f c t.length).length ≤
                (m + 2) * q.eval (m + 1) := by
              calc
                _ ≤ (m + 1) * q.eval (m + 1) + q.eval (m + 1) :=
                  Nat.add_le_add (Nat.mul_le_mul_left _ hmono) (hb.trans hmono)
                _ = _ := by ring
            have hlen : (pack c t (f c t.length ++ o)).length ≤
                (pack c (b :: t) o).length := by
              have hm : (delimit c ++ b :: t).length = m + 1 := by
                simp only [m, List.length_append, List.length_cons]
                omega
              simp only [pack, hm, show (delimit c ++ t).length = m from rfl,
                capacity, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
                Polynomial.eval_one]
              simp only [List.length_append, length_delimit, List.length_cons,
                List.length_replicate, Nat.add_assoc, Nat.reduceAdd]
              omega
            have htick : step (pack c (b :: t) o) = pack c t (f c t.length ++ o) := by
              simp only [step, pack, firstFrame_delimit, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte]
              change (if (next (pack c (b :: t) o)).length ≤ _ then _ else _) = _
              rw [hnxt, ite_eq_left hlen]
            rw [Function.iterate_succ_apply, htick, ih _ k (by simpa using hk)]
            simp [List.range_succ, List.append_assoc]
  have hresult := ((hp hctx hcount (polyConst [])).comp hit).comp hout
  convert hresult using 2 with x
  simp only [Function.comp_apply]
  rw [run _ _ _ _ (by
    simp only [length_bitEncode_bits, pack, List.length_append, length_delimit]
    omega)]
  simp [output, pack]

private theorem polyLengthCode : IsPolyTime fun x : List Bool => encodeNat x.length := by
  let unary := scan (fun (_ : Unit) _ => ((), [true])) (fun _ => [false]) ()
  have hu (x : List Bool) : unary x = encodeE x.length [] := by
    induction x with
    | nil => rfl
    | cons b x ih =>
        simpa [unary, scan, encodeE_eq, edgeBits, List.replicate_succ] using
          congrArg (true :: ·) ih
  have hp := (polyScan (fun (_ : Unit) _ => ((), [true])) (fun _ => [false]) ()).comp
    (isPolyTime_convF.comp polyFirstFrame)
  convert hp using 2 with x
  change encodeNat x.length = firstFrame (convF (unary x))
  rw [hu, convF_encodeE]
  change encodeNat x.length = firstFrame (delimit (encodeNat x.length) ++ _)
  exact (firstFrame_delimit _ _).symm

private theorem polyFinite {α : Type} (l : List α) (f : α → List Bool → List Bool)
    (hf : ∀ a ∈ l, IsPolyTime (f a)) : IsPolyTime fun x => l.flatMap (fun a => f a x) := by
  induction l with
  | nil => exact polyConst []
  | cons a l ih =>
      exact polyAppend (hf a (by simp)) (ih fun b hb => hf b (by simp [hb]))

private def rawIncidence (E : List Bool) (i : ℕ) (a : Fin 8) (j : ℕ) (b : Fin 8) : Bool :=
  decide (a.val < 3 ∧ 4 ≤ b.val) &&
    if b.val = 7 then decide (i = 0) else
      if frameLt (encodeNat j) E then
        (decide (i = decodeNat (firstFrame (frameAt (encodeNat j) E))) ||
          decide (i = decodeNat (afterFrame (frameAt (encodeNat j) E)))) &&
          decide (a.val + 4 ≠ b.val)
      else decide (i = 0)

private theorem rawIncidence_spec (es : List (ℕ × ℕ)) (i j : ℕ) (a b : Fin 8) :
    rawIncidence (bitEncode es) i a j b = decide (incidence es (i, a) (j, b)) := by
  have hl := frameLt_decode (bitDecode_bitEncode es) (encodeNat j)
  simp only [decode_encodeNat] at hl
  unfold rawIncidence incidence
  dsimp only
  rw [hl]
  by_cases h7 : b.val = 7
  · simp [h7]
  · by_cases hj : j < es.length
    · have hd := frameAt_decode (bitDecode_bitEncode es)
        (j := encodeNat j) (by simpa using hj)
      simp only [decode_encodeNat] at hd
      have he := decode_pair_fields hd
      change some (decodeNat _) = some _ ∧ some (decodeNat _) = some _ at he
      simp only [Option.some.injEq] at he
      simp [h7, hj, he.1, he.2, Bool.and_assoc]
    · simp [h7, hj, Bool.and_assoc]

private def rawRelated (E : List Bool) (i : ℕ) (a : Fin 8) (j : ℕ) (b : Fin 8) : Bool :=
  decide (a.val < 4 ∧ b.val < 4 ∧ i = j) || decide (4 ≤ a.val ∧ 4 ≤ b.val) ||
    rawIncidence E i a j b || rawIncidence E j b i a

private theorem rawRelated_spec (es : List (ℕ × ℕ)) (i j : ℕ) (a b : Fin 8) :
    rawRelated (bitEncode es) i a j b = decide (related es (i, a) (j, b)) := by
  simp [rawRelated, related, rawIncidence_spec, Bool.or_assoc]

private theorem polyRawIncidence (a b : Fin 8) {E u v : List Bool → List Bool}
    (hE : IsPolyTime E) (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => rawIncidence (E s) (u s).length a (v s).length b := by
  have hi := hu.comp polyLengthCode
  have hj := hv.comp polyLengthCode
  have hz : IsPolyTime fun s => decide ((u s).length = 0) := by
    simpa using polyNatEq hi (polyConst (encodeNat 0))
  have he := polyFrameAt hj hE
  have hmatch := IsPolyTime.combine Bool.or (polyNatEq hi (he.comp polyFirstFrame))
    (polyNatEq hi (he.comp polyAfterFrame))
  have hcheck := IsPolyTime.combine Bool.and hmatch
    (polyHead (polyConst [decide (a.val + 4 ≠ b.val)]))
  have hbody : IsPolyTime fun s =>
      if b.val = 7 then decide ((u s).length = 0) else
        if frameLt (encodeNat (v s).length) (E s) then
          (decide ((u s).length = decodeNat (firstFrame
            (frameAt (encodeNat (v s).length) (E s)))) ||
            decide ((u s).length = decodeNat (afterFrame
              (frameAt (encodeNat (v s).length) (E s))))) &&
            decide (a.val + 4 ≠ b.val)
        else decide ((u s).length = 0) := by
    by_cases hb : b.val = 7
    · simpa [hb] using hz
    · simpa [hb] using polyIteB (polyFrameLt hj hE) hcheck hz
  exact IsPolyTime.combine Bool.and (polyHead (polyConst [decide (a.val < 3 ∧ 4 ≤ b.val)])) hbody

private theorem polyRawRelated (a b : Fin 8) {E u v : List Bool → List Bool}
    (hE : IsPolyTime E) (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => rawRelated (E s) (u s).length a (v s).length b := by
  have heq : IsPolyTime fun s => decide ((u s).length = (v s).length) := by
    simpa using polyNatEq (hu.comp polyLengthCode) (hv.comp polyLengthCode)
  have hsmall : IsPolyTime fun s => decide (a.val < 4 ∧ b.val < 4 ∧
      (u s).length = (v s).length) := by
    simpa [Bool.and_assoc] using IsPolyTime.combine Bool.and
      (polyHead (polyConst [decide (a.val < 4 ∧ b.val < 4)])) heq
  exact IsPolyTime.combine Bool.or (IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.or hsmall (polyHead (polyConst [decide (4 ≤ a.val ∧ 4 ≤ b.val)])))
    (polyRawIncidence a b hE hu hv)) (polyRawIncidence b a hE hv hu)

private theorem polyNumber (a : Fin 8) {u : List Bool → List Bool} (hu : IsPolyTime u) :
    IsPolyTime fun s => encodeNat (number ((u s).length, a)) := by
  convert (hu.comp (polySize (Polynomial.C 8 * Polynomial.X + Polynomial.C a.val))).comp
    polyLengthCode using 2 with s
  simp [number]

private def emitEdge (E : List Bool) (i : ℕ) (a : Fin 8) (j : ℕ) (b : Fin 8) : List Bool :=
  if number (i, a) < number (j, b) ∧ rawRelated E i a j b = true then
    delimit (bitEncode (number (i, a), number (j, b))) else []

private theorem polyEmitEdge (a b : Fin 8) {E u v : List Bool → List Bool}
    (hE : IsPolyTime E) (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => emitEdge (E s) (u s).length a (v s).length b := by
  have ha := polyNumber a hu
  have hb := polyNumber b hv
  have ht := IsPolyTime.combine Bool.and (polyNatLt ha hb) (polyRawRelated a b hE hu hv)
  convert polyIte ht ((polyPack ha hb).comp polyDelimit) (polyConst []) using 2 with s
  simp only [emitEdge, Function.comp_apply, decode_encodeNat, Bool.and_eq_true,
    decide_eq_true_eq]
  rfl

private def rawEdges (c : List Bool) : List Bool :=
  let ps := positions (firstFrame c).length
  (ps.product ps).flatMap fun (p, q) => emitEdge (afterFrame c) p.1 p.2 q.1 q.2

private theorem polyRawEdges : IsPolyTime rawEdges := by
  unfold rawEdges positions List.product
  simp only [List.flatMap_assoc, List.flatMap_map]
  refine polyEnumerate (f := fun c i => (List.finRange 8).flatMap fun a =>
    (List.range (firstFrame c).length).flatMap fun j => (List.finRange 8).flatMap fun b =>
      emitEdge (afterFrame c) i a j b) ?_ polyIdentity polyFirstFrame
  apply polyFinite (List.finRange 8)
  intro a _
  refine polyEnumerate (f := fun z j => (List.finRange 8).flatMap fun b =>
    emitEdge (afterFrame (firstFrame z)) (afterFrame z).length a j b) ?_
    polyIdentity (polyFirstFrame.comp polyFirstFrame)
  apply polyFinite (List.finRange 8)
  intro b _
  exact polyEmitEdge a b
    ((polyFirstFrame.comp polyFirstFrame).comp polyAfterFrame)
    (polyFirstFrame.comp polyAfterFrame) polyAfterFrame

private theorem rawEdges_spec (w : List Bool) (es : List (ℕ × ℕ)) :
    rawEdges (delimit w ++ bitEncode es) = bitEncode (edges w.length es) := by
  have filtered (xs : List (Position × Position)) :
      bitEncode ((xs.filter fun pq => number pq.1 < number pq.2 ∧ related es pq.1 pq.2).map
        fun pq => (number pq.1, number pq.2)) =
      xs.flatMap (fun pq => emitEdge (bitEncode es) pq.1.1 pq.1.2 pq.2.1 pq.2.2) := by
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      simp only [List.filter_cons, List.flatMap_cons, emitEdge, rawRelated_spec,
        decide_eq_true_eq]
      split_ifs <;>
        simp_all [Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, emitEdge, rawRelated_spec]
  rw [edges, filtered]
  simp only [rawEdges, firstFrame_delimit, afterFrame_delimit]

private def assemble (c : List Bool) : List Bool :=
  delimit (encodeNat (8 * (firstFrame c).length)) ++
    (delimit (rawEdges c) ++ encodeNat (firstFrame c).length)

private theorem assemble_spec (w : List Bool) (es : List (ℕ × ℕ)) :
    assemble (delimit w ++ bitEncode es) = bitEncode (target w.length es) := by
  simp only [assemble, firstFrame_delimit, rawEdges_spec]
  change _ = delimit (encodeNat (w.length * 8)) ++ _
  rw [Nat.mul_comm w.length 8]
  rfl

open Classical in
private theorem decision_target {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n)
    (hlen : es.length ≤ n) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    independentDominatingSetTwoP3FreeDec (bitEncode (target n es)) =
      decide (∃ c, ColProper c es) := by
  classical
  have hw : WellFormed (target n es) :=
    ⟨target_simple n es, forbidden n es, hn, by dsimp [target]; omega⟩
  apply Bool.eq_iff_iff.mpr
  simp only [independentDominatingSetTwoP3FreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun h => coloring_of_feasible hlen h.2,
    fun ⟨c, hc⟩ => ⟨hw, feasible_of_coloring hn hb hc⟩⟩

private def prepare (x : List Bool) : List Bool :=
  delimit (List.replicate (6 * x.length) false) ++ firstFrame (afterFrame (convF x))

private theorem prepare_spec (n : ℕ) (es : List (ℕ × ℕ)) :
    prepare (encodeE n es) = delimit (List.replicate (6 * (encodeE n es).length) false) ++
      bitEncode (gad n es) := by
  rw [prepare, convF_encodeE]
  have enc (v k : ℕ) (E : List (ℕ × ℕ)) : bitEncode (v, E, k) =
      delimit (encodeNat v) ++ (delimit (bitEncode E) ++ encodeNat k) := rfl
  rw [GraphColoring.Hardness.target, enc, afterFrame_delimit, firstFrame_delimit]

private theorem gad_length (n : ℕ) (es : List (ℕ × ℕ)) :
    (gad n es).length = 6 * es.length := by
  induction es generalizing n with
  | nil => simp [gad]
  | cons e es ih => simp [gad, gadget, ih]; omega

/-- **SAT reduces to INDEPENDENT DOMINATING SET for 2P₃-free graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: per ISGCI (graphclasses.org, class gc_931, 2P3-free),
Independent dominating set is NP-complete, citing Zverovich, Satgraphs and independent domination.
Part 1 (2006). -/
public theorem satDec_polyManyOneRed_independentDominatingSetTwoP3Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentDominatingSetTwoP3FreeDec := by
  classical
  have outputPoly : IsPolyTime assemble := by
    apply polyPack _ (polyPack polyRawEdges (polyFirstFrame.comp polyLengthCode))
    simpa only [number, Fin.val_zero, Nat.add_zero] using polyNumber 0 polyFirstFrame
  have preparePoly : IsPolyTime prepare := by
    unfold prepare
    convert polyPack (polySize (Polynomial.C 6 * Polynomial.X))
      (isPolyTime_convF.comp (polyAfterFrame.comp polyFirstFrame)) using 2 with x
    simp
  refine ⟨assemble ∘ prepare ∘ reduceCol,
    (isPolyTime_reduceCol.comp preparePoly).comp outputPoly, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, hx, Function.comp_apply, Function.comp_apply,
    hx, prepare_spec, assemble_spec, List.length_replicate]
  have hlen : es.length ≤ (edgeBits es).length := by
    clear hx hb
    induction es with
    | nil => simp [edgeBits]
    | cons e es ih =>
        simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
        omega
  have hsize : n + 3 * es.length < 6 * (encodeE n es).length := by
    rw [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hcount : (gad n es).length ≤ 6 * (encodeE n es).length := by
    rw [gad_length, encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hw := wellFormed_target (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩)
  have hg : ∀ e ∈ gad n es,
      e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  rw [decision_target (by omega) hcount (fun e he =>
    ⟨(hg e he).1.trans_le hsize.le, (hg e he).2.1.trans_le hsize.le⟩)]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, decide_eq_true_eq,
    ← colorable_iff_exists_colProper hg]
  change _ ↔ (GraphColoring.Graph (GraphColoring.Hardness.target n es)).Colorable 3
  rw [colorable_target_iff hb]
  exact ⟨fun h => h.2, fun h => ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, h⟩⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3Free
