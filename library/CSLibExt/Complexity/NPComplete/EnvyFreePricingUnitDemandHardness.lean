/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.EnvyFreePricingUnitDemandDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DominatingSetCircleGraph
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to ENVY-FREE PRICING

This module proves `satDec_polyManyOneRed_envyFreePricing`: SAT reduces to ENVY-FREE PRICING for
unit-demand consumers with unlimited supply.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EnvyFreePricingUnitDemand

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open DominatingSetCircleGraph (DominatingSetCircleGraphInstance circleGraph
  dominatingSetCircleGraphDec DominatingSetCircleGraphFeasible)

-- The reduction starts from DOMINATING SET on circle graphs, whose vertices are the chords of an
-- instance. Every chord is an item and has two consumers: a vertex consumer who values its own
-- item at `2`, and a neighbourhood consumer who values at `1` its own item and the item of every
-- chord crossing it. The revenue bound is `3 n - K` for `n` chords and the bound `K`. Pricing a
-- dominating set at `1` and the other items at `2` earns `3 n` minus its size. Conversely, the
-- items priced at most `1` and the chords no such item neighbours together form a dominating set,
-- and every item priced at most `1` and every chord left undominated costs the seller `1`.

/-! ### The instance map -/

-- Two chords cross: one starts strictly inside the other and ends outside it.
private def crossB (c d : ℕ × ℕ) : Bool :=
  (decide (c.1 < d.1) && decide (d.1 < c.2) && decide (c.2 < d.2)) ||
    (decide (d.1 < c.1) && decide (c.1 < d.2) && decide (d.2 < c.2))

-- The valuations of the vertex consumer of chord `j`.
private def vertexRow (C : List (ℕ × ℕ)) (j : ℕ) : List ℕ :=
  C.zipIdx.map fun r => if r.2 = j then 2 else 0

-- The valuations of the neighbourhood consumer of the chord `q.1` with index `q.2`.
private def nbhdRow (C : List (ℕ × ℕ)) (q : (ℕ × ℕ) × ℕ) : List ℕ :=
  C.zipIdx.map fun r => if r.2 = q.2 ∨ crossB q.1 r.1 = true then 1 else 0

-- The vertex consumers, then the neighbourhood consumers.
private def rows (C : List (ℕ × ℕ)) : List (List ℕ) :=
  C.zipIdx.map (fun q => vertexRow C q.2) ++ C.zipIdx.map (nbhdRow C)

-- No two positions of the list hold the same entry.
private def nodupB (L : List ℕ) : Bool :=
  L.zipIdx.all fun p => L.zipIdx.all fun q => !(decide (p.2 < q.2) && decide (p.1 = q.1))

-- The chord model is well formed and `0 < K ≤ n`.
private def okB (i : DominatingSetCircleGraphInstance) : Bool :=
  i.1.all (fun c => decide (c.1 < c.2)) && nodupB (i.1.flatMap fun c => [c.1, c.2]) &&
    decide (0 < i.2) && !decide (i.1.length < i.2)

-- Malformed instances go to an instance whose row is too short, which is malformed.
private def toPricing (i : DominatingSetCircleGraphInstance) : EnvyFreePricingInstance :=
  if okB i then (i.1.length, rows i.1, 3 * i.1.length - i.2) else (1, [[]], 0)

/-! ### Facts about the map -/

private theorem nodupB_iff (L : List ℕ) : nodupB L = true ↔ L.Nodup := by
  rw [nodupB, List.all_eq_true, List.Nodup, List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij heq
    have h' := List.all_eq_true.mp (h (L[i], i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hi])))
      (L[j], j) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hj]))
    simp [hij, heq] at h'
  · rintro h ⟨x, i⟩ hx
    rw [List.all_eq_true]
    rintro ⟨y, j⟩ hy
    have hx' := List.mem_zipIdx_iff_getElem?.mp hx
    have hy' := List.mem_zipIdx_iff_getElem?.mp hy
    dsimp only at hx' hy'
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx'
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hy'
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
    by_cases hij : i < j
    · exact .inr (h i j hi hj hij)
    · exact .inl (Nat.le_of_not_lt hij)

private theorem okB_iff (i : DominatingSetCircleGraphInstance) :
    okB i = true ↔ DominatingSetCircleGraph.WellFormed i := by
  simp only [okB, DominatingSetCircleGraph.WellFormed, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, nodupB_iff, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

private theorem crossB_comm (c d : ℕ × ℕ) : crossB c d = crossB d c := by
  unfold crossB
  rw [Bool.or_comm]

private theorem adj_iff (C : List (ℕ × ℕ)) (j k : Fin C.length) :
    (circleGraph C).Adj j k ↔ crossB C[j] C[k] = true := by
  rw [circleGraph, SimpleGraph.fromRel_adj]
  simp only [crossB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun hjk => ?_, h⟩
    subst hjk
    omega

private theorem vertexRow_getD (C : List (ℕ × ℕ)) (j : ℕ) (k : Fin C.length) :
    (vertexRow C j).getD k 0 = if (k : ℕ) = j then 2 else 0 := by
  simp [vertexRow, List.getD_eq_getElem?_getD]

private theorem nbhdRow_getD (C : List (ℕ × ℕ)) (i k : Fin C.length) :
    (nbhdRow C (C[i], i)).getD k 0 =
      if (k : ℕ) = i ∨ crossB C[i] C[k] = true then 1 else 0 := by
  simp [nbhdRow, List.getD_eq_getElem?_getD]

private theorem length_rows (C : List (ℕ × ℕ)) : (rows C).length = C.length + C.length := by
  simp [rows]

private theorem rows_wellFormed (C : List (ℕ × ℕ)) (K : ℕ) : WellFormed (C.length, rows C, K) := by
  intro v hv
  simp only [rows, List.mem_append, List.mem_map] at hv
  rcases hv with ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩ <;> simp [vertexRow, nbhdRow]

/-! ### Correctness -/

section Correct

variable (C : List (ℕ × ℕ))

-- Consumers are numbered by `Fin (n + n)`: the vertex consumers first.
private def consumer : Fin (C.length + C.length) ≃ Fin (rows C).length :=
  finCongr (length_rows C).symm

private theorem get_rows_left (i : Fin C.length) :
    (rows C).get (consumer C (Fin.castAdd C.length i)) = vertexRow C i := by
  rw [show consumer C (Fin.castAdd C.length i) = ⟨i, by rw [length_rows]; have := i.isLt; omega⟩
    from Fin.ext rfl]
  simp [rows]

private theorem get_rows_right (i : Fin C.length) :
    (rows C).get (consumer C (Fin.natAdd C.length i)) = nbhdRow C (C[i], i) := by
  rw [show consumer C (Fin.natAdd C.length i) =
      ⟨C.length + i, by rw [length_rows]; have := i.isLt; omega⟩ from Fin.ext rfl]
  simp [rows]

private theorem sum_consumers (f : Fin (rows C).length → ℕ) :
    ∑ c, f c = ∑ i : Fin C.length, f (consumer C (Fin.castAdd C.length i)) +
      ∑ i : Fin C.length, f (consumer C (Fin.natAdd C.length i)) := by
  rw [← (consumer C).sum_comp, Fin.sum_univ_add]

-- A dominating set priced at `1`, the other items at `2`.
private theorem feasible_of_dominating {K : ℕ} {D : Finset (Fin C.length)} (hD : D.card ≤ K)
    (hdom : (circleGraph C).IsDominating ↑D) :
    EnvyFreePricingFeasible (C.length, rows C, 3 * C.length - K) := by
  classical
  have hu : ∀ j : Fin C.length, ∃ u ∈ D, u = j ∨ (circleGraph C).Adj u j := by
    intro j
    rcases hdom j with h | ⟨u, hu, hadj⟩
    · exact ⟨j, h, .inl rfl⟩
    · exact ⟨u, hu, .inr hadj⟩
  choose u huD hu using hu
  let p : Fin C.length → ℕ := fun k => if k ∈ D then 1 else 2
  have hp (k : Fin C.length) : 1 ≤ p k ∧ p k ≤ 2 := by
    simp only [p]
    split_ifs <;> omega
  refine ⟨p, fun c => Fin.addCases (fun i => some i) (fun i => some (u i)) ((consumer C).symm c),
    fun c => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (consumer C).surjective c
    refine Fin.addCases (fun i => ?_) (fun i => ?_) x
    · dsimp only
      rw [Equiv.symm_apply_apply, Fin.addCases_left, get_rows_left]
      refine ⟨?_, fun k => ?_⟩
      · simp only [utility]
        rw [vertexRow_getD, ite_eq_left rfl]
        have := hp i
        omega
      · by_cases hk : k = i
        · subst hk
          exact le_refl _
        · simp only [utility]
          rw [vertexRow_getD, vertexRow_getD, ite_eq_left rfl, ite_eq_right fun h => hk (Fin.ext h)]
          have := hp i
          have := hp k
          omega
    · dsimp only
      rw [Equiv.symm_apply_apply, Fin.addCases_right, get_rows_right]
      have hval : (u i : ℕ) = i ∨ crossB C[i] C[u i] = true := by
        rcases hu i with h | h
        · exact .inl (congrArg Fin.val h)
        · exact .inr (by rw [crossB_comm]; exact (adj_iff C (u i) i).mp h)
      have hpu : p (u i) = 1 := by simp [p, huD i]
      refine ⟨?_, fun k => ?_⟩
      · simp only [utility, nbhdRow_getD, ite_eq_left hval, hpu]
        omega
      · simp only [utility, nbhdRow_getD, ite_eq_left hval, hpu]
        have := hp k
        split_ifs <;> omega
  · have hcount : ∑ k, p k + D.card = 2 * C.length := by
      have h1 : ∀ k, p k + (if k ∈ D then 1 else 0) = 2 := fun k => by
        simp only [p]
        split_ifs <;> rfl
      have h2 : D.card = ∑ k, if k ∈ D then 1 else 0 := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        simp
      rw [h2, ← Finset.sum_add_distrib]
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    change 3 * C.length - K ≤ ∑ c, (Fin.addCases (fun i => some i) (fun i => some (u i))
      ((consumer C).symm c) : Option (Fin C.length)).elim 0 p
    rw [sum_consumers]
    simp only [Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right, Option.elim]
    have hpu : ∀ i, p (u i) = 1 := fun i => by simp [p, huD i]
    simp only [hpu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega

-- The items priced at most `1` and the chords none of them neighbours dominate the circle graph.
private theorem dominating_of_feasible {K : ℕ} (hK : K ≤ C.length)
    (h : EnvyFreePricingFeasible (C.length, rows C, 3 * C.length - K)) :
    ∃ D : Finset (Fin C.length), D.card ≤ K ∧ (circleGraph C).IsDominating ↑D := by
  classical
  obtain ⟨p, a, hdem, hrev⟩ := h
  let dom : Fin C.length → Prop := fun j =>
    ∃ k, p k ≤ 1 ∧ ((k : ℕ) = j ∨ crossB C[j] C[k] = true)
  set S : Finset (Fin C.length) := Finset.univ.filter fun k => p k ≤ 1 with hS
  set U : Finset (Fin C.length) := Finset.univ.filter fun j => ¬ dom j with hU
  have hcard (T : Finset (Fin C.length)) : ∑ i, (if i ∈ T then 1 else 0) = T.card := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.card_eq_sum_ones]
  -- each vertex consumer pays at most `2`, and at most `1` for an item of `S`
  have hvb (i : Fin C.length) :
      (a (consumer C (Fin.castAdd C.length i))).elim 0 p + (if i ∈ S then 1 else 0) ≤ 2 := by
    have hd := hdem (consumer C (Fin.castAdd C.length i))
    change InDemandSet ((rows C).get _) p _ at hd
    rw [get_rows_left] at hd
    have hSi : i ∈ S → p i ≤ 1 := fun h => (Finset.mem_filter.mp h).2
    cases ha : a (consumer C (Fin.castAdd C.length i)) with
    | none =>
      simp only [Option.elim]
      split_ifs <;> omega
    | some k =>
      rw [ha] at hd
      have h0 := hd.1
      simp only [utility] at h0
      rw [vertexRow_getD] at h0
      simp only [Option.elim]
      by_cases hk : (k : ℕ) = i
      · obtain rfl : k = i := Fin.ext hk
        rw [ite_eq_left rfl] at h0
        by_cases hki : k ∈ S
        · rw [ite_eq_left hki]
          have := hSi hki
          omega
        · rw [ite_eq_right hki]
          omega
      · rw [ite_eq_right hk] at h0
        split_ifs <;> omega
  -- each neighbourhood consumer pays at most `1`, and nothing for an undominated chord
  have hnb (i : Fin C.length) :
      (a (consumer C (Fin.natAdd C.length i))).elim 0 p + (if i ∈ U then 1 else 0) ≤ 1 := by
    have hd := hdem (consumer C (Fin.natAdd C.length i))
    change InDemandSet ((rows C).get _) p _ at hd
    rw [get_rows_right] at hd
    have hUi : i ∈ U → ¬ dom i := fun h => (Finset.mem_filter.mp h).2
    cases ha : a (consumer C (Fin.natAdd C.length i)) with
    | none =>
      simp only [Option.elim]
      split_ifs <;> omega
    | some k =>
      rw [ha] at hd
      have h0 := hd.1
      simp only [utility] at h0
      rw [nbhdRow_getD] at h0
      simp only [Option.elim]
      by_cases hk : (k : ℕ) = i ∨ crossB C[i] C[k] = true
      · rw [ite_eq_left hk] at h0
        by_cases hpk : p k ≤ 1
        · have hdi : dom i := ⟨k, hpk, hk⟩
          rw [ite_eq_right fun hi => hUi hi hdi]
          omega
        · omega
      · rw [ite_eq_right hk] at h0
        split_ifs <;> omega
  refine ⟨S ∪ U, ?_, fun v => ?_⟩
  · have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hvb i
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hnb i
    rw [Finset.sum_add_distrib, hcard] at h1 h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1 h2
    change 3 * C.length - K ≤ _ at hrev
    rw [sum_consumers] at hrev
    have hu := Finset.card_union_le S U
    omega
  · by_cases hd : dom v
    · obtain ⟨k, hk, hkv | hkv⟩ := hd
      · obtain rfl : k = v := Fin.ext hkv
        exact .inl (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)))
      · refine .inr ⟨k, Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)), ?_⟩
        rw [adj_iff, crossB_comm]
        exact hkv
    · exact .inl (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)))

end Correct

private theorem toPricing_correct (i : DominatingSetCircleGraphInstance) :
    (DominatingSetCircleGraph.WellFormed i ∧ DominatingSetCircleGraphFeasible i) ↔
      (WellFormed (toPricing i) ∧ EnvyFreePricingFeasible (toPricing i)) := by
  by_cases hb : okB i = true
  · have hw := (okB_iff i).mp hb
    rw [show toPricing i = (i.1.length, rows i.1, 3 * i.1.length - i.2) by simp [toPricing, hb]]
    refine ⟨fun h => ⟨rows_wellFormed i.1 _, ?_⟩, fun h => ⟨hw, ?_⟩⟩
    · obtain ⟨D, hD, hdom⟩ := h.2
      exact feasible_of_dominating i.1 hD hdom
    · exact dominating_of_feasible i.1 hw.2.2.2 h.2
  · rw [show toPricing i = (1, [[]], 0) by simp [toPricing, hb]]
    exact ⟨fun h => absurd ((okB_iff i).mpr h.1) hb, fun h => absurd (h.1 [] (by simp)) (by simp)⟩

/-! ### The reduction is polynomial-time -/

private theorem foldl_and_eq {α : Type} (t : α → Bool) (l : List α) (b : Bool) :
    l.foldl (fun c a => c && t a) b = (b && l.all t) := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih => simp [ih, Bool.and_assoc]

-- A test of every entry of a list, as a fold whose accumulator is one bit.
private theorem polyRaw_all {γ α : Type} [BitstringEncoding γ] [BitstringEncoding α]
    {xs : γ → List α} {t : γ → α → Bool} (hxs : PolyRaw xs)
    (ht : PolyRaw fun q : γ × α => t q.1 q.2) : PolyRaw fun c => (xs c).all (t c) := by
  have hl := PolyRaw.listMap (h := xs) (f := fun c a => (c, a)) hxs
    (PolyRaw.pair PolyRaw.fst PolyRaw.snd)
  have hf : PolyRaw fun q : Bool × (γ × α) => q.1 && t q.2.1 q.2.2 :=
    PolyRaw.boolOp (· && ·) PolyRaw.fst (PolyRaw.snd.comp ht)
  have hfold := PolyRaw.foldl hf (Polynomial.C 1) fun _ _ => by simp [PolyRaw.encode_bool]
  refine ((PolyRaw.pair (PolyRaw.const true) hl).comp hfold).congr fun c => ?_
  simp only [List.foldl_map, foldl_and_eq, Bool.true_and]

private theorem polyRaw_crossB {γ : Type} [BitstringEncoding γ] {c d : γ → ℕ × ℕ}
    (hc : PolyRaw c) (hd : PolyRaw d) : PolyRaw fun x => crossB (c x) (d x) := by
  have lt {f g : γ → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun x => decide (f x < g x) :=
    (PolyRaw.pair hf hg).comp PolyRaw.natLt
  have c1 := hc.comp PolyRaw.fst
  have c2 := hc.comp PolyRaw.snd
  have d1 := hd.comp PolyRaw.fst
  have d2 := hd.comp PolyRaw.snd
  exact (PolyRaw.boolOp (· || ·)
    (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) (lt c1 d1) (lt d1 c2)) (lt c2 d2))
    (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) (lt d1 c1) (lt c1 d2)) (lt d2 c2))).congr
    fun x => rfl

private theorem polyRaw_toPricing : PolyRaw toPricing := by
  have hC : PolyRaw fun i : DominatingSetCircleGraphInstance => i.1 := PolyRaw.fst
  have hK : PolyRaw fun i : DominatingSetCircleGraphInstance => i.2 := PolyRaw.snd
  have hn : PolyRaw fun i : DominatingSetCircleGraphInstance => i.1.length :=
    hC.comp PolyRaw.length
  -- the test of the instance
  have hinc : PolyRaw fun i : DominatingSetCircleGraphInstance =>
      i.1.all fun c => decide (c.1 < c.2) :=
    polyRaw_all (xs := fun i : DominatingSetCircleGraphInstance => i.1)
      (t := fun _ c => decide (c.1 < c.2)) hC
      ((PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.snd)).comp
        PolyRaw.natLt)
  have hends : PolyRaw fun i : DominatingSetCircleGraphInstance =>
      i.1.flatMap fun c => [c.1, c.2] :=
    PolyRaw.listFlatMap (h := fun i : DominatingSetCircleGraphInstance => i.1)
      (f := fun _ c => [c.1, c.2]) hC
      (PolyRaw.cons (PolyRaw.snd.comp PolyRaw.fst)
        (PolyRaw.singleton (PolyRaw.snd.comp PolyRaw.snd)))
  have hz : PolyRaw fun i : DominatingSetCircleGraphInstance =>
      (i.1.flatMap fun c => [c.1, c.2]).zipIdx := hends.comp PolyRaw.zipIdx
  have hinner : PolyRaw fun x : DominatingSetCircleGraphInstance × (ℕ × ℕ) =>
      (x.1.1.flatMap fun c => [c.1, c.2]).zipIdx.all fun q =>
        !(decide (x.2.2 < q.2) && decide (x.2.1 = q.1)) :=
    polyRaw_all (xs := fun x : DominatingSetCircleGraphInstance × (ℕ × ℕ) =>
        (x.1.1.flatMap fun c => [c.1, c.2]).zipIdx)
      (t := fun x q => !(decide (x.2.2 < q.2) && decide (x.2.1 = q.1))) (PolyRaw.fst.comp hz)
      (PolyRaw.boolOp (fun b _ => !b) (PolyRaw.boolOp (· && ·)
        ((PolyRaw.pair (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd))
          (PolyRaw.snd.comp PolyRaw.snd)).comp PolyRaw.natLt)
        ((PolyRaw.pair (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst))
          (PolyRaw.snd.comp PolyRaw.fst)).comp PolyRaw.natEq)) (PolyRaw.const true))
  have hnodup : PolyRaw fun i : DominatingSetCircleGraphInstance =>
      nodupB (i.1.flatMap fun c => [c.1, c.2]) :=
    (polyRaw_all (xs := fun i : DominatingSetCircleGraphInstance =>
        (i.1.flatMap fun c => [c.1, c.2]).zipIdx)
      (t := fun (i : DominatingSetCircleGraphInstance) (p : ℕ × ℕ) =>
        (i.1.flatMap fun c => [c.1, c.2]).zipIdx.all fun q =>
          !(decide (p.2 < q.2) && decide (p.1 = q.1))) hz hinner).congr fun i => rfl
  have hok : PolyRaw okB :=
    (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) hinc hnodup)
      ((PolyRaw.pair (PolyRaw.const 0) hK).comp PolyRaw.natLt))
      (PolyRaw.boolOp (fun b _ => !b) ((PolyRaw.pair hn hK).comp PolyRaw.natLt)
        (PolyRaw.const true))).congr fun i => rfl
  -- the valuations
  have hvrow : PolyRaw fun x : DominatingSetCircleGraphInstance × ((ℕ × ℕ) × ℕ) =>
      vertexRow x.1.1 x.2.2 :=
    (PolyRaw.listMapIdx (h := fun x : DominatingSetCircleGraphInstance × ((ℕ × ℕ) × ℕ) => x.1.1)
      (f := fun x r => if decide (r.2 = x.2.2) then 2 else 0) (PolyRaw.fst.comp hC)
      (PolyRaw.ite ((PolyRaw.pair (PolyRaw.snd.comp PolyRaw.snd)
          (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd))).comp PolyRaw.natEq)
        (PolyRaw.const 2) (PolyRaw.const 0))).congr fun x => by simp [vertexRow]
  have hnrow : PolyRaw fun x : DominatingSetCircleGraphInstance × ((ℕ × ℕ) × ℕ) =>
      nbhdRow x.1.1 x.2 :=
    (PolyRaw.listMapIdx (h := fun x : DominatingSetCircleGraphInstance × ((ℕ × ℕ) × ℕ) => x.1.1)
      (f := fun x r => if (decide (r.2 = x.2.2) || crossB x.2.1 r.1) then 1 else 0)
      (PolyRaw.fst.comp hC)
      (PolyRaw.ite (PolyRaw.boolOp (· || ·)
          ((PolyRaw.pair (PolyRaw.snd.comp PolyRaw.snd)
            (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd))).comp PolyRaw.natEq)
          (polyRaw_crossB (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst))
            (PolyRaw.snd.comp PolyRaw.fst)))
        (PolyRaw.const 1) (PolyRaw.const 0))).congr fun x => by simp [nbhdRow]
  have hrows : PolyRaw fun i : DominatingSetCircleGraphInstance => rows i.1 :=
    PolyRaw.append
      (PolyRaw.listMapIdx (h := fun i : DominatingSetCircleGraphInstance => i.1)
        (f := fun i q => vertexRow i.1 q.2) hC hvrow)
      (PolyRaw.listMapIdx (h := fun i : DominatingSetCircleGraphInstance => i.1)
        (f := fun i q => nbhdRow i.1 q) hC hnrow)
  exact (PolyRaw.ite hok (PolyRaw.pair hn (PolyRaw.pair hrows
    (PolyRaw.natSub (PolyRaw.natMul (PolyRaw.const 3) hn) hK))) (PolyRaw.const (1, [[]], 0))).congr
    fun i => rfl

/-! ### The reduction -/

/-- **SAT reduces to ENVY-FREE PRICING for unit-demand consumers with unlimited supply.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Guruswami et al. (2005), Section 1 and Theorem 3.1
(hardness with unlimited supply). -/
public theorem satDec_polyManyOneRed_envyFreePricing :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec envyFreePricingDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans
    DominatingSetCircleGraph.satDec_polyManyOneRed_dominatingSetCircleGraph
    ⟨fun x => bitEncode ((bitDecode (α := DominatingSetCircleGraphInstance) x).elim (1, [[]], 0)
        toPricing),
      (PolyRaw.decodeElim
        (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
          polyCanonical_nat)) polyCanonical_nat)
        (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod
          FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)) FrameLoop.polyDecodable_nat)
        polyRaw_toPricing (1, [[]], 0)).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := DominatingSetCircleGraphInstance) x with
  | none =>
    simp [dominatingSetCircleGraphDec, envyFreePricingDec, hx, bitDecode_bitEncode, WellFormed]
  | some i =>
    simp only [dominatingSetCircleGraphDec, envyFreePricingDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (toPricing_correct i)

end MetaMathlibExt.Complexity.NPComplete.EnvyFreePricingUnitDemand
