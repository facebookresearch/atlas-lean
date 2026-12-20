/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinSumMulticenterDefs
import CSLibExt.Complexity.NPComplete.CompetitiveLocationMedianoidMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith

/-!
# MIN-SUM MULTICENTER belongs to NP

Fix the walks witnessing service at each real point. Moving this point along its edge
changes their weighted cost affinely, so one endpoint is no more expensive. After rounding,
use shortest walks to the resulting vertex set, breaking ties by the number of edges.

The verifier checks distance labels locally, with strictly decreasing hop counts even
on zero-length edges. A permutation of the vertices bounds the loops independently of the
binary vertex count. Running sums certify the weighted cost, compared by cross multiplication.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinSumMulticenter

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open CompetitiveLocationMedianoid (Bits Reads Tests selfRead pack_ok entry_bound image_vertices)

private abbrev Input := MinSumMulticenterInstance
private abbrev Edge := ℕ × ℕ × ℕ

variable {i : Input}

/-! ### Moving the centres to vertices -/

private def Reaches (i : Input) (v a : Fin i.1) (d : ℕ) : Prop :=
  ∃ w : (Graph i).Walk v a, walkLength i w = d

-- The same route, possibly extended along the edge, yields bounds at both endpoints.
private theorem endpoints {v a b : Fin i.1} {t r : ℝ} (hp : OnGraph i (a, b, t))
    (h : DistLE i v (a, b, t) r) :
    ∃ (x y : ℕ) (z : ℝ), Reaches i v a x ∧ Reaches i v b y ∧
      (x : ℝ) ≤ r + z * t ∧ (y : ℝ) ≤ r - z * ((edgeLength i s(a, b) : ℝ) - t) := by
  simp only [OnGraph, DistLE] at hp h
  rcases hp with ⟨rfl, rfl⟩ | ⟨hab, -, -⟩
  · have hw : ∃ w : (Graph i).Walk v a, (walkLength i w : ℝ) ≤ r := by
      rcases h with ⟨w, hw⟩ | ⟨w, hw⟩
      · exact ⟨w, by simpa using hw⟩
      · exact ⟨w, by linarith [Nat.cast_nonneg (α := ℝ) (edgeLength i s(a, a))]⟩
    obtain ⟨w, hw⟩ := hw
    exact ⟨_, _, 0, ⟨w, rfl⟩, ⟨w, rfl⟩, by simpa using hw, by simpa using hw⟩
  rcases h with ⟨w, hw⟩ | ⟨w, hw⟩
  · refine ⟨_, _, -1, ⟨w, rfl⟩, ⟨w.concat hab, rfl⟩, by linarith, ?_⟩
    simp [walkLength] at hw ⊢
    linarith
  · refine ⟨_, _, 1, ⟨w.concat hab.symm, rfl⟩, ⟨w, rfl⟩, ?_, by linarith⟩
    simp [walkLength, Sym2.eq_swap (a := b) (b := a)] at hw ⊢
    linarith

private theorem round_centres (hf : MinSumMulticenterFeasible i) :
    ∃ S : Finset (Fin i.1), S.card ≤ i.2.2.2.1 ∧ ∃ d : Fin i.1 → ℕ,
      (∀ v, ∃ u ∈ S, Reaches i v u (d v)) ∧
      ∑ v, (weight i v : ℝ) * d v ≤ (i.2.2.2.2.1 : ℝ) / i.2.2.2.2.2 := by
  classical
  obtain ⟨P, hk, hp, r, hr, hsum⟩ := hf
  choose f hm hd using hr
  choose x y z hx hy ha hb using fun v => endpoints (hp _ (hm v)) (hd v)
  let W (v : Fin i.1) : ℝ := weight i v
  let fibre (p : Fin i.1 × Fin i.1 × ℝ) := Finset.univ.filter fun v => f v = p
  let left (p : Fin i.1 × Fin i.1 × ℝ) := ∑ v ∈ fibre p, W v * z v ≤ 0
  let c (p : Fin i.1 × Fin i.1 × ℝ) := if left p then p.1 else p.2.1
  let d (v : Fin i.1) := if left (f v) then x v else y v
  refine ⟨P.image c, Finset.card_image_le.trans hk, d, fun v =>
    ⟨_, Finset.mem_image_of_mem c (hm v), ?_⟩, le_trans ?_ hsum⟩
  · unfold c d
    split
    · exact hx v
    · exact hy v
  have maps : ∀ v ∈ Finset.univ, f v ∈ P := fun v _ => hm v
  rw [← Finset.sum_fiberwise_of_maps_to maps, ← Finset.sum_fiberwise_of_maps_to maps
    (fun v => (weight i v : ℝ) * r v)]
  refine Finset.sum_le_sum fun p h => ?_
  have ht : 0 ≤ p.2.2 ∧ p.2.2 ≤ (edgeLength i s(p.1, p.2.1) : ℝ) := by
    rcases hp p h with ⟨-, he⟩ | ⟨-, he⟩
    · simp [he]
    · exact he
  let delta := if left p then p.2.2 else -((edgeLength i s(p.1, p.2.1) : ℝ) - p.2.2)
  have hdelta : (∑ v ∈ fibre p, W v * z v) * delta ≤ 0 := by
    unfold delta
    split
    · exact mul_nonpos_of_nonpos_of_nonneg ‹left p› ht.1
    · exact mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge ‹¬left p›)
        (neg_nonpos.mpr (sub_nonneg.mpr ht.2))
  refine le_trans ?_ (add_le_of_nonpos_right hdelta)
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v hv => ?_
  have he := (Finset.mem_filter.mp hv).2
  change W v * (d v : ℝ) ≤ W v * r v + W v * z v * delta
  rw [mul_assoc, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h₁ := ha v
  have h₂ := hb v
  rw [he] at h₁ h₂
  unfold d delta
  rw [he]
  split
  · exact h₁
  · simpa only [mul_neg, ← sub_eq_add_neg] using h₂

/-! ### Integer labels and the verifier -/

-- Centres, vertex enumeration, distances, hop counts, and prefix sums.
private abbrev Cert := List ℕ × List ℕ × List ℕ × List ℕ × List ℕ

private def Step (i : Input) (D H : List ℕ) (v u : ℕ) : Prop :=
  H.getD u 0 < H.getD v 0 ∧ ∃ e ∈ i.2.1,
    ((v = e.1 ∧ u = e.2.1) ∨ (v = e.2.1 ∧ u = e.1)) ∧ e.2.2 + D.getD u 0 = D.getD v 0

-- Zero extension makes the labels total even for short lists. They need only give
-- upper bounds: a centre may have positive cost and the initial sum may be positive.
private def Check (i : Input) (c : Cert) : Prop :=
  let F := c.1
  let V := c.2.1
  let D := c.2.2.1
  let H := c.2.2.2.1
  let T := c.2.2.2.2
  WellFormed i ∧ F.length ≤ i.2.2.2.1 ∧ (∀ u ∈ F, u < i.1) ∧ V.Nodup ∧ V.length = i.1 ∧
    (∀ v ∈ V, v < i.1 ∧ (v ∈ F ∨ ∃ u ∈ V, Step i D H v u) ∧
      T.getD v 0 + i.2.2.1.getD v 0 * D.getD v 0 = T.getD (v + 1) 0) ∧
    T.getD i.1 0 * i.2.2.2.2.2 ≤ i.2.2.2.2.1

private instance instDecidableCheck (i : Input) (c : Cert) : Decidable (Check i c) := by
  unfold Check WellFormed Step
  dsimp only
  infer_instance

private def verify (q : Bits × Bits) : Bool :=
  match bitDecode (α := Input) q.1, bitDecode (α := Cert) q.2 with
  | some i, some c => decide (Check i c)
  | _, _ => false

private theorem step_iff (hw : WellFormed i) {D H : List ℕ} (v u : Fin i.1) :
    Step i D H v u ↔ H.getD u 0 < H.getD v 0 ∧ (Graph i).Adj v u ∧
      edgeLength i s(v, u) + D.getD u 0 = D.getD v 0 := by
  let hasEnds (e : Edge) := s(v.val, u.val) = s(e.1, e.2.1)
  have adj : (Graph i).Adj v u ↔ ∃ e ∈ i.2.1, hasEnds e := by
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_map,
      Prod.mk.injEq, hasEnds, Sym2.eq_iff]
    have ne : ∀ e ∈ i.2.1, e.1 ≠ e.2.1 := fun e h => (hw.1.2 e h).2.2.1
    grind
  have value (e : Edge) (he : e ∈ i.2.1) (hm : hasEnds e) : edgeLength i s(v, u) = e.2.2 := by
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
      (show ∃ f ∈ i.2.1, decide (s(v.val, u.val) = s(f.1, f.2.1)) = true from
        ⟨e, he, decide_eq_true hm⟩))
    have hmem := List.mem_of_find?_eq_some hf
    have hm' := List.find?_some hf
    have eq := Sym2.eq_iff.mp (Eq.trans (Eq.symm hm) (of_decide_eq_true hm'))
    have rev := (hw.1.2 e he).2.2.2
    have ef : e = f := List.inj_on_of_nodup_map hw.1.1 he hmem (by
      simp only [List.mem_map, Prod.mk.injEq] at rev ⊢
      grind)
    subst f
    rw [edgeLength, Sym2.map_mk, hf]
    rfl
  simp only [Step, ← Sym2.eq_iff, adj]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨e, he, hm, h⟩
    exact ⟨⟨e, he, hm⟩, by rw [value e he hm]; exact h⟩
  · rintro ⟨⟨e, he, hm⟩, h⟩
    exact ⟨e, he, hm, by rw [← value e he hm]; exact h⟩

private def cost (i : Input) (D : List ℕ) (n : ℕ) : ℕ :=
  ∑ v ∈ Finset.range n, i.2.2.1.getD v 0 * D.getD v 0

private theorem cost_iff (hw : WellFormed i) (D : List ℕ) :
    cost i D i.1 * i.2.2.2.2.2 ≤ i.2.2.2.2.1 ↔
    ∑ v, (weight i v : ℝ) * D.getD v 0 ≤ (i.2.2.2.2.1 : ℝ) / i.2.2.2.2.2 := by
  have hq : (0 : ℝ) < i.2.2.2.2.2 := by exact_mod_cast hw.2.2.2.2.2
  rw [cost, Finset.sum_range, le_div_iff₀ hq]
  unfold weight
  norm_cast

private theorem sound {c : Cert} (h : Check i c) : WellFormed i ∧ MinSumMulticenterFeasible i := by
  classical
  obtain ⟨F, V, D, H, T⟩ := c
  obtain ⟨hw, hk, hF, hV, hn, hs, ht⟩ := h
  have full : V.toFinset = Finset.range i.1 := by
    refine Finset.eq_of_subset_of_card_le (fun v hv => Finset.mem_range.mpr
      (hs v (List.mem_toFinset.mp hv)).1) ?_
    rw [List.toFinset_card_of_nodup hV, Finset.card_range, hn]
  have mem (v : ℕ) (hv : v < i.1) : v ∈ V :=
    List.mem_toFinset.mp (full.symm ▸ Finset.mem_range.mpr hv)
  let S := Finset.univ.filter fun u : Fin i.1 => u.val ∈ F
  have walk (v : Fin i.1) : ∃ u ∈ S, ∃ w : (Graph i).Walk v u, walkLength i w ≤ D.getD v 0 := by
    induction v using WellFounded.induction (measure (fun v : Fin i.1 => H.getD v 0)).wf with
    | h v ih =>
      rcases (hs v (mem v v.isLt)).2.1 with hv | ⟨a, ha, hstep⟩
      · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, .nil, Nat.zero_le _⟩
      let u : Fin i.1 := ⟨a, (hs a ha).1⟩
      obtain ⟨hlt, hadj, he⟩ := (step_iff hw v u).mp hstep
      obtain ⟨b, hb, w, hl⟩ := ih u hlt
      refine ⟨b, hb, .cons hadj w, ?_⟩
      rw [← he]
      simpa [walkLength] using Nat.add_le_add_left hl (edgeLength i s(v, u))
  refine ⟨hw, S.image (fun u => (u, u, (0 : ℝ))), Finset.card_image_le.trans ?_, ?_,
    fun v => D.getD v 0, fun v => ?_, (cost_iff hw D).mp ?_⟩
  · rw [← Finset.card_image_of_injective S Fin.val_injective, image_vertices _ _ hF]
    exact (List.toFinset_card_le _).trans hk
  · intro p hp
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp
    exact .inl ⟨rfl, rfl⟩
  · obtain ⟨u, hu, w, hl⟩ := walk v
    exact ⟨_, Finset.mem_image_of_mem _ hu, .inl ⟨w, by simpa using hl⟩⟩
  · have le (n : ℕ) (hn : n ≤ i.1) : cost i D n ≤ T.getD n 0 := by
      induction n with
      | zero => simp [cost]
      | succ n ih =>
        rw [cost, Finset.sum_range_succ, ← (hs n (mem n hn)).2.2]
        exact Nat.add_le_add_right (ih (by omega)) _
    exact (Nat.mul_le_mul_right _ (le _ le_rfl)).trans ht

/-! ### Constructing a short certificate -/

-- First minimise distance, then the hop count among walks attaining this distance.
private def Best (S : Finset (Fin i.1)) (v : Fin i.1) (d k : ℕ) : Prop :=
  ∀ u ∈ S, ∀ w : (Graph i).Walk v u,
    d ≤ walkLength i w ∧ (walkLength i w = d → k ≤ w.length)

private theorem shortest {S : Finset (Fin i.1)} {v : Fin i.1} {d : ℕ}
    (h : ∃ u ∈ S, Reaches i v u d) :
    ∃ u, ∃ w : (Graph i).Walk v u, u ∈ S ∧ Best (i := i) S v (walkLength i w) w.length := by
  classical
  have e : ∃ n, ∃ u ∈ S, Reaches i v u n := ⟨d, h⟩
  have f : ∃ k, ∃ u ∈ S, ∃ w : (Graph i).Walk v u, walkLength i w = Nat.find e ∧ w.length = k := by
    obtain ⟨u, hu, w, hw⟩ := Nat.find_spec e
    exact ⟨_, u, hu, w, hw, rfl⟩
  obtain ⟨u, hu, w, hw, hk⟩ := Nat.find_spec f
  refine ⟨u, w, hu, ?_⟩
  rw [hw, hk]
  exact fun a ha p => ⟨Nat.find_min' e ⟨a, ha, p, rfl⟩,
    fun hp => Nat.find_min' f ⟨a, ha, p, hp, rfl⟩⟩

private theorem get_ofFn {n : ℕ} (f : Fin n → ℕ) {a : ℕ} (h : a < n) :
    (List.ofFn f).getD a 0 = f ⟨a, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_ofFn]

private theorem labels (hw : WellFormed i) (hf : MinSumMulticenterFeasible i) {B : ℕ}
    (hb : ∀ e ∈ i.2.1, e.2.2 ≤ B) :
    ∃ c, Check i c ∧ c.1.length ≤ i.1 ∧ (∀ u ∈ c.1, u < i.1) ∧
      c.2.1 = List.range i.1 ∧ c.2.2.1.length = i.1 ∧ (∀ d ∈ c.2.2.1, d ≤ i.1 * B) ∧
      c.2.2.2.1.length = i.1 ∧ (∀ k ∈ c.2.2.2.1, k < i.1) ∧
      c.2.2.2.2.length = i.1 + 1 ∧ ∀ t ∈ c.2.2.2.2, t ≤ i.2.2.2.2.1 := by
  classical
  obtain ⟨S, hk, d, hd, hsum⟩ := round_centres hf
  choose u w hu best using fun v => shortest (hd v)
  let F := S.toList.map Fin.val
  let D := List.ofFn fun v => walkLength i (w v)
  let H := List.ofFn fun v => (w v).length
  let T := List.ofFn fun a : Fin (i.1 + 1) => cost i D a
  have hF : ∀ a ∈ F, a < i.1 := by
    intro a ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    exact b.isLt
  have hcost : cost i D i.1 * i.2.2.2.2.2 ≤ i.2.2.2.2.1 := by
    apply (cost_iff hw D).mpr
    refine le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_
      (Nat.cast_nonneg _)) hsum
    obtain ⟨a, ha, p, rfl'⟩ := hd v
    rw [show D.getD v 0 = _ from get_ofFn _ v.isLt, ← rfl']
    exact_mod_cast (best v a ha p).1
  have next (v : Fin i.1) : v.val ∈ F ∨ ∃ a ∈ List.range i.1, Step i D H v a := by
    have hv := best v
    have hu' := hu v
    have dv : D.getD v 0 = walkLength i (w v) := get_ofFn _ v.isLt
    have kv : H.getD v 0 = (w v).length := get_ofFn _ v.isLt
    generalize w v = p at hv dv kv
    generalize u v = a at hu' p
    cases p with
    | nil => exact .inl (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hu', rfl⟩)
    | @cons _ y a h p =>
      have eq : walkLength i (w y) = walkLength i p := by
        apply le_antisymm (best y a hu' p).1
        have le := (hv _ (hu y) (.cons h (w y))).1
        simpa [walkLength] using le
      have le := (best y a hu' p).2 eq.symm
      refine .inr ⟨y, List.mem_range.mpr y.isLt, (step_iff hw v y).mpr ?_⟩
      rw [dv, kv, show D.getD y 0 = walkLength i (w y) from get_ofFn _ y.isLt,
        show H.getD y 0 = (w y).length from get_ofFn _ y.isLt, eq]
      exact ⟨Nat.lt_succ_of_le le, h, by simp [walkLength]⟩
  have hops (v : Fin i.1) : (w v).length < i.1 := by
    have sub := ((w v).edges_bypass_sublist_edges.map (edgeLength i)).sum_le_sum (by simp)
    have hl := best v _ (hu v) (w v).bypass
    exact (hl.2 (le_antisymm sub hl.1)).trans_lt (by simpa using (w v).bypass_isPath.length_lt)
  refine ⟨(F, List.range i.1, D, H, T), ⟨hw, by simpa [F] using hk, hF, List.nodup_range,
    List.length_range, ?_, ?_⟩, by simpa [F] using hk.trans hw.2.2.2.1, hF, rfl, List.length_ofFn,
    ?_, List.length_ofFn, ?_, List.length_ofFn, ?_⟩
  · intro a ha
    have h := List.mem_range.mp ha
    refine ⟨h, next ⟨a, h⟩, ?_⟩
    change T.getD a 0 + i.2.2.1.getD a 0 * D.getD a 0 = T.getD (a + 1) 0
    simp only [T, get_ofFn _ (Nat.lt_succ_of_lt h), get_ofFn _ (Nat.succ_lt_succ h), cost,
      Finset.sum_range_succ]
  · simpa only [T, get_ofFn _ (Nat.lt_succ_self i.1)] using hcost
  · intro d hd
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hd
    refine (List.sum_le_length_nsmul _ B ?_).trans ?_
    · intro b hb'
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hb'
      unfold edgeLength
      cases he : i.2.1.find? (fun e => decide (s.map Fin.val = s(e.1, e.2.1))) with
      | none => exact Nat.zero_le _
      | some e => exact hb e (List.mem_of_find?_eq_some he)
    · simpa using Nat.mul_le_mul_right B (hops v).le
  · intro k hk'
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hk'
    exact hops v
  · intro t ht
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp ht
    have le : cost i D a ≤ cost i D i.1 := Finset.sum_le_sum_of_subset
      (Finset.range_mono (Nat.le_of_lt_succ a.isLt))
    exact le.trans ((Nat.le_mul_of_pos_right _ hw.2.2.2.2.2).trans hcost)

private theorem complete {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : MinSumMulticenterFeasible i) :
    ∃ c, Check i c ∧ (bitEncode c).length ≤ 64 * (x.length + 1) ^ 2 := by
  let N := x.length + 1
  have size {s : Bits} {a : ℕ} (h : bitDecode s = some a) : a.size ≤ s.length + 1 := by
    rw [← (show decodeNat s = a from Option.some.inj h)]
    exact MaximumWeightConnectedSubgraph.size_decodeNat_le s
  have edges := (decode_pair_fields (decode_pair_fields hx).2).1
  have weights := (decode_pair_fields (decode_pair_fields (decode_pair_fields hx).2).2).1
  have lengths (s : Bits) := length_frames s
  have h₀ := lengths x
  have h₁ := lengths (afterFrame x)
  have h₂ := lengths (afterFrame (afterFrame x))
  have h₃ := lengths (afterFrame (afterFrame (afterFrame x)))
  have h₄ := lengths (afterFrame (afterFrame (afterFrame (afterFrame x))))
  have hn : i.1 + 1 ≤ N := by
    have := decoded_list_length_le weights
    rw [hw.2.1] at this
    unfold N
    omega
  have hp : i.2.2.2.2.1.size ≤ N := by
    refine (size (decode_pair_fields (decode_pair_fields (decode_pair_fields (decode_pair_fields
      (decode_pair_fields hx).2).2).2).2).1).trans ?_
    unfold N
    omega
  have hb : ∀ e ∈ i.2.1, e.2.2 ≤ 2 ^ N := by
    refine entry_bound (fun e : Edge => e.2.2) (fun s e h => ?_) edges (x := x) (by omega)
    exact (size (decode_pair_fields (decode_pair_fields h).2).2).trans
      (Nat.add_le_add_right ((length_afterFrame_le _).trans (length_afterFrame_le _)) 1)
  obtain ⟨⟨F, V, D, H, T⟩, hc, hF, hf', rfl, hD, hd, hH, hh, hT, ht⟩ := labels hw hf hb
  dsimp only at hF hD hH hT
  have small {a : ℕ} (h : a < i.1) : a.size ≤ 2 * N :=
    Nat.size_le.mpr (lt_trans (by omega : a < 2 * N) Nat.lt_two_pow_self)
  have bound (l : List ℕ) (hl : l.length ≤ N) (hs : ∀ a ∈ l, a.size ≤ 2 * N) :
      (bitEncode l).length ≤ N * (4 * N + 1) := by
    exact (list_nat_encode_length_le l _ hs).trans (Nat.mul_le_mul hl (by omega))
  have bF := bound F (by omega) (fun a ha => small (hf' a ha))
  have bV := bound (List.range i.1) (by rw [List.length_range]; omega)
    (fun a ha => small (List.mem_range.mp ha))
  have bD := bound D (by omega) fun a ha => by
    apply Nat.size_le.mpr
    rw [two_mul, pow_add]
    exact (hd a ha).trans_lt (Nat.mul_lt_mul_of_pos_right
      (lt_trans (by omega : i.1 < N) Nat.lt_two_pow_self) (by positivity))
  have bH := bound H (by omega) (fun a ha => small (hh a ha))
  have bT := bound T (by omega) (fun a ha => (Nat.size_le_size (ht a ha)).trans (by omega))
  refine ⟨_, hc, ?_⟩
  change (delimit (bitEncode F) ++ (delimit (bitEncode (List.range i.1)) ++
    (delimit (bitEncode D) ++ (delimit (bitEncode H) ++ bitEncode T)))).length ≤ 64 * N ^ 2
  simp only [List.length_append, length_delimit]
  have hpos : 0 < N := Nat.succ_pos _
  nlinarith

/-! ### Polynomial time on the given bit strings -/

private abbrev Query := Input × Cert

-- Package the binary arithmetic machines as operations on successfully decoded fields.
private theorem arithmetic {A : Type} [BitstringEncoding A] (op : ℕ → ℕ → ℕ)
    (poly : ∀ {a b : Bits → Bits}, IsPolyTime a → IsPolyTime b →
      IsPolyTime fun s => encodeNat (op (decodeNat (a s)) (decodeNat (b s))))
    {f g : A → ℕ} (h : Reads f) (k : Reads g) : Reads fun a => op (f a) (g a) := by
  obtain ⟨a, ha, ea⟩ := h
  obtain ⟨b, hb, eb⟩ := k
  refine ⟨_, poly ha hb, fun s v hv => ?_⟩
  rw [Option.some.inj (ea s v hv), Option.some.inj (eb s v hv)]
  exact bitDecode_bitEncode _

private theorem testInput : Tests fun q : Query => WellFormed q.1 := by
  have i := (selfRead (A := Query)).fst
  have e := selfRead (A := Edge × Edge)
  have t := selfRead (A := Query × Edge)
  have r := selfRead (A := (Query × Edge) × Edge)
  have z := Reads.const (A := Query) (0 : ℕ)
  have k := i.snd.snd.snd
  have pair := ((e.fst.fst.eq e.snd.fst).both (e.fst.snd.fst.eq e.snd.snd.fst)).neg
  have rev := (r.snd.fst.eq r.fst.snd.snd.fst).both (r.snd.snd.fst.eq r.fst.snd.fst)
  have valid := (t.snd.fst.lt t.fst.fst.fst).both ((t.snd.snd.fst.lt t.fst.fst.fst).both
    ((t.snd.fst.eq t.snd.snd.fst).neg.both (Tests.neg (t.fst.fst.snd.fst.any
      (p := fun a b => b.1 = a.2.2.1 ∧ b.2.1 = a.2.1) rev))))
  simp only [WellFormed, List.Nodup, List.pairwise_map, ne_eq, List.mem_map, Prod.mk.injEq]
  refine Tests.both (Tests.both ?_ ?_) ((i.snd.snd.fst.count i.fst).both
    ((z.lt k.fst).both ((k.fst.le i.fst).both ((z.lt k.snd.fst).both (z.lt k.snd.snd)))))
  · apply i.snd.fst.pairwise
    exact pair
  · apply i.snd.fst.all
    exact valid

private theorem testStep : Tests fun q : (Query × ℕ) × ℕ =>
    Step q.1.1.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2.1 q.1.2 q.2 := by
  have r := selfRead (A := (Query × ℕ) × ℕ)
  have H := r.fst.fst.snd.snd.snd.snd.fst
  refine ((H.get r.snd).lt (H.get r.fst.snd)).both ?_
  apply r.fst.fst.fst.snd.fst.any
  have s := selfRead (A := ((Query × ℕ) × ℕ) × Edge)
  have v := s.fst.fst.snd
  have u := s.fst.snd
  have D := s.fst.fst.fst.snd.snd.snd.fst
  have a := s.snd.fst
  have b := s.snd.snd.fst
  exact (((v.eq a).both (u.eq b)).either ((v.eq b).both (u.eq a))).both
    (s.snd.snd.snd.addEq (D.get u) (D.get v))

private theorem testCheck : Tests fun q : Query => Check q.1 q.2 := by
  have q := selfRead (A := Query)
  have F := q.snd.fst
  have V := q.snd.snd.fst
  have T := q.snd.snd.snd.snd.snd
  have k := q.fst.snd.snd.snd
  have v := selfRead (A := Query × ℕ)
  have t := v.fst.snd.snd.snd.snd.snd
  have costTerm := arithmetic (· * ·) polyEncodeMul (v.fst.fst.snd.snd.fst.get v.snd)
    (v.fst.snd.snd.snd.fst.get v.snd)
  have nxt := arithmetic (· + ·) polyEncodeAdd v.snd (Reads.const 1)
  have total := arithmetic (· * ·) polyEncodeMul (T.get q.fst.fst) k.snd.snd
  refine testInput.both (Tests.both ?_ (Tests.both ?_ (Tests.both ?_ ((V.count q.fst.fst).both
    (Tests.both ?_ (total.le k.snd.fst))))))
  · obtain ⟨a, ha, ea⟩ := F
    obtain ⟨b, hb, eb⟩ := k.fst
    refine Tests.neg (p := fun q => q.1.2.2.2.1 < q.2.1.length) ?_ |>.iff (fun _ => not_lt)
    exact ⟨_, polyFrameLt hb ha, fun s p h => by
      rw [frameLt_decode (ea s p h), decide_eq_true_iff, Option.some.inj (eb s p h)]⟩
  · apply F.all
    exact v.snd.lt v.fst.fst.fst
  · have a := selfRead (A := ℕ × ℕ)
    exact V.pairwise (R := (· ≠ ·)) (a.fst.eq a.snd).neg
  · apply V.all
    refine (v.snd.lt v.fst.fst.fst).both ((Tests.either ?_ ?_).both
      ((t.get v.snd).addEq costTerm (t.get nxt)))
    · have a := selfRead (A := (Query × ℕ) × ℕ)
      exact (v.fst.snd.fst.any (p := fun s u => u = s.2) (a.snd.eq a.fst.snd)).iff
        fun _ => by simp
    · apply v.fst.snd.snd.fst.any
      exact testStep

private theorem polyVerify : IsPolyTime verify := by
  obtain ⟨g, hg, eg⟩ := testCheck
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp unframe
  have hw := polyAfterFrame.comp unframe
  have n := polyDecodable_nat
  have l := polyDecodable_list n
  have e := polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n n))
  have pi : PolyDecodable Input := polyDecodable_prod n (polyDecodable_prod e
    (polyDecodable_prod l (polyDecodable_prod n (polyDecodable_prod n n))))
  have pc : PolyDecodable Cert := polyDecodable_prod l (polyDecodable_prod l
    (polyDecodable_prod l (polyDecodable_prod l l)))
  have h := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (pi _ hx) (pc _ hw))
    ((polyPack hx hw).comp hg)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify]
  cases hi : bitDecode (α := Input) x <;> cases hc : bitDecode (α := Cert) w <;>
    simp only [Option.isSome_none, Option.isSome_some, Bool.false_and, Bool.true_and]
  exact Bool.eq_iff_iff.mpr ((eg _ _ (pack_ok hi hc)).trans decide_eq_true_iff.symm)

/-- **MIN-SUM MULTICENTER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem minSumMulticenter_mem_NP :
    minSumMulticenterDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [minSumMulticenterDec, hx, verify]
  | some i =>
    simp only [minSumMulticenterDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hb⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hb, by simp [verify, hx, hc]⟩
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := Cert) w with
      | none => simp [verify, hx, hc] at hv
      | some c => exact sound (c := c) (by simpa [verify, hx, hc] using hv)

end MetaMathlibExt.Complexity.NPComplete.MinSumMulticenter
