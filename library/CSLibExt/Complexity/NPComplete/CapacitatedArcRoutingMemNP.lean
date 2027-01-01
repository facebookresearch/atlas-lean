/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CapacitatedArcRoutingDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# CAPACITATED ARC ROUTING belongs to NP

A certificate lists the trips. Each trip records the vertices visited after the depot and the
roads served. The polynomial-time check of a decoded instance and certificate is `Accept`, and
every yes-instance whose canonical encoding has `n` bits has an accepted certificate of encoded
length at most `8 * (n + 1) ^ 4`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedArcRouting

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding PolyRaw FrameLoop
open SimpleGraph Walk

namespace CarpProof

abbrev Road := ℕ × ℕ × ℕ × ℕ

-- The vertices visited after the depot, in order, and the roads served.
abbrev Trip := List ℕ × List Road

def side (e : Road) : Sym2 ℕ := s(e.1, e.2.1)

-- The unordered pairs of consecutive vertices.
def sides (xs : List ℕ) : List (Sym2 ℕ) := (xs.zip xs.tail).map fun p => s(p.1, p.2)

-- The cost of the first road between the two vertices, or `0` when there is none.
def price (E : List Road) (r : Sym2 ℕ) : ℕ :=
  ((E.filter fun e => r = side e).headD (0, 0, 0, 0)).2.2.1

-- The instance is well-formed. Every trip follows roads from the depot back to the depot, and the
-- roads it lists as served have total demand at most the capacity. Every road is served, by a trip
-- along it if its demand is positive. The trips cost at most the bound in total.
def Accept (i : CapacitatedArcRoutingInstance) (c : List Trip) : Prop :=
  WellFormed i ∧
    (∀ t ∈ c, (i.2.2.1 :: t.1).getD t.1.length 0 = i.2.2.1 ∧
      (∀ r ∈ sides (i.2.2.1 :: t.1), ∃ e ∈ i.2.1, r = side e) ∧
        (t.2.map fun e => e.2.2.2).sum ≤ i.2.2.2.1) ∧
    (∀ e ∈ i.2.1, ∃ t ∈ c, e ∈ t.2 ∧ (e.2.2.2 = 0 ∨ side e ∈ sides (i.2.2.1 :: t.1))) ∧
    (c.map fun t => ((sides (i.2.2.1 :: t.1)).map (price i.2.1)).sum).sum ≤ i.2.2.2.2

open Classical in
attribute [local fun_prop] PolyRaw.le PolyRaw.zip listSum in
theorem polyAccept :
    PolyRaw fun z : CapacitatedArcRoutingInstance × List Trip => decide (Accept z.1 z.2) := by
  simp only [Accept, sides, List.forall_mem_map]
  simp only [WellFormed, endpoints, side, price, ← List.dedup_eq_self, Sym2.eq_iff, List.mem_map,
    List.map_map, Function.comp_def, ne_eq, List.tail_cons, Bool.decide_and, Bool.decide_or,
    decide_not, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-! ### Walks and their lists of vertices -/

variable {i : CapacitatedArcRoutingInstance} {u v : Fin i.1}

theorem cost_eq (w : (Graph i).Walk u v) : (w.edges.map (edgeCost i)).sum =
    ((w.edges.map (Sym2.map Fin.val)).map (price i.2.1)).sum := by
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  change ((i.2.1.find? fun e => r.map Fin.val = side e).map fun e => e.2.2.1).getD 0 = _
  rw [← List.head?_filter, Function.comp_apply, price]
  cases i.2.1.filter _ <;> rfl

theorem edges_sub (w : (Graph i).Walk u v) {r : Sym2 ℕ} (hr : r ∈ w.edges.map (Sym2.map Fin.val)) :
    ∃ e ∈ i.2.1, r = side e := by
  obtain ⟨⟨a, b⟩, hs, rfl⟩ := List.mem_map.1 hr
  rcases (w.adj_of_mem_edges hs).2 with h | h <;> obtain ⟨e, he, h⟩ := List.mem_map.1 h
  · exact ⟨e, he, congrArg (fun p : ℕ × ℕ => s(p.1, p.2)) h.symm⟩
  · exact ⟨e, he, Sym2.eq_swap.trans (congrArg (fun p : ℕ × ℕ => s(p.1, p.2)) h.symm)⟩

theorem record_walk (w : (Graph i).Walk u v) :
    ∃ xs : List ℕ, xs.length = w.length ∧ (u.val :: xs).getD xs.length 0 = v ∧
      sides (u.val :: xs) = w.edges.map (Sym2.map Fin.val) ∧ ∀ a ∈ xs, a < i.1 := by
  induction w with
  | nil => exact ⟨[], rfl, rfl, rfl, by simp⟩
  | @cons a b c h w ih =>
    obtain ⟨xs, hl, he, hs, hx⟩ := ih
    exact ⟨b :: xs, by simp [hl], he, congrArg (s(a.val, b.val) :: ·) hs, by simpa using hx⟩

theorem exists_walk (hw : WellFormed i) (d : Fin i.1) (xs : List ℕ) (u : Fin i.1)
    (he : (u.val :: xs).getD xs.length 0 = d)
    (h : ∀ r ∈ sides (u.val :: xs), ∃ e ∈ i.2.1, r = side e) :
    ∃ w : (Graph i).Walk u d, w.edges.map (Sym2.map Fin.val) = sides (u.val :: xs) := by
  induction xs generalizing u with
  | nil =>
    obtain rfl : u = d := Fin.ext he
    exact ⟨.nil, rfl⟩
  | cons b xs ih =>
    obtain ⟨e, hm, hb⟩ := h s(u.val, b) List.mem_cons_self
    have hj : b < i.1 ∧ u.val ≠ b ∧ ((u.val, b) ∈ endpoints i ∨ (b, u.val) ∈ endpoints i) := by
      have hr := hw.1.2 e hm
      have hp : (e.1, e.2.1) ∈ endpoints i := List.mem_map_of_mem hm
      rcases Sym2.eq_iff.1 hb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
      · exact ⟨hr.2.1, hr.2.2.1, .inl hp⟩
      · exact ⟨hr.1, hr.2.2.1.symm, .inr hp⟩
    obtain ⟨w, hs⟩ := ih ⟨b, hj.1⟩ he fun r hr => h r (List.mem_cons_of_mem _ hr)
    have hadj : (Graph i).Adj u ⟨b, hj.1⟩ := ⟨fun h => hj.2.1 (congrArg Fin.val h), hj.2.2⟩
    exact ⟨.cons hadj w, congrArg (s(u.val, b) :: ·) hs⟩

-- Choose one trip per road that lists it, along the road if its demand is positive. The roads of a
-- well-formed instance are distinct, so those chosen for a trip have at most its listed demand.
theorem accept_sound {c : List Trip} (h : Accept i c) :
    WellFormed i ∧ CapacitatedArcRoutingFeasible i := by
  obtain ⟨hw, ht, hcov, hb⟩ := h
  let d : Fin i.1 := ⟨i.2.2.1, hw.2⟩
  have good (k : Fin c.length) := ht _ (List.get_mem c k)
  choose walks hwalk using fun k => exists_walk hw d _ d (good k).1 (good k).2.1
  have assign (j : Fin i.2.1.length) : ∃ k, i.2.1.get j ∈ (c.get k).2 ∧
      ((i.2.1.get j).2.2.2 = 0 ∨ side (i.2.1.get j) ∈ sides (d.val :: (c.get k).1)) := by
    obtain ⟨t, hm, he⟩ := hcov _ (List.get_mem _ j)
    obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hm
    exact ⟨k, he⟩
  choose serve hs he using assign
  refine ⟨hw, d, rfl, _, walks, serve, fun j hp => ?_, fun k => ?_, ?_⟩
  · rw [hwalk]
    exact (he j).resolve_left hp.ne'
  · refine le_trans ?_ (good k).2.2
    have hn := (Finset.nodup_toList (Finset.univ.filter fun j => serve j = k)).map
      (List.nodup_iff_injective_get.1 (hw.1.1.of_map _))
    obtain ⟨l, hp, hl⟩ := List.subperm_of_subset hn (l₂ := (c.get k).2) (by
      intro e hm
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm
      rw [← (Finset.mem_filter.1 (Finset.mem_toList.1 hj)).2]
      exact hs j)
    rw [← Finset.sum_map_toList]
    have := (hp.map fun e => e.2.2.2).sum_eq
    rw [List.map_map] at this
    exact this.symm.trans_le ((hl.map _).sum_le_sum fun _ _ => Nat.zero_le _)
  · simp_rw [cost_eq, hwalk]
    exact (Fin.sum_univ_fun_getElem c fun t =>
      ((sides (i.2.2.1 :: t.1)).map (price i.2.1)).sum).trans_le hb

/-! ### Shortening a route -/

theorem road_count (w : (Graph i).Walk u v) {l : List (Sym2 (Fin i.1))} (hl : l.Nodup)
    (h : l ⊆ w.edges) : l.length ≤ i.2.1.length := by
  have := (List.subperm_of_subset (hl.map (Sym2.map.injective Fin.val_injective))
    (l₂ := i.2.1.map side) fun r hr => by
      obtain ⟨e, he, rfl⟩ := edges_sub w (List.map_subset _ h hr)
      exact List.mem_map_of_mem he).length_le
  simpa using this

-- In the right-to-left scan the suffix covers all edges seen. Only the prefix can still
-- change; keep it a path at every step, so finalizing it costs at most one edge per road.
theorem compress_split (w : (Graph i).Walk u v) :
    ∃ x, ∃ p : (Graph i).Walk u x, ∃ q : (Graph i).Walk x v,
      p.IsPath ∧ (p.edges ++ q.edges).Sublist w.edges ∧ w.edges ⊆ q.edges ∧
      q.length ≤ w.edges.dedup.length * (i.2.1.length + 1) := by
  induction w with
  | nil => exact ⟨_, .nil, .nil, by simp, .refl _, by simp, by simp⟩
  | @cons a b c h w ih =>
    obtain ⟨x, p, q, hp, hs, he, hl⟩ := ih
    rw [edges_cons]
    by_cases hit : s(a, b) ∈ w.edges
    · refine ⟨x, (cons h p).bypass, q, bypass_isPath _, ?_,
        List.cons_subset.mpr ⟨he hit, he⟩, by rwa [List.dedup_cons_of_mem hit]⟩
      exact ((cons h p).edges_bypass_sublist_edges.append_right _).trans (hs.cons_cons _)
    · refine ⟨a, .nil, cons h (p.append q), by simp, ?_, ?_, ?_⟩
      · simpa only [edges_nil, List.nil_append, edges_cons, edges_append] using hs.cons_cons s(a, b)
      · rw [edges_cons, edges_append]
        exact List.cons_subset_cons _ (fun _ hm => List.mem_append_right _ (he hm))
      · have hlen := road_count p hp.isTrail.edges_nodup (List.Subset.refl _)
        rw [length_edges] at hlen
        rw [length_cons, length_append, List.dedup_cons_of_notMem hit, List.length_cons,
          Nat.add_mul]
        omega

theorem compress (w : (Graph i).Walk u v) :
    ∃ t : (Graph i).Walk u v, t.edges.Sublist w.edges ∧ w.edges ⊆ t.edges ∧
      t.length ≤ (i.2.1.length + 1) ^ 2 := by
  obtain ⟨x, p, q, hp, hs, he, hl⟩ := compress_split w
  refine ⟨p.append q, by rwa [edges_append], ?_, ?_⟩
  · rw [edges_append]
    exact fun _ hm => List.mem_append_right _ (he hm)
  · have hlen := road_count p hp.isTrail.edges_nodup (List.Subset.refl _)
    rw [length_edges] at hlen
    have hq := hl.trans (Nat.mul_le_mul_right _
      (road_count w (List.nodup_dedup _) (List.dedup_subset _)))
    rw [length_append, pow_two, Nat.add_mul]
    omega

-- Keep only vehicles in the image of the assignment and shorten each walk between the
-- last traversals of distinct edges. Both the vehicle count and the walk lengths are
-- bounded in terms of the number of listed edges, not the binary vertex count.
theorem accept_complete (hw : WellFormed i) (hf : CapacitatedArcRoutingFeasible i) :
    ∃ c, Accept i c ∧ (bitEncode c).length ≤ 8 * ((bitEncode i).length + 1) ^ 4 := by
  obtain ⟨d, hd, m, C, s, hh, hl, hb⟩ := hf
  choose T hT hsub hlen using fun k => compress (C k)
  choose xs hxl hend hside hlt using fun k => record_walk (T k)
  let jobs (k : Fin m) := (Finset.univ.filter fun j => s j = k).toList.map i.2.1.get
  let used := Finset.univ.image s
  refine ⟨used.toList.map fun k => (xs k, jobs k), ⟨hw, ?_, ?_, ?_⟩, ?_⟩
  · simp only [List.forall_mem_map, ← hd]
    refine fun k _ => ⟨hend k, fun r hr => edges_sub (T k) (hside k ▸ hr), ?_⟩
    rw [List.map_map, Finset.sum_map_toList]
    exact hl k
  · intro e hm
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hm
    refine ⟨_, List.mem_map_of_mem (Finset.mem_toList.2
      (Finset.mem_image_of_mem s (Finset.mem_univ j))), List.mem_map_of_mem (by simp), ?_⟩
    rw [← hd, hside]
    exact or_iff_not_imp_left.2 fun h =>
      List.map_subset _ (hsub _) (hh j (Nat.pos_of_ne_zero h))
  · rw [List.map_map, Finset.sum_map_toList]
    simp only [Function.comp_apply, ← hd, hside, ← cost_eq]
    refine ((Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans
      (Finset.sum_le_sum fun k _ => ?_)).trans hb
    exact ((hT k).map _).sum_le_sum fun _ _ => Nat.zero_le _
  · generalize hN : (bitEncode i).length = N
    have hE : (bitEncode i.2.1).length ≤ N :=
      hN ▸ (length_encode_fst_le i.2).trans (length_encode_snd_le i)
    have hE' := (length_le_encode_list i.2.1).trans hE
    have hn : (bitEncode i.1).length ≤ N := hN ▸ length_encode_fst_le i
    have h₁ (k) := (length_encode_list_le (xs k) N fun a ha =>
      (length_encode_nat_mono (hlt k a ha).le).trans hn).trans (Nat.mul_le_mul_right _
        ((hxl k).le.trans ((hlen k).trans (Nat.pow_le_pow_left (Nat.succ_le_succ hE') 2))))
    have h₂ (k) := (length_encode_list_le (jobs k) N (List.forall_mem_map.2 fun j _ =>
      (length_encode_mem_le (List.get_mem _ j)).trans hE)).trans (Nat.mul_le_mul_right _
        (show (jobs k).length ≤ N by
          simpa [jobs] using (Finset.card_le_univ _).trans (by simpa using hE')))
    refine (length_encode_list_le _ (4 * (N + 1) ^ 3) (List.forall_mem_map.2 fun k _ => ?_)).trans
      ((Nat.mul_le_mul_right _ (show _ ≤ N by
        simpa using Finset.card_image_le.trans (by simpa using hE'))).trans ?_)
    · rw [length_encode_prod]
      nlinarith [h₁ k, h₂ k]
    · nlinarith [Nat.le_self_pow (n := 3) (by omega) (N + 1)]

end CarpProof

open CarpProof

/-- **CAPACITATED ARC ROUTING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem capacitatedArcRouting_mem_NP :
    capacitatedArcRoutingDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have c₃ := polyCanonical_prod cn (polyCanonical_prod cn cn)
  have d₃ := polyDecodable_prod dn (polyDecodable_prod dn dn)
  have cr := polyCanonical_list (polyCanonical_prod cn c₃)
  have dr := polyDecodable_list (polyDecodable_prod dn d₃)
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod cr c₃))
    (polyDecodable_prod dn (polyDecodable_prod dr d₃))
    (polyCanonical_list (polyCanonical_prod (polyCanonical_list cn) cr))
    (polyDecodable_list (polyDecodable_prod (polyDecodable_list dn) dr))
    (P := fun i => WellFormed i ∧ CapacitatedArcRoutingFeasible i) (fun x => ?_) polyAccept
    (fun i c h => accept_sound (of_decide_eq_true h)) (8 * (Polynomial.X + 1) ^ 4) fun i h => ?_
  · cases h : bitDecode (α := CapacitatedArcRoutingInstance) x <;>
      simp [capacitatedArcRoutingDec, h]
  · simpa using accept_complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.CapacitatedArcRouting
