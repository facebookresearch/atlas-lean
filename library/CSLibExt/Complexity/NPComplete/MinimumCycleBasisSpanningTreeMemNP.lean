/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# MINIMUM CYCLE BASIS SPANNING TREE belongs to NP

A certificate for the instance `(n, E, B)` is an edge list `T` together with a table `D` of records
`((u, v), d)`. The verifier `check` tests that the instance is well-formed, that `|T| + 1 = n`, that
`E` joins the two ends of every entry of `T`, and that every pair of vertices has a record in `D`.
It also asks that every record `((u, v), d)` has `u < n` and, if `u ≠ v`, that there is a record
`((w, v), d')` with `d' < d` such that `T` joins `u` and `w`. Then `T` contains a walk from `u` to
`v` of length at most `d` for every record on vertices `u` and `v` (`exists_walk`). Thus the graph
of `T` is connected, and with at most `n - 1` edges, all of them in the graph of `E`, it is a
spanning tree.

An edge of the graph of `E` outside this tree, with ends `u < v`, closes a fundamental cycle of
length one more than the distance from `u` to `v` in the tree. The verifier therefore tests that the
sum of `d + 1` over the records `((u, v), d)` with `u < v` whose ends are joined by `E` and not by
`T` is at most `B`. Conversely, for a well-formed instance the edges of a spanning tree and the
table of all distances in it pass the other tests, and the sum is then the total length of the
fundamental cycles.

The number `n` is written in binary. The tests over all vertices therefore run over the numbers
below `|T| + 1`, which is read off the certificate.

For any problem in NP, `bounded_verifier` gives a polynomial-time verifier that is sound on
certificates of every length. Membership proofs for other problems use it.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTree

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open ShortestTotalPathLengthSpanningTree (ShortestTotalPathLengthSpanningTreeInstance WellFormed)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Instance := ShortestTotalPathLengthSpanningTreeInstance
private abbrev Table := List ((ℕ × ℕ) × ℕ)

/-! ### Edge lists -/

/-- The list `T` contains `(x, y)` or `(y, x)`. -/
private def linked (T : Edges) (x y : ℕ) : Bool := decide ((x, y) ∈ T) || decide ((y, x) ∈ T)

private theorem adj_iff {n : ℕ} {T : Edges} {u v : Fin n} :
    (edgeGraph n T).Adj u v ↔ u ≠ v ∧ linked T u v = true := by
  simp [edgeGraph, linked]

/-- The graph of an edge list `T` on `n` vertices has at most `|T|` edges. -/
private theorem card_edges_le (n : ℕ) (T : Edges) :
    Nat.card (edgeGraph n T).edgeSet ≤ T.length := by
  classical
  rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)]
  refine (Set.ncard_le_ncard (t := ((T.map Sym2.mk.uncurry).toFinset : Set (Sym2 ℕ))) ?_
    (Finset.finite_toSet _)).trans ?_
  · rintro - ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      have h := (adj_iff.mp he).2
      simp only [linked, Bool.or_eq_true, decide_eq_true_eq] at h
      simp only [List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq, Sym2.map_mk]
      exact h.elim (fun h => ⟨_, h, rfl⟩) (fun h => ⟨_, h, Sym2.eq_swap⟩)
  · rw [Set.ncard_coe_finset]
    exact (List.toFinset_card_le _).trans (List.length_map _).le

/-- Every graph `G` on `Fin n` is the graph of an edge list whose entries are pairs of vertices
adjacent in `G` and whose length is the number of edges of `G`. -/
private theorem exists_edges {n : ℕ} (G : SimpleGraph (Fin n)) : ∃ T : Edges,
    (∀ e ∈ T, ∃ u v : Fin n, G.Adj u v ∧ e = (u.val, v.val)) ∧ edgeGraph n T = G ∧
      T.length = Nat.card G.edgeSet := by
  classical
  have hout (e : Sym2 (Fin n)) : s(e.out.1, e.out.2) = e := Quot.out_eq e
  have hT : ∀ e ∈ G.edgeFinset.toList.map fun e => (e.out.1.val, e.out.2.val),
      ∃ u v : Fin n, G.Adj u v ∧ e = (u.val, v.val) := by
    intro e h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact ⟨_, _, by simpa [← SimpleGraph.mem_edgeSet, hout] using he, rfl⟩
  refine ⟨_, hT, ?_, by rw [List.length_map, Finset.length_toList, SimpleGraph.edgeFinset_card,
    Nat.card_eq_fintype_card]⟩
  ext u v
  simp only [adj_iff, linked, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨-, h | h⟩ <;> obtain ⟨a, b, h, he⟩ := hT _ h <;>
      simp only [Prod.mk.injEq, ← Fin.ext_iff] at he <;> obtain ⟨rfl, rfl⟩ := he
    exacts [h, h.symm]
  · refine fun h => ⟨h.ne, (Sym2.eq_iff.mp (hout s(u, v))).imp ?_ ?_⟩ <;> rintro ⟨h₁, h₂⟩ <;>
      exact List.mem_map.mpr ⟨s(u, v), by simpa using h, by rw [h₁, h₂]⟩

/-! ### Distance tables -/

/-- The contribution of a record `((u, v), d)` to the sum that is compared with the bound: `d + 1`
if `u < v` and `u`, `v` are joined by `E` and not by `T`, and `0` otherwise. -/
private def cost (E T : Edges) (r : (ℕ × ℕ) × ℕ) : ℕ :=
  if r.1.1 < r.1.2 ∧ linked E r.1.1 r.1.2 = true ∧ linked T r.1.1 r.1.2 = false then r.2 + 1 else 0

/-- The records `((u, v), f (u, v))` of all pairs of vertices `u`, `v` in `Fin n`. -/
private noncomputable def table {n : ℕ} (f : Fin n × Fin n → ℕ) : Table :=
  Finset.univ.toList.map fun p => ((p.1.val, p.2.val), f p)

open Classical in
/-- The contributions of the records of `f` add up to the sum of `f (u, v) + 1` over the pairs
`u < v` of vertices adjacent in the graph of `E` and not in the graph of `T`. -/
private theorem sum_table {n : ℕ} (E T : Edges) (f : Fin n × Fin n → ℕ) :
    ((table f).map (cost E T)).sum = ∑ u, ∑ v ∈ Finset.univ.filter (fun v =>
      u < v ∧ (edgeGraph n E).Adj u v ∧ ¬ (edgeGraph n T).Adj u v), (f (u, v) + 1) := by
  rw [table, List.map_map, Finset.sum_map_toList, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => if_congr ?_ rfl rfl
  simp only [adj_iff, Fin.val_fin_lt, Bool.eq_false_iff]
  exact and_congr_right fun h => by simp [h.ne]

/-- The test of a certificate `(T, D)` for an instance `i = (n, E, B)`, described at the top of this
module. -/
private def check (i : Instance) (T : Edges) (D : Table) : Bool :=
  decide (i.2.1.dedup = i.2.1) && i.2.1.all (fun e => decide (e.1 < i.1) && decide (e.2 < i.1) &&
    !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ i.2.1)) && decide (0 < i.2.2) &&
  decide (T.length + 1 = i.1) && T.all (fun e => linked i.2.1 e.1 e.2) &&
  D.all (fun r => decide (r.1.1 < i.1) && (decide (r.1.1 = r.1.2) || D.any fun s =>
    decide (s.1.2 = r.1.2) && decide (s.2 < r.2) && linked T r.1.1 s.1.1)) &&
  (List.range ((0, 0) :: T).length).all (fun x => (List.range ((0, 0) :: T).length).all fun y =>
    D.any fun r => decide (r.1 = (x, y))) &&
  decide ((D.map (cost i.2.1 T)).sum ≤ i.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check :
    PolyRaw fun z : Instance × Edges × Table => check z.1 z.2.1 z.2.2 := by
  unfold check cost linked
  fun_prop

private theorem check_iff {n B : ℕ} {E T : Edges} {D : Table} : check (n, E, B) T D = true ↔
    WellFormed (n, E, B) ∧ T.length + 1 = n ∧ (∀ e ∈ T, linked E e.1 e.2 = true) ∧
    (∀ r ∈ D, r.1.1 < n ∧ (r.1.1 = r.1.2 ∨ ∃ s ∈ D, s.1.2 = r.1.2 ∧ s.2 < r.2 ∧
      linked T r.1.1 s.1.1 = true)) ∧
    (∀ x < T.length + 1, ∀ y < T.length + 1, ∃ r ∈ D, r.1 = (x, y)) ∧
    (D.map (cost E T)).sum ≤ B := by
  simp only [check, WellFormed, List.dedup_eq_self, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.mem_range, List.length_cons, and_assoc]

/-- Suppose that every record `((u, v), d)` in `D` has `u < n` and either `u = v` or, for some
`d' < d` and some `w` that `T` joins to `u`, a record `((w, v), d')` in `D`. Then for every record
`((u, v), d)` in `D` with `u, v < n` the graph of `T` on `n` vertices has a walk from `u` to `v` of
length at most `d`. -/
private theorem exists_walk {n : ℕ} {T : Edges} {D : Table} (hD : ∀ r ∈ D, r.1.1 < n ∧
    (r.1.1 = r.1.2 ∨ ∃ s ∈ D, s.1.2 = r.1.2 ∧ s.2 < r.2 ∧ linked T r.1.1 s.1.1 = true))
    {d : ℕ} {u v : Fin n} (h : ((u.val, v.val), d) ∈ D) :
    ∃ p : (edgeGraph n T).Walk u v, p.length ≤ d := by
  induction d using Nat.strong_induction_on generalizing u with
  | _ d ih =>
    obtain ⟨-, h | ⟨⟨⟨a, b⟩, j⟩, hs, rfl, hj, hl⟩⟩ := hD _ h
    · obtain rfl := Fin.ext h
      exact ⟨.nil, Nat.zero_le _⟩
    · obtain ⟨p, hp⟩ := ih j hj (u := ⟨a, (hD _ hs).1⟩) hs
      by_cases hu : u = ⟨a, (hD _ hs).1⟩
      · exact ⟨p.copy hu.symm rfl, by simpa using hp.trans hj.le⟩
      · exact ⟨.cons (adj_iff.mpr ⟨hu, hl⟩) p, by simpa using hp.trans_lt hj⟩

/-- An instance with an accepted certificate is a yes-instance. -/
private theorem check_sound {i : Instance} {T : Edges} {D : Table} (h : check i T D = true) :
    WellFormed i ∧ MinimumCycleBasisSpanningTreeFeasible i := by
  classical
  obtain ⟨n, E, B⟩ := i
  obtain ⟨hw, rfl, hT, hD, hcov, hB⟩ := check_iff.mp h
  choose r hr hrp using fun p : Fin (T.length + 1) × Fin (T.length + 1) =>
    hcov p.1 p.1.isLt p.2 p.2.isLt
  have hr' p : ((p.1.val, p.2.val), (r p).2) ∈ D := hrp p ▸ hr p
  have hc : (edgeGraph (T.length + 1) T).Connected :=
    ⟨fun u v => ⟨(exists_walk hD (hr' (u, v))).choose⟩⟩
  refine ⟨hw, edgeGraph _ T, fun u v h => ?_, ?_, ?_⟩
  · have h' := adj_iff.mp h
    refine adj_iff.mpr ⟨h'.1, ?_⟩
    simp only [linked, Bool.or_eq_true, decide_eq_true_eq] at h' hT ⊢
    exact h'.2.elim (hT _) fun h => (hT _ h).symm
  · refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc, le_antisymm ?_ ?_⟩
    · simpa using card_edges_le _ T
    · exact hc.card_vert_le_card_edgeSet_add_one
  · have hsum : fundamentalCycleLength (edgeGraph (T.length + 1) E) (edgeGraph _ T) ≤
        ((table fun p => (r p).2).map (cost E T)).sum := by
      rw [sum_table]
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      obtain ⟨p, hp⟩ := exists_walk hD (hr' (u, v))
      exact Nat.succ_le_succ ((SimpleGraph.dist_le p).trans hp)
    refine hsum.trans (le_trans ?_ hB)
    obtain ⟨l, hl, hs⟩ := List.subperm_of_subset (l₁ := table fun p => (r p).2) (l₂ := D)
      ((Finset.nodup_toList _).map fun p q h => by
        simpa [Prod.ext_iff, Fin.ext_iff] using congrArg Prod.fst h)
      fun x hx => by obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx; exact hr' p
    exact (hl.map (cost E T)).sum_eq.symm.le.trans
      ((hs.map _).sum_le_sum fun _ _ => Nat.zero_le _)

open Polynomial (C X) in
/-- A yes-instance whose encoding has length `m` has an accepted certificate of encoded length at
most `14 m ^ 3 + 19 m ^ 2 + 6 m + 1`. -/
private theorem check_complete {i : Instance} (h : WellFormed i ∧
    MinimumCycleBasisSpanningTreeFeasible i) : ∃ c : Edges × Table, check i c.1 c.2 = true ∧
      (bitEncode c).length ≤
        (C 14 * X ^ 3 + C 19 * X ^ 2 + C 6 * X + 1 : Polynomial ℕ).eval (bitEncode i).length := by
  classical
  obtain ⟨n, E, B⟩ := i
  obtain ⟨hw, G, hle, ht, hB⟩ := h
  obtain ⟨T, hTm, rfl, hT⟩ := exists_edges G
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  rw [← hT, Nat.card_fin] at hcard
  have hlt (u v : Fin n) : (edgeGraph n T).dist u v < n := by
    obtain ⟨p, hp, hl⟩ := ht.connected.exists_path_of_dist u v
    simpa only [hl, Fintype.card_fin] using hp.length_lt
  refine ⟨(T, table fun p => (edgeGraph n T).dist p.1 p.2), check_iff.mpr
    ⟨hw, hcard, fun e he => ?_, fun r hr => ?_, fun x hx y hy => ?_, ?_⟩, ?_⟩
  · obtain ⟨u, v, h, rfl⟩ := hTm e he
    exact (adj_iff.mp (hle h)).2
  · obtain ⟨⟨u, v⟩, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨u.isLt, or_iff_not_imp_left.mpr fun huv => ?_⟩
    obtain ⟨w, hw, hd⟩ := SimpleGraph.exists_parent ht.connected (s := v) (v := u)
      fun h => huv (congrArg Fin.val h)
    refine ⟨_, List.mem_map.mpr ⟨(w, v), by simp, rfl⟩, rfl, ?_, (adj_iff.mp hw).2⟩
    change (edgeGraph n T).dist w v < (edgeGraph n T).dist u v
    rw [SimpleGraph.dist_comm (u := w), SimpleGraph.dist_comm (u := u)]
    exact hd.le
  · exact ⟨_, List.mem_map.mpr
      ⟨(⟨x, hx.trans_eq hcard⟩, ⟨y, hy.trans_eq hcard⟩), by simp, rfl⟩, rfl⟩
  · rw [sum_table]
    exact hB
  · have hE : T.length ≤ E.length := by
      rw [hT]
      exact (Nat.card_mono (Set.toFinite _) (SimpleGraph.edgeSet_mono hle)).trans
        (card_edges_le n E)
    have hL := PolyRaw.length_le_encode_list E
    generalize hx : (bitEncode ((n, E, B) : Instance)).length = L
    rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod] at hx
    dsimp only at hx hcard
    have hs (a : ℕ) (ha : a < n) : (bitEncode a).length ≤ L := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr a.lt_two_pow_self).trans (by omega)
    have h₁ := PolyRaw.length_encode_list_le T (3 * L + 1) fun e he => by
      obtain ⟨u, v, -, rfl⟩ := hTm e he
      rw [PolyRaw.length_encode_prod]
      have := hs u u.isLt
      have := hs v v.isLt
      dsimp only
      omega
    have h₂ := PolyRaw.length_encode_list_le (table fun p => (edgeGraph n T).dist p.1 p.2)
      (7 * L + 3) fun r hr => by
        obtain ⟨⟨u, v⟩, -, rfl⟩ := List.mem_map.mp hr
        rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod]
        have := hs u u.isLt
        have := hs v v.isLt
        have := hs _ (hlt u v)
        dsimp only
        omega
    have h₃ : (table fun p => (edgeGraph n T).dist p.1 p.2).length ≤ L * L := by
      simpa [table] using Nat.mul_le_mul (show n ≤ L by omega) (show n ≤ L by omega)
    have h₄ := Nat.mul_le_mul_right (2 * (3 * L + 1) + 1) (show T.length ≤ L by omega)
    have h₅ := Nat.mul_le_mul_right (2 * (7 * L + 3) + 1) h₃
    rw [PolyRaw.length_encode_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    nlinarith

/-! ### Verifiers that bound their certificates -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyLengthLe)

public abbrev Bits := List Bool

public abbrev Verifier := Bits × Bits → Bool

/-- Enforce the subproblem's certificate length in the verifier itself: an outer bound alone
would not justify applying the soundness direction of NP membership. -/
public theorem bounded_verifier {L : DecisionProblem} (h : L ∈ Cslib.Complexity.NP) :
    ∃ (p : Polynomial ℕ) (V : Verifier), IsPolyTime V ∧
      (∀ x w, V (x, w) = true → L x = true) ∧
      ∀ x, L x = true → ∃ w : Bits, w.length ≤ p.eval x.length ∧ V (x, w) = true := by
  obtain ⟨p, V, hv, hiff⟩ := h
  let F : Verifier := fun q =>
    decide (q.2.length ≤ (List.replicate (p.eval q.1.length) false).length) && V q
  refine ⟨p, F, ?_, ?_, ?_⟩
  · exact StreamScan.polyCombinePair ((polySize p).map_fst.comp polyLengthLe) hv
  · intro x w hw
    exact (hiff x).mpr ⟨w, by simpa [F] using hw⟩
  · intro x hx
    obtain ⟨w, hw, h'⟩ := (hiff x).mp hx
    exact ⟨w, hw, by simp [F, hw, h']⟩

/-! ### Membership in NP -/

/-- **MINIMUM CYCLE BASIS SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumCycleBasisSpanningTree_mem_NP :
    minimumCycleBasisSpanningTreeDec ∈ Cslib.Complexity.NP := by
  classical
  have cn : PolyCanonical ℕ := polyCanonical_nat
  have dn : PolyDecodable ℕ := polyDecodable_nat
  have ce : PolyCanonical Edges := polyCanonical_list (polyCanonical_prod cn cn)
  have de : PolyDecodable Edges := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod ce cn))
    (polyDecodable_prod dn (polyDecodable_prod de dn))
    (polyCanonical_prod ce (polyCanonical_list (polyCanonical_prod (polyCanonical_prod cn cn) cn)))
    (polyDecodable_prod de (polyDecodable_list (polyDecodable_prod (polyDecodable_prod dn dn) dn)))
    (fun x => ?_) polyRaw_check (fun _ _ => check_sound) _ (fun _ => check_complete)
  unfold minimumCycleBasisSpanningTreeDec
  cases bitDecode (α := Instance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTree
