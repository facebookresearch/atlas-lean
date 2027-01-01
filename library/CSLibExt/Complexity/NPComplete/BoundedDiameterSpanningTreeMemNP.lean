/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoundedDiameterSpanningTreeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# BOUNDED DIAMETER SPANNING TREE belongs to NP

The certificate lists `n - 1` weighted input edges and distance records `(a, b, d)`. The check
asks for a record with `d ≤ D` for every ordered pair of vertices, and for every record with
`a ≠ b` it asks for a record `(a, c, d')` with `d' < d` and a listed edge between `c` and `b`.
Thus every pair is connected by a walk of at most `D` listed edges. Connectivity and the edge
count force a tree; its unique paths are shortest paths.

The check loops only over lists of the instance and the certificate and over the numbers up to
the number of listed edges, never up to a binary-encoded bound. A well-formed yes-instance whose
encoding has length `m` has an accepted certificate of encoded length at most `30 * (m + 1) ^ 3`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedDiameterSpanningTree

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)

private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Inst := BoundedDiameterSpanningTreeInstance
-- Listed edges, and distance records `(a, b, d)`.
private abbrev Cert := List Edge × List Edge

/-! ### From weighted lists to simple graphs -/

private def ends (e : Edge) := (e.1, e.2.1)
private def key (e : Edge) : Sym2 ℕ := s(e.1, e.2.1)
private def cost (i : Inst) (k : Sym2 ℕ) :=
  ((i.2.1.find? fun e => k = key e).map fun e => e.2.2).getD 0

private theorem ends_ok {i : Inst} (h : WellFormed i) {e : Edge} (he : e ∈ i.2.1) :
    e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1 ∧ (e.2.1, e.1) ∉ endpoints i :=
  h.1.2 (ends e) (List.mem_map_of_mem (f := ends) he)

private theorem keys_nodup {i : Inst} (h : WellFormed i) : (i.2.1.map key).Nodup := by
  have hd : (i.2.1.map ends).Nodup := h.1.1
  refine (List.Nodup.of_map ends hd).map_on fun e he f hf hef => ?_
  rcases Sym2.eq_iff.mp hef with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact List.inj_on_of_nodup_map hd he hf (Prod.ext ha hb)
  · exact ((ends_ok h he).2.2.2 (List.mem_map.mpr ⟨f, hf, Prod.ext hb.symm ha.symm⟩)).elim

private theorem cost_key {i : Inst} (h : WellFormed i) {e : Edge} (he : e ∈ i.2.1) :
    cost i (key e) = e.2.2 := by
  have hs : (i.2.1.find? fun f => key e = key f).isSome := by
    rw [List.find?_isSome]
    exact ⟨e, he, by simp⟩
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hs
  have hfe := List.inj_on_of_nodup_map (keys_nodup h) he (List.mem_of_find?_eq_some hf)
    (by simpa using List.find?_some hf)
  unfold cost
  rw [hf, hfe]
  rfl

private theorem adj_keys {i : Inst} (h : WellFormed i) {L : List Edge} (hs : L ⊆ i.2.1)
    (a b : Fin i.1) : (edgeGraph i.1 (L.map ends)).Adj a b ↔ s(a.val, b.val) ∈ L.map key := by
  simp only [edgeGraph, SimpleGraph.fromRel_adj, List.mem_map, ends, Prod.mk.injEq, key,
    Sym2.eq_iff]
  constructor
  · rintro ⟨-, (⟨e, he, ha, hb⟩ | ⟨e, he, hb, ha⟩)⟩
    · exact ⟨e, he, Or.inl ⟨ha, hb⟩⟩
    · exact ⟨e, he, Or.inr ⟨hb, ha⟩⟩
  · rintro ⟨e, he, heq⟩
    have hn := (ends_ok h (hs he)).2.2.1
    rcases heq with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact ⟨fun hab => hn (ha.trans ((congrArg Fin.val hab).trans hb.symm)),
        Or.inl ⟨e, he, ha, hb⟩⟩
    · exact ⟨fun hab => hn (hb.trans ((congrArg Fin.val hab.symm).trans ha.symm)),
        Or.inr ⟨e, he, hb, ha⟩⟩

open Classical in
private noncomputable def keys {n : ℕ} (G : SimpleGraph (Fin n)) :=
  G.edgeFinset.image (Sym2.map Fin.val)

private theorem mem_keys {n : ℕ} {G : SimpleGraph (Fin n)} (a b : Fin n) :
    s(a.val, b.val) ∈ keys G ↔ G.Adj a b := by
  classical
  change Sym2.map Fin.val s(a, b) ∈ G.edgeFinset.image (Sym2.map Fin.val) ↔ _
  simp only [Finset.mem_image, (Sym2.map.injective Fin.val_injective).eq_iff]
  simp

open Classical in
private theorem card_keys {n : ℕ} (G : SimpleGraph (Fin n)) : (keys G).card = G.edgeFinset.card :=
  Finset.card_image_of_injective _ (Sym2.map.injective Fin.val_injective)

open Classical in
private theorem total_eq {i : Inst} (h : WellFormed i) {L : List Edge} (hs : L ⊆ i.2.1)
    (hd : (L.map key).Nodup) {G : SimpleGraph (Fin i.1)} (hk : keys G = (L.map key).toFinset) :
    ∑ e ∈ G.edgeFinset, weight i e = (L.map fun e => e.2.2).sum := by
  calc
    _ = ∑ k ∈ keys G, cost i k := by
      rw [keys, Finset.sum_image (Sym2.map.injective Fin.val_injective).injOn]
      rfl
    _ = _ := by
      rw [hk, List.sum_toFinset _ hd, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun _ he => cost_key h (hs he))

private theorem keys_graph {i : Inst} (h : WellFormed i) {L : List Edge} (hs : L ⊆ i.2.1) :
    keys (edgeGraph i.1 (L.map ends)) = (L.map key).toFinset := by
  classical
  ext k
  rw [List.mem_toFinset]
  constructor
  · intro hk
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
    induction e using Sym2.ind with
    | _ a b => exact (adj_keys h hs a b).mp (by simpa using he)
  · intro hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    obtain ⟨ha, hb, -⟩ := ends_ok h (hs he)
    let a : Fin i.1 := ⟨e.1, ha⟩
    let b : Fin i.1 := ⟨e.2.1, hb⟩
    exact (mem_keys a b).mpr ((adj_keys h hs a b).mpr (List.mem_map_of_mem he))

private theorem select_tree {i : Inst} (h : WellFormed i) {G : SimpleGraph (Fin i.1)}
    (hle : G ≤ Graph i) : ∃ L : List Edge, L.Sublist i.2.1 ∧ keys G = (L.map key).toFinset ∧
      edgeGraph i.1 (L.map ends) = G := by
  classical
  let L := i.2.1.filter fun e => key e ∈ keys G
  have hs : L.Sublist i.2.1 := List.filter_sublist
  have heq : edgeGraph i.1 (L.map ends) = G := by
    ext a b
    rw [adj_keys h hs.subset]
    constructor
    · intro hk
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hk
      exact (mem_keys a b).mp (heq ▸ of_decide_eq_true (List.mem_filter.mp he).2)
    · intro hab
      obtain ⟨e, he, heq⟩ := List.mem_map.mp ((adj_keys h (List.Subset.refl _) a b).mp (hle hab))
      exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true
        (heq.symm ▸ (mem_keys a b).mpr hab)⟩, heq⟩
  exact ⟨L, hs, heq ▸ keys_graph h hs.subset, heq⟩

/-! ### A distance table with locally checkable steps -/

-- The record `(a, b, d)` is justified: `a = b`, or a record `(a, c, d')` with `d' < d` and an edge
-- of `L` between `c` and `b`.
private def rowOk (L R : List Edge) (r : Edge) : Bool :=
  decide (r.1 = r.2.1) || R.any fun s => decide (r.1 = s.1) && decide (s.2.2 < r.2.2) &&
    (decide ((s.2.1, r.2.1) ∈ L.map ends) || decide ((r.2.1, s.2.1) ∈ L.map ends))

private def tableOk (D : ℕ) (L R : List Edge) : Bool :=
  ((List.range (L.length + 1)).all fun a => (List.range (L.length + 1)).all fun b =>
    R.any fun r => decide (r.1 = a) && decide (r.2.1 = b) && decide (r.2.2 ≤ D)) &&
  R.all (rowOk L R)

private theorem table_sound {n D : ℕ} {L R : List Edge} (hn : L.length + 1 = n)
    (hL : ∀ e ∈ L, e.1 < n ∧ e.2.1 < n ∧ e.1 ≠ e.2.1) (h : tableOk D L R = true) (a b : Fin n) :
    ∃ w : (edgeGraph n (L.map ends)).Walk a b, w.length ≤ D := by
  simp only [tableOk, rowOk, hn, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨hcover, hall⟩ := h
  have walk : ∀ d, ∀ b : Fin n, (a.val, b.val, d) ∈ R →
      ∃ w : (edgeGraph n (L.map ends)).Walk a b, w.length ≤ d := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro b hr
      rcases hall _ hr with hab | ⟨⟨x, c, d'⟩, hs, ⟨hx, hd⟩, he⟩
      · obtain rfl := Fin.ext hab
        exact ⟨.nil, Nat.zero_le _⟩
      dsimp only at hx hd he
      subst x
      obtain ⟨hc, hne⟩ : c < n ∧ c ≠ b.val := by
        simp only [List.mem_map, ends, Prod.mk.injEq] at he
        grind
      obtain ⟨w, hw⟩ := ih d' hd ⟨c, hc⟩ hs
      have hadj : (edgeGraph n (L.map ends)).Adj ⟨c, hc⟩ b := by
        rw [edgeGraph, SimpleGraph.fromRel_adj]
        exact ⟨fun h => hne (congrArg Fin.val h), he⟩
      exact ⟨w.concat hadj, by rw [SimpleGraph.Walk.length_concat]; omega⟩
  obtain ⟨⟨x, y, d⟩, hr, ⟨hx, hy⟩, hd⟩ := hcover a a.isLt b b.isLt
  dsimp only at hx hy hd
  subst x y
  obtain ⟨w, hw⟩ := walk d b hr
  exact ⟨w, hw.trans hd⟩

private theorem table_complete {n D : ℕ} {L : List Edge} (hn : L.length + 1 = n)
    (hc : (edgeGraph n (L.map ends)).Connected)
    (hd : ∀ a b, (edgeGraph n (L.map ends)).dist a b ≤ D) :
    ∃ R : List Edge, tableOk D L R = true ∧ R.length = n * n ∧
      ∀ r ∈ R, r.1 < n ∧ r.2.1 < n ∧ r.2.2 ≤ D := by
  let G := edgeGraph n (L.map ends)
  let recOf : Fin n × Fin n → Edge := fun (a, b) => (a, b, G.dist a b)
  let R := Finset.univ.toList.map recOf
  have mem (a b : Fin n) : recOf (a, b) ∈ R := List.mem_map.mpr ⟨(a, b), by simp, rfl⟩
  refine ⟨R, ?_, by simp [R], fun r hr => ?_⟩
  · simp only [tableOk, rowOk, hn, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
      List.any_eq_true, decide_eq_true_eq, List.mem_range]
    refine ⟨fun a ha b hb => ⟨_, mem ⟨a, ha⟩ ⟨b, hb⟩, ⟨rfl, rfl⟩, hd _ _⟩, fun r hr => ?_⟩
    obtain ⟨⟨a, b⟩, -, rfl⟩ := List.mem_map.mp hr
    by_cases h : b = a
    · exact Or.inl (congrArg Fin.val h.symm)
    obtain ⟨p, hp, he⟩ := SimpleGraph.exists_parent hc h
    rw [edgeGraph, SimpleGraph.fromRel_adj] at hp
    exact Or.inr ⟨_, mem a p, ⟨rfl, Nat.lt_of_succ_le he.le⟩, hp.2.symm⟩
  · obtain ⟨⟨a, b⟩, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨a.isLt, b.isLt, hd a b⟩

/-! ### The decoded check -/

private def inputOk (i : Inst) : Bool :=
  decide ((endpoints i).dedup = endpoints i) &&
    ((endpoints i).all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ endpoints i)) &&
    (i.2.1.all fun e => decide (0 < e.2.2)) && decide (0 < i.2.2.1) && decide (i.2.2.1 ≤ i.1) &&
    decide (0 < i.2.2.2)

private theorem inputOk_iff {i : Inst} : inputOk i = true ↔ WellFormed i := by
  simp only [inputOk, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self,
    List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, and_assoc, ne_eq]

private def check (i : Inst) (c : Cert) : Bool :=
  inputOk i && decide (c.1.length + 1 = i.1) && (c.1.all fun e => decide (e ∈ i.2.1)) &&
    decide ((c.1.map fun e => e.2.2).sum ≤ i.2.2.2) && tableOk i.2.2.1 c.1 c.2

private theorem check_sound {i : Inst} {c : Cert} (h : check i c = true) :
    WellFormed i ∧ BoundedDiameterSpanningTreeFeasible i := by
  classical
  obtain ⟨L, R⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, inputOk_iff] at h
  obtain ⟨⟨⟨⟨hw, hlen⟩, hs⟩, hsum⟩, htable⟩ := h
  replace hs : L ⊆ i.2.1 := hs
  let G := edgeGraph i.1 (L.map ends)
  have hwalk : ∀ a b, ∃ w : G.Walk a b, w.length ≤ i.2.2.1 := table_sound hlen
    (fun e he => ⟨(ends_ok hw (hs he)).1, (ends_ok hw (hs he)).2.1, (ends_ok hw (hs he)).2.2.1⟩)
    htable
  have hne : Nonempty (Fin i.1) := ⟨⟨0, by omega⟩⟩
  have hc : G.Connected := ⟨fun a b => ⟨(hwalk a b).choose⟩⟩
  have hk : keys G = (L.map key).toFinset := keys_graph hw hs
  -- Repetitions could only lower the edge count below the connected-graph minimum.
  have he : (L.map key).toFinset.card = Nat.card G.edgeSet := by
    rw [← hk, card_keys, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  have hl := List.toFinset_card_le (L.map key)
  rw [he, List.length_map] at hl
  have hm := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin] at hm
  have ht : G.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc, by
    rw [Nat.card_fin]; omega⟩
  have hd : (L.map key).Nodup := by
    rw [List.nodup_iff_length_dedup_eq, ← List.card_toFinset, he, List.length_map]
    omega
  refine ⟨hw, G, ?_, ht, (total_eq hw hs hd hk).trans_le hsum, ?_⟩
  · intro a b hab
    exact (adj_keys hw (List.Subset.refl _) a b).mpr
      ((List.map_subset key hs) ((adj_keys hw hs a b).mp hab))
  · intro a b p hp
    obtain ⟨q, hq, hlenq⟩ := hc.exists_path_of_dist a b
    obtain ⟨w, hw⟩ := hwalk a b
    rw [(ht.existsUnique_path a b).unique hp hq, hlenq]
    exact (SimpleGraph.dist_le w).trans hw

private theorem check_complete {i : Inst} (hw : WellFormed i)
    (hf : BoundedDiameterSpanningTreeFeasible i) : ∃ c : Cert, check i c = true ∧
      (bitEncode c).length ≤ 30 * ((bitEncode i).length + 1) ^ 3 := by
  classical
  obtain ⟨G, hle, ht, hwgt, hdiam⟩ := hf
  obtain ⟨L, hs, hk, rfl⟩ := select_tree hw hle
  have hnd := (keys_nodup hw).sublist (hs.map key)
  rw [total_eq hw hs.subset hnd hk] at hwgt
  have hlen : L.length + 1 = i.1 := by
    have hh := ht.card_edgeFinset
    rwa [← card_keys, hk, List.toFinset_card_of_nodup hnd, List.length_map,
      Fintype.card_fin] at hh
  obtain ⟨R, hR, hr, hrb⟩ := table_complete hlen ht.connected fun a b => by
    obtain ⟨p, hp, hlenp⟩ := ht.connected.exists_path_of_dist a b
    exact hlenp ▸ hdiam _ _ p hp
  refine ⟨(L, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, inputOk_iff]
    exact ⟨⟨⟨⟨hw, hlen⟩, hs.subset⟩, hwgt⟩, hR⟩
  -- Every listed edge is an input edge, and there are fewer than `m` input edges.
  have hl := hs.length_le
  have hE := PolyRaw.length_le_encode_list i.2.1
  have hi : 2 * (bitEncode i.2.1).length + 1 ≤ (bitEncode i).length := by
    simp only [PolyRaw.length_encode_prod]; omega
  set m := (bitEncode i).length + 1
  have hLb := PolyRaw.length_encode_list_le L m fun e he => by
    have := PolyRaw.length_encode_mem_le (hs.subset he); omega
  have hRb := PolyRaw.length_encode_list_le R (5 * m + 2) fun r hrR => by
    obtain ⟨ha, hb, hd⟩ := hrb r hrR
    have hD := hw.2.2.2.1
    have size {k : ℕ} (hk : k ≤ m) : k.size ≤ m :=
      Nat.size_le.mpr (hk.trans_lt Nat.lt_two_pow_self)
    have h₁ := size (k := r.1) (by omega)
    have h₂ := size (k := r.2.1) (by omega)
    have h₃ := size (k := r.2.2) (by omega)
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  rw [hr] at hRb
  have hLb' := hLb.trans (Nat.mul_le_mul_right _ (show L.length ≤ m by omega))
  have hRb' := hRb.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (show i.1 ≤ m by omega) (show i.1 ≤ m by omega)))
  rw [PolyRaw.length_encode_prod]
  have hm : 1 ≤ m := Nat.succ_pos _
  nlinarith [Nat.mul_le_mul hm hm, Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm,
    Nat.mul_le_mul_left (m * m) hm]

/-! ### Membership -/

private theorem polyRange {α : Type} [BitstringEncoding α] {l : α → List Edge} (hl : PolyRaw l) :
    PolyRaw fun a => List.range ((l a).length + 1) :=
  PolyRaw.range_length_comp (PolyRaw.cons (PolyRaw.const (0, 0, 0)) hl)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum polyRange

private theorem polyRaw_check : PolyRaw fun z : Inst × Cert => check z.1 z.2 := by
  unfold check inputOk tableOk rowOk endpoints ends
  fun_prop

/-- **BOUNDED DIAMETER SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem boundedDiameterSpanningTree_mem_NP :
    boundedDiameterSpanningTreeDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_prod cn (polyCanonical_prod cn cn)
  have de := polyDecodable_prod dn (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list ce) (polyCanonical_prod cn cn)))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list de) (polyDecodable_prod dn dn)))
    (polyCanonical_prod (polyCanonical_list ce) (polyCanonical_list ce))
    (polyDecodable_prod (polyDecodable_list de) (polyDecodable_list de))
    (P := fun i => WellFormed i ∧ BoundedDiameterSpanningTreeFeasible i) (fun x => ?_)
    polyRaw_check (fun _ _ h => check_sound h) (30 * (Polynomial.X + 1) ^ 3) fun i hi => ?_
  · unfold boundedDiameterSpanningTreeDec
    cases bitDecode (α := Inst) x <;> simp
  · simpa using check_complete hi.1 hi.2

end MetaMathlibExt.Complexity.NPComplete.BoundedDiameterSpanningTree
