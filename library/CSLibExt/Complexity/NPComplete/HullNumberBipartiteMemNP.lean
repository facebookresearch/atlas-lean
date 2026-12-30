/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HullNumberBipartiteDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Finset.Sort

/-!
# HULL NUMBER on bipartite graphs belongs to NP

The vertex count is binary, so even listing a hull set can cost exponentially many bits.
Instead we list its complement, with the round in which each vertex is added by geodetic
closure. Such vertices cannot be isolated. A table of distances between reachable pairs of
non-isolated vertices certifies the shortest paths used in these rounds. It suffices to
check local inequalities and descent in the table; no shortest-path algorithm is needed in
the verifier. A two-colouring certificate also checks the edge list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HullNumberBipartite

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open SimpleGraph
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le size_le_self)

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Table := List Row

/-! ## Checking distances -/

private def Joins (e : ℕ × ℕ) (x y : ℕ) : Prop :=
  (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x)

-- A positive entry admits descent. Along any edge one can continue in the table
-- without decreasing the label by more than one.
private def Valid (n : ℕ) (E : Pairs) (D : Table) : Prop :=
  ∀ r ∈ D, r.1 < n ∧ r.2.1 < n ∧
    ((r.1 = r.2.1 ∧ r.2.2 = 0) ∨
      (¬ r.1 = r.2.1) ∧
      (∃ s ∈ D, s.2.1 = r.2.1 ∧ s.2.2 < r.2.2 ∧ ∃ e ∈ E, Joins e r.1 s.1) ∧
      ∀ e ∈ E, (e.1 = r.1 ∨ e.2 = r.1) → ∃ s ∈ D,
        s.2.1 = r.2.1 ∧ Joins e r.1 s.1 ∧ (r.2.2 < s.2.2 ∨ r.2.2 = s.2.2 ∨ s.2.2 + 1 = r.2.2))

variable {i : HullNumberBipartiteInstance} {D : Table}

private theorem joined_adj (hw : WellFormed i) {e : ℕ × ℕ} (he : e ∈ i.2.1)
    {x y : Fin i.1} (hj : Joins e x.val y.val) : (Graph i).Adj x y := by
  have hne := (hw.1.2 e he).2.2.1
  change x ≠ y ∧ ((x.val, y.val) ∈ i.2.1 ∨ (y.val, x.val) ∈ i.2.1)
  rcases hj with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨fun h => hne (a.trans ((congrArg Fin.val h).trans b.symm)),
      Or.inl (by rwa [← a, ← b, Prod.mk.eta])⟩
  · exact ⟨fun h => hne (a.trans ((congrArg Fin.val h.symm).trans b.symm)),
      Or.inr (by rwa [← a, ← b, Prod.mk.eta])⟩

private theorem table_walk (hw : WellFormed i) (h : Valid i.1 i.2.1 D)
    {x y : Fin i.1} {d : ℕ} (hr : (x.val, y.val, d) ∈ D) :
    ∃ p : (Graph i).Walk x y, p.length ≤ d := by
  induction d using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    rcases (h _ hr).2.2 with ⟨hxy, _⟩ | ⟨_, ⟨s, hs, hy, hd, e, he, hj⟩, _⟩
    · have : x = y := Fin.ext hxy
      subst x
      exact ⟨.nil, Nat.zero_le _⟩
    · let z : Fin i.1 := ⟨s.1, (h s hs).1⟩
      have haz : (Graph i).Adj x z := joined_adj hw he hj
      dsimp at hy
      obtain ⟨p, hp⟩ := ih s.2.2 hd (x := z) (by change (s.1, y.val, s.2.2) ∈ D; rwa [← hy])
      exact ⟨.cons haz p, Nat.succ_le_of_lt (hp.trans_lt hd)⟩

private theorem table_lower (h : Valid i.1 i.2.1 D) {x y : Fin i.1} (p : (Graph i).Walk x y)
    {d : ℕ} (hr : (x.val, y.val, d) ∈ D) : d ≤ p.length := by
  induction p generalizing d with
  | nil =>
    rcases (h _ hr).2.2 with ⟨_, he⟩ | ⟨hne, _⟩
    · exact Nat.le_of_eq he
    · exact (hne rfl).elim
  | @cons x z y a p ih =>
    rcases (h _ hr).2.2 with ⟨_, he⟩ | ⟨_, _, hw⟩
    · exact (Nat.le_of_eq he).trans (Nat.zero_le _)
    have hh : ∃ e ∈ i.2.1, Joins e x.val z.val := by
      rcases a.2 with he | he
      · exact ⟨_, he, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, he, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨e, he, hj⟩ := hh
    obtain ⟨s, hs, hy, hz, hd⟩ := hw e he (hj.imp And.left And.right)
    have heq : s.1 = z.val := by unfold Joins at hj hz; dsimp at hz; grind
    dsimp at hy
    have hl := ih (d := s.2.2) (by rwa [← heq, ← hy])
    dsimp at hd
    rw [Walk.length_cons]
    omega

private theorem table_dist (hw : WellFormed i) (h : Valid i.1 i.2.1 D)
    {x y : Fin i.1} {d : ℕ} (hr : (x.val, y.val, d) ∈ D) :
    (Graph i).Reachable x y ∧ (Graph i).dist x y = d := by
  obtain ⟨p, hp⟩ := table_walk hw h hr
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  exact ⟨p.reachable, le_antisymm ((dist_le p).trans hp) (hq ▸ table_lower (i := i) h q hr)⟩

-- Only rows for the support are needed, even on a disconnected graph.
private noncomputable def active (i : HullNumberBipartiteInstance) : Finset (Fin i.1) := by
  classical
  exact (Graph i).support.toFinset

private theorem mem_active {x : Fin i.1} : x ∈ active i ↔ x ∈ (Graph i).support := by
  classical
  simp [active]

private theorem active_card (i : HullNumberBipartiteInstance) :
    (active i).card ≤ 2 * i.2.1.length := by
  let L := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have hs : (active i).image Fin.val ⊆ L.toFinset := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy⟩ := mem_active.mp hx
    rw [List.mem_toFinset, List.mem_append]
    exact hy.2.imp (List.mem_map_of_mem (f := Prod.fst)) (List.mem_map_of_mem (f := Prod.snd))
  have hb := (Finset.card_le_card hs).trans L.toFinset_card_le
  simpa [Finset.card_image_of_injective _ Fin.val_injective, L, two_mul] using hb

private noncomputable def distances (i : HullNumberBipartiteInstance) : Table := by
  classical
  exact (((active i ×ˢ active i).filter fun p => (Graph i).Reachable p.1 p.2).toList.map
    fun p => (p.1.val, p.2.val, (Graph i).dist p.1 p.2))

private theorem distance_entry {x y : Fin i.1} (hx : x ∈ (Graph i).support)
    (hy : y ∈ (Graph i).support) (hxy : (Graph i).Reachable x y) :
    (x.val, y.val, (Graph i).dist x y) ∈ distances i := by
  classical
  exact List.mem_map.mpr ⟨(x, y), by simp [mem_active, hx, hy, hxy], rfl⟩

private theorem distance_cases {r : Row} (hr : r ∈ distances i) :
    ∃ x y : Fin i.1, y ∈ (Graph i).support ∧ (Graph i).Reachable x y ∧
      r = (x.val, y.val, (Graph i).dist x y) := by
  classical
  obtain ⟨⟨x, y⟩, hm, rfl⟩ := List.mem_map.mp hr
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_product, mem_active] at hm
  exact ⟨x, y, hm.1.2, hm.2, rfl⟩

private theorem distances_valid (hw : WellFormed i) : Valid i.1 i.2.1 (distances i) := by
  intro r hr
  obtain ⟨x, y, hy, hxy, rfl⟩ := distance_cases hr
  refine ⟨x.isLt, y.isLt, ?_⟩
  by_cases heq : x = y
  · subst x
    exact Or.inl ⟨rfl, dist_self⟩
  refine Or.inr ⟨fun h => heq (Fin.ext h), ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_dist
    cases p with
    | nil => exact (heq rfl).elim
    | @cons _ z _ a p =>
      refine ⟨_, distance_entry a.mem_support_right hy p.reachable, rfl, ?_, ?_⟩
      · rw [Walk.length_cons] at hp
        exact (dist_le p).trans_lt (Nat.lt_succ_self _ |>.trans_eq hp)
      · rcases a.2 with h | h
        · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩
  · intro e he hm
    have hgt : ∃ z : Fin i.1, Joins e x.val z.val := by
      obtain ⟨h₁, h₂, _⟩ := hw.1.2 e he
      rcases hm with h | h
      · exact ⟨⟨e.2, h₂⟩, Or.inl ⟨h, rfl⟩⟩
      · exact ⟨⟨e.1, h₁⟩, Or.inr ⟨rfl, h⟩⟩
    obtain ⟨z, hj⟩ := hgt
    have ha : (Graph i).Adj x z := joined_adj hw he hj
    refine ⟨_, distance_entry ha.mem_support_right hy (ha.symm.reachable.trans hxy), rfl, hj, ?_⟩
    have h := ha.reachable.dist_triangle_left y
    rw [dist_eq_one_iff_adj.mpr ha] at h
    dsimp
    omega

/-! ## A sparse derivation of the hull -/

-- Omitted vertices are seeds. All recorded occurrences of a non-seed used as
-- an endpoint must have strictly smaller round numbers.
private def Earlier (R : Pairs) (x t : ℕ) : Prop := ∀ r ∈ R, r.1 = x → r.2 < t

private def Derived (D : Table) (R : Pairs) : Prop :=
  ∀ r ∈ R, ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D,
    a.2.1 = r.1 ∧ b.1 = r.1 ∧ c.1 = a.1 ∧ c.2.1 = b.2.1 ∧ a.2.2 + b.2.2 = c.2.2 ∧
      Earlier R a.1 r.2 ∧ Earlier R b.2.1 r.2

private theorem derived_mem (hw : WellFormed i) (hd : Valid i.1 i.2.1 D) {R : Pairs}
    (hr : Derived D R) {C : Set (Fin i.1)} (hc : IsGeodeticallyConvex (Graph i) C)
    (hs : ∀ x : Fin i.1, x.val ∉ R.map Prod.fst → x ∈ C)
    {t : ℕ} {x : Fin i.1} (hx : (x.val, t) ∈ R) : x ∈ C := by
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    have prev (u : Fin i.1) (hu : Earlier R u.val t) : u ∈ C := by
      by_cases h : u.val ∈ R.map Prod.fst
      · obtain ⟨⟨v, k⟩, hv, hk⟩ := List.mem_map.mp h
        change v = u.val at hk
        subst v
        exact ih k (hu _ hv rfl) hv
      · exact hs u h
    obtain ⟨a, ha, b, hb, c, hcd, hax, hbx, hca, hcb, he, hu, hv⟩ := hr _ hx
    dsimp at hax hbx
    let u : Fin i.1 := ⟨a.1, (hd a ha).1⟩
    let v : Fin i.1 := ⟨b.2.1, (hd b hb).2.1⟩
    obtain ⟨hux, da⟩ := table_dist hw hd (x := u) (y := x) (d := a.2.2)
      (by change (a.1, x.val, a.2.2) ∈ D; rwa [← hax])
    obtain ⟨hxv, db⟩ := table_dist hw hd (x := x) (y := v) (d := b.2.2)
      (by change (x.val, b.2.1, b.2.2) ∈ D; rwa [← hbx])
    have dc := (table_dist hw hd (x := u) (y := v) (d := c.2.2)
      (by change (a.1, b.2.1, c.2.2) ∈ D; rwa [← hca, ← hcb])).2
    obtain ⟨p, hp⟩ := hux.exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := hxv.exists_walk_length_eq_dist
    exact hc u (prev u hu) v (prev v hv) (p.append q)
      (by rw [Walk.length_append, hp, hq, da, db, dc, he]) x
      ((p.mem_support_append_iff q).mpr (Or.inl p.end_mem_support))

private theorem ranks {S : Finset (Fin i.1)}
    (h : ∀ C : Set (Fin i.1), ↑S ⊆ C → IsGeodeticallyConvex (Graph i) C → C = Set.univ) :
    ∃ t : Fin i.1 → ℕ, ∀ x ∉ S, S.card ≤ t x ∧ t x < i.1 ∧
      ∃ u v : Fin i.1, (u ∈ S ∨ t u < t x) ∧ (v ∈ S ∨ t v < t x) ∧
        ∃ p : (Graph i).Walk u v, p.length = (Graph i).dist u v ∧ x ∈ p.support := by
  classical
  by_cases hc : IsGeodeticallyConvex (Graph i) ↑S
  · exact ⟨fun _ => 0, fun x hx => (hx (show x ∈ (↑S : Set _) by
      rw [h _ Set.Subset.rfl hc]; trivial)).elim⟩
  unfold IsGeodeticallyConvex at hc
  push Not at hc
  obtain ⟨u, hu, v, hv, p, hp, w, hw, hwS⟩ := hc
  change w ∉ S at hwS
  have hcard := Finset.card_lt_card (Finset.ssubset_insert hwS)
  have hb := Finset.card_le_univ (insert w S)
  rw [Fintype.card_fin] at hb
  obtain ⟨t, ht⟩ := ranks (S := insert w S)
    (fun C hs => h C ((Finset.coe_subset.mpr (Finset.subset_insert w S)).trans hs))
  let t' := fun y => if y = w then S.card else t y
  refine ⟨t', fun x hx => ?_⟩
  by_cases hxe : x = w
  · subst x
    exact ⟨by simp [t'], by simpa [t'] using hcard.trans_le hb, u, v, Or.inl hu,
      Or.inl hv, p, hp, hw⟩
  obtain ⟨hl, hg, a, b, ha, hb', q, hq, hxq⟩ := ht x (by simp [hx, hxe])
  have prev (y) (hy : y ∈ insert w S ∨ t y < t x) : y ∈ S ∨ t' y < t' x := by
    by_cases he : y = w
    · right; simpa [t', he, hxe] using hcard.trans_le hl
    · simpa [t', he, hxe] using hy
  exact ⟨by simpa [t', hxe] using hcard.le.trans hl, by simpa [t', hxe] using hg,
    a, b, prev a ha, prev b hb', q, hq, hxq⟩
termination_by i.1 - S.card
decreasing_by
  have := Fintype.card_fin i.1
  omega

-- Certificate: edge colours, seed count, non-seed count, sorted non-seeds with
-- their rounds, and the distance table.
private abbrev Cert := Pairs × ℕ × ℕ × Pairs × Table

private def Check (i : HullNumberBipartiteInstance) (c : Cert) : Prop :=
  GraphColoring.Verification.ok i.1 2 i.2.1 c.1 = true ∧ 0 < i.2.2 ∧ ¬ i.2.2 < c.2.1 ∧
  c.2.1 + c.2.2.1 = i.1 ∧ c.2.2.2.1.length = c.2.2.1 ∧
  (c.2.2.1 = 0 ∨ MaximumLeafSpanningTree.ascending Prod.fst c.2.2.2.1 (i.1, 0) = true) ∧
  Valid i.1 i.2.1 c.2.2.2.2 ∧ Derived c.2.2.2.2 c.2.2.2.1

private theorem sound {c : Cert} (h : Check i c) :
    WellFormed i ∧ HullNumberBipartiteFeasible i := by
  classical
  obtain ⟨col, k, l, R, D⟩ := c
  unfold Check at h
  dsimp only at h
  obtain ⟨hg, hk, hb, hn, hl, hsort, hd, hr⟩ := h
  obtain ⟨he, hc⟩ := GraphColoring.Verification.sound hg
  have hw : WellFormed i := ⟨he, hc, hk⟩
  have hs : (R.map Prod.fst).Pairwise (· < ·) ∧ ∀ r ∈ R, r.1 < i.1 := by
    rcases hsort with h0 | ha
    · have := List.length_eq_zero_iff.mp (hl.trans h0)
      simp [this]
    · exact (MaximumLeafSpanningTree.ascending_iff.mp ha).2
  let M := Finset.univ.filter fun x : Fin i.1 => x.val ∈ R.map Prod.fst
  have him : M.image Fin.val = (R.map Prod.fst).toFinset := by
    ext a
    simp only [Finset.mem_image, M, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro ha
      obtain ⟨r, hR, rfl⟩ := List.mem_map.mp ha
      exact ⟨⟨r.1, hs.2 _ hR⟩, List.mem_map_of_mem hR, rfl⟩
  have hm : M.card = l := by
    rw [← Finset.card_image_of_injective M Fin.val_injective, him,
      List.toFinset_card_of_nodup (hs.1.imp ne_of_lt), List.length_map, hl]
  refine ⟨hw, Mᶜ, ?_, fun C hsub hconv => Set.eq_univ_of_forall fun x => ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin, hm]
    omega
  · have seed (y : Fin i.1) (hy : y.val ∉ R.map Prod.fst) : y ∈ C :=
      hsub (Finset.mem_compl.mpr fun h => hy (Finset.mem_filter.mp h).2)
    by_cases hx : x.val ∈ R.map Prod.fst
    · obtain ⟨⟨a, t⟩, ht, ha⟩ := List.mem_map.mp hx
      change a = x.val at ha
      subst a
      exact derived_mem hw hd hr hconv seed ht
    · exact seed x hx

/-! ## Constructing and bounding the certificate -/

private theorem short_table {B : ℕ} (hn : i.1.size ≤ B) (he : i.2.1.length ≤ B) :
    (bitEncode (distances i)).length ≤ (2 * B) ^ 2 * (2 * (5 * B + 2) + 1) := by
  classical
  have hlen : (distances i).length ≤ (2 * B) ^ 2 := by
    unfold distances
    rw [List.length_map, Finset.length_toList]
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, ← sq]
    exact Nat.pow_le_pow_left ((active_card i).trans (Nat.mul_le_mul_left _ he)) _
  refine (length_bitEncode_list_le (m := 5 * B + 2) ?_).trans
    (Nat.mul_le_mul_right _ hlen)
  intro r hr
  obtain ⟨x, y, _, hxy, rfl⟩ := distance_cases hr
  obtain ⟨p, hp, hdist⟩ := hxy.exists_path_of_dist
  have hd := hp.length_lt
  rw [Fintype.card_fin, hdist] at hd
  have := (Nat.size_le_size hd.le).trans hn
  have := (Nat.size_le_size x.isLt.le).trans hn
  have := (Nat.size_le_size y.isLt.le).trans hn
  change (delimit (bitEncode x.val) ++ bitEncode (y.val, (Graph i).dist x y)).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
    BinaryNatEncoding.bitEncode_pair_nat_length]
  dsimp
  omega

private theorem short_cert {x : List Bool} (hx : bitDecode x = some i) {col R : Pairs}
    (hl : col.length = i.2.1.length) (hc : ∀ c ∈ col, c.1 < 2 * i.2.1.length ∧
      c.2 < 2 * i.2.1.length) (hr : R.length ≤ 2 * i.2.1.length)
    (hb : ∀ r ∈ R, r.1 < i.1 ∧ r.2 < i.1) {k l : ℕ} (hkl : k + l = i.1) :
    (bitEncode (col, k, l, R, distances i)).length ≤ 400 * (x.length + 1) ^ 3 := by
  have he := decoded_middle_list_length_le (a := i.1) (bs := i.2.1) (c := i.2.2) hx
  have hn : i.1.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, _⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, Option.some.inj hp,
      BinaryNatEncoding.length_encodeNat] at h
    rw [List.length_append, length_delimit]
    omega
  have hcol : (bitEncode col).length ≤ x.length * (2 * (6 * x.length + 1) + 1) := by
    refine (length_bitEncode_list_le (m := 6 * x.length + 1) ?_).trans
      (Nat.mul_le_mul_right _ (hl.trans_le he))
    intro c hm
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    obtain ⟨ha, hb'⟩ := hc c hm
    have := size_le_self c.1
    have := size_le_self c.2
    omega
  have hR : (bitEncode R).length ≤ 2 * x.length * (2 * (3 * (x.length + 1) + 1) + 1) := by
    refine (length_bitEncode_list_le (m := 3 * (x.length + 1) + 1) ?_).trans
      (Nat.mul_le_mul_right _ (hr.trans (Nat.mul_le_mul_left _ he)))
    intro r hm
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := (Nat.size_le_size (hb r hm).1.le).trans hn
    have := (Nat.size_le_size (hb r hm).2.le).trans hn
    omega
  have ht := short_table hn (he.trans (Nat.le_succ _))
  have hk := (Nat.size_le_size (show k ≤ i.1 by omega)).trans hn
  have hl' := (Nat.size_le_size (show l ≤ i.1 by omega)).trans hn
  change (delimit (bitEncode col) ++ (delimit (bitEncode k) ++ (delimit (bitEncode l) ++
    (delimit (bitEncode R) ++ bitEncode (distances i))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

private theorem complete {x : List Bool} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : HullNumberBipartiteFeasible i) :
    ∃ c : Cert, Check i c ∧ (bitEncode c).length ≤ 400 * (x.length + 1) ^ 3 := by
  classical
  obtain ⟨col, hg, hl, hc⟩ := GraphColoring.Verification.complete
    (n := i.1) (es := i.2.1) (K := 2) hw.1 hw.2.1
  obtain ⟨S, hk, hS⟩ := hf
  obtain ⟨t, ht⟩ := ranks (i := i) hS
  let L := Sᶜ.sort (· ≤ ·)
  let R : Pairs := L.map fun v => (v.val, t v)
  have hm (r) (hr : r ∈ R) : ∃ v ∉ S, r = (v.val, t v) := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    exact ⟨v, by simpa [L] using hv, rfl⟩
  have hb : ∀ r ∈ R, r.1 < i.1 ∧ r.2 < i.1 := by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := hm r hr
    exact ⟨v.isLt, (ht v hv).2.1⟩
  have hlen : R.length = Sᶜ.card := by simp [R, L]
  have hn : S.card + Sᶜ.card = i.1 := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hlt {u w : Fin i.1} (hw : w ∉ S) (hu : u ∈ S ∨ t u < t w) : u ≠ w := by
    rintro rfl
    exact hu.elim hw (lt_irrefl _)
  have hs : Sᶜ ⊆ active i := by
    intro w hw'
    have hwS := Finset.mem_compl.mp hw'
    obtain ⟨_, _, u, v, hu, _, p, _, hp⟩ := ht w hwS
    exact mem_active.mpr (mem_support_of_reachable (hlt hwS hu).symm
      (p.takeUntil w hp).reachable.symm)
  refine ⟨(col, S.card, Sᶜ.card, R, distances i), ⟨hg, hw.2.2, not_lt.mpr hk, hn, hlen,
    ?_, distances_valid hw, ?_⟩, short_cert hx hl hc
      (hlen.trans_le ((Finset.card_le_card hs).trans (active_card i))) hb hn⟩
  · by_cases hz : Sᶜ.card = 0
    · exact Or.inl hz
    right
    apply MaximumLeafSpanningTree.ascending_iff.mpr
    refine ⟨fun h => hz (hlen.symm.trans (List.length_eq_zero_iff.mpr h)), ?_,
      fun r hr => (hb r hr).1⟩
    have hL : L.Pairwise (· < ·) := Sᶜ.sortedLT_sort.pairwise
    rw [List.pairwise_map, List.pairwise_map]
    exact hL
  · intro r hr
    obtain ⟨w, hwS, rfl⟩ := hm r hr
    obtain ⟨_, _, u, v, hu, hv, p, hp, hw'⟩ := ht w hwS
    have hprev (z : Fin i.1) (hz : z ∈ S ∨ t z < t w) : Earlier R z.val (t w) := by
      intro s hsr he
      obtain ⟨y, hy, rfl⟩ := hm s hsr
      have : y = z := Fin.ext he
      subst y
      exact hz.resolve_left hy
    have huw := (p.takeUntil w hw').reachable
    have hwv := (p.dropUntil w hw').reachable
    have ha := mem_support_of_reachable (hlt hwS hu) huw
    have hbw := mem_active.mp (hs (Finset.mem_compl.mpr hwS))
    have hv' := mem_support_of_reachable (hlt hwS hv) hwv.symm
    refine ⟨_, distance_entry ha hbw huw, _, distance_entry hbw hv' hwv,
      _, distance_entry ha hv' p.reachable, rfl, rfl, rfl, rfl, ?_, hprev u hu, hprev v hv⟩
    dsimp only
    rw [← length_eq_dist_of_subwalk hp (p.isSubwalk_takeUntil hw'),
      ← length_eq_dist_of_subwalk hp (p.isSubwalk_dropUntil hw'), ← Walk.length_append,
      p.take_spec hw', hp]

/-! ## Polynomial-time tests on decoded data

A reader need only preserve the decoded value, not the particular encoding. This
lets us nest bounded quantifiers without normalising the enclosing records.
-/

open DecodedInputTests

-- The bipartiteness check uses two colours rather than one colour per vertex.
private theorem testsColors {A : Type} [BitstringEncoding A] {n : A → ℕ} {E C : A → Pairs}
    (hn : Reads n) (he : Reads E) (hc : Reads C) :
    Checks (fun a => GraphColoring.Verification.ok (n a) 2 (E a) (C a) = true) := by
  obtain ⟨_, hx, ex⟩ := hn.pair (he.pair (Reads.const (2 : ℕ)))
  obtain ⟨_, hy, ey⟩ := hc
  refine ⟨_, (StreamScan.polyPair hx hy).comp GraphColoring.Verification.isPolyTime_gcCheck,
    fun ha => ?_⟩
  simp only [Function.comp_apply, GraphColoring.Verification.gcCheck, ex ha, ey ha]

private theorem testsCheck :
    Checks (fun q : HullNumberBipartiteInstance × Cert => Check q.1 q.2) := by
  simp only [Check, Valid, Joins, Derived, Earlier]
  repeat' first
    | exact Reads.self
    | exact Reads.const (0 : ℕ)
    | exact Reads.const (1 : ℕ)
    | apply Reads.fst
    | apply Reads.snd
    | apply Decoded.Reads.add
    | apply testsColors
    | apply Checks.ordered
    | apply Checks.lengthEq
    | apply Checks.all
    | apply Checks.any
    | apply Checks.eq
    | apply Checks.lt
    | apply Checks.and
    | apply Checks.or
    | apply Checks.not
    | apply Checks.imp

/-- **HULL NUMBER belongs to NP on bipartite graphs.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem hullNumberBipartite_mem_NP :
    hullNumberBipartiteDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have hp := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable HullNumberBipartiteInstance :=
    polyDecodable_prod hn (polyDecodable_prod hp hn)
  have ht := polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hn))
  have hc : PolyDecodable Cert := polyDecodable_prod hp (polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_prod hp ht)))
  refine mem_NP_of_checks (check := Check)
    (good := fun i => WellFormed i ∧ HullNumberBipartiteFeasible i)
    hi hc (Polynomial.C 400 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    testsCheck (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := HullNumberBipartiteInstance) x <;> simp [hullNumberBipartiteDec, hx]
  · simpa using complete hx h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.HullNumberBipartite
