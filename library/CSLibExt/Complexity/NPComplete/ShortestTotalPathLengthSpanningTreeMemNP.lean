/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTreeDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# SHORTEST TOTAL PATH LENGTH SPANNING TREE belongs to NP

A certificate lists the tree edges, the nonzero vertices (as edges to zero), distance
labels for ordered pairs and a list of charges. The verifier checks that every off-diagonal
label can decrease by stepping along a tree edge. Thus the labels bound actual distances
from above and certify connectivity. For a label `d` on `u < v`, each `k < d` below the
vertex count requires its own charge `(u, v, k)`. Comparing the number of charges to the
binary budget suffices; the verifier never loops up to an input number.

On yes-instances the tree has `n - 1` edges, so `n` is at most one more than the input
length. Exact distances then give at most `n³` charges, even for a very large budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)
open DecodedInputTests
open Cslib.Complexity.Karp (edgeGraph)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Entries := List (ℕ × ℕ × ℕ)
private abbrev Cert := Edges × Edges × Entries × Entries
private abbrev Input := ShortestTotalPathLengthSpanningTreeInstance

/-- The identity coloring checks precisely that a list encodes a simple graph. -/
private def Valid (n : ℕ) (es : Edges) := GraphColoring.WellFormed (n, es, n)

open GraphColoring.Verification in
private theorem identity_coloring (n : ℕ) (es : Edges) : ok n n es es = true ↔ Valid n es := by
  refine ⟨fun h => (sound h).1, ?_⟩
  rintro ⟨hnd, hw⟩
  have hrec := recs_map es id
  rw [List.map_id] at hrec
  simp only [ok, hrec, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, allPairs_iff, List.pairwise_map, id_eq]
  refine ⟨⟨⟨trivial, em _⟩, fun e he => ?_⟩, hnd.imp_of_mem fun {e f} he hf hne => ?_⟩
  · obtain ⟨ha, hb, hab, -⟩ := hw e he
    exact (single_iff ..).2 ⟨ha, hb, ha, hb, hab, hab⟩
  · rw [pairOk_iff]
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
    exact (hw e he).2.2.2 ((show f = (e.2, e.1) from Prod.ext h.2.symm h.1.symm) ▸ hf)

/-- A check using only bounded quantification over lists, frame counts and comparisons. -/
private def Pass (i : Input) (c : Cert) : Prop :=
  let t := c.1
  let vs := c.2.1
  let vertices := (0, 0) :: vs
  let labels := c.2.2.1
  let charges := c.2.2.2
  Valid i.1 i.2.1 ∧ 0 < i.2.2 ∧ Valid i.1 t ∧
  (∀ e ∈ t, ∃ f ∈ i.2.1, e.1 = f.1 ∧ e.2 = f.2) ∧
  ((0, 0) :: t).length = i.1 ∧ Valid i.1 vs ∧ vertices.length = i.1 ∧
  (∀ e ∈ vs, e.2 = 0) ∧
  (∀ a ∈ vertices, ∀ b ∈ vertices, ∃ r ∈ labels, r.1 = a.1 ∧ r.2.1 = b.1) ∧
  (∀ r ∈ labels, r.1 = r.2.1 ∨ ∃ q ∈ labels, q.1 = r.1 ∧ q.2.2 < r.2.2 ∧
    ∃ e ∈ t, (e.1 = r.2.1 ∧ e.2 = q.2.1) ∨ (e.2 = r.2.1 ∧ e.1 = q.2.1)) ∧
  (∀ r ∈ labels, ∀ k ∈ vertices, r.1 < r.2.1 → k.1 < r.2.2 →
    ∃ z ∈ charges, z.1 = r.1 ∧ z.2.1 = r.2.1 ∧ z.2.2 = k.1) ∧
  ¬ i.2.2 < charges.length

/-! ### Realizing the bounded tests on possibly noncanonical input strings -/

private theorem Reads.cons {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {f : A → B} {l : A → List B} (h : Reads f) (k : Reads l) :
    Reads (fun a => f a :: l a) := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨r, hr, hf⟩ := k
  refine ⟨_, polyPack hg hr, fun ha => ?_⟩
  simp only [decode_list_delimit, he ha, hf ha, Option.bind_some, Option.map_some]

private theorem pass_check : Checks (fun p : Input × Cert => Pass p.1 p.2) := by
  simp only [Pass, ← identity_coloring, not_lt]
  repeat'
    first
    | apply Checks.colour
    | apply Checks.and
    | apply Checks.all
    | apply Checks.any
    | apply Checks.or
    | apply Checks.imp
    | apply Checks.lengthEq
    | apply Checks.lengthLe
    | apply Checks.lt
    | apply Checks.eq
    | exact Reads.self
    | exact Reads.const _
    | apply Reads.cons
    | apply Reads.fst
    | apply Reads.snd

/-! ### Counting edges and distance units -/

private theorem edge_count {n : ℕ} {t : Edges} (hv : Valid n t) :
    Nat.card (edgeGraph n t).edgeSet = t.length := by
  classical
  let f := fun e : ℕ × ℕ => s(e.1, e.2)
  have hi : Set.InjOn f (↑t.toFinset : Set (ℕ × ℕ)) := by
    intro e he b hb h
    rcases Sym2.mk_eq_mk_iff.mp h with h | h
    · exact h
    · subst e
      exact ((hv.2 b (List.mem_toFinset.mp hb)).2.2.2 (List.mem_toFinset.mp he)).elim
  have heq : (edgeGraph n t).edgeFinset.image (Sym2.map Fin.val) = t.toFinset.image f := by
    ext z
    simp only [Finset.mem_image, List.mem_toFinset, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨e, he, rfl⟩
      induction e using Sym2.inductionOn with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        change u ≠ v ∧ ((u.val, v.val) ∈ t ∨ (v.val, u.val) ∈ t) at he
        rcases he.2 with h | h
        · exact ⟨_, h, rfl⟩
        · exact ⟨_, h, Sym2.eq_swap⟩
    · rintro ⟨⟨u, v⟩, hm, rfl⟩
      obtain ⟨hu, hv', hne, -⟩ := hv.2 _ hm
      refine ⟨s((⟨u, hu⟩ : Fin n), ⟨v, hv'⟩), (SimpleGraph.mem_edgeSet _).2 ?_, rfl⟩
      exact ⟨fun h => hne (congrArg Fin.val h), Or.inl hm⟩
  have hc := congrArg Finset.card heq
  rw [Finset.card_image_of_injective _ (Sym2.map.injective Fin.val_injective),
    Finset.card_image_of_injOn hi, List.toFinset_card_of_nodup hv.1,
    SimpleGraph.edgeFinset_card] at hc
  rwa [Nat.card_eq_fintype_card]

/-- One token per step on each unordered pair, with no multiplicities. -/
private noncomputable def units {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.univ : Finset (Fin n)).sigma fun u =>
    (Finset.univ.filter (u < ·)).sigma fun v => Finset.range (G.dist u v)).image
      fun p => (p.1.val, p.2.1.val, p.2.2)

private theorem units_card {n : ℕ} (G : SimpleGraph (Fin n)) :
    (units G).card = totalPathLength G := by
  unfold units
  rw [Finset.card_image_of_injective]
  · simp only [Finset.card_sigma, Finset.card_range, totalPathLength]
  · rintro ⟨u, v, k⟩ ⟨a, b, j⟩ h
    simp only [Prod.mk.injEq, Fin.val_inj] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

private theorem mem_units {n : ℕ} {G : SimpleGraph (Fin n)} {z : ℕ × ℕ × ℕ} :
    z ∈ units G ↔ ∃ u v : Fin n, u < v ∧ ∃ k < G.dist u v, (u.val, v.val, k) = z := by
  simp [units, Finset.mem_sigma, Sigma.exists, and_assoc, exists_and_left]

private theorem shorter {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected) (u v : Fin n) :
    G.dist u v < n := by
  obtain ⟨w, hp, he⟩ := hc.exists_path_of_dist u v
  simpa only [he, Fintype.card_fin] using hp.length_lt

/-! ### Soundness -/

private theorem covers {n : ℕ} {vs : Edges} (hv : Valid n vs)
    (hl : ((0, 0) :: vs).length = n) (hz : ∀ e ∈ vs, e.2 = 0) {k : ℕ} (hk : k < n) :
    (k, 0) ∈ (0, 0) :: vs := by
  have hnd : ((0, 0) :: vs).Nodup := List.nodup_cons.mpr
    ⟨fun h => (hv.2 _ h).2.2.1 rfl, hv.1⟩
  have hs : (0, 0) :: vs ⊆ (List.range n).map fun v => (v, 0) := by
    intro e he
    refine List.mem_map.mpr ⟨e.1, List.mem_range.mpr ?_, Prod.ext rfl ?_⟩
    · rcases List.mem_cons.mp he with rfl | hm
      · exact Nat.zero_lt_of_lt hk
      · exact (hv.2 e hm).1
    · rcases List.mem_cons.mp he with rfl | hm
      · rfl
      · exact (hz e hm).symm
  have hp := (hnd.subperm hs).perm_of_length_le (by simp [hl])
  exact hp.mem_iff.mpr (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

private theorem soundness {i : Input} {c : Cert} (h : Pass i c) :
    WellFormed i ∧ ShortestTotalPathLengthSpanningTreeFeasible i := by
  obtain ⟨n, es, b⟩ := i
  obtain ⟨t, vs, labels, charges⟩ := c
  unfold Pass at h
  dsimp only at h
  obtain ⟨he, hb, ht, hs, hlen, hv, hn, hz, hfull, hstep, hcharge, hbudget⟩ := h
  let G := edgeGraph n t
  have hsub : t ⊆ es := by
    intro e he'
    obtain ⟨f, hf, h₁, h₂⟩ := hs e he'
    rwa [Prod.ext h₁ h₂]
  have label (u v : Fin n) : ∃ d, (u.val, v.val, d) ∈ labels := by
    obtain ⟨⟨a, b', d⟩, hm, rfl, rfl⟩ := hfull _ (covers hv hn hz u.isLt) _
      (covers hv hn hz v.isLt)
    exact ⟨d, hm⟩
  have bound (d : ℕ) (u v : Fin n) (hm : (u.val, v.val, d) ∈ labels) :
      G.Reachable u v ∧ G.dist u v ≤ d := by
    induction d using Nat.strong_induction_on generalizing v with
    | _ d ih =>
      rcases hstep _ hm with huv | ⟨⟨a, w, j⟩, hq, ha, hj, e, het, hadj⟩
      · obtain rfl := Fin.ext (show u.val = v.val from huv)
        simp
      · change a = u.val at ha
        subst a
        obtain ⟨h₁, h₂, hne, -⟩ := ht.2 e het
        have hw : w < n := by
          rcases hadj with ⟨-, hw⟩ | ⟨-, hw⟩
          · exact (show e.2 = w from hw) ▸ h₂
          · exact (show e.1 = w from hw) ▸ h₁
        let p : Fin n := ⟨w, hw⟩
        have hp : G.Adj v p := by
          change v ≠ p ∧ ((v.val, w) ∈ t ∨ (w, v.val) ∈ t)
          rcases hadj with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
          · have heq : e = (v.val, w) := Prod.ext ha hb'
            subst e
            exact ⟨fun h => hne (congrArg Fin.val h), Or.inl het⟩
          · have heq : e = (w, v.val) := Prod.ext hb' ha
            subst e
            exact ⟨fun h => hne (congrArg Fin.val h.symm), Or.inr het⟩
        obtain ⟨hr, hd⟩ := ih j hj p hq
        refine ⟨hr.trans hp.symm.reachable, (hp.symm.reachable.dist_triangle_right u).trans ?_⟩
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hp.symm]
        exact (Nat.succ_le_succ hd).trans hj
  have hc : G.Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, hn ▸ Nat.succ_pos _⟩⟩
    exact ⟨fun u v => (bound _ u v (label u v).choose_spec).1⟩
  refine ⟨⟨he, hb⟩, G, ?_, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc, ?_⟩, ?_⟩
  · intro u v hadj
    change u ≠ v ∧ ((u.val, v.val) ∈ t ∨ (v.val, u.val) ∈ t) at hadj
    exact ⟨hadj.1, hadj.2.imp (fun h => hsub h) (fun h => hsub h)⟩
  · rw [edge_count ht, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hlen
  · rw [← units_card]
    refine le_trans (Finset.card_le_card (t := charges.toFinset) ?_)
      ((List.toFinset_card_le _).trans (le_of_not_gt hbudget))
    intro z hmem
    obtain ⟨u, v, huv, k, hk, rfl⟩ := mem_units.mp hmem
    obtain ⟨d, hd⟩ := label u v
    obtain ⟨z, hzm, h₁, h₂, h₃⟩ := hcharge _ hd _ (covers hv hn hz (hk.trans (shorter hc u v)))
      huv (hk.trans_le (bound d u v hd).2)
    have heq : z = (u.val, v.val, k) := Prod.ext h₁ (Prod.ext h₂ h₃)
    exact List.mem_toFinset.mpr (heq ▸ hzm)

/-! ### Constructing certificates -/

/-- Keep exactly the input edges of the proposed tree, in their given orientations. -/
private theorem realize {n : ℕ} {es : Edges} {G : SimpleGraph (Fin n)} (he : Valid n es)
    (hle : G ≤ edgeGraph n es) : ∃ t : Edges, Valid n t ∧ t ⊆ es ∧ edgeGraph n t = G := by
  classical
  let P := fun e : ℕ × ℕ => ∃ u v : Fin n, e = (u.val, v.val) ∧ G.Adj u v
  let t := es.filter (fun e => decide (P e))
  have hs : t ⊆ es := List.filter_sublist.subset
  have mem (u v : Fin n) : (u.val, v.val) ∈ t ↔ (u.val, v.val) ∈ es ∧ G.Adj u v := by
    simp [t, P, Fin.val_inj]
  refine ⟨t, ⟨he.1.filter _, fun e hm => ?_⟩, hs, ?_⟩
  · obtain ⟨ha, hb, hc, hd⟩ := he.2 e (hs hm)
    exact ⟨ha, hb, hc, fun h => hd (hs h)⟩
  · ext u v
    change (u ≠ v ∧ ((u.val, v.val) ∈ t ∨ (v.val, u.val) ∈ t)) ↔ G.Adj u v
    rw [mem, mem]
    constructor
    · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
      · exact h
      · exact h.symm
    · intro h
      have hm : u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) := hle h
      exact ⟨hm.1, hm.2.imp (fun a => ⟨a, h⟩) (fun a => ⟨a, h.symm⟩)⟩

/-- A star serves only to enumerate the nonzero vertices. Its validity test enforces
both the absence of duplicates and the exclusion of `0` from the first coordinates. -/
private theorem star {n : ℕ} (hn : 0 < n) :
    ∃ vs : Edges, Valid n vs ∧ ((0, 0) :: vs).length = n ∧ ∀ e ∈ vs, e.2 = 0 := by
  let s := (Finset.range n).erase 0
  let vs := s.toList.map (fun v => (v, 0))
  have hz : ∀ e ∈ vs, e.2 = 0 := by simp [vs]
  refine ⟨vs, ⟨(Finset.nodup_toList _).map (fun a b h => congrArg Prod.fst h), ?_⟩, ?_, hz⟩
  · intro e he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    obtain ⟨hne, hlt⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hv)
    exact ⟨Finset.mem_range.mp hlt, hn, hne, fun h => hne (hz _ h)⟩
  · simp only [vs, s, List.length_cons, List.length_map, Finset.length_toList,
      Finset.card_erase_of_mem (Finset.mem_range.mpr hn), Finset.card_range]
    omega

private noncomputable def table {n : ℕ} (G : SimpleGraph (Fin n)) : Entries :=
  (Finset.univ : Finset (Fin n × Fin n)).toList.map fun p =>
    (p.1.val, p.2.val, G.dist p.1 p.2)

private theorem in_table {n : ℕ} {G : SimpleGraph (Fin n)} {r : ℕ × ℕ × ℕ} :
    r ∈ table G ↔ ∃ u v : Fin n, (u.val, v.val, G.dist u v) = r := by
  simp [table]

private theorem exact_pass {n b : ℕ} {es t vs : Edges} (he : Valid n es) (hb : 0 < b)
    (ht : Valid n t) (hs : t ⊆ es) (hv : Valid n vs) (hn : ((0, 0) :: vs).length = n)
    (hz : ∀ e ∈ vs, e.2 = 0) (hG : (edgeGraph n t).IsTree)
    (hc : totalPathLength (edgeGraph n t) ≤ b) :
    Pass (n, es, b) (t, vs, table (edgeGraph n t), (units (edgeGraph n t)).toList) := by
  let G := edgeGraph n t
  refine ⟨he, hb, ht, fun e h => ⟨e, hs h, rfl, rfl⟩, ?_, hv, hn, hz, ?_, ?_, ?_, ?_⟩
  · have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hG).2
    rw [edge_count ht, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    exact hcard
  · have hlt : ∀ a ∈ (0, 0) :: vs, a.1 < n := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact hn ▸ Nat.succ_pos _
      · exact (hv.2 a h).1
    intro a ha b' hb'
    let u : Fin n := ⟨a.1, hlt a ha⟩
    let v : Fin n := ⟨b'.1, hlt b' hb'⟩
    exact ⟨_, in_table.mpr ⟨u, v, rfl⟩, rfl, rfl⟩
  · intro r hr
    obtain ⟨u, v, rfl⟩ := in_table.mp hr
    by_cases h : v = u
    · exact Or.inl (congrArg Fin.val h.symm)
    obtain ⟨p, hp, hd⟩ := SimpleGraph.exists_parent hG.connected h
    refine Or.inr ⟨_, in_table.mpr ⟨u, p, rfl⟩, rfl, Nat.lt_of_succ_le hd.le, ?_⟩
    change v ≠ p ∧ ((v.val, p.val) ∈ t ∨ (p.val, v.val) ∈ t) at hp
    rcases hp.2 with hm | hm
    · exact ⟨_, hm, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, hm, Or.inr ⟨rfl, rfl⟩⟩
  · intro r hr k _ huv hk
    obtain ⟨u, v, rfl⟩ := in_table.mp hr
    exact ⟨_, Finset.mem_toList.mpr (mem_units.mpr ⟨u, v, huv, k.1, hk, rfl⟩), rfl, rfl, rfl⟩
  · simpa only [Finset.length_toList, units_card, not_lt] using hc

/-! ### A polynomial bound in the actual input length -/

private theorem entries_bound (rs : Entries) (m : ℕ)
    (h : ∀ r ∈ rs, r.1 < m ∧ r.2.1 < m ∧ r.2.2 < m) :
    (bitEncode rs).length ≤ rs.length * (10 * m + 5) := by
  refine (length_bitEncode_list_le (m := 5 * m + 2) ?_).trans (Nat.mul_le_mul_left _ (by omega))
  intro r hr
  obtain ⟨h₁, h₂, h₃⟩ := h r hr
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  have := size_le_self r.1
  have := size_le_self r.2.1
  have := size_le_self r.2.2
  omega

private theorem cubic {n : ℕ} {G : SimpleGraph (Fin n)} (hg : G.Connected) :
    totalPathLength G ≤ n ^ 3 := by
  have h (u : Fin n) : (∑ v ∈ Finset.univ.filter (u < ·), G.dist u v) ≤ n * n := by
    refine (Finset.sum_le_card_nsmul _ _ n fun v _ => (shorter hg u v).le).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right n (by simpa using
      (Finset.card_filter_le Finset.univ (u < ·)))
  refine (Finset.sum_le_card_nsmul _ _ (n * n) fun u _ => h u).trans ?_
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact le_of_eq (by ring)

private theorem certificate_bound {n m : ℕ} {t vs : Edges} (ht : Valid n t) (hv : Valid n vs)
    (hn : n ≤ m + 1) (hl : ((0, 0) :: vs).length = n) (hg : (edgeGraph n t).IsTree) :
    (bitEncode (t, vs, table (edgeGraph n t), (units (edgeGraph n t)).toList)).length ≤
      100 * (m + 1) ^ 4 := by
  let G := edgeGraph n t
  have he : t.length + 1 = n := by
    have h := (SimpleGraph.isTree_iff_connected_and_card.mp hg).2
    rwa [edge_count ht, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have hp {es : Edges} (h : Valid n es) (hle : es.length ≤ n) :
      (bitEncode es).length ≤ (m + 1) * (6 * (m + 1) + 3) := by
    refine (length_bitEncode_list_le (m := 3 * n + 1) ?_).trans
      (Nat.mul_le_mul (hle.trans hn) (by omega))
    intro e he
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := (size_le_self e.1).trans (h.2 e he).1.le
    have := (size_le_self e.2).trans (h.2 e he).2.1.le
    omega
  have ht' := hp ht (by omega)
  have hv' := hp hv (by simp only [List.length_cons] at hl; omega)
  have hlab : (bitEncode (table G)).length ≤ (m + 1) ^ 2 * (10 * (m + 1) + 5) := by
    refine (entries_bound _ n ?_).trans ?_
    · intro r hr
      obtain ⟨u, v, rfl⟩ := in_table.mp hr
      exact ⟨u.isLt, v.isLt, shorter hg.connected u v⟩
    · simp only [table, List.length_map, Finset.length_toList, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, ← sq]
      gcongr
  have hcost : (bitEncode (units G).toList).length ≤ (m + 1) ^ 3 * (10 * (m + 1) + 5) := by
    refine (entries_bound _ n ?_).trans ?_
    · intro r hr
      obtain ⟨u, v, _, k, hk, rfl⟩ := mem_units.mp (Finset.mem_toList.mp hr)
      exact ⟨u.isLt, v.isLt, hk.trans (shorter hg.connected u v)⟩
    · rw [Finset.length_toList, units_card]
      exact Nat.mul_le_mul ((cubic hg.connected).trans (Nat.pow_le_pow_left hn _)) (by omega)
  change (delimit (bitEncode t) ++ (delimit (bitEncode vs) ++
    (delimit (bitEncode (table G)) ++ bitEncode (units G).toList))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)]

private theorem complete {x : List Bool} {i : Input} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : ShortestTotalPathLengthSpanningTreeFeasible i) :
    ∃ c : Cert, Pass i c ∧ (bitEncode c).length ≤ 100 * (x.length + 1) ^ 4 := by
  obtain ⟨n, es, b⟩ := i
  obtain ⟨G, hle, hg, hc⟩ := hf
  obtain ⟨t, ht, hs, rfl⟩ := realize (n := n) (es := es) hw.1 hle
  have hlen := (SimpleGraph.isTree_iff_connected_and_card.mp hg).2
  rw [edge_count ht, Nat.card_eq_fintype_card, Fintype.card_fin] at hlen
  change t.length + 1 = n at hlen
  have hn : n ≤ x.length + 1 := by
    rw [← hlen]
    exact Nat.succ_le_succ ((ht.1.subperm hs).length_le.trans (decoded_middle_list_length_le hx))
  obtain ⟨vs, hv, hl, hz⟩ := star (n := n) (by omega)
  exact ⟨_, exact_pass hw.1 hw.2 ht hs hv hl hz hg hc, certificate_bound ht hv hn hl hg⟩

/-- **SHORTEST TOTAL PATH LENGTH SPANNING TREE belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem shortestTotalPathLengthSpanningTree_mem_NP :
    shortestTotalPathLengthSpanningTreeDec ∈ Cslib.Complexity.NP := by
  classical
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hl := polyDecodable_list hp
  have hr := polyDecodable_list (polyDecodable_prod polyDecodable_nat hp)
  have hi : PolyDecodable Input := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod hl polyDecodable_nat)
  have hc : PolyDecodable Cert := polyDecodable_prod hl
    (polyDecodable_prod hl (polyDecodable_prod hr hr))
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ ShortestTotalPathLengthSpanningTreeFeasible i)
    (check := Pass) hi hc (Polynomial.C 100 * (Polynomial.X + 1) ^ 4) (fun x => ?_)
    pass_check (fun _ _ h => soundness h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Input) x <;> simp [shortestTotalPathLengthSpanningTreeDec, hx]
  · obtain ⟨c, hc, hlen⟩ := complete hx h.1 h.2
    exact ⟨c, hc, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTree
