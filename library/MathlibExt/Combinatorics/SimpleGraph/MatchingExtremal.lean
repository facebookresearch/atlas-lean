/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import MathlibExt.Combinatorics.Matching.EndpointDeletion
import MathlibExt.Combinatorics.Matching.GallaiEdmonds
import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# The extremal number of a matching

Close the graph under pairs with large degree sum. Whenever a new matching uses the added
edge, an unused neighbor or an alternating exchange with one of its other edges restores
a matching of the same size in the original graph. This is Bondy–Chvátal closure. The
high-degree clique and counting argument follows Ning–Wang, §3, pp. 6–7.
-/

namespace SimpleGraph

open Finset Function

/-- **The graph of disjoint edges.** The $k$ components are copies of $K_2$, indexed by
$0,\ldots,k-1$.

Source: S. Bessy et al., *Factorially many maximum matchings close to the Erdős–Gallai bound*,
[§1, p. 1](https://arxiv.org/pdf/2108.00134#page=1), for matchings as disjoint edges. -/
@[expose] public def disjointEdgeGraph (k : ℕ) : SimpleGraph (Fin k × Bool) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

public instance instDecidableAdjDisjointEdgeGraph (k : ℕ) :
    DecidableRel (disjointEdgeGraph k).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _))

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

private lemma pack_iff : disjointEdgeGraph k ⊑ G ↔ ∃ f : (Fin k × Bool) ↪ V,
    ∀ i, G.Adj (f (i, false)) (f (i, true)) := by
  constructor
  · rintro ⟨f⟩; exact ⟨f.toEmbedding, fun i => f.toHom.map_adj ⟨rfl, Bool.false_ne_true⟩⟩
  · rintro ⟨f, adj⟩; refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨eq, ne⟩; change i = j at eq; subst j
    cases a <;> cases b <;> first | exact adj i | exact (adj i).symm | exact (ne rfl).elim

open MathlibExt.Combinatorics.Matching in
/-- **Detecting a matching by a copy.** A finite simple graph has matching number at least
$k$ exactly when it contains a not-necessarily-induced copy of $k$ disjoint edges.

Source: S. Bessy et al., *Factorially many maximum matchings close to the Erdős–Gallai bound*,
[§1, p. 1](https://arxiv.org/pdf/2108.00134#page=1), for the definition of matching number. -/
public theorem disjointEdgeGraph_isContained_iff [Finite V] :
    disjointEdgeGraph k ⊑ G ↔ k ≤ matchingNum G := by
  classical
  constructor
  · rintro ⟨f⟩
    have top : (⊤ : (disjointEdgeGraph k).Subgraph).IsMatching := by
      rintro ⟨i, d⟩ _; use (i, !d)
      constructor
      · exact ⟨rfl, by change d ≠ !d; cases d <;> decide⟩
      · rintro ⟨j, e⟩ ⟨h, ne⟩; change i = j at h; subst j
        cases d <;> cases e <;> first | rfl | exact (ne rfl).elim
    have hm := top.map f.toHom f.injective
    have size := GallaiEdmonds.matching_verts_ncard_eq G hm
    rw [Subgraph.map_verts, Set.ncard_image_of_injective _ f.injective, Subgraph.verts_top,
      Set.ncard_univ, Nat.card_prod, Nat.card_fin] at size
    have two : Nat.card Bool = 2 := by simp
    rw [two] at size; have := ncard_le_matchingNum hm; omega
  · intro bound
    obtain ⟨M, hM⟩ := exists_maximum_matching G
    let := Fintype.ofFinite M.edgeSet
    obtain ⟨e⟩ : Nonempty (Fin k ↪ M.edgeSet) := Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        hM.ncard_eq_matchingNum]; exact bound)
    let ends (i : Fin k) := (e i).val.out
    have identify (i) : s((ends i).1, (ends i).2) = (e i).val := Sym2.mk_fst_out_snd_out _
    have adj (i) : M.Adj (ends i).1 (ends i).2 := by
      change s((ends i).1, (ends i).2) ∈ M.edgeSet; rw [identify]; exact (e i).prop
    let f (z : Fin k × Bool) := if z.2 then (ends z.1).2 else (ends z.1).1
    have inV (i d) : f (i, d) ∈ M.verts := by
      cases d
      · exact M.edge_vert (adj i)
      · exact M.edge_vert (adj i).symm
    have tag (i d) : hM.1.toEdge ⟨f (i, d), inV i d⟩ = e i := by
      cases d
      · exact (hM.1.toEdge_eq_of_adj (adj i)).trans (Subtype.ext (identify i))
      · exact (hM.1.toEdge_eq_toEdge_of_adj (adj i).symm).trans
          ((hM.1.toEdge_eq_of_adj (adj i)).trans (Subtype.ext (identify i)))
    apply pack_iff.mpr; refine ⟨⟨f, ?_⟩, fun i => M.adj_sub (adj i)⟩
    rintro ⟨i, d⟩ ⟨j, b⟩ eq
    have ij := e.injective ((tag i d).symm.trans
      ((congrArg hM.1.toEdge (Subtype.ext eq)).trans (tag j b)))
    subst j; cases d <;> cases b <;>
      first | rfl | exact ((adj i).ne eq).elim | exact ((adj i).ne eq.symm).elim

private abbrev PairIndex (s : ℕ) := Fin (s + 1) × Bool
private abbrev mate (z : PairIndex k) : PairIndex k := (z.1, !z.2)

-- One pair (a,b) is missing and every other indexed pair is present. Move an unused vertex
-- into this pair, or swap endpoints with a second pair to obtain two present edges.
private lemma repair [Fintype V] [DecidableRel G.Adj]
    (f : PairIndex k ↪ V) (i : Fin (k + 1)) (no : ¬G.Adj (f (i, false)) (f (i, true)))
    (good : ∀ j, j ≠ i → G.Adj (f (j, false)) (f (j, true)))
    (many : 2 * k < G.degree (f (i, false)) + G.degree (f (i, true))) :
    disjointEdgeGraph (k + 1) ⊑ G := by
  classical
  let a := f (i, false); let b := f (i, true)
  let U := univ.map f
  have outside (d : Bool) (w : V) (out : w ∉ U) (hit : G.Adj (f (i, d)) w) :
      disjointEdgeGraph (k + 1) ⊑ G := by
    let e := Equiv.swap (f (i, !d)) w
    apply pack_iff.mpr; refine ⟨f.trans e.toEmbedding, fun j => ?_⟩
    have notw (z) : f z ≠ w := fun eq => out (eq ▸ mem_map_of_mem f (mem_univ z))
    change G.Adj (e (f (j, false))) (e (f (j, true)))
    by_cases eq : j = i
    · subst j; cases d
      · simpa [e, Equiv.swap_apply_of_ne_of_ne, f.injective.eq_iff, notw] using hit
      · simpa [e, Equiv.swap_apply_of_ne_of_ne, f.injective.eq_iff, notw] using hit.symm
    · have keep (q : Bool) : e (f (j, q)) = f (j, q) := Equiv.swap_apply_of_ne_of_ne
        (f.injective.ne (by simp [eq])) (notw _)
      rw [keep, keep]; exact good _ eq
  by_cases ext : ∃ d w, w ∉ U ∧ G.Adj (f (i, d)) w
  · obtain ⟨d, w, out, hit⟩ := ext; exact outside d w out hit
  have sub (d : Bool) : G.neighborFinset (f (i, d)) ⊆ U := by
    intro w hw; by_contra out; exact ext ⟨d, w, out, (G.mem_neighborFinset ..).mp hw⟩
  let A := univ.filter fun z : PairIndex k => G.Adj a (f z)
  let B := univ.filter fun z : PairIndex k => G.Adj b (f (mate z))
  have count (v : V) (h : G.neighborFinset v ⊆ U) :
      (univ.filter (fun z => G.Adj v (f z))).card = G.degree v := by
    have eq : (univ.filter (fun z => G.Adj v (f z))).map f = G.neighborFinset v := by
      ext w; constructor
      · intro hw; obtain ⟨z, hz, rfl⟩ := mem_map.mp hw
        exact (G.mem_neighborFinset ..).mpr (mem_filter.mp hz).2
      · intro hw; obtain ⟨z, _, rfl⟩ := mem_map.mp (h hw)
        exact mem_map.mpr ⟨z, by simpa using hw, rfl⟩
    simpa using congrArg card eq
  let e : PairIndex k ≃ PairIndex k :=
    ⟨mate, mate, fun ⟨_, d⟩ => by simp [mate], fun ⟨_, d⟩ => by simp [mate]⟩
  have ca : A.card = G.degree a := count a (sub false)
  have cb : B.card = G.degree b :=
    (card_equiv e (fun z => by simp [e, B])).trans (count b (sub true))
  let rest := (univ.erase i) ×ˢ (univ : Finset Bool)
  have sr {d : Bool} {v} (hit : G.Adj (f (i, d)) (f (i, v))) : False := by
    cases d <;> cases v <;> first | exact no hit | exact no hit.symm | exact hit.ne rfl
  have sa : A ⊆ rest := fun z hz => mem_product.mpr ⟨mem_erase.mpr ⟨fun eq => by
    rcases z with ⟨j, d⟩; change j = i at eq; subst j
    exact sr (mem_filter.mp hz).2, mem_univ _⟩, mem_univ _⟩
  have sb : B ⊆ rest := fun z hz => mem_product.mpr ⟨mem_erase.mpr ⟨fun eq => by
    rcases z with ⟨j, d⟩; change j = i at eq; subst j
    exact sr (mem_filter.mp hz).2, mem_univ _⟩, mem_univ _⟩
  have size : rest.card = 2 * k := by simp [rest, card_erase_of_mem, Nat.mul_comm]
  obtain ⟨⟨j, d⟩, hz⟩ := inter_nonempty_of_card_lt_card_add_card sa sb
    (by rw [size, ca, cb]; exact many)
  have ji := (mem_erase.mp (mem_product.mp (sa (mem_inter.mp hz).1)).1).1
  have hit₁ := (mem_filter.mp (mem_inter.mp hz).1).2
  have hit₂ := (mem_filter.mp (mem_inter.mp hz).2).2
  let swap := Equiv.swap b (f (j, d))
  refine pack_iff.mpr ⟨f.trans swap.toEmbedding, fun l => ?_⟩
  change G.Adj (swap (f (l, false))) (swap (f (l, true)))
  have kept {l q} (h₁ : (l, q) ≠ (i, true)) (h₂ : (l, q) ≠ (j, d)) : swap (f (l, q)) = f (l, q) :=
    Equiv.swap_apply_of_ne_of_ne (f.injective.ne h₁) (f.injective.ne h₂)
  by_cases li : l = i
  · subst l; rw [kept (by simp) (by simp [Ne.symm ji])]; change G.Adj a (Equiv.swap b _ b)
    rw [Equiv.swap_apply_left]; exact hit₁
  by_cases lj : l = j
  · subst l; cases d
    · rw [kept (by simp [ji]) (by simp : (j, true) ≠ (j, false))]; change G.Adj (Equiv.swap b _ _) _
      rw [Equiv.swap_apply_right]; exact hit₂
    · rw [kept (by simp [ji]) (by simp : (j, false) ≠ (j, true))]; change G.Adj _ (Equiv.swap b _ _)
      rw [Equiv.swap_apply_right]; exact hit₂.symm
  rw [kept (by simp [li]) (by simp [lj]), kept (by simp [li]) (by simp [lj])]; exact good l li

/-- **Degree-sum closure for a forbidden matching.** Adding a missing edge whose endpoint
degrees sum to at least $2k+1$ cannot create the first matching of size $k+1$.

Source: Bondy–Chvátal’s degree-sum closure, as stated in B. Ning and J. Wang,
*The formula for Turán number of spanning linear forests*,
[§3, Lemma 3.1, p. 6](https://arxiv.org/pdf/1812.01047#page=6). -/
public theorem free_matching_sup_edge_iff [Fintype V] [DecidableRel G.Adj] {a b : V}
    (many : 2 * k < G.degree a + G.degree b) :
    (disjointEdgeGraph (k + 1)).Free (G ⊔ edge a b) ↔ (disjointEdgeGraph (k + 1)).Free G := by
  classical
  refine ⟨fun h pack => h (pack.trans (IsContained.of_le le_sup_left)), fun h pack => ?_⟩
  obtain ⟨f, hf⟩ := pack_iff.mp pack
  by_cases good : ∀ i, G.Adj (f (i, false)) (f (i, true))
  · exact h (pack_iff.mpr ⟨f, good⟩)
  push Not at good; obtain ⟨i, no⟩ := good
  have bad {j} (hn : ¬G.Adj (f (j, false)) (f (j, true))) :=
    ((edge_adj ..).mp ((hf j).resolve_left hn)).1
  have pair := bad no
  have ok (j) (ji : j ≠ i) : G.Adj (f (j, false)) (f (j, true)) := by
    by_contra hn
    have aux (d e : Bool) (eq : f (j, d) = f (i, e)) := ji (congrArg Prod.fst (f.injective eq))
    rcases pair with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases bad hn with ⟨r, t⟩ | ⟨r, t⟩ <;>
      first | exact aux _ _ (r.trans p.symm) | exact aux _ _ (r.trans q.symm)
  apply h; apply repair f i no ok
  rcases pair with ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p, q] <;> omega

private abbrev coreGraph (C : Finset V) := (⊤ : SimpleGraph C).map (Embedding.subtype _)

private lemma core_adj {C : Finset V} {x y : V} :
    (coreGraph C).Adj x y ↔ x ∈ C ∧ y ∈ C ∧ x ≠ y := by
  rw [map_adj]; constructor
  · rintro ⟨u, v, adj, rfl, rfl⟩; exact ⟨u.prop, v.prop, Subtype.val_injective.ne adj.ne⟩
  · rintro ⟨hx, hy, ne⟩
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, (top_adj ..).mpr (fun eq => ne (congrArg Subtype.val eq)), rfl, rfl⟩

open Classical in
private lemma core_count (C : Finset V) [Fintype (coreGraph C).edgeSet] :
    (coreGraph C).edgeFinset.card = C.card.choose 2 := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset, edgeSet_map,
    Set.ncard_image_of_injective _ (Embedding.sym2Map _).injective,
    ← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_coe]

private lemma count_outside [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (C : Finset V) {d : ℕ}
    (h : ∀ x ∉ C, G.degree x ≤ d) : G.edgeFinset.card ≤ C.card.choose 2 + Cᶜ.card * d := by
  classical
  have sub : G.edgeFinset ⊆ (coreGraph C).edgeFinset ∪
      Cᶜ.biUnion (fun x => G.incidenceFinset x) := by
    intro e he; induction e using Sym2.ind with | _ x y => ?_
    have adj := G.mem_edgeFinset.mp he
    by_cases hx : x ∈ C
    · by_cases hy : y ∈ C
      · exact mem_union_left _ ((coreGraph C).mem_edgeFinset.mpr (core_adj.mpr ⟨hx, hy, adj.ne⟩))
      · exact mem_union_right _ (mem_biUnion.mpr ⟨y, mem_compl.mpr hy,
          G.mem_incidenceFinset.mpr ⟨adj, by simp⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x, mem_compl.mpr hx,
        G.mem_incidenceFinset.mpr ⟨adj, by simp⟩⟩)
  have out := card_biUnion_le_card_mul Cᶜ (fun x => G.incidenceFinset x) d
    (fun x hx => (G.card_incidenceFinset_eq_degree x).trans_le (h x (mem_compl.mp hx)))
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add (le_of_eq (core_count C)) out

private lemma clique_small (C : Finset V) (cl : G.IsClique C)
    (free : (disjointEdgeGraph (k + 1)).Free G) :
    C.card ≤ 2 * k + 1 := by
  classical
  by_contra! large
  obtain ⟨f⟩ : Nonempty (PairIndex k ↪ C) :=
    Function.Embedding.nonempty_of_card_le (by simp [PairIndex]; omega)
  apply free; apply pack_iff.mpr; refine ⟨f.trans (Embedding.subtype _), fun i => ?_⟩
  exact cl (f (i, false)).prop (f (i, true)).prop
    (Subtype.val_injective.ne (f.injective.ne (by simp)))

private lemma twice_choose (x : ℕ) : 2 * x.choose 2 + x = x * x := by
  have h := Nat.choose_succ_right_eq x 1; simp only [Nat.choose_one_right] at h
  cases x with | zero => decide | succ n => simp only [Nat.add_one_sub_one] at h; nlinarith

private lemma envelope {n k c t m : ℕ} (order : 2 * k + 1 ≤ n) (lo : k < c)
    (high : c + t = 2 * k + 1)
    (bound : m ≤ c.choose 2 + (n - c) * t) :
    m ≤ max ((2 * k + 1).choose 2) (k.choose 2 + k * (n - k)) := by
  have nc : n - c + c = n := by omega
  have nk : n - k + k = n := by omega
  have a := twice_choose c; have b := twice_choose (2 * k + 1); have e := twice_choose k
  -- Twice the bound differs from the clique branch by t(2n+3t-8k-3).
  -- If this is positive, increasing t to k bounds it by the split-graph branch.
  by_cases sign : 2 * n + 3 * t ≤ 8 * k + 3
  · apply le_max_of_le_left
    nlinarith [Nat.mul_le_mul_right t sign, congrArg (· * t) nc, congrArg (fun x => x * x) high,
      congrArg (· * t) high]
  · apply le_max_of_le_right
    have tk : t ≤ k := by omega
    have p : (2 * n + 3 * t - (8 * k + 3)) + (8 * k + 3) = 2 * n + 3 * t := by omega
    have gap := Nat.mul_le_mul_right (2 * n + 3 * t - (8 * k + 3)) tk
    nlinarith [congrArg (· * t) p, congrArg (· * k) p, Nat.mul_le_mul_right k tk,
      congrArg (· * t) nc, congrArg (fun x => x * x) high, congrArg (· * t) high,
      congrArg (· * k) nk]

private lemma closed_bound [Fintype V] [DecidableRel G.Adj] (n : ℕ) (order : Fintype.card V = n)
    (enough : 2 * k + 1 ≤ n) (free : (disjointEdgeGraph (k + 1)).Free G)
    (closed : ∀ x y, x ≠ y → ¬G.Adj x y → G.degree x + G.degree y ≤ 2 * k) :
    G.edgeFinset.card ≤ max ((2 * k + 1).choose 2) (k.choose 2 + k * (n - k)) := by
  classical
  -- All vertices of degree above k lie in one clique by closure. Extend it maximally.
  let D := univ.filter fun x => k < G.degree x
  have cd : G.IsClique D := by
    intro x hx y hy ne; by_contra no
    have := closed x y ne no; have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega
  let family := univ.filter fun S : Finset V => D ⊆ S ∧ G.IsClique S
  obtain ⟨C, hC, maxC⟩ := exists_max_image family card
    ⟨D, mem_filter.mpr ⟨mem_univ _, Subset.rfl, cd⟩⟩
  obtain ⟨inc, cl⟩ := (mem_filter.mp hC).2
  have low (x) (hx : x ∉ C) : G.degree x ≤ k := by
    by_contra! high; exact hx (inc (mem_filter.mpr ⟨mem_univ _, high⟩))
  have comp : Cᶜ.card + C.card = n := by rw [Nat.add_comm, card_add_card_compl, order]
  by_cases tiny : C.card ≤ k
  · have h₁ := C.sum_le_card_nsmul (fun v => G.degree v) (n - 1)
      (fun x _ => by exact Nat.le_sub_one_of_lt ((G.degree_lt_card_verts x).trans_eq order))
    have h₂ := Cᶜ.sum_le_card_nsmul (fun v => G.degree v) k (fun x hx => low _ (mem_compl.mp hx))
    have sum := G.sum_degrees_eq_twice_card_edges
    rw [← C.sum_add_sum_compl] at sum
    simp only [nsmul_eq_mul] at h₁ h₂
    apply le_max_of_le_right
    have p : n - 1 + 1 = n := by omega
    have q : n - k + k = n := by omega
    have r : k + (n - 1 - k) = n - 1 := by omega
    nlinarith [twice_choose k, Nat.mul_le_mul_right (n - 1 - k) tiny, congrArg (· * C.card) r,
      congrArg (· * k) r, congrArg (· * k) comp, congrArg (· * k) q, congrArg (· * k) p]
  · -- Outside vertices miss a clique neighbor and therefore have degree at most 2k+1-|C|.
    have cap := clique_small C cl free
    let t := 2 * k + 1 - C.card
    have ht : C.card + t = 2 * k + 1 := by dsimp [t]; omega
    apply envelope enough (by omega : k < C.card) ht
    rw [show n - C.card = Cᶜ.card by omega]; apply count_outside
    intro x hx
    obtain ⟨y, hy, no⟩ : ∃ y ∈ C, ¬G.Adj x y := by
      by_contra! all
      have ok : G.IsClique ((insert x C : Finset V) : Set V) := by
        rw [coe_insert, isClique_insert]; exact ⟨cl, fun z hz _ => all z hz⟩
      have mem : insert x C ∈ family :=
        mem_filter.mpr ⟨mem_univ _, inc.trans (subset_insert ..), ok⟩
      have h := maxC _ mem; rw [card_insert_of_notMem hx] at h; omega
    have deg : C.card - 1 ≤ G.degree y := by
      have sub : C.erase y ⊆ G.neighborFinset y := fun z hz => (G.mem_neighborFinset ..).mpr
        (cl hy (mem_erase.mp hz).2 (mem_erase.mp hz).1.symm)
      simpa [card_erase_of_mem hy] using card_le_card sub
    have := closed x y (Ne.symm (ne_of_mem_of_not_mem hy hx)) no
    have := card_pos.mpr ⟨y, hy⟩; omega

private lemma core_free (C : Finset V) (size : C.card ≤ 2 * k + 1) :
    (disjointEdgeGraph (k + 1)).Free (coreGraph C) := by
  rintro pack; obtain ⟨f, hf⟩ := pack_iff.mp pack
  have inside (z : PairIndex k) : f z ∈ C := by
    obtain ⟨j, d⟩ := z; cases d
    · exact (core_adj.mp (hf j)).1
    · exact (core_adj.mp (hf j)).2.1
  let emb : PairIndex k ↪ C := ⟨fun z => ⟨f z, inside z⟩,
    fun _ _ h => f.injective (congrArg Subtype.val h)⟩
  have bound := Fintype.card_le_of_embedding emb; simp [PairIndex] at bound; omega

private lemma split_free [Fintype V] [DecidableEq V] (C : Finset V) (size : C.card ≤ k) :
    (disjointEdgeGraph (k + 1)).Free (coreGraph Cᶜ)ᶜ := by
  classical
  rintro pack; obtain ⟨f, hf⟩ := pack_iff.mp pack
  have hit (i) : ∃ d : Bool, f (i, d) ∈ C := by
    by_contra! miss
    obtain ⟨ne, no⟩ := (compl_adj ..).mp (hf i)
    exact no (core_adj.mpr ⟨mem_compl.mpr (miss false), mem_compl.mpr (miss true), ne⟩)
  choose d hd using hit
  let emb : Fin (k + 1) ↪ C := ⟨fun i => ⟨f (i, d i), hd i⟩,
    fun _ _ eq => congrArg Prod.fst (f.injective (congrArg Subtype.val eq))⟩
  have bound := Fintype.card_le_of_embedding emb; simp at bound; omega

open Classical in
private lemma split_count [Fintype V] [DecidableEq V] (C : Finset V)
    [Fintype (coreGraph Cᶜ)ᶜ.edgeSet] :
    (coreGraph Cᶜ)ᶜ.edgeFinset.card = C.card.choose 2 + C.card * Cᶜ.card := by
  let H := coreGraph Cᶜ
  have h : H.edgeFinset.card + Hᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
    rw [← Finset.card_union_of_disjoint (SimpleGraph.disjoint_edgeFinset.mpr disjoint_compl_right),
      ← SimpleGraph.edgeFinset_sup, ← Set.ncard_coe_finset, coe_edgeFinset, sup_compl_eq_top,
      ← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
  rw [show H.edgeFinset.card = Cᶜ.card.choose 2 by exact core_count _] at h
  have eq := C.card_add_card_compl
  change Hᶜ.edgeFinset.card = _
  nlinarith [twice_choose C.card, twice_choose Cᶜ.card, twice_choose (Fintype.card V),
    congrArg (fun x => x * x) eq]

/-- **Erdős–Gallai extremal theorem for matchings.** On $n\ge 2k+1$ vertices the maximum
number of edges avoiding $k+1$ disjoint edges is the larger of $\binom{2k+1}{2}$ and
$\binom{k}{2}+k(n-k)$.

Sources:
- S. Bessy, J. Pardey, L. Picasarri-Arrieta and D. Rautenbach, *Factorially many maximum
  matchings close to the Erdős–Gallai bound*, [§1, (1), p. 1](https://arxiv.org/pdf/2108.00134#page=1),
  for the sharp bound of Erdős and Gallai.
- B. Ning and J. Wang, *The formula for Turán number of spanning linear forests*,
  [Theorem 1.1, p. 2](https://arxiv.org/pdf/1812.01047#page=2), for matching number at most $k$. -/
public theorem extremalNumber_disjointEdgeGraph {n k : ℕ} (enough : 2 * k + 1 ≤ n) :
    extremalNumber n (disjointEdgeGraph (k + 1)) =
      max ((2 * k + 1).choose 2) (k.choose 2 + k * (n - k)) := by
  classical
  let P := disjointEdgeGraph (k + 1)
  have witness : ∃ J : SimpleGraph (Fin n), P.Free J := ⟨coreGraph ∅, core_free _ (by simp)⟩
  obtain ⟨G, inst, hG⟩ := (exists_isExtremal_iff_exists P.Free).mpr witness
  have closed (x y) (ne : x ≠ y) (no : ¬G.Adj x y) : G.degree x + G.degree y ≤ 2 * k := by
    by_contra! many
    have free := (free_matching_sup_edge_iff many).mpr hG.prop
    have eq := (hG.le_iff_eq free).mp le_sup_left
    exact no (eq ▸ (show (G ⊔ edge x y).Adj x y from
      Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, ne⟩)))
  refine le_antisymm ?_ ?_
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]; intro J _ free
    rw [Fintype.card_fin]
    exact (hG.2 free).trans (closed_bound n (Fintype.card_fin n) enough hG.prop closed)
  · have lower (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] (free : P.Free J) :
        J.edgeFinset.card ≤ extremalNumber n P := by
      simpa using card_edgeFinset_le_extremalNumber free
    obtain ⟨C, _, size⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
      (n := 2 * k + 1) (by rw [card_univ, Fintype.card_fin]; exact enough)
    obtain ⟨D, _, ds⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k)
      (by simp; omega)
    apply max_le
    · have z := lower _ (core_free C size.le)
      exact ((core_count C).trans (congrArg (·.choose 2) size)).symm.trans_le z
    · have z := lower _ (split_free D ds.le)
      rw [split_count D, card_compl, Fintype.card_fin, ds] at z; exact z

/-- **A matching too large for the vertex set forbids nothing.** For $n<2k+2$ the
extremal number of $k+1$ disjoint edges on $n$ vertices is $\binom{n}{2}$.

Source: S. Bessy et al., *Factorially many maximum matchings close to the Erdős–Gallai bound*,
[§1, p. 1](https://arxiv.org/pdf/2108.00134#page=1), for matchings as disjoint edges.
The small-order case of the forbidden-subgraph formula is proved here. -/
public theorem extremalNumber_disjointEdgeGraph_of_small {n k : ℕ} (small : n ≤ 2 * k + 1) :
    extremalNumber n (disjointEdgeGraph (k + 1)) = n.choose 2 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]; intro J _ _
    exact J.card_edgeFinset_le_card_choose_two
  · have free : (disjointEdgeGraph (k + 1)).Free (⊤ : SimpleGraph (Fin n)) := by
      rintro ⟨f⟩; have := Fintype.card_le_of_embedding f.toEmbedding; simp at this; omega
    simpa only [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] using
      card_edgeFinset_le_extremalNumber free

open MathlibExt.Combinatorics.Matching in
/-- **Edge bound in terms of matching number.** If a finite simple graph has matching
number at most $k$ and at least $2k+1$ vertices, its edge count is bounded by the larger
of the clique and split-graph counts.

Source: S. Bessy et al., *Factorially many maximum matchings close to the Erdős–Gallai bound*,
[§1, (1), p. 1](https://arxiv.org/pdf/2108.00134#page=1), for the sharp edge bound. -/
public theorem card_edgeFinset_le_of_matchingNum_le [Fintype V] [DecidableRel G.Adj]
    (bound : matchingNum G ≤ k) (order : 2 * k + 1 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ max ((2 * k + 1).choose 2) (k.choose 2 + k * (Fintype.card V - k)) := by
  rw [← extremalNumber_disjointEdgeGraph order]
  apply card_edgeFinset_le_extremalNumber
  exact fun pack => (Nat.not_succ_le_self k)
    ((disjointEdgeGraph_isContained_iff.mp pack).trans bound)

end SimpleGraph
