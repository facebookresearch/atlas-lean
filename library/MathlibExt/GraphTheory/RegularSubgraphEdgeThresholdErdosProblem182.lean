/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Hall.Basic
import MathlibExt.Combinatorics.Additive.CombinatorialNullstellensatz
import MathlibExt.Combinatorics.SimpleGraph.EdgeColoring
import MathlibExt.Combinatorics.SimpleGraph.MinDegreePathsCycles

/-!
# Graphs without `k`-regular subgraphs (Erdős Problem 182)

Erdős and Sauer asked whether, for each `k ≥ 3`, every graph on `n` vertices with no `k`-regular
subgraph has at most `n^{1 + o(1)}` edges. The answer is yes.

A `k`-regular subgraph is a subgraph with at least one vertex in which every vertex has exactly `k`
neighbours; without nonemptiness the empty subgraph would qualify. `≪ n^{1 + o(1)}` is stated as:
for every `ε > 0` and all large `n`, at least `n^{1 + ε}` edges force a `k`-regular subgraph. The
exact order `n log log n` (Janzer and Sudakov, matching Pyber, Rödl and Szemerédi) is not
formalized.

Source: T. F. Bloom, Erdős Problems, Problem #182, https://www.erdosproblems.com/182 (status
PROVED). UnsolvedMath record UM-30006753 (`EP-182`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.GraphTheory.RegularSubgraphEdgeThresholdErdosProblem182Wanted

open Filter

@[expose] public section

/-- `G` has a nonempty `k`-regular subgraph: a subgraph with at least one vertex in which every
vertex has exactly `k` neighbours. -/
def HasRegularSubgraph {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ H : G.Subgraph, H.verts.Nonempty ∧ ∀ v ∈ H.verts, (H.neighborSet v).ncard = k

/-- Erdős Problem 182: for every `k ≥ 3`, an `n`-vertex graph with no `k`-regular subgraph has at
most `n^{1 + o(1)}` edges: for every `ε > 0` and all large `n`, every graph on `n` vertices with at
least `n^{1 + ε}` edges has a `k`-regular subgraph. -/
def regularSubgraphThresholdAlmostLinear : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (n : ℝ) ^ (1 + ε) ≤ G.edgeSet.ncard → HasRegularSubgraph G k

end

section

open Finset

variable {V : Type*} [DecidableEq V] {E F M : Finset (Sym2 V)} {X Y : Finset V} {k p : ℕ}

-- The number of edges in `F` at the vertex `v`.
private def deg (F : Finset (Sym2 V)) (v : V) : ℕ := #{e ∈ F | v ∈ e}

private lemma deg_union (h : Disjoint F M) (v : V) : deg (F ∪ M) v = deg F v + deg M v := by
  rw [deg, filter_union, card_union_of_disjoint (disjoint_filter_filter h)]
  rfl

private lemma deg_sdiff_add (h : F ⊆ E) (v : V) : deg (E \ F) v + deg F v = deg E v := by
  rw [← deg_union sdiff_disjoint, sdiff_union_of_subset h]

-- A minimal nonempty set `X' ⊆ X` with no more neighbours than elements is covered by a matching
-- `M ⊆ E` onto its set `Y'` of neighbours.
private lemma exists_matching (hXY : Disjoint X Y) (hX : X.Nonempty) (hc : #Y ≤ #X)
    (hE : ∀ x ∈ X, ∀ y, s(x, y) ∈ E → y ∈ Y) (hd : ∀ x ∈ X, 0 < deg E x) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, ∃ M ⊆ E, X'.Nonempty ∧ #Y' ≤ #X' ∧
      (∀ x ∈ X', ∀ y, s(x, y) ∈ E → y ∈ Y') ∧ (∀ e ∈ M, ∃ x ∈ X', ∃ y ∈ Y', e = s(x, y)) ∧
      (∀ v, deg M v ≤ 1) ∧ #X' ≤ #M := by
  let N (x : V) : Finset V := {y ∈ Y | s(x, y) ∈ E}
  have hN (S : Finset V) : S.biUnion N ⊆ Y := biUnion_subset.mpr fun _ _ => filter_subset ..
  obtain ⟨X', hX', hmin⟩ := exists_minimal_le_of_wellFoundedLT
    (fun S : Finset V => S.Nonempty ∧ #(S.biUnion N) ≤ #S) X ⟨hX, (card_le_card (hN X)).trans hc⟩
  obtain ⟨f, hf, hfN⟩ := (all_card_le_biUnion_card_iff_exists_injective fun x : X' => N x).mp (by
    intro s
    by_contra! hs
    -- Removing a vertex from a set violating Hall's condition contradicts minimality.
    obtain ⟨x, hx⟩ := card_pos.mp (Nat.zero_lt_of_lt hs)
    obtain ⟨e, he⟩ := card_pos.mp (hd x (hX' x.2))
    obtain ⟨he, y, rfl⟩ := mem_filter.mp he
    have hy : 0 < #(s.biUnion fun x : X' => N x) :=
      card_pos.mpr ⟨y, mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hE x (hX' x.2) y he, he⟩⟩⟩
    let S := (s.erase x).map (Function.Embedding.subtype _)
    have hSc : #S + 1 = #s := by rw [card_map, card_erase_add_one hx]
    have hS : S.biUnion N ⊆ s.biUnion fun x : X' => N x := by
      intro z hz
      obtain ⟨a, ha, hz⟩ := mem_biUnion.mp hz
      obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
      exact mem_biUnion.mpr ⟨b, mem_of_mem_erase hb, hz⟩
    have hP : S.Nonempty ∧ #(S.biUnion N) ≤ #S :=
      ⟨card_pos.mp (by omega), by have := card_le_card hS; omega⟩
    have h := hmin.le_of_le hP (map_subtype_subset _) x.2
    simp [S] at h)
  have hfE (x : X') : f x ∈ Y ∧ s(x.1, f x) ∈ E := mem_filter.mp (hfN x)
  have hne (a b : X') : a.1 ≠ f b := fun h => disjoint_left.mp hXY (hX' a.2) (h ▸ (hfE b).1)
  have hinj (v : V) (a b : X') (ha : v ∈ s(a.1, f a)) (hb : v ∈ s(b.1, f b)) : a = b := by
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with h | h
    · exact Subtype.ext h
    · exact absurd h (hne a b)
    · exact absurd h.symm (hne b a)
    · exact hf h
  refine ⟨X', hX', X'.biUnion N, hN X', univ.image fun x : X' => s(x.1, f x),
    image_subset_iff.mpr fun x _ => (hfE x).2, hmin.prop.1, hmin.prop.2, fun x hx y he => ?_,
    fun e he => ?_, fun v => card_le_one.mpr ?_, ?_⟩
  · exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hE x (hX' hx) y he, he⟩⟩
  · obtain ⟨x, -, rfl⟩ := mem_image.mp he
    exact ⟨x, x.2, f x, mem_biUnion.mpr ⟨x, x.2, hfN x⟩, rfl⟩
  · simp only [mem_filter, mem_image, mem_univ, true_and]
    rintro _ ⟨⟨a, rfl⟩, ha⟩ _ ⟨⟨b, rfl⟩, hb⟩
    rw [hinj v a b ha hb]
  · rw [card_image_of_injective _ fun a b h =>
      hinj a.1 a b (Sym2.mem_mk_left _ _) (by simp [← h]), card_univ, Fintype.card_coe]

-- `L` rounds of `exists_matching`, each in what the previous rounds left of `E`: their union `F`
-- has at least `L` edges for each vertex of the last set `X'`.
private lemma exists_layers (hXY : Disjoint X Y) (hX : X.Nonempty) (hc : #Y ≤ #X)
    (hE : ∀ x ∈ X, ∀ y, s(x, y) ∈ E → y ∈ Y) (L : ℕ) (hd : ∀ x ∈ X, L ≤ deg E x) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, ∃ F ⊆ E, X'.Nonempty ∧ #Y' ≤ #X' ∧
      (∀ x ∈ X', ∀ y, s(x, y) ∈ E \ F → y ∈ Y') ∧ (∀ e ∈ F, ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y)) ∧
      (∀ v, deg F v ≤ L) ∧ #X' * L ≤ #F := by
  induction L with
  | zero =>
    exact ⟨X, subset_rfl, Y, subset_rfl, ∅, empty_subset _, hX, hc,
      fun x hx y he => hE x hx y (sdiff_subset he), by simp, by simp [deg], by simp⟩
  | succ L ih =>
    obtain ⟨X₁, hX₁, Y₁, hY₁, F, hF, hne, hc₁, hE₁, hFXY, hdeg, hcard⟩ :=
      ih fun x hx => (Nat.le_succ L).trans (hd x hx)
    obtain ⟨X₂, hX₂, Y₂, hY₂, M, hM, hne₂, hc₂, hE₂, hMXY, hdeg₂, hcard₂⟩ :=
      exists_matching (hXY.mono hX₁ hY₁) hne hc₁ hE₁ fun x hx => by
        have := deg_sdiff_add hF x
        have := hd x (hX₁ hx)
        have := hdeg x
        omega
    have hdis : Disjoint F M := disjoint_sdiff.mono_right hM
    refine ⟨X₂, hX₂.trans hX₁, Y₂, hY₂.trans hY₁, F ∪ M, union_subset hF (hM.trans sdiff_subset),
      hne₂, hc₂, fun x hx y he => hE₂ x hx y (sdiff_subset_sdiff subset_rfl subset_union_left he),
      fun e he => ?_, fun v => ?_, ?_⟩
    · rcases mem_union.mp he with he | he
      · exact hFXY e he
      · obtain ⟨x, hx, y, hy, rfl⟩ := hMXY e he
        exact ⟨x, hX₁ (hX₂ hx), y, hY₁ (hY₂ hy), rfl⟩
    · rw [deg_union hdis]
      exact add_le_add (hdeg v) (hdeg₂ v)
    · rw [card_union_of_disjoint hdis, mul_add_one]
      exact add_le_add ((Nat.mul_le_mul_right L (card_le_card hX₂)).trans hcard) hcard₂

-- Chevalley–Warning for the polynomials `∑ X e ^ (p - 1)` over the edges `e` at `v`, one for each
-- vertex `v ∈ S`.
private lemma exists_dvd_deg (hp : p.Prime) (S : Finset V) (h : #S * (p - 1) < #F) :
    ∃ T ⊆ F, T.Nonempty ∧ ∀ v ∈ S, p ∣ deg T v := by
  have := Fact.mk hp
  have hp1 : p - 1 ≠ 0 := (Nat.sub_pos_of_lt hp.one_lt).ne'
  let f (v : V) : MvPolynomial F (ZMod p) := ∑ e : F with v ∈ e.1, .X e ^ (p - 1)
  obtain ⟨y, hy0, hy⟩ :=
    Combinatorics.Additive.CombinatorialNullstellensatz.exists_ne_common_zero
      (s := S) (f := f) (x := 0) (by
        rw [Fintype.card_coe]
        exact (sum_le_card_nsmul S _ (p - 1) fun v _ => MvPolynomial.totalDegree_finsetSum_le
          fun e _ => (MvPolynomial.totalDegree_X_pow ..).le).trans_lt h)
      (by simp [f, hp1])
  refine ⟨({e | y e ≠ 0} : Finset F).map (Function.Embedding.subtype _), map_subtype_subset _,
    ?_, fun v hv => (ZMod.natCast_eq_zero_iff _ _).mp (Eq.trans ?_ (hy v hv))⟩
  · obtain ⟨e, he⟩ := Function.ne_iff.mp hy0
    exact Finset.Nonempty.map ⟨e, by simpa using he⟩
  · rw [deg, filter_map, card_map, filter_filter]
    simp [f, ZMod.pow_card_sub_one, sum_ite, filter_filter, and_comm]
    rfl

-- A bipartite graph with degrees below `2 * p` and average degree above `2 * (p - 1)` has a
-- `p`-regular subgraph, and so a `k`-regular one.
private lemma hasRegularSubgraph_of_deg_lt [Finite V] {G : SimpleGraph V} (hp : p.Prime)
    (hkp : k ≤ p) (hXY : Disjoint X Y) (hF : ∀ e ∈ F, ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y))
    (hG : ∀ e ∈ F, e ∈ G.edgeSet) (hdeg : ∀ v, deg F v < 2 * p)
    (hcard : (#X + #Y) * (p - 1) < #F) : HasRegularSubgraph G k := by
  obtain ⟨T, hTF, ⟨e₀, he₀⟩, hT⟩ := exists_dvd_deg hp (X ∪ Y) (by rwa [card_union_of_disjoint hXY])
  choose l hl r hr hlr using fun e : T => hF e (hTF e.2)
  -- The degrees in `T` are multiples of `p` below `2 * p`.
  have hTp (v : V) (hv : 0 < deg T v) : deg T v = p := by
    obtain ⟨e, he⟩ := card_pos.mp hv
    obtain ⟨he, hve⟩ := mem_filter.mp he
    have hmem : v ∈ X ∪ Y := by
      obtain ⟨x, hx, y, hy, rfl⟩ := hF e (hTF he)
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact mem_union_left _ hx
      · exact mem_union_right _ hy
    obtain ⟨c, hc⟩ := hT v hmem
    have hlt : deg T v < 2 * p := (card_le_card (filter_subset_filter _ hTF)).trans_lt (hdeg v)
    obtain rfl : c = 1 := by
      have : c < 2 := lt_of_mul_lt_mul_left (by rw [← hc, mul_comm p]; exact hlt) p.zero_le
      have : c ≠ 0 := by rintro rfl; omega
      omega
    rw [hc, mul_one]
  have hTv (v : V) : #{e : T | v ∈ e.1} = deg T v := by
    rw [deg, card_filter, card_filter]
    exact sum_coe_sort T fun e => if v ∈ e then 1 else 0
  have hle (v : V) : #{e : T | v ∈ e.1} ≤ p := by
    have := hTp v
    have := hTv v
    omega
  -- In an edge colouring of `T` with `p` colours, every vertex of `T` sees every colour.
  obtain ⟨C, hCl, hCr⟩ :=
    Combinatorics.SimpleGraph.EdgeColoringWanted.multigraph_bounded_color p V V T l r
      (fun v => (card_le_card fun e he => by
        rw [mem_filter] at he ⊢
        exact ⟨he.1, by rw [hlr, ← he.2]; exact Sym2.mem_mk_left _ _⟩).trans (hle v))
      (fun v => (card_le_card fun e he => by
        rw [mem_filter] at he ⊢
        exact ⟨he.1, by rw [hlr, ← he.2]; exact Sym2.mem_mk_right _ _⟩).trans (hle v))
  have hinj (v : V) (e e' : T) (he : v ∈ e.1) (he' : v ∈ e'.1) (h : C e = C e') : e = e' := by
    rw [hlr, Sym2.mem_iff] at he he'
    rcases he with he | he <;> rcases he' with he' | he'
    · exact hCl _ _ (he.symm.trans he') h
    · exact absurd (hr e') (he' ▸ disjoint_left.mp hXY (he ▸ hl e))
    · exact absurd (hr e) (he ▸ disjoint_left.mp hXY (he' ▸ hl e'))
    · exact hCr _ _ (he.symm.trans he') h
  -- So the first `k` colours form a `k`-regular subgraph.
  let H : G.Subgraph :=
    { verts := {v | 0 < deg T v}
      Adj := fun u v => ∃ e : T, e.1 = s(u, v) ∧ (C e : ℕ) < k
      adj_sub := fun ⟨e, he, _⟩ => G.mem_edgeSet.mp (he ▸ hG _ (hTF e.2))
      edge_vert := fun ⟨e, he, _⟩ =>
        card_pos.mpr ⟨e, mem_filter.mpr ⟨e.2, he ▸ Sym2.mem_mk_left _ _⟩⟩
      symm := ⟨fun u v ⟨e, he, hC⟩ => ⟨e, he.trans Sym2.eq_swap, hC⟩⟩ }
  refine ⟨H, ⟨_, card_pos.mpr ⟨e₀, mem_filter.mpr ⟨he₀, e₀.out_fst_mem⟩⟩⟩, fun v hv => ?_⟩
  have himg : ({e : T | v ∈ e.1} : Finset T).image C = univ := by
    rw [← card_eq_iff_eq_univ, card_image_of_injOn, hTv, hTp v hv, Fintype.card_fin]
    exact fun e he e' he' h => hinj v e e' (mem_filter.mp he).2 (mem_filter.mp he').2 h
  have hsurj (c : Fin p) : ∃ w, ∃ e : T, e.1 = s(v, w) ∧ C e = c := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp (himg ▸ mem_univ c)
    obtain ⟨-, w, hw⟩ := mem_filter.mp he
    exact ⟨w, e, hw, rfl⟩
  choose w e he hC using hsurj
  have hw : Function.Injective w := fun c c' h => by
    rw [← hC c, ← hC c', Subtype.ext ((he c).trans (h ▸ (he c').symm))]
  have hN : H.neighborSet v = w '' {c : Fin p | (c : ℕ) < k} := by
    ext u
    constructor
    · rintro ⟨e', he', hk'⟩
      have := hinj v (e (C e')) e' (he _ ▸ Sym2.mem_mk_left _ _) (he' ▸ Sym2.mem_mk_left _ _) (hC _)
      exact ⟨C e', hk', Sym2.congr_right.mp
        ((he _).symm.trans ((congrArg Subtype.val this).trans he'))⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨e c, he c, (hC c).symm ▸ hc⟩
  rw [hN, Set.ncard_image_of_injective _ hw, Set.ncard_eq_toFinset_card']
  simp [Fin.card_filter_val_lt, hkp]

-- Each `2 * p - 1` rounds give a regular subgraph or shrink `X` by a constant factor.
private lemma hasRegularSubgraph_of_le_deg [Finite V] {G : SimpleGraph V} (hp : p.Prime)
    (hkp : k ≤ p) (t : ℕ) (hXY : Disjoint X Y) (hX : X.Nonempty) (hc : #Y ≤ #X)
    (hG : ∀ e ∈ E, e ∈ G.edgeSet) (hE : ∀ x ∈ X, ∀ y, s(x, y) ∈ E → y ∈ Y)
    (hd : ∀ x ∈ X, t * (2 * p - 1) ≤ deg E x) (ht : (2 * p - 2) ^ t * #X < (2 * p - 1) ^ t) :
    HasRegularSubgraph G k := by
  induction t generalizing E X Y with
  | zero => simp [hX.ne_empty] at ht
  | succ t ih =>
    obtain ⟨X', hX', Y', hY', F, hF, hne, hc', hE', hFXY, hdeg, hcard⟩ :=
      exists_layers hXY hX hc hE (2 * p - 1) fun x hx =>
        (Nat.le_mul_of_pos_left _ t.succ_pos).trans (hd x hx)
    have hp2 := hp.two_le
    by_cases h : (#X + #Y) * (p - 1) < #F
    · exact hasRegularSubgraph_of_deg_lt hp hkp hXY hFXY (fun e he => hG e (hF he))
        (fun v => (hdeg v).trans_lt (by omega)) h
    refine ih (hXY.mono hX' hY') hne hc' (fun e he => hG e (sdiff_subset he)) hE'
      (fun x hx => ?_) ?_
    · have := deg_sdiff_add hF x
      have := hdeg x
      have := hd x (hX' hx)
      rw [add_one_mul] at this
      omega
    · -- Here `X'` is smaller than `X` by a factor of at least `(2 * p - 1) / (2 * p - 2)`.
      have hX'X : #X' * (2 * p - 1) ≤ (2 * p - 2) * #X := by
        calc #X' * (2 * p - 1) ≤ (#X + #Y) * (p - 1) := hcard.trans (not_lt.mp h)
          _ ≤ (#X + #X) * (p - 1) := by gcongr
          _ = (2 * p - 2) * #X := by rw [← two_mul, show 2 * p - 2 = 2 * (p - 1) by omega]; ring
      rw [pow_succ, pow_succ, mul_assoc] at ht
      exact lt_of_mul_lt_mul_right
        ((mul_assoc ..).trans_lt ((Nat.mul_le_mul_left _ hX'X).trans_lt ht)) (Nat.zero_le _)

-- In a cut with as many edges as possible, at least half of the edges at every vertex are cut.
private lemma exists_cut [Finite V] (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    ∃ c : V → Bool, ∀ v, deg E v ≤ 2 * deg {e ∈ E | ¬ (e.map c).IsDiag} v := by
  have := Fintype.ofFinite V
  let Φ (c : V → Bool) : ℕ := #{e ∈ E | ¬ (e.map c).IsDiag}
  obtain ⟨c, -, hc⟩ := exists_max_image univ Φ univ_nonempty
  refine ⟨c, fun v => ?_⟩
  -- Moving `v` to the other side switches the edges at `v` and no other edge.
  let c' := Function.update c v (!c v)
  have h₁ : {e ∈ E | ¬ (e.map c').IsDiag ∧ v ∈ e} = {e ∈ E | (e.map c).IsDiag ∧ v ∈ e} := by
    refine filter_congr fun e he => and_congr_left ?_
    rintro ⟨w, rfl⟩
    have hw : w ≠ v := fun h => hE _ he (by simp [h])
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, c', Function.update_self, Function.update_of_ne hw]
    cases c v <;> cases c w <;> simp
  have h₂ : {e ∈ E | ¬ (e.map c').IsDiag ∧ v ∉ e} = {e ∈ E | ¬ (e.map c).IsDiag ∧ v ∉ e} := by
    refine filter_congr fun e _ => and_congr_left fun hv => ?_
    have : e.map c' = e.map c :=
      Sym2.map_congr fun w hw => Function.update_of_ne (by rintro rfl; exact hv hw) _ _
    rw [this]
  have h := hc c' (mem_univ _)
  simp only [Φ] at h
  rw [← card_filter_add_card_filter_not (v ∈ ·), filter_filter, filter_filter, h₁, h₂,
    ← card_filter_add_card_filter_not (s := {e ∈ E | ¬ (e.map c).IsDiag}) (v ∈ ·), filter_filter,
    filter_filter] at h
  have h' := card_filter_add_card_filter_not (s := {e ∈ E | v ∈ e}) (fun e => (e.map c).IsDiag)
  simp only [filter_filter, and_comm (a := v ∈ _)] at h'
  simp only [deg, filter_filter]
  omega

omit [DecidableEq V] in
-- A largest cut of a subgraph of large minimum degree meets the hypotheses of
-- `hasRegularSubgraph_of_le_deg`.
private lemma hasRegularSubgraph_of_lt_ncard [Fintype V] {G : SimpleGraph V} (hp : p.Prime)
    (hkp : k ≤ p) (t : ℕ) (ht : (2 * p - 2) ^ t * Fintype.card V < (2 * p - 1) ^ t)
    (hG : 2 * (t * (2 * p - 1)) * Fintype.card V < G.edgeSet.ncard) : HasRegularSubgraph G k := by
  classical
  obtain ⟨H, hH, hle⟩ := G.exists_subgraph_edgesPerVertex_lt_minDegree
    (Set.nonempty_of_ncard_ne_zero (Nat.ne_zero_of_lt hG))
  let K := H.spanningCoe
  have hdeg (v : V) (hv : v ∈ H.verts) : 2 * (t * (2 * p - 1)) < deg K.edgeFinset v := by
    have h1 : ((2 * (t * (2 * p - 1)) : ℕ) : ℚ) < G.edgesPerVertex := by
      rw [SimpleGraph.edgesPerVertex, lt_div_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v⟩))]
      exact_mod_cast hG
    have h2 : H.coe.minDegree ≤ deg K.edgeFinset v :=
      (H.coe.minDegree_le_degree ⟨v, hv⟩).trans_eq (by
        rw [H.coe_degree, deg, ← K.incidenceFinset_eq_filter, K.card_incidenceFinset_eq_degree,
          H.degree_spanningCoe])
    exact (Nat.cast_lt.mp ((h1.trans_le hle).trans hH)).trans_le h2
  obtain ⟨v₀, hv₀⟩ : H.verts.Nonempty := by
    by_contra h
    have : IsEmpty H.verts := Set.isEmpty_coe_sort.mpr (Set.not_nonempty_iff_eq_empty.mp h)
    simp [SimpleGraph.minDegree_of_subsingleton, SimpleGraph.edgesPerVertex] at hH
  obtain ⟨c, hc⟩ := exists_cut fun e he => K.not_isDiag_of_mem_edgeFinset he
  -- Of the two sides of the cut, take the larger one as `X`.
  let S (b : Bool) : Finset V := {v | v ∈ H.verts ∧ c v = b}
  obtain ⟨b, hb⟩ : ∃ b, #(S !b) ≤ #(S b) :=
    (le_total #(S true) #(S false)).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  refine hasRegularSubgraph_of_le_deg (E := {e ∈ K.edgeFinset | ¬ (e.map c).IsDiag}) (X := S b)
    (Y := S !b) hp hkp t ?_ ?_ hb ?_ ?_ ?_ ?_
  · refine disjoint_left.mpr fun v hv hv' => ?_
    simp only [S, mem_filter] at hv hv'
    simp [hv.2.2] at hv'
  · rcases Bool.eq_or_eq_not (c v₀) b with h | h
    · exact ⟨v₀, by simp [S, hv₀, h]⟩
    · exact card_pos.mp ((card_pos.mpr ⟨v₀, by simp [S, hv₀, h]⟩).trans_le hb)
  · exact fun e he =>
      SimpleGraph.edgeSet_mono H.spanningCoe_le (SimpleGraph.mem_edgeFinset.mp (mem_filter.mp he).1)
  · intro x hx y he
    simp only [S, mem_filter, mem_univ, true_and, SimpleGraph.mem_edgeFinset, Sym2.map_mk,
      Sym2.mk_isDiag_iff] at hx he ⊢
    exact ⟨(show H.Adj x y from he.1).snd_mem, by rw [← hx.2]; exact Bool.eq_not.mpr (Ne.symm he.2)⟩
  · intro x hx
    have := hc x
    have := hdeg x (mem_filter.mp hx).2.1
    omega
  · exact (Nat.mul_le_mul_left _ (card_le_univ _)).trans_lt ht

end

open Real in
/--
Resolved true: Janzer and Sudakov prove that every `n`-vertex graph with average degree at least
`C_k log log n` contains a `k`-regular subgraph; `n^{1 + ε}` edges give average degree `2 n^ε`,
which exceeds `C_k log log n` for large `n`. erdosproblems.com/182 lists the problem as proved.
Source: T. F. Bloom, Erdős Problems, Problem #182, https://www.erdosproblems.com/182 (status
PROVED); resolution: O. Janzer and B. Sudakov, Resolution of the Erdős-Sauer problem on regular
subgraphs, Forum Math. Pi 11 (2023), e19, arXiv:2204.12455, main theorem: every n-vertex graph with
average degree at least C_k log log n contains a k-regular subgraph,
https://doi.org/10.1017/fmp.2023.19.
-/
public theorem regularSubgraphThresholdAlmostLinear_holds :
    regularSubgraphThresholdAlmostLinear := by
  intro k _ ε hε
  obtain ⟨p, hkp, hp⟩ := Nat.exists_infinite_primes k
  have hp2 := hp.two_le
  obtain ⟨q, hq⟩ : ∃ q, 2 * p - 2 = q := ⟨_, rfl⟩
  have hL : 2 * p - 1 = q + 1 := by omega
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hc : 0 < log ((q + 1) / q) := log_pos ((one_lt_div hq0).mpr (lt_add_one _))
  set c := log ((q + 1) / q)
  have hlog := ((isLittleO_log_rpow_atTop hε).const_mul_left (2 * (q + 1) / c)).add
    (Asymptotics.isLittleO_const_left (c := 2 * ((q : ℝ) + 1)) |>.mpr
      (.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hε))))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hlog.def one_half_pos),
    eventually_gt_atTop 0] with n h₁ hn G hG
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let t := ⌊log n / c⌋₊ + 1
  have ht₁ : log n < t * c := by
    have := Nat.lt_floor_add_one (log n / c)
    rw [div_lt_iff₀ hc] at this
    exact_mod_cast this
  have ht₂ : (t : ℝ) ≤ log n / c + 1 := by
    have := Nat.floor_le (div_nonneg (log_natCast_nonneg n) hc.le)
    push_cast [t]
    linarith
  refine hasRegularSubgraph_of_lt_ncard hp hkp t ?_ ?_ <;> rw [Fintype.card_fin, hL]
  · have h : (n : ℝ) < ((q + 1) / q) ^ t := by
      rwa [← log_lt_log_iff hn' (by positivity), log_pow]
    rw [div_pow, lt_div_iff₀ (by positivity)] at h
    rw [hq, mul_comm]
    exact_mod_cast h
  · have h : 2 * (t * (q + 1)) < (n : ℝ) ^ ε := by
      have hpos := rpow_pos_of_pos hn' ε
      rw [norm_of_nonneg hpos.le] at h₁
      calc 2 * (t * (q + 1) : ℝ) ≤ 2 * ((log n / c + 1) * (q + 1)) := by gcongr
        _ = 2 * (q + 1) / c * log n + 2 * (q + 1) := by ring
        _ ≤ 1 / 2 * (n : ℝ) ^ ε := (le_norm_self _).trans h₁
        _ < (n : ℝ) ^ ε := by linarith
    have h' : 2 * (t * (q + 1)) * n < (n : ℝ) ^ (1 + ε) := by
      rw [rpow_add hn', rpow_one, mul_comm]
      gcongr
    exact_mod_cast h'.trans_le hG

end MathlibExt.GraphTheory.RegularSubgraphEdgeThresholdErdosProblem182Wanted
