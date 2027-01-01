/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ColoringK4ClawDiamondFreeDefs
public import CSLibExt.Complexity.NPComplete.CubicChromaticIndexMemNP
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ChromaticNumberLineGraphsHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Combinatorics.SimpleGraph.ClawFreeDomination
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.Enum
import Mathlib.Data.List.Sigma

/-!
# GRAPH K-COLORABILITY on (K_4, claw, diamond)-free graphs is NP-hard

SAT has a polynomial-time many-one reduction to GRAPH K-COLORABILITY on `(K_4, claw, diamond)`-free
graphs (`satDec_polyManyOneRed_coloringK4ClawDiamondFree`), and to the problem whether the edges of
a cubic graph without triangles can be colored with three colors (`exists_triangleFree_cubic`). Both
preserve the answer on every bit string, including those that encode no formula.

For three colors the hardness on `(K_4, claw, diamond)`-free graphs is due to D. Král',
J. Kratochvíl, Z. Tuza and G. J. Woeginger, *Complexity of coloring graphs without forbidden induced
subgraphs*, Graph-Theoretic Concepts in Computer Science (WG 2001), LNCS 2204, 254-262,
doi:10.1007/3-540-45477-2_23, as recorded in P. A. Golovach, M. Johnson, D. Paulusma and J. Song,
*A survey on the computational complexity of coloring graphs with forbidden subgraphs*, Journal of
Graph Theory 84 (2017), 331-363, doi:10.1002/jgt.22028, proof of Theorem 21(i).2.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ColoringK4ClawDiamondFree

open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding (PolyRaw)

/-! ### Edge colorings as functions of two vertices -/

private theorem colorable_lineGraph_iff {V : Type*} {G : SimpleGraph V} :
    G.lineGraph.Colorable 3 ↔ ∃ c : V → V → Fin 3, (∀ u v, G.Adj u v → c u v = c v u) ∧
      ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → c u v ≠ c u w := by
  classical
  constructor
  · rintro ⟨C⟩
    let c (u v : V) : Fin 3 := if h : G.Adj u v then C ⟨s(u, v), h⟩ else 0
    have hc {u v : V} (h : G.Adj u v) : c u v = C ⟨s(u, v), h⟩ := dite_eq_left h
    refine ⟨c, fun u v h => ?_, fun u v w hv hw hne => ?_⟩
    · rw [hc h, hc h.symm]
      exact congrArg C (Subtype.ext Sym2.eq_swap)
    · rw [hc hv, hc hw]
      refine C.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨fun h => hne ?_, u, ?_, ?_⟩)
      · exact Sym2.congr_right.mp (congrArg Subtype.val h)
      · exact Sym2.mem_mk_left u v
      · exact Sym2.mem_mk_left u w
  · rintro ⟨c, hs, hc⟩
    -- The color of an edge can be read at either of its ends.
    have key (e : G.edgeSet) (u : V) (hu : u ∈ e.val) : ∃ v, G.Adj u v ∧ e.val = s(u, v) ∧
        c e.val.out.1 e.val.out.2 = c u v := by
      obtain ⟨v, he⟩ := Sym2.mem_iff_exists.mp hu
      have ha : G.Adj u v := by
        have := e.property
        rwa [he] at this
      refine ⟨v, ha, he, ?_⟩
      have ho : s(e.val.out.1, e.val.out.2) = s(u, v) := (Quot.out_eq e.val).trans he
      rcases Sym2.eq_iff.mp ho with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₁, h₂]
      · rw [h₁, h₂, hs u v ha]
    refine ⟨SimpleGraph.Coloring.mk (fun e => c e.val.out.1 e.val.out.2) fun {e f} h => ?_⟩
    obtain ⟨hne, u, hu, hu'⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h
    obtain ⟨v, hv, he, h₁⟩ := key e u hu
    obtain ⟨w, hw, hf, h₂⟩ := key f u hu'
    rw [h₁, h₂]
    exact hc u v w hv hw fun hvw => hne (Subtype.ext (by rw [he, hf, hvw]))

/-! ### Replacing the vertices of a cubic graph by copies of `K_{2,3}` -/

section Spread

variable {V : Type*} (G : SimpleGraph V)

-- The vertices are the darts of `G`, that is, its edges with a direction, and two new vertices
-- `(v, b)` for each vertex `v` of `G`. A dart is joined to the reversed dart and to the two new
-- vertices of the vertex at which it starts. The two new vertices of a vertex of degree three and
-- the three darts that start there span a copy of `K_{2,3}`.
private def spread : SimpleGraph (G.Dart ⊕ V × Bool) where
  Adj
    | .inl d, .inl e => e = d.symm
    | .inl d, .inr p => d.fst = p.1
    | .inr p, .inl d => d.fst = p.1
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (d | p) (e | q) h
    · exact (h ▸ d.symm_symm).symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (d | p) h
    · exact d.symm_ne h.symm
    · exact h⟩

variable {G}

private theorem cliqueFree_spread : (spread G).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    simp only [spread] at hab hac hbc
  · exact b.symm_ne (hbc.symm.trans (hac.trans hab.symm))
  · subst hab
    exact a.fst_ne_snd (hac.trans hbc.symm)
  · subst hac
    exact a.fst_ne_snd (hab.trans hbc.symm)
  · subst hbc
    exact b.fst_ne_snd (hab.trans hac.symm)

private theorem ncard_neighborSet_spread (hG : ∀ v, (G.neighborSet v).ncard = 3)
    (x : G.Dart ⊕ V × Bool) : ((spread G).neighborSet x).ncard = 3 := by
  rw [Set.ncard_eq_three]
  rcases x with d | ⟨v, b⟩
  · refine ⟨.inl d.symm, .inr (d.fst, false), .inr (d.fst, true), by simp, by simp, by simp, ?_⟩
    ext (e | ⟨u, b⟩)
    · simp [spread]
    · cases b <;> simp [spread, eq_comm]
  · obtain ⟨p, q, r, hpq, hpr, hqr, h⟩ := Set.ncard_eq_three.mp (hG v)
    have hv (w : V) : G.Adj v w ↔ w = p ∨ w = q ∨ w = r := by
      simpa using Set.ext_iff.mp h w
    refine ⟨.inl ⟨(v, p), (hv p).mpr (by simp)⟩, .inl ⟨(v, q), (hv q).mpr (by simp)⟩,
      .inl ⟨(v, r), (hv r).mpr (by simp)⟩, by simpa, by simpa, by simpa, ?_⟩
    ext (⟨⟨u, w⟩, huw⟩ | y)
    · simp only [spread, SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sum.inl.injEq, SimpleGraph.Dart.mk.injEq, Prod.mk.injEq]
      constructor
      · rintro rfl
        simpa using (hv w).mp huw
      · tauto
    · simp [spread]

-- The colors `a`, `b` and `m` of the edges at three darts with a common start: `a` and `b` towards
-- the two new vertices, `m` towards the reversed dart.
private theorem ne_of_three_darts : ∀ a b : Fin 3, a ≠ b → ∀ a' : Fin 3, a ≠ a' → ∀ b' : Fin 3,
    b ≠ b' → a' ≠ b' → ∀ a'' : Fin 3, a ≠ a'' → a' ≠ a'' → ∀ b'' : Fin 3, b ≠ b'' → b' ≠ b'' →
      a'' ≠ b'' → ∀ m : Fin 3, m ≠ a → m ≠ b → ∀ m' : Fin 3, m' ≠ a' → m' ≠ b' → m ≠ m' := by
  decide

private theorem colorable_spread_iff (hG : ∀ v, (G.neighborSet v).ncard = 3) :
    (spread G).lineGraph.Colorable 3 ↔ G.lineGraph.Colorable 3 := by
  classical
  rw [colorable_lineGraph_iff, colorable_lineGraph_iff]
  constructor
  · rintro ⟨c, hs, hc⟩
    refine ⟨fun u v => if h : G.Adj u v then
      c (.inl ⟨(u, v), h⟩) (.inl ⟨(v, u), h.symm⟩) else 0, fun u v h => ?_,
        fun u v w hv hw hne => ?_⟩
    · simp only [h, h.symm, dite_true]
      exact hs _ _ rfl
    · obtain ⟨t, ht, hvw⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (s := {v, w})
        (t := G.neighborSet u) (by rw [hG, Set.ncard_pair hne]; decide)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hvw
      -- The colors differ at a new vertex of `u`, and at a dart that starts at `u`.
      have h₁ {x y : V} (b : Bool) (hx : G.Adj u x) (hy : G.Adj u y) (hxy : x ≠ y) :
          c (.inl ⟨(u, x), hx⟩) (.inr (u, b)) ≠ c (.inl ⟨(u, y), hy⟩) (.inr (u, b)) := by
        rw [hs (.inl ⟨(u, x), hx⟩) (.inr (u, b)) rfl, hs (.inl ⟨(u, y), hy⟩) (.inr (u, b)) rfl]
        exact hc _ _ _ rfl rfl (by simpa using hxy)
      have h₂ {x : V} (hx : G.Adj u x) :
          c (.inl ⟨(u, x), hx⟩) (.inr (u, false)) ≠ c (.inl ⟨(u, x), hx⟩) (.inr (u, true)) :=
        hc _ _ _ rfl rfl (by simp)
      have h₃ {x : V} (b : Bool) (hx : G.Adj u x) :
          c (.inl ⟨(u, x), hx⟩) (.inl ⟨(x, u), hx.symm⟩) ≠ c (.inl ⟨(u, x), hx⟩) (.inr (u, b)) :=
        hc _ _ _ rfl rfl (by simp)
      simp only [hv, hw, dite_true]
      exact ne_of_three_darts _ _ (h₂ hv) _ (h₁ _ hv hw hne) _ (h₁ _ hv hw hne) (h₂ hw) _
        (h₁ _ hv ht (Ne.symm hvw.1)) (h₁ _ hw ht (Ne.symm hvw.2)) _
        (h₁ _ hv ht (Ne.symm hvw.1)) (h₁ _ hw ht (Ne.symm hvw.2)) (h₂ ht) _
        (h₃ _ hv) (h₃ _ hv) _ (h₃ _ hw) (h₃ _ hw)
  · rintro ⟨c, hs, hc⟩
    let t (b : Bool) : Fin 3 := if b then 1 else 2
    have h₁ : ∀ (x : Fin 3) (b : Bool), x ≠ x + t b := by decide
    have h₂ : ∀ (x : Fin 3) (b b' : Bool), b ≠ b' → x + t b ≠ x + t b' := by decide
    let c' : G.Dart ⊕ V × Bool → G.Dart ⊕ V × Bool → Fin 3
      | .inl d, .inl _ => c d.fst d.snd
      | .inl d, .inr p => c d.fst d.snd + t p.2
      | .inr p, .inl d => c d.fst d.snd + t p.2
      | .inr _, .inr _ => 0
    refine ⟨c', ?_, ?_⟩
    · rintro (d | p) (e | q) h
      · obtain rfl : e = d.symm := h
        exact hs _ _ d.adj
      · rfl
      · rfl
      · exact h.elim
    · rintro (d | ⟨u, b⟩) (e | ⟨v, b'⟩) (f | ⟨w, b''⟩) h h' hne
      · exact absurd (congrArg Sum.inl (Eq.trans h (Eq.symm h'))) hne
      · exact h₁ _ _
      · exact (h₁ _ _).symm
      · obtain rfl : d.fst = v := h
        obtain rfl : d.fst = w := h'
        exact h₂ _ _ _ fun hb : b' = b'' => hne (by rw [hb])
      · obtain rfl : e.fst = u := h
        have h' : f.fst = e.fst := h'
        have hef : e.snd ≠ f.snd := fun hs => hne (congrArg Sum.inl
          (SimpleGraph.Dart.ext _ _ (Prod.ext h'.symm hs)))
        have := hc e.fst e.snd f.snd e.adj (h' ▸ f.adj) hef
        simpa [c', h'] using this
      · exact h'.elim
      · exact h.elim
      · exact h.elim

end Spread

/-! ### The new graph as an edge list -/

-- Entry number `i` of a list of `m` entries becomes the vertices `2 * i` and `2 * i + 1`, and a
-- vertex `v` becomes the vertices `2 * (m + v)` and `2 * (m + v) + 1`.
private def spreadEdge (m : ℕ) (p : (ℕ × ℕ) × ℕ) : List (ℕ × ℕ) :=
  [(2 * p.2, 2 * p.2 + 1), (2 * p.2, 2 * (m + p.1.1)), (2 * p.2, 2 * (m + p.1.1) + 1),
    (2 * p.2 + 1, 2 * (m + p.1.2)), (2 * p.2 + 1, 2 * (m + p.1.2) + 1)]

private def spreadList (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.zipIdx.flatMap (spreadEdge es.length)

variable {n K : ℕ} {es : List (ℕ × ℕ)}

private theorem mem_spreadEdge {m i x y : ℕ} {e : ℕ × ℕ} : (x, y) ∈ spreadEdge m (e, i) ↔
    x = 2 * i ∧ (y = 2 * i + 1 ∨ y = 2 * (m + e.1) ∨ y = 2 * (m + e.1) + 1) ∨
      x = 2 * i + 1 ∧ (y = 2 * (m + e.2) ∨ y = 2 * (m + e.2) + 1) := by
  simp only [spreadEdge, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
  tauto

private theorem mem_spreadList {x y : ℕ} : (x, y) ∈ spreadList es ↔
    ∃ i, ∃ h : i < es.length, (x, y) ∈ spreadEdge es.length (es[i], i) := by
  rw [spreadList, List.mem_flatMap, List.exists_mem_zipIdx']

private theorem wellFormed_spreadList (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (K : ℕ) :
    GraphColoring.WellFormed (2 * (es.length + n), spreadList es, K) := by
  have hlt {x y : ℕ} (h : (x, y) ∈ spreadList es) : x < y ∧ y < 2 * (es.length + n) := by
    obtain ⟨i, hi, h⟩ := mem_spreadList.mp h
    have := hb _ (List.getElem_mem hi)
    rw [mem_spreadEdge] at h
    omega
  refine ⟨?_, fun ⟨x, y⟩ h => ⟨(hlt h).1.trans (hlt h).2, (hlt h).2, (hlt h).1.ne,
    fun h' => absurd (hlt h').1 (Nat.lt_asymm (hlt h).1)⟩⟩
  have hp : es.zipIdx.Pairwise fun p q => p.2 ≠ q.2 :=
    List.pairwise_map.mp (List.nodup_zipIdx_map_snd es)
  refine List.nodup_flatMap.mpr ⟨fun ⟨⟨u, v⟩, i⟩ h => ?_, hp.imp fun {p q} hpq => ?_⟩
  · have hi : i < es.length := by simpa using (List.mem_zipIdx h).2.1
    simp only [spreadEdge, List.nodup_cons, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
      List.nodup_nil, or_false, not_false_eq_true, and_true]
    omega
  · refine List.disjoint_left.mpr fun ⟨x, y⟩ h h' => hpq ?_
    rw [mem_spreadEdge] at h h'
    omega

-- The darts of the graph are the entries of the list, read in both directions.
private def dart (h : GraphColoring.WellFormed (n, es, K)) (p : Fin es.length × Bool) :
    (edgeGraph n es).Dart :=
  let he := h.2 _ (List.getElem_mem p.1.isLt)
  let d : (edgeGraph n es).Dart := ⟨(⟨es[p.1].1, he.1⟩, ⟨es[p.1].2, he.2.1⟩),
    fun h => he.2.2.1 (congrArg Fin.val h), .inl (List.getElem_mem p.1.isLt)⟩
  if p.2 then d.symm else d

private theorem dart_bijective (h : GraphColoring.WellFormed (n, es, K)) :
    Function.Bijective (dart h) := by
  constructor
  · rintro ⟨i, s⟩ ⟨j, t⟩ hd
    have hf (hij : es[i] = es[j]) : i = j := Fin.ext (h.1.getElem_inj_iff.mp hij)
    have hs (hij : es[i] = es[j].swap) : False :=
      (h.2 _ (List.getElem_mem j.isLt)).2.2.2 (by
        have := List.getElem_mem i.isLt
        rwa [show es[i.val] = _ from hij] at this)
    have h₁ := congrArg (fun d => d.fst.val) hd
    have h₂ := congrArg (fun d => d.snd.val) hd
    cases s <;> cases t
    · rw [hf (Prod.ext h₁ h₂)]
    · exact (hs (Prod.ext h₁ h₂)).elim
    · exact (hs (Prod.ext h₂ h₁)).elim
    · rw [hf (Prod.ext h₂ h₁)]
  · rintro ⟨⟨u, v⟩, huv⟩
    rcases huv.2 with he | he <;> obtain ⟨i, hi, he⟩ := List.getElem_of_mem he
    · exact ⟨(⟨i, hi⟩, false), SimpleGraph.Dart.ext _ _ (Prod.ext (Fin.ext (by simp [dart, he]))
        (Fin.ext (by simp [dart, he])))⟩
    · exact ⟨(⟨i, hi⟩, true), SimpleGraph.Dart.ext _ _ (Prod.ext (Fin.ext (by simp [dart, he]))
        (Fin.ext (by simp [dart, he])))⟩

private def number (m n : ℕ) : Fin m × Bool ⊕ Fin n × Bool → Fin (2 * (m + n))
  | .inl (i, s) => ⟨2 * i + s.toNat, by have := s.toNat_lt; omega⟩
  | .inr (v, b) => ⟨2 * (m + v) + b.toNat, by have := b.toNat_lt; omega⟩

private theorem number_bijective (m n : ℕ) : Function.Bijective (number m n) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp; omega⟩
  rintro (⟨i, s⟩ | ⟨v, b⟩) (⟨j, t⟩ | ⟨w, b'⟩) h <;> simp only [number, Fin.mk.injEq] at h
  · cases s <;> cases t <;> simp [Fin.ext_iff] at h ⊢ <;> omega
  · have := s.toNat_lt
    omega
  · have := t.toNat_lt
    omega
  · cases b <;> cases b' <;> simp [Fin.ext_iff] at h ⊢ <;> omega

private theorem number_mem_spreadList (x y : Fin es.length × Bool ⊕ Fin n × Bool) :
    ((number es.length n x).val, (number es.length n y).val) ∈ spreadList es ↔ match x, y with
      | .inl p, .inl q => p.1 = q.1 ∧ p.2 = false ∧ q.2 = true
      | .inl p, .inr q => (if p.2 then es[p.1].2 else es[p.1].1) = q.1
      | .inr _, _ => False := by
  simp only [mem_spreadList, mem_spreadEdge]
  rcases x with ⟨i, s⟩ | ⟨v, b⟩ <;> rcases y with ⟨j, t⟩ | ⟨w, b'⟩ <;> simp only [number]
  · constructor
    · rintro ⟨k, hk, h⟩
      cases s <;> cases t <;> simp [Fin.ext_iff] at h ⊢ <;> omega
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨i, i.isLt, by simp⟩
  · constructor
    · rintro ⟨k, hk, h⟩
      obtain rfl : k = i := by have := s.toNat_lt; omega
      have := b'.toNat_lt
      cases s <;> simp at h ⊢ <;> omega
    · intro h
      refine ⟨i, i.isLt, ?_⟩
      cases s <;> cases b' <;> simp_all
  · refine iff_of_false ?_ id
    rintro ⟨k, hk, h⟩
    omega
  · refine iff_of_false ?_ id
    rintro ⟨k, hk, h⟩
    omega

private theorem exists_spreadList_iso (h : GraphColoring.WellFormed (n, es, K)) : Nonempty
    (edgeGraph (2 * (es.length + n)) (spreadList es) ≃g spread (edgeGraph n es)) := by
  let e := (Equiv.ofBijective _ (number_bijective es.length n)).symm.trans
    (Equiv.sumCongr (Equiv.ofBijective _ (dart_bijective h)) (Equiv.refl (Fin n × Bool)))
  have he (x) : e (number es.length n x) = Sum.map (dart h) id x := by
    have hx := (Equiv.ofBijective _ (number_bijective es.length n)).symm_apply_apply x
    rw [Equiv.ofBijective_apply] at hx
    rw [Equiv.trans_apply, hx]
    cases x <;> rfl
  refine ⟨⟨e, fun {a b} => ?_⟩⟩
  obtain ⟨x, rfl⟩ := (number_bijective es.length n).2 a
  obtain ⟨y, rfl⟩ := (number_bijective es.length n).2 b
  rw [he, he]
  change _ ↔ number es.length n x ≠ number es.length n y ∧
    (((number es.length n x).val, (number es.length n y).val) ∈ spreadList es ∨
      ((number es.length n y).val, (number es.length n x).val) ∈ spreadList es)
  rw [(number_bijective _ _).1.ne_iff, number_mem_spreadList, number_mem_spreadList]
  rcases x with ⟨i, s⟩ | ⟨v, b⟩ <;> rcases y with ⟨j, t⟩ | ⟨w, b'⟩ <;>
    simp only [Sum.map_inl, Sum.map_inr, spread, id]
  · have hs : (dart h (i, s)).symm = dart h (i, !s) := by cases s <;> rfl
    rw [hs, (dart_bijective h).1.eq_iff]
    cases s <;> cases t <;> simp [eq_comm]
  · cases s <;> simp [dart, Fin.ext_iff]
  · cases t <;> simp [dart, Fin.ext_iff]
  · simp

private theorem polyRaw_spreadList : PolyRaw spreadList := by
  refine PolyRaw.listFlatMapIdx (h := fun es : List (ℕ × ℕ) => es)
    (f := fun es => spreadEdge es.length) PolyRaw.id ?_
  have hm : PolyRaw fun c : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => c.1.length :=
    PolyRaw.fst.comp PolyRaw.length
  have he : PolyRaw fun c : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => c.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have hi : PolyRaw fun c : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => c.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have hx := (PolyRaw.const 2).natMul hi
  have hu := (PolyRaw.const 2).natMul (hm.natAdd (he.comp PolyRaw.fst))
  have hv := (PolyRaw.const 2).natMul (hm.natAdd (he.comp PolyRaw.snd))
  exact (hx.pair (hx.comp PolyRaw.succ)).cons ((hx.pair hu).cons
    ((hx.pair (hu.comp PolyRaw.succ)).cons (((hx.comp PolyRaw.succ).pair hv).cons
      ((hx.comp PolyRaw.succ).pair (hv.comp PolyRaw.succ)).singleton)))

/-! ### The Petersen graph -/

-- An outer cycle, five spokes and an inner cycle.
private def petersen : List (ℕ × ℕ) :=
  (List.range 5).flatMap fun i => [(i, (i + 1) % 5), (i, i + 5), (i + 5, (i + 2) % 5 + 5)]

private def joined (u v : Fin 10) : Bool :=
  decide ((u.val, v.val) ∈ petersen) || decide ((v.val, u.val) ∈ petersen)

private theorem petersen_adj {u v : Fin 10} :
    (edgeGraph 10 petersen).Adj u v ↔ joined u v = true := by
  have h : ∀ u v, joined u v = true → u ≠ v := by decide
  rw [edgeGraph, SimpleGraph.fromRel_adj, joined, Bool.or_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun huv => h u v (by simpa [joined] using huv)

private theorem petersen_wellFormed : CubicChromaticIndex.WellFormed (10, petersen) := by
  have h : ∀ v, (Finset.univ.filter fun w => joined v w = true).card = 3 := by decide
  refine ⟨by decide, fun v => ?_⟩
  rw [← h v, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
  exact petersen_adj.trans (and_iff_right (Finset.mem_univ w)).symm

private theorem petersen_cliqueFree : (edgeGraph 10 petersen).CliqueFree 3 := by
  have h : ∀ u v, joined u v = true → ∀ w, joined u w = true → ¬ joined v w = true := by decide
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, -⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact h u v (petersen_adj.mp huv) w (petersen_adj.mp huw) (petersen_adj.mp hvw)

private def rainbow (x y z : Fin 3) : Bool := x != y && x != z && y != z

-- `a`, `b` and `d` are the colors of the outer cycle, of the spokes and of the inner cycle.
private theorem petersen_colors : ∀ a₀ a₁ b₁, rainbow a₀ a₁ b₁ → ∀ a₂ b₂, rainbow a₁ a₂ b₂ →
    ∀ a₃ b₃, rainbow a₂ a₃ b₃ → ∀ a₄ b₄, rainbow a₃ a₄ b₄ → ∀ b₀, rainbow a₄ a₀ b₀ →
      ∀ d₀ d₄, rainbow b₀ d₀ d₄ → ∀ d₁, rainbow b₂ d₀ d₁ → ∀ d₂, rainbow b₄ d₁ d₂ →
        ∀ d₃, rainbow b₁ d₂ d₃ → ¬ rainbow b₃ d₃ d₄ := by
  decide

private theorem petersen_not_colorable : ¬ (edgeGraph 10 petersen).lineGraph.Colorable 3 := by
  rw [colorable_lineGraph_iff]
  rintro ⟨c, hs, hc⟩
  -- Read the color of an edge from its lower end.
  let k (u v : Fin 10) : Fin 3 := if u ≤ v then c u v else c v u
  have hk {u v : Fin 10} (h : joined u v = true) : k u v = c u v := by
    simp only [k]
    split
    · rfl
    · exact (hs u v (petersen_adj.mpr h)).symm
  have h (u v w x : Fin 10) (h : (joined u v && joined u w && joined u x && v != w && v != x &&
      w != x) = true) : rainbow (k u v) (k u w) (k u x) := by
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨hv, hw⟩, hx⟩, hvw⟩, hvx⟩, hwx⟩ := h
    simp only [rainbow, Bool.and_eq_true, bne_iff_ne, hk hv, hk hw, hk hx]
    rw [← petersen_adj] at hv hw hx
    exact ⟨⟨hc u v w hv hw hvw, hc u v x hv hx hvx⟩, hc u w x hw hx hwx⟩
  exact petersen_colors _ _ _ (h 1 0 2 6 (by decide)) _ _ (h 2 1 3 7 (by decide)) _ _
    (h 3 2 4 8 (by decide)) _ _ (h 4 3 0 9 (by decide)) _ (h 0 4 1 5 (by decide)) _ _
    (h 5 0 7 8 (by decide)) _ (h 7 2 5 9 (by decide)) _ (h 9 4 7 6 (by decide)) _
    (h 6 1 9 8 (by decide)) (h 8 3 6 5 (by decide))

/-! ### Edge coloring cubic graphs without triangles -/

open ChromaticNumberLineGraphs (linePairs linePairs_wellFormed exists_linePairs_iso
  polyRaw_linePairs exists_polyRaw_of_cubic)

/-- SAT reduces in polynomial time to coloring the edges of cubic graphs without triangles with
three colors, and every bit string is sent to such a graph. -/
public theorem exists_triangleFree_cubic :
    ∃ F : List Bool → CubicChromaticIndex.CubicChromaticIndexInstance, PolyRaw F ∧ ∀ x,
      CubicChromaticIndex.WellFormed (F x) ∧ (CubicChromaticIndex.Graph (F x)).CliqueFree 3 ∧
        (Cslib.CookLevin.satDec x = true ↔
          CubicChromaticIndex.CubicChromaticIndexFeasible (F x)) := by
  have hg : PolyRaw fun i : ℕ × List (ℕ × ℕ) => (2 * (i.2.length + i.1), spreadList i.2) :=
    ((PolyRaw.const 2).natMul ((PolyRaw.snd.comp PolyRaw.length).natAdd PolyRaw.fst)).pair
      (PolyRaw.snd.comp polyRaw_spreadList)
  obtain ⟨F, hF, h⟩ := exists_polyRaw_of_cubic hg (0, []) (10, petersen)
  refine ⟨F, hF, fun x => ?_⟩
  rcases h x with ⟨hx, he⟩ | ⟨hx, he⟩ | ⟨n, es, -, -, hw, he, hx⟩ <;> rw [he, hx]
  · exact ⟨⟨by simp, fun v => v.elim0⟩, SimpleGraph.cliqueFree_of_card_lt (by simp),
      iff_of_true rfl ⟨fun e => e.val.out.1.elim0, fun {e} => e.val.out.1.elim0⟩⟩
  · exact ⟨petersen_wellFormed, petersen_cliqueFree, iff_of_false (by simp) petersen_not_colorable⟩
  · obtain ⟨φ⟩ := exists_spreadList_iso (K := 3) hw.1
    have hd (v : Fin n) : ((edgeGraph n es).neighborSet v).ncard = 3 := by
      classical
      rw [SimpleGraph.ncard_neighborSet]
      exact hw.2 v
    refine ⟨⟨wellFormed_spreadList (fun e he => ⟨(hw.1.2 e he).1, (hw.1.2 e he).2.1⟩) 3,
      fun v => ?_⟩, cliqueFree_spread.comap φ.isContained, ?_⟩
    · rw [← SimpleGraph.ncard_neighborSet, ← ncard_neighborSet_spread hd (φ v)]
      exact Set.ncard_congr' (φ.mapNeighborSet v)
    · exact (colorable_spread_iff hd).symm.trans (SimpleGraph.colorable_congr φ.lineGraph).symm

/-! ### Line graphs of graphs without triangles -/

section LineGraph

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

-- In a triangle-free graph, an edge that meets two edges with the common end `a` ends at `a`.
private theorem mem_of_meets (hG : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b)
    (hac : G.Adj a c) (hbc : b ≠ c) {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hb : ∃ v, v ∈ e ∧ v ∈ s(a, b)) (hc : ∃ v, v ∈ e ∧ v ∈ s(a, c)) : a ∈ e := by
  classical
  by_contra ha
  obtain ⟨v, hv, hvb⟩ := hb
  obtain ⟨w, hw, hwc⟩ := hc
  obtain rfl | rfl := Sym2.mem_iff.mp hvb
  · exact ha hv
  obtain rfl | rfl := Sym2.mem_iff.mp hwc
  · exact ha hw
  rw [(Sym2.mem_and_mem_iff hbc).mp ⟨hv, hw⟩] at he
  exact hG _ (is3Clique_triple_iff.mpr ⟨hab, hac, he⟩)

/-- The line graph of a triangle-free graph has no induced diamond. -/
public theorem lineGraph_diamondFree (hG : G.CliqueFree 3) :
    ¬ ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}).IsIndContained G.lineGraph := by
  rintro ⟨f⟩
  have hf (i j : Fin 4) (h : i ≠ j ∧ s(i, j) ≠ s(0, 1)) :
      f i ≠ f j ∧ ∃ v, v ∈ (f i).val ∧ v ∈ (f j).val :=
    lineGraph_adj_iff_exists.mp (f.map_adj_iff.mpr (deleteEdges_adj.mpr h))
  obtain ⟨hne, a, ha₂, ha₃⟩ := hf 2 3 (by decide)
  obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp ha₂
  obtain ⟨c, hc⟩ := Sym2.mem_iff_exists.mp ha₃
  have key (i : Fin 4) (h₂ : i ≠ 2 ∧ s(i, 2) ≠ s(0, 1)) (h₃ : i ≠ 3 ∧ s(i, 3) ≠ s(0, 1)) :
      a ∈ (f i).val := by
    refine mem_of_meets hG (hb ▸ (f 2).property) (hc ▸ (f 3).property) ?_ (f i).property
      (hb ▸ (hf i 2 h₂).2) (hc ▸ (hf i 3 h₃).2)
    rintro rfl
    exact hne (Subtype.ext (hb.trans hc.symm))
  have h : G.lineGraph.Adj (f 0) (f 1) := lineGraph_adj_iff_exists.mpr
    ⟨f.injective.ne (by decide), a, key 0 (by decide) (by decide), key 1 (by decide) (by decide)⟩
  simpa using f.map_adj_iff.mp h

-- The line graph of a triangle-free cubic graph has no `K_4`.
private theorem lineGraph_cliqueFree_four (hG : G.CliqueFree 3)
    (hd : ∀ v, (G.incidenceSet v).ncard = 3) : G.lineGraph.CliqueFree 4 := by
  classical
  intro s hs
  obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp (show 1 < s.card by rw [hs.card_eq]; decide)
  obtain ⟨-, a, hae, haf⟩ := lineGraph_adj_iff_exists.mp (hs.isClique he hf hef)
  obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hae
  obtain ⟨c, hc⟩ := Sym2.mem_iff_exists.mp haf
  have hbc : b ≠ c := by
    rintro rfl
    exact hef (Subtype.ext (hb.trans hc.symm))
  have hab : s(a, b) ∈ G.edgeSet := hb ▸ e.property
  have hac : s(a, c) ∈ G.edgeSet := hc ▸ f.property
  -- All four edges end at `a`.
  have h : (↑(s.map (Function.Embedding.subtype _)) : Set (Sym2 V)) ⊆ G.incidenceSet a := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hx
    refine ⟨g.property, ?_⟩
    by_cases hge : g = e
    · exact hge ▸ hae
    by_cases hgf : g = f
    · exact hgf ▸ haf
    exact mem_of_meets hG hab hac hbc g.property
      (hb ▸ (lineGraph_adj_iff_exists.mp (hs.isClique hg he hge)).2)
      (hc ▸ (lineGraph_adj_iff_exists.mp (hs.isClique hg hf hgf)).2)
  have := Set.ncard_le_ncard h (Set.finite_of_ncard_ne_zero (by rw [hd]; decide))
  rw [Set.ncard_coe_finset, Finset.card_map, hs.card_eq, hd] at this
  omega

private theorem not_claw_isIndContained (h : G.IsClawFree) :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).IsIndContained G := by
  rintro ⟨f⟩
  have hf (i j) := f.map_adj_iff (v := i) (w := j)
  refine h ⟨f (.inl 0), f (.inr 0), f (.inr 1), f (.inr 2), ?_⟩
  simp [hf, f.injective.eq_iff]

end LineGraph

/-! ### The reduction -/

/-- **SAT reduces to GRAPH K-COLORABILITY on `(K_4, claw, diamond)`-free graphs.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: generalising Král', Kratochvíl, Tuza and Woeginger (2001),
who prove it for $K = 3$ colours (3-COLORABILITY is NP-complete for ($K_4$, claw, diamond)-free
graphs), as recorded in Golovach, Johnson, Paulusma and Song (2017), proof of Theorem 21(i).2. -/
public theorem satDec_polyManyOneRed_coloringK4ClawDiamondFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec coloringK4ClawDiamondFreeDec := by
  obtain ⟨F, hF, h⟩ := exists_triangleFree_cubic
  have hE : PolyRaw fun x => (F x).2 := hF.comp PolyRaw.snd
  have hL := (hE.comp PolyRaw.length).pair ((hE.comp polyRaw_linePairs).pair (PolyRaw.const 3))
  refine ⟨fun x => BitstringEncoding.bitEncode ((F x).2.length, linePairs (F x).2, 3),
    hL.isPolyTime.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  obtain ⟨hw, hG, hs⟩ := h x
  obtain ⟨φ, -⟩ := exists_linePairs_iso (K := 3) hw.1
  have hd (v) : ((edgeGraph (F x).1 (F x).2).incidenceSet v).ncard = 3 := by
    classical
    rw [SimpleGraph.ncard_incidenceSet]
    exact hw.2 v
  have hw' : WellFormed ((F x).2.length, linePairs (F x).2, 3) :=
    ⟨linePairs_wellFormed _ 3, Nat.zero_lt_succ 2, (lineGraph_cliqueFree_four hG hd).comap
      φ.isContained, fun h => not_claw_isIndContained (SimpleGraph.isClawFree_lineGraph _)
        (h.trans φ.isIndContained), fun h => lineGraph_diamondFree hG (h.trans φ.isIndContained)⟩
  rw [Bool.eq_iff_iff, hs]
  simp only [coloringK4ClawDiamondFreeDec, BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right hw']
  exact (SimpleGraph.colorable_congr φ).symm

end MetaMathlibExt.Complexity.NPComplete.ColoringK4ClawDiamondFree
