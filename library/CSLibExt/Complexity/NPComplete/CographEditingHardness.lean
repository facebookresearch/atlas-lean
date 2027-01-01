/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CographEditingDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to COGRAPH EDITING

INSTANCE: a graph `G = (V, E)` (finite, simple, undirected) and a nonnegative integer `K`.
QUESTION: can `G` be made `P₄`-free (a cograph) by adding and deleting at most `K` edges?

The edited graph is a `SimpleGraph` `H` on the same vertices; the edges added or deleted are the
symmetric difference `symmDiff G.edgeSet H.edgeSet`. `H` is `P₄`-free when the path on four
vertices (Mathlib's `SimpleGraph.pathGraph 4`) is not an induced subgraph of `H` (Mathlib's
`SimpleGraph.IsIndContained`, as in `InducedPathWanted`); the `P₄`-free graphs are exactly the
cographs.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.CographEditingMemNP`. This module proves the remaining half of
NP-completeness: a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from
SAT (`Cslib.CookLevin.satDec`).

Source:
Y. Liu, J. Wang, J. Guo and J. Chen, "Complexity and parameterized algorithms for Cograph
Editing", Theoretical Computer Science 461 (2012), 45-54, doi:10.1016/j.tcs.2011.11.040.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CographEditing

open SimpleGraph BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open GraphColoring.Hardness GraphColoring.Transducer
open Finset

private abbrev Edges := List (ℕ × ℕ)
-- A row lists alternatives (slot, value). Different alternatives use different slots.
private abbrev Rows := List Edges

private def Valid (R : Rows) (m k : ℕ) : Prop :=
  R.flatten.length = k + R.length ∧ ∀ r ∈ R, (r.map Prod.fst).Nodup ∧
    ∀ p ∈ r, p.1 < m ∧ p.2 < 2

private def Realized (R : Rows) : Prop :=
  ∃ f : ℕ → ℕ, ∀ r ∈ R, ∃ p ∈ r, f p.1 = p.2

private def slot (v c : ℕ) := 3 * v + c

-- One slot per vertex and colour. Value 0 means that the vertex has the colour.
private def rows (n : ℕ) (es : Edges) : Rows :=
  ((List.range n).map fun v => (List.range 3).map fun c => (slot v c, 0)) ++
    es.flatMap fun e => (List.range 3).map fun c => [(slot e.1 c, 1), (slot e.2 c, 1)]

private theorem rows_valid {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    Valid (rows n es) (3 * n) (2 * n + 3 * es.length) := by
  constructor
  · have aux : ∀ l : Edges, (rows n l).flatten.length = 2 * n + 3 * l.length +
        (rows n l).length := by
      intro l
      induction l with
      | nil =>
        simp [rows, List.length_flatten, List.map_const', Function.comp_def]
        omega
      | cons e l ih =>
        simp only [rows, List.flatMap_cons, List.flatten_append, List.length_append,
          List.length_cons, List.length_map, List.length_range] at ih ⊢
        simp only [List.length_flatten, List.map_map, Function.comp_def, List.length_cons,
          List.length_nil, List.map_const', List.sum_replicate, List.length_range,
          smul_eq_mul] at ih ⊢
        omega
    exact aux es
  intro r hr
  simp only [rows, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hr
  rcases hr with ⟨v, hv, rfl⟩ | ⟨e, he, c, hc, rfl⟩
  · constructor
    · rw [List.map_map]
      exact List.nodup_range.map (fun a b h => by simp [slot] at h; omega)
    · intro p hp
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
      simp only [List.mem_range] at hc
      simp only [slot]; omega
  · obtain ⟨hu, hv, hne⟩ := hb e he
    constructor
    · simp [slot, hne]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [slot] <;> omega

private theorem rows_realized {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    Realized (rows n es) ↔ ∃ c, ColProper c es := by
  classical
  simp only [Realized, rows, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨f, hv, he⟩
    have chooseColor (v : ℕ) : ∃ c : Fin 3, v < n → f (slot v c) = 0 := by
      by_cases h : v < n
      · obtain ⟨p, hp, hfc⟩ := hv v h
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
        exact ⟨⟨c, List.mem_range.mp hc⟩, fun _ => hfc⟩
      · exact ⟨0, fun h' => (h h').elim⟩
    choose c hc using chooseColor
    refine ⟨c, fun e h eq => ?_⟩
    have h1 := hc e.1 (hb e h).1
    have h2 := hc e.2 (hb e h).2.1
    rw [eq] at h1
    obtain ⟨p, hp, hf⟩ := he e h (c e.2) (c e.2).isLt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [h1, h2] at hf
  · rintro ⟨c, hc⟩
    let f : ℕ → ℕ := fun s => if ∃ v, slot v (c v) = s then 0 else 1
    refine ⟨f, fun v _ => ⟨_, List.mem_map.mpr ⟨_, List.mem_range.mpr (c v).isLt, rfl⟩,
      by simp [f, show ∃ u, slot u (c u) = slot v (c v) from ⟨v, rfl⟩]⟩, fun e he a ha => ?_⟩
    have off (v : ℕ) (h : (c v).val ≠ a) : f (slot v a) = 1 := by
      apply ite_eq_right
      rintro ⟨u, hu⟩
      unfold slot at hu
      have : u = v := by omega
      subst u; omega
    by_cases h : (c e.1).val = a
    · exact ⟨(slot e.2 a, 1), by simp, off _ fun h' => hc e he (Fin.ext (h.trans h'.symm))⟩
    · exact ⟨(slot e.1 a, 1), by simp, off _ h⟩

private abbrev Atom (m w : ℕ) := Fin m × Fin w
private abbrev Vertex (r m w : ℕ) := Fin r ⊕ Atom m w
private abbrev Options (r m w : ℕ) := Fin r → Finset (Atom m w)

section Network
variable {r m w k : ℕ}

-- Each slot is a clique of width w. A row vertex is adjacent to its listed ports.
private def network (C : Options r m w) : SimpleGraph (Vertex r m w) where
  Adj
    | .inl _, .inl _ => False
    | .inl i, .inr a | .inr a, .inl i => a ∈ C i
    | .inr a, .inr b => a.1 = b.1 ∧ a ≠ b
  symm := by constructor; rintro (i | a) (j | b) <;> simp [eq_comm]
  loopless := by constructor; rintro (i | a) <;> simp

private def Select (C : Options r m w) : Prop :=
  ∃ f : Fin r → Atom m w, (∀ i, f i ∈ C i) ∧ ∀ i j, (f i).1 = (f j).1 → f i = f j

private def Editable {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ H : SimpleGraph V, (symmDiff G.edgeSet H.edgeSet).ncard ≤ k ∧
    ¬ (pathGraph 4).IsIndContained H

private def spokes (D : Options r m w) : Finset (Sym2 (Vertex r m w)) :=
  univ.biUnion fun i => (D i).image fun a => s(Sum.inl i, Sum.inr a)

private theorem card_spokes (D : Options r m w) : (spokes D).card = ∑ i, (D i).card := by
  unfold spokes
  rw [card_biUnion]
  · refine sum_congr rfl fun i _ => card_image_of_injective _ ?_
    intro a b h
    simpa [Sym2.eq_iff] using h
  · intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro e hi hj
    obtain ⟨a, -, rfl⟩ := mem_image.mp hi
    obtain ⟨b, -, h⟩ := mem_image.mp hj
    simp [Ne.symm hne] at h

private theorem mem_spokes {D : Options r m w} {e : Sym2 (Vertex r m w)} :
    e ∈ spokes D ↔ ∃ i, ∃ a ∈ D i, s(Sum.inl i, Sum.inr a) = e := by
  simp [spokes]

private theorem edit_spokes {C D : Options r m w} (sub : ∀ i, D i ⊆ C i) :
    symmDiff (network C).edgeSet (network D).edgeSet =
      ↑(spokes fun i => C i \ D i) := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    cases x <;> cases y <;>
      simp [Set.mem_symmDiff, network, mem_spokes] <;> grind

private theorem edit_count {C D : Options r m w} (sub : ∀ i, D i ⊆ C i) :
    (symmDiff (network C).edgeSet (network D).edgeSet).ncard + ∑ i, (D i).card =
      ∑ i, (C i).card := by
  rw [edit_spokes sub, Set.ncard_coe_finset, card_spokes, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ => card_sdiff_add_card_eq_card (sub i)

private theorem free_singletons (f : Fin r → Atom m w)
    (hu : ∀ i j, (f i).1 = (f j).1 → f i = f j) :
    ¬ (pathGraph 4).IsIndContained (network fun i => {f i}) := by
  let G := network fun i => {f i}
  have middle {x y z : Vertex r m w} (hxy : G.Adj x y) (hyz : G.Adj y z) (hne : x ≠ z) :
      ∃ a, y = Sum.inr a := by
    cases y with
    | inr a => exact ⟨a, rfl⟩
    | inl i =>
      cases x <;> cases z <;> simp [G, network] at hxy hyz hne
      grind
  have endpt {x : Vertex r m w} {a b : Atom m w} (h : G.Adj x (.inr a))
      (he : a.1 = b.1) (hn : x ≠ .inr b) (h' : ¬G.Adj x (.inr b)) : ∃ i, a = f i := by
    cases x with
    | inl i => exact ⟨i, mem_singleton.mp h⟩
    | inr c => exact (h' ⟨h.1.trans he, fun e => hn (congrArg Sum.inr e)⟩).elim
  rintro ⟨p⟩
  have ab : G.Adj (p 0) (p 1) := p.map_adj_iff.mpr (by decide)
  have bc : G.Adj (p 1) (p 2) := p.map_adj_iff.mpr (by decide)
  have cd : G.Adj (p 2) (p 3) := p.map_adj_iff.mpr (by decide)
  have ac : ¬G.Adj (p 0) (p 2) := fun h => (by decide : ¬(pathGraph 4).Adj 0 2)
    (p.map_adj_iff.mp h)
  have db : ¬G.Adj (p 3) (p 1) := fun h => (by decide : ¬(pathGraph 4).Adj 3 1)
    (p.map_adj_iff.mp h)
  have n02 : p 0 ≠ p 2 := p.injective.ne (by decide)
  have n31 : p 3 ≠ p 1 := p.injective.ne (by decide)
  obtain ⟨a, ha⟩ := middle ab bc n02
  obtain ⟨b, hb⟩ := middle cd.symm bc.symm n31
  rw [ha, hb] at bc
  rw [ha] at ab db n31
  rw [hb] at cd ac n02
  obtain ⟨i, rfl⟩ := endpt ab bc.1 n02 ac
  obtain ⟨j, rfl⟩ := endpt cd.symm bc.1.symm n31 db
  exact bc.2 (hu i j bc.1)

private theorem extend_selection {C : Options r m w} (size : ∑ i, (C i).card = k + r)
    (h : Select C) : Editable (network C) k := by
  obtain ⟨f, hf, hu⟩ := h
  refine ⟨_, ?_, free_singletons f hu⟩
  have count := edit_count (C := C) (D := fun i => {f i}) (fun i => singleton_subset_iff.mpr (hf i))
  simp only [card_singleton, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    size] at count
  omega

private theorem forbidden {V : Type} {G : SimpleGraph V} (free : ¬(pathGraph 4).IsIndContained G)
    {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (ac : ¬G.Adj a c) (bd : ¬G.Adj b d) (ad : ¬G.Adj a d) : False := by
  let p : Fin 4 → V := ![a, b, c, d]
  have ac' : a ≠ c := fun e => ad (e ▸ cd)
  have bd' : b ≠ d := fun e => ad (e ▸ ab)
  have ad' : a ≠ d := fun e => ac (e ▸ cd.symm)
  have inj : Function.Injective p := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p, ac', bd', ad', ab.ne, bc.ne, cd.ne, ne_comm]
  apply free
  refine isIndContained_iff_exists_comap_eq.mpr ⟨⟨p, inj⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [p, pathGraph_adj, ab, bc, cd, ac, bd, ad, ab.symm, bc.symm, cd.symm,
      mt Adj.symm ac, mt Adj.symm bd, mt Adj.symm ad]

private theorem untouched {G H : SimpleGraph (Vertex r m w)}
    (cost : (symmDiff G.edgeSet H.edgeSet).ncard ≤ k) (width : 2 * k + 2 < w) (b : Fin m) :
    ∃ t : Fin w, 2 ≤ t.val ∧ ∀ v, H.Adj (.inr (b, t)) v ↔ G.Adj (.inr (b, t)) v := by
  classical
  let E := (Set.toFinite (symmDiff G.edgeSet H.edgeSet)).toFinset
  let touched := (E.image fun e => e.out.1) ∪ (E.image fun e => e.out.2)
  have small : touched.card ≤ 2 * k := by
    have hE : E.card ≤ k := by rwa [Set.ncard_eq_toFinset_card] at cost
    exact (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans hE)
      (card_image_le.trans hE)).trans (by omega))
  let spare : Fin (2 * k + 1) → Vertex r m w := fun i => .inr (b, ⟨i.val + 2, by omega⟩)
  have hi : Function.Injective spare := by
    intro i j h
    simpa [spare, Fin.ext_iff] using h
  have lt : touched.card < (univ.image spare).card := by
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]
    omega
  obtain ⟨v, hv, hn⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨i, -, rfl⟩ := mem_image.mp hv
  refine ⟨⟨i.val + 2, by omega⟩, by simp, fun u => ?_⟩
  have unchanged : s(spare i, u) ∉ symmDiff G.edgeSet H.edgeSet := by
    intro h
    have he : s(spare i, u) ∈ E := by simpa only [E, Set.Finite.mem_toFinset] using h
    apply hn
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(spare i, u)) with h' | h'
    · exact mem_union_left _ (mem_image.mpr ⟨_, he, h'.1⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_, he, h'.2⟩)
  change H.Adj (spare i) u ↔ G.Adj (spare i) u
  rw [Set.mem_symmDiff, mem_edgeSet, mem_edgeSet] at unchanged
  tauto

private theorem kept_unique {C : Options r m w} {H : SimpleGraph (Vertex r m w)}
    (cost : (symmDiff (network C).edgeSet H.edgeSet).ncard ≤ k)
    (free : ¬(pathGraph 4).IsIndContained H) (width : 2 * k + 2 < w)
    (ports : ∀ i, ∀ a ∈ C i, a.2.val < 2) (i : Fin r) {a b : Atom m w}
    (ha : a ∈ C i) (hb : b ∈ C i) (h1 : H.Adj (.inl i) (.inr a))
    (h2 : H.Adj (.inl i) (.inr b)) : a.1 = b.1 := by
  by_contra diff
  obtain ⟨t, ht, keep⟩ := untouched cost width a.1
  obtain ⟨u, hu, keep'⟩ := untouched cost width b.1
  have ax : H.Adj (.inr (a.1, t)) (.inr a) := by
    rw [keep]
    exact ⟨rfl, fun e => (ports i a ha).not_ge (by rw [← e]; exact ht)⟩
  have by' : H.Adj (.inr (b.1, u)) (.inr b) := by
    rw [keep']
    exact ⟨rfl, fun e => (ports i b hb).not_ge (by rw [← e]; exact hu)⟩
  have xb : ¬H.Adj (.inr (a.1, t)) (.inr b) := by rw [keep]; exact fun h => diff h.1
  by_cases hab : H.Adj (.inr a) (.inr b)
  · refine forbidden free ax hab by'.symm xb (fun h => ?_) ?_
    · exact diff (((keep' _).mp h.symm).1.symm)
    · rw [keep]; exact fun h => diff h.1
  · refine forbidden free ax h1.symm h2 ?_ hab xb
    rw [keep]
    exact fun h => ht.not_gt (ports i _ h)

private theorem extract_selection {C : Options r m w} (size : ∑ i, (C i).card = k + r)
    (width : 2 * k + 2 < w) (ports : ∀ i, ∀ a ∈ C i, a.2.val < 2)
    (unique : ∀ i, Set.InjOn Prod.fst (C i : Set (Atom m w)))
    (h : Editable (network C) k) : Select C := by
  classical
  obtain ⟨H, cost, free⟩ := h
  let D : Options r m w := fun i => (C i).filter fun a => H.Adj (.inl i) (.inr a)
  have sub (i) : D i ⊆ C i := filter_subset _ _
  have bound (i : Fin r) (_ : i ∈ univ) : (D i).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨ha', ha''⟩ := mem_filter.mp ha
    obtain ⟨hb', hb''⟩ := mem_filter.mp hb
    exact unique i ha' hb' (kept_unique cost free width ports i ha' hb' ha'' hb'')
  have count := edit_count sub
  rw [size] at count
  have subset : symmDiff (network C).edgeSet (network D).edgeSet ⊆
      symmDiff (network C).edgeSet H.edgeSet := by
    rw [edit_spokes sub]
    intro e he
    obtain ⟨i, a, ha, rfl⟩ := mem_spokes.mp he
    obtain ⟨hin, hout⟩ := mem_sdiff.mp ha
    exact Set.mem_symmDiff.mpr (Or.inl ⟨hin, fun ha => hout (mem_filter.mpr ⟨hin, ha⟩)⟩)
  have lower := Set.ncard_le_ncard subset
  have total : ∑ _ : Fin r, (1 : ℕ) = r := by simp
  have upper := sum_le_sum bound
  have eq : (network D).edgeSet = H.edgeSet := by
    have exactDiff := Set.eq_of_subset_of_ncard_le subset (by omega)
    simpa using congrArg (symmDiff (network C).edgeSet) exactDiff
  have one (i : Fin r) : ∃ a, D i = {a} :=
    card_eq_one.mp ((sum_eq_sum_iff_of_le bound).mp (by omega) i (mem_univ i))
  choose f hf using one
  have picked (i) : f i ∈ D i := by simp [hf]
  refine ⟨f, fun i => sub i (picked i), fun i j same => ?_⟩
  by_contra ne
  rw [← edgeSet_inj.mp eq] at free
  refine forbidden free (a := .inl i) (b := .inr (f i)) (c := .inr (f j)) (d := .inl j)
    (picked i) ⟨same, ne⟩ (picked j) ?_ ?_ (fun h => h)
  · change f j ∉ D i
    simp [hf, Ne.symm ne]
  · change f i ∉ D j
    simp [hf, ne]

end Network

private def options (R : Rows) (m w : ℕ) : Options R.length m w :=
  fun i => univ.filter fun a => (a.1.val, a.2.val) ∈ R.get i

private theorem options_spec {R : Rows} {m k w : ℕ} (hv : Valid R m k) (hw : 2 ≤ w) :
    (∑ i, (options R m w i).card) = k + R.length ∧
    (∀ i, ∀ a ∈ options R m w i, a.2.val < 2) ∧
    (∀ i, Set.InjOn Prod.fst (options R m w i : Set (Atom m w))) ∧
    (Select (options R m w) ↔ Realized R) := by
  classical
  have mem (i : Fin R.length) (a : Atom m w) :
      a ∈ options R m w i ↔ (a.1.val, a.2.val) ∈ R.get i := by simp [options]
  have good (i : Fin R.length) := hv.2 _ (R.get_mem i)
  have lift (i : Fin R.length) (p : ℕ × ℕ) (hp : p ∈ R.get i) :
      ∃ a ∈ options R m w i, (a.1.val, a.2.val) = p := by
    obtain ⟨h1, h2⟩ := (good i).2 p hp
    exact ⟨(⟨p.1, h1⟩, ⟨p.2, h2.trans_le hw⟩), (mem _ _).mpr hp, rfl⟩
  have rowSize (i : Fin R.length) : (options R m w i).card = (R.get i).length := by
    rw [← List.toFinset_card_of_nodup ((good i).1.of_map Prod.fst)]
    refine Finset.card_bij (fun a _ => (a.1.val, a.2.val))
      (fun a ha => List.mem_toFinset.mpr ((mem i a).mp ha)) ?_ ?_
    · intro a _ b _ eq
      exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))
    · intro p hp
      obtain ⟨a, ha, he⟩ := lift i p (List.mem_toFinset.mp hp)
      exact ⟨a, ha, he⟩
  refine ⟨?_, fun i a ha => ((good i).2 _ ((mem i a).mp ha)).2, ?_, ?_⟩
  · simp_rw [rowSize]
    rw [← hv.1, List.length_flatten, ← List.sum_ofFn]
    change (List.ofFn (List.length ∘ R.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  · intro i a ha b hb eq
    have hn := (good i).1
    have he := (List.nodup_map_iff_inj_on (hn.of_map Prod.fst)).mp hn _
      ((mem i a).mp ha) _ ((mem i b).mp hb) (congrArg Fin.val eq)
    exact Prod.ext eq (Fin.ext (congrArg Prod.snd he))
  constructor
  · rintro ⟨f, hf, uniq⟩
    let g := fun t : ℕ => if h : ∃ i, (f i).1.val = t then (f h.choose).2.val else 0
    refine ⟨g, fun r hr => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
    refine ⟨_, (mem _ _).mp (hf i), ?_⟩
    have hi : ∃ j, (f j).1.val = (f i).1.val := ⟨i, rfl⟩
    simp only [g, dite_eq_left hi, uniq _ i (Fin.ext hi.choose_spec)]
  · rintro ⟨g, hg⟩
    have h (i : Fin R.length) : ∃ a ∈ options R m w i, g a.1.val = a.2.val := by
      obtain ⟨p, hp, he⟩ := hg _ (R.get_mem i)
      obtain ⟨a, ha, rfl⟩ := lift i p hp
      exact ⟨a, ha, he⟩
    choose f hf he using h
    exact ⟨f, hf, fun i j eq => Prod.ext eq (Fin.ext (by rw [← he, ← he, eq]))⟩

private def number (r w : ℕ) (p : ℕ × ℕ) := r + (p.2 + w * p.1)

private def wires (R : Rows) (w : ℕ) : Edges :=
  R.zipIdx.flatMap fun t => t.1.map fun p => (t.2, number R.length w p)

private def blocks (r m w : ℕ) : Edges :=
  (List.range m).flatMap fun a => (List.range w).flatMap fun i =>
    (List.range w).flatMap fun j =>
      if i < j then [(number r w (a, i), number r w (a, j))] else []

private abbrev instanceOf (R : Rows) (m w k : ℕ) : CographEditingInstance :=
  (R.length + m * w, wires R w ++ blocks R.length m w, k)

section Encoding

variable {r m k w : ℕ} {R : Rows}

private def label : Vertex r m w ≃ Fin (r + m * w) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

private def idx (x : Vertex r m w) : ℕ := (label x).val

private theorem idx_eq {x y : Vertex r m w} : idx x = idx y ↔ x = y :=
  Fin.val_inj.trans label.injective.eq_iff

private theorem number_inj {p q : ℕ × ℕ} (hp : p.2 < w) (hq : q.2 < w)
    (he : number r w p = number r w q) : p = q := by
  unfold number at he
  have eq : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · have := Nat.mul_le_mul_left w h
      rw [Nat.mul_succ] at this
      omega
    · exact h
    · have := Nat.mul_le_mul_left w h
      rw [Nat.mul_succ] at this
      omega
  rw [eq] at he
  exact Prod.ext eq (by omega)

private theorem wires_nodup (hv : Valid R m k) (hw : 2 ≤ w) : (wires R w).Nodup := by
  unfold wires
  rw [List.nodup_flatMap]
  constructor
  · intro t ht
    obtain ⟨h, eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp ht)
    have good := hv.2 t.1 (eq ▸ List.getElem_mem (l := R) h)
    refine List.Nodup.map_on ?_ (good.1.of_map Prod.fst)
    intro a ha b hb he
    exact number_inj ((good.2 a ha).2.trans_le hw) ((good.2 b hb).2.trans_le hw)
      (congrArg Prod.snd he)
  · have h : (R.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range' _
    apply (List.pairwise_map.mp h).imp
    intro a b hne
    apply List.disjoint_iff_ne.mpr
    intro x hx y hy he
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hy
    exact hne (congrArg Prod.fst he)

private theorem range_nodup {α : Type} {n : ℕ} {f : ℕ → List α}
    (each : ∀ i, i < n → (f i).Nodup)
    (sep : ∀ i, i < n → ∀ j, j < n → ∀ x ∈ f i, x ∈ f j → i = j) :
    ((List.range n).flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i hi => each i (List.mem_range.mp hi), ?_⟩
  apply List.nodup_range.imp_of_mem
  intro i j hi hj hne x hx hx'
  exact hne (sep i (List.mem_range.mp hi) j (List.mem_range.mp hj) x hx hx')

private theorem blocks_nodup (r m w : ℕ) : (blocks r m w).Nodup := by
  unfold blocks
  apply range_nodup
  · intro a _
    apply range_nodup
    · intro i _
      apply range_nodup
      · intro j _; split <;> simp
      · intro j hj j' hj' e h h'
        simp only [List.mem_ite_nil_right, List.mem_singleton] at h h'
        have eq := congrArg Prod.snd (h.2.symm.trans h'.2)
        simpa [number] using eq
    · intro i hi i' hi' e h h'
      simp only [List.mem_flatMap, List.mem_ite_nil_right, List.mem_singleton] at h h'
      obtain ⟨_, -, -, rfl⟩ := h
      obtain ⟨_, -, -, eq⟩ := h'
      simpa [number] using congrArg Prod.fst eq
  · intro a ha b hb e h h'
    simp only [List.mem_flatMap, List.mem_range, List.mem_ite_nil_right, List.mem_singleton] at h h'
    obtain ⟨i, hi, _, -, -, rfl⟩ := h
    obtain ⟨j, hj, _, -, -, eq⟩ := h'
    exact congrArg Prod.fst (number_inj (p := (a, i)) (q := (b, j)) hi hj (congrArg Prod.fst eq))

private theorem mem_wires (hv : Valid R m k) (hw : 2 ≤ w) {e : ℕ × ℕ} :
    e ∈ wires R w ↔ ∃ i, ∃ a ∈ options R m w i,
      (idx (m := m) (w := w) (.inl i), idx (r := R.length) (.inr a)) = e := by
  simp only [wires, List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?,
    List.getElem?_eq_some_iff, options, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨s, i⟩, ⟨hi, h⟩, p, hp, rfl⟩
    dsimp only at h hi
    subst s
    obtain ⟨h1, h2⟩ := (hv.2 _ (List.getElem_mem hi)).2 p hp
    exact ⟨⟨i, hi⟩, (⟨p.1, h1⟩, ⟨p.2, h2.trans_le hw⟩), hp, rfl⟩
  · rintro ⟨i, a, ha, rfl⟩
    exact ⟨(R.get i, i.val), ⟨i.isLt, rfl⟩, (a.1.val, a.2.val), ha, rfl⟩

private theorem mem_blocks {e : ℕ × ℕ} : e ∈ blocks r m w ↔
    ∃ a b : Atom m w, a.1 = b.1 ∧ a.2 < b.2 ∧
      (idx (r := r) (.inr a), idx (r := r) (.inr b)) = e := by
  simp only [blocks, List.mem_flatMap, List.mem_range, List.mem_ite_nil_right, List.mem_singleton]
  constructor
  · rintro ⟨a, ha, i, hi, j, hj, lt, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨i, hi⟩), (⟨a, ha⟩, ⟨j, hj⟩), rfl, lt, rfl⟩
  · rintro ⟨⟨a, i⟩, ⟨b, j⟩, eq, lt, rfl⟩
    change a = b at eq
    subst b
    exact ⟨a, a.isLt, i, i.isLt, j, j.isLt, lt, rfl⟩

private theorem good_instance (hv : Valid R m k) (hw : 2 ≤ w) :
    WellFormed (instanceOf R m w k) := by
  let es := wires R w ++ blocks R.length m w
  have ordered (e : ℕ × ℕ) (he : e ∈ es) : e.1 < e.2 ∧ e.2 < R.length + m * w := by
    rcases List.mem_append.mp he with h | h
    · obtain ⟨i, a, -, rfl⟩ := (mem_wires hv hw).mp h
      refine ⟨?_, (label (r := R.length) (.inr a)).isLt⟩
      change i.val < R.length + (a.2.val + w * a.1.val)
      omega
    · obtain ⟨a, b, hab, hlt, rfl⟩ := mem_blocks.mp h
      refine ⟨?_, (label (r := R.length) (.inr b)).isLt⟩
      change R.length + (a.2.val + w * a.1.val) < R.length + (b.2.val + w * b.1.val)
      rw [hab]; omega
  refine ⟨List.nodup_append.mpr ⟨wires_nodup hv hw, blocks_nodup _ _ _, ?_⟩, ?_⟩
  · intro e he d hd eq
    obtain ⟨i, a, -, rfl⟩ := (mem_wires hv hw).mp he
    obtain ⟨b, c, -, -, rfl⟩ := mem_blocks.mp hd
    simp [idx_eq] at eq
  · intro e he
    obtain ⟨lt, ht⟩ := ordered e he
    exact ⟨lt.trans ht, ht, lt.ne, fun h => lt.asymm (ordered _ h).1⟩

private theorem instance_comap (hv : Valid R m k) (hw : 2 ≤ w) :
    (Graph (instanceOf R m w k)).comap (label (r := R.length) (m := m) (w := w)) =
      network (options R m w) := by
  ext x y
  rw [comap_adj, Graph, edgeGraph, fromRel_adj]
  change label x ≠ label y ∧ ((idx x, idx y) ∈ wires R w ++ blocks R.length m w ∨
    (idx y, idx x) ∈ wires R w ++ blocks R.length m w) ↔ _
  simp only [ne_eq, Equiv.apply_eq_iff_eq, List.mem_append, mem_wires hv hw, mem_blocks,
    Prod.mk.injEq, idx_eq]
  cases x <;> cases y <;> simp [network]
  grind [Prod.ext]

private theorem editable_comap {V W : Type} (G : SimpleGraph W) (e : V ≃ W) (k : ℕ)
    (h : Editable G k) : Editable (G.comap e) k := by
  obtain ⟨H, cost, free⟩ := h
  refine ⟨H.comap e, ?_, fun p => free (p.trans ⟨Embedding.comap e.toEmbedding H⟩)⟩
  have surj : Function.Surjective (Sym2.map e) := by
    intro a
    induction a using Sym2.ind with
    | h x y => exact ⟨s(e.symm x, e.symm y), by simp⟩
  rw [edgeSet_comap, edgeSet_comap, ← Set.preimage_symmDiff,
    ← Set.ncard_image_of_injective _ (Sym2.map.injective e.injective),
    Set.image_preimage_eq _ surj]
  exact cost

private theorem encoded_network (hv : Valid R m k) (hw : 2 ≤ w) :
    WellFormed (instanceOf R m w k) ∧
    (CographEditingFeasible (instanceOf R m w k) ↔ Editable (network (options R m w)) k) := by
  refine ⟨good_instance hv hw, ?_⟩
  rw [← instance_comap hv hw]
  constructor
  · exact editable_comap _ _ _
  · intro h
    have h' := editable_comap _ label.symm k h
    rw [comap_comap, Equiv.self_comp_symm, comap_id] at h'
    exact h'

end Encoding

private def output (n : ℕ) (es : Edges) : CographEditingInstance :=
  let k := 2 * n + 3 * es.length
  instanceOf (rows n es) (3 * n) (2 * k + 3) k

private theorem output_correct {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    cographEditingDec (bitEncode (output n es)) = true ↔ ∃ c, ColProper c es := by
  let k := 2 * n + 3 * es.length
  have hv := rows_valid hb
  obtain ⟨hgood, he⟩ := encoded_network hv (w := 2 * k + 3) (by omega)
  obtain ⟨hs, hp, hu, hr⟩ := options_spec hv (w := 2 * k + 3) (by omega)
  simp only [cographEditingDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [output, and_iff_right hgood, he, ← rows_realized hb, ← hr]
  exact ⟨extract_selection hs (by dsimp [k]; omega) hp hu, extend_selection hs⟩

private abbrev Input := List Bool × GraphColoring.GraphColoringInstance

section Polynomial

open PolyRaw
variable {α : Type} [BitstringEncoding α]

private theorem poly_rows {n : α → ℕ} {es : α → Edges}
    (hn : PolyRaw fun x => List.range (n x)) (he : PolyRaw es) :
    PolyRaw (fun x => rows (n x) (es x)) := by
  unfold rows slot
  apply PolyRaw.append
  · refine listMap (f := fun _ v => (List.range 3).map fun c => (3 * v + c, 0)) hn ?_
    refine listMap (f := fun (p : α × ℕ) c => (3 * p.2 + c, 0)) (const (List.range 3)) ?_
    have hav : PolyRaw (fun p : (α × ℕ) × ℕ => p.1.2) := fst.comp snd
    exact (((const 3).natMul hav).natAdd snd).pair (const 0)
  · refine listFlatMap (f := fun _ e => (List.range 3).map fun c =>
      [(3 * e.1 + c, 1), (3 * e.2 + c, 1)]) he ?_
    refine listMap (f := fun (p : α × ℕ × ℕ) c => [(3 * p.2.1 + c, 1), (3 * p.2.2 + c, 1)])
      (const (List.range 3)) ?_
    have hv : PolyRaw (fun p : (α × ℕ × ℕ) × ℕ => p.1.2.1) := fst.comp (snd.comp fst)
    have hu : PolyRaw (fun p : (α × ℕ × ℕ) × ℕ => p.1.2.2) := fst.comp (snd.comp snd)
    exact PolyRaw.cons ((((const 3).natMul hv).natAdd snd).pair (const 1))
      (PolyRaw.singleton ((((const 3).natMul hu).natAdd snd).pair (const 1)))

private theorem poly_wires {R : α → Rows} {w : α → ℕ} (hr : PolyRaw R) (hw : PolyRaw w) :
    PolyRaw (fun x => wires (R x) (w x)) := by
  refine listFlatMap (f := fun x t => t.1.map fun p => (t.2, number (R x).length (w x) p))
    (hr.comp zipIdx) ?_
  have ht : PolyRaw (fun t : α × Edges × ℕ => t.2.1) := snd.comp fst
  refine listMap (f := fun t p => (t.2.2, number (R t.1).length (w t.1) p)) ht ?_
  have hi : PolyRaw (fun p : (α × Edges × ℕ) × ℕ × ℕ => p.1.2.2) := fst.comp (snd.comp snd)
  have ha : PolyRaw (fun p : (α × Edges × ℕ) × ℕ × ℕ => p.1.1) := fst.comp fst
  exact hi.pair ((ha.comp (hr.comp PolyRaw.length)).natAdd
    ((snd.comp snd).natAdd ((ha.comp hw).natMul (snd.comp fst))))

private theorem poly_blocks {r m w : α → ℕ} (hr : PolyRaw r) (hw : PolyRaw w)
    (hm' : PolyRaw fun x => List.range (m x)) (hw' : PolyRaw fun x => List.range (w x)) :
    PolyRaw (fun x => blocks (r x) (m x) (w x)) := by
  let emit := fun (x : α) (a i j : ℕ) =>
    if i < j then [(number (r x) (w x) (a, i), number (r x) (w x) (a, j))] else []
  refine listFlatMap (f := fun x a => (List.range (w x)).flatMap fun i =>
      (List.range (w x)).flatMap (emit x a i)) hm' ?_
  refine listFlatMap (f := fun t i => (List.range (w t.1)).flatMap (emit t.1 t.2 i))
    (fst.comp hw') ?_
  refine listFlatMap (f := fun t => emit t.1.1 t.1.2 t.2) (fst.comp (fst.comp hw')) ?_
  have hi : PolyRaw (fun p : ((α × ℕ) × ℕ) × ℕ => p.1.2) := fst.comp snd
  have hj : PolyRaw (fun p : ((α × ℕ) × ℕ) × ℕ => p.2) := snd
  have ha : PolyRaw (fun p : ((α × ℕ) × ℕ) × ℕ => w p.1.1.1 * p.1.1.2) :=
    fst.comp (fst.comp ((fst.comp hw).natMul snd))
  have hb : PolyRaw (fun p : ((α × ℕ) × ℕ) × ℕ => r p.1.1.1) := fst.comp (fst.comp (fst.comp hr))
  exact (PolyRaw.ite ((hi.pair hj).comp natLt)
    (PolyRaw.singleton ((hb.natAdd (hi.natAdd ha)).pair (hb.natAdd (hj.natAdd ha))))
    PolyRaw.nil).congr fun p => by simp [emit, number]

private theorem poly_output : PolyRaw (fun x : Input => output (4 * x.1.length) x.2.2.1) := by
  let n := fun x : Input => 4 * x.1.length
  let es := fun x : Input => x.2.2.1
  let k := fun x => 2 * n x + 3 * (es x).length
  let w := fun x => 2 * k x + 3
  have hn : PolyRaw n := (const 4).natMul (fst.comp PolyRaw.length)
  have he : PolyRaw es := snd.comp (snd.comp fst)
  have hk : PolyRaw k := ((const 2).natMul hn).natAdd ((const 3).natMul (he.comp PolyRaw.length))
  have hw : PolyRaw w := ((const 2).natMul hk).natAdd (const 3)
  have hm := (const 3).natMul hn
  have le (x : Input) : x.1.length + (es x).length ≤ (bitEncode x).length := by
    have l := length_le_encode_list x.1
    have e := length_le_encode_list (es x)
    simp only [es] at e ⊢
    rw [encode_prod x, encode_prod x.2, encode_prod x.2.2]
    simp only [List.length_append, length_delimit]
    omega
  have hr := poly_rows (hn.range (Polynomial.C 4 * Polynomial.X) (fun x => by
    have := le x; simp [n]; omega)) he
  have hr' := hr.comp PolyRaw.length
  have hm' := hm.range (Polynomial.C 12 * Polynomial.X) (fun x => by
    have := le x; simp [n]; omega)
  have hw' := hw.range (Polynomial.C 16 * Polynomial.X + Polynomial.C 3) (fun x => by
    have := le x; simp [w, k, n]; omega)
  exact (hr'.natAdd (hm.natMul hw)).pair
    (((poly_wires hr hw).append (poly_blocks hr' hw hm' hw')).pair hk)

end Polynomial

private theorem poly_input : IsPolyTime (fun x : List Bool => delimit (bitEncode x) ++ convF x) :=
  FrameLoop.polyPack MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode isPolyTime_convF

private theorem padded {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) =
      cographEditingDec (bitEncode (output (4 * (encodeE n es).length) (gad n es))) := by
  have he : es.length ≤ (edgeBits es).length := by
    clear hb
    induction es with
    | nil => exact le_rfl
    | cons e l ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega
  have hlen : n + 3 * es.length ≤ 4 * (encodeE n es).length := by
    rw [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hg := (gad_good n es n le_rfl fun e h => ⟨(hb e h).1, (hb e h).2.1⟩).2
  have good : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e h
    obtain ⟨-, ha, hb', hn, -⟩ := hg e h
    exact ⟨ha, hb', hn⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right (fun e h => ⟨(hb e h).1, (hb e h).2.1⟩),
    ← colorable_target_iff hb, output_correct (fun e h =>
      ⟨(good e h).1.trans_le hlen, (good e h).2.1.trans_le hlen, (good e h).2.2⟩)]
  exact colorable_iff_exists_colProper good

/-- **SAT reduces to COGRAPH EDITING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Liu, Wang, Guo and Chen (2012). -/
public theorem satDec_polyManyOneRed_cographEditing :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cographEditingDec := by
  obtain ⟨F, hF, h⟩ := poly_output
  refine ⟨fun x => F (delimit (bitEncode (reduceCol x)) ++ convF (reduceCol x)),
    (isPolyTime_reduceCol.comp poly_input).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  dsimp only
  rw [satDec_eq_col3Dec_reduceCol, hx, convF_encodeE]
  rw [← PolyRaw.encode_pair, h]
  exact padded hb

end MetaMathlibExt.Complexity.NPComplete.CographEditing
