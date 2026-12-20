/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BiclusterEditingDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BiclusterEditingMemNP
import CSLibExt.Computability.Complexity.Karp.UnaryGraph
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PairEncodingConverter
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# From VERTEX COVER to BICLUSTER EDITING

For each vertex `i` make two columns `i, i'`. Give it `n` singleton rows `{i}` and
`n + 1` pair rows `{i, i'}`. For each edge `i < j`, give `i` a further row `{i, j}`.
Bicluster rows that intersect must coincide. Keeping the pair costs `n` edits to
singleton rows; keeping the singleton costs `n + 1` edits to pair rows. In either
case each outgoing edge costs at least one edit. Even spoiling every private row
costs strictly more than `n` plus the outdegree. Vertices spending more than this
baseline cover every edge: if both kept their pairs, its row costs at least two.

Source: the ATLAS roadmap page “SAT reduces to BICLUSTER EDITING”
(`graph/roadmap/TheoryOfComputation/np-completeness/graph-covering-and-domination/`
`bicluster-editing/sat-dec-poly-many-one-red-bicluster-edit.md`) credits the hardness result to
[N. Amit, *The bicluster graph editing problem*, M.Sc. thesis, Tel Aviv University, 2004
(Chapter 2)][amit2004bicluster] (not read; unverified). The reduction from VERTEX COVER and
the counting argument are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BiclusterEditing

open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open scoped symmDiff

private abbrev Edges := List (ℕ × ℕ)
private abbrev Bits := List Bool

/-! ### Count edits row by row -/

private def Compatible {ι : Type} {q : ℕ} (A : ι → Finset (Fin q)) : Prop :=
  ∀ i j x, x ∈ A i → x ∈ A j → A i = A j

private theorem feasible_iff_rows {ι : Type} [Fintype ι] {p q k : ℕ} {es : Edges}
    (e : ι ≃ Fin p) (A : ι → Finset (Fin q))
    (ha : ∀ i x, (e i, x) ∈ edges (p, q, es, k) ↔ x ∈ A i) :
    BiclusterEditingFeasible (p, q, es, k) ↔
      ∃ D, Compatible D ∧ (∑ i, (A i ∆ D i).card) ≤ k := by
  let E := edges (p, q, es, k)
  let rows (G : Finset (Fin p × Fin q)) (i : ι) := Finset.univ.filter fun x => (e i, x) ∈ G
  have mem (G : Finset (Fin p × Fin q)) (i : ι) (x : Fin q) :
      x ∈ rows G i ↔ (e i, x) ∈ G := by simp [rows]
  have count (G : Finset (Fin p × Fin q)) :
      (∑ i, (A i ∆ rows G i).card) = (E ∆ G).card := by
    have h (i : ι) : A i ∆ rows G i = rows (E ∆ G) i := by
      ext x
      simp only [Finset.mem_symmDiff, mem, ← ha, E]
    simp_rw [h]
    have hc : (Finset.univ.filter fun z => z ∈ E ∆ G) = E ∆ G := by ext; simp
    conv => rhs; rw [← hc, Finset.card_filter, Fintype.sum_prod_type, ← e.sum_comp]
    simp only [rows, Finset.card_filter]
  have good (G : Finset (Fin p × Fin q)) : IsBiclusterGraph G ↔ Compatible (rows G) := by
    rw [bicluster_iff_corners]
    simp only [Compatible, mem]
    constructor
    · intro h i j x hi hj
      ext y
      simp only [mem]
      exact ⟨fun hy => h _ _ _ _ hj hy hi, fun hy => h _ _ _ _ hi hy hj⟩
    · intro h u x v y hux hvy hvx
      obtain ⟨i, rfl⟩ := e.surjective u
      obtain ⟨j, rfl⟩ := e.surjective v
      exact (mem G i y).mp ((h i j x hux hvx).symm ▸ (mem G j y).mpr hvy)
  constructor
  · rintro ⟨F, hf, hg⟩
    refine ⟨rows (E ∆ F), (good _).mp hg, ?_⟩
    rw [count, symmDiff_symmDiff_cancel_left]
    exact hf
  · rintro ⟨D, hd, hk⟩
    let G := Finset.univ.filter fun z : Fin p × Fin q => z.2 ∈ D (e.symm z.1)
    have he : rows G = D := by funext i; ext; simp [mem, G]
    refine ⟨E ∆ G, ?_, ?_⟩
    · change (E ∆ G).card ≤ k
      rwa [← count, he]
    · change IsBiclusterGraph (E ∆ (E ∆ G))
      rwa [symmDiff_symmDiff_cancel_left, good, he]

/-! ### Index and serialize the rows -/

private abbrev Slot (n : ℕ) := Fin n ⊕ Fin (n + 1) ⊕ Fin n
private abbrev Row (n : ℕ) := Fin n × Slot n
private abbrev Col (n : ℕ) := Fin (n + n)
private def width (n : ℕ) := n + (n + 1 + n)

variable {n : ℕ}

private def index (n : ℕ) : Row n ≃ Fin (n * width n) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
    finSumFinEquiv)).trans finProdFinEquiv

private def mainCol (i : Fin n) : Col n := Fin.castAdd n i
private def aux (i : Fin n) : Col n := Fin.natAdd n i

private theorem apart (i j : Fin n) : mainCol i ≠ aux j := by
  intro h
  have : i.val = n + j.val := congrArg Fin.val h
  omega

private theorem inj {i j : Fin n} : mainCol i = mainCol j ↔ i = j :=
  ⟨fun h => Fin.ext (congrArg (@Fin.val (n + n)) h), congrArg _⟩

private def link (es : Edges) (i j : ℕ) : Bool := decide (i < j) && decide ((i, j) ∈ es)

private def columns (es : Edges) (r : Row n) : List (Col n) :=
  match r.2 with
  | .inl _ => [mainCol r.1]
  | .inr (.inl _) => [mainCol r.1, aux r.1]
  | .inr (.inr j) => if link es r.1 j then [mainCol r.1, mainCol j] else []

private def matrix (es : Edges) (r : Row n) := (columns es r).toFinset

private def rowList (n : ℕ) : List (Row n) :=
  (List.finRange n).product ((List.finRange n).map Sum.inl ++
    ((List.finRange (n + 1)).map (fun j => Sum.inr (.inl j)) ++
      (List.finRange n).map (fun j => Sum.inr (.inr j))))

private def wires (n : ℕ) (es : Edges) : Edges :=
  (rowList n).flatMap fun r => (columns es r).map fun x => ((index n r).val, x.val)

private def charge (es : Edges) (i j : Fin n) : ℕ := if link es i j then 1 else 0
private def base (es : Edges) (i : Fin n) := n + ∑ j, charge es i j

private def target (n k : ℕ) (es : Edges) : BiclusterEditingInstance :=
  (n * width n, n + n, wires n es, (∑ i : Fin n, base es i) + k)

private theorem wf (n k : ℕ) (es : Edges) : WellFormed (target n k es) := by
  have nd : (rowList n).Nodup := by
    refine (List.nodup_finRange n).product ?_
    refine List.Nodup.append ((List.nodup_finRange _).map Sum.inl_injective) ?_ ?_
    · refine List.Nodup.append ((List.nodup_finRange _).map
        (Sum.inr_injective.comp Sum.inl_injective)) ((List.nodup_finRange _).map
        (Sum.inr_injective.comp Sum.inr_injective)) ?_
      simp [List.disjoint_iff_ne]
    · simp [List.disjoint_iff_ne]
  constructor
  · apply List.nodup_flatMap.mpr
    constructor
    · rintro ⟨i, a | b | j⟩ _
      · simp [columns]
      · simp [columns, Fin.val_inj, apart]
      · by_cases h : link es i j
        · have hij : i ≠ j := Fin.ne_of_val_ne (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1 :
            i.val < j.val).ne
          simp [columns, h, Fin.val_inj, inj, hij]
        · simp [columns, h]
    · refine List.Pairwise.imp (fun {r s} (hrs : r ≠ s) => ?_) nd
      rw [Function.onFun, List.disjoint_iff_ne]
      simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ x _ rfl _ y _ rfl h
      exact hrs ((index n).injective (Fin.ext (Prod.mk.inj h).1))
  · intro z hz
    obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hz
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨(index n r).isLt, x.isLt⟩

private theorem mem_target (k : ℕ) (es : Edges) (r : Row n) (x : Col n) :
    (index n r, x) ∈ edges (target n k es) ↔ x ∈ matrix es r := by
  change ((index n r, x) ∈ Finset.univ.filter fun z : Fin (n * width n) × Col n =>
    (z.1.val, z.2.val) ∈ wires n es) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, wires, List.mem_flatMap,
    List.mem_map, Prod.mk.injEq, Fin.val_inj, (index n).injective.eq_iff, matrix, List.mem_toFinset]
  constructor
  · rintro ⟨s, -, y, hy, rfl, rfl⟩
    exact hy
  · intro h
    refine ⟨r, ?_, x, h, rfl, rfl⟩
    rcases r with ⟨i, a | b | j⟩ <;> simp [rowList]

/-! ### A cover gives an edit set -/

private def Covers (es : Edges) (S : Finset (Fin n)) : Prop :=
  ∀ i j : Fin n, link es i j → i ∈ S ∨ j ∈ S

private def block (S : Finset (Fin n)) (i : Fin n) : Finset (Col n) :=
  if i ∈ S then {mainCol i} else {mainCol i, aux i}

private def solution (es : Edges) (S : Finset (Fin n)) (r : Row n) : Finset (Col n) :=
  match r.2 with
  | .inl _ => if r.1 ∈ S then block S r.1 else ∅
  | .inr (.inl _) => block S r.1
  | .inr (.inr j) => if link es r.1 j then block S (if r.1 ∈ S then r.1 else j) else ∅

private theorem solution_good (es : Edges) (S : Finset (Fin n)) : Compatible (solution es S) := by
  have hb (r : Row n) (x : Col n) (h : x ∈ solution es S r) :
      ∃ i, solution es S r = block S i := by
    rcases r with ⟨i, a | b | j⟩ <;> simp only [solution] at h ⊢
    · split at h <;> simp_all
    · exact ⟨i, rfl⟩
    · split at h <;> simp_all
  intro r s x hx hy
  obtain ⟨i, hi⟩ := hb r x hx
  obtain ⟨j, hj⟩ := hb s x hy
  rw [hi] at hx ⊢
  rw [hj] at hy ⊢
  have h (k : Fin n) (hk : x ∈ block S k) : x = mainCol k ∨ x = aux k := by
    unfold block at hk
    split at hk <;> simp_all
  rcases h i hx with rfl | rfl <;> rcases h j hy with he | he
  · rw [inj.mp he]
  · exact (apart _ _ he).elim
  · exact (apart _ _ he.symm).elim
  · have hval : n + i.val = n + j.val := congrArg Fin.val he
    rw [show i = j from Fin.ext (Nat.add_left_cancel hval)]

private def cost (es : Edges) (D : Row n → Finset (Col n)) (i : Fin n) :=
  ∑ t : Slot n, (matrix es (i, t) ∆ D (i, t)).card

private theorem dropOne {a b : Col n} (h : a ≠ b) : ({a, b} ∆ ({a} : Finset (Col n))).card = 1 := by
  have : ({a, b} ∆ ({a} : Finset (Col n))) = {b} := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    grind
  rw [this, Finset.card_singleton]

private theorem distinct {es : Edges} {i j : Fin n} (h : link es i j) : mainCol i ≠ mainCol j := by
  exact fun e => (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1 : i.val < j.val).ne
    (congrArg Fin.val (inj.mp e))

private theorem solution_cost {es : Edges} {S : Finset (Fin n)} (hs : Covers es S) (i : Fin n) :
    cost es (solution es S) i = base es i + if i ∈ S then 1 else 0 := by
  have he (j : Fin n) : (matrix es (i, .inr (.inr j)) ∆
      solution es S (i, .inr (.inr j))).card = charge es i j := by
    by_cases h : link es i j
    · have hij := distinct h
      simp only [matrix, columns, solution, h, ite_true, charge]
      rw [show [mainCol i, mainCol j].toFinset = {mainCol i, mainCol j} by simp]
      by_cases hi : i ∈ S
      · simpa only [hi, ite_true, block] using dropOne hij
      · have hj := (hs i j h).resolve_left hi
        rw [ite_eq_right hi, block, ite_eq_left hj, Finset.pair_comm, dropOne hij.symm]
    · simp [matrix, columns, solution, h, charge]
  rw [cost, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp_rw [he]
  by_cases hi : i ∈ S
  · simp [matrix, columns, solution, block, hi, dropOne (apart i i), base, add_assoc,
      add_comm, add_left_comm]
  · simp [matrix, columns, solution, block, hi, base, Finset.symmDiff_def]

/-! ### Recover a cover by charging each edge to its first endpoint -/

private def Paired (D : Row n → Finset (Col n)) (i : Fin n) : Prop :=
  ∃ b : Fin (n + 1), D (i, .inr (.inl b)) = {mainCol i, aux i}

private def edgeCost (es : Edges) (D : Row n → Finset (Col n)) (i j : Fin n) :=
  (matrix es (i, .inr (.inr j)) ∆ D (i, .inr (.inr j))).card

private theorem changed {a b : Finset (Col n)} (h : b ≠ a) : 1 ≤ (a ∆ b).card :=
  Finset.card_pos.mpr (Finset.symmDiff_nonempty.mpr h.symm)

private theorem edge_eq {es : Edges} {i j : Fin n} (h : link es i j) :
    matrix es (i, .inr (.inr j)) = {mainCol i, mainCol j} := by
  simp [matrix, columns, h]

private theorem outgoing {D : Row n → Finset (Col n)} (hd : Compatible D) (es : Edges)
    {i : Fin n} {r : Row n} (h : mainCol i ∈ D r)
    (ha : ∀ j, mainCol i ≠ mainCol j → mainCol j ∉ D r) (j : Fin n) :
    charge es i j ≤ edgeCost es D i j := by
  by_cases he : link es i j
  · rw [edgeCost, edge_eq he, charge, ite_eq_left he]
    apply changed
    intro hh
    have hr := hd r (i, .inr (.inr j)) (mainCol i) h (by simp [hh])
    exact ha j (distinct he) (by rw [hr, hh]; simp)
  · simp [charge, he]

private theorem sum_changed {m : ℕ} (a : Finset (Col n)) (f : Fin m → Finset (Col n))
    (h : ∀ t, f t ≠ a) : m ≤ ∑ t, (a ∆ f t).card := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun t _ => changed (h t))

private theorem lower {D : Row n → Finset (Col n)} (hd : Compatible D) (es : Edges) (i : Fin n) :
    base es i ≤ cost es D i ∧ (cost es D i ≤ base es i → Paired D i ∧
      ∀ j, edgeCost es D i j ≤ charge es i j) := by
  let a := ∑ t : Fin n, (({mainCol i} : Finset (Col n)) ∆ D (i, .inl t)).card
  let b := ∑ t : Fin (n + 1), (({mainCol i, aux i} : Finset (Col n)) ∆ D (i, .inr (.inl t))).card
  have hc : cost es D i = a + (b + ∑ j, edgeCost es D i j) := by
    rw [cost, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [a, b, matrix, columns, edgeCost]
  have hsingle (hs : ∀ t : Fin n, D (i, .inl t) ≠ {mainCol i}) : n ≤ a :=
    sum_changed _ (fun t => D (i, .inl t)) hs
  rw [hc, base]
  by_cases hp : Paired D i
  · obtain ⟨t, ht⟩ := hp
    have ha := hsingle (by
      intro s hs
      have he := hd (i, .inl s) (i, .inr (.inl t)) (mainCol i) (by simp [hs]) (by simp [ht])
      have hm : aux i ∈ D (i, .inl s) := by rw [he, ht]; simp
      simp [hs, (apart i i).symm] at hm)
    have hle := outgoing hd es (i := i) (r := (i, .inr (.inl t))) (by simp [ht])
      (by intro j hj; simp [ht, hj.symm, apart])
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hle j
    refine ⟨by omega, fun h => ⟨⟨t, ht⟩, fun j => ?_⟩⟩
    by_contra! hlt
    have := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hle j)
      ⟨j, Finset.mem_univ _, hlt⟩
    omega
  · have hb : n + 1 ≤ b := sum_changed _ (fun t => D (i, .inr (.inl t))) (not_exists.mp hp)
    by_cases hs : ∃ t : Fin n, D (i, .inl t) = {mainCol i}
    · obtain ⟨t, ht⟩ := hs
      have hle := outgoing hd es (i := i) (r := (i, .inl t)) (by simp [ht])
        (by intro j hj; simp [ht, hj.symm])
      have := Finset.sum_le_sum (s := Finset.univ) fun j _ => hle j
      exact ⟨by omega, by omega⟩
    · have ha := hsingle (not_exists.mp hs)
      have hdeg : ∑ j, charge es i j ≤ n := by
        simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
          show charge es i j ≤ 1 by unfold charge; split <;> decide)
      exact ⟨by omega, by omega⟩

private theorem uncovered {D : Row n → Finset (Col n)} (hd : Compatible D)
    {es : Edges} {i j : Fin n} (he : link es i j) (hi : Paired D i) (hj : Paired D j) :
    1 < edgeCost es D i j := by
  let r : Row n := (i, .inr (.inr j))
  have eq (u : Fin n) (hu : Paired D u) (hx : mainCol u ∈ D r) : D r = {mainCol u, aux u} := by
    obtain ⟨t, ht⟩ := hu
    exact (hd r (u, .inr (.inl t)) _ hx (by simp [ht])).trans ht
  have hij := distinct he
  rw [edgeCost, edge_eq he, Finset.one_lt_card]
  change ∃ a ∈ ({mainCol i, mainCol j} ∆ D r), ∃ b ∈ ({mainCol i, mainCol j} ∆ D r), a ≠ b
  by_cases hx : mainCol i ∈ D r
  · rw [eq i hi hx]
    exact ⟨mainCol j, by simp [Finset.mem_symmDiff, hij.symm, apart], aux i,
      by simp [Finset.mem_symmDiff, (apart i i).symm, (apart j i).symm], apart _ _⟩
  by_cases hy : mainCol j ∈ D r
  · rw [eq j hj hy]
    exact ⟨mainCol i, by simp [Finset.mem_symmDiff, hij, apart], aux j,
      by simp [Finset.mem_symmDiff, (apart i j).symm, (apart j j).symm], apart _ _⟩
  exact ⟨mainCol i, by simp [Finset.mem_symmDiff, hx], mainCol j,
    by simp [Finset.mem_symmDiff, hy], hij⟩

private theorem feasible_target (n k : ℕ) (es : Edges) (hk : k ≤ n) :
    BiclusterEditingFeasible (target n k es) ↔
      ∃ S : Finset (Fin n), S.card = k ∧ Covers es S := by
  unfold target
  rw [feasible_iff_rows (index n) (matrix es) (mem_target k es)]
  constructor
  · rintro ⟨D, hd, hsum⟩
    rw [Fintype.sum_prod_type] at hsum
    let S := Finset.univ.filter fun i : Fin n => base es i < cost es D i
    have hsize : S.card ≤ k := by
      have h : (∑ i : Fin n, (base es i + if base es i < cost es D i then 1 else 0)) ≤
          ∑ i, cost es D i := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := (lower hd es i).1
        split <;> omega
      rw [Finset.sum_add_distrib, ← Finset.card_filter] at h
      exact Nat.le_of_add_le_add_left (h.trans hsum)
    have hcov : Covers es S := by
      intro i j he
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra! h
      obtain ⟨hi, hc⟩ := (lower hd es i).2 h.1
      have hj := ((lower hd es j).2 h.2).1
      exact (uncovered hd he hi hj).not_ge (by simpa [charge, he] using hc j)
    obtain ⟨T, hst, -, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hsize
      (by simpa using hk)
    exact ⟨T, ht, fun i j h => (hcov i j h).imp (@hst i) (@hst j)⟩
  · rintro ⟨S, hkS, hs⟩
    refine ⟨solution es S, solution_good es S, ?_⟩
    rw [Fintype.sum_prod_type]
    change ∑ i, cost es (solution es S) i ≤ _
    simp_rw [solution_cost hs]
    rw [Finset.sum_add_distrib, ← Finset.card_filter]
    simp [hkS]

open Cslib.Complexity.Karp.UnaryGraph
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect

private theorem covers_iff {bits : Bits} (hb : bits.length = (pairs n).length)
    (S : Finset (Fin n)) : Covers (edgesOfBits n bits) S ↔
      (toGraph n bits).IsVertexCover (S : Set (Fin n)) := by
  have hlink (i j : Fin n) (hij : i.val < j.val) :
      link (edgesOfBits n bits) i j ↔ adjBits n bits i j = true := by
    simp [link, hij, mem_edgesOfBits hb hij]
  constructor
  · intro h i j e
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne e.1) with hij | hji
    · exact h i j ((hlink i j hij).mpr e.2)
    · exact (h j i ((hlink j i hji).mpr e.symm.2)).symm
  · intro h i j e
    have hij : i.val < j.val := of_decide_eq_true (Bool.and_eq_true_iff.mp e).1
    exact h (v := i) (w := j) ⟨Fin.ne_of_val_ne hij.ne, (hlink i j hij).mp e⟩

/-! ### Polynomial-time generation from unary vertex counts -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private theorem polyLink {i j : Bits → ℕ} {es : Bits → Edges}
    (hi : Unary i) (hj : Unary j) (he : IsPolyTime fun x => bitEncode (es x)) :
    IsPolyTime fun x => link (es x) (i x) (j x) := by
  have hlt : IsPolyTime fun x => decide (i x < j x) := by
    simpa only [Nat.succ_le_iff] using (hi.add (Unary.const 1)).le hj
  exact IsPolyTime.combine (· && ·) hlt (polyMem hi hj he)

private theorem unarySum {m : Bits → ℕ} (hm : Unary m) {f : Bits → ℕ → ℕ}
    (hf : Unary fun x => f (afterFrame x) (firstFrame x).length) :
    Unary fun x => ∑ i : Fin (m x), f x i := by
  unfold Unary
  convert polyRange hm (f := fun x j => List.replicate (f x j) true) hf using 2 with x
  change List.replicate (∑ i : Fin (m x), f x i) true = _
  rw [Fin.sum_univ_eq_sum_range (f x) (m x)]
  induction m x with
  | zero => simp
  | succ n ih =>
    simp [Finset.sum_range_succ, List.replicate_add, ih, List.range_succ, List.flatMap_append]

private theorem polyBase {m : Bits → ℕ} {es : Bits → Edges} (hm : Unary m)
    (he : IsPolyTime fun x => bitEncode (es x)) :
    Unary fun x => ∑ i : Fin (m x), base (es x) i := by
  let f (x : Bits) (i j : ℕ) := if link (es x) i j then 1 else 0
  refine unarySum hm (f := fun x i => m x + ∑ j : Fin (m x), f x i j) (hm.lift.add ?_)
  apply unarySum hm.lift (f := fun y j => f (afterFrame y) (firstFrame y).length j)
  have hj := Unary.length polyFirstFrame
  have ht := polyLink hj.lift hj (es := fun z => es (afterFrame (afterFrame z)))
    ((polyAfterFrame.comp polyAfterFrame).comp he)
  unfold Unary
  convert polyIte ht (polyConst [true]) (polyConst []) using 2 with x
  dsimp only [f]
  split <;> rfl

private def wire (r c : ℕ) := delimit (bitEncode (r, c))

private theorem polyWire {r c : Bits → ℕ} (hr : Unary r) (hc : Unary c) :
    IsPolyTime fun x => wire (r x) (c x) := (polyPack hr.binary hc.binary).comp polyDelimit

private def emit (n : ℕ) (es : Edges) (i : ℕ) : Bits :=
  let start := width n * i
  ((List.range n).flatMap fun a => wire (a + start) i) ++
    (((List.range (n + 1)).flatMap fun b =>
      wire (n + b + start) i ++ wire (n + b + start) (n + i)) ++
    ((List.range n).flatMap fun j =>
      if link es i j then
        wire (n + (n + 1 + j) + start) i ++ wire (n + (n + 1 + j) + start) j
      else []))

private theorem encoded_wires (n : ℕ) (es : Edges) :
    bitEncode (wires n es) = (List.range n).flatMap (emit n es) := by
  have hr (m : ℕ) : (List.finRange m).map Fin.val = List.range m :=
    List.ext_getElem (by simp) fun i h₁ h₂ => by simp
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  simp only [wires, rowList, List.product, List.flatMap_assoc, List.flatMap_map,
    List.flatMap_append, ← hr, emit, columns, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, apply_ite (List.map _), apply_ite (List.flatMap _)]
  rfl

private theorem polyWires {m : Bits → ℕ} {es : Bits → Edges} (hm : Unary m)
    (he : IsPolyTime fun x => bitEncode (es x)) :
    IsPolyTime fun x => bitEncode (wires (m x) (es x)) := by
  simp_rw [encoded_wires]
  apply polyRange hm
  have hj := Unary.length polyFirstFrame
  have hi := hj.lift
  have hn := hm.lift.lift
  have hs := (hn.add ((hn.add (Unary.const 1)).add hn)).mul hi
  have hb := (hn.add hj).add hs
  have hc := (hn.add ((hn.add (Unary.const 1)).add hj)).add hs
  have ht := polyLink hi hj (es := fun z => es (afterFrame (afterFrame z)))
    ((polyAfterFrame.comp polyAfterFrame).comp he)
  unfold emit
  refine polyAppend (polyRange hm.lift ?_) (polyAppend
    (polyRange (hm.lift.add (Unary.const 1)) ?_) (polyRange hm.lift ?_))
  · exact polyWire (hj.add hs) hi
  · exact polyAppend (polyWire hb hi) (polyWire hb (hn.add hi))
  · exact polyIte ht (polyAppend (polyWire hc hi) (polyWire hc hj)) (polyConst [])

private def convertGraph (x : Bits) : Bits :=
  let k := (firstFrame (header x)).length
  let m := (firstFrame (header (afterFrame (header x)))).length
  if decide (k ≤ m) then bitEncode (target m k (sourceEdges x)) else []

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have hh : IsPolyTime header := polyScan _ _ _
  have hk := Unary.length (hh.comp polyFirstFrame)
  have hm := Unary.length (((hh.comp polyAfterFrame).comp hh).comp polyFirstFrame)
  have hp := hm.mul (hm.add ((hm.add (Unary.const 1)).add hm))
  have ht := (polyBase hm polySourceEdges).add hk
  exact polyIte (hk.le hm) (polyPack hp.binary (polyPack (hm.add hm).binary
    (polyPack (polyWires hm polySourceEdges) ht.binary))) (polyConst [])

/-! ### Composition on bit strings -/

private theorem convert_correct (k n : ℕ) (bits : Bits) (hb : bits.length = (pairs n).length) :
    vertexCoverDec (encodeKG k n bits) =
      biclusterEditingDec (convertGraph (encodeKG k n bits)) := by
  have he : convertGraph (encodeKG k n bits) =
      if k ≤ n then bitEncode (target n k (edgesOfBits n bits)) else [] := by
    simp only [convertGraph, sourceEdges, decodeKG_encodeKG, hb, ↓reduceIte, decide_eq_true_eq]
    simp only [encodeKG, header_unary, firstFrame_delimit, afterFrame_delimit,
      List.length_replicate]
  rw [he, Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  by_cases hk : k ≤ n
  · simp only [ite_eq_left hk, biclusterEditingDec, bitDecode_bitEncode, decide_eq_true_eq, wf,
      true_and, feasible_target n k _ hk, covers_iff hb]
  · rw [ite_eq_right hk, show biclusterEditingDec [] = false from rfl]
    refine ⟨fun ⟨S, hs, _⟩ => ?_, by simp⟩
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    omega

private theorem from_clique (k n : ℕ) (bits : Bits) (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) =
      biclusterEditingDec (convertGraph (isToVc (flipKG (encodeKG k n bits)))) := by
  rw [cliqueDec_eq_indSetDec_flipKG, indSetDec_eq_vertexCoverDec_isToVc]
  simp only [flipKG, decodeKG_encodeKG, isToVc]
  split
  · exact convert_correct _ _ _ (by simpa using hb)
  · exact convert_correct 1 0 [] rfl

/-- **SAT reduces to BICLUSTER EDITING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Amit (2004), Chapter 2. -/
public theorem satDec_polyManyOneRed_biclusterEditing :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec biclusterEditingDec := by
  refine ⟨convertGraph ∘ isToVc ∘ flipKG ∘ reduceClique,
    ((isPolyTime_reduceClique.comp isPolyTime_flipKG).comp isPolyTime_isToVc).comp
      polyConvertGraph, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique]
  simp only [Function.comp_apply, reduceClique]
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact from_clique 1 0 [] rfl
  | some φ => exact from_clique φ.length (occs φ).length (cliqueBits φ) (by simp [cliqueBits])

end MetaMathlibExt.Complexity.NPComplete.BiclusterEditing
