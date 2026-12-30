/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetBipartiteDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to INDEPENDENT DOMINATING SET on bipartite graphs

This module proves `satDec_polyManyOneRed_independentDominatingSetBipartite` by composing the
existing Karp reductions from SAT to exact-size VERTEX-COVER with a polynomial-time reduction to
INDEPENDENT DOMINATING SET on bipartite graphs.

For a graph $G$ on $\{0, \dots, n - 1\}$ with $m$ edges and target $k \le n$, set
$N = 4(n + 1)^2$. For each vertex $v < n$, introduce a three-vertex path on
$4(v + 1)$, $4(v + 1) + 2$, $4(v + 1) + 1$ with leaf $4(v + 1) + 1$. For each edge $(u, w)$ of $G$
with $u < w < n$, introduce a vertex $4((w + 1)^2 + (u + 1)) + 3$ adjacent only to $4(u + 1)$ and
$4(w + 1)$. All remaining vertices of $\{0, \dots, N - 1\}$ are isolated. Every edge connects a
vertex congruent to $0$ or $1$ modulo $4$ to one congruent to $2$ or $3$ modulo $4$, so the graph
is bipartite. Every isolated vertex must belong to any dominating set, and each leaf forces at
least one vertex from its two-vertex pair $\{4(v + 1) + 1, 4(v + 1) + 2\}$, yielding an
independent dominating set of size at most $N - 2n - m + k$ if and only if $G$ has a vertex cover
of size $k$.

The reduction and proof are derived here.

## References

- [D. G. Corneil and Y. Perl, *Clustering and domination in perfect graphs*
  (abstract)][corneil1984clustering] (not read; unverified), for the underlying NP-hardness result.
- [ISGCI, *class bipartite* (gc_69, problem Independent dominating set)][isgci_gc69].
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetBipartite

open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability

/-! ### Bipartite graph construction and combinatorics -/

private def edgeVertex (a b : ℕ) : ℕ := 4 * (b * b + a) + 3

private def wire (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  if p.1 = 0 then
    [(4 * p.2, 4 * p.2 + 2), (4 * p.2 + 1, 4 * p.2 + 2)]
  else
    [(4 * p.1, edgeVertex p.1 p.2), (4 * p.2, edgeVertex p.1 p.2)]

private def augEdges (n : ℕ) (bits : List Bool) : List (ℕ × ℕ) :=
  edgesOfBits (n + 1) (List.replicate n true ++ bits)

private def targetOrder (n : ℕ) : ℕ := 4 * (n + 1) ^ 2

private def targetBudget (k n : ℕ) (bits : List Bool) : ℕ :=
  targetOrder n - 2 * n - (edgesOfBits n bits).length + k

private abbrev target (k n : ℕ) (bits : List Bool) : IndependentDominatingSetInstance :=
  (targetOrder n, (augEdges n bits).flatMap wire, targetBudget k n bits)

private theorem markedEdges_length {es : List (ℕ × ℕ)} {bs : List Bool}
    (hl : bs.length = es.length) :
    (markedEdges es bs).length = bs.count true := by
  induction es generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons e es ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      have h' := ih (by simpa using hl)
      simp only [markedEdges] at h' ⊢
      cases b <;> simp [h']

private theorem edgesOfBits_length {n : ℕ} {bits : List Bool}
    (hl : bits.length = (pairs n).length) :
    (edgesOfBits n bits).length = bits.count true :=
  markedEdges_length hl

private theorem targetOrder_eq (n : ℕ) :
    targetOrder n = 8 * (pairs n).length + 12 * n + 4 := by
  have h := two_mul_length_pairs n
  unfold targetOrder
  cases n with
  | zero => simp at h ⊢; omega
  | succ m =>
    simp only [Nat.add_sub_cancel] at h
    have : 8 * (pairs (m + 1)).length = 4 * ((m + 1) * m) := by omega
    rw [this]
    ring

private theorem targetBudget_eq {k n : ℕ} {bits : List Bool}
    (hl : bits.length = (pairs n).length) :
    targetBudget k n bits = k + 4 + 10 * n + 7 * bits.length + bits.count false := by
  have hord := targetOrder_eq n
  have hlen := edgesOfBits_length hl
  have hcnt : ∀ l : List Bool, l.count true + l.count false = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons b bs ih => cases b <;> simp <;> omega
  have := hcnt bits
  unfold targetBudget
  omega

private theorem augEdges_eq {n : ℕ} {bits : List Bool} :
    augEdges n bits =
      (List.range n).reverse.map (fun j => (0, j + 1)) ++
        (edgesOfBits n bits).map (fun p => (p.1 + 1, p.2 + 1)) := by
  have hrev (l : List (ℕ × ℕ)) : markedEdges l (List.replicate l.length true) = l := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [markedEdges] at ih ⊢
      simp [List.replicate_succ, ih]
  have hmap (f : ℕ × ℕ → ℕ × ℕ) (es : List (ℕ × ℕ)) (bs : List Bool) :
      markedEdges (es.map f) bs = (markedEdges es bs).map f := by
    induction es generalizing bs with
    | nil => simp [markedEdges]
    | cons e es ih =>
      cases bs with
      | nil => simp [markedEdges]
      | cons b bs =>
        have h' := ih bs
        simp only [markedEdges] at h' ⊢
        cases b <;> simp [h']
  unfold augEdges edgesOfBits markedEdges
  rw [KGVerify.pairs_succ n, List.zip_append (by simp), List.filterMap_append]
  congr 1
  · simpa [markedEdges] using hrev ((List.range n).reverse.map fun j => (0, j + 1))
  · exact hmap (fun p => (p.1 + 1, p.2 + 1)) (pairs n) bits

private theorem mem_edgesOfBits_iff {n u v : ℕ} {bits : List Bool}
    (hl : bits.length = (pairs n).length) (huv : u < v) (hv : v < n) :
    (u, v) ∈ edgesOfBits n bits ↔ adjBits n bits u v = true := by
  classical
  have hfwd := (KGVerify.all_zip_pairs hl
    (fun e b => decide (b = true → adjBits n bits e.1 e.2 = true))).mpr
    (fun _ _ _ _ => decide_eq_true id)
  have hbwd := (KGVerify.all_zip_pairs hl
    (fun e b => decide (b = true → e ∈ edgesOfBits n bits))).mp (by
      rw [List.all_eq_true]
      rintro ⟨p, b⟩ hpb
      rw [decide_eq_true_eq]
      intro hb
      subst hb
      exact List.mem_filterMap.mpr ⟨(p, true), hpb, rfl⟩)
  refine ⟨fun hm => ?_, fun ha => of_decide_eq_true (hbwd u v huv hv) ha⟩
  obtain ⟨⟨p, b⟩, hpb, hsome⟩ := List.mem_filterMap.mp hm
  cases b with
  | false => cases hsome
  | true =>
    obtain rfl : p = (u, v) := Option.some.inj hsome
    exact of_decide_eq_true (List.all_eq_true.mp hfwd _ hpb) rfl

private theorem edgesOfBits_bounds {n : ℕ} {bits : List Bool} {e : ℕ × ℕ}
    (he : e ∈ edgesOfBits n bits) : e.1 < e.2 ∧ e.2 < n := by
  obtain ⟨⟨p, b⟩, hp, hb⟩ := List.mem_filterMap.mp he
  cases b with
  | false => cases hb
  | true =>
    obtain rfl : p = e := Option.some.inj hb
    exact mem_pairs.mp (List.of_mem_zip hp).1

private theorem edgesOfBits_nodup {n : ℕ} {bits : List Bool}
    (hl : bits.length = (pairs n).length) : (edgesOfBits n bits).Nodup := by
  have heq : edgesOfBits n bits = (((pairs n).zip bits).filter Prod.snd).map Prod.fst := by
    rw [edgesOfBits, markedEdges, ← List.filterMap_eq_filter, List.map_filterMap]
    congr 1; funext ⟨e, b⟩; cases b <;> rfl
  rw [heq]
  have hsub := (List.filter_sublist (l := (pairs n).zip bits) (p := Prod.snd)).map Prod.fst
  rw [List.map_fst_zip (by omega)] at hsub
  exact (pairs_nodup n).sublist hsub

private theorem edgeVertex_inj {a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : 1 ≤ a₁ ∧ a₁ < b₁) (h₂ : 1 ≤ a₂ ∧ a₂ < b₂)
    (heq : edgeVertex a₁ b₁ = edgeVertex a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hsq : b₁ * b₁ + a₁ = b₂ * b₂ + a₂ := by unfold edgeVertex at heq; omega
  have hb : b₁ = b₂ := by
    rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
    · have : (b₁ + 1) * (b₁ + 1) ≤ b₂ * b₂ := Nat.mul_le_mul hlt hlt
      nlinarith
    · rfl
    · have : (b₂ + 1) * (b₂ + 1) ≤ b₁ * b₁ := Nat.mul_le_mul hgt hgt
      nlinarith
  subst hb
  exact ⟨by omega, rfl⟩

private theorem edgeVertex_lt {a b n : ℕ} (ha : a < b) (hb : b ≤ n) :
    edgeVertex a b < targetOrder n := by
  unfold edgeVertex targetOrder
  nlinarith

private theorem mem_target_edges {k n x y : ℕ} {bits : List Bool} :
    (x, y) ∈ (target k n bits).2.1 ↔
      (∃ v < n, (x = 4 * (v + 1) ∨ x = 4 * (v + 1) + 1) ∧ y = 4 * (v + 1) + 2) ∨
      (∃ e ∈ edgesOfBits n bits,
        (x = 4 * (e.1 + 1) ∨ x = 4 * (e.2 + 1)) ∧ y = edgeVertex (e.1 + 1) (e.2 + 1)) := by
  simp only [augEdges_eq, List.flatMap_append, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_reverse, List.mem_range]
  constructor
  · rintro (⟨p, ⟨v, hv, rfl⟩, hp⟩ | ⟨p, ⟨e, he, rfl⟩, hp⟩)
    · left
      simp only [wire, ↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
      exact ⟨v, hv, by omega, by omega⟩
    · right
      simp only [wire, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false] at hp
      exact ⟨e, he, by omega, by omega⟩
  · rintro (⟨v, hv, hx, hy⟩ | ⟨e, he, hx, hy⟩)
    · left
      refine ⟨(0, v + 1), ⟨v, hv, rfl⟩, ?_⟩
      simp only [wire, ↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      omega
    · right
      refine ⟨(e.1 + 1, e.2 + 1), ⟨e, he, rfl⟩, ?_⟩
      simp only [wire, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false]
      omega

private theorem edge_shape {k n x y : ℕ} {bits : List Bool}
    (h : (x, y) ∈ (target k n bits).2.1) :
    x < y ∧ y < targetOrder n ∧ x % 4 < 2 ∧ 2 ≤ y % 4 := by
  rcases mem_target_edges.mp h with ⟨v, hv, hx, hy⟩ | ⟨e, he, hx, hy⟩
  · refine ⟨by omega, ?_, by omega, by omega⟩
    unfold targetOrder
    nlinarith
  · obtain ⟨h12, h2n⟩ := edgesOfBits_bounds he
    have hlt := edgeVertex_lt (a := e.1 + 1) (b := e.2 + 1) (n := n) (by omega) (by omega)
    refine ⟨?_, hy ▸ hlt, by omega, by rw [hy]; unfold edgeVertex; omega⟩
    rw [hy]
    unfold edgeVertex
    rcases hx with rfl | rfl <;> nlinarith

private theorem wellFormed_target {k n : ℕ} {bits : List Bool}
    (hl : bits.length = (pairs n).length) :
    DominatingSetBipartite.WellFormed (target k n bits) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change ((augEdges n bits).flatMap wire).Nodup
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro p hp
      have hb := edgesOfBits_bounds hp
      unfold wire
      split_ifs with h0
      · simp
      · simp only [List.nodup_cons, List.mem_singleton, Prod.mk.injEq, List.nodup_nil, and_true]
        exact ⟨by omega, by simp⟩
    · refine (edgesOfBits_nodup (by
        rw [List.length_append, List.length_replicate, hl, length_pairs_succ]; omega)).imp_of_mem ?_
      intro p q hp hq hpq
      have hbp := edgesOfBits_bounds hp
      have hbq := edgesOfBits_bounds hq
      change List.Disjoint (wire p) (wire q)
      rw [List.disjoint_left]
      intro e hep heq
      unfold wire at hep heq
      split_ifs at hep heq with hp0 hq0
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hep heq
        rcases hep with rfl | rfl <;> rcases heq with h | h <;>
          simp only [Prod.mk.injEq] at h <;>
          exact hpq (Prod.ext (by omega) (by omega))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hep heq
        rcases hep with rfl | rfl <;> rcases heq with h | h <;>
          simp only [Prod.mk.injEq, edgeVertex] at h <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hep heq
        rcases hep with rfl | rfl <;> rcases heq with h | h <;>
          simp only [Prod.mk.injEq, edgeVertex] at h <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hep heq
        have hev : edgeVertex p.1 p.2 = edgeVertex q.1 q.2 := by
          rcases hep with rfl | rfl <;> rcases heq with h | h <;>
            exact (Prod.mk.inj h).2
        obtain ⟨h1, h2⟩ := edgeVertex_inj ⟨by omega, hbp.1⟩ ⟨by omega, hbq.1⟩ hev
        exact hpq (Prod.ext h1 h2)
  · rintro ⟨x, y⟩ hm
    obtain ⟨hxy, hyn, _, _⟩ := edge_shape hm
    exact ⟨hxy.trans hyn, hyn, hxy.ne, fun hr => hxy.not_gt (edge_shape hr).1⟩
  · refine ⟨SimpleGraph.Coloring.mk (fun v => if v.val % 4 < 2 then 0 else 1) ?_⟩
    intro u v hadj
    obtain ⟨_, hm | hm⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hadj
    · obtain ⟨_, _, hx, hy⟩ := edge_shape hm
      simp [hx, Nat.not_lt.mpr hy]
    · obtain ⟨_, _, hx, hy⟩ := edge_shape hm
      simp [hx, Nat.not_lt.mpr hy]
  · change 0 < targetBudget k n bits
    rw [targetBudget_eq hl]
    omega

private theorem adj_target_iff {k n : ℕ} {bits : List Bool} {u v : Fin (targetOrder n)} :
    (Graph (target k n bits)).Adj u v ↔
      (u.val, v.val) ∈ (target k n bits).2.1 ∨ (v.val, u.val) ∈ (target k n bits).2.1 := by
  change (SimpleGraph.fromRel _).Adj u v ↔ _
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  intro heq
  rcases h with h | h
  · exact (edge_shape h).1.ne (congrArg Fin.val heq)
  · exact (edge_shape h).1.ne (congrArg Fin.val heq.symm)

private def isActive (n : ℕ) (bits : List Bool) (x : ℕ) : Prop :=
  (∃ v < n, x = 4 * (v + 1) ∨ x = 4 * (v + 1) + 1 ∨ x = 4 * (v + 1) + 2) ∨
  (∃ e ∈ edgesOfBits n bits, x = edgeVertex (e.1 + 1) (e.2 + 1))

open Classical in
private theorem card_active {n : ℕ} {bits : List Bool}
    (hl : bits.length = (pairs n).length) :
    (Finset.univ.filter (fun x : Fin (targetOrder n) =>
      isActive n bits x.val)).card = 3 * n + (edgesOfBits n bits).length := by
  have hlt4 (v : ℕ) (hv : v < n) (c : ℕ) (hc : c < 3) : 4 * (v + 1) + c < targetOrder n := by
    unfold targetOrder; nlinarith
  let V0 : Finset (Fin (targetOrder n)) :=
    (Finset.univ : Finset (Fin n)).image fun v => ⟨4 * (v.val + 1), hlt4 v.val v.isLt 0 (by decide)⟩
  let V1 : Finset (Fin (targetOrder n)) :=
    (Finset.univ : Finset (Fin n)).image fun v =>
      ⟨4 * (v.val + 1) + 1, hlt4 v.val v.isLt 1 (by decide)⟩
  let V2 : Finset (Fin (targetOrder n)) :=
    (Finset.univ : Finset (Fin n)).image fun v =>
      ⟨4 * (v.val + 1) + 2, hlt4 v.val v.isLt 2 (by decide)⟩
  let VE : Finset (Fin (targetOrder n)) :=
    (edgesOfBits n bits).toFinset.attach.image fun ⟨e, he⟩ =>
      have hb := edgesOfBits_bounds (List.mem_toFinset.mp he)
      ⟨edgeVertex (e.1 + 1) (e.2 + 1), edgeVertex_lt (by omega) (by omega)⟩
  have hV0 : V0.card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simp at h; omega)),
      Finset.card_univ, Fintype.card_fin]
  have hV1 : V1.card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simp at h; omega)),
      Finset.card_univ, Fintype.card_fin]
  have hV2 : V2.card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simp at h; omega)),
      Finset.card_univ, Fintype.card_fin]
  have hVE : VE.card = (edgesOfBits n bits).length := by
    rw [Finset.card_image_of_injective, Finset.card_attach,
      List.toFinset_card_of_nodup (edgesOfBits_nodup hl)]
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have ha' := edgesOfBits_bounds (List.mem_toFinset.mp ha)
    have hb' := edgesOfBits_bounds (List.mem_toFinset.mp hb)
    have hv : edgeVertex (a.1 + 1) (a.2 + 1) = edgeVertex (b.1 + 1) (b.2 + 1) := by
      simpa using congrArg Fin.val h
    obtain ⟨h1, h2⟩ := edgeVertex_inj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hv
    exact Subtype.ext (show a = b from Prod.ext (by omega) (by omega))
  have hmod {x : Fin (targetOrder n)} :
      (x ∈ V0 → x.val % 4 = 0) ∧ (x ∈ V1 → x.val % 4 = 1) ∧
      (x ∈ V2 → x.val % 4 = 2) ∧ (x ∈ VE → x.val % 4 = 3) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hx; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; dsimp; omega
    · intro hx; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; dsimp; omega
    · intro hx; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; dsimp; omega
    · intro hx; obtain ⟨⟨e, _⟩, _, rfl⟩ := Finset.mem_image.mp hx; dsimp [edgeVertex]; omega
  have heq : Finset.univ.filter (fun x : Fin (targetOrder n) => isActive n bits x.val) =
      V0 ∪ V1 ∪ V2 ∪ VE := by
    ext x
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_union, isActive, V0, V1, V2,
      VE, Finset.mem_image, Finset.mem_attach, Subtype.exists, List.mem_toFinset]
    constructor
    · rintro (⟨v, hv, hxv | hxv | hxv⟩ | ⟨e, he, h⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨⟨v, hv⟩, Fin.ext hxv.symm⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨v, hv⟩, Fin.ext hxv.symm⟩))
      · exact Or.inl (Or.inr ⟨⟨v, hv⟩, Fin.ext hxv.symm⟩)
      · exact Or.inr ⟨e, he, Fin.ext h.symm⟩
    · rintro (((⟨v, h⟩ | ⟨v, h⟩) | ⟨v, h⟩) | ⟨e, he, h⟩)
      · exact Or.inl ⟨v.val, v.isLt, Or.inl (congrArg Fin.val h).symm⟩
      · exact Or.inl ⟨v.val, v.isLt, Or.inr (Or.inl (congrArg Fin.val h).symm)⟩
      · exact Or.inl ⟨v.val, v.isLt, Or.inr (Or.inr (congrArg Fin.val h).symm)⟩
      · exact Or.inr ⟨e, he, (congrArg Fin.val h).symm⟩
  rw [heq]
  have d01 : Disjoint V0 V1 := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := hmod.1 h0; have := hmod.2.1 h1; omega
  have d012 : Disjoint (V0 ∪ V1) V2 := Finset.disjoint_left.mpr fun x h01 h2 => by
    have := hmod.2.2.1 h2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := hmod.1 h0; omega
    · have := hmod.2.1 h1; omega
  have d012E : Disjoint (V0 ∪ V1 ∪ V2) VE := Finset.disjoint_left.mpr fun x h012 hE => by
    have := hmod.2.2.2 hE
    rcases Finset.mem_union.mp h012 with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · have := hmod.1 h0; omega
      · have := hmod.2.1 h1; omega
    · have := hmod.2.2.1 h2; omega
  rw [Finset.card_union_of_disjoint d012E, Finset.card_union_of_disjoint d012,
    Finset.card_union_of_disjoint d01, hV0, hV1, hV2, hVE]
  omega

private theorem active_le_targetOrder {n : ℕ} {bits : List Bool}
    (hl : bits.length = (pairs n).length) :
    3 * n + (edgesOfBits n bits).length ≤ targetOrder n := by
  have hle : (edgesOfBits n bits).length ≤ (pairs n).length := by
    rw [edgesOfBits_length hl, ← hl]
    exact List.count_le_length
  rw [targetOrder_eq n]
  omega

private theorem cover_iff_feasible {k n : ℕ} {bits : List Bool}
    (hl : bits.length = (pairs n).length) (hk : k ≤ n) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover ↑s) ↔
      IndependentDominatingSetFeasible (target k n bits) := by
  classical
  have hlt4 (v : ℕ) (hv : v < n) (c : ℕ) (hc : c < 3) : 4 * (v + 1) + c < targetOrder n := by
    unfold targetOrder; nlinarith
  let act : Finset (Fin (targetOrder n)) :=
    Finset.univ.filter fun x => isActive n bits x.val
  let iso : Finset (Fin (targetOrder n)) := Finset.univ \ act
  have hiso_card : iso.card = targetOrder n - (3 * n + (edgesOfBits n bits).length) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ act), Finset.card_univ, Fintype.card_fin,
      card_active hl]
  have hle_ord := active_le_targetOrder hl
  constructor
  · rintro ⟨s, hs, hcov⟩
    let D0 : Finset (Fin (targetOrder n)) :=
      s.image fun v => ⟨4 * (v.val + 1), hlt4 v.val v.isLt 0 (by decide)⟩
    let D1 : Finset (Fin (targetOrder n)) :=
      s.image fun v => ⟨4 * (v.val + 1) + 1, hlt4 v.val v.isLt 1 (by decide)⟩
    let D2 : Finset (Fin (targetOrder n)) :=
      (Finset.univ \ s).image fun v => ⟨4 * (v.val + 1) + 2, hlt4 v.val v.isLt 2 (by decide)⟩
    let D : Finset (Fin (targetOrder n)) := iso ∪ D0 ∪ D1 ∪ D2
    have hD0_sub : D0 ⊆ act := fun x hx => by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨v.val, v.isLt, Or.inl rfl⟩⟩
    have hD1_sub : D1 ⊆ act := fun x hx => by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨v.val, v.isLt, Or.inr (Or.inl rfl)⟩⟩
    have hD2_sub : D2 ⊆ act := fun x hx => by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨v.val, v.isLt, Or.inr (Or.inr rfl)⟩⟩
    have hD0_card : D0.card = k := by
      rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simp at h; omega)), hs]
    have hD1_card : D1.card = k := by
      rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simp at h; omega)), hs]
    have hD2_card : D2.card = n - k := by
      rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simp at h; omega)),
        Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin, hs]
    have hD_card : D.card ≤ targetBudget k n bits := by
      have h1 : D.card ≤ iso.card + D0.card + D1.card + D2.card := by
        calc D.card ≤ (iso ∪ D0 ∪ D1).card + D2.card := Finset.card_union_le _ _
          _ ≤ (iso ∪ D0).card + D1.card + D2.card := by gcongr; exact Finset.card_union_le _ _
          _ ≤ iso.card + D0.card + D1.card + D2.card := by gcongr; exact Finset.card_union_le _ _
      rw [hiso_card, hD0_card, hD1_card, hD2_card] at h1
      unfold targetBudget
      omega
    have mem_D_of_edge {x : Fin (targetOrder n)} (hact : x ∈ act) :
        x ∈ D ↔ x ∈ D0 ∨ x ∈ D1 ∨ x ∈ D2 := by
      have hni : x ∉ iso := by simp [iso, hact]
      simp [D, hni]
    refine ⟨D, hD_card, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ act
      · rcases (Finset.mem_filter.mp hx).2 with ⟨v, hv, hxv | hxv | hxv⟩ | ⟨e, he, hxe⟩
        · by_cases hvs : ⟨v, hv⟩ ∈ s
          · left
            refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
            exact Finset.mem_image.mpr ⟨⟨v, hv⟩, hvs, Fin.ext hxv.symm⟩
          · right
            refine ⟨⟨4 * (v + 1) + 2, hlt4 v hv 2 (by decide)⟩, ?_, ?_⟩
            · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨v, hv⟩, ?_, rfl⟩)
              simp [hvs]
            · rw [adj_target_iff]
              right
              exact mem_target_edges.mpr (Or.inl ⟨v, hv, Or.inl hxv, rfl⟩)
        · by_cases hvs : ⟨v, hv⟩ ∈ s
          · left
            refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            exact Finset.mem_image.mpr ⟨⟨v, hv⟩, hvs, Fin.ext hxv.symm⟩
          · right
            refine ⟨⟨4 * (v + 1) + 2, hlt4 v hv 2 (by decide)⟩, ?_, ?_⟩
            · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨v, hv⟩, ?_, rfl⟩)
              simp [hvs]
            · rw [adj_target_iff]
              right
              exact mem_target_edges.mpr (Or.inl ⟨v, hv, Or.inr hxv, rfl⟩)
        · by_cases hvs : ⟨v, hv⟩ ∈ s
          · right
            refine ⟨⟨4 * (v + 1), hlt4 v hv 0 (by decide)⟩, ?_, ?_⟩
            · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
              exact Finset.mem_image.mpr ⟨⟨v, hv⟩, hvs, rfl⟩
            · rw [adj_target_iff]
              left
              exact mem_target_edges.mpr (Or.inl ⟨v, hv, Or.inl rfl, hxv⟩)
          · left
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨v, hv⟩, ?_, Fin.ext hxv.symm⟩)
            simp [hvs]
        · obtain ⟨h12, h2n⟩ := edgesOfBits_bounds he
          have hadjG : (toGraph n bits).Adj ⟨e.1, h12.trans h2n⟩ ⟨e.2, h2n⟩ :=
            ⟨fun h => h12.ne (congrArg Fin.val h),
              (mem_edgesOfBits_iff hl h12 h2n).mp he⟩
          rcases hcov hadjG with hu | hw
          · right
            refine ⟨⟨4 * (e.1 + 1), hlt4 e.1 (h12.trans h2n) 0 (by decide)⟩, ?_, ?_⟩
            · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
              exact Finset.mem_image.mpr ⟨⟨e.1, h12.trans h2n⟩, hu, rfl⟩
            · rw [adj_target_iff]
              left
              exact mem_target_edges.mpr (Or.inr ⟨e, he, Or.inl rfl, hxe⟩)
          · right
            refine ⟨⟨4 * (e.2 + 1), hlt4 e.2 h2n 0 (by decide)⟩, ?_, ?_⟩
            · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
              exact Finset.mem_image.mpr ⟨⟨e.2, h2n⟩, hw, rfl⟩
            · rw [adj_target_iff]
              left
              exact mem_target_edges.mpr (Or.inr ⟨e, he, Or.inr rfl, hxe⟩)
      · left
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    · have no_edge (u v : Fin (targetOrder n)) (hu : u ∈ D) (hv : v ∈ D)
          (he : (u.val, v.val) ∈ (target k n bits).2.1) : False := by
        rcases mem_target_edges.mp he with ⟨w, hw, hux, hvy⟩ | ⟨e, hem, _, hvy⟩
        · have hu_act : u ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inl ⟨w, hw, hux.elim Or.inl (Or.inr ∘ Or.inl)⟩⟩
          have hv_act : v ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inl ⟨w, hw, Or.inr (Or.inr hvy)⟩⟩
          have hws : ⟨w, hw⟩ ∈ s := by
            rcases (mem_D_of_edge hu_act).mp hu with h0 | h1 | h2
            · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h0
              have hav : 4 * (a.val + 1) = u.val := by simpa using congrArg Fin.val hae
              have : a = ⟨w, hw⟩ := Fin.ext (by rcases hux with hux | hux <;> dsimp <;> omega)
              rwa [← this]
            · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h1
              have hav : 4 * (a.val + 1) + 1 = u.val := by simpa using congrArg Fin.val hae
              have : a = ⟨w, hw⟩ := Fin.ext (by rcases hux with hux | hux <;> dsimp <;> omega)
              rwa [← this]
            · obtain ⟨a, _, hae⟩ := Finset.mem_image.mp h2
              have hav : 4 * (a.val + 1) + 2 = u.val := by simpa using congrArg Fin.val hae
              rcases hux with hux | hux <;> omega
          rcases (mem_D_of_edge hv_act).mp hv with h0 | h1 | h2
          · obtain ⟨a, _, hae⟩ := Finset.mem_image.mp h0
            have hav : 4 * (a.val + 1) = v.val := by simpa using congrArg Fin.val hae
            omega
          · obtain ⟨a, _, hae⟩ := Finset.mem_image.mp h1
            have hav : 4 * (a.val + 1) + 1 = v.val := by simpa using congrArg Fin.val hae
            omega
          · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h2
            have hav : 4 * (a.val + 1) + 2 = v.val := by simpa using congrArg Fin.val hae
            have : a = ⟨w, hw⟩ := Fin.ext (by dsimp; omega)
            rw [this] at ha
            exact (Finset.mem_sdiff.mp ha).2 hws
        · have hv_act : v ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨e, hem, hvy⟩⟩
          rcases (mem_D_of_edge hv_act).mp hv with h0 | h1 | h2
          · obtain ⟨a, _, hae⟩ := Finset.mem_image.mp h0
            have := congrArg Fin.val hae; dsimp [edgeVertex] at hvy this; omega
          · obtain ⟨a, _, hae⟩ := Finset.mem_image.mp h1
            have := congrArg Fin.val hae; dsimp [edgeVertex] at hvy this; omega
          · obtain ⟨a, _, hae⟩ := Finset.mem_image.mp h2
            have := congrArg Fin.val hae; dsimp [edgeVertex] at hvy this; omega
      intro u hu v hv _ hadj
      rcases adj_target_iff.mp hadj with h | h
      · exact no_edge u v hu hv h
      · exact no_edge v u hv hu h
  · rintro ⟨D, hD_card, hdom, _⟩
    have iso_sub : iso ⊆ D := by
      intro x hx
      have hna : x ∉ act := (Finset.mem_sdiff.mp hx).2
      rcases hdom x with hm | ⟨u, _, hadj⟩
      · exact hm
      · exfalso
        apply hna
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
        rcases adj_target_iff.mp hadj with h | h
        · rcases mem_target_edges.mp h with ⟨v, hv, _, hy⟩ | ⟨e, he, _, hy⟩
          · exact Or.inl ⟨v, hv, Or.inr (Or.inr hy)⟩
          · exact Or.inr ⟨e, he, hy⟩
        · rcases mem_target_edges.mp h with ⟨v, hv, hx', _⟩ | ⟨e, he, hx', _⟩
          · exact Or.inl ⟨v, hv, hx'.elim Or.inl (Or.inr ∘ Or.inl)⟩
          · obtain ⟨h12, h2n⟩ := edgesOfBits_bounds he
            rcases hx' with hx' | hx'
            · exact Or.inl ⟨e.1, h12.trans h2n, Or.inl hx'⟩
            · exact Or.inl ⟨e.2, h2n, Or.inl hx'⟩
    let D0 := D.filter fun x => x.val % 4 = 0 ∧ x ∈ act
    let D12 := D.filter fun x => (x.val % 4 = 1 ∨ x.val % 4 = 2) ∧ x ∈ act
    let DE := D.filter fun x => x.val % 4 = 3 ∧ x ∈ act
    have hD_part : iso.card + D0.card + D12.card + DE.card ≤ D.card := by
      have hsub : iso ∪ D0 ∪ D12 ∪ DE ⊆ D :=
        Finset.union_subset
          (Finset.union_subset
            (Finset.union_subset iso_sub (Finset.filter_subset _ D))
            (Finset.filter_subset _ D))
          (Finset.filter_subset _ D)
      have d1 : Disjoint iso D0 := Finset.disjoint_left.mpr fun x hi h0 =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mp h0).2.2
      have d2 : Disjoint (iso ∪ D0) D12 := Finset.disjoint_left.mpr fun x h h12 => by
        rcases Finset.mem_union.mp h with hi | h0
        · exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mp h12).2.2
        · have := (Finset.mem_filter.mp h0).2.1
          have := (Finset.mem_filter.mp h12).2.1
          omega
      have d3 : Disjoint (iso ∪ D0 ∪ D12) DE := Finset.disjoint_left.mpr fun x h hE => by
        have h3 := (Finset.mem_filter.mp hE).2.1
        rcases Finset.mem_union.mp h with h' | h12
        · rcases Finset.mem_union.mp h' with hi | h0
          · exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mp hE).2.2
          · have := (Finset.mem_filter.mp h0).2.1; omega
        · have := (Finset.mem_filter.mp h12).2.1; omega
      calc iso.card + D0.card + D12.card + DE.card
          = (iso ∪ D0 ∪ D12 ∪ DE).card := by
            rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
              Finset.card_union_of_disjoint d1]
        _ ≤ D.card := Finset.card_le_card hsub
    have hD12_ge : n ≤ D12.card := by
      let pick (v : Fin n) : Fin (targetOrder n) :=
        if ⟨4 * (v.val + 1) + 1, hlt4 v.val v.isLt 1 (by decide)⟩ ∈ D then
          ⟨4 * (v.val + 1) + 1, hlt4 v.val v.isLt 1 (by decide)⟩
        else
          ⟨4 * (v.val + 1) + 2, hlt4 v.val v.isLt 2 (by decide)⟩
      have hmaps : ∀ v : Fin n, pick v ∈ D12 := by
        intro v
        let leaf : Fin (targetOrder n) := ⟨4 * (v.val + 1) + 1, hlt4 v.val v.isLt 1 (by decide)⟩
        by_cases hlD : leaf ∈ D
        · dsimp only [pick, D12]
          rw [ite_eq_left hlD, Finset.mem_filter]
          exact ⟨hlD, Or.inl (by dsimp [leaf]; omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inl ⟨v.val, v.isLt, Or.inr (Or.inl rfl)⟩⟩⟩
        · have hmid : ⟨4 * (v.val + 1) + 2, hlt4 v.val v.isLt 2 (by decide)⟩ ∈ D := by
            rcases hdom leaf with hm | ⟨u, hu, hadj⟩
            · exact absurd hm hlD
            · suffices u.val = 4 * (v.val + 1) + 2 by
                have : u = ⟨4 * (v.val + 1) + 2, hlt4 v.val v.isLt 2 (by decide)⟩ := Fin.ext this
                rwa [← this]
              rcases adj_target_iff.mp hadj with h | h
              · rcases mem_target_edges.mp h with ⟨w, _, _, hy⟩ | ⟨e, _, _, hy⟩
                · dsimp [leaf] at hy; omega
                · dsimp [leaf, edgeVertex] at hy; omega
              · rcases mem_target_edges.mp h with ⟨w, _, hx, hy⟩ | ⟨e, _, hx, _⟩
                · dsimp [leaf] at hx; omega
                · dsimp [leaf] at hx; omega
          dsimp only [pick, D12]
          rw [ite_eq_right hlD, Finset.mem_filter]
          exact ⟨hmid, Or.inr (by dsimp; omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inl ⟨v.val, v.isLt, Or.inr (Or.inr rfl)⟩⟩⟩
      have hinj : Function.Injective pick := by
        intro a b h
        have hv : (pick a).val / 4 = (pick b).val / 4 := congrArg (fun x : Fin _ => x.val / 4) h
        have hdiv (v : Fin n) : (pick v).val / 4 = v.val + 1 := by
          unfold pick; split_ifs <;> dsimp <;> omega
        rw [hdiv, hdiv] at hv
        exact Fin.ext (by omega)
      calc n = (Finset.univ : Finset (Fin n)).card := by simp
        _ ≤ D12.card := Finset.card_le_card_of_injOn pick (fun v _ => hmaps v)
            (fun a _ b _ h => hinj h)
    have hsum_le : D0.card + DE.card ≤ k := by
      rw [hiso_card] at hD_part
      change D.card ≤ targetBudget k n bits at hD_card
      unfold targetBudget at hD_card
      omega
    let s0 : Finset (Fin n) :=
      Finset.univ.filter fun v => ⟨4 * (v.val + 1), hlt4 v.val v.isLt 0 (by decide)⟩ ∈ D0
    let hitE := (edgesOfBits n bits).toFinset.attach.filter fun ⟨e, he⟩ =>
      have hb := edgesOfBits_bounds (List.mem_toFinset.mp he)
      ⟨edgeVertex (e.1 + 1) (e.2 + 1), edgeVertex_lt (by omega) (by omega)⟩ ∈ DE
    let sE : Finset (Fin n) := hitE.image fun ⟨e, he⟩ =>
      have hb := edgesOfBits_bounds (List.mem_toFinset.mp he)
      ⟨e.1, hb.1.trans hb.2⟩
    have hs0_le : s0.card ≤ D0.card :=
      Finset.card_le_card_of_injOn
        (fun v => ⟨4 * (v.val + 1), hlt4 v.val v.isLt 0 (by decide)⟩)
        (fun v hv => (Finset.mem_filter.mp hv).2)
        (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    have hsE_le : sE.card ≤ DE.card := by
      refine Finset.card_image_le.trans ?_
      refine Finset.card_le_card_of_injOn
        (fun x =>
          have hb := edgesOfBits_bounds (List.mem_toFinset.mp x.2)
          ⟨edgeVertex (x.1.1 + 1) (x.1.2 + 1), edgeVertex_lt (by omega) (by omega)⟩)
        (fun x hx => (Finset.mem_filter.mp hx).2) ?_
      rintro ⟨a, ha⟩ _ ⟨b, hb⟩ _ heq
      have ha' := edgesOfBits_bounds (List.mem_toFinset.mp ha)
      have hb' := edgesOfBits_bounds (List.mem_toFinset.mp hb)
      have hv : edgeVertex (a.1 + 1) (a.2 + 1) = edgeVertex (b.1 + 1) (b.2 + 1) := by
        simpa using congrArg Fin.val heq
      obtain ⟨h1, h2⟩ := edgeVertex_inj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hv
      exact Subtype.ext (show a = b from Prod.ext (by omega) (by omega))
    let s : Finset (Fin n) := s0 ∪ sE
    have hs_le : s.card ≤ k :=
      (Finset.card_union_le s0 sE).trans ((Nat.add_le_add hs0_le hsE_le).trans hsum_le)
    obtain ⟨t, hst, -, ht⟩ :=
      Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs_le (by simpa using hk)
    refine ⟨t, ht, ?_⟩
    have cover_lt (u w : Fin n) (huw : u.val < w.val) (hadj : adjBits n bits u w = true) :
        u ∈ t ∨ w ∈ t := by
      have he : (u.val, w.val) ∈ edgesOfBits n bits :=
        (mem_edgesOfBits_iff hl huw w.isLt).mpr hadj
      let ev : Fin (targetOrder n) :=
        ⟨edgeVertex (u.val + 1) (w.val + 1), edgeVertex_lt (by omega) (by omega)⟩
      rcases hdom ev with hm | ⟨z, hz, hzadj⟩
      · left
        apply hst
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨⟨(u.val, w.val), List.mem_toFinset.mpr he⟩, ?_, Fin.ext rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Finset.mem_filter.mpr ⟨hm, ?_, ?_⟩⟩
        · dsimp [ev, edgeVertex]; omega
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨(u.val, w.val), he, rfl⟩⟩
      · have hz_end : z.val = 4 * (u.val + 1) ∨ z.val = 4 * (w.val + 1) := by
          rcases adj_target_iff.mp hzadj with h | h
          · rcases mem_target_edges.mp h with ⟨_, _, _, hy⟩ | ⟨e, hem, hx, hy⟩
            · dsimp [ev, edgeVertex] at hy; omega
            · have hb := edgesOfBits_bounds hem
              dsimp [ev] at hy
              obtain ⟨h1, h2⟩ := edgeVertex_inj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hy.symm
              rcases hx with hx | hx <;> [left; right] <;> omega
          · rcases mem_target_edges.mp h with ⟨_, _, hx, _⟩ | ⟨_, _, hx, _⟩
            · dsimp [ev, edgeVertex] at hx; omega
            · dsimp [ev, edgeVertex] at hx; omega
        have add_v (a : Fin n) (ha : z.val = 4 * (a.val + 1)) : a ∈ t := by
          apply hst
          apply Finset.mem_union_left
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, by dsimp; omega, ?_⟩⟩
          · have : z = ⟨4 * (a.val + 1), hlt4 a.val a.isLt 0 (by decide)⟩ := Fin.ext ha
            rwa [← this]
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨a.val, a.isLt, Or.inl rfl⟩⟩
        exact hz_end.imp (add_v u) (add_v w)
    intro u w hadj
    rcases lt_or_gt_of_ne (fun h => hadj.1 (Fin.ext h)) with h | h
    · exact cover_lt u w h hadj.2
    · exact (cover_lt w u h (by rw [adjBits_comm]; exact hadj.2)).symm

/-! ### Polynomial-time reduction -/

private def stepHdr : Fin 3 → Bool → Fin 3 × List Bool
  | 0, b => if b then (0, [true]) else (1, [false, true])
  | 1, b => if b then (1, [true]) else (2, [false])
  | 2, _ => (2, [])

private def stepBody : Fin 3 → Bool → Fin 3 × List Bool
  | 0, b => if b then (0, []) else (1, [])
  | 1, b => if b then (1, [true]) else (2, [])
  | 2, b => (2, [b])

private def augment (x : List Bool) : List Bool :=
  scan stepHdr (fun _ => []) 0 x ++ scan stepBody (fun _ => []) 0 x

private theorem augment_encodeKG (k n : ℕ) (bits : List Bool) :
    augment (encodeKG k n bits) = encodeKG k (n + 1) (List.replicate n true ++ bits) := by
  have hHdr2 (bs : List Bool) : scan stepHdr (fun _ => []) 2 bs = [] := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [scan, stepHdr, ih]
  have hHdr1 (m : ℕ) : scan stepHdr (fun _ => []) 1 (List.replicate m true ++ false :: bits) =
      List.replicate m true ++ [false] := by
    induction m with
    | zero => simp [scan, stepHdr, hHdr2]
    | succ m ih => simp [List.replicate_succ, scan, stepHdr, ih]
  have hHdr0 (j : ℕ) : scan stepHdr (fun _ => []) 0 (encodeKG j n bits) =
      List.replicate j true ++ false :: (List.replicate (n + 1) true ++ [false]) := by
    induction j with
    | zero => simp [encodeKG, scan, stepHdr, hHdr1, List.replicate_succ]
    | succ j ih =>
      simpa [encodeKG, List.replicate_succ, scan, stepHdr] using ih
  have hBody2 (bs : List Bool) : scan stepBody (fun _ => []) 2 bs = bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [scan, stepBody, ih]
  have hBody1 (m : ℕ) : scan stepBody (fun _ => []) 1 (List.replicate m true ++ false :: bits) =
      List.replicate m true ++ bits := by
    induction m with
    | zero => simp [scan, stepBody, hBody2]
    | succ m ih => simp [List.replicate_succ, scan, stepBody, ih]
  have hBody0 (j : ℕ) : scan stepBody (fun _ => []) 0 (encodeKG j n bits) =
      List.replicate n true ++ bits := by
    induction j with
    | zero => simp [encodeKG, scan, stepBody, hBody1]
    | succ j ih => simpa [encodeKG, List.replicate_succ, scan, stepBody] using ih
  unfold augment
  rw [hHdr0, hBody0]
  simp [encodeKG, List.append_assoc]

private def stepVerts : Fin 3 → Bool → Fin 3 × List Bool
  | 0, b => if b then (0, []) else (1, List.replicate 4 true)
  | 1, b => if b then (1, List.replicate 12 true) else (2, [])
  | 2, _ => (2, List.replicate 8 true)

private def countVerts : List Bool → List Bool :=
  scan stepVerts (fun _ => []) 0

private theorem countVerts_encodeKG (k n : ℕ) (bits : List Bool) :
    countVerts (encodeKG k n bits) = List.replicate (8 * bits.length + 12 * n + 4) true := by
  have h2 (bs : List Bool) : scan stepVerts (fun _ => []) 2 bs =
      List.replicate (8 * bs.length) true := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [scan, stepVerts, ih, List.length_cons, ← List.replicate_add]
      congr 1; omega
  have h1 (m : ℕ) : scan stepVerts (fun _ => []) 1 (List.replicate m true ++ false :: bits) =
      List.replicate (12 * m + 8 * bits.length) true := by
    induction m with
    | zero => simp [scan, stepVerts, h2]
    | succ m ih =>
      rw [List.replicate_succ, List.cons_append, scan, stepVerts]
      simp only [↓reduceIte, ih]
      rw [← List.replicate_add, show 12 + (12 * m + 8 * bits.length) =
        12 * (m + 1) + 8 * bits.length by omega]
  have h0 (j : ℕ) : scan stepVerts (fun _ => []) 0 (encodeKG j n bits) =
      List.replicate (8 * bits.length + 12 * n + 4) true := by
    induction j with
    | zero =>
      simp only [encodeKG, List.replicate_zero, List.nil_append, scan, stepVerts,
        Bool.false_eq_true, ↓reduceIte, h1]
      rw [← List.replicate_add, show 4 + (12 * n + 8 * bits.length) =
        8 * bits.length + 12 * n + 4 by omega]
    | succ j ih => simpa [encodeKG, List.replicate_succ, scan, stepVerts] using ih
  exact h0 k

private def stepBudget : Fin 3 → Bool → Fin 3 × List Bool
  | 0, b => if b then (0, [true]) else (1, List.replicate 4 true)
  | 1, b => if b then (1, List.replicate 10 true) else (2, [])
  | 2, b => (2, List.replicate (if b then 7 else 8) true)

private def countBudget : List Bool → List Bool :=
  scan stepBudget (fun _ => []) 0

private theorem countBudget_encodeKG (k n : ℕ) (bits : List Bool) :
    countBudget (encodeKG k n bits) =
      List.replicate (k + 4 + 10 * n + 7 * bits.length + bits.count false) true := by
  have h2 (bs : List Bool) : scan stepBudget (fun _ => []) 2 bs =
      List.replicate (7 * bs.length + bs.count false) true := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      cases b <;>
        simp only [scan, stepBudget, ih, List.length_cons, List.count_cons, ← List.replicate_add,
          beq_self_eq_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, beq_iff_eq] <;>
        (congr 1; omega)
  have h1 (m : ℕ) : scan stepBudget (fun _ => []) 1 (List.replicate m true ++ false :: bits) =
      List.replicate (10 * m + 7 * bits.length + bits.count false) true := by
    induction m with
    | zero => simp [scan, stepBudget, h2]
    | succ m ih =>
      rw [List.replicate_succ, List.cons_append, scan, stepBudget]
      simp only [↓reduceIte, ih]
      rw [← List.replicate_add, show 10 + (10 * m + 7 * bits.length + bits.count false) =
        10 * (m + 1) + 7 * bits.length + bits.count false by omega]
  have h0 (j : ℕ) : scan stepBudget (fun _ => []) 0 (encodeKG j n bits) =
      List.replicate (j + 4 + 10 * n + 7 * bits.length + bits.count false) true := by
    induction j with
    | zero =>
      simp only [encodeKG, List.replicate_zero, List.nil_append, scan, stepBudget,
        Bool.false_eq_true, ↓reduceIte, h1]
      rw [← List.replicate_add, show 4 + (10 * n + 7 * bits.length + bits.count false) =
        0 + 4 + 10 * n + 7 * bits.length + bits.count false by omega]
    | succ j ih =>
      rw [encodeKG, List.replicate_succ, List.cons_append, scan, stepBudget]
      simp only [↓reduceIte, List.singleton_append]
      change true :: scan stepBudget (fun _ => []) 0 (encodeKG j n bits) = _
      rw [ih, show j + 1 + 4 + 10 * n + 7 * bits.length + bits.count false =
        (j + 4 + 10 * n + 7 * bits.length + bits.count false) + 1 by omega, List.replicate_succ]
  exact h0 k

private def unaryToBin (u : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (cliqueToDensest (u ++ [false, false]))))

private theorem polyUnaryToBin : IsPolyTime unaryToBin :=
  ((polyAppend (polyDecode polyEncode) (polyConst [false, false])).comp
    isPolyTime_cliqueToDensest).comp (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame))

private theorem unaryToBin_replicate (m : ℕ) :
    unaryToBin (List.replicate m true) = encodeNat m := by
  have hkg : List.replicate m true ++ [false, false] = encodeKG m 0 [] := rfl
  have hd : cliqueToDensest (encodeKG m 0 []) =
      delimit (encodeNat 0) ++ (delimit (bitEncode (edgesOfBits 0 [])) ++
        (delimit (encodeNat m) ++ encodeNat (m.choose 2))) := by
    rw [cliqueToDensest, decodeKG_eq_some_iff.mpr rfl]
    rfl
  simp only [unaryToBin, hkg, hd, firstFrame_delimit, afterFrame_delimit]

private def edgeCode (u v : List Bool) : List Bool :=
  delimit (delimit u ++ v)

private def emitPair (p : List Bool) : List Bool :=
  let a := firstFrame p
  let b := afterFrame p
  if a.isEmpty then
    edgeCode (false :: false :: b) (false :: true :: b) ++
      edgeCode (true :: false :: b) (false :: true :: b)
  else
    let e := true :: true :: encodeNat (decodeNat b * decodeNat b + decodeNat a)
    edgeCode (false :: false :: a) e ++ edgeCode (false :: false :: b) e

private theorem polyEmitPair : IsPolyTime emitPair := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hMul : IsPolyTime fun p =>
      encodeNat (decodeNat (afterFrame p) * decodeNat (afterFrame p)) :=
    polyEncodeMul hA hA
  have hSum : IsPolyTime fun p =>
      encodeNat (decodeNat (afterFrame p) * decodeNat (afterFrame p) +
        decodeNat (firstFrame p)) := by
    simpa only [decode_encodeNat] using polyEncodeAdd hMul hF
  have hE := polyAppend (polyConst [true, true]) hSum
  have hA0 := polyAppend (polyConst [false, false]) hF
  have hB0 := polyAppend (polyConst [false, false]) hA
  have hB1 := polyAppend (polyConst [true, false]) hA
  have hB2 := polyAppend (polyConst [false, true]) hA
  have mkEdge {u v : List Bool → List Bool} (hu : IsPolyTime u) (hv : IsPolyTime v) :
      IsPolyTime fun p => edgeCode (u p) (v p) :=
    (polyPack hu hv).comp polyDelimit
  exact polyIte (hF.comp polyIsEmpty)
    (polyAppend (mkEdge hB0 hB2) (mkEdge hB1 hB2))
    (polyAppend (mkEdge hA0 hE) (mkEdge hB0 hE))

private theorem emitPair_length (p : List Bool) : (emitPair p).length ≤ 12 * p.length + 42 := by
  have hfr := length_frames p
  have hdec (w : List Bool) : decodeNat w < 2 ^ (w.length + 1) := by
    have h1 : (decodeNat w).size ≤ w.length + 1 := by
      have hn := Cslib.Complexity.FramedCNF.length_normalizeNat_le w
      rwa [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
        MetaMathlibExt.BinaryNatEncoding.length_encodeNat] at hn
    exact (Nat.lt_size_self (decodeNat w)).trans_le (Nat.pow_le_pow_right (by decide) h1)
  have hlen_edge (u v : List Bool) : (edgeCode u v).length = 4 * u.length + 2 * v.length + 3 := by
    simp only [edgeCode, List.length_append, length_delimit]
    omega
  unfold emitPair
  dsimp only
  split_ifs
  · rw [List.length_append, hlen_edge, hlen_edge]
    simp only [List.length_cons]
    omega
  · have ha := hdec (firstFrame p)
    have hb := hdec (afterFrame p)
    have hlt : decodeNat (afterFrame p) * decodeNat (afterFrame p) + decodeNat (firstFrame p) <
        2 ^ (2 * (afterFrame p).length + (firstFrame p).length + 3) := by
      have h1 : decodeNat (afterFrame p) * decodeNat (afterFrame p) <
          2 ^ (2 * (afterFrame p).length + 2) := by
        have hmul := Nat.mul_lt_mul'' hb hb
        rwa [← pow_add, show (afterFrame p).length + 1 + ((afterFrame p).length + 1) =
          2 * (afterFrame p).length + 2 by omega] at hmul
      have h2 : 2 ^ (2 * (afterFrame p).length + 2) ≤
          2 ^ (2 * (afterFrame p).length + (firstFrame p).length + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ ((firstFrame p).length + 1) ≤
          2 ^ (2 * (afterFrame p).length + (firstFrame p).length + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ, mul_two]
      omega
    have hsize : (encodeNat (decodeNat (afterFrame p) * decodeNat (afterFrame p) +
        decodeNat (firstFrame p))).length ≤
        2 * (afterFrame p).length + (firstFrame p).length + 3 := by
      rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat, Nat.size_le]
      exact hlt
    rw [List.length_append, hlen_edge, hlen_edge]
    simp only [List.length_cons]
    omega

private theorem emitPair_bitEncode (p : ℕ × ℕ) (hb : 0 < p.2) :
    emitPair (bitEncode p) = bitEncode (wire p) := by
  have h40 (m : ℕ) (hm : 0 < m) : false :: false :: encodeNat m = encodeNat (4 * m) := by
    rw [show 4 * m = 2 * (2 * m) by omega, Emit3.encodeNat_bit0 _ (by omega),
      Emit3.encodeNat_bit0 _ hm]
  have h41 (m : ℕ) (hm : 0 < m) : true :: false :: encodeNat m = encodeNat (4 * m + 1) := by
    rw [show 4 * m + 1 = 2 * (2 * m) + 1 by omega, Emit3.encodeNat_bit1,
      Emit3.encodeNat_bit0 _ hm]
  have h42 (m : ℕ) : false :: true :: encodeNat m = encodeNat (4 * m + 2) := by
    rw [show 4 * m + 2 = 2 * (2 * m + 1) by omega, Emit3.encodeNat_bit0 _ (by omega),
      Emit3.encodeNat_bit1]
  have h43 (m : ℕ) : true :: true :: encodeNat m = encodeNat (4 * m + 3) := by
    rw [show 4 * m + 3 = 2 * (2 * m + 1) + 1 by omega, Emit3.encodeNat_bit1, Emit3.encodeNat_bit1]
  have htwo (e₁ e₂ : ℕ × ℕ) :
      edgeCode (encodeNat e₁.1) (encodeNat e₁.2) ++ edgeCode (encodeNat e₂.1) (encodeNat e₂.2) =
        bitEncode [e₁, e₂] := by
    rw [bitEncode_cons, bitEncode_cons]
    change edgeCode (encodeNat e₁.1) (encodeNat e₁.2) ++
        edgeCode (encodeNat e₂.1) (encodeNat e₂.2) =
      edgeCode (encodeNat e₁.1) (encodeNat e₁.2) ++
        (edgeCode (encodeNat e₂.1) (encodeNat e₂.2) ++ [])
    simp
  have hp : bitEncode p = delimit (encodeNat p.1) ++ encodeNat p.2 := rfl
  rw [hp]
  simp only [emitPair, firstFrame_delimit, afterFrame_delimit]
  by_cases ha : p.1 = 0
  · simp only [ha, wire, ↓reduceIte, h40 _ hb, h41 _ hb, h42]
    exact htwo (4 * p.2, 4 * p.2 + 2) (4 * p.2 + 1, 4 * p.2 + 2)
  · have hne : encodeNat p.1 ≠ [] := fun h => ha (Emit3.encodeNat_eq_nil.mp h)
    have he : (encodeNat p.1).isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
    simp only [he, Bool.false_eq_true, ↓reduceIte, wire, ha, decode_encodeNat,
      h40 _ (Nat.pos_of_ne_zero ha), h40 _ hb, h43]
    exact htwo (4 * p.1, edgeVertex p.1 p.2) (4 * p.2, edgeVertex p.1 p.2)

private def pack3 (r acc : List Bool) : List Bool :=
  delimit (delimit (delimit r)) ++ acc

private def mapStep (s : List Bool) : List Bool :=
  let r := firstFrame (firstFrame (firstFrame s))
  if r.isEmpty then s
  else pack3 (afterFrame r) (afterFrame s ++ emitPair (firstFrame r))

private theorem polyMapStep : IsPolyTime mapStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hR := (hF.comp hF).comp hF
  have hid : IsPolyTime (fun s : List Bool => s) := polyDecode polyEncode
  exact polyIte (hR.comp polyIsEmpty) hid
    (polyPack (((hR.comp hA).comp polyDelimit).comp polyDelimit)
      (polyAppend hA ((hR.comp hF).comp polyEmitPair)))

private theorem mapStep_length (s : List Bool) : (mapStep s).length ≤ s.length + 49 := by
  have h1 := length_frames s
  have h2 := length_frames (firstFrame s)
  have h3 := length_frames (firstFrame (firstFrame s))
  have h4 := length_frames (firstFrame (firstFrame (firstFrame s)))
  have h5 := emitPair_length (firstFrame (firstFrame (firstFrame (firstFrame s))))
  unfold mapStep
  dsimp only
  split_ifs
  · omega
  · simp only [pack3, List.length_append, length_delimit]
    omega

private def expandEdges (x : List Bool) : List Bool :=
  let s := pack3 x []
  afterFrame (mapStep^[(bitEncode s).length + 1] s)

private theorem polyExpandEdges : IsPolyTime expandEdges := by
  have hi : IsPolyTime fun x => pack3 x [] :=
    polyPack (polyDelimit.comp polyDelimit) (polyConst [])
  have hit := polyMapStep.iterate 147 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := mapStep_length s
    omega
  exact (hi.comp hit).comp polyAfterFrame

private theorem expandEdges_bitEncode (ps : List (ℕ × ℕ)) (hp : ∀ p ∈ ps, 0 < p.2) :
    expandEdges (bitEncode ps) = bitEncode (ps.flatMap wire) := by
  have hfirst (r acc : List Bool) :
      firstFrame (firstFrame (firstFrame (pack3 r acc))) = r := by
    have hf (w : List Bool) : firstFrame (delimit w) = w := by
      simpa using firstFrame_delimit w []
    simp only [pack3, firstFrame_delimit, hf]
  have run (qs : List (ℕ × ℕ)) (hq : ∀ p ∈ qs, 0 < p.2) (acc : List Bool) (t : ℕ)
      (ht : qs.length ≤ t) :
      mapStep^[t] (pack3 (bitEncode qs) acc) = pack3 [] (acc ++ bitEncode (qs.flatMap wire)) := by
    induction qs generalizing acc t with
    | nil =>
      have hfix : mapStep (pack3 [] acc) = pack3 [] acc := by
        simp [mapStep, hfirst]
      have hnil : bitEncode ([] : List (ℕ × ℕ)) = [] := rfl
      simp only [List.flatMap_nil, hnil, List.append_nil]
      exact Function.iterate_fixed hfix t
    | cons p qs ih =>
      cases t with
      | zero => simp at ht
      | succ t =>
        have hne : (bitEncode (p :: qs)).isEmpty = false := by
          rw [bitEncode_cons, List.isEmpty_eq_false_iff]
          intro h
          have hlen := congrArg List.length h
          simp only [List.length_append, length_delimit, List.length_nil] at hlen
          omega
        have hs : mapStep (pack3 (bitEncode (p :: qs)) acc) =
            pack3 (bitEncode qs) (acc ++ bitEncode (wire p)) := by
          unfold mapStep
          dsimp only
          rw [hfirst, hne]
          simp only [Bool.false_eq_true, ↓reduceIte, pack3, afterFrame_delimit]
          rw [bitEncode_cons, firstFrame_delimit, afterFrame_delimit,
            emitPair_bitEncode p (hq p (by simp))]
        rw [Function.iterate_succ_apply, hs,
          ih (fun q hq' => hq q (by simp [hq'])) _ t (by simpa using ht),
          List.flatMap_cons, bitEncode_eq_flatMap (wire p ++ _), List.flatMap_append,
          ← bitEncode_eq_flatMap, ← bitEncode_eq_flatMap, List.append_assoc]
  have hlen (qs : List (ℕ × ℕ)) : qs.length ≤ (bitEncode qs).length := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]
      omega
  unfold expandEdges
  dsimp only
  rw [run ps hp [] _ (by
    have := hlen ps
    simp only [length_bitEncode_bits, pack3, List.length_append, length_delimit]
    omega)]
  simp [pack3]

private def reduce (x : List Bool) : List Bool :=
  let c := cliqueToDensest x
  let d := cliqueToDensest (augment x)
  let mBits := firstFrame d
  let psBits := firstFrame (afterFrame d)
  let kBits := firstFrame (afterFrame (afterFrame d))
  if c.isEmpty then []
  else if decide (decodeNat kBits < decodeNat mBits) then
    delimit (unaryToBin (countVerts x)) ++
      (delimit (expandEdges psBits) ++ unaryToBin (countBudget x))
  else []

private theorem polyReduce : IsPolyTime reduce := by
  have hc := isPolyTime_cliqueToDensest
  have ha : IsPolyTime augment := polyAppend (polyScan _ _ _) (polyScan _ _ _)
  have hd := ha.comp isPolyTime_cliqueToDensest
  have hm := hd.comp polyFirstFrame
  have hps := (hd.comp polyAfterFrame).comp polyFirstFrame
  have hk := ((hd.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hV : IsPolyTime countVerts := polyScan _ _ _
  have hB : IsPolyTime countBudget := polyScan _ _ _
  exact polyIte (hc.comp polyIsEmpty) (polyConst [])
    (polyIte (polyNatLt hk hm)
      (polyPack (hV.comp polyUnaryToBin)
        (polyPack (hps.comp polyExpandEdges) (hB.comp polyUnaryToBin)))
      (polyConst []))

private theorem reduce_correct (x : List Bool) :
    vertexCoverDec x = independentDominatingSetBipartiteDec (reduce x) := by
  have hrej : independentDominatingSetBipartiteDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    have hc : cliqueToDensest x = [] := by simp [cliqueToDensest, hx]
    rw [vertexCoverDec, kgDec_of_decodeKG_eq_none hx]
    simp [reduce, hc, hrej]
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    rw [decodeKG_eq_some_iff] at hx
    subst x
    by_cases hl : bits.length = (pairs n).length
    · have hc : cliqueToDensest (encodeKG k n bits) =
          delimit (encodeNat n) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
            (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
        rw [cliqueToDensest, decodeKG_eq_some_iff.mpr rfl]
        simp only [hl, ↓reduceIte]
        rfl
      have hc_ne : (cliqueToDensest (encodeKG k n bits)).isEmpty = false := by
        rw [hc]
        apply List.isEmpty_eq_false_iff.mpr
        intro h
        have := congrArg List.length h
        simp only [List.length_append, length_delimit, List.length_nil] at this
        omega
      have hl' : (List.replicate n true ++ bits).length = (pairs (n + 1)).length := by
        rw [List.length_append, List.length_replicate, hl, length_pairs_succ]
        omega
      have hd : cliqueToDensest (augment (encodeKG k n bits)) =
          delimit (encodeNat (n + 1)) ++ (delimit (bitEncode (augEdges n bits)) ++
            (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
        rw [augment_encodeKG, cliqueToDensest, decodeKG_eq_some_iff.mpr rfl]
        simp only [hl', ↓reduceIte]
        rfl
      have hpos : ∀ p ∈ augEdges n bits, 0 < p.2 := fun p hp =>
        Nat.zero_lt_of_lt (edgesOfBits_bounds hp).1
      have hred : reduce (encodeKG k n bits) =
          if k ≤ n then bitEncode (target k n bits) else [] := by
        simp only [reduce, hc_ne, Bool.false_eq_true, ↓reduceIte, hd, firstFrame_delimit,
          afterFrame_delimit, decode_encodeNat, decide_eq_true_eq, Nat.lt_succ_iff]
        split_ifs
        · rw [countVerts_encodeKG, hl, ← targetOrder_eq, unaryToBin_replicate,
            expandEdges_bitEncode _ hpos, countBudget_encodeKG, ← targetBudget_eq hl,
            unaryToBin_replicate]
          rfl
        · rfl
      rw [hred, Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hl]
      split_ifs with hk
      · simp only [independentDominatingSetBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq,
          and_iff_right (wellFormed_target hl)]
        exact cover_iff_feasible hl hk
      · rw [hrej, Bool.false_eq_true, iff_false]
        rintro ⟨s, hs, _⟩
        have h := Finset.card_le_univ s
        rw [Fintype.card_fin] at h
        omega
    · have hc : cliqueToDensest (encodeKG k n bits) = [] := by
        rw [cliqueToDensest, decodeKG_eq_some_iff.mpr rfl]
        simp [hl]
      rw [show reduce (encodeKG k n bits) = [] by simp [reduce, hc], hrej,
        Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
      exact fun h => hl h.1

/-- **SAT reduces to INDEPENDENT DOMINATING SET on bipartite graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Corneil and Perl (1984); ISGCI (gc_69). -/
public theorem satDec_polyManyOneRed_independentDominatingSetBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentDominatingSetBipartiteDec :=
  ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetBipartite
