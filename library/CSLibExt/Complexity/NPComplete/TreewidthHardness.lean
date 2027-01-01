/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthTreewidthMemNP
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.TreewidthCoBipartiteHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BooleanGapTwoCSP
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to TREEWIDTH

SAT reduces to TREEWIDTH OF CO-BIPARTITE GRAPHS (`satDec_polyManyOneRed_treewidthCoBipartite`).
That problem is TREEWIDTH with one more condition on the input: the complement of the graph is
bipartite. The reduction from there to TREEWIDTH keeps every input whose graph satisfies the
condition, and sends all other inputs to the empty string, which encodes no instance.

The condition can be checked in polynomial time. Give each vertex one of two labels, and allow equal
labels on two vertices only if they are equal or joined by an edge (`splitting`). Such a labelling
exists exactly when the complement is bipartite (`splitting_mem_iff`), and a theorem on Boolean
constraint instances (`boolean_gap_two_csp_mem_promise_p`) decides in polynomial time whether one
exists.

An instance writes its number of vertices in binary, so a list of all pairs of vertices can be too
long. If the edge list has length `m`, the check only uses the first `2 m + 3` vertices. This does
not change the answer. A co-bipartite graph has at most two vertices without an edge, hence at most
`2 m + 2` vertices (`le_of_isBipartite_compl`), so with more vertices both answers are negative.

The formal proof is written here. For the underlying NP-hardness result:
S. Arnborg, D. G. Corneil and A. Proskurowski, *Complexity of finding embeddings in a k-tree*,
SIAM Journal on Algebraic and Discrete Methods 8 (1987), 277-284, doi:10.1137/0608024;
H. L. Bodlaender, É. Bonnet, L. Jaffke, D. Knop, P. T. Lima, M. Milanič, S. Ordyniak, S. Pandey
and O. Suchý, *Treewidth is NP-complete on cubic graphs*, Electronic Journal of Combinatorics
32(3) (2025), #P3.36, doi:10.37236/13205 (arXiv:2301.10031), Section 2.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Treewidth

open Finset SimpleGraph
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.BooleanGapTwoCSP
open MetaMathlibExt.Complexity.KeyTheorems
open MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification
open MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### Two cliques as a constraint instance -/

section Splitting

variable {n : ℕ} {es : List (ℕ × ℕ)}

-- The label pairs allowed on `(u, v)`. The pair `(u, u)` acts as one more edge, since a vertex has
-- the same label as itself.
private def allowed (es : List (ℕ × ℕ)) (u v : ℕ) : List (ℕ × ℕ) :=
  (0, 1) :: (1, 0) :: ((u, u) :: es).flatMap fun e =>
    if decide (e.1 = u) && decide (e.2 = v) || decide (e.1 = v) && decide (e.2 = u) then
      [(0, 0), (1, 1)] else []

-- The solutions are the ways to split the graph into two cliques.
private def splitting (n : ℕ) (es : List (ℕ × ℕ)) : CSPInstance :=
  (n, 2, (List.range n).flatMap fun u => (List.range n).map fun v => (u, v, allowed es u v))

private theorem mem_allowed {a b u v : ℕ} : (a, b) ∈ allowed es u v ↔
    a < 2 ∧ b < 2 ∧ (a = b → u = v ∨ (u, v) ∈ es ∨ (v, u) ∈ es) := by
  grind [allowed]

private theorem compl_edgeGraph_adj {u v : Fin n} : (edgeGraph n es)ᶜ.Adj u v ↔
    ¬(u.val = v.val ∨ (u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) := by
  grind [edgeGraph, compl_adj, fromRel_adj]

private theorem splitting_mem_iff :
    splitting n es ∈ satisfiable_instances ↔ (edgeGraph n es)ᶜ.IsBipartite := by
  have hval (I : CSPInstance) (a : Fin I.1 → Fin I.2.1) :
      cspVal I a = 1 ↔ ∀ c ∈ I.2.2, cspConstraintSat I a c := by
    by_cases h : I.2.2 = [] <;> simp [cspVal, h, div_eq_one_iff_eq]
  have hc (c) : c ∈ (splitting n es).2.2 ↔ ∃ u < n, ∃ v < n, (u, v, allowed es u v) = c := by
    simp [splitting]
  have hwf : boolean_instance (splitting n es) := by
    refine ⟨fun c h => ?_, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := (hc c).mp h
    exact ⟨hu, hv, fun p hp => ⟨(mem_allowed.mp hp).1, (mem_allowed.mp hp).2.1⟩⟩
  refine (and_iff_right hwf).trans ⟨fun ⟨a, ha⟩ => ⟨Coloring.mk a fun {u v} huv hab => ?_⟩,
    fun ⟨a⟩ => ⟨a, (hval _ _).mpr fun c h => ?_⟩⟩
  · obtain ⟨_, _, h⟩ := (hval _ _).mp ha _ ((hc _).mpr ⟨u, u.isLt, v, v.isLt, rfl⟩)
    exact compl_edgeGraph_adj.mp huv ((mem_allowed.mp h).2.2 (congrArg Fin.val hab))
  · obtain ⟨u, hu, v, hv, rfl⟩ := (hc c).mp h
    refine ⟨hu, hv, mem_allowed.mpr ⟨Fin.isLt _, Fin.isLt _, fun hab => by_contra fun h => ?_⟩⟩
    exact a.valid (compl_edgeGraph_adj.mpr h) (Fin.ext hab)

private theorem le_of_isBipartite_compl (h : (edgeGraph n es)ᶜ.IsBipartite) :
    n ≤ 2 * es.length + 2 := by
  obtain ⟨c⟩ := h
  let L := es.map Prod.fst ++ es.map Prod.snd
  have h₁ : (univ.filter fun u : Fin n => u.val ∈ L).card ≤ L.length :=
    (card_le_card_of_injOn Fin.val (by simp [Set.MapsTo]) Fin.val_injective.injOn).trans
      L.toFinset_card_le
  -- Two vertices without an edge have different colors.
  have h₂ : (univ.filter fun u : Fin n => u.val ∉ L).card ≤ 2 := by
    refine (card_le_card_of_injOn c (t := univ) (by simp) fun u hu v _ huv => ?_).trans (by simp)
    have hL : u.val ∉ L := (mem_filter.mp hu).2
    by_contra hne
    refine c.valid (compl_edgeGraph_adj.mpr ?_) huv
    rintro (h | h | h)
    · exact hne (Fin.ext h)
    · exact hL (List.mem_append_left _ (List.mem_map_of_mem h))
    · exact hL (List.mem_append_right _ (List.mem_map_of_mem h))
  have h₃ := card_filter_add_card_filter_not (s := univ) fun u : Fin n => u.val ∈ L
  have h₄ : L.length = 2 * es.length := by simp [L, two_mul]
  rw [card_univ, Fintype.card_fin] at h₃
  omega

end Splitting

/-! ### Co-bipartite graphs in polynomial time -/

-- The number of vertices that the check uses.
private def cap (i : TreewidthInstance) : ℕ := min i.1 (2 * i.2.1.length + 3)

private def coBipartiteTest (i : TreewidthInstance) : CSPInstance := splitting (cap i) i.2.1

private theorem coBipartiteTest_mem_iff (i : TreewidthInstance) :
    coBipartiteTest i ∈ satisfiable_instances ↔ (Graph i)ᶜ.IsBipartite := by
  rw [coBipartiteTest, splitting_mem_iff, cap]
  rcases le_or_gt i.1 (2 * i.2.1.length + 3) with h | h
  · rw [min_eq_left h, Graph]
  · rw [min_eq_right h.le]
    exact iff_of_false (mt le_of_isBipartite_compl (by omega))
      (mt le_of_isBipartite_compl (by omega))

private theorem polyAllowed {α : Type} [MetaMathlibExt.BitstringEncoding α] {E : α → List (ℕ × ℕ)}
    {u v : α → ℕ} (hE : PolyRaw E) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun a => allowed (E a) (u a) (v a)) := by
  have heq {f g : α × (ℕ × ℕ) → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw (fun p => decide (f p = g p)) := (hf.pair hg).comp .natEq
  have hu' := (PolyRaw.fst (β := ℕ × ℕ)).comp hu
  have hv' := (PolyRaw.fst (β := ℕ × ℕ)).comp hv
  exact .cons (.const _) <| .cons (.const _) <| .listFlatMap (f := fun a e =>
      if decide (e.1 = u a) && decide (e.2 = v a) || decide (e.1 = v a) && decide (e.2 = u a) then
        [(0, 0), (1, 1)] else []) (.cons (hu.pair hu) hE)
    (.ite (.boolOp or (.boolOp and (heq .snd_fst hu') (heq .snd_snd hv'))
      (.boolOp and (heq .snd_fst hv') (heq .snd_snd hu'))) (.const _) .nil)

private theorem polyCoBipartiteTest : PolyRaw coBipartiteTest := by
  have he : PolyRaw (fun i : TreewidthInstance => i.2.1) := .snd_fst
  have hc : PolyRaw cap := (PolyRaw.fst.natSub (PolyRaw.fst.natSub
    (((PolyRaw.const 2).natMul (he.comp .length)).natAdd (.const 3)))).congr fun _ =>
      Nat.sub_sub_eq_min _ _
  have hr : PolyRaw (fun i => List.range (cap i)) := .range hc (2 * .X + 3) fun i => by
    have := PolyRaw.length_le_encode_list i.2.1
    simp [cap, PolyRaw.encode_prod]
    omega
  exact hc.pair ((PolyRaw.const 2).pair (.listFlatMap
    (f := fun i u => (List.range (cap i)).map fun v => (u, v, allowed i.2.1 u v)) hr
    (.listMap (h := fun p : TreewidthInstance × ℕ => List.range (cap p.1))
      (f := fun p v => (p.2, v, allowed p.1.2.1 p.2 v)) (PolyRaw.fst.comp hr)
      ((PolyRaw.fst.comp .snd).pair (PolyRaw.snd.pair
        (polyAllowed ((PolyRaw.fst.comp .fst).comp he) (PolyRaw.fst.comp .snd) .snd))))))

private theorem exists_polyRaw_isBipartite_compl : ∃ good : TreewidthInstance → Bool,
    PolyRaw good ∧ ∀ i, good i = true ↔ (Graph i)ᶜ.IsBipartite := by
  classical
  obtain ⟨S, -, hS, hmem, -⟩ := boolean_gap_two_csp_mem_promise_p
  exact ⟨fun i => if bitEncode (coBipartiteTest i) ∈ S then true else false,
    (polyCoBipartiteTest.comp ⟨bitEncode, PHCollapse.polyEncode, fun _ => rfl⟩).comp (.of_bits hS),
    fun i => by simp [hmem, coBipartiteTest_mem_iff]⟩

/-- **SAT reduces to TREEWIDTH.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Arnborg, Corneil and Proskurowski (1987); Bodlaender et al.
(2025), Section 2. -/
public theorem satDec_polyManyOneRed_treewidth :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec treewidthDec := by
  classical
  obtain ⟨good, hpoly, hgood⟩ := exists_polyRaw_isBipartite_compl
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have hdec := PolyRaw.decodeElim
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    hpoly false
  refine satDec_polyManyOneRed_treewidthCoBipartite.trans
    ⟨fun x => if (bitDecode x).elim false good then x else [],
      polyIte hdec polyId (PHCollapse.polyConst []), fun x => ?_⟩
  have hnil : bitDecode (α := TreewidthInstance) [] = none := rfl
  cases hx : bitDecode (α := TreewidthInstance) x with
  | none => simp [treewidthCoBipartiteDec, treewidthDec, hx, hnil]
  | some i =>
    by_cases hb : (Graph i)ᶜ.IsBipartite <;>
      simp [treewidthCoBipartiteDec, treewidthDec, CoBipartiteWellFormed, hx, hgood, hb, hnil]

end MetaMathlibExt.Complexity.NPComplete.Treewidth
