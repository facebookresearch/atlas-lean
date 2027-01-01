/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MostProbableExplanationDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# SAT reduces to MOST PROBABLE EXPLANATION

The reduction uses the 3-COLOR graph of a SAT instance. Each vertex has an independent uniform
color variable with four states representing three colors. Each edge has a check node whose
distribution is a point mass when its endpoint colors differ and uniform otherwise. A
threshold of half the product of the root probabilities distinguishes proper colorings.
Finite-state scans of the framed vertex and edge lists generate the network encoding.

Sources: S. E. Shimony, "Finding MAPs for belief networks is NP-hard", Artificial Intelligence
68 (1994), 399-410. J. D. Park and A. Darwiche, "Complexity results and approximation strategies
for MAP explanations", Journal of Artificial Intelligence Research 21 (2004), 101-133.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MostProbableExplanation

open Cslib.Complexity Cslib.Complexity.Karp Cslib.MachineLearning.GraphicalModels
open Cslib.Complexity.PolynomialEncoding StreamScan FrameMap
open BitstringEncoding

private def uniformRow : List (ℕ × ℕ) := [(1, 4), (1, 4), (1, 4), (1, 4)]

private def pointRow : List (ℕ × ℕ) := [(1, 1), (0, 1), (0, 1), (0, 1)]

private def vertexNode : Node := ([], [([], uniformRow)])

private def edgeRow (a b : Fin 4) : List ℕ × List (ℕ × ℕ) :=
  ([a.val, b.val], if a.val % 3 = b.val % 3 then uniformRow else pointRow)

private def edgeTable : List (List ℕ × List (ℕ × ℕ)) :=
  (List.finRange 4).flatMap fun a => (List.finRange 4).map (edgeRow a)

private def edgeNode (e : ℕ × ℕ) : Node := ([e.1, e.2], edgeTable)

private abbrev ofGraph (n : ℕ) (es : List (ℕ × ℕ)) : MostProbableExplanationInstance :=
  (4, List.replicate n vertexNode ++ es.map edgeNode, [], ((1, 0), 2 * 4 ^ n))

-- The input to this scan is the payload of a constraint frame. The first two fields
-- become the parent list, and the suffix giving the relation is replaced by the edge table.
private def edgeStep : Option (Bool × Bool) → Bool → Option (Bool × Bool) × List Bool
  | none, _ => (none, [])
  | some (second, true), b => (some (second, false), [true, b])
  | some (second, false), true => (some (second, true), [true, true])
  | some (false, false), false => (some (true, false), [true, false])
  | some (true, false), false => (none, [true, false, false] ++ bitEncode edgeTable)

private theorem scan_afterEdge (x : List Bool) :
    scan edgeStep (fun _ => []) none x = [] := by
  induction x with
  | nil => rfl
  | cons b x ih => simpa [scan, edgeStep] using ih

private theorem scan_edgeFrame (p x : List Bool) (second : Bool) :
    scan edgeStep (fun _ => []) (some (second, false)) (delimit p ++ x) =
      (delimit p).flatMap (fun b => [true, b]) ++
        if second then [false] ++ bitEncode edgeTable
        else scan edgeStep (fun _ => []) (some (true, false)) x := by
  induction p with
  | nil =>
    cases second <;> simp [delimit, scan, edgeStep, scan_afterEdge]
  | cons b p ih =>
    simp [delimit, scan, edgeStep, ih]

private theorem scan_edge (e : ℕ × ℕ) (r : List (ℕ × ℕ)) :
    scan edgeStep (fun _ => []) (some (false, false)) (bitEncode (e.1, e.2, r)) =
      bitEncode (edgeNode e) := by
  change scan edgeStep (fun _ => []) (some (false, false))
    (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2) ++ bitEncode r)) =
      delimit (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2) ++ [])) ++
        bitEncode edgeTable
  rw [List.append_nil, scan_edgeFrame]
  simp only [Bool.false_eq_true, ↓reduceIte, scan_edgeFrame]
  have hh : delimit (delimit (bitEncode e.2)) =
      (delimit (bitEncode e.2)).flatMap (fun b => [true, b]) ++ [false] := by
    simpa [delimit] using delimit_append (delimit (bitEncode e.2)) []
  rw [delimit_append, hh]
  simp only [List.append_assoc]

private theorem encode_denominator (n : ℕ) :
    bitEncode (2 * 4 ^ n) = (List.replicate n [false, false]).flatten ++ [false, true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have shift (m : ℕ) (hm : 0 < m) : Computability.encodeNat (2 * m) =
        false :: Computability.encodeNat m := by
      rw [TM2Recursive.encodeNat_eq_cons (by omega : 2 * m ≠ 0)]
      have hmod : 2 * m % 2 = 0 := by omega
      have hdiv : 2 * m / 2 = m := by omega
      simp [hmod, hdiv]
    have hp : 0 < 2 * 4 ^ n := by positivity
    rw [BinaryNatEncoding.bitEncode_nat] at ih
    rw [List.replicate_succ, List.flatten_cons, BinaryNatEncoding.bitEncode_nat]
    have he : 2 * 4 ^ (n + 1) = 2 * (2 * (2 * 4 ^ n)) := by rw [pow_succ]; omega
    simp only [he, shift _ (by omega : 0 < 2 * (2 * 4 ^ n)), shift _ hp, ih]
    rfl

private def frameNetwork (x : List Bool) : List Bool :=
  delimit (bitEncode (4 : ℕ)) ++
    (delimit (marks (delimit (bitEncode vertexNode)) (field true false x) ++
      frameMap edgeStep (fun _ => []) (some (false, false)) (field false true x)) ++
      (delimit [] ++ (delimit (bitEncode ((1, 0) : ℕ × ℕ)) ++
        (marks [false, false] (field true false x) ++ [false, true]))))

private theorem poly_frameNetwork : IsPolyTime frameNetwork := by
  unfold frameNetwork
  have hmarks (word : List Bool) :
      IsPolyTime (fun x => marks word (field true false x)) :=
    (polyField true false).comp (polyBlocks [] _ _)
  have hedges : IsPolyTime (fun x =>
      frameMap edgeStep (fun _ => []) (some (false, false)) (field false true x)) :=
    (polyField false true).comp (polyFrameMap _ _ _)
  have hnodes := (polyAppend (hmarks (delimit (bitEncode vertexNode))) hedges).comp polyDelimit
  exact polyAppend (KeyTheorems.PHCollapse.polyConst _) (polyAppend hnodes
    (polyAppend (KeyTheorems.PHCollapse.polyConst _) (polyAppend
      (KeyTheorems.PHCollapse.polyConst _)
      (polyAppend (hmarks [false, false]) (KeyTheorems.PHCollapse.polyConst _)))))

private theorem frameNetwork_csp (n : ℕ) (es : List (ℕ × ℕ)) :
    frameNetwork (bitEncode (cspOfGraph n es)) = bitEncode (ofGraph n es) := by
  let rs := es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2)
  change frameNetwork (delimit (bitEncode (List.replicate n cspColors)) ++ bitEncode rs) = _
  have hlist {α : Type} [BitstringEncoding α] (xs : List α) :
      bitEncode xs = ((xs.map bitEncode).map delimit).flatten := rfl
  have hr := frameMap_frames edgeStep (fun _ => []) (some (false, false)) (rs.map bitEncode)
  rw [← hlist rs] at hr
  have he : frameMap edgeStep (fun _ => []) (some (false, false)) (bitEncode rs) =
      bitEncode (es.map edgeNode) := by
    rw [hr, hlist]
    simp [rs, List.map_map, Function.comp_def, scan_edge]
  have hm (bs : List Bool) :
      marks bs (bitEncode (List.replicate n cspColors)) = (List.replicate n bs).flatten := by
    rw [hlist, marks_frames]
    simp
  have hn : marks (delimit (bitEncode vertexNode)) (bitEncode (List.replicate n cspColors)) =
      bitEncode (List.replicate n vertexNode) := by
    rw [hm, hlist]
    simp
  simp only [frameNetwork, field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.append_nil, hn, he, hm, ← encode_denominator]
  change _ = delimit (bitEncode (4 : ℕ)) ++
    (delimit (bitEncode (List.replicate n vertexNode ++ es.map edgeNode)) ++
      (delimit [] ++ (delimit (bitEncode ((1, 0) : ℕ × ℕ)) ++ bitEncode (2 * 4 ^ n))))
  simp [hlist]

private theorem vertex_at {n : ℕ} {es : List (ℕ × ℕ)} {k : Fin (ofGraph n es).2.1.length}
    (hk : k.val < n) : (ofGraph n es).2.1[k] = vertexNode := by
  change (List.replicate n vertexNode ++ es.map edgeNode)[k.val] = _
  rw [List.getElem_append_left (by simpa using hk)]
  simp

private theorem edge_at {n : ℕ} {es : List (ℕ × ℕ)} {k : Fin (ofGraph n es).2.1.length}
    (hk : n ≤ k.val) :
    ∃ e ∈ es, (ofGraph n es).2.1[k] = edgeNode e := by
  have hi : k.val - n < es.length := by
    have := k.isLt
    simp [ofGraph] at this
    omega
  refine ⟨es[k.val - n], List.getElem_mem _, ?_⟩
  change (List.replicate n vertexNode ++ es.map edgeNode)[k.val] = _
  rw [List.getElem_append_right (by simpa using hk)]
  simp

private theorem length_nodes (n : ℕ) (es : List (ℕ × ℕ)) :
    (ofGraph n es).2.1.length = n + es.length := by simp

private theorem edge_at_add (n : ℕ) (es : List (ℕ × ℕ)) (i : Fin es.length) :
    (ofGraph n es).2.1[n + i.val]'(by rw [length_nodes]; omega) = edgeNode es[i.val] := by
  change (List.replicate n vertexNode ++ es.map edgeNode)[n + i.val] = _
  rw [List.getElem_append_right (by simp)]
  simp

private theorem edgeRow_mem (a b : Fin 4) : edgeRow a b ∈ edgeTable := by
  exact List.mem_flatMap.mpr ⟨a, List.mem_finRange _, List.mem_map.mpr
    ⟨b, List.mem_finRange _, rfl⟩⟩

private theorem edgeRow_of_mem {r : List ℕ × List (ℕ × ℕ)} (hr : r ∈ edgeTable) :
    ∃ a b : Fin 4, r = edgeRow a b := by
  obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hr
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
  exact ⟨a, b, rfl⟩

private theorem distributions :
    IsDistribution 4 uniformRow ∧ IsDistribution 4 pointRow := by
  constructor <;> norm_num [IsDistribution, uniformRow, pointRow]

private theorem wellFormed_ofGraph {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) : WellFormed (ofGraph n es) := by
  refine ⟨(by decide : 0 < 4), fun k hk => ?_, by simp, by simp, by
    change 0 < 2 * 4 ^ n
    positivity⟩
  let j : Fin (ofGraph n es).2.1.length := ⟨k, hk⟩
  change IsNode 4 k (ofGraph n es).2.1[j]
  by_cases h : k < n
  · rw [vertex_at (k := j) h]
    simpa [IsNode, vertexNode] using distributions.1
  · obtain ⟨e, he, heq⟩ := edge_at (k := j) (Nat.le_of_not_gt h)
    obtain ⟨h₁, h₂, hne⟩ := hb e he
    rw [heq]
    refine ⟨by simpa [edgeNode] using hne, ?_,
      (by decide : (edgeTable.map Prod.fst).Nodup), (by decide : edgeTable.length = 4 ^ 2), ?_⟩
    · simp only [edgeNode, List.mem_cons, List.not_mem_nil, or_false]
      rintro j (rfl | rfl) <;> omega
    · intro r hr
      obtain ⟨a, b, rfl⟩ := edgeRow_of_mem hr
      refine ⟨rfl, ?_, ?_⟩
      · simp [edgeRow, a.isLt, b.isLt]
      · simp only [edgeRow]
        split_ifs
        · exact distributions.1
        · exact distributions.2

private def Matches {k : ℕ} (ps us : List ℕ) {pa : Finset (Fin k)}
    (y : pa → Fin 4) : Prop :=
  ∀ j : pa, ∃ m : ℕ, ps[m]? = some j.val.val ∧ us[m]? = some (y j).val

private theorem matches_vertex {k : ℕ} {pa : Finset (Fin k)}
    (hp : ∀ j : Fin k, j ∈ pa ↔ j.val ∈ ([] : List ℕ)) (y : pa → Fin 4) :
    Matches [] [] y := fun j => (List.not_mem_nil ((hp j.val).1 j.property)).elim

private theorem matches_edge {k u v : ℕ} {pa : Finset (Fin k)}
    (hp : ∀ j : Fin k, j ∈ pa ↔ j.val ∈ [u, v])
    (hu : u < k) (hv : v < k) (hne : u ≠ v) (y : pa → Fin 4) (a b : Fin 4) :
    Matches [u, v] [a.val, b.val] y ↔
      y ⟨⟨u, hu⟩, (hp _).2 (by simp)⟩ = a ∧
      y ⟨⟨v, hv⟩, (hp _).2 (by simp)⟩ = b := by
  let ju : pa := ⟨⟨u, hu⟩, (hp _).2 (by simp)⟩
  let jv : pa := ⟨⟨v, hv⟩, (hp _).2 (by simp)⟩
  change Matches [u, v] [a.val, b.val] y ↔ y ju = a ∧ y jv = b
  constructor
  · intro hm
    obtain ⟨i, hi, hai⟩ := hm ju
    obtain ⟨j, hj, hbj⟩ := hm jv
    constructor
    · apply Fin.ext
      cases i with
      | zero => simpa using hai.symm
      | succ i => cases i <;> simp [ju, hne.symm] at hi
    · apply Fin.ext
      cases j with
      | zero => simp [jv, hne] at hj
      | succ j => cases j with
        | zero => simpa using hbj.symm
        | succ j => simp at hj
  · rintro ⟨ha, hb⟩ j
    have hj := (hp j.val).1 j.property
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with hj | hj
    · have hj' : j = ju := Subtype.ext (Fin.ext hj)
      subst j
      exact ⟨0, rfl, by rw [ha]; rfl⟩
    · have hj' : j = jv := Subtype.ext (Fin.ext hj)
      subst j
      exact ⟨1, rfl, by rw [hb]; rfl⟩

private theorem unique_row {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (k : Fin (ofGraph n es).2.1.length) (pa : Finset (Fin k))
    (hp : ∀ j : Fin k, j ∈ pa ↔ j.val ∈ ((ofGraph n es).2.1[k]).1) (y : pa → Fin 4) :
    ∃ r ∈ ((ofGraph n es).2.1[k]).2, Matches ((ofGraph n es).2.1[k]).1 r.1 y ∧
      ∀ s ∈ ((ofGraph n es).2.1[k]).2, Matches ((ofGraph n es).2.1[k]).1 s.1 y → s = r := by
  by_cases hk : k.val < n
  · rw [vertex_at hk] at hp ⊢
    refine ⟨([], uniformRow), by simp [vertexNode], matches_vertex hp y, ?_⟩
    intro s hs _
    simpa [vertexNode] using hs
  · have hkn : n ≤ k.val := by omega
    obtain ⟨e, he, hnode⟩ := edge_at hkn
    obtain ⟨hu, hv, hne⟩ := hb e he
    rw [hnode] at hp ⊢
    let a := y ⟨⟨e.1, hu.trans_le hkn⟩, (hp _).2 (by simp [edgeNode])⟩
    let b := y ⟨⟨e.2, hv.trans_le hkn⟩, (hp _).2 (by simp [edgeNode])⟩
    refine ⟨edgeRow a b, edgeRow_mem a b,
      (matches_edge hp (hu.trans_le hkn) (hv.trans_le hkn) hne y a b).2 ⟨rfl, rfl⟩, ?_⟩
    intro s hs hm
    obtain ⟨a', b', rfl⟩ := edgeRow_of_mem hs
    obtain ⟨ha, hb⟩ := (matches_edge hp (hu.trans_le hkn) (hv.trans_le hkn) hne y a' b').1 hm
    change a = a' at ha
    change b = b' at hb
    rw [ha, hb]

private noncomputable def uniformSimplex : Convexity.StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm fun _ => (1 / 4 : ℝ)
  nonneg _ := by simp
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    norm_num [Finsupp.coe_equivFunOnFinite_symm]

private noncomputable def rowSimplex (r : List (ℕ × ℕ)) : Convexity.StdSimplex ℝ (Fin 4) :=
  if r = uniformRow then uniformSimplex else Convexity.StdSimplex.single 0

private theorem uniform_mass (v : Fin 4) :
    ((uniformRow.getD v (0, 1)).1 : ℝ) / (uniformRow.getD v (0, 1)).2 = 1 / 4 := by
  fin_cases v <;> norm_num [uniformRow]

private theorem point_mass (v : Fin 4) :
    ((pointRow.getD v (0, 1)).1 : ℝ) / (pointRow.getD v (0, 1)).2 =
      if v = 0 then 1 else 0 := by
  fin_cases v <;> norm_num [pointRow]

private theorem rowSimplex_mass {r : List (ℕ × ℕ)} (hr : r = uniformRow ∨ r = pointRow)
    (v : Fin 4) :
    (rowSimplex r).weights v = ((r.getD v (0, 1)).1 : ℝ) / (r.getD v (0, 1)).2 := by
  rcases hr with rfl | rfl
  · rw [uniform_mass]
    simp [rowSimplex, uniformSimplex]
  · rw [point_mass]
    have hne : pointRow ≠ uniformRow := by decide
    simp [rowSimplex, hne, Convexity.StdSimplex.weights_single,
      Finsupp.single_eq_pi_single, Pi.single_apply]

private theorem row_cases {n : ℕ} {es : List (ℕ × ℕ)}
    (k : Fin (ofGraph n es).2.1.length) {r : List ℕ × List (ℕ × ℕ)}
    (hr : r ∈ ((ofGraph n es).2.1[k]).2) :
    r.2 = uniformRow ∨ r.2 = pointRow := by
  by_cases hk : k.val < n
  · rw [vertex_at hk] at hr
    have h : r = ([], uniformRow) := by simpa [vertexNode] using hr
    exact Or.inl (congrArg Prod.snd h)
  · obtain ⟨e, -, hnode⟩ := edge_at (k := k) (by omega)
    rw [hnode] at hr
    obtain ⟨a, b, rfl⟩ := edgeRow_of_mem hr
    simp only [edgeRow]
    split_ifs <;> simp

private theorem exists_network {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∃ b, Encodes (ofGraph n es) b := by
  classical
  let pa (k : Fin (ofGraph n es).2.1.length) : Finset (Fin k) :=
    Finset.univ.filter fun j => j.val ∈ ((ofGraph n es).2.1[k]).1
  have hp (k : Fin (ofGraph n es).2.1.length) (j : Fin k) :
      j ∈ pa k ↔ j.val ∈ ((ofGraph n es).2.1[k]).1 := by simp [pa]
  let select k y := Classical.choose (unique_row hb k (pa k) (hp k) y)
  refine ⟨⟨pa, fun k y => rowSimplex (select k y).2⟩, fun k => ⟨hp k, ?_⟩⟩
  intro r hr y hm v
  obtain ⟨-, -, hu⟩ := Classical.choose_spec (unique_row hb k (pa k) (hp k) y)
  have h : r = select k y := hu r hr hm
  change (rowSimplex (select k y).2).weights v = _
  rw [← h]
  exact rowSimplex_mass (row_cases k hr) v

private noncomputable def factor {N : ℕ} (b : BayesNet (Fin 4) N)
    (x : Fin N → Fin 4) (k : Fin N) : ℝ :=
  (b.cpt k fun j => x (Fin.castLE k.isLt.le j.val)).weights (x k)

private theorem vertex_factor {n : ℕ} {es : List (ℕ × ℕ)}
    {b : BayesNet (Fin 4) (ofGraph n es).2.1.length} (hb : Encodes (ofGraph n es) b)
    (x : Fin (ofGraph n es).2.1.length → Fin 4) {k} (hk : k.val < n) :
    factor b x k = 1 / 4 := by
  obtain ⟨hp, ht⟩ := hb k
  rw [vertex_at hk] at hp ht
  let y : b.pa k → Fin 4 := fun j => x (Fin.castLE k.isLt.le j.val)
  exact (ht ([], uniformRow) (by simp [vertexNode]) y (matches_vertex hp y) (x k)).trans
    (uniform_mass (x k))

private theorem edge_factor {n : ℕ} {es : List (ℕ × ℕ)}
    {b : BayesNet (Fin 4) (ofGraph n es).2.1.length} (hb : Encodes (ofGraph n es) b)
    (x : Fin (ofGraph n es).2.1.length → Fin 4) (k : Fin (ofGraph n es).2.1.length)
    (e : ℕ × ℕ) (hn : (ofGraph n es).2.1[k] = edgeNode e)
    (hu : e.1 < k.val) (hv : e.2 < k.val) (hne : e.1 ≠ e.2) :
    factor b x k =
      if (x ⟨e.1, hu.trans k.isLt⟩).val % 3 = (x ⟨e.2, hv.trans k.isLt⟩).val % 3 then 1 / 4
      else if x k = 0 then 1 else 0 := by
  obtain ⟨hp, ht⟩ := hb k
  rw [hn] at hp ht
  let a := x ⟨e.1, hu.trans k.isLt⟩
  let c := x ⟨e.2, hv.trans k.isLt⟩
  let y : b.pa k → Fin 4 := fun j => x (Fin.castLE k.isLt.le j.val)
  have hm : Matches [e.1, e.2] [a.val, c.val] y :=
    (matches_edge hp hu hv hne y a c).2 ⟨rfl, rfl⟩
  refine (ht (edgeRow a c) (edgeRow_mem a c) y hm (x k)).trans ?_
  change (((if a.val % 3 = c.val % 3 then uniformRow else pointRow).getD (x k) (0, 1)).1 : ℝ) /
      (((if a.val % 3 = c.val % 3 then uniformRow else pointRow).getD (x k) (0, 1)).2 : ℝ) =
    if a.val % 3 = c.val % 3 then 1 / 4 else if x k = 0 then 1 else 0
  split_ifs with h
  · exact uniform_mass _
  · exact (point_mass _).trans (ite_eq_left ‹x k = 0›)
  · exact (point_mass _).trans (ite_eq_right ‹x k ≠ 0›)

private theorem joint_split {n : ℕ} {es : List (ℕ × ℕ)}
    {b : BayesNet (Fin 4) (ofGraph n es).2.1.length} (hb : Encodes (ofGraph n es) b)
    (x : Fin (ofGraph n es).2.1.length → Fin 4) :
    b.joint x = (1 / 4 : ℝ) ^ n *
      ∏ i : Fin es.length, factor b x ⟨n + i.val, by rw [length_nodes]; omega⟩ := by
  rw [BayesNet.joint_eq_prod]
  change (∏ k, factor b x k) = _
  let f (k : Fin (n + es.length)) := factor b x (Fin.cast (length_nodes n es).symm k)
  rw [← Fin.prod_congr' (factor b x) (length_nodes n es).symm]
  change (∏ k, f k) = _
  rw [Fin.prod_univ_add]
  have hr : (∏ j : Fin n, f (Fin.castAdd es.length j)) = (1 / 4 : ℝ) ^ n := by
    trans ∏ _j : Fin n, (1 / 4 : ℝ)
    · exact Finset.prod_congr rfl fun j _ => vertex_factor hb x j.isLt
    · simp
  rw [hr]
  rfl

private theorem threshold_ofGraph (n : ℕ) (es : List (ℕ × ℕ)) :
    threshold (ofGraph n es) = (1 / 4 : ℝ) ^ n / 2 := by
  simp only [threshold, Nat.cast_one, Nat.cast_zero, sub_zero, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, div_pow, one_pow, div_div]
  rw [mul_comm]

private theorem feasible_ofGraph {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    MostProbableExplanationFeasible (ofGraph n es) ↔ ∃ c, ColProper c es := by
  have hn : n ≤ (ofGraph n es).2.1.length := by rw [length_nodes]; omega
  have hpos : 0 < (1 / 4 : ℝ) ^ n := by positivity
  constructor
  · rintro ⟨_hne, b, henc, x, hx⟩
    have h : threshold (ofGraph n es) < b.joint x := by
      simpa only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, ite_true] using hx
    rw [joint_split henc x, threshold_ofGraph] at h
    refine ⟨fun j => if hj : j < (ofGraph n es).2.1.length then
      ⟨(x ⟨j, hj⟩).val % 3, Nat.mod_lt _ (by decide)⟩ else 0, ?_⟩
    intro e he hsame
    obtain ⟨hu, hv, hne⟩ := hb e he
    simp only [hu.trans_le hn, hv.trans_le hn, dite_true, Fin.mk.injEq] at hsame
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    let j : Fin es.length := ⟨i, hi⟩
    let f (l : Fin es.length) : ℝ := factor b x ⟨n + l.val, by rw [length_nodes]; omega⟩
    have hbad : f j = 1 / 4 := by
      let k : Fin (ofGraph n es).2.1.length := ⟨n + i, by rw [length_nodes]; omega⟩
      have hf := edge_factor henc x k es[i] (edge_at_add n es j)
        (hu.trans_le (Nat.le_add_right n i)) (hv.trans_le (Nat.le_add_right n i)) hne
      exact hf.trans (ite_eq_left hsame)
    have hle : (∏ l : Fin es.length, f l) ≤ 1 / 4 := by
      calc
        _ ≤ ∏ l : Fin es.length, if l = j then (1 / 4 : ℝ) else 1 := by
          apply Finset.prod_le_prod₀
          · intro l _
            exact Convexity.StdSimplex.nonneg _ _
          · intro l _
            by_cases hl : l = j
            · simp [hl, hbad]
            · rw [ite_eq_right hl]
              exact Convexity.StdSimplex.weights_apply_le_one _ _
        _ = 1 / 4 := by simp
    have hgap : (1 / 4 : ℝ) ^ n * (1 / 4) ≤ (1 / 4 : ℝ) ^ n / 2 := by
      rw [div_eq_mul_inv ((1 / 4 : ℝ) ^ n) 2]
      exact mul_le_mul_of_nonneg_left (by norm_num) hpos.le
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hle hpos.le).trans hgap)) h
  · rintro ⟨c, hc⟩
    obtain ⟨b, henc⟩ := exists_network hb
    let x (k : Fin (ofGraph n es).2.1.length) : Fin 4 :=
      if k.val < n then Fin.castLE (by decide : 3 ≤ 4) (c k.val) else 0
    refine ⟨⟨0⟩, b, henc, x, ?_⟩
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, ite_true]
    rw [joint_split henc x, threshold_ofGraph]
    have hprod : (∏ i : Fin es.length,
        factor b x ⟨n + i.val, by rw [length_nodes]; omega⟩) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      have he : es[i.val] ∈ es := List.getElem_mem _
      obtain ⟨hu, hv, hne⟩ := hb es[i.val] he
      rw [edge_factor henc x _ es[i.val] (edge_at_add n es i)
        (hu.trans_le (Nat.le_add_right n i.val)) (hv.trans_le (Nat.le_add_right n i.val)) hne]
      have hdiff : (c es[i.val].1).val ≠ (c es[i.val].2).val := fun h => hc _ he (Fin.ext h)
      simp [x, hu, hv, Nat.not_lt_of_ge (Nat.le_add_right n i.val),
        Nat.mod_eq_of_lt (c es[i.val].1).isLt, Nat.mod_eq_of_lt (c es[i.val].2).isLt, hdiff]
    rw [hprod, mul_one]
    exact half_lt_self hpos

private theorem correct_graph {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) =
      mostProbableExplanationDec (frameNetwork (reduceCsp (encodeE n es))) := by
  rw [reduceCsp, decodeE_encodeE, frameNetwork_csp, Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [mostProbableExplanationDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_ofGraph hb, true_and, feasible_ofGraph hb,
    ← colorable_iff_exists_colProper hb]
  exact and_iff_right fun e he => ⟨(hb e he).1, (hb e he).2.1⟩

/-- **SAT reduces to MOST PROBABLE EXPLANATION (D-MPE) in Bayesian networks.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Shimony (1994); Park and Darwiche (2004). -/
public theorem satDec_polyManyOneRed_mostProbableExplanation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec mostProbableExplanationDec
    := by
  refine ⟨fun x => frameNetwork (reduceCsp (reduceCol x)),
    isPolyTime_reduceCol.comp (isPolyTime_reduceCsp.comp poly_frameNetwork), fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol]
  cases h : Cslib.CookLevin.decodeCNF x with
  | none =>
    simp only [reduceCol, h, noCol]
    exact correct_graph (by decide)
  | some φ =>
    simp only [reduceCol, h, toCol]
    exact correct_graph fun e he => (colGood_colSt φ).em_lt e (List.mem_reverse.mp he)

end MetaMathlibExt.Complexity.NPComplete.MostProbableExplanation
