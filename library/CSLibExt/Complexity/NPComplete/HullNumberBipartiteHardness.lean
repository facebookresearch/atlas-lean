/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HullNumberBipartiteDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.FinCases
import CSLibExt.Complexity.NPComplete.HullNumberBipartite.Internal.AbstractGraph

/-!
# SAT reduces to HULL NUMBER on bipartite graphs

This module proves `satDec_polyManyOneRed_hullNumberBipartite`: a polynomial-time many-one
reduction from SAT (`Cslib.CookLevin.satDec`) to HULL NUMBER on bipartite graphs
(`hullNumberBipartiteDec`).

The reduction adapts the bipartite hull-number construction of
[Araujo, Campos, Giroire, Nisse, Sampaio and Soares, *On the hull number of some graph classes*
(§3, Theorem 1, pp. 4–8)][araujo2013hullhal].

For the underlying NP-hardness result in the published literature:
[Araujo, Campos, Giroire, Sampaio and Soares, *On the hull number of some graph classes*
(2011)][araujo2011hull] (not read; unverified);
[Dourado, Gimbel, Kratochvíl, Protti and Szwarcfiter, *On the computation of the hull number of a
graph* (2009)][dourado2009hull] (not read; unverified).

## References

- [J. Araujo, V. Campos, F. Giroire, N. Nisse, L. Sampaio and R. Soares, *On the hull number of
  some graph classes* (§3, Theorem 1, pp. 4–8)][araujo2013hullhal]
- [J. Araujo, V. Campos, F. Giroire, L. Sampaio and R. Soares, *On the hull number of some graph
  classes* (2011)][araujo2011hull] (not read; unverified)
- [M. C. Dourado, J. G. Gimbel, J. Kratochvíl, F. Protti and J. L. Szwarcfiter, *On the
  computation of the hull number of a graph* (2009)][dourado2009hull] (not read; unverified)
-/

namespace MetaMathlibExt.Complexity.NPComplete.HullNumberBipartite

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.HullNumberBipartite.Internal

-- Proof overview:
-- The abstract bipartite graph (in `HullNumberBipartite.Internal.AbstractGraph`) consists of a
-- full binary tree of height p with m = 2^p clause leaves whose edges at height h are subdivided
-- into paths of length 2^h, joined at its leaves to a hub u with a pendant leaf u', together with
-- one 13-vertex bipartite gadget per variable, paths of length m - 3 from its two literal poles to
-- the tree root r, and a degree-2 connector vertex for each clause-literal incidence.
--
-- Instead of parsing arbitrary CNF formulas directly, the reduction composes `reduceCol` and
-- `reduceCsp`, encoding 3-colorability of an n-vertex, e-edge graph (n >= 3) as a uniform 3-CNF
-- over N = 3n variables (one positive 3-clause per vertex, three negative 2-clauses per edge
-- padded to three slots, and padding copies of the first clause up to m = 2^p). The emitter
-- `emitInstance` is correct on canonical binary-CSP encodings `bitEncode (cspOfGraph n es)` as
-- produced by `reduceCsp (encodeE n es)` for n >= 3 and simple edge lists es over Fin n.
--
-- Padding the clause count to m = 2^p >= 16 (p >= 4) ensures m - 3 >= 13 so that every excursion
-- through r is strictly longer than routing through u, without assuming every variable and its
-- negation both occur in the formula. Distance lower bounds in `AbstractGraph` are proved via
-- 1-Lipschitz vertex potentials and a boundary-excursion criterion for geodetic convexity.

/-! ### Concrete edge list, vertex bijection, and 3-coloring to uniform 3-CNF -/

private def offVar (p : ℕ) : ℕ := 3 + p * 2 ^ p
private def offPath (N p : ℕ) : ℕ := offVar p + 13 * N
private def offY (N p : ℕ) : ℕ := offPath N p + 2 * N * (2 ^ p - 4)
private def totalV (N p : ℕ) : ℕ := offY N p + 3 * 2 ^ p

private def vToNat {N p : ℕ} : V N p → ℕ
  | .u => 0
  | .u' => 1
  | .r => 2
  | .tree h t => 3 + h.val * 2 ^ p + t.val
  | .var i part => offVar p + 13 * i.val + part.toNat
  | .pathD i pos k => offPath N p + (2 * i.val + if pos then 0 else 1) * (2 ^ p - 4) + k.val
  | .y j s => offY N p + 3 * j.val + s.val

private theorem vToNat_bounds {N p : ℕ} (hp : 4 ≤ p) (v : V N p) :
    match v with
    | .u => vToNat v = 0
    | .u' => vToNat v = 1
    | .r => vToNat v = 2
    | .tree _ _ => 3 ≤ vToNat v ∧ vToNat v < offVar p
    | .var _ _ => offVar p ≤ vToNat v ∧ vToNat v < offPath N p
    | .pathD _ _ _ => offPath N p ≤ vToNat v ∧ vToNat v < offY N p
    | .y _ _ => offY N p ≤ vToNat v ∧ vToNat v < totalV N p := by
  have h16 : 16 ≤ 2 ^ p := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hp
  cases v with
  | u => rfl
  | u' => rfl
  | r => rfl
  | tree h t =>
    dsimp only [vToNat, offVar]
    have h1 : (h.val + 1) * 2 ^ p ≤ p * 2 ^ p := Nat.mul_le_mul_right _ h.isLt
    rw [Nat.add_mul, one_mul] at h1
    omega
  | var i part =>
    dsimp only [vToNat, offPath]
    have := part.toNat_lt
    omega
  | pathD i pos k =>
    dsimp only [vToNat, offY]
    have h1 : (2 * i.val + (if pos then 0 else 1) + 1) * (2 ^ p - 4) ≤ 2 * N * (2 ^ p - 4) := by
      apply Nat.mul_le_mul_right; cases pos <;> dsimp <;> omega
    rw [Nat.add_mul, one_mul] at h1
    omega
  | y j s =>
    dsimp only [vToNat, totalV]
    omega

private theorem vToNat_lt {N p : ℕ} (hp : 4 ≤ p) (v : V N p) : vToNat v < totalV N p := by
  have hb := vToNat_bounds hp v
  have h1 : 3 ≤ offVar p := by unfold offVar; omega
  have h2 : offVar p ≤ offPath N p := by unfold offPath; omega
  have h3 : offPath N p ≤ offY N p := by unfold offY; omega
  have h4 : offY N p ≤ totalV N p := by unfold totalV; omega
  cases v <;> dsimp only at hb <;> omega

private theorem vToNat_inj {N p : ℕ} (hp : 4 ≤ p) :
    Function.Injective (vToNat (N := N) (p := p)) := by
  have h16 : 16 ≤ 2 ^ p := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hp
  intro a b hab
  have ha := vToNat_bounds hp a
  have hb := vToNat_bounds hp b
  have h1 : 3 ≤ offVar p := by unfold offVar; omega
  have h2 : offVar p ≤ offPath N p := by unfold offPath; omega
  have h3 : offPath N p ≤ offY N p := by unfold offY; omega
  have h4 : offY N p ≤ totalV N p := by unfold totalV; omega
  cases a <;> cases b <;> dsimp only at ha hb <;> (try omega)
  · rfl
  · rfl
  · rfl
  · rename_i h1' t1 h2' t2
    dsimp only [vToNat] at hab
    have hq : h1'.val = h2'.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := Nat.mul_le_mul_right (2 ^ p) (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at this; omega
      · have := Nat.mul_le_mul_right (2 ^ p) (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at this; omega
    have ht : t1.val = t2.val := by rw [hq] at hab; omega
    exact congrArg₂ V.tree (Fin.ext hq) (Fin.ext ht)
  · rename_i i1 p1 i2 p2
    dsimp only [vToNat] at hab
    have := p1.toNat_lt; have := p2.toNat_lt
    have hi : i1 = i2 := Fin.ext (by omega)
    have hp' : p1.toNat = p2.toNat := by omega
    exact congrArg₂ V.var hi (by rw [← p1.fromNat_toNat, ← p2.fromNat_toNat, hp'])
  · rename_i i1 pos1 k1 i2 pos2 k2
    dsimp only [vToNat] at hab
    have hd : 0 < 2 ^ p - 4 := by omega
    have hq : 2 * i1.val + (if pos1 then 0 else 1) = 2 * i2.val + (if pos2 then 0 else 1) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := Nat.mul_le_mul_right (2 ^ p - 4) (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at this; omega
      · have := Nat.mul_le_mul_right (2 ^ p - 4) (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at this; omega
    have hk : k1 = k2 := Fin.ext (by rw [hq] at hab; omega)
    have hi : i1 = i2 := Fin.ext (by cases pos1 <;> cases pos2 <;> dsimp at hq <;> omega)
    have hpos : pos1 = pos2 := by cases pos1 <;> cases pos2 <;> dsimp at hq <;> first | rfl | omega
    subst hi; subst hpos; subst hk; rfl
  · rename_i j1 s1 j2 s2
    dsimp only [vToNat] at hab
    exact congrArg₂ V.y (Fin.ext (by omega)) (Fin.ext (by omega))

private def vOfNat {N p : ℕ} (hp : 4 ≤ p) (x : Fin (totalV N p)) : V N p :=
  if h0 : x.val = 0 then .u
  else if h1 : x.val = 1 then .u'
  else if h2 : x.val = 2 then .r
  else if hx1 : x.val < offVar p then
    let d := x.val - 3
    .tree ⟨d / 2 ^ p, Nat.div_lt_of_lt_mul (by
        have hlt : d < p * 2 ^ p := by unfold offVar at hx1; dsimp [d]; omega
        rw [mul_comm]; exact hlt)⟩
      ⟨d % 2 ^ p, Nat.mod_lt _ (Nat.two_pow_pos p)⟩
  else if hx2 : x.val < offPath N p then
    let d := x.val - offVar p
    .var ⟨d / 13, by unfold offPath at hx2; omega⟩ (VarPart.fromNat (d % 13))
  else if hx3 : x.val < offY N p then
    have h16 : 16 ≤ 2 ^ p := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hp
    let d := x.val - offPath N p
    let q := d / (2 ^ p - 4)
    have hq : q < 2 * N := Nat.div_lt_of_lt_mul (by
      have hlt : d < 2 * N * (2 ^ p - 4) := by unfold offY at hx3; dsimp [d]; omega
      rw [mul_comm]; exact hlt)
    .pathD ⟨q / 2, by omega⟩ (decide (q % 2 = 0)) ⟨d % (2 ^ p - 4), Nat.mod_lt _ (by omega)⟩
  else
    let d := x.val - offY N p
    .y ⟨d / 3, by have := x.isLt; unfold totalV at this; omega⟩ ⟨d % 3, Nat.mod_lt _ (by decide)⟩

private theorem vToNat_vOfNat {N p : ℕ} (hp : 4 ≤ p) (x : Fin (totalV N p)) :
    vToNat (vOfNat hp x) = x.val := by
  have h16 : 16 ≤ 2 ^ p := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hp
  unfold vOfNat
  split_ifs with h0 h1 h2 hx1 hx2 hx3
  · simp [vToNat, h0]
  · simp [vToNat, h1]
  · simp [vToNat, h2]
  · dsimp only [vToNat]
    have hdm := Nat.div_add_mod (x.val - 3) (2 ^ p)
    rw [mul_comm] at hdm; omega
  · dsimp only [vToNat]
    rw [VarPart.toNat_fromNat (Nat.mod_lt _ (by decide))]
    have hdm := Nat.div_add_mod (x.val - offVar p) 13
    omega
  · dsimp only [vToNat]
    have hxge : offPath N p ≤ x.val := by omega
    set d := x.val - offPath N p with hd_def
    set q := d / (2 ^ p - 4) with hq_def
    have hq_eq : 2 * (q / 2) + (if decide (q % 2 = 0) then 0 else 1) = q := by
      have := Nat.div_add_mod q 2
      split_ifs with hm <;> simp only [decide_eq_true_eq] at hm <;> omega
    rw [hq_eq]
    have hdm : q * (2 ^ p - 4) + d % (2 ^ p - 4) = d := by
      rw [hq_def, mul_comm]; exact Nat.div_add_mod d (2 ^ p - 4)
    have hd_val : offPath N p + d = x.val := by rw [hd_def]; omega
    omega
  · dsimp only [vToNat]
    have hdm := Nat.div_add_mod (x.val - offY N p) 3
    omega

private def vEquiv {N p : ℕ} (hp : 4 ≤ p) : V N p ≃ Fin (totalV N p) where
  toFun v := ⟨vToNat v, vToNat_lt hp v⟩
  invFun := vOfNat hp
  left_inv v := vToNat_inj hp (vToNat_vOfNat hp ⟨vToNat v, vToNat_lt hp v⟩)
  right_inv x := Fin.ext (vToNat_vOfNat hp x)

-- Concrete edge blocks, all oriented with `e.1 < e.2`.
private def spokeEdges (p : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 ^ p)).map fun j => (0, 3 + j)

private def treeEdges (p : ℕ) : List (ℕ × ℕ) :=
  let m := 2 ^ p
  (List.range p).flatMap fun h =>
    (List.range (2 ^ (p - 1 - h))).flatMap fun q' =>
      ([0, 1] : List ℕ).flatMap fun b =>
        (List.range (2 ^ h)).map fun s =>
          let v := 3 + h * m + (2 * q' + b) * 2 ^ h + s
          if s + 1 < 2 ^ h then (v, v + 1)
          else if h + 1 < p then (v, 3 + (h + 1) * m + 2 * q' * 2 ^ h)
          else (2, v)

private def varPartPairs : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 10), (2, 3), (2, 4), (3, 11),
   (5, 6), (5, 7), (6, 10), (7, 8), (7, 9), (8, 11), (10, 11), (11, 12)]

private def varEdges (N p : ℕ) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun i =>
    let base := offVar p + 13 * i
    (0, base + 12) :: varPartPairs.map fun e => (base + e.1, base + e.2)

private def pathDEdges (N p : ℕ) : List (ℕ × ℕ) :=
  let d := 2 ^ p - 4
  (List.range N).flatMap fun i =>
    ([0, 1] : List ℕ).flatMap fun b =>
      let pole := offVar p + 13 * i + if b = 0 then 4 else 9
      let base := offPath N p + (2 * i + b) * d
      (pole, base) :: (2, base + (d - 1)) ::
        (List.range (d - 1)).map fun k => (base + k, base + k + 1)

private def litPairEdges (N p j s : ℕ) (l : ℕ × Bool) : List (ℕ × ℕ) :=
  let yv := offY N p + 3 * j + s
  [(3 + j, yv), (offVar p + 13 * l.1 + if l.2 then 4 else 9, yv)]

private def yVertEdges (n p : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun j =>
    litPairEdges (3 * n) p j 0 (3 * j, true) ++
    litPairEdges (3 * n) p j 1 (3 * j + 1, true) ++
    litPairEdges (3 * n) p j 2 (3 * j + 2, true)

private def yEdgeEdges (n : ℕ) (es : List (ℕ × ℕ)) (p : ℕ) : List (ℕ × ℕ) :=
  (List.range es.length).flatMap fun t =>
    let e := es.getD t (0, 0)
    ([0, 1, 2] : List ℕ).flatMap fun c =>
      let j := n + 3 * t + c
      litPairEdges (3 * n) p j 0 (3 * e.1 + c, false) ++
      litPairEdges (3 * n) p j 1 (3 * e.2 + c, false) ++
      litPairEdges (3 * n) p j 2 (3 * e.1 + c, false)

private def yPadEdges (n : ℕ) (es : List (ℕ × ℕ)) (p : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 ^ p)).flatMap fun j =>
    if j < n + 3 * es.length then []
    else
      litPairEdges (3 * n) p j 0 (0, true) ++
      litPairEdges (3 * n) p j 1 (1, true) ++
      litPairEdges (3 * n) p j 2 (2, true)

private def colorEdges (n : ℕ) (es : List (ℕ × ℕ)) (p : ℕ) : List (ℕ × ℕ) :=
  [(0, 1)] ++ spokeEdges p ++ treeEdges p ++ varEdges (3 * n) p ++
    pathDEdges (3 * n) p ++ yVertEdges n p ++ yEdgeEdges n es p ++ yPadEdges n es p

private def colorInstance (n : ℕ) (es : List (ℕ × ℕ)) (p : ℕ) : HullNumberBipartiteInstance :=
  (totalV (3 * n) p, colorEdges n es p, 3 * n + 1)

private def colorLit (n : ℕ) (es : List (ℕ × ℕ)) (p : ℕ) (hn : 3 ≤ n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (j : Fin (2 ^ p)) (s : Fin 3) : Fin (3 * n) × Bool :=
  if h1 : j.val < n then
    (⟨3 * j.val + s.val, by omega⟩, true)
  else if h2 : j.val < n + 3 * es.length then
    let t := (j.val - n) / 3
    let c := (j.val - n) % 3
    have ht : t < es.length := Nat.div_lt_of_lt_mul (by omega)
    let e := es[t]
    have he := hb e (List.getElem_mem ht)
    match s with
    | ⟨0, _⟩ => (⟨3 * e.1 + c, by omega⟩, false)
    | ⟨1, _⟩ => (⟨3 * e.2 + c, by omega⟩, false)
    | ⟨2, _⟩ => (⟨3 * e.1 + c, by omega⟩, false)
  else
    (⟨s.val, by omega⟩, true)

private theorem colorable_iff_formulaSat {n p : ℕ} {es : List (ℕ × ℕ)} (hn : 3 ≤ n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hm : n + 3 * es.length ≤ 2 ^ p) :
    (Cslib.Complexity.Karp.edgeGraph n es).Colorable 3 ↔
      FormulaSat (3 * n) p (colorLit n es p hn fun e he => ⟨(hb e he).1, (hb e he).2.1⟩) := by
  let lit := colorLit n es p hn fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Cslib.Complexity.Karp.colorable_iff_exists_colProper hb, formulaSat_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun v => decide (c (v.val / 3) = ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩), fun j => ?_⟩
    by_cases h1 : j.val < n
    · refine ⟨c j.val, ?_⟩
      simp only [colorLit, h1, dite_true]
      have hdiv : (3 * j.val + (c j.val).val) / 3 = j.val := by omega
      have hmod : (3 * j.val + (c j.val).val) % 3 = (c j.val).val := by omega
      simp [hdiv, hmod]
    · by_cases h2 : j.val < n + 3 * es.length
      · let t := (j.val - n) / 3
        let k := (j.val - n) % 3
        have ht : t < es.length := Nat.div_lt_of_lt_mul (by omega)
        have hne : c es[t].1 ≠ c es[t].2 := hc es[t] (List.getElem_mem ht)
        by_cases hc1 : (c es[t].1).val = k
        · refine ⟨⟨1, by decide⟩, ?_⟩
          simp only [colorLit, h1, h2, dite_false, dite_true]
          have hdiv : (3 * es[t].2 + k) / 3 = es[t].2 := by omega
          have hmod : (3 * es[t].2 + k) % 3 = k := by omega
          have hne2 : c es[t].2 ≠ ⟨k, Nat.mod_lt _ (by decide)⟩ := fun he =>
            hne (Fin.ext (hc1.trans (congrArg Fin.val he).symm))
          simp only [t, k] at hdiv hmod hne2
          simp [hdiv, hmod, hne2]
        · refine ⟨⟨0, by decide⟩, ?_⟩
          simp only [colorLit, h1, h2, dite_false, dite_true]
          have hdiv : (3 * es[t].1 + k) / 3 = es[t].1 := by omega
          have hmod : (3 * es[t].1 + k) % 3 = k := by omega
          have hne1 : c es[t].1 ≠ ⟨k, Nat.mod_lt _ (by decide)⟩ := fun he =>
            hc1 (congrArg Fin.val he)
          simp only [t, k] at hdiv hmod hne1
          simp [hdiv, hmod, hne1]
      · refine ⟨c 0, ?_⟩
        simp only [colorLit, h1, h2, dite_false]
        have hdiv : (c 0).val / 3 = 0 := Nat.div_eq_of_lt (c 0).isLt
        have hmod : (c 0).val % 3 = (c 0).val := Nat.mod_eq_of_lt (c 0).isLt
        simp [hdiv, hmod]
  · rintro ⟨A, hA⟩
    let c : ℕ → Fin 3 := fun v =>
      if hv : v < n then
        if A ⟨3 * v, by omega⟩ then ⟨0, by decide⟩
        else if A ⟨3 * v + 1, by omega⟩ then ⟨1, by decide⟩
        else ⟨2, by decide⟩
      else ⟨0, by decide⟩
    have hc_true : ∀ (v : ℕ) (hv : v < n), A ⟨3 * v + (c v).val, by omega⟩ = true := by
      intro v hv
      obtain ⟨s, hs⟩ := hA ⟨v, by omega⟩
      simp only [colorLit, hv, dite_true] at hs
      have hcv : c v =
          if A ⟨3 * v, by omega⟩ then ⟨0, by decide⟩
          else if A ⟨3 * v + 1, by omega⟩ then ⟨1, by decide⟩
          else ⟨2, by decide⟩ := by dsimp [c]; rw [dite_eq_left hv]
      by_cases h0 : A ⟨3 * v, by omega⟩ = true
      · have hcv0 : (c v).val = 0 := by rw [hcv]; simp [h0]
        exact (congrArg A (Fin.ext (by dsimp; omega))).trans h0
      · by_cases h1 : A ⟨3 * v + 1, by omega⟩ = true
        · have hcv1 : (c v).val = 1 := by rw [hcv]; simp [h0, h1]
          exact (congrArg A (Fin.ext (by dsimp; omega))).trans h1
        · have hcv2 : (c v).val = 2 := by rw [hcv]; simp [h0, h1]
          have h2 : A ⟨3 * v + 2, by omega⟩ = true := by fin_cases s <;> simp_all
          exact (congrArg A (Fin.ext (by dsimp; omega))).trans h2
    refine ⟨c, fun e he => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he
    intro hce
    have he_b := hb es[t] (List.getElem_mem ht)
    let k := (c es[t].1).val
    let j : Fin (2 ^ p) := ⟨n + 3 * t + k, by omega⟩
    obtain ⟨s, hs⟩ := hA j
    have h1 : ¬ j.val < n := by dsimp [j]; omega
    have h2 : j.val < n + 3 * es.length := by dsimp [j]; omega
    have ht_eq : (j.val - n) / 3 = t := by dsimp [j]; omega
    have hk_eq : (j.val - n) % 3 = k := by dsimp [j]; omega
    have hA1 : A ⟨3 * es[t].1 + k, by omega⟩ = true := hc_true es[t].1 he_b.1
    have hA2 : A ⟨3 * es[t].2 + k, by omega⟩ = true := by
      have h' := hc_true es[t].2 he_b.2.1
      have hceq : (c es[t].2).val = k := congrArg Fin.val hce.symm
      exact (congrArg A (Fin.ext (by dsimp; omega))).trans h'
    simp only [colorLit, h1, h2, dite_false, dite_true] at hs
    fin_cases s <;> simp only [ht_eq, hk_eq] at hs <;> simp_all

private theorem varPartPairs_iff (p1 p2 : VarPart) :
    (p1.toNat, p2.toNat) ∈ varPartPairs ∨ (p2.toNat, p1.toNat) ∈ varPartPairs ↔ p1.adj p2 :=
  varPart_adj_iff_mem p1 p2

private theorem varPartPairs_lt {e : ℕ × ℕ} (h : e ∈ varPartPairs) : e.1 < e.2 ∧ e.2 < 13 := by
  simp only [varPartPairs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;>
    decide

private theorem mem_treeEdges_iff {p : ℕ} {a b : ℕ} :
    (a, b) ∈ treeEdges p ↔
      ∃ (h : Fin p) (t : Fin (2 ^ p)),
        let v := 3 + h.val * 2 ^ p + t.val
        (a = v ∧ b = vToNat (N := 0) (treeParent (N := 0) h t) ∧ h.val + 1 < p ∨
          a = v ∧ b = vToNat (N := 0) (treeParent (N := 0) h t) ∧
            t.val % 2 ^ h.val + 1 < 2 ^ h.val) ∨
        (a = 2 ∧ b = v ∧ ¬ t.val % 2 ^ h.val + 1 < 2 ^ h.val ∧ ¬ h.val + 1 < p) := by
  simp only [treeEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map]
  constructor
  · rintro ⟨h, hh, q', hq', b0, hb0, s, hs, heq⟩
    have hpow : 2 ^ (p - 1 - h) * 2 ^ (h + 1) = 2 ^ p := by
      rw [← pow_add, show p - 1 - h + (h + 1) = p by omega]
    have hpow2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ, mul_comm]
    have ht_lt : (2 * q' + b0) * 2 ^ h + s < 2 ^ p := by
      have hb1 : b0 ≤ 1 := by rcases hb0 with rfl | rfl <;> omega
      have h1 : 2 * q' + b0 + 1 ≤ 2 * 2 ^ (p - 1 - h) := by omega
      have h2 := Nat.mul_le_mul_right (2 ^ h) h1
      have hmul2 : 2 * 2 ^ (p - 1 - h) * 2 ^ h = 2 ^ p := by rw [← hpow, hpow2]; ring
      rw [Nat.add_mul, one_mul, hmul2] at h2
      omega
    let hf : Fin p := ⟨h, hh⟩
    let tf : Fin (2 ^ p) := ⟨(2 * q' + b0) * 2 ^ h + s, ht_lt⟩
    have hmod : tf.val % 2 ^ h = s := by
      change ((2 * q' + b0) * 2 ^ h + s) % 2 ^ h = s
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs]
    have hdiv : tf.val / 2 ^ (h + 1) = q' := by
      change ((2 * q' + b0) * 2 ^ h + s) / 2 ^ (h + 1) = q'
      rw [hpow2]
      have hmul : 2 * q' * 2 ^ h = q' * (2 * 2 ^ h) := by ring
      rcases hb0 with rfl | rfl
      · rw [add_zero, hmul]
        exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
      · rw [Nat.add_mul, one_mul, hmul]
        exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
    refine ⟨hf, tf, ?_⟩
    split_ifs at heq with hs1 hh1
    · rw [treeParent_step hf tf (by dsimp [hf]; rw [hmod]; exact hs1)]
      injection heq with ha hb
      left; right; refine ⟨by dsimp [hf, tf]; omega, ?_, by dsimp [hf]; rw [hmod]; exact hs1⟩
      rw [← hb]; dsimp only [vToNat, hf, tf]; omega
    · rw [treeParent_up hf tf (by dsimp [hf]; rw [hmod]; exact hs1) hh1]
      injection heq with ha hb
      left; left; refine ⟨by dsimp [hf, tf]; omega, ?_, hh1⟩
      rw [← hb]; dsimp only [vToNat, hf]; rw [hdiv, hpow2]; ring
    · injection heq with ha hb
      right; exact ⟨ha.symm, by dsimp [hf, tf]; omega, by dsimp [hf]; rw [hmod]; exact hs1, hh1⟩
  · rintro ⟨h, t, (⟨rfl, rfl, hh1⟩ | ⟨rfl, rfl, hs1⟩) | ⟨rfl, rfl, hs1, hh1⟩⟩
    · have hpow : 2 ^ (p - 1 - h.val) * 2 ^ (h.val + 1) = 2 ^ p := by
        rw [← pow_add, show p - 1 - h.val + (h.val + 1) = p by omega]
      have hpow2 : 2 ^ (h.val + 1) = 2 * 2 ^ h.val := by rw [pow_succ, mul_comm]
      let q' := t.val / 2 ^ (h.val + 1)
      let b0 := (t.val / 2 ^ h.val) % 2
      let s := t.val % 2 ^ h.val
      have hq' : q' < 2 ^ (p - 1 - h.val) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm, hpow]; exact t.isLt)
      have hb0 : b0 = 0 ∨ b0 = 1 := by omega
      have hs : s < 2 ^ h.val := Nat.mod_lt _ (Nat.two_pow_pos _)
      have ht_eq : (2 * q' + b0) * 2 ^ h.val + s = t.val := by
        have h1 : 2 * q' + b0 = t.val / 2 ^ h.val := by
          dsimp only [q', b0]; rw [pow_succ, ← Nat.div_div_eq_div_mul]
          exact Nat.div_add_mod _ 2
        rw [h1, mul_comm]; exact Nat.div_add_mod _ _
      have hv_eq :
          3 + h.val * 2 ^ p + (2 * q' + b0) * 2 ^ h.val + s = 3 + h.val * 2 ^ p + t.val := by
        rw [add_assoc (3 + h.val * 2 ^ p), ht_eq]
      refine ⟨h.val, h.isLt, q', hq', b0, hb0, s, hs, ?_⟩
      rw [hv_eq]
      by_cases hsn : s + 1 < 2 ^ h.val
      · rw [ite_eq_left hsn, treeParent_step h t hsn]; dsimp only [vToNat]; congr 1
      · rw [ite_eq_right hsn, ite_eq_left hh1, treeParent_up h t hsn hh1]
        dsimp only [vToNat, q']; congr 1; rw [hpow2]; ring
    · have hpow : 2 ^ (p - 1 - h.val) * 2 ^ (h.val + 1) = 2 ^ p := by
        rw [← pow_add, show p - 1 - h.val + (h.val + 1) = p by omega]
      let q' := t.val / 2 ^ (h.val + 1)
      let b0 := (t.val / 2 ^ h.val) % 2
      let s := t.val % 2 ^ h.val
      have hq' : q' < 2 ^ (p - 1 - h.val) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm, hpow]; exact t.isLt)
      have hb0 : b0 = 0 ∨ b0 = 1 := by omega
      have hs : s < 2 ^ h.val := Nat.mod_lt _ (Nat.two_pow_pos _)
      have ht_eq : (2 * q' + b0) * 2 ^ h.val + s = t.val := by
        have h1 : 2 * q' + b0 = t.val / 2 ^ h.val := by
          dsimp only [q', b0]; rw [pow_succ, ← Nat.div_div_eq_div_mul]
          exact Nat.div_add_mod _ 2
        rw [h1, mul_comm]; exact Nat.div_add_mod _ _
      have hv_eq :
          3 + h.val * 2 ^ p + (2 * q' + b0) * 2 ^ h.val + s = 3 + h.val * 2 ^ p + t.val := by
        rw [add_assoc (3 + h.val * 2 ^ p), ht_eq]
      refine ⟨h.val, h.isLt, q', hq', b0, hb0, s, hs, ?_⟩
      rw [hv_eq, ite_eq_left hs1, treeParent_step h t hs1]; dsimp only [vToNat]; congr 1
    · have hpow : 2 ^ (p - 1 - h.val) * 2 ^ (h.val + 1) = 2 ^ p := by
        rw [← pow_add, show p - 1 - h.val + (h.val + 1) = p by omega]
      let q' := t.val / 2 ^ (h.val + 1)
      let b0 := (t.val / 2 ^ h.val) % 2
      let s := t.val % 2 ^ h.val
      have hq' : q' < 2 ^ (p - 1 - h.val) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm, hpow]; exact t.isLt)
      have hb0 : b0 = 0 ∨ b0 = 1 := by omega
      have hs : s < 2 ^ h.val := Nat.mod_lt _ (Nat.two_pow_pos _)
      have ht_eq : (2 * q' + b0) * 2 ^ h.val + s = t.val := by
        have h1 : 2 * q' + b0 = t.val / 2 ^ h.val := by
          dsimp only [q', b0]; rw [pow_succ, ← Nat.div_div_eq_div_mul]
          exact Nat.div_add_mod _ 2
        rw [h1, mul_comm]; exact Nat.div_add_mod _ _
      have hv_eq :
          3 + h.val * 2 ^ p + (2 * q' + b0) * 2 ^ h.val + s = 3 + h.val * 2 ^ p + t.val := by
        rw [add_assoc (3 + h.val * 2 ^ p), ht_eq]
      refine ⟨h.val, h.isLt, q', hq', b0, hb0, s, hs, ?_⟩
      rw [hv_eq, ite_eq_right hs1, ite_eq_right hh1]

private theorem colorEdges_lt {n p : ℕ} {es : List (ℕ × ℕ)} (hp : 4 ≤ p) (hn : 3 ≤ n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hm : n + 3 * es.length ≤ 2 ^ p)
    {e : ℕ × ℕ} (he : e ∈ colorEdges n es p) :
    e.1 < e.2 ∧ e.2 < totalV (3 * n) p := by
  have h16 : 16 ≤ 2 ^ p := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hp
  have hov : 3 + 2 ^ p ≤ offVar p := by
    unfold offVar
    have : 1 * 2 ^ p ≤ p * 2 ^ p := Nat.mul_le_mul_right _ (by omega)
    omega
  have hop : offVar p + 13 * (3 * n) = offPath (3 * n) p := rfl
  have hoy : offPath (3 * n) p + 2 * (3 * n) * (2 ^ p - 4) = offY (3 * n) p := rfl
  have htv : offY (3 * n) p + 3 * 2 ^ p = totalV (3 * n) p := rfl
  simp only [colorEdges, List.mem_append, List.mem_singleton] at he
  rcases he with ((((((rfl | h) | h) | h) | h) | h) | h) | h
  · dsimp; omega
  · simp only [spokeEdges, List.mem_map, List.mem_range] at h
    obtain ⟨j, hj, rfl⟩ := h; dsimp; omega
  · rcases e with ⟨ea, eb⟩
    rw [mem_treeEdges_iff] at h
    obtain ⟨h', t', (⟨rfl, rfl, hh1⟩ | ⟨rfl, rfl, hs1⟩) | ⟨rfl, rfl, _, _⟩⟩ := h
    · have h1 := vToNat_bounds (N := 0) hp (treeParent h' t')
      have h2 := vToNat_bounds (N := 0) hp (.tree h' t')
      dsimp only [vToNat] at h2 ⊢
      by_cases hs : t'.val % 2 ^ h'.val + 1 < 2 ^ h'.val
      · rw [treeParent_step h' t' hs] at h1 ⊢
        dsimp only [vToNat] at h1 ⊢; omega
      · rw [treeParent_up h' t' hs hh1] at h1 ⊢
        dsimp only [vToNat] at h1 ⊢
        have hmul : (h'.val + 1) * 2 ^ p = h'.val * 2 ^ p + 2 ^ p := by rw [Nat.add_mul, one_mul]
        omega
    · have h1 := vToNat_bounds (N := 0) hp (treeParent h' t')
      have h2 := vToNat_bounds (N := 0) hp (.tree h' t')
      rw [treeParent_step h' t' hs1] at h1 ⊢
      dsimp only [vToNat] at h1 h2 ⊢; omega
    · have h2 := vToNat_bounds (N := 0) hp (.tree h' t')
      dsimp only [vToNat] at h2 ⊢; omega
  · simp only [varEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map] at h
    obtain ⟨i, hi, rfl | ⟨q, hq, rfl⟩⟩ := h
    · dsimp; omega
    · have := varPartPairs_lt hq; dsimp; omega
  · simp only [pathDEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map] at h
    obtain ⟨i, hi, b, hb0, rfl | rfl | ⟨k, hk, rfl⟩⟩ := h
    all_goals
      have hbi : 2 * i + b + 1 ≤ 2 * (3 * n) := by rcases hb0 with rfl | rfl <;> omega
      have hmul : (2 * i + b + 1) * (2 ^ p - 4) ≤ 2 * (3 * n) * (2 ^ p - 4) :=
        Nat.mul_le_mul_right _ hbi
      rw [Nat.add_mul, one_mul] at hmul
    · dsimp; split_ifs <;> omega
    · dsimp; omega
    · dsimp; omega
  · simp only [yVertEdges, List.mem_flatMap, List.mem_range, List.mem_append, litPairEdges,
      List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨j, hj, ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)⟩ := h <;> dsimp <;> omega
  · simp only [yEdgeEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_append, litPairEdges] at h
    obtain ⟨t, ht, c, hc, ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)⟩ := h
    all_goals
      have hge : es.getD t (0, 0) = es[t] := List.getD_eq_getElem _ _ ht
      have he' := hb es[t] (List.getElem_mem ht)
      try rw [hge]
      rcases hc with rfl | rfl | rfl <;> dsimp <;> omega
  · simp only [yPadEdges, List.mem_flatMap, List.mem_range] at h
    obtain ⟨j, hj, hmem⟩ := h
    split_ifs at hmem with hlt
    · cases hmem
    · simp only [List.mem_append, litPairEdges, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;> dsimp <;> omega

private theorem colorEdges_nodup {n p : ℕ} {es : List (ℕ × ℕ)} (hp : 4 ≤ p) (hn : 3 ≤ n)
    (hm : n + 3 * es.length ≤ 2 ^ p) :
    (colorEdges n es p).Nodup := by
  have h16 : 16 ≤ 2 ^ p := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hp
  have hov : 3 + 2 ^ p ≤ offVar p := by
    unfold offVar
    have : 1 * 2 ^ p ≤ p * 2 ^ p := Nat.mul_le_mul_right _ (by omega)
    omega
  -- Helper: show each block is Nodup and record its `(e.1, e.2)` region.
  have hnd_spoke : (spokeEdges p).Nodup :=
    List.nodup_range.map fun a b h => by injection h with _ h2; omega
  have hnd_tree : (treeEdges p).Nodup := by
    -- Inject `(h, q', b, s) ↦ v = 3 + h * m + (2 * q' + b) * 2 ^ h + s`.
    let f (h q' b s : ℕ) : ℕ × ℕ :=
      let v := 3 + h * 2 ^ p + (2 * q' + b) * 2 ^ h + s
      if s + 1 < 2 ^ h then (v, v + 1)
      else if h + 1 < p then (v, 3 + (h + 1) * 2 ^ p + 2 * q' * 2 ^ h)
      else (2, v)
    have hf_v : ∀ h < p, ∀ q' < 2 ^ (p - 1 - h), ∀ b ∈ ([0, 1] : List ℕ), ∀ s < 2 ^ h,
        let v := 3 + h * 2 ^ p + (2 * q' + b) * 2 ^ h + s
        3 ≤ v ∧ v < offVar p ∧
          ((f h q' b s).1 = v ∧ (f h q' b s).2 > v ∨ (f h q' b s).1 = 2 ∧ (f h q' b s).2 = v) := by
      intro h hh q' hq' b hb0 s hs
      have hpow : 2 ^ (p - 1 - h) * 2 ^ (h + 1) = 2 ^ p := by
        rw [← pow_add, show p - 1 - h + (h + 1) = p by omega]
      have hpow2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ, mul_comm]
      have h1 : 2 * q' + b + 1 ≤ 2 * 2 ^ (p - 1 - h) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb0
        rcases hb0 with rfl | rfl <;> omega
      have h2 := Nat.mul_le_mul_right (2 ^ h) h1
      have hmul2 : 2 * 2 ^ (p - 1 - h) * 2 ^ h = 2 ^ p := by rw [← hpow, hpow2]; ring
      rw [Nat.add_mul, one_mul, hmul2] at h2
      have h3 : (h + 1) * 2 ^ p ≤ p * 2 ^ p := Nat.mul_le_mul_right _ hh
      rw [Nat.add_mul, one_mul] at h3
      dsimp only [f, offVar]
      refine ⟨by omega, by omega, ?_⟩
      split_ifs with hs1 hh1
      · left; exact ⟨rfl, by omega⟩
      · left; refine ⟨rfl, ?_⟩; dsimp only; rw [Nat.add_mul h 1 (2 ^ p), one_mul]; omega
      · right; exact ⟨rfl, rfl⟩
    have hv_inj : ∀ h1 < p, ∀ q1 < 2 ^ (p - 1 - h1), ∀ b1 ∈ ([0, 1] : List ℕ), ∀ s1 < 2 ^ h1,
        ∀ h2 < p, ∀ q2 < 2 ^ (p - 1 - h2), ∀ b2 ∈ ([0, 1] : List ℕ), ∀ s2 < 2 ^ h2,
        3 + h1 * 2 ^ p + (2 * q1 + b1) * 2 ^ h1 + s1 =
        3 + h2 * 2 ^ p + (2 * q2 + b2) * 2 ^ h2 + s2 →
        h1 = h2 ∧ q1 = q2 ∧ b1 = b2 ∧ s1 = s2 := by
      intro h1 hh1 q1 hq1 b1 hb1 s1 hs1 h2 hh2 q2 hq2 b2 hb2 s2 hs2 heq
      have ht_lt : ∀ h q b s, h < p → q < 2 ^ (p - 1 - h) → b ∈ ([0, 1] : List ℕ) → s < 2 ^ h →
          (2 * q + b) * 2 ^ h + s < 2 ^ p := by
        intro h q b s hh hq hb0 hs
        have hpow : 2 ^ (p - 1 - h) * 2 ^ (h + 1) = 2 ^ p := by
          rw [← pow_add, show p - 1 - h + (h + 1) = p by omega]
        have hpow2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ, mul_comm]
        have h1' : 2 * q + b + 1 ≤ 2 * 2 ^ (p - 1 - h) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb0
          rcases hb0 with rfl | rfl <;> omega
        have h2' := Nat.mul_le_mul_right (2 ^ h) h1'
        have hmul2 : 2 * 2 ^ (p - 1 - h) * 2 ^ h = 2 ^ p := by rw [← hpow, hpow2]; ring
        rw [Nat.add_mul, one_mul, hmul2] at h2'
        omega
      have ht1 := ht_lt h1 q1 b1 s1 hh1 hq1 hb1 hs1
      have ht2 := ht_lt h2 q2 b2 s2 hh2 hq2 hb2 hs2
      have hh : h1 = h2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := Nat.mul_le_mul_right (2 ^ p) (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at this; omega
        · have := Nat.mul_le_mul_right (2 ^ p) (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at this; omega
      subst hh
      have hts : (2 * q1 + b1) * 2 ^ h1 + s1 = (2 * q2 + b2) * 2 ^ h1 + s2 := by omega
      have hqb : 2 * q1 + b1 = 2 * q2 + b2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := Nat.mul_le_mul_right (2 ^ h1) (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at this; omega
        · have := Nat.mul_le_mul_right (2 ^ h1) (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at this; omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb1 hb2
      have hq : q1 = q2 := by rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> omega
      have hb' : b1 = b2 := by omega
      have hs' : s1 = s2 := by rw [hq, hb'] at hts; omega
      exact ⟨rfl, hq, hb', hs'⟩
    have hf_inj : ∀ h1 < p, ∀ q1 < 2 ^ (p - 1 - h1), ∀ b1 ∈ ([0, 1] : List ℕ), ∀ s1 < 2 ^ h1,
        ∀ h2 < p, ∀ q2 < 2 ^ (p - 1 - h2), ∀ b2 ∈ ([0, 1] : List ℕ), ∀ s2 < 2 ^ h2,
        f h1 q1 b1 s1 = f h2 q2 b2 s2 → h1 = h2 ∧ q1 = q2 ∧ b1 = b2 ∧ s1 = s2 := by
      intro h1 hh1 q1 hq1 b1 hb1 s1 hs1 h2 hh2 q2 hq2 b2 hb2 s2 hs2 heq
      have hfv1 := hf_v h1 hh1 q1 hq1 b1 hb1 s1 hs1
      have hfv2 := hf_v h2 hh2 q2 hq2 b2 hb2 s2 hs2
      have hv_eq : 3 + h1 * 2 ^ p + (2 * q1 + b1) * 2 ^ h1 + s1 =
          3 + h2 * 2 ^ p + (2 * q2 + b2) * 2 ^ h2 + s2 := by
        rw [heq] at hfv1
        rcases hfv1.2.2 with ⟨e1, _⟩ | ⟨e1, e2⟩ <;>
          rcases hfv2.2.2 with ⟨e3, _⟩ | ⟨e3, e4⟩ <;> omega
      exact hv_inj h1 hh1 q1 hq1 b1 hb1 s1 hs1 h2 hh2 q2 hq2 b2 hb2 s2 hs2 hv_eq
    unfold treeEdges
    rw [List.nodup_flatMap]
    refine ⟨fun h hh => ?_,
      List.Pairwise.imp_of_mem (fun {h1 h2} hm1 hm2 hne => ?_) List.nodup_range⟩
    · rw [List.mem_range] at hh
      rw [List.nodup_flatMap]
      refine ⟨fun q' hq' => ?_,
        List.Pairwise.imp_of_mem (fun {q1 q2} hm1 hm2 hne => ?_) List.nodup_range⟩
      · rw [List.mem_range] at hq'
        rw [List.nodup_flatMap]
        refine ⟨fun b hb0 => ?_, List.Pairwise.imp_of_mem (fun {b1 b2} hm1 hm2 hne => ?_)
            (by decide : ([0, 1] : List ℕ).Nodup)⟩
        · exact List.nodup_range.map_on fun s1 hs1 s2 hs2 he =>
            (hf_inj h hh q' hq' b hb0 s1 (List.mem_range.mp hs1)
              h hh q' hq' b hb0 s2 (List.mem_range.mp hs2) he).2.2.2
        · intro x hx1 hx2
          simp only [List.mem_map, List.mem_range] at hx1 hx2
          obtain ⟨s1, hs1, rfl⟩ := hx1; obtain ⟨s2, hs2, he⟩ := hx2
          exact hne (hf_inj h hh q' hq' b1 hm1 s1 hs1 h hh q' hq' b2 hm2 s2 hs2 he.symm).2.2.1
      · intro x hx1 hx2
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx1 hx2
        obtain ⟨b1, hb1, s1, hs1, rfl⟩ := hx1; obtain ⟨b2, hb2, s2, hs2, he⟩ := hx2
        exact hne (hf_inj h hh q1 (List.mem_range.mp hm1) b1 hb1 s1 hs1
          h hh q2 (List.mem_range.mp hm2) b2 hb2 s2 hs2 he.symm).2.1
    · intro x hx1 hx2
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx1 hx2
      obtain ⟨q1, hq1, b1, hb1, s1, hs1, rfl⟩ := hx1
      obtain ⟨q2, hq2, b2, hb2, s2, hs2, he⟩ := hx2
      exact hne (hf_inj h1 (List.mem_range.mp hm1) q1 hq1 b1 hb1 s1 hs1
        h2 (List.mem_range.mp hm2) q2 hq2 b2 hb2 s2 hs2 he.symm).1
  have hnd_var : (varEdges (3 * n) p).Nodup := by
    unfold varEdges
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_, List.Pairwise.imp_of_mem (fun {i1 i2} _ _ hne => ?_) List.nodup_range⟩
    · rw [List.nodup_cons]
      refine ⟨?_, (by decide : varPartPairs.Nodup).map fun a b h => by
        injection h with h1 h2; exact Prod.ext (by omega) (by omega)⟩
      simp only [List.mem_map, Prod.mk.injEq, not_exists, not_and]
      intro e _ h1 _; unfold offVar at h1; omega
    · intro x hx1 hx2
      simp only [List.mem_cons, List.mem_map] at hx1 hx2
      rcases hx1 with rfl | ⟨e1, he1, rfl⟩ <;> rcases hx2 with h | ⟨e2, he2, h⟩
      · injection h with _ h2; omega
      · injection h with h1 _; unfold offVar at h1; omega
      · injection h with h1 _; unfold offVar at h1; omega
      · injection h with h1 _; have := varPartPairs_lt he1; have := varPartPairs_lt he2; omega
  have hnd_pathD : (pathDEdges (3 * n) p).Nodup := by
    unfold pathDEdges
    have hd : 12 ≤ 2 ^ p - 4 := by omega
    rw [List.nodup_flatMap]
    refine ⟨fun i hi => ?_,
      List.Pairwise.imp_of_mem (fun {i1 i2} hm1 hm2 hne => ?_) List.nodup_range⟩
    · have hi' : i < 3 * n := List.mem_range.mp hi
      rw [List.nodup_flatMap]
      refine ⟨fun b _ => ?_, List.Pairwise.imp_of_mem (fun {b1 b2} hm1 hm2 hne => ?_)
          (by decide : ([0, 1] : List ℕ).Nodup)⟩
      · rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, List.nodup_range.map fun a b h => by injection h with h1 _; omega⟩
        · simp only [List.mem_cons, List.mem_map, List.mem_range, Prod.mk.injEq, not_or, not_exists,
            not_and]
          refine ⟨fun h _ => by unfold offVar at h; split_ifs at h <;> omega, fun k _ h _ => ?_⟩
          unfold offPath at h; split_ifs at h <;> omega
        · simp only [List.mem_map, List.mem_range, Prod.mk.injEq, not_exists, not_and]
          intro k _ h _; unfold offPath offVar at h; omega
      · intro x hx1 hx2
        have hpos : 0 < 2 ^ p - 4 := by omega
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hx1 hx2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
        have hmul_ne : ∀ k1 < 2 ^ p - 4, ∀ k2 < 2 ^ p - 4,
            (2 * i + b1) * (2 ^ p - 4) + k1 ≠ (2 * i + b2) * (2 ^ p - 4) + k2 := by
          intro k1 hk1 k2 hk2 heq
          rcases lt_or_gt_of_ne (show 2 * i + b1 ≠ 2 * i + b2 by omega) with hlt | hlt
          · have := Nat.mul_le_mul_right (2 ^ p - 4) (Nat.succ_le_of_lt hlt)
            rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at this; omega
          · have := Nat.mul_le_mul_right (2 ^ p - 4) (Nat.succ_le_of_lt hlt)
            rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at this; omega
        rcases hx1 with rfl | rfl | ⟨k1, hk1, rfl⟩ <;> rcases hx2 with h | h | ⟨k2, hk2, h⟩
        · injection h with _ h2; exact hmul_ne 0 (by omega) 0 (by omega) (by omega)
        · injection h with h1 _; unfold offVar at h1; split_ifs at h1 <;> omega
        · injection h with h1 _; unfold offPath at h1; split_ifs at h1 <;> omega
        · injection h with h1 _; unfold offVar at h1; split_ifs at h1 <;> omega
        · injection h with _ h2
          exact hmul_ne (2 ^ p - 4 - 1) (by omega) (2 ^ p - 4 - 1) (by omega) (by omega)
        · injection h with h1 _; unfold offPath offVar at h1; omega
        · injection h with h1 _; unfold offPath at h1; split_ifs at h1 <;> omega
        · injection h with h1 _; unfold offPath offVar at h1; omega
        · injection h with h1 _; exact hmul_ne k1 (by omega) k2 (by omega) (by omega)
    · have hi1 : i1 < 3 * n := List.mem_range.mp hm1
      have hi2 : i2 < 3 * n := List.mem_range.mp hm2
      intro x hx1 hx2
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range] at hx1 hx2
      obtain ⟨b1, hb1, hx1⟩ := hx1; obtain ⟨b2, hb2, hx2⟩ := hx2
      have hmul_ne : ∀ k1 < 2 ^ p - 4, ∀ k2 < 2 ^ p - 4,
          (2 * i1 + b1) * (2 ^ p - 4) + k1 ≠ (2 * i2 + b2) * (2 ^ p - 4) + k2 := by
        intro k1 hk1 k2 hk2 heq
        have hbne : 2 * i1 + b1 ≠ 2 * i2 + b2 := by
          rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> omega
        rcases lt_or_gt_of_ne hbne with hlt | hlt
        · have := Nat.mul_le_mul_right (2 ^ p - 4) (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at this; omega
        · have := Nat.mul_le_mul_right (2 ^ p - 4) (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at this; omega
      rcases hx1 with rfl | rfl | ⟨k1, hk1, rfl⟩ <;> rcases hx2 with h | h | ⟨k2, hk2, h⟩
      · injection h with _ h2; exact hmul_ne 0 (by omega) 0 (by omega) (by omega)
      · injection h with h1 _; unfold offVar at h1; split_ifs at h1 <;> omega
      · injection h with h1 _; unfold offPath at h1; split_ifs at h1 <;> omega
      · injection h with h1 _; unfold offVar at h1; split_ifs at h1 <;> omega
      · injection h with _ h2
        exact hmul_ne (2 ^ p - 4 - 1) (by omega) (2 ^ p - 4 - 1) (by omega) (by omega)
      · injection h with h1 _; unfold offPath offVar at h1; omega
      · injection h with h1 _; unfold offPath at h1; split_ifs at h1 <;> omega
      · injection h with h1 _; unfold offPath offVar at h1; omega
      · injection h with h1 _; exact hmul_ne k1 (by omega) k2 (by omega) (by omega)
  have hnd_clause : ∀ j < 2 ^ p, ∀ l0 l1 l2 : ℕ × Bool,
      (litPairEdges (3 * n) p j 0 l0 ++ litPairEdges (3 * n) p j 1 l1 ++
        litPairEdges (3 * n) p j 2 l2).Nodup := by
    intro j hj l0 l1 l2
    have hneq : ∀ (l : ℕ × Bool), 3 + j ≠ offVar p + 13 * l.1 + if l.2 then 4 else 9 := fun l => by
      split_ifs <;> omega
    have hgen : ∀ (a0 b0 a1 b1 a2 b2 y : ℕ), a0 ≠ b0 → a1 ≠ b1 → a2 ≠ b2 →
        [(a0, y), (b0, y), (a1, y + 1), (b1, y + 1), (a2, y + 2), (b2, y + 2)].Nodup := by
      intro a0 b0 a1 b1 a2 b2 y h0 h1 h2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        not_or, not_and, List.nodup_nil, and_true]
      refine ⟨⟨h0, fun _ h => by omega, fun _ h => by omega,
        fun _ h => by omega, fun _ h => by omega⟩,
        ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩,
        ⟨h1, fun _ h => by omega, fun _ h => by omega⟩,
        ⟨fun _ h => by omega, fun _ h => by omega⟩, ⟨h2, not_false⟩⟩
    simpa only [litPairEdges, List.cons_append, List.nil_append, add_zero] using
      hgen (3 + j) _ (3 + j) _ (3 + j) _ (offY (3 * n) p + 3 * j) (hneq l0) (hneq l1) (hneq l2)
  have hnd_yVert : (yVertEdges n p).Nodup := by
    unfold yVertEdges
    rw [List.nodup_flatMap]
    refine ⟨fun j hj => hnd_clause j (by rw [List.mem_range] at hj; omega) _ _ _,
      List.Pairwise.imp_of_mem (fun {j1 j2} _ _ hne x hx1 hx2 => ?_) List.nodup_range⟩
    simp only [List.mem_append, litPairEdges, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
    rcases hx1 with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
      rcases hx2 with ((h | h) | (h | h)) | (h | h) <;>
      (injection h with _ h2; omega)
  have hnd_yEdge : (yEdgeEdges n es p).Nodup := by
    unfold yEdgeEdges
    rw [List.nodup_flatMap]
    refine ⟨fun t ht => ?_,
      List.Pairwise.imp_of_mem (fun {t1 t2} _ _ hne x hx1 hx2 => ?_) List.nodup_range⟩
    · rw [List.mem_range] at ht
      rw [List.nodup_flatMap]
      refine ⟨fun c hc => hnd_clause (n + 3 * t + c) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;> omega) _ _ _,
        List.Pairwise.imp_of_mem (fun {c1 c2} hm1 hm2 hne x hx1 hx2 => ?_)
          (by decide : ([0, 1, 2] : List ℕ).Nodup)⟩
      simp only [List.mem_append, litPairEdges, List.mem_cons, List.not_mem_nil,
        or_false] at hx1 hx2
      rcases hx1 with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
        rcases hx2 with ((h | h) | (h | h)) | (h | h) <;>
        (injection h with _ h2; omega)
    · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_append,
        litPairEdges] at hx1 hx2
      obtain ⟨c1, hc1, hx1⟩ := hx1; obtain ⟨c2, hc2, hx2⟩ := hx2
      rcases hx1 with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
        rcases hx2 with ((h | h) | (h | h)) | (h | h) <;>
        (injection h with _ h2;
         rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> omega)
  have hnd_yPad : (yPadEdges n es p).Nodup := by
    unfold yPadEdges
    rw [List.nodup_flatMap]
    refine ⟨fun j hj => ?_,
      List.Pairwise.imp_of_mem (fun {j1 j2} _ _ hne x hx1 hx2 => ?_) List.nodup_range⟩
    · split_ifs
      · exact List.nodup_nil
      · exact hnd_clause j (List.mem_range.mp hj) _ _ _
    · dsimp only at hx1 hx2
      split_ifs at hx1 hx2
      · simp at hx1
      · simp at hx1
      · simp at hx2
      · simp only [List.mem_append, litPairEdges, List.mem_cons, List.not_mem_nil,
          or_false] at hx1 hx2
        rcases hx1 with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
          rcases hx2 with ((h | h) | (h | h)) | (h | h) <;>
          (injection h with _ h2; omega)
  -- Region bounds for pairwise disjointness of the 8 blocks!
  have hr_spoke : ∀ e ∈ spokeEdges p, e.1 = 0 ∧ 3 ≤ e.2 ∧ e.2 < offVar p := by
    intro e he; simp only [spokeEdges, List.mem_map, List.mem_range] at he
    obtain ⟨j, hj, rfl⟩ := he; dsimp; omega
  have hr_tree : ∀ e ∈ treeEdges p,
      (e.1 = 2 ∨ 3 ≤ e.1) ∧ e.1 < offVar p ∧ 3 ≤ e.2 ∧ e.2 < offVar p := by
    rintro ⟨ea, eb⟩ he; rw [mem_treeEdges_iff] at he
    obtain ⟨h', t', (⟨rfl, rfl, hh1⟩ | ⟨rfl, rfl, hs1⟩) | ⟨rfl, rfl, _, _⟩⟩ := he
    · have h1 := vToNat_bounds (N := 0) hp (treeParent h' t')
      have h2 := vToNat_bounds (N := 0) hp (.tree h' t')
      dsimp only [vToNat] at h2 ⊢
      by_cases hs : t'.val % 2 ^ h'.val + 1 < 2 ^ h'.val
      · rw [treeParent_step h' t' hs] at h1 ⊢; dsimp only [vToNat] at h1 ⊢; omega
      · rw [treeParent_up h' t' hs hh1] at h1 ⊢; dsimp only [vToNat] at h1 ⊢; omega
    · have h1 := vToNat_bounds (N := 0) hp (treeParent h' t')
      have h2 := vToNat_bounds (N := 0) hp (.tree h' t')
      rw [treeParent_step h' t' hs1] at h1 ⊢
      dsimp only [vToNat] at h1 h2 ⊢; omega
    · have h2 := vToNat_bounds (N := 0) hp (.tree h' t')
      dsimp only [vToNat] at h2 ⊢; omega
  have hr_var : ∀ e ∈ varEdges (3 * n) p, offVar p ≤ e.2 ∧ e.2 < offPath (3 * n) p := by
    intro e he
    simp only [varEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map] at he
    obtain ⟨i, hi, rfl | ⟨q, hq, rfl⟩⟩ := he
    · dsimp; unfold offPath; omega
    · have := varPartPairs_lt hq; dsimp; unfold offPath; omega
  have hr_pathD : ∀ e ∈ pathDEdges (3 * n) p, offPath (3 * n) p ≤ e.2 ∧ e.2 < offY (3 * n) p := by
    intro e he
    simp only [pathDEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map] at he
    obtain ⟨i, hi, b, hb0, h⟩ := he
    have hbi : 2 * i + b + 1 ≤ 2 * (3 * n) := by rcases hb0 with rfl | rfl <;> omega
    have hmul : (2 * i + b + 1) * (2 ^ p - 4) ≤ 2 * (3 * n) * (2 ^ p - 4) :=
      Nat.mul_le_mul_right _ hbi
    rw [Nat.add_mul, one_mul] at hmul
    unfold offY
    rcases h with rfl | rfl | ⟨k, hk, rfl⟩ <;> dsimp <;> omega
  have hr_yV : ∀ e ∈ yVertEdges n p, offY (3 * n) p ≤ e.2 ∧ e.2 < offY (3 * n) p + 3 * n := by
    intro e he; simp only [yVertEdges, List.mem_flatMap, List.mem_range, List.mem_append,
      litPairEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain ⟨j, hj, ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)⟩ := he <;> dsimp <;> omega
  have hr_yE : ∀ e ∈ yEdgeEdges n es p,
      offY (3 * n) p + 3 * n ≤ e.2 ∧ e.2 < offY (3 * n) p + 3 * (n + 3 * es.length) := by
    intro e he; simp only [yEdgeEdges, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_append, litPairEdges] at he
    obtain ⟨t, ht, c, hc, ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)⟩ := he <;>
      rcases hc with rfl | rfl | rfl <;> dsimp <;> omega
  have hr_yP : ∀ e ∈ yPadEdges n es p, offY (3 * n) p + 3 * (n + 3 * es.length) ≤ e.2 := by
    intro e he; simp only [yPadEdges, List.mem_flatMap, List.mem_range] at he
    obtain ⟨j, hj, hmem⟩ := he
    split_ifs at hmem with hlt
    · cases hmem
    · simp only [List.mem_append, litPairEdges, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;> dsimp <;> omega
  have hov_le : offVar p ≤ offPath (3 * n) p := by unfold offPath; omega
  have hop_le : offPath (3 * n) p ≤ offY (3 * n) p := by unfold offY; omega
  unfold colorEdges
  repeat rw [List.nodup_append]
  refine ⟨⟨⟨⟨⟨⟨⟨List.nodup_singleton _, hnd_spoke, fun a ha b hb hab => by
      subst hab; rw [List.mem_singleton] at ha
      have := hr_spoke _ hb; rw [ha] at this; dsimp at this; omega⟩,
    hnd_tree, fun a ha b hb hab => by
      subst hab; simp only [List.mem_append, List.mem_singleton] at ha
      have h2 := hr_tree _ hb
      rcases ha with rfl | ha
      · dsimp at h2; omega
      · have h1 := hr_spoke _ ha; omega⟩,
    hnd_var, fun a ha b hb hab => by
      subst hab; simp only [List.mem_append, List.mem_singleton] at ha
      have h2 := hr_var _ hb
      rcases ha with (rfl | ha) | ha
      · dsimp at h2; omega
      · have h1 := hr_spoke _ ha; omega
      · have h1 := hr_tree _ ha; omega⟩,
    hnd_pathD, fun a ha b hb hab => by
      subst hab; simp only [List.mem_append, List.mem_singleton] at ha
      have h2 := hr_pathD _ hb
      rcases ha with ((rfl | ha) | ha) | ha
      · dsimp at h2; omega
      · have h1 := hr_spoke _ ha; omega
      · have h1 := hr_tree _ ha; omega
      · have h1 := hr_var _ ha; omega⟩,
    hnd_yVert, fun a ha b hb hab => by
      subst hab; simp only [List.mem_append, List.mem_singleton] at ha
      have h2 := hr_yV _ hb
      rcases ha with (((rfl | ha) | ha) | ha) | ha
      · dsimp at h2; omega
      · have h1 := hr_spoke _ ha; omega
      · have h1 := hr_tree _ ha; omega
      · have h1 := hr_var _ ha; omega
      · have h1 := hr_pathD _ ha; omega⟩,
    hnd_yEdge, fun a ha b hb hab => by
      subst hab; simp only [List.mem_append, List.mem_singleton] at ha
      have h2 := hr_yE _ hb
      rcases ha with ((((rfl | ha) | ha) | ha) | ha) | ha
      · dsimp at h2; omega
      · have h1 := hr_spoke _ ha; omega
      · have h1 := hr_tree _ ha; omega
      · have h1 := hr_var _ ha; omega
      · have h1 := hr_pathD _ ha; omega
      · have h1 := hr_yV _ ha; omega⟩,
    hnd_yPad, fun a ha b hb hab => by
      subst hab; simp only [List.mem_append, List.mem_singleton] at ha
      have h2 := hr_yP _ hb
      rcases ha with (((((rfl | ha) | ha) | ha) | ha) | ha) | ha
      · dsimp at h2; omega
      · have h1 := hr_spoke _ ha; omega
      · have h1 := hr_tree _ ha; omega
      · have h1 := hr_var _ ha; omega
      · have h1 := hr_pathD _ ha; omega
      · have h1 := hr_yV _ ha; omega
      · have h1 := hr_yE _ ha; omega⟩

private theorem colorEdges_iff_hAdj {n p : ℕ} {es : List (ℕ × ℕ)} (hp : 4 ≤ p) (hn : 3 ≤ n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hm : n + 3 * es.length ≤ 2 ^ p)
    (x₀ y₀ : V (3 * n) p) :
    ((vToNat x₀, vToNat y₀) ∈ colorEdges n es p ∨ (vToNat y₀, vToNat x₀) ∈ colorEdges n es p) ↔
      (HAdj hp (colorLit n es p hn hb) x₀ y₀ ∨ HAdj hp (colorLit n es p hn hb) y₀ x₀) := by
  let lit := colorLit n es p hn hb
  have h16 : 16 ≤ 2 ^ p := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hp
  have hinj := vToNat_inj (N := 3 * n) hp
  -- First characterize the union of the three `y` edge blocks directly in terms of `lit`.
  have hy_iff : ∀ (a b : ℕ),
      ((a, b) ∈ yVertEdges n p ∨ (a, b) ∈ yEdgeEdges n es p ∨ (a, b) ∈ yPadEdges n es p) ↔
        ∃ (j : Fin (2 ^ p)) (s : Fin 3),
          (a, b) ∈ litPairEdges (3 * n) p j.val s.val ((lit j s).1.val, (lit j s).2) := by
    intro a b
    constructor
    · rintro (h | h | h)
      · simp only [yVertEdges, List.mem_flatMap, List.mem_range, List.mem_append] at h
        obtain ⟨j, hj, (h0 | h1) | h2⟩ := h
        · refine ⟨⟨j, by omega⟩, ⟨0, by decide⟩, ?_⟩
          simpa [lit, colorLit, hj] using h0
        · refine ⟨⟨j, by omega⟩, ⟨1, by decide⟩, ?_⟩
          simpa [lit, colorLit, hj] using h1
        · refine ⟨⟨j, by omega⟩, ⟨2, by decide⟩, ?_⟩
          simpa [lit, colorLit, hj] using h2
      · simp only [yEdgeEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_append] at h
        obtain ⟨t, ht, c, hc, h3⟩ := h
        have hc3 : c < 3 := by rcases hc with rfl | rfl | rfl <;> omega
        let j : Fin (2 ^ p) := ⟨n + 3 * t + c, by omega⟩
        have hj1 : ¬ j.val < n := by dsimp [j]; omega
        have hj2 : j.val < n + 3 * es.length := by dsimp [j]; omega
        have ht_eq : (j.val - n) / 3 = t := by dsimp [j]; omega
        have hc_eq : (j.val - n) % 3 = c := by dsimp [j]; omega
        have hge : es.getD t (0, 0) = es[t] := List.getD_eq_getElem _ _ ht
        rcases h3 with (h0 | h1) | h2
        · rw [hge] at h0; refine ⟨j, ⟨0, by decide⟩, ?_⟩
          simpa [lit, colorLit, hj1, hj2, ht_eq, hc_eq] using h0
        · rw [hge] at h1; refine ⟨j, ⟨1, by decide⟩, ?_⟩
          simpa [lit, colorLit, hj1, hj2, ht_eq, hc_eq] using h1
        · rw [hge] at h2; refine ⟨j, ⟨2, by decide⟩, ?_⟩
          simpa [lit, colorLit, hj1, hj2, ht_eq, hc_eq] using h2
      · simp only [yPadEdges, List.mem_flatMap, List.mem_range] at h
        obtain ⟨j, hj, hmem⟩ := h
        split_ifs at hmem with hlt
        · cases hmem
        · simp only [List.mem_append] at hmem
          have h1 : ¬ j < n := by omega
          rcases hmem with (h0 | h1') | h2
          · refine ⟨⟨j, hj⟩, ⟨0, by decide⟩, ?_⟩
            simpa [lit, colorLit, h1, hlt] using h0
          · refine ⟨⟨j, hj⟩, ⟨1, by decide⟩, ?_⟩
            simpa [lit, colorLit, h1, hlt] using h1'
          · refine ⟨⟨j, hj⟩, ⟨2, by decide⟩, ?_⟩
            simpa [lit, colorLit, h1, hlt] using h2
    · rintro ⟨j, s, hmem⟩
      by_cases h1 : j.val < n
      · left
        simp only [yVertEdges, List.mem_flatMap, List.mem_range, List.mem_append]
        refine ⟨j.val, h1, ?_⟩
        simp only [lit, colorLit, h1, dite_true] at hmem
        fin_cases s
        · exact Or.inl (Or.inl (by simpa using hmem))
        · exact Or.inl (Or.inr (by simpa using hmem))
        · exact Or.inr (by simpa using hmem)
      · by_cases h2 : j.val < n + 3 * es.length
        · right; left
          simp only [yEdgeEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
            or_false, List.mem_append]
          let t := (j.val - n) / 3
          let c := (j.val - n) % 3
          have ht : t < es.length := Nat.div_lt_of_lt_mul (by omega)
          have hge : es.getD t (0, 0) = es[t] := List.getD_eq_getElem _ _ ht
          have hj_eq : n + 3 * t + c = j.val := by dsimp [t, c]; omega
          refine ⟨t, ht, c, by dsimp [c]; omega, ?_⟩
          rw [hge, hj_eq]
          simp only [lit, colorLit, h1, h2, dite_false, dite_true] at hmem
          fin_cases s
          · exact Or.inl (Or.inl (by simpa [t, c] using hmem))
          · exact Or.inl (Or.inr (by simpa [t, c] using hmem))
          · exact Or.inr (by simpa [t, c] using hmem)
        · right; right
          simp only [yPadEdges, List.mem_flatMap, List.mem_range]
          refine ⟨j.val, j.isLt, ?_⟩
          rw [ite_eq_right h2]
          simp only [List.mem_append]
          simp only [lit, colorLit, h1, h2, dite_false] at hmem
          fin_cases s
          · exact Or.inl (Or.inl (by simpa using hmem))
          · exact Or.inl (Or.inr (by simpa using hmem))
          · exact Or.inr (by simpa using hmem)
  -- Check both directions between `colorEdges` and `HAdj`!
  have hfwd : ∀ (x y : V (3 * n) p),
      (vToNat x, vToNat y) ∈ colorEdges n es p → HAdj hp lit x y ∨ HAdj hp lit y x := by
    intro x y hmem
    simp only [colorEdges, List.mem_append, List.mem_singleton] at hmem
    have hY : ((vToNat x, vToNat y) ∈ yVertEdges n p ∨
        (vToNat x, vToNat y) ∈ yEdgeEdges n es p ∨
        (vToNat x, vToNat y) ∈ yPadEdges n es p) → HAdj hp lit x y ∨ HAdj hp lit y x := by
      intro hy
      obtain ⟨j, s, hm'⟩ := (hy_iff _ _).mp hy
      simp only [litPairEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
      rcases hm' with ⟨hx, hy'⟩ | ⟨hx, hy'⟩
      · have hx' : x = leaf hp j := hinj (by simpa [vToNat, leaf_eq] using hx)
        have hy'' : y = .y j s := hinj (by simpa [vToNat] using hy')
        subst hx'; subst hy''
        exact Or.inl ((hAdj_iff hp lit _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨j, s, rfl, rfl⟩))))))))))
      · have hx' : x = .var (lit j s).1 (VarPart.pole (lit j s).2) := hinj (by
          cases hpol : (lit j s).2 <;>
            simpa [vToNat, VarPart.pole_true, VarPart.pole_false,
              VarPart.toNat_a5, VarPart.toNat_b5, hpol] using hx)
        have hy'' : y = .y j s := hinj (by simpa [vToNat] using hy')
        subst hx'; subst hy''
        exact Or.inl ((hAdj_iff hp lit _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr ⟨j, s, rfl, rfl⟩))))))))))
    rcases hmem with ((((((h | h) | h) | h) | h) | h) | h) | h
    · injection h with hx hy'
      have hx' : x = .u := hinj hx; have hy'' : y = .u' := hinj hy'
      subst hx'; subst hy''; exact Or.inl ((hAdj_iff hp lit _ _).mpr (Or.inl ⟨rfl, rfl⟩))
    · simp only [spokeEdges, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j, hj, hx, hy'⟩ := h
      have hx' : x = .u := hinj hx.symm
      have hy'' : y = leaf hp ⟨j, hj⟩ := hinj (by simpa [vToNat, leaf_eq] using hy'.symm)
      subst hx'; subst hy''
      exact Or.inl ((hAdj_iff hp lit _ _).mpr (Or.inr (Or.inl ⟨⟨j, hj⟩, rfl, rfl⟩)))
    · rw [mem_treeEdges_iff] at h
      obtain ⟨h', t', (⟨hx, hy', hh1⟩ | ⟨hx, hy', hs1⟩) | ⟨hx, hy', hs1, hh1⟩⟩ := h
      · have hx' : x = .tree h' t' := hinj hx
        have hy'' : y = treeParent h' t' := hinj (by
          rw [hy']
          by_cases hs : t'.val % 2 ^ h'.val + 1 < 2 ^ h'.val
          · rw [treeParent_step h' t' hs, treeParent_step h' t' hs]; rfl
          · rw [treeParent_up h' t' hs hh1, treeParent_up h' t' hs hh1]; rfl)
        subst hx'; subst hy''
        exact Or.inl ((hAdj_iff hp lit _ _).mpr (Or.inr (Or.inr (Or.inl ⟨h', t', rfl, rfl⟩))))
      · have hx' : x = .tree h' t' := hinj hx
        have hy'' : y = treeParent h' t' := hinj (by
          rw [hy', treeParent_step h' t' hs1, treeParent_step h' t' hs1]; rfl)
        subst hx'; subst hy''
        exact Or.inl ((hAdj_iff hp lit _ _).mpr (Or.inr (Or.inr (Or.inl ⟨h', t', rfl, rfl⟩))))
      · have hx' : x = .r := hinj hx
        have hy'' : y = .tree h' t' := hinj hy'
        have hpar : treeParent (N := 3 * n) h' t' = .r := treeParent_root h' t' hs1 hh1
        subst hx'; subst hy''
        exact Or.inr ((hAdj_iff hp lit _ _).mpr (Or.inr (Or.inr (Or.inl ⟨h', t', rfl, hpar.symm⟩))))
    · simp only [varEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map,
        Prod.mk.injEq] at h
      obtain ⟨i, hi, ⟨hx, hy'⟩ | ⟨q, hq, hx, hy'⟩⟩ := h
      · have hx' : x = .u := hinj hx
        have hy'' : y = .var ⟨i, hi⟩ .v3 := hinj (by simpa [vToNat, VarPart.toNat_v3] using hy')
        subst hx'; subst hy''
        exact Or.inl ((hAdj_iff hp lit _ _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i, hi⟩, rfl, rfl⟩))))))
      · have hqlt := varPartPairs_lt hq
        let p1 := VarPart.fromNat q.1; let p2 := VarPart.fromNat q.2
        have hx' : x = .var ⟨i, hi⟩ p1 := hinj (by
          simpa [vToNat, p1, VarPart.toNat_fromNat (by omega : q.1 < 13)] using hx.symm)
        have hy'' : y = .var ⟨i, hi⟩ p2 := hinj (by
          simpa [vToNat, p2, VarPart.toNat_fromNat hqlt.2] using hy'.symm)
        have hadj : p1.adj p2 := (varPartPairs_iff p1 p2).mp (Or.inl (by
          rwa [VarPart.toNat_fromNat (by omega : q.1 < 13), VarPart.toNat_fromNat hqlt.2]))
        subst hx'; subst hy''
        exact Or.inl ((hAdj_iff hp lit _ _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i, hi⟩, p1, p2, rfl, rfl, hadj⟩)))))
    · simp only [pathDEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_map, Prod.mk.injEq] at h
      obtain ⟨i, hi, b, hb0, ⟨hx, hy'⟩ | ⟨hx, hy'⟩ | ⟨k, hk, hx, hy'⟩⟩ := h
      · let pos : Bool := decide (b = 0)
        have hx' : x = .var ⟨i, hi⟩ (VarPart.pole pos) := hinj (by
          rcases hb0 with rfl | rfl <;>
            simpa [pos, vToNat, VarPart.pole_true, VarPart.pole_false,
              VarPart.toNat_a5, VarPart.toNat_b5] using hx)
        have hy'' : y = .pathD ⟨i, hi⟩ pos ⟨0, by omega⟩ := hinj (by
          rcases hb0 with rfl | rfl <;> simpa [pos, vToNat] using hy')
        rw [hx', hy'']
        exact Or.inl ((hAdj_iff hp lit _ _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i, hi⟩, pos, rfl, rfl⟩)))))))
      · let pos : Bool := decide (b = 0)
        have hx' : x = .r := hinj hx
        have hy'' : y = .pathD ⟨i, hi⟩ pos ⟨2 ^ p - 4 - 1, by omega⟩ := hinj (by
          rcases hb0 with rfl | rfl <;> simpa [pos, vToNat] using hy')
        exact Or.inl ((hAdj_iff hp lit _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨⟨i, hi⟩, pos, ⟨2 ^ p - 4 - 1, by omega⟩, hx', hy'',
            by dsimp; omega⟩)))))))))
      · let pos : Bool := decide (b = 0)
        have hx' : x = .pathD ⟨i, hi⟩ pos ⟨k, by omega⟩ := hinj (by
          rw [← hx]; rcases hb0 with rfl | rfl <;> simp [pos, vToNat])
        have hy'' : y = .pathD ⟨i, hi⟩ pos ⟨k + 1, by omega⟩ := hinj (by
          rw [← hy']; rcases hb0 with rfl | rfl <;> simp [pos, vToNat, add_assoc])
        exact Or.inl ((hAdj_iff hp lit _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨⟨i, hi⟩, pos, ⟨k, by omega⟩, ⟨k + 1, by omega⟩, hx', hy'', rfl⟩))))))))
    · exact hY (Or.inl h)
    · exact hY (Or.inr (Or.inl h))
    · exact hY (Or.inr (Or.inr h))
  have hbwd : ∀ (x y : V (3 * n) p), HAdj hp lit x y →
      (vToNat x, vToNat y) ∈ colorEdges n es p ∨ (vToNat y, vToNat x) ∈ colorEdges n es p := by
    intro x y h
    rw [hAdj_iff] at h
    simp only [colorEdges, List.mem_append, List.mem_singleton]
    rcases h with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨h', t', rfl, rfl⟩ |
        ⟨i, p1, p2, rfl, rfl, hp12⟩ | ⟨i, rfl, rfl⟩ | ⟨i, pos, rfl, rfl⟩ |
        ⟨i, pos, k, k', rfl, rfl, hk⟩ | ⟨i, pos, k, rfl, rfl, hk⟩ |
        ⟨j, s, rfl, rfl⟩ | ⟨j, s, rfl, rfl⟩
    · left; left; left; left; left; left; left; left; rfl
    · left; left; left; left; left; left; left; right
      simp only [spokeEdges, List.mem_map, List.mem_range]
      exact ⟨j.val, j.isLt, by simp [vToNat, leaf_eq]⟩
    · by_cases hs1 : t'.val % 2 ^ h'.val + 1 < 2 ^ h'.val
      · left; left; left; left; left; left; right
        rw [mem_treeEdges_iff]
        refine ⟨h', t', Or.inl (Or.inr ⟨rfl, ?_, hs1⟩)⟩
        rw [treeParent_step h' t' hs1, treeParent_step h' t' hs1]; rfl
      · by_cases hh1 : h'.val + 1 < p
        · left; left; left; left; left; left; right
          rw [mem_treeEdges_iff]
          refine ⟨h', t', Or.inl (Or.inl ⟨rfl, ?_, hh1⟩)⟩
          rw [treeParent_up h' t' hs1 hh1, treeParent_up h' t' hs1 hh1]; rfl
        · right; left; left; left; left; left; right
          rw [mem_treeEdges_iff]
          refine ⟨h', t', Or.inr ⟨?_, rfl, hs1, hh1⟩⟩
          rw [treeParent_root h' t' hs1 hh1]; rfl
    · rcases (varPartPairs_iff p1 p2).mpr hp12 with hm' | hm'
      · left; left; left; left; left; right
        simp only [varEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map]
        exact ⟨i.val, i.isLt, Or.inr ⟨(p1.toNat, p2.toNat), hm', rfl⟩⟩
      · right; left; left; left; left; right
        simp only [varEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map]
        exact ⟨i.val, i.isLt, Or.inr ⟨(p2.toNat, p1.toNat), hm', rfl⟩⟩
    · left; left; left; left; left; right
      simp only [varEdges, List.mem_flatMap, List.mem_range, List.mem_cons]
      exact ⟨i.val, i.isLt, Or.inl (by simp [vToNat, VarPart.toNat_v3])⟩
    · left; left; left; left; right
      simp only [pathDEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false]
      refine ⟨i.val, i.isLt, if pos then 0 else 1, by cases pos <;> simp, Or.inl ?_⟩
      cases pos <;>
        simp [vToNat, VarPart.pole_true, VarPart.pole_false, VarPart.toNat_a5, VarPart.toNat_b5]
    · left; left; left; left; right
      simp only [pathDEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_map]
      refine ⟨i.val, i.isLt, if pos then 0 else 1, by cases pos <;> simp,
        Or.inr (Or.inr ⟨k.val, by omega, ?_⟩)⟩
      cases pos <;> simp [vToNat, hk, add_assoc]
    · left; left; left; left; right
      simp only [pathDEdges, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false]
      refine ⟨i.val, i.isLt, if pos then 0 else 1, by cases pos <;> simp, Or.inr (Or.inl ?_)⟩
      have hkeq : k.val = 2 ^ p - 4 - 1 := by omega
      cases pos <;> simp [vToNat, hkeq]
    · have hY := (hy_iff (vToNat (N := 3 * n) (leaf hp j))
          (vToNat (N := 3 * n) (.y j s))).mpr ⟨j, s, by
        simp [leaf_eq, vToNat, litPairEdges]⟩
      rcases hY with hY | hY | hY
      · left; left; left; right; exact hY
      · left; left; right; exact hY
      · left; right; exact hY
    · have hY := (hy_iff (vToNat (N := 3 * n) (.var (lit j s).1 (VarPart.pole (lit j s).2)))
          (vToNat (N := 3 * n) (.y j s))).mpr ⟨j, s, by
        simp only [litPairEdges, List.mem_cons, List.not_mem_nil, or_false]
        right
        cases hpol : (lit j s).2
        · simp only [VarPart.pole_false, Bool.false_eq_true, ite_false,
            VarPart.toNat_b5, vToNat]; rfl
        · simp only [VarPart.pole_true, ite_true, VarPart.toNat_a5, vToNat]⟩
      rcases hY with hY | hY | hY
      · left; left; left; right; exact hY
      · left; left; right; exact hY
      · left; right; exact hY
  exact ⟨fun h => h.elim (hfwd x₀ y₀) (fun h' => (hfwd y₀ x₀ h').symm),
    fun h => h.elim (hbwd x₀ y₀) (fun h' => (hbwd y₀ x₀ h').symm)⟩

private def hGraphIso {n p : ℕ} {es : List (ℕ × ℕ)} (hp : 4 ≤ p) (hn : 3 ≤ n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hm : n + 3 * es.length ≤ 2 ^ p) :
    HGraph hp (colorLit n es p hn hb) ≃g Graph (colorInstance n es p) where
  toEquiv := vEquiv hp
  map_rel_iff' := by
    intro a b
    rw [hGraph_adj_iff]
    change ((vEquiv hp a ≠ vEquiv hp b) ∧
      ((vToNat a, vToNat b) ∈ colorEdges n es p ∨ (vToNat b, vToNat a) ∈ colorEdges n es p)) ↔
      (a ≠ b ∧ (HAdj hp (colorLit n es p hn hb) a b ∨ HAdj hp (colorLit n es p hn hb) b a))
    rw [(vEquiv hp).injective.ne_iff, colorEdges_iff_hAdj hp hn hb hm a b]

private theorem wellFormed_colorInstance {n p : ℕ} {es : List (ℕ × ℕ)} (hp : 4 ≤ p) (hn : 3 ≤ n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hm : n + 3 * es.length ≤ 2 ^ p) :
    WellFormed (colorInstance n es p) := by
  refine ⟨⟨colorEdges_nodup hp hn hm, fun e he => ?_⟩, ?_, by dsimp [colorInstance]; omega⟩
  · have hlt := colorEdges_lt hp hn hb hm he
    refine ⟨hlt.1.trans hlt.2, hlt.2, hlt.1.ne, fun hr => ?_⟩
    have hlt2 := colorEdges_lt hp hn hb hm hr
    dsimp at hlt2; omega
  · obtain ⟨c⟩ := hGraph_bipartite hp (colorLit n es p hn hb)
    exact ⟨c.comp (hGraphIso hp hn hb hm).symm.toHom⟩

private theorem feasible_colorInstance_iff {n p : ℕ} {es : List (ℕ × ℕ)} (hp : 4 ≤ p) (hn : 3 ≤ n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hm : n + 3 * es.length ≤ 2 ^ p) :
    HullNumberBipartiteFeasible (colorInstance n es p) ↔
      (Cslib.Complexity.Karp.edgeGraph n es).Colorable 3 := by
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  exact (feasible_of_iso (hGraphIso hp hn hb' hm) (K := 3 * n + 1)).symm.trans
    ((hull_iff_formulaSat hp _).trans (colorable_iff_formulaSat hn hb hm).symm)

/-! ### Polynomial-time emission of the canonical instance -/

section PolyEmit

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.Karp (reduceCol isPolyTime_reduceCol satDec_eq_col3Dec_reduceCol
  col3Dec_encodeE_eq_true colGood_colSt noCol colSt encodeE
  reduceCsp isPolyTime_reduceCsp cspOfGraph cspEdgeRel decodeE_encodeE)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (fun s : Bits => s) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyBin : IsPolyTime (fun s : Bits => Computability.encodeNat s.length) := by
  have h := MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum.polyFramedLength.comp
    polyFirstFrame
  convert h using 1
  funext s
  simp only [Function.comp_def]
  rw [← List.append_nil (delimit _), firstFrame_delimit]

private theorem polyComp {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => g (f s) :=
  hf.comp hg

private theorem polyCompNat {g : Bits → Bits} {f : Bits → ℕ}
    (hg : IsPolyTime g) (hf : IsPolyTime fun s => Computability.encodeNat (f s)) :
    IsPolyTime fun s => Computability.encodeNat (f (g s)) :=
  hg.comp hf

private theorem polyLenOf {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => Computability.encodeNat (f s).length :=
  hf.comp polyBin

private theorem polyAdd {a b : Bits → ℕ} (ha : IsPolyTime fun s => Computability.encodeNat (a s))
    (hb : IsPolyTime fun s => Computability.encodeNat (b s)) :
    IsPolyTime fun s => Computability.encodeNat (a s + b s) := by
  simpa only [Computability.decode_encodeNat] using polyEncodeAdd ha hb

private theorem polyMul {a b : Bits → ℕ} (ha : IsPolyTime fun s => Computability.encodeNat (a s))
    (hb : IsPolyTime fun s => Computability.encodeNat (b s)) :
    IsPolyTime fun s => Computability.encodeNat (a s * b s) := by
  simpa only [Computability.decode_encodeNat] using polyEncodeMul ha hb

private theorem polyNatConst (k : ℕ) :
    IsPolyTime (fun _ : Bits => Computability.encodeNat k) :=
  polyConst (Computability.encodeNat k)

private theorem polyEdge {a b : Bits → ℕ}
    (ha : IsPolyTime fun s => Computability.encodeNat (a s))
    (hb : IsPolyTime fun s => Computability.encodeNat (b s)) :
    IsPolyTime fun s => bitEncode [(a s, b s)] := by
  have h := (polyPack ha hb).comp polyDelimit
  convert h using 1
  funext s
  change delimit (delimit (Computability.encodeNat (a s)) ++ Computability.encodeNat (b s)) ++ [] =
    _
  simp

private theorem polyLtNat {a b : Bits → ℕ}
    (ha : IsPolyTime fun s => Computability.encodeNat (a s))
    (hb : IsPolyTime fun s => Computability.encodeNat (b s)) :
    IsPolyTime fun s => decide (a s < b s) := by
  simpa only [Computability.decode_encodeNat] using polyNatLt ha hb

private theorem bitEncode_list_append {α : Type} [BitstringEncoding α] (l1 l2 : List α) :
    bitEncode (l1 ++ l2) = bitEncode l1 ++ bitEncode l2 := by
  change (((l1 ++ l2).map bitEncode).map delimit).flatten =
    ((l1.map bitEncode).map delimit).flatten ++ ((l2.map bitEncode).map delimit).flatten
  simp [List.map_append, List.flatten_append]

private theorem bitEncode_list_flatMap {α β : Type} [BitstringEncoding β]
    (l : List α) (f : α → List β) :
    bitEncode (l.flatMap f) = l.flatMap fun x => bitEncode (f x) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, bitEncode_list_append, ih]

private theorem bitEncode_list_map_single {α β : Type} [BitstringEncoding β]
    (l : List α) (f : α → β) :
    bitEncode (l.map f) = l.flatMap fun x => bitEncode [f x] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have : (x :: xs).map f = [f x] ++ xs.map f := rfl
    rw [this, bitEncode_list_append, ih, List.flatMap_cons]

-- Unary halving `m ↦ m / 2` via a 2-state stream scan, iterated `r.length` times.
private def halveOnce : Bits → Bits :=
  scan (fun st _ => (!st, if st then [false] else [])) (fun _ => []) false

private theorem halveOnce_replicate (m : ℕ) :
    halveOnce (List.replicate m false) = List.replicate (m / 2) false := by
  have hgen : ∀ (m : ℕ) (st : Bool),
      scan (fun st _ => (!st, if st then [false] else [])) (fun _ => []) st
        (List.replicate m false) =
      List.replicate (if st then (m + 1) / 2 else m / 2) false := by
    intro m
    induction m with
    | zero => intro st; cases st <;> rfl
    | succ m ih =>
      intro st
      rw [List.replicate_succ, scan]
      cases st
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.nil_append, ih]
      · simp only [Bool.not_true, ↓reduceIte, List.singleton_append, ih, Bool.false_eq_true]
        rw [← List.replicate_succ]
        congr 1; omega
  exact hgen m false

private theorem halveOnce_length_le (s : Bits) : (halveOnce s).length ≤ s.length := by
  have hgen : ∀ (s : Bits) (st : Bool),
      (scan (fun st _ => (!st, if st then [false] else [])) (fun _ => []) st s).length ≤
        s.length := by
    intro s
    induction s with
    | nil => intro st; simp [scan]
    | cons b s ih =>
      intro st
      rw [scan, List.length_append]
      have h1 := ih (!st)
      cases st <;> simp at h1 ⊢ <;> omega
  exact hgen s false

private def halveStep (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ halveOnce (afterFrame s)

private theorem halveStep_length_le (s : Bits) : (halveStep s).length ≤ s.length := by
  unfold halveStep
  split_ifs with h
  · exact le_rfl
  · rw [List.length_append, length_delimit]
    have h1 := length_frames s
    have h2 := halveOnce_length_le (afterFrame s)
    have h3 : (firstFrame s).tail.length < (firstFrame s).length := by
      cases hf : firstFrame s with
      | nil => simp [hf] at h
      | cons _ _ => simp
    omega

private theorem halveStep_run (r : Bits) (m k : ℕ) (hk : r.length ≤ k) :
    afterFrame (halveStep^[k] (delimit r ++ List.replicate m false)) =
      List.replicate (m / 2 ^ r.length) false := by
  induction k generalizing r m with
  | zero =>
    have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hr]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases r with
    | nil =>
      rw [show halveStep (delimit [] ++ List.replicate m false) =
        delimit [] ++ List.replicate m false by simp [halveStep]]
      exact ih [] m (by simp)
    | cons b r =>
      have hstep : halveStep (delimit (b :: r) ++ List.replicate m false) =
          delimit r ++ List.replicate (m / 2) false := by
        simp [halveStep, halveOnce_replicate]
      rw [hstep, ih r (m / 2) (by simpa using hk)]
      congr 1
      rw [List.length_cons, pow_succ', Nat.div_div_eq_div_mul]

private theorem polyHalveIter {r a : Bits → Bits} (hr : IsPolyTime r) (ha : IsPolyTime a) :
    IsPolyTime fun s =>
      afterFrame (halveStep^[(bitEncode (delimit (r s) ++ a s)).length + 1]
        (delimit (r s) ++ a s)) := by
  have hstep : IsPolyTime halveStep :=
    polyIte (polyFirstFrame.comp polyIsEmpty) polyId
      (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp (polyScan _ _ _)))
  have hiter := hstep.iterate 0 fun s => by
    simp only [length_bitEncode_bits, add_zero]
    have := halveStep_length_le s
    omega
  exact ((polyPack hr ha).comp hiter).comp polyAfterFrame

-- Unary exponentiation `h ↦ 2 ^ h` (clamped by `cap.length`) via `iterate_of_length_bound`.
private def pow2Step (s : Bits) : Bits :=
  let r := firstFrame s
  let acc := firstFrame (afterFrame s)
  let cap := afterFrame (afterFrame s)
  let acc' := acc ++ acc
  if r.isEmpty then s
  else if decide (acc'.length ≤ cap.length) then
    delimit r.tail ++ (delimit acc' ++ cap)
  else s

private theorem pow2Step_inv (s : Bits) :
    ∀ k, (firstFrame (pow2Step^[k] s)).length ≤ (firstFrame s).length ∧
      (firstFrame (afterFrame (pow2Step^[k] s))).length ≤
        max (firstFrame (afterFrame s)).length (afterFrame (afterFrame s)).length ∧
      (afterFrame (afterFrame (pow2Step^[k] s))).length ≤ (afterFrame (afterFrame s)).length ∧
      (pow2Step^[k] s).length ≤ 2 * (firstFrame s).length + 2 *
        max (firstFrame (afterFrame s)).length (afterFrame (afterFrame s)).length +
        (afterFrame (afterFrame s)).length + s.length + 2 := by
  intro k
  induction k with
  | zero =>
    refine ⟨le_rfl, le_max_left _ _, le_rfl,
      le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set t := pow2Step^[k] s
    dsimp only [pow2Step]
    split_ifs with h1 h2
    · exact ih
    · simp only [decide_eq_true_eq, List.length_append] at h2
      simp only [firstFrame_delimit, afterFrame_delimit, List.length_append, length_delimit]
      have ht : (firstFrame t).tail.length ≤ (firstFrame t).length := by simp
      refine ⟨ht.trans ih.1, le_trans h2 (ih.2.2.1.trans (le_max_right _ _)), ih.2.2.1, ?_⟩
      have hacc : (firstFrame (afterFrame t)).length + (firstFrame (afterFrame t)).length ≤
          max (firstFrame (afterFrame s)).length (afterFrame (afterFrame s)).length :=
        le_trans h2 (ih.2.2.1.trans (le_max_right _ _))
      omega
    · exact ih

private theorem pow2Step_run (r : Bits) (a : ℕ) (cap : Bits) (k : ℕ)
    (hk : r.length ≤ k) (hcap : a * 2 ^ r.length ≤ cap.length) :
    firstFrame (afterFrame (pow2Step^[k]
      (delimit r ++ (delimit (List.replicate a false) ++ cap)))) =
      List.replicate (a * 2 ^ r.length) false := by
  induction k generalizing r a with
  | zero =>
    have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hr]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases r with
    | nil =>
      rw [show pow2Step (delimit [] ++ (delimit (List.replicate a false) ++ cap)) =
        delimit [] ++ (delimit (List.replicate a false) ++ cap) by simp [pow2Step]]
      exact ih [] a (by simp) (by simpa using hcap)
    | cons b r =>
      have h2a : (List.replicate a false ++ List.replicate a false).length ≤ cap.length := by
        simp only [List.length_append, List.length_replicate]
        have hpos : 1 ≤ 2 ^ r.length := Nat.two_pow_pos _
        rw [List.length_cons, pow_succ] at hcap
        have h1 : a * 2 ≤ a * (2 ^ r.length * 2) :=
          Nat.mul_le_mul_left a (Nat.le_mul_of_pos_left 2 hpos)
        exact le_trans (by omega) (le_trans h1 hcap)
      have hrep : List.replicate a false ++ List.replicate a false =
          List.replicate (2 * a) false := by
        rw [← List.replicate_add, two_mul]
      have hstep : pow2Step (delimit (b :: r) ++ (delimit (List.replicate a false) ++ cap)) =
          delimit r ++ (delimit (List.replicate (2 * a) false) ++ cap) := by
        rw [hrep] at h2a
        simp only [pow2Step, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, hrep, h2a, decide_true, List.tail_cons]
      rw [hstep, ih r (2 * a) (by simpa using hk) (by
        rw [List.length_cons, pow_succ'] at hcap
        calc 2 * a * 2 ^ r.length = a * (2 * 2 ^ r.length) := by ring
          _ ≤ cap.length := hcap)]
      congr 1; rw [List.length_cons, pow_succ']; ring

private def pow2Raw (r cap : Bits) : Bits :=
  let init := delimit r ++ (delimit [false] ++ cap)
  firstFrame (afterFrame (pow2Step^[(bitEncode init).length + 1] init))

private theorem pow2Raw_eq (r cap : Bits) (hcap : 2 ^ r.length ≤ cap.length) :
    pow2Raw r cap = List.replicate (2 ^ r.length) false := by
  have h1 := pow2Step_run r 1 cap ((bitEncode (delimit r ++ (delimit [false] ++ cap))).length + 1)
    (by simp [length_bitEncode_bits, length_delimit]; omega) (by simpa using hcap)
  simpa [pow2Raw] using h1

private theorem polyPow2 {r cap : Bits → Bits} (hr : IsPolyTime r) (hcap : IsPolyTime cap) :
    IsPolyTime fun s => pow2Raw (r s) (cap s) := by
  have hacc := polyAfterFrame.comp polyFirstFrame
  have hcap' := polyAfterFrame.comp polyAfterFrame
  have hacc2 := polyAppend hacc hacc
  have hstep : IsPolyTime pow2Step :=
    polyIte (polyFirstFrame.comp polyIsEmpty) polyId
      (polyIte ((polyPair hcap' hacc2).comp polyLengthLe)
        (polyPack (polyFirstFrame.comp polyTail) (polyPack hacc2 hcap')) polyId)
  have hiter := hstep.iterate_of_length_bound (Polynomial.C 6 * Polynomial.X + Polynomial.C 6)
    fun s i _ => by
      simp only [length_bitEncode_bits, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      have hinv := (pow2Step_inv s i).2.2.2
      have h1 := length_frames s
      have h2 := length_frames (afterFrame s)
      have hmax : max (firstFrame (afterFrame s)).length (afterFrame (afterFrame s)).length ≤
          (afterFrame s).length := max_le (by omega) (by omega)
      omega
  have hinit := polyPack hr (polyPack (polyConst [false]) hcap)
  exact ((hinit.comp hiter).comp polyAfterFrame).comp polyFirstFrame

-- Parsing the `cspOfGraph n es` encoding and computing `p` and `m = 2 ^ p`.
private def width (c : Bits) : Bits := marks [false] (firstFrame c)
private def edgeMarks (c : Bits) : Bits := marks [false] (afterFrame c)
private def targetMarks (c : Bits) : Bits :=
  width c ++ edgeMarks c ++ edgeMarks c ++ edgeMarks c
private def capMarks (c : Bits) : Bits :=
  targetMarks c ++ targetMarks c ++ List.replicate 16 false
private def pUnary (c : Bits) : Bits :=
  let b := Computability.encodeNat (targetMarks c).length
  if decide (b.length < 4) then List.replicate 4 false else b
private def mUnary (c : Bits) : Bits := pow2Raw (pUnary c) (capMarks c)

private theorem width_csp (n : ℕ) (es : List (ℕ × ℕ)) :
    width (bitEncode (cspOfGraph n es)) = List.replicate n false := by
  change marks [false] (firstFrame (delimit (bitEncode (cspOfGraph n es).1) ++
    bitEncode (cspOfGraph n es).2)) = _
  rw [firstFrame_delimit]
  change marks [false] ((((cspOfGraph n es).1.map bitEncode).map delimit).flatten) = _
  rw [marks_frames, List.flatten_replicate_singleton]
  simp [cspOfGraph]

private theorem edgeMarks_csp (n : ℕ) (es : List (ℕ × ℕ)) :
    edgeMarks (bitEncode (cspOfGraph n es)) = List.replicate es.length false := by
  change marks [false] (afterFrame (delimit (bitEncode (cspOfGraph n es).1) ++
    bitEncode (cspOfGraph n es).2)) = _
  rw [afterFrame_delimit]
  change marks [false] ((((cspOfGraph n es).2.map bitEncode).map delimit).flatten) = _
  rw [marks_frames, List.flatten_replicate_singleton]
  simp [cspOfGraph]

private def pOf (n mE : ℕ) : ℕ := max 4 (n + 3 * mE).size

private theorem pOf_props (n mE : ℕ) :
    4 ≤ pOf n mE ∧ n + 3 * mE < 2 ^ pOf n mE ∧ 2 ^ pOf n mE ≤ 2 * (n + 3 * mE) + 16 := by
  unfold pOf
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_size_self _)
      (Nat.pow_le_pow_right (show 1 ≤ 2 by decide) (le_max_right _ _))
  · by_cases h : (n + 3 * mE).size ≤ 4
    · have h16 : 2 ^ 4 = 16 := by decide
      rw [max_eq_left h, h16]; omega
    · rw [max_eq_right (by omega)]
      have hpos : 0 < (n + 3 * mE).size := by omega
      have hge : 2 ^ ((n + 3 * mE).size - 1) ≤ n + 3 * mE := by
        by_contra hlt; push Not at hlt
        have := Nat.size_le.mpr hlt; omega
      have hpow : 2 ^ (n + 3 * mE).size = 2 * 2 ^ ((n + 3 * mE).size - 1) := by
        have heq : ((n + 3 * mE).size - 1) + 1 = (n + 3 * mE).size := by omega
        calc 2 ^ (n + 3 * mE).size = 2 ^ (((n + 3 * mE).size - 1) + 1) := by rw [heq]
          _ = 2 * 2 ^ ((n + 3 * mE).size - 1) := by rw [pow_succ, mul_comm]
      omega

private theorem targetMarks_length_csp (n : ℕ) (es : List (ℕ × ℕ)) :
    (targetMarks (bitEncode (cspOfGraph n es))).length = n + 3 * es.length := by
  simp only [targetMarks, width_csp, edgeMarks_csp, List.length_append, List.length_replicate]
  omega

private theorem pUnary_length_csp (n : ℕ) (es : List (ℕ × ℕ)) :
    (pUnary (bitEncode (cspOfGraph n es))).length = pOf n es.length := by
  dsimp only [pUnary, pOf]
  rw [targetMarks_length_csp, MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
  split_ifs with h
  · simp only [decide_eq_true_eq] at h
    rw [List.length_replicate, max_eq_left (by omega)]
  · simp only [decide_eq_true_eq, not_lt] at h
    rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat, max_eq_right h]

private theorem mUnary_csp (n : ℕ) (es : List (ℕ × ℕ)) :
    mUnary (bitEncode (cspOfGraph n es)) = List.replicate (2 ^ pOf n es.length) false := by
  unfold mUnary
  rw [pow2Raw_eq, pUnary_length_csp]
  rw [pUnary_length_csp]
  have hcap : (capMarks (bitEncode (cspOfGraph n es))).length = 2 * (n + 3 * es.length) + 16 := by
    simp only [capMarks, List.length_append, targetMarks_length_csp, List.length_replicate]
    omega
  rw [hcap]
  exact (pOf_props n es.length).2.2

private theorem polyWidth : IsPolyTime width :=
  polyFirstFrame.comp (polyBlocks [] (fun _ => []) (fun _ => [false]))

private theorem polyEdgeMarks : IsPolyTime edgeMarks :=
  polyAfterFrame.comp (polyBlocks [] (fun _ => []) (fun _ => [false]))

private theorem polyTargetMarks : IsPolyTime targetMarks :=
  polyAppend (polyAppend (polyAppend polyWidth polyEdgeMarks) polyEdgeMarks) polyEdgeMarks

private theorem polyCapMarks : IsPolyTime capMarks :=
  polyAppend (polyAppend polyTargetMarks polyTargetMarks) (polyConst (List.replicate 16 false))

private theorem polyPUnary : IsPolyTime pUnary := by
  have hb := polyLenOf polyTargetMarks
  exact polyIte (polyLtNat (polyLenOf hb) (polyNatConst 4))
    (polyConst (List.replicate 4 false)) hb

private theorem polyMUnary : IsPolyTime mUnary := polyPow2 polyPUnary polyCapMarks

-- Parameterized offsets using `m := (mUnary c).length` so poly-time works for ALL bitstrings `c`.
private def offVarC (c : Bits) : ℕ := 3 + (pUnary c).length * (mUnary c).length
private def offPathC (c : Bits) : ℕ := offVarC c + 13 * (3 * (width c).length)
private def offYC (c : Bits) : ℕ :=
  offPathC c + 2 * (3 * (width c).length) * ((mUnary c).length - 4)
private def totalVC (c : Bits) : ℕ := offYC c + 3 * (mUnary c).length

private theorem polyOffVarC : IsPolyTime fun c => Computability.encodeNat (offVarC c) := by
  unfold offVarC
  exact polyAdd (polyNatConst 3) (polyMul (polyLenOf polyPUnary) (polyLenOf polyMUnary))

private theorem polyOffPathC : IsPolyTime fun c => Computability.encodeNat (offPathC c) := by
  unfold offPathC
  exact polyAdd polyOffVarC
    (polyMul (polyNatConst 13) (polyMul (polyNatConst 3) (polyLenOf polyWidth)))

private theorem polyMMinus4 :
    IsPolyTime fun c => Computability.encodeNat ((mUnary c).length - 4) := by
  have h := polyLenOf
    (polyComp (polyComp (polyComp (polyComp polyMUnary polyTail) polyTail) polyTail) polyTail)
  have heq : (fun c => Computability.encodeNat ((mUnary c).length - 4)) =
      (fun c => Computability.encodeNat (mUnary c).tail.tail.tail.tail.length) := by
    funext c
    exact congrArg Computability.encodeNat (by simp only [List.length_tail]; omega)
  rw [heq]; exact h

private theorem polyOffYC : IsPolyTime fun c => Computability.encodeNat (offYC c) := by
  unfold offYC
  exact polyAdd polyOffPathC
    (polyMul (polyMul (polyNatConst 2) (polyMul (polyNatConst 3) (polyLenOf polyWidth)))
      polyMMinus4)

private theorem polyTotalVC : IsPolyTime fun c => Computability.encodeNat (totalVC c) := by
  unfold totalVC
  exact polyAdd polyOffYC (polyMul (polyNatConst 3) (polyLenOf polyMUnary))

-- Edge block emitters (exact match to `bitEncode (colorEdges n es (pOf n es.length))`).
private def emitSpoke (c : Bits) : Bits :=
  (List.range (mUnary c).length).flatMap fun j => bitEncode [(0, 3 + j)]

private def emitTreeInner (c : Bits) (h q' b : ℕ) : Bits :=
  let m := (mUnary c).length
  let pw := (pow2Raw (List.replicate h false) (mUnary c)).length
  (List.range pw).flatMap fun s =>
    let v := 3 + h * m + (2 * q' + b) * pw + s
    if s + 1 < pw then bitEncode [(v, v + 1)]
    else if h + 1 < (pUnary c).length then bitEncode [(v, 3 + (h + 1) * m + 2 * q' * pw)]
    else bitEncode [(2, v)]

private def qCount (c : Bits) (h : ℕ) : Bits :=
  let init := delimit (List.replicate (h + 1) false) ++ mUnary c
  afterFrame (halveStep^[(bitEncode init).length + 1] init)

private def emitTree (c : Bits) : Bits :=
  (List.range (pUnary c).length).flatMap fun h =>
    (List.range (qCount c h).length).flatMap fun q' =>
      emitTreeInner c h q' 0 ++ emitTreeInner c h q' 1

private def emitVar (c : Bits) : Bits :=
  (List.range (3 * (width c).length)).flatMap fun i =>
    let base := offVarC c + 13 * i
    bitEncode [(0, base + 12)] ++
      varPartPairs.flatMap fun e => bitEncode [(base + e.1, base + e.2)]

private def emitPathDB (c : Bits) (i b : ℕ) : Bits :=
  let d := (mUnary c).length - 4
  let pole := offVarC c + 13 * i + if b = 0 then 4 else 9
  let base := offPathC c + (2 * i + b) * d
  bitEncode [(pole, base)] ++ bitEncode [(2, base + (d - 1))] ++
    (List.range (d - 1)).flatMap fun k => bitEncode [(base + k, base + k + 1)]

private def emitPathD (c : Bits) : Bits :=
  (List.range (3 * (width c).length)).flatMap fun i =>
    emitPathDB c i 0 ++ emitPathDB c i 1

private def emitLitPair (c : Bits) (j s v : ℕ) (pos : Bool) : Bits :=
  let yv := offYC c + 3 * j + s
  bitEncode [(3 + j, yv)] ++ bitEncode [(offVarC c + 13 * v + if pos then 4 else 9, yv)]

private def emitYVert (c : Bits) : Bits :=
  (List.range (width c).length).flatMap fun j =>
    emitLitPair c j 0 (3 * j) true ++
    emitLitPair c j 1 (3 * j + 1) true ++
    emitLitPair c j 2 (3 * j + 2) true

private def emitYEdgeC (c : Bits) (t col : ℕ) : Bits :=
  let ef := frameAt (Computability.encodeNat t) (afterFrame c)
  let u := Computability.decodeNat (firstFrame ef)
  let v := Computability.decodeNat (firstFrame (afterFrame ef))
  let j := (width c).length + 3 * t + col
  emitLitPair c j 0 (3 * u + col) false ++
  emitLitPair c j 1 (3 * v + col) false ++
  emitLitPair c j 2 (3 * u + col) false

private def emitYEdge (c : Bits) : Bits :=
  (List.range (edgeMarks c).length).flatMap fun t =>
    emitYEdgeC c t 0 ++ emitYEdgeC c t 1 ++ emitYEdgeC c t 2

private def emitYPad (c : Bits) : Bits :=
  (List.range (mUnary c).length).flatMap fun j =>
    if j < (targetMarks c).length then []
    else
      emitLitPair c j 0 0 true ++
      emitLitPair c j 1 1 true ++
      emitLitPair c j 2 2 true

private def emitAllEdges (c : Bits) : Bits :=
  bitEncode [(0, 1)] ++ emitSpoke c ++ emitTree c ++ emitVar c ++
    emitPathD c ++ emitYVert c ++ emitYEdge c ++ emitYPad c

private def emitInstance (c : Bits) : Bits :=
  delimit (Computability.encodeNat (totalVC c)) ++
    (delimit (emitAllEdges c) ++ Computability.encodeNat (3 * (width c).length + 1))

private theorem polyEmitSpoke : IsPolyTime emitSpoke := by
  unfold emitSpoke
  have hm : IsPolyTime fun c => List.replicate (mUnary c).length false := by
    have := polyMUnary.comp (polySize Polynomial.X)
    simpa only [Function.comp_def, Polynomial.eval_X] using this
  refine polyFlatMapRange hm ?_
  exact polyEdge (polyNatConst 0) (polyAdd (polyNatConst 3) (polyLenOf polyFirstFrame))

private theorem polyEmitTreeInner (b : ℕ) {hc : Bits → Bits} {hh hq : Bits → ℕ}
    (h1 : IsPolyTime hc) (h2 : IsPolyTime fun s => List.replicate (hh s) false)
    (h3 : IsPolyTime fun s => Computability.encodeNat (hq s)) :
    IsPolyTime fun s => emitTreeInner (hc s) (hh s) (hq s) b := by
  let pack (s : Bits) : Bits :=
    delimit (hc s) ++ (delimit (List.replicate (hh s) false) ++ Computability.encodeNat (hq s))
  have hpack : IsPolyTime pack := polyPack h1 (polyPack h2 h3)
  have hgetC : IsPolyTime fun z => firstFrame z := polyFirstFrame
  have hgetH : IsPolyTime fun z => firstFrame (afterFrame z) :=
    polyComp polyAfterFrame polyFirstFrame
  have hgetQ : IsPolyTime fun z => afterFrame (afterFrame z) :=
    polyComp polyAfterFrame polyAfterFrame
  have hpw_u : IsPolyTime fun z => pow2Raw (firstFrame (afterFrame z)) (mUnary (firstFrame z)) :=
    polyPow2 hgetH (polyComp hgetC polyMUnary)
  have hpw_rep : IsPolyTime fun z =>
      List.replicate (pow2Raw (firstFrame (afterFrame z)) (mUnary (firstFrame z))).length
        false := by
    have := hpw_u.comp (polySize Polynomial.X)
    simpa only [Function.comp_def, Polynomial.eval_X] using this
  let body (z : Bits) (s : ℕ) : Bits :=
    let c := firstFrame z
    let h := (firstFrame (afterFrame z)).length
    let q' := Computability.decodeNat (afterFrame (afterFrame z))
    let m := (mUnary c).length
    let pw := (pow2Raw (firstFrame (afterFrame z)) (mUnary c)).length
    let v := 3 + h * m + (2 * q' + b) * pw + s
    if decide (s + 1 < pw) then bitEncode [(v, v + 1)]
    else if decide (h + 1 < (pUnary c).length) then bitEncode [(v, 3 + (h + 1) * m + 2 * q' * pw)]
    else bitEncode [(2, v)]
  have hbody : IsPolyTime fun w => body (afterFrame w) (firstFrame w).length := by
    dsimp only [body]
    have hS : IsPolyTime fun w => Computability.encodeNat (firstFrame w).length :=
      polyLenOf polyFirstFrame
    have hZ : IsPolyTime fun w => afterFrame w := polyAfterFrame
    have hC : IsPolyTime fun w => firstFrame (afterFrame w) := polyComp hZ polyFirstFrame
    have hHu : IsPolyTime fun w => firstFrame (afterFrame (afterFrame w)) :=
      polyComp (polyComp hZ polyAfterFrame) polyFirstFrame
    have hH : IsPolyTime fun w =>
        Computability.encodeNat (firstFrame (afterFrame (afterFrame w))).length :=
      polyLenOf hHu
    have hQ : IsPolyTime fun w =>
        Computability.encodeNat
          (Computability.decodeNat (afterFrame (afterFrame (afterFrame w)))) := by
      have h :=
        polyEncodeAdd (polyComp (polyComp hZ polyAfterFrame) polyAfterFrame) (polyNatConst 0)
      have heq : (fun w => Computability.encodeNat
            (Computability.decodeNat (afterFrame (afterFrame (afterFrame w))))) =
          (fun w => Computability.encodeNat
            (Computability.decodeNat (afterFrame (afterFrame (afterFrame w))) +
              Computability.decodeNat (Computability.encodeNat 0))) := by
        funext w; exact congrArg Computability.encodeNat (by simp [Computability.decode_encodeNat])
      rw [heq]; exact h
    have hM : IsPolyTime fun w =>
        Computability.encodeNat (mUnary (firstFrame (afterFrame w))).length :=
      polyLenOf (polyComp hC polyMUnary)
    have hP : IsPolyTime fun w =>
        Computability.encodeNat (pUnary (firstFrame (afterFrame w))).length :=
      polyLenOf (polyComp hC polyPUnary)
    have hPW : IsPolyTime fun w =>
        Computability.encodeNat
          (pow2Raw (firstFrame (afterFrame (afterFrame w)))
            (mUnary (firstFrame (afterFrame w)))).length :=
      polyLenOf (polyPow2 hHu (polyComp hC polyMUnary))
    have hV := polyAdd
      (polyAdd (polyAdd (polyNatConst 3) (polyMul hH hM))
        (polyMul (polyAdd (polyMul (polyNatConst 2) hQ) (polyNatConst b)) hPW)) hS
    have hV1 := polyAdd hV (polyNatConst 1)
    have hPar := polyAdd (polyAdd (polyNatConst 3) (polyMul (polyAdd hH (polyNatConst 1)) hM))
      (polyMul (polyMul (polyNatConst 2) hQ) hPW)
    exact polyIte (polyLtNat (polyAdd hS (polyNatConst 1)) hPW) (polyEdge hV hV1)
      (polyIte (polyLtNat (polyAdd hH (polyNatConst 1)) hP) (polyEdge hV hPar)
        (polyEdge (polyNatConst 2) hV))
  have hloop : IsPolyTime fun z =>
      (List.range (pow2Raw (firstFrame (afterFrame z)) (mUnary (firstFrame z))).length).flatMap
        (body z) :=
    polyFlatMapRange hpw_rep hbody
  have hfinal := polyComp hpack hloop
  have hfeq : (fun s => emitTreeInner (hc s) (hh s) (hq s) b) =
      (fun s => (List.range (pow2Raw (firstFrame (afterFrame (pack s)))
        (mUnary (firstFrame (pack s)))).length).flatMap (body (pack s))) := by
    funext s
    simp only [pack, body, emitTreeInner, firstFrame_delimit, afterFrame_delimit,
      List.length_replicate, Computability.decode_encodeNat, decide_eq_true_eq]
  rw [hfeq]; exact hfinal

private theorem polyEmitTree : IsPolyTime emitTree := by
  unfold emitTree
  have hp_rep : IsPolyTime fun c => List.replicate (pUnary c).length false := by
    have := polyPUnary.comp (polySize Polynomial.X)
    simpa only [Function.comp_def, Polynomial.eval_X] using this
  refine polyFlatMapRange hp_rep ?_
  have hH_u : IsPolyTime fun w => List.replicate (firstFrame w).length false := by
    have := polyFirstFrame.comp (polySize Polynomial.X)
    simpa only [Function.comp_def, Polynomial.eval_X] using this
  have hH1_u : IsPolyTime fun w => List.replicate ((firstFrame w).length + 1) false := by
    have := polyAppend (polyConst [false]) hH_u
    convert this using 1
    funext w
    simp [List.replicate_succ]
  have hQ_u : IsPolyTime fun w =>
      List.replicate (qCount (afterFrame w) (firstFrame w).length).length false := by
    have hq := polyHalveIter hH1_u (polyComp polyAfterFrame polyMUnary)
    have := hq.comp (polySize Polynomial.X)
    simpa only [Function.comp_def, Polynomial.eval_X, qCount] using this
  refine polyFlatMapRange hQ_u ?_
  have hC := polyComp polyAfterFrame polyAfterFrame
  have hH : IsPolyTime fun z => List.replicate (firstFrame (afterFrame z)).length false := by
    have := (polyComp polyAfterFrame polyFirstFrame).comp (polySize Polynomial.X)
    simpa only [Function.comp_def, Polynomial.eval_X] using this
  have hQ := polyLenOf polyFirstFrame
  exact polyAppend (polyEmitTreeInner 0 hC hH hQ) (polyEmitTreeInner 1 hC hH hQ)

private theorem polyEmitVar : IsPolyTime emitVar := by
  unfold emitVar
  have hn3 : IsPolyTime fun c => List.replicate (3 * (width c).length) false := by
    have h := (polyAppend (polyAppend polyWidth polyWidth) polyWidth).comp (polySize Polynomial.X)
    convert h using 1
    funext c
    simp only [Function.comp_apply, Polynomial.eval_X, List.length_append]
    congr 1; omega
  refine polyFlatMapRange hn3 ?_
  have hbase := polyAdd (polyCompNat polyAfterFrame polyOffVarC)
    (polyMul (polyNatConst 13) (polyLenOf polyFirstFrame))
  have he (a b : ℕ) : IsPolyTime fun w =>
      bitEncode [(offVarC (afterFrame w) + 13 * (firstFrame w).length + a,
        offVarC (afterFrame w) + 13 * (firstFrame w).length + b)] :=
    polyEdge (polyAdd hbase (polyNatConst a)) (polyAdd hbase (polyNatConst b))
  have hlist : IsPolyTime fun w =>
      varPartPairs.flatMap fun e =>
        bitEncode [(offVarC (afterFrame w) + 13 * (firstFrame w).length + e.1,
          offVarC (afterFrame w) + 13 * (firstFrame w).length + e.2)] := by
    simp only [varPartPairs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact polyAppend (he 0 1) (polyAppend (he 0 2) (polyAppend (he 1 10)
      (polyAppend (he 2 3) (polyAppend (he 2 4) (polyAppend (he 3 11)
        (polyAppend (he 5 6) (polyAppend (he 5 7) (polyAppend (he 6 10)
          (polyAppend (he 7 8) (polyAppend (he 7 9) (polyAppend (he 8 11)
            (polyAppend (he 10 11) (he 11 12)))))))))))))
  exact polyAppend (polyEdge (polyNatConst 0) (polyAdd hbase (polyNatConst 12))) hlist

private theorem polyEmitPathDB (b : ℕ) :
    IsPolyTime fun w => emitPathDB (afterFrame w) (firstFrame w).length b := by
  unfold emitPathDB
  have hC := polyAfterFrame
  have hI := polyLenOf polyFirstFrame
  have hD := polyCompNat hC polyMMinus4
  have htail5 := polyComp (polyComp (polyComp (polyComp (polyComp (polyComp hC polyMUnary)
    polyTail) polyTail) polyTail) polyTail) polyTail
  have hD1 : IsPolyTime fun w =>
      Computability.encodeNat (((mUnary (afterFrame w)).length - 4) - 1) := by
    have hb := polyLenOf htail5
    have heq : (fun w => Computability.encodeNat (((mUnary (afterFrame w)).length - 4) - 1)) =
        (fun w => Computability.encodeNat
          ((mUnary (afterFrame w)).tail.tail.tail.tail.tail.length)) := by
      funext w; exact congrArg Computability.encodeNat (by simp only [List.length_tail]; omega)
    rw [heq]; exact hb
  have hD1_u : IsPolyTime fun w =>
      List.replicate (((mUnary (afterFrame w)).length - 4) - 1) false := by
    have hs := htail5.comp (polySize Polynomial.X)
    have heq : (fun w => List.replicate (((mUnary (afterFrame w)).length - 4) - 1) false) =
        (fun w => List.replicate (mUnary (afterFrame w)).tail.tail.tail.tail.tail.length
          false) := by
      funext w
      exact congrArg (fun k => List.replicate k false) (by simp only [List.length_tail]; omega)
    rw [heq]; simpa only [Function.comp_def, Polynomial.eval_X] using hs
  have hPole := polyAdd (polyAdd (polyCompNat hC polyOffVarC) (polyMul (polyNatConst 13) hI))
    (polyNatConst (if b = 0 then 4 else 9))
  have hBase := polyAdd (polyCompNat hC polyOffPathC)
    (polyMul (polyAdd (polyMul (polyNatConst 2) hI) (polyNatConst b)) hD)
  have hLoop : IsPolyTime fun w =>
      (List.range (((mUnary (afterFrame w)).length - 4) - 1)).flatMap fun k =>
        let base := offPathC (afterFrame w) + (2 * (firstFrame w).length + b) *
          ((mUnary (afterFrame w)).length - 4)
        bitEncode [(base + k, base + k + 1)] := by
    refine polyFlatMapRange hD1_u ?_
    have hK := polyLenOf polyFirstFrame
    have hB := polyCompNat polyAfterFrame hBase
    exact polyEdge (polyAdd hB hK) (polyAdd (polyAdd hB hK) (polyNatConst 1))
  exact polyAppend (polyAppend (polyEdge hPole hBase)
    (polyEdge (polyNatConst 2) (polyAdd hBase hD1))) hLoop

private theorem polyEmitPathD : IsPolyTime emitPathD := by
  unfold emitPathD
  have hn3 : IsPolyTime fun c => List.replicate (3 * (width c).length) false := by
    have h := (polyAppend (polyAppend polyWidth polyWidth) polyWidth).comp (polySize Polynomial.X)
    convert h using 1
    funext c
    simp only [Function.comp_apply, Polynomial.eval_X, List.length_append]
    congr 1; omega
  exact polyFlatMapRange hn3 (polyAppend (polyEmitPathDB 0) (polyEmitPathDB 1))

private theorem polyEmitLitPair {hc : Bits → Bits} {hj hv : Bits → ℕ} (s : ℕ) (pos : Bool)
    (h1 : IsPolyTime hc) (h2 : IsPolyTime fun w => Computability.encodeNat (hj w))
    (h3 : IsPolyTime fun w => Computability.encodeNat (hv w)) :
    IsPolyTime fun w => emitLitPair (hc w) (hj w) s (hv w) pos := by
  unfold emitLitPair
  have hY :=
    polyAdd (polyAdd (polyCompNat h1 polyOffYC) (polyMul (polyNatConst 3) h2)) (polyNatConst s)
  have hP := polyAdd (polyAdd (polyCompNat h1 polyOffVarC) (polyMul (polyNatConst 13) h3))
    (polyNatConst (if pos then 4 else 9))
  exact polyAppend (polyEdge (polyAdd (polyNatConst 3) h2) hY) (polyEdge hP hY)

private theorem polyEmitYVert : IsPolyTime emitYVert := by
  unfold emitYVert
  have hw : IsPolyTime fun c => List.replicate (width c).length false := by
    have := polyWidth.comp (polySize Polynomial.X)
    simpa only [Function.comp_def, Polynomial.eval_X] using this
  refine polyFlatMapRange hw ?_
  have hC := polyAfterFrame
  have hJ := polyLenOf polyFirstFrame
  have h3J := polyMul (polyNatConst 3) hJ
  exact polyAppend
    (polyAppend (polyEmitLitPair 0 true hC hJ h3J)
      (polyEmitLitPair 1 true hC hJ (polyAdd h3J (polyNatConst 1))))
    (polyEmitLitPair 2 true hC hJ (polyAdd h3J (polyNatConst 2)))

private theorem polyEmitYEdgeC (col : ℕ) :
    IsPolyTime fun w => emitYEdgeC (afterFrame w) (firstFrame w).length col := by
  unfold emitYEdgeC
  have hC := polyAfterFrame
  have hT := polyLenOf polyFirstFrame
  have hEF := polyFrameAt hT (hC.comp polyAfterFrame)
  have hU : IsPolyTime fun w =>
      Computability.encodeNat
        (Computability.decodeNat (firstFrame
          (frameAt (Computability.encodeNat (firstFrame w).length)
          (afterFrame (afterFrame w))))) := by
    have h := polyEncodeAdd (hEF.comp polyFirstFrame) (polyNatConst 0)
    convert h using 1; funext w; simp [Computability.decode_encodeNat]
  have hV : IsPolyTime fun w =>
      Computability.encodeNat
        (Computability.decodeNat (firstFrame (afterFrame
          (frameAt (Computability.encodeNat (firstFrame w).length)
            (afterFrame (afterFrame w)))))) := by
    have h := polyEncodeAdd ((hEF.comp polyAfterFrame).comp polyFirstFrame) (polyNatConst 0)
    convert h using 1; funext w; simp [Computability.decode_encodeNat]
  have hJ := polyAdd (polyAdd (polyLenOf (hC.comp polyWidth)) (polyMul (polyNatConst 3) hT))
    (polyNatConst col)
  have h3U := polyAdd (polyMul (polyNatConst 3) hU) (polyNatConst col)
  have h3V := polyAdd (polyMul (polyNatConst 3) hV) (polyNatConst col)
  exact polyAppend
    (polyAppend (polyEmitLitPair 0 false hC hJ h3U) (polyEmitLitPair 1 false hC hJ h3V))
    (polyEmitLitPair 2 false hC hJ h3U)

private theorem polyEmitYEdge : IsPolyTime emitYEdge := by
  unfold emitYEdge
  have he : IsPolyTime fun c => List.replicate (edgeMarks c).length false := by
    have := polyEdgeMarks.comp (polySize Polynomial.X)
    simpa only [Function.comp_def, Polynomial.eval_X] using this
  exact polyFlatMapRange he
    (polyAppend (polyAppend (polyEmitYEdgeC 0) (polyEmitYEdgeC 1)) (polyEmitYEdgeC 2))

private theorem polyEmitYPad : IsPolyTime emitYPad := by
  unfold emitYPad
  have hm : IsPolyTime fun c => List.replicate (mUnary c).length false := by
    have := polyMUnary.comp (polySize Polynomial.X)
    simpa only [Function.comp_def, Polynomial.eval_X] using this
  refine polyFlatMapRange hm ?_
  have hC := polyAfterFrame
  have hJ := polyLenOf polyFirstFrame
  have hT := polyLenOf (hC.comp polyTargetMarks)
  have hBody := polyAppend
    (polyAppend (polyEmitLitPair 0 true hC hJ (polyNatConst 0))
      (polyEmitLitPair 1 true hC hJ (polyNatConst 1)))
    (polyEmitLitPair 2 true hC hJ (polyNatConst 2))
  have h := polyIte (polyLtNat hJ hT) (polyConst []) hBody
  have heq : (fun w => if (firstFrame w).length < (targetMarks (afterFrame w)).length then []
      else emitLitPair (afterFrame w) (firstFrame w).length 0 0 true ++
        emitLitPair (afterFrame w) (firstFrame w).length 1 1 true ++
        emitLitPair (afterFrame w) (firstFrame w).length 2 2 true) =
    (fun w => if decide ((firstFrame w).length < (targetMarks (afterFrame w)).length) = true then []
      else emitLitPair (afterFrame w) (firstFrame w).length 0 0 true ++
        emitLitPair (afterFrame w) (firstFrame w).length 1 1 true ++
        emitLitPair (afterFrame w) (firstFrame w).length 2 2 true) := by
    funext w; simp only [decide_eq_true_eq]
  rw [heq]; exact h

private theorem polyEmitInstance : IsPolyTime emitInstance := by
  unfold emitInstance emitAllEdges
  have hEdges := polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
    (polyAppend (polyAppend (polyConst (bitEncode [(0, 1)])) polyEmitSpoke) polyEmitTree)
    polyEmitVar) polyEmitPathD) polyEmitYVert) polyEmitYEdge) polyEmitYPad
  have hK := polyAdd (polyMul (polyNatConst 3) (polyLenOf polyWidth)) (polyNatConst 1)
  exact polyPack polyTotalVC (polyPack hEdges hK)

-- On `bitEncode (cspOfGraph n es)`, `emitInstance` emits `bitEncode (colorInstance ...)`.
private theorem emitInstance_csp (n : ℕ) (es : List (ℕ × ℕ)) :
    emitInstance (bitEncode (cspOfGraph n es)) =
      bitEncode (colorInstance n es (pOf n es.length)) := by
  set c := bitEncode (cspOfGraph n es)
  set p := pOf n es.length
  have hw : (width c).length = n := by rw [width_csp, List.length_replicate]
  have he : (edgeMarks c).length = es.length := by rw [edgeMarks_csp, List.length_replicate]
  have hp : (pUnary c).length = p := pUnary_length_csp n es
  have hm : (mUnary c).length = 2 ^ p := by rw [mUnary_csp, List.length_replicate]
  have htm : (targetMarks c).length = n + 3 * es.length := targetMarks_length_csp n es
  have hov : offVarC c = offVar p := by simp [offVarC, offVar, hp, hm]
  have hop : offPathC c = offPath (3 * n) p := by simp [offPathC, offPath, hov, hw]
  have hoy : offYC c = offY (3 * n) p := by simp [offYC, offY, hop, hw, hm]
  have htv : totalVC c = totalV (3 * n) p := by simp [totalVC, totalV, hoy, hm]
  have hspoke : emitSpoke c = bitEncode (spokeEdges p) := by
    rw [emitSpoke, hm, spokeEdges, bitEncode_list_map_single]
  have htree : emitTree c = bitEncode (treeEdges p) := by
    rw [emitTree, hp, treeEdges, bitEncode_list_flatMap]
    refine List.flatMap_congr fun h hh => ?_
    rw [List.mem_range] at hh
    have hq_eq : (qCount c h).length = 2 ^ (p - 1 - h) := by
      dsimp only [qCount]
      have hk : (List.replicate (h + 1) false).length ≤
          (bitEncode (delimit (List.replicate (h + 1) false) ++
            List.replicate (2 ^ p) false)).length + 1 := by
        simp only [length_bitEncode_bits, List.length_append, length_delimit, List.length_replicate]
        omega
      rw [mUnary_csp, halveStep_run _ _ _ hk, List.length_replicate, List.length_replicate]
      have hdiv : 2 ^ p / 2 ^ (h + 1) = 2 ^ (p - 1 - h) := by
        have heq : 2 ^ p = 2 ^ (p - 1 - h) * 2 ^ (h + 1) := by
          rw [← pow_add, show p - 1 - h + (h + 1) = p by omega]
        rw [heq, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      exact hdiv
    rw [hq_eq, bitEncode_list_flatMap]
    refine List.flatMap_congr fun q' _ => ?_
    have hinner (b : ℕ) : emitTreeInner c h q' b =
        bitEncode ((List.range (2 ^ h)).map fun s =>
          let v := 3 + h * 2 ^ p + (2 * q' + b) * 2 ^ h + s
          if s + 1 < 2 ^ h then (v, v + 1)
          else if h + 1 < p then (v, 3 + (h + 1) * 2 ^ p + 2 * q' * 2 ^ h)
          else (2, v)) := by
      unfold emitTreeInner
      have hpw : (pow2Raw (List.replicate h false) (mUnary c)).length = 2 ^ h := by
        rw [mUnary_csp, pow2Raw_eq _ _ (by
          rw [List.length_replicate, List.length_replicate]
          exact Nat.pow_le_pow_right (show 1 ≤ 2 by decide) (by omega)),
          List.length_replicate, List.length_replicate]
      rw [hm, hp, hpw, bitEncode_list_map_single]
      refine List.flatMap_congr fun s _ => ?_
      split_ifs <;> rfl
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bitEncode_list_append, hinner]
  have hvar : emitVar c = bitEncode (varEdges (3 * n) p) := by
    rw [emitVar, hw, varEdges, bitEncode_list_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [hov]
    have hcons : ((0, offVar p + 13 * i + 12) :: varPartPairs.map fun e =>
        (offVar p + 13 * i + e.1, offVar p + 13 * i + e.2)) =
      [(0, offVar p + 13 * i + 12)] ++ varPartPairs.map fun e =>
        (offVar p + 13 * i + e.1, offVar p + 13 * i + e.2) := rfl
    rw [hcons, bitEncode_list_append, bitEncode_list_map_single]
  have hpathD : emitPathD c = bitEncode (pathDEdges (3 * n) p) := by
    rw [emitPathD, hw, pathDEdges, bitEncode_list_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    have hb (b : ℕ) : emitPathDB c i b =
        bitEncode ((offVar p + 13 * i + if b = 0 then 4 else 9,
          offPath (3 * n) p + (2 * i + b) * (2 ^ p - 4)) ::
          (2, offPath (3 * n) p + (2 * i + b) * (2 ^ p - 4) + (2 ^ p - 4 - 1)) ::
          (List.range (2 ^ p - 4 - 1)).map fun k =>
            (offPath (3 * n) p + (2 * i + b) * (2 ^ p - 4) + k,
             offPath (3 * n) p + (2 * i + b) * (2 ^ p - 4) + k + 1)) := by
      unfold emitPathDB
      rw [hm, hov, hop]
      have hc2 (e1 e2 : ℕ × ℕ) (l : List (ℕ × ℕ)) :
          bitEncode (e1 :: e2 :: l) = bitEncode [e1] ++ bitEncode [e2] ++ bitEncode l := by
        rw [show e1 :: e2 :: l = ([e1] ++ [e2]) ++ l from rfl,
          bitEncode_list_append, bitEncode_list_append]
      rw [hc2, bitEncode_list_map_single]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bitEncode_list_append, hb]
  have hlp (j s v : ℕ) (pos : Bool) :
      emitLitPair c j s v pos = bitEncode (litPairEdges (3 * n) p j s (v, pos)) := by
    unfold emitLitPair litPairEdges
    rw [hoy, hov]
    have h2 (e1 e2 : ℕ × ℕ) : bitEncode [e1, e2] = bitEncode [e1] ++ bitEncode [e2] := by
      rw [show [e1, e2] = [e1] ++ [e2] from rfl, bitEncode_list_append]
    rw [h2]
  have hyV : emitYVert c = bitEncode (yVertEdges n p) := by
    rw [emitYVert, hw, yVertEdges, bitEncode_list_flatMap]
    refine List.flatMap_congr fun j _ => ?_
    simp only [hlp, bitEncode_list_append]
  have hyE : emitYEdge c = bitEncode (yEdgeEdges n es p) := by
    rw [emitYEdge, he, yEdgeEdges, bitEncode_list_flatMap]
    refine List.flatMap_congr fun t ht => ?_
    rw [List.mem_range] at ht
    have hef : frameAt (Computability.encodeNat t) (afterFrame c) =
        bitEncode (es[t].1, es[t].2, cspEdgeRel es[t].1 es[t].2) := by
      change frameAt (Computability.encodeNat t)
        (afterFrame (delimit (bitEncode (cspOfGraph n es).1) ++ bitEncode (cspOfGraph n es).2)) = _
      rw [afterFrame_delimit]
      change frameAt (Computability.encodeNat t)
        ((((cspOfGraph n es).2.map bitEncode).map delimit).flatten) = _
      rw [frameAt, undelimitBlocks_flatten_delimit]
      simp only [Computability.decode_encodeNat, cspOfGraph]
      rw [List.getD_eq_getElem _ _ (by simpa using ht)]
      simp
    have hu : Computability.decodeNat
        (firstFrame (frameAt (Computability.encodeNat t) (afterFrame c))) = es[t].1 := by
      rw [hef]
      change Computability.decodeNat (firstFrame (delimit (bitEncode es[t].1) ++
        bitEncode (es[t].2, cspEdgeRel es[t].1 es[t].2))) = es[t].1
      rw [firstFrame_delimit, MetaMathlibExt.BinaryNatEncoding.bitEncode_nat,
        Computability.decode_encodeNat]
    have hv : Computability.decodeNat
        (firstFrame (afterFrame (frameAt (Computability.encodeNat t)
          (afterFrame c)))) = es[t].2 := by
      rw [hef]
      change Computability.decodeNat (firstFrame (afterFrame (delimit (bitEncode es[t].1) ++
        (delimit (bitEncode es[t].2) ++ bitEncode (cspEdgeRel es[t].1 es[t].2))))) = es[t].2
      rw [afterFrame_delimit, firstFrame_delimit, MetaMathlibExt.BinaryNatEncoding.bitEncode_nat,
        Computability.decode_encodeNat]
    have hge : es.getD t (0, 0) = es[t] := List.getD_eq_getElem _ _ ht
    have hcol (col : ℕ) : emitYEdgeC c t col =
        bitEncode (litPairEdges (3 * n) p (n + 3 * t + col) 0 (3 * es[t].1 + col, false) ++
          litPairEdges (3 * n) p (n + 3 * t + col) 1 (3 * es[t].2 + col, false) ++
          litPairEdges (3 * n) p (n + 3 * t + col) 2 (3 * es[t].1 + col, false)) := by
      dsimp only [emitYEdgeC]
      rw [hu, hv, hw]
      simp only [hlp, bitEncode_list_append]
    rw [hge]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bitEncode_list_append,
      List.append_assoc, hcol]
  have hyP : emitYPad c = bitEncode (yPadEdges n es p) := by
    rw [emitYPad, hm, htm, yPadEdges, bitEncode_list_flatMap]
    refine List.flatMap_congr fun j _ => ?_
    split_ifs
    · rfl
    · simp only [hlp, bitEncode_list_append]
  have hall : emitAllEdges c = bitEncode (colorEdges n es p) := by
    unfold emitAllEdges colorEdges
    simp only [bitEncode_list_append, hspoke, htree, hvar, hpathD, hyV, hyE, hyP]
  unfold emitInstance colorInstance
  rw [htv, hall, hw]
  rfl

private theorem correct_on_graph {n : ℕ} {es : List (ℕ × ℕ)} (hn : 3 ≤ n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    Cslib.Complexity.Karp.col3Dec (encodeE n es) =
      hullNumberBipartiteDec (emitInstance (reduceCsp (encodeE n es))) := by
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hp := pOf_props n es.length
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hb']
  simp only [reduceCsp, decodeE_encodeE, emitInstance_csp, hullNumberBipartiteDec,
    bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_colorInstance hp.1 hn hb' hp.2.1.le, true_and]
  exact (feasible_colorInstance_iff hp.1 hn hb hp.2.1.le).symm

end PolyEmit

/-- **SAT reduces to HULL NUMBER on bipartite graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Araujo, Campos, Giroire, Sampaio and Soares (2011);
Dourado, Gimbel, Kratochvíl, Protti and Szwarcfiter (2009). -/
public theorem satDec_polyManyOneRed_hullNumberBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hullNumberBipartiteDec := by
  refine ⟨emitInstance ∘ Cslib.Complexity.Karp.reduceCsp ∘ Cslib.Complexity.Karp.reduceCol,
    (Cslib.Complexity.Karp.isPolyTime_reduceCol.comp
      Cslib.Complexity.Karp.isPolyTime_reduceCsp).comp polyEmitInstance, fun x => ?_⟩
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol]
  simp only [Function.comp_apply, Cslib.Complexity.Karp.reduceCol]
  cases Cslib.CookLevin.decodeCNF x with
  | none =>
    simp only [Cslib.Complexity.Karp.noCol]
    exact correct_on_graph (by decide) (by decide)
  | some φ =>
    have hg := Cslib.Complexity.Karp.colGood_colSt φ
    exact correct_on_graph hg.three_le fun e he => hg.em_lt e (List.mem_reverse.mp he)

end MetaMathlibExt.Complexity.NPComplete.HullNumberBipartite
