/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DOMINATING SET for chordal graphs belongs to NP

Source:
K. S. Booth and J. H. Johnson, "Dominating sets in chordal graphs", SIAM Journal on Computing
11(1) (1982), 191-199, doi:10.1137/0211015 (not read; unverified);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET (not read; unverified);
D. R. Fulkerson and O. A. Gross, "Incidence matrices and interval graphs", Pacific Journal of
Mathematics 15(3) (1965), 835-855, doi:10.2140/pjm.1965.15.835, §7, pp. 851-852;
G. A. Dirac, "On rigid circuit graphs", Abhandlungen aus dem Mathematischen Seminar der
Universität Hamburg 25 (1961), 71-76, doi:10.1007/BF02992776 (not read; unverified).
-/
module

public import CSLibExt.Complexity.NPComplete.DominatingSetChordalGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.PerfectElimination
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain

/-!
# DOMINATING SET for chordal graphs belongs to NP

This module proves `dominatingSetChordalGraphs_mem_NP`: the decision problem
`dominatingSetChordalGraphsDec` belongs to `Cslib.Complexity.NP`.

In an instance `(n, E, K)`, the vertex count `n` is encoded in binary, so listing every vertex
could take exponential space. For a well-formed, feasible instance, `exists_certificate` lists
only the endpoints of edges in `E`, in a perfect elimination order. It marks membership in a
dominating set extended to size `K`. The omitted vertices are isolated and must belong to every
dominating set.

The proof has three parts:
* **Chordality via perfect elimination orders**: a finite simple graph has no induced cycle
  `SimpleGraph.cycleGraph k` for `k ≥ 4` if and only if it is chordal in the sense of
  `SimpleGraph.IsChordal`. The characterization of chordal (rigid circuit) graphs by repeated
  elimination of simplicial vertices (a perfect elimination order) follows
  [D. R. Fulkerson and O. A. Gross, *Incidence matrices and interval graphs* (§7,
  pp. 851-852)][fulkerson1965incidence]. The proof relies on minimal vertex separators being
  cliques and on every non-complete chordal graph having two non-adjacent simplicial vertices,
  credited to G. A. Dirac, "On rigid circuit graphs", Abhandlungen aus dem Mathematischen Seminar
  der Universität Hamburg 25 (1961), 71-76, doi:10.1007/BF02992776 (not read; unverified).
* **Sparse certificate check**: `check i cert` verifies that `(n, E, K)` is a well-formed simple
  graph instance with `0 < K ≤ n`, that `cert` lists distinct vertices below `n` covering all edge
  endpoints in a perfect elimination order, that every unmarked vertex in `cert` has a marked
  neighbor in `cert`, and that the number of unmarked vertices in `cert` plus `K` equals `n`.
* **Polynomial-time verification**: expressing strict suffixes with `zipIdx` and `drop` lets
  `fun_prop` prove that `check` is raw polynomial-time. For a well-formed, feasible instance with
  canonical encoding of length `N`, the witness from `exists_certificate` has at most `2 |E| ≤ N`
  entries, each encoded in at most `N` bits. The resulting bound `N * (2 * N + 1)` on its encoded
  length supplies the completeness bound for `mem_NP_of_polyRaw`.

## References

* [D. R. Fulkerson and O. A. Gross, *Incidence matrices and interval graphs* (§7,
  pp. 851-852)][fulkerson1965incidence].
* G. A. Dirac, "On rigid circuit graphs", Abhandlungen aus dem Mathematischen Seminar der
  Universität Hamburg 25 (1961), 71-76, doi:10.1007/BF02992776 (not read; unverified).
* K. S. Booth and J. H. Johnson, "Dominating sets in chordal graphs", SIAM Journal on Computing
  11(1) (1982), 191-199, doi:10.1137/0211015 (not read; unverified).
* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetChordalGraphs

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### Chordal graphs and perfect elimination orders -/

/-- A simple graph has no induced cycle of length at least `4`. -/
private def NoLongHole {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ k, 4 ≤ k → ¬ (SimpleGraph.cycleGraph k).IsIndContained G

private theorem noLongHole_induce {V : Type*} {G : SimpleGraph V}
    (h : NoLongHole G) (s : Set V) : NoLongHole (G.induce s) := by
  intro k hk ⟨f⟩
  exact h k hk ⟨(SimpleGraph.Embedding.induce s).comp f⟩

/-- A finite simple graph admitting a perfect elimination order has no induced cycle of length at
least `4`. -/
private theorem noLongHole_of_isChordal {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : G.IsChordal) : NoLongHole G := by
  intro k hk ⟨f⟩
  obtain ⟨m, e, he⟩ := SimpleGraph.isChordal_iff_exists_perfectEliminationOrder.mp h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hne : (Finset.univ : Finset (Fin (r + 4))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun j => (e.symm (f j)).val) hne
  let j₁ : Fin (r + 4) := ⟨(j₀.val + (r + 3)) % (r + 4), Nat.mod_lt _ (by omega)⟩
  let j₂ : Fin (r + 4) := ⟨(j₀.val + 1) % (r + 4), Nat.mod_lt _ (by omega)⟩
  have h1val : j₁.val = if j₀.val = 0 then r + 3 else j₀.val - 1 := by
    change (j₀.val + (r + 3)) % (r + 4) = _
    by_cases h0 : j₀.val = 0
    · simp [h0, Nat.mod_eq_of_lt (by omega : r + 3 < r + 4)]
    · have hj : j₀.val < r + 4 := j₀.isLt
      have hsub : j₀.val + (r + 3) = (j₀.val - 1) + (r + 4) := by omega
      rw [ite_eq_right h0, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h2val : j₂.val = if j₀.val = r + 3 then 0 else j₀.val + 1 := by
    change (j₀.val + 1) % (r + 4) = _
    by_cases hl : j₀.val = r + 3
    · simp [hl]
    · have hj : j₀.val < r + 4 := j₀.isLt
      rw [ite_eq_right hl, Nat.mod_eq_of_lt (by omega)]
  have hsub_val : ∀ a b : Fin (r + 4),
      (a - b).val = if b.val ≤ a.val then a.val - b.val else r + 4 + a.val - b.val := by
    intro a b
    rw [Fin.val_sub]
    have ha := a.isLt
    have hb := b.isLt
    split_ifs with hle
    · rw [show r + 4 - b.val + a.val = (a.val - b.val) + (r + 4) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [show r + 4 - b.val + a.val = r + 4 + a.val - b.val by omega,
        Nat.mod_eq_of_lt (by omega)]
  have hadj₁ : (SimpleGraph.cycleGraph (r + 4)).Adj j₀ j₁ := by
    rw [SimpleGraph.cycleGraph_adj']
    left
    rw [hsub_val, h1val]
    have hj := j₀.isLt
    split_ifs <;> omega
  have hadj₂ : (SimpleGraph.cycleGraph (r + 4)).Adj j₀ j₂ := by
    rw [SimpleGraph.cycleGraph_adj']
    right
    rw [hsub_val, h2val]
    have hj := j₀.isLt
    split_ifs <;> omega
  have hne12 : j₁ ≠ j₂ := by
    intro heq
    have := congrArg Fin.val heq
    rw [h1val, h2val] at this
    have hj := j₀.isLt
    split_ifs at this <;> omega
  have hnadj12 : ¬ (SimpleGraph.cycleGraph (r + 4)).Adj j₁ j₂ := by
    rw [SimpleGraph.cycleGraph_adj', hsub_val, hsub_val, h1val, h2val]
    have hj := j₀.isLt
    split_ifs <;> omega
  have hG1 : G.Adj (f j₀) (f j₁) := f.map_rel_iff.mpr hadj₁
  have hG2 : G.Adj (f j₀) (f j₂) := f.map_rel_iff.mpr hadj₂
  have hG12 : ¬ G.Adj (f j₁) (f j₂) := fun h' => hnadj12 (f.map_rel_iff.mp h')
  have hlt1 : e.symm (f j₀) < e.symm (f j₁) := by
    refine lt_of_le_of_ne (hmin j₁ (Finset.mem_univ _)) ?_
    intro heq
    exact hG1.ne (f.injective (e.symm.injective heq) ▸ rfl)
  have hlt2 : e.symm (f j₀) < e.symm (f j₂) := by
    refine lt_of_le_of_ne (hmin j₂ (Finset.mem_univ _)) ?_
    intro heq
    exact hG2.ne (f.injective (e.symm.injective heq) ▸ rfl)
  have hne' : e.symm (f j₁) ≠ e.symm (f j₂) := fun heq =>
    hne12 (f.injective (e.symm.injective heq))
  have hpe := (SimpleGraph.isPerfectEliminationOrder_iff.mp he) hlt1 hlt2 hne'
    (by simpa using hG1) (by simpa using hG2)
  exact hG12 (by simpa using hpe)

/-- A walk in `G[(S.erase x)ᶜ]` between two vertices separated by `S` hits a neighbor of `x` in
the `Sᶜ`-component of its start vertex. -/
private theorem exists_adj_in_comp {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {x u v : V}
    (hu : u ∉ S) (hv : v ∉ S)
    (hsep : ¬ (G.induce (S : Set V)ᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩)
    (w : (G.induce ((S.erase x : Finset V) : Set V)ᶜ).Walk
      ⟨u, fun h => hu (Finset.erase_subset x S h)⟩
      ⟨v, fun h => hv (Finset.erase_subset x S h)⟩) :
    ∃ z, ∃ hz : z ∉ S, (G.induce (S : Set V)ᶜ).Reachable ⟨u, hu⟩ ⟨z, hz⟩ ∧ G.Adj z x := by
  generalize hu' : (⟨u, fun h => hu (Finset.erase_subset x S h)⟩ :
    ↥((S.erase x : Finset V) : Set V)ᶜ) = a at w
  generalize hv' : (⟨v, fun h => hv (Finset.erase_subset x S h)⟩ :
    ↥((S.erase x : Finset V) : Set V)ᶜ) = b at w
  induction w generalizing u with
  | nil =>
    have huv : u = v := congrArg Subtype.val (hu'.trans hv'.symm)
    subst huv
    exact absurd SimpleGraph.Reachable.rfl hsep
  | @cons p q r hadj w' ih =>
    subst hu'
    by_cases hqx : q.val = x
    · exact ⟨u, hu, SimpleGraph.Reachable.rfl, hqx ▸ hadj⟩
    · have hqS : q.val ∉ S := fun hmem => q.property (Finset.mem_erase.mpr ⟨hqx, hmem⟩)
      have hstep : (G.induce (S : Set V)ᶜ).Adj ⟨u, hu⟩ ⟨q.val, hqS⟩ := hadj
      have hsep' : ¬ (G.induce (S : Set V)ᶜ).Reachable ⟨q.val, hqS⟩ ⟨v, hv⟩ :=
        fun hr => hsep (hstep.reachable.trans hr)
      obtain ⟨z, hz, hrz, hzx⟩ := ih hqS hsep' (Subtype.ext rfl) hv'
      exact ⟨z, hz, hstep.reachable.trans hrz, hzx⟩

/-- A list of vertices forming a walk from `x` to `y` with nonempty interior inside `C`. -/
private def IsInternalWalk {V : Type*} (G : SimpleGraph V) (C : Finset V) (x y : V)
    (l : List V) : Prop :=
  l ≠ [] ∧ (∀ v ∈ l, v ∈ C) ∧ (x :: l ++ [y]).IsChain G.Adj

/-- Any two vertices with neighbors in a connected component of `G[Sᶜ]` are joined by a walk whose
interior lies in that component. -/
private theorem exists_internalWalk_of_reachable {V : Type*} {G : SimpleGraph V}
    {S C : Finset V} {x y u₁ u₂ : V}
    (hu₁ : u₁ ∉ S) (hu₂ : u₂ ∉ S)
    (hx : G.Adj x u₁) (hy : G.Adj u₂ y)
    (hclosed : ∀ z (hz : z ∉ S), (G.induce (S : Set V)ᶜ).Reachable ⟨u₁, hu₁⟩ ⟨z, hz⟩ → z ∈ C)
    (hr : (G.induce (S : Set V)ᶜ).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩) :
    ∃ l : List V, IsInternalWalk G C x y l := by
  obtain ⟨w⟩ := hr
  let l : List V := w.support.map Subtype.val
  have hne : l ≠ [] := fun h => w.support_ne_nil (List.map_eq_nil_iff.mp h)
  have hmem : ∀ v ∈ l, v ∈ C := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
    exact hclosed z.val z.property
      (SimpleGraph.Walk.reachable_of_mem_support w.start_mem_support hz)
  have hchain_w : l.IsChain G.Adj := by
    have h := (w.map (SimpleGraph.Embedding.induce (S : Set V)ᶜ).toHom).isChain_adj_support
    rw [SimpleGraph.Walk.support_map] at h
    exact h
  have hhead : l.head hne = u₁ := by
    simp only [l, List.head_map]
    exact congrArg Subtype.val w.head_support
  have hlast : l.getLast hne = u₂ := by
    simp only [l, List.getLast_map]
    exact congrArg Subtype.val w.getLast_support
  have h1 : (x :: l).IsChain G.Adj := by
    match hl : l with
    | [] => exact absurd rfl hne
    | a :: as =>
      have ha : a = u₁ := by simpa using hhead
      subst ha
      exact List.IsChain.cons_cons hx hchain_w
  have h2 : (x :: l ++ [y]).IsChain G.Adj := by
    have hne' : x :: l ≠ [] := List.cons_ne_nil _ _
    have hlast' : (x :: l).getLast hne' = u₂ := by
      rw [List.getLast_cons hne, hlast]
    exact List.IsChain.append h1 (List.isChain_singleton y) fun a ha b hb => by
      have ha' : a = u₂ := by
        rw [List.getLast?_eq_some_getLast hne', Option.mem_def, Option.some.injEq] at ha
        exact ha.symm.trans hlast'
      have hb' : b = y := (by simpa using hb : y = b).symm
      rw [ha', hb']
      exact hy
  exact ⟨l, hne, hmem, h2⟩

/-- A shortest internal walk from `x` to `y` through `C` is duplicate-free and chordless when
`x` and `y` are nonadjacent. -/
private theorem exists_chordless_internalWalk {V : Type*} {G : SimpleGraph V} {C : Finset V}
    {x y : V} (hnadj : ¬ G.Adj x y) (hex : ∃ l : List V, IsInternalWalk G C x y l) :
    ∃ l : List V, IsInternalWalk G C x y l ∧ l.Nodup ∧
      ∀ (i j : ℕ) (hi : i < (x :: l ++ [y]).length) (hj : j < (x :: l ++ [y]).length),
        i + 2 ≤ j → ¬ G.Adj (x :: l ++ [y])[i] (x :: l ++ [y])[j] := by
  classical
  have hnat : ∃ d : ℕ, ∃ l : List V, l.length = d ∧ IsInternalWalk G C x y l := by
    obtain ⟨l, hl⟩ := hex
    exact ⟨l.length, l, rfl, hl⟩
  let d := Nat.find hnat
  obtain ⟨l, hlen, hwalk⟩ := Nat.find_spec hnat
  have hmin : ∀ l' : List V, IsInternalWalk G C x y l' → l.length ≤ l'.length := by
    intro l' hl'
    rw [hlen]
    exact Nat.find_min' hnat ⟨l', rfl, hl'⟩
  obtain ⟨hne, hmem, hchain⟩ := hwalk
  set pts : List V := x :: l ++ [y] with hpts_def
  have hpts_len : pts.length = l.length + 2 := by simp [pts]
  have hpts_zero : pts[0]'(by omega) = x := by simp [pts]
  have hpts_last : pts[l.length + 1]'(by omega) = y := by
    simp only [pts, List.cons_append, List.getElem_cons_succ]
    rw [List.getElem_append_right (by omega)]
    simp
  have hpts_mid : ∀ k (hk : k < l.length), pts[k + 1]'(by omega) = l[k] := by
    intro k hk
    simp only [pts, List.cons_append, List.getElem_cons_succ]
    rw [List.getElem_append_left hk]
  -- Helper: any shorter chain of length ≥ 3 starting at `x`, ending at `y`, with interior in `C`
  -- contradicts minimality of `l`.
  have contra_short : ∀ (q : List V) (hq3 : 3 ≤ q.length) (hqlt : q.length < pts.length),
      q[0]'(by omega) = x → q[q.length - 1]'(by omega) = y →
      (∀ k (hk : 1 ≤ k ∧ k + 1 < q.length), q[k]'(by omega) ∈ C) →
      q.IsChain G.Adj → False := by
    intro q hq3 hqlt hq0 hql hqC hqch
    let l' := q.tail.dropLast
    have hl'_len : l'.length = q.length - 2 := by simp [l']; omega
    have hl'_ne : l' ≠ [] := by
      intro he
      have := congrArg List.length he
      simp [hl'_len] at this
      omega
    have hl'_get : ∀ k (hk : k < l'.length), l'[k] = q[k + 1]'(by omega) := by
      intro k hk
      simp [l', List.getElem_dropLast, List.getElem_tail]
    have hl'_mem : ∀ v ∈ l', v ∈ C := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      rw [hl'_get k hk]
      exact hqC (k + 1) ⟨by omega, by omega⟩
    have hq_eq : x :: l' ++ [y] = q := by
      apply List.ext_getElem
      · simp [hl'_len]; omega
      · intro k hk1 hk2
        cases k with
        | zero => simp [hq0]
        | succ k' =>
          simp only [List.cons_append, List.getElem_cons_succ]
          by_cases hkl : k' < l'.length
          · rw [List.getElem_append_left hkl, hl'_get k' hkl]
          · rw [List.getElem_append_right (by omega)]
            have hk_last : k' + 1 = q.length - 1 := by omega
            have h0 : k' - l'.length = 0 := by omega
            simp only [h0, List.getElem_singleton]
            rw [← hql]
            congr 1
            omega
    have hl'_walk : IsInternalWalk G C x y l' := ⟨hl'_ne, hl'_mem, hq_eq.symm ▸ hqch⟩
    have := hmin l' hl'_walk
    omega
  have hchord : ∀ (i j : ℕ) (hi : i < pts.length) (hj : j < pts.length),
      i + 2 ≤ j → ¬ G.Adj pts[i] pts[j] := by
    intro i j hi hj hij hadj
    by_cases hfull : i = 0 ∧ j = pts.length - 1
    · rcases hfull with ⟨rfl, rfl⟩
      have hlast_eq : pts[pts.length - 1] = y := by
        convert hpts_last using 2
        omega
      rw [hpts_zero, hlast_eq] at hadj
      exact hnadj hadj
    · let q := pts.take (i + 1) ++ pts.drop j
      have htake_len : (pts.take (i + 1)).length = i + 1 := by simp; omega
      have hdrop_len : (pts.drop j).length = pts.length - j := by simp
      have hq_len : q.length = i + 1 + (pts.length - j) := by simp [q, htake_len, hdrop_len]
      have hq3 : 3 ≤ q.length := by omega
      have hqlt : q.length < pts.length := by omega
      have hq0 : q[0]'(by omega) = x := by
        simp only [q]
        rw [List.getElem_append_left (by omega), List.getElem_take]
        exact hpts_zero
      have hql : q[q.length - 1]'(by omega) = y := by
        have hidx : (pts.take (i + 1)).length ≤ q.length - 1 := by omega
        have hget : q[q.length - 1]'(by omega) =
            (pts.drop j)[q.length - 1 - (pts.take (i + 1)).length]'(by omega) :=
          List.getElem_append_right hidx
        rw [hget, List.getElem_drop]
        have heq : j + (q.length - 1 - (pts.take (i + 1)).length) = l.length + 1 := by omega
        simp only [heq]
        exact hpts_last
      have hqC : ∀ k (hk : 1 ≤ k ∧ k + 1 < q.length), q[k]'(by omega) ∈ C := by
        intro k hk
        by_cases hki : k < (pts.take (i + 1)).length
        · have hget : q[k]'(by omega) = pts[k]'(by omega) := by
            simp only [q]
            rw [List.getElem_append_left hki, List.getElem_take]
          rw [hget]
          have hm : k - 1 < l.length := by omega
          have := hpts_mid (k - 1) hm
          have hk1 : (k - 1) + 1 = k := by omega
          simp only [hk1] at this
          rw [this]
          exact hmem _ (List.getElem_mem hm)
        · have hget : q[k]'(by omega) = pts[j + (k - (pts.take (i + 1)).length)]'(by omega) := by
            simp only [q]
            rw [List.getElem_append_right (by omega), List.getElem_drop]
          rw [hget]
          have hm : j + (k - (pts.take (i + 1)).length) - 1 < l.length := by omega
          have := hpts_mid (j + (k - (pts.take (i + 1)).length) - 1) hm
          have hk1 : (j + (k - (pts.take (i + 1)).length) - 1) + 1 =
              j + (k - (pts.take (i + 1)).length) := by omega
          simp only [hk1] at this
          rw [this]
          exact hmem _ (List.getElem_mem hm)
      have hqch : q.IsChain G.Adj := by
        refine List.IsChain.append (hchain.take (i + 1)) (hchain.drop j) fun a ha b hb => ?_
        have hne1 : pts.take (i + 1) ≠ [] := by
          intro h; have := congrArg List.length h; simp [htake_len] at this
        have hne2 : pts.drop j ≠ [] := by
          intro h; have := congrArg List.length h; simp [hdrop_len] at this; omega
        have ha' : a = pts[i] := by
          rw [List.getLast?_eq_some_getLast hne1, Option.mem_def, Option.some.injEq] at ha
          rw [← ha, List.getLast_eq_getElem, List.getElem_take]
          congr 1; omega
        have hb' : b = pts[j] := by
          rw [List.head?_eq_some_head hne2, Option.mem_def, Option.some.injEq] at hb
          rw [← hb, List.head_eq_getElem_zero, List.getElem_drop]
          simp
        rw [ha', hb']
        exact hadj
      exact contra_short q hq3 hqlt hq0 hql hqC hqch
  have hnodup : l.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    dsimp only at heq
    by_contra hne_ab
    have hlt : a < b ∨ b < a := Nat.lt_or_gt.mp (fun h => hne_ab (Fin.ext h))
    wlog hab : a < b generalizing a b
    · exact this b hb a ha heq.symm (Ne.symm hne_ab) hlt.symm (hlt.resolve_left hab)
    -- `pts[a + 1] = l[a] = l[b] = pts[b + 1]`, so `pts[a]` is adjacent to `pts[b + 1]`.
    have hadj_a : G.Adj (pts[a]'(by omega)) (pts[a + 1]'(by omega)) :=
      (List.isChain_iff_getElem.mp hchain) a (by omega)
    have heq_pts : pts[a + 1]'(by omega) = pts[b + 1]'(by omega) := by
      rw [hpts_mid a ha, hpts_mid b hb, heq]
    rw [heq_pts] at hadj_a
    exact hchord a (b + 1) (by omega) (by omega) (by omega) hadj_a
  exact ⟨l, ⟨hne, hmem, hchain⟩, hnodup, hchord⟩

/-- **Minimal vertex separators in chordal graphs are cliques.** In a finite graph with no induced
cycle of length at least `4`, every inclusion-minimal vertex separator between two nonadjacent
vertices is a clique. -/
private theorem minimal_separator_isClique {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hG : NoLongHole G) {a b : V} {S : Finset V}
    (haS : a ∉ S) (hbS : b ∉ S)
    (hsep : ¬ (G.induce (S : Set V)ᶜ).Reachable ⟨a, haS⟩ ⟨b, hbS⟩)
    (hmin : ∀ x ∈ S, (G.induce ((S.erase x : Finset V) : Set V)ᶜ).Reachable
      ⟨a, fun h => haS (Finset.erase_subset x S h)⟩
      ⟨b, fun h => hbS (Finset.erase_subset x S h)⟩) :
    G.IsClique (S : Set V) := by
  classical
  let _ := Fintype.ofFinite V
  let A : Finset V := Finset.univ.filter fun v =>
    ∃ hv : v ∉ S, (G.induce (S : Set V)ᶜ).Reachable ⟨a, haS⟩ ⟨v, hv⟩
  let B : Finset V := Finset.univ.filter fun v =>
    ∃ hv : v ∉ S, (G.induce (S : Set V)ᶜ).Reachable ⟨b, hbS⟩ ⟨v, hv⟩
  have hA_notS : ∀ v ∈ A, v ∉ S := fun v hv => (Finset.mem_filter.mp hv).2.choose
  have hB_notS : ∀ v ∈ B, v ∉ S := fun v hv => (Finset.mem_filter.mp hv).2.choose
  have hAB_disj : ∀ u ∈ A, ∀ v ∈ B, u ≠ v := by
    intro u hu v hv heq
    subst heq
    obtain ⟨huS, hru⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hvS, hrv⟩ := (Finset.mem_filter.mp hv).2
    exact hsep (hru.trans hrv.symm)
  have hAB_nadj : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨huS, hru⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hvS, hrv⟩ := (Finset.mem_filter.mp hv).2
    have hstep : (G.induce (S : Set V)ᶜ).Adj ⟨u, huS⟩ ⟨v, hvS⟩ := hadj
    exact hsep ((hru.trans hstep.reachable).trans hrv.symm)
  have hneighA : ∀ x ∈ S, ∃ u ∈ A, G.Adj x u := by
    intro x hx
    obtain ⟨w⟩ := hmin x hx
    obtain ⟨z, hzS, hrz, hzx⟩ := exists_adj_in_comp haS hbS hsep w
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS, hrz⟩, hzx.symm⟩
  have hneighB : ∀ x ∈ S, ∃ v ∈ B, G.Adj x v := by
    intro x hx
    obtain ⟨w⟩ := (hmin x hx).symm
    have hsep' : ¬ (G.induce (S : Set V)ᶜ).Reachable ⟨b, hbS⟩ ⟨a, haS⟩ :=
      fun hr => hsep hr.symm
    obtain ⟨z, hzS, hrz, hzx⟩ := exists_adj_in_comp hbS haS hsep' w
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS, hrz⟩, hzx.symm⟩
  intro x hx y hy hxy
  by_contra hnadj
  obtain ⟨u₁, hu₁A, hxu₁⟩ := hneighA x hx
  obtain ⟨u₂, hu₂A, hyu₂⟩ := hneighA y hy
  obtain ⟨hu₁S, hru₁⟩ := (Finset.mem_filter.mp hu₁A).2
  obtain ⟨hu₂S, hru₂⟩ := (Finset.mem_filter.mp hu₂A).2
  obtain ⟨l₁, ⟨hl₁_ne, hl₁_A, hl₁_ch⟩, hl₁_nd, hl₁_chd⟩ :=
    exists_chordless_internalWalk hnadj
      (exists_internalWalk_of_reachable (C := A) hu₁S hu₂S hxu₁ hyu₂.symm
        (fun z hz hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, hru₁.trans hr⟩)
        (hru₁.symm.trans hru₂))
  obtain ⟨v₁, hv₁B, hyv₁⟩ := hneighB y hy
  obtain ⟨v₂, hv₂B, hxv₂⟩ := hneighB x hx
  obtain ⟨hv₁S, hrv₁⟩ := (Finset.mem_filter.mp hv₁B).2
  obtain ⟨hv₂S, hrv₂⟩ := (Finset.mem_filter.mp hv₂B).2
  have hnadj' : ¬ G.Adj y x := fun h => hnadj h.symm
  obtain ⟨l₂, ⟨hl₂_ne, hl₂_B, hl₂_ch⟩, hl₂_nd, hl₂_chd⟩ :=
    exists_chordless_internalWalk hnadj'
      (exists_internalWalk_of_reachable (C := B) hv₁S hv₂S hyv₁ hxv₂.symm
        (fun z hz hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, hrv₁.trans hr⟩)
        (hrv₁.symm.trans hrv₂))
  -- Assemble the induced cycle `[x] ++ l₁ ++ [y] ++ l₂`.
  let cyc : List V := [x] ++ l₁ ++ [y] ++ l₂
  have hl₁_pos : 1 ≤ l₁.length := List.length_pos_iff.mpr hl₁_ne
  have hl₂_pos : 1 ≤ l₂.length := List.length_pos_iff.mpr hl₂_ne
  set p := l₁.length + 1
  set k := cyc.length
  have hk_eq : k = l₁.length + l₂.length + 2 := by simp [k, cyc]; omega
  have hk4 : 4 ≤ k := by omega
  -- Index access formulas for `cyc`, `pts₁ = x :: l₁ ++ [y]`, and `pts₂ = y :: l₂ ++ [x]`.
  set pts₁ : List V := x :: l₁ ++ [y]
  set pts₂ : List V := y :: l₂ ++ [x]
  have hpts₁_len : pts₁.length = p + 1 := by simp [pts₁, p]
  have hpts₂_len : pts₂.length = l₂.length + 2 := by simp [pts₂]
  have hcyc_le_p : ∀ i (hi : i ≤ p), cyc[i]'(by omega) = pts₁[i]'(by omega) := by
    intro i hi
    have hsplit : cyc = pts₁ ++ l₂ := by simp [cyc, pts₁, List.append_assoc]
    simp only [hsplit]
    rw [List.getElem_append_left (by omega)]
  have hcyc_ge_p : ∀ i (hlo : p ≤ i) (hi : i < k),
      cyc[i]'(by omega) = pts₂[i - p]'(by omega) := by
    intro i hlo hi
    have hsplit : cyc = (x :: l₁) ++ (y :: l₂) := by simp [cyc, List.append_assoc]
    have hpts₂_eq : pts₂ = (y :: l₂) ++ [x] := rfl
    simp only [hsplit, hpts₂_eq]
    rw [List.getElem_append_right (by simp; omega),
      List.getElem_append_left (by simp; omega)]
    congr 1
  have hcyc_zero_pts₂ : cyc[0]'(by omega) = pts₂[l₂.length + 1]'(by omega) := by
    have h0 : cyc[0]'(by omega) = x := by simp [cyc]
    have hl : pts₂[l₂.length + 1]'(by omega) = x := by
      simp only [pts₂, List.cons_append, List.getElem_cons_succ]
      rw [List.getElem_append_right (by omega)]
      simp
    rw [h0, hl]
  have hcyc_in_A : ∀ i (h1 : 1 ≤ i) (h2 : i < p), cyc[i]'(by omega) ∈ A := by
    intro i h1 h2
    rw [hcyc_le_p i (by omega)]
    cases i with
    | zero => omega
    | succ m =>
      have hmid : pts₁[m + 1]'(by omega) = l₁[m]'(by omega) := by
        simp only [pts₁, List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by omega)]
      rw [hmid]
      exact hl₁_A _ (List.getElem_mem _)
  have hpts₂_in_B : ∀ d (hd1 : 1 ≤ d) (hd2 : d < l₂.length + 1), pts₂[d]'(by omega) ∈ B := by
    intro d hd1 hd2
    cases d with
    | zero => omega
    | succ m =>
      have hmid : pts₂[m + 1]'(by omega) = l₂[m]'(by omega) := by
        simp only [pts₂, List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by omega)]
      rw [hmid]
      exact hl₂_B _ (List.getElem_mem _)
  have hcyc_in_B : ∀ i (h1 : p < i) (h2 : i < k), cyc[i]'(by omega) ∈ B := by
    intro i h1 h2
    rw [hcyc_ge_p i (by omega) h2]
    exact hpts₂_in_B (i - p) (by omega) (by omega)
  have hcyc_nodup : cyc.Nodup := by
    have hsplit : cyc = x :: (l₁ ++ (y :: l₂)) := by simp [cyc, List.append_assoc]
    rw [hsplit, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hxmem
      simp only [List.mem_append, List.mem_cons] at hxmem
      rcases hxmem with h1 | rfl | h2
      · exact hA_notS x (hl₁_A x h1) hx
      · exact hxy rfl
      · exact hB_notS x (hl₂_B x h2) hx
    · rw [List.nodup_append]
      refine ⟨hl₁_nd, List.nodup_cons.mpr ⟨fun hym => hB_notS y (hl₂_B y hym) hy, hl₂_nd⟩, ?_⟩
      intro u hu v hv heq
      subst heq
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hA_notS u (hl₁_A u hu) hy
      · exact hAB_disj u (hl₁_A u hu) u (hl₂_B u hv') rfl
  -- Adjacency in `G` matches adjacency in `cycleGraph k`.
  have hadj_iff : ∀ (i j : Fin k),
      G.Adj cyc[i.val] cyc[j.val] ↔ (SimpleGraph.cycleGraph k).Adj i j := by
    have half : ∀ (i j : Fin k), i.val < j.val →
        (G.Adj cyc[i.val] cyc[j.val] ↔ (SimpleGraph.cycleGraph k).Adj i j) := by
      intro i j hij
      have hcyc_adj : (SimpleGraph.cycleGraph k).Adj i j ↔
          j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = k - 1) := by
        rw [SimpleGraph.cycleGraph_adj']
        have hji : (j - i).val = j.val - i.val := Fin.sub_val_of_le (Fin.le_def.mpr hij.le)
        have hij' : (i - j).val = k - (j.val - i.val) := by
          rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hij)]
          omega
        rw [hji, hij']
        omega
      rw [hcyc_adj]
      by_cases hj_le : j.val ≤ p
      · -- Both `i, j ≤ p`: inside `pts₁`.
        rw [hcyc_le_p i.val (by omega), hcyc_le_p j.val hj_le]
        constructor
        · intro hadj
          by_cases hstep : j.val = i.val + 1
          · exact Or.inl hstep
          · exact absurd hadj (hl₁_chd i.val j.val (by omega) (by omega) (by omega))
        · rintro (hstep | ⟨h0, hlast⟩)
          · have hch := (List.isChain_iff_getElem.mp hl₁_ch) i.val (by omega)
            simpa [hstep] using hch
          · omega
      · by_cases hi_ge : p ≤ i.val
        · -- Both `p ≤ i < j < k`: inside `pts₂`.
          rw [hcyc_ge_p i.val hi_ge i.isLt, hcyc_ge_p j.val (by omega) j.isLt]
          constructor
          · intro hadj
            by_cases hstep : j.val = i.val + 1
            · exact Or.inl hstep
            · exact absurd hadj (hl₂_chd (i.val - p) (j.val - p) (by omega) (by omega) (by omega))
          · rintro (hstep | ⟨h0, hlast⟩)
            · have hch := (List.isChain_iff_getElem.mp hl₂_ch) (i.val - p) (by omega)
              have heq : i.val - p + 1 = j.val - p := by omega
              simpa [heq] using hch
            · omega
        · by_cases hi0 : i.val = 0
          · -- `i = 0`, `j > p`: `cyc[0] = pts₂[l₂.length + 1]`, `cyc[j] = pts₂[j - p]`.
            have hi0' : cyc[i.val] = pts₂[l₂.length + 1]'(by omega) := by
              simpa [hi0] using hcyc_zero_pts₂
            rw [hi0', hcyc_ge_p j.val (by omega) j.isLt]
            constructor
            · intro hadj
              by_cases hlast : j.val = k - 1
              · exact Or.inr ⟨hi0, hlast⟩
              · exact absurd hadj.symm
                  (hl₂_chd (j.val - p) (l₂.length + 1) (by omega) (by omega) (by omega))
            · rintro (hstep | ⟨-, hlast⟩)
              · omega
              · have hch := (List.isChain_iff_getElem.mp hl₂_ch) l₂.length (by omega)
                have heq : j.val - p = l₂.length := by omega
                simpa [heq] using hch.symm
          · -- `1 ≤ i < p` (in `A`) and `p < j < k` (in `B`): neither adjacent!
            have hna : ¬ G.Adj cyc[i.val] cyc[j.val] :=
              hAB_nadj _ (hcyc_in_A i.val (by omega) (by omega))
                _ (hcyc_in_B j.val (by omega) j.isLt)
            constructor
            · intro h; exact absurd h hna
            · rintro (hstep | ⟨h0, -⟩) <;> omega
    intro i j
    rcases lt_trichotomy i.val j.val with hij | heq | hji
    · exact half i j hij
    · have : i = j := Fin.ext heq
      subst this
      simp
    · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := SimpleGraph.cycleGraph k)]
      exact half j i hji
  refine hG k hk4 ⟨⟨⟨fun i => cyc[i.val], ?_⟩, ?_⟩⟩
  · intro i j heq
    exact Fin.ext (Fin.val_eq_of_eq ((List.nodup_iff_injective_getElem.mp hcyc_nodup) heq))
  · intro i j
    exact hadj_iff i j

/-- **Two nonadjacent simplicial vertices.** Every finite simple graph with no induced cycle of
length at least `4` is either complete or has two nonadjacent simplicial vertices. -/
private theorem dirac_two_simplicial :
    ∀ (m : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = m → NoLongHole G →
      G = ⊤ ∨ ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
        G.IsClique (G.neighborSet u) ∧ G.IsClique (G.neighborSet v) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V _ G hm hG
    classical
    by_cases htop : G = ⊤
    · exact Or.inl htop
    · right
      obtain ⟨a, b, hab, hnadj⟩ := SimpleGraph.ne_top_iff_exists_not_adj.mp htop
      -- Pick a minimal `a`-`b` separator `S : Finset V`.
      let Seps : Finset (Finset V) := Finset.univ.filter fun S =>
        ∃ ha : a ∉ S, ∃ hb : b ∉ S, ¬ (G.induce (S : Set V)ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩
      have hSeps_ne : Seps.Nonempty := by
        let S₀ : Finset V := Finset.univ.erase a |>.erase b
        refine ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
        · simp [S₀]
        · simp [S₀]
        · intro hr
          obtain ⟨w⟩ := hr
          cases w with
          | nil => exact hab rfl
          | @cons u₁ u₂ u₃ hadj w' =>
            have hu₂ : u₂.val = a ∨ u₂.val = b := by
              have hnot := u₂.property
              simp [S₀] at hnot
              tauto
            rcases hu₂ with hu₂ | hu₂
            · exact hadj.ne (Subtype.ext hu₂.symm)
            · exact hnadj (hu₂ ▸ hadj)
      obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image Seps Finset.card hSeps_ne
      obtain ⟨haS, hbS, hsep⟩ := (Finset.mem_filter.mp hSmem).2
      have hminS : ∀ x ∈ S, (G.induce ((S.erase x : Finset V) : Set V)ᶜ).Reachable
          ⟨a, fun h => haS (Finset.erase_subset x S h)⟩
          ⟨b, fun h => hbS (Finset.erase_subset x S h)⟩ := by
        intro x hx
        by_contra hnr
        have hmem' : S.erase x ∈ Seps := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun h => haS (Finset.erase_subset x S h),
            fun h => hbS (Finset.erase_subset x S h), hnr⟩
        have hle := hSmin (S.erase x) hmem'
        have hlt : (S.erase x).card < S.card := Finset.card_erase_lt_of_mem hx
        omega
      have hScl : G.IsClique (S : Set V) := minimal_separator_isClique hG haS hbS hsep hminS
      -- Partition `V \ S` into `A` (component of `a`) and `B = Sᶜ \ A` (contains `b`).
      let A : Finset V := Finset.univ.filter fun v =>
        ∃ hv : v ∉ S, (G.induce (S : Set V)ᶜ).Reachable ⟨a, haS⟩ ⟨v, hv⟩
      let B : Finset V := Finset.univ.filter fun v => v ∉ S ∧ v ∉ A
      have haA : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haS, SimpleGraph.Reachable.rfl⟩
      have hbB : b ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbS, fun h => by
        obtain ⟨_, hr⟩ := (Finset.mem_filter.mp h).2; exact hsep hr⟩
      have hAB_nadj : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
        intro u hu v hv hadj
        obtain ⟨huS, hru⟩ := (Finset.mem_filter.mp hu).2
        obtain ⟨hvS, hvA⟩ := (Finset.mem_filter.mp hv).2
        have hstep : (G.induce (S : Set V)ᶜ).Adj ⟨u, huS⟩ ⟨v, hvS⟩ := hadj
        exact hvA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, hru.trans hstep.reachable⟩)
      -- Helper: any side `X ∈ {A, B}` disjoint from `S` with no edges to the opposite side and
      -- strictly smaller `X ∪ S` contains a vertex simplicial in `G`.
      have side_simplicial : ∀ (X : Finset V), X.Nonempty → (∀ v ∈ X, v ∉ S) →
          (∀ u ∈ X, ∀ w, G.Adj u w → w ∈ X ∪ S) → (X ∪ S).card < m →
          ∃ u ∈ X, G.IsClique (G.neighborSet u) := by
        intro X ⟨x₀, hx₀⟩ hXS hclosed hcard
        let s : Set V := ((X ∪ S : Finset V) : Set V)
        have hcard' : Fintype.card s = (X ∪ S).card := Fintype.card_coe _
        have lift_simplicial : ∀ u : s, u.val ∈ X →
            (G.induce s).IsClique ((G.induce s).neighborSet u) →
            G.IsClique (G.neighborSet u.val) := by
          intro u huX hcl y hy z hz hyz
          have hy' : y ∈ s := hclosed u.val huX y hy
          have hz' : z ∈ s := hclosed u.val huX z hz
          exact hcl (x := ⟨y, hy'⟩) hy (y := ⟨z, hz'⟩) hz (fun e => hyz (congrArg Subtype.val e))
        rcases ih (X ∪ S).card hcard (G.induce s) hcard' (noLongHole_induce hG s) with
          htop' | ⟨u₁, u₂, hu12, hn12, hcl1, hcl2⟩
        · refine ⟨x₀, hx₀, lift_simplicial ⟨x₀, Finset.mem_union_left S hx₀⟩ hx₀ ?_⟩
          intro y hy z hz hyz
          rw [htop']
          exact hyz
        · by_cases h1 : u₁.val ∈ X
          · exact ⟨u₁.val, h1, lift_simplicial u₁ h1 hcl1⟩
          · have h1S : u₁.val ∈ S := (Finset.mem_union.mp u₁.property).resolve_left h1
            have h2 : u₂.val ∈ X := by
              by_contra h2
              have h2S : u₂.val ∈ S := (Finset.mem_union.mp u₂.property).resolve_left h2
              exact hn12 (hScl h1S h2S (fun e => hu12 (Subtype.ext e)))
            exact ⟨u₂.val, h2, lift_simplicial u₂ h2 hcl2⟩
      have hAS_lt : (A ∪ S).card < m := by
        rw [← hm]
        refine Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq => ?_)
        have hbmem : b ∈ A ∪ S := heq ▸ Finset.mem_univ b
        rcases Finset.mem_union.mp hbmem with h | h
        · exact (Finset.mem_filter.mp hbB).2.2 h
        · exact hbS h
      have hBS_lt : (B ∪ S).card < m := by
        rw [← hm]
        refine Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq => ?_)
        have hamem : a ∈ B ∪ S := heq ▸ Finset.mem_univ a
        rcases Finset.mem_union.mp hamem with h | h
        · exact (Finset.mem_filter.mp h).2.2 haA
        · exact haS h
      obtain ⟨u, huA, hucl⟩ := side_simplicial A ⟨a, haA⟩
        (fun v hv => (Finset.mem_filter.mp hv).2.choose)
        (fun u hu w hadj => by
          by_cases hwS : w ∈ S
          · exact Finset.mem_union_right _ hwS
          · by_cases hwA : w ∈ A
            · exact Finset.mem_union_left _ hwA
            · exact absurd hadj (hAB_nadj u hu w
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS, hwA⟩)))
        hAS_lt
      obtain ⟨v, hvB, hvcl⟩ := side_simplicial B ⟨b, hbB⟩
        (fun v hv => (Finset.mem_filter.mp hv).2.1)
        (fun u hu w hadj => by
          by_cases hwS : w ∈ S
          · exact Finset.mem_union_right _ hwS
          · by_cases hwA : w ∈ A
            · exact absurd hadj.symm (hAB_nadj w hwA u hu)
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS, hwA⟩))
        hBS_lt
      have huv : u ≠ v := fun heq => (Finset.mem_filter.mp hvB).2.2 (heq ▸ huA)
      exact ⟨u, v, huv, hAB_nadj u huA v hvB, hucl, hvcl⟩

/-- Proposition-valued later-neighbor clique condition on a list of vertices. -/
private def PerfectList {V : Type*} (G : SimpleGraph V) : List V → Prop
  | [] => True
  | v :: tail =>
      (∀ a ∈ tail, ∀ b ∈ tail, a ≠ b → G.Adj v a → G.Adj v b → G.Adj a b) ∧ PerfectList G tail

/-- Build a `SimpleGraph.IsChordal` witness from a duplicate-free list covering every vertex of `V`
whose suffixes satisfy the later-neighbor clique property. -/
private theorem isChordal_of_peoList {V : Type*} [Fintype V] {G : SimpleGraph V} (l : List V)
    (hnd : l.Nodup) (hmem : ∀ v : V, v ∈ l) (hpeo : PerfectList G l) :
    G.IsChordal := by
  classical
  have hlen : l.length = Fintype.card V := by
    have hfin : l.toFinset = Finset.univ := by
      ext v
      simp [hmem v]
    rw [← List.toFinset_card_of_nodup hnd, hfin, Finset.card_univ]
  let f : Fin l.length → V := fun i => l[i.val]
  have hinj : Function.Injective f := List.nodup_iff_injective_getElem.mp hnd
  have hsurj : Function.Surjective f := fun v => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hmem v)
    exact ⟨⟨i, hi⟩, rfl⟩
  let σ : Fin l.length ≃ V := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hstep : ∀ (xs : List V), PerfectList G xs →
      ∀ (i j k : ℕ) (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length),
        i < j → i < k → xs[j] ≠ xs[k] →
          G.Adj xs[i] xs[j] → G.Adj xs[i] xs[k] → G.Adj xs[j] xs[k] := by
    intro xs
    induction xs with
    | nil => intro _ i _ _ hi; simp at hi
    | cons v tail ih =>
      intro hall i j k hi hj hk hij hik hjk ha hb
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j =>
          cases k with
          | zero => omega
          | succ k =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hjk ha hb ⊢
            exact hall.1 _ (List.getElem_mem _) _ (List.getElem_mem _) hjk ha hb
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          cases k with
          | zero => omega
          | succ k =>
            simp only [List.getElem_cons_succ] at hjk ha hb ⊢
            exact ih hall.2 i j k (by simpa using hi) (by simpa using hj) (by simpa using hk)
              (by omega) (by omega) hjk ha hb
  refine SimpleGraph.isChordal_iff_exists_perfectEliminationOrder.mpr
    ⟨l.length, σ, SimpleGraph.isPerfectEliminationOrder_iff.mpr fun i j k hij hik hjk ha hb => ?_⟩
  exact hstep l hpeo i.val j.val k.val i.isLt j.isLt k.isLt hij hik
    (σ.injective.ne hjk) ha hb

/-- Every finite simple graph with no induced cycle of length at least `4` admits a full
perfect-elimination list. -/
private theorem exists_peoList_of_noLongHole :
    ∀ (m : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = m → NoLongHole G →
      ∃ l : List V, l.Nodup ∧ (∀ v : V, v ∈ l) ∧ PerfectList G l := by
  intro m
  induction m with
  | zero =>
    intro V _ G hm _
    have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hm
    exact ⟨[], List.nodup_nil, fun v => hemp.elim v, trivial⟩
  | succ m ih =>
    intro V _ G hm hG
    classical
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hsimp : ∃ x : V, G.IsClique (G.neighborSet x) := by
      rcases dirac_two_simplicial (m + 1) G hm hG with htop | ⟨u, -, -, -, hu, -⟩
      · refine ⟨Classical.arbitrary V, fun y _ z _ hyz => ?_⟩
        rw [htop]
        exact hyz
      · exact ⟨u, hu⟩
    obtain ⟨x, hx⟩ := hsimp
    let s : Set V := {y | y ≠ x}
    have hcard : Fintype.card ↥s = m := by
      have := Fintype.card_subtype_compl (fun y : V => y = x)
      simp only [Fintype.card_unique, hm, Nat.add_sub_cancel] at this
      exact this
    obtain ⟨l', hnd', hmem', hpeo'⟩ := ih (G.induce s) hcard (noLongHole_induce hG s)
    refine ⟨x :: l'.map Subtype.val, ?_, ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, hnd'.map Subtype.val_injective⟩
      intro hmx
      obtain ⟨y, -, hy⟩ := List.mem_map.mp hmx
      exact y.property hy
    · intro v
      by_cases hv : v = x
      · exact hv ▸ List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v, hv⟩, hmem' ⟨v, hv⟩, rfl⟩)
    · refine ⟨fun a _ b _ hab hxa hxb => hx hxa hxb hab, ?_⟩
      have lift : ∀ (ys : List ↥s),
          PerfectList (G.induce s) ys → PerfectList G (ys.map Subtype.val) := by
        intro ys
        induction ys with
        | nil => intro _; trivial
        | cons z zs ihz =>
          intro hys
          refine ⟨fun a ha b hb hab hza hzb => ?_, ihz hys.2⟩
          obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
          obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
          exact hys.1 a' ha' b' hb' (fun e => hab (congrArg Subtype.val e)) hza hzb
      exact lift l' hpeo'

/-- Equivalence between `NoLongHole` and `SimpleGraph.IsChordal` on a finite graph. -/
private theorem noLongHole_iff_isChordal {V : Type*} [Fintype V]
    (G : SimpleGraph V) : NoLongHole G ↔ G.IsChordal :=
  ⟨fun h => by
    obtain ⟨l, hnd, hmem, hpeo⟩ := exists_peoList_of_noLongHole (Fintype.card V) G rfl h
    exact isChordal_of_peoList l hnd hmem hpeo,
   noLongHole_of_isChordal⟩

/-! ### The check on decoded instances -/

/-- A certificate lists active vertices in a perfect elimination order, each paired with a bit
indicating whether it belongs to the dominating set. -/
private abbrev Certificate := List (ℕ × Bool)

/-- Check `Q` on every head and its strict suffix in a list. -/
private def allTails {α : Type} (Q : α → List α → Bool) : List α → Bool
  | [] => true
  | a :: as => Q a as && allTails Q as

private theorem allTails_iff_pairwise {α : Type} (R : α → α → Bool) (as : List α) :
    allTails (fun a tail => tail.all (R a)) as = true ↔ as.Pairwise fun a b => R a b = true := by
  induction as with
  | nil => simp [allTails]
  | cons a as ih =>
    simp [allTails, ih, List.pairwise_cons]

/-- Symmetric adjacency test on an edge list `es` for natural-number vertices. -/
private def adjList (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  !decide (u = v) && es.any fun e =>
    (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

private theorem adjList_iff_adj {n : ℕ} {es : List (ℕ × ℕ)} (u v : Fin n) :
    adjList es u.val v.val = true ↔ (Cslib.Complexity.Karp.edgeGraph n es).Adj u v := by
  simp only [adjList, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Fin.ext_iff, ne_eq]
  constructor
  · rintro ⟨hne, ⟨a, b⟩, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hne, Or.inl he⟩
    · exact ⟨hne, Or.inr he⟩
  · rintro ⟨hne, he | he⟩
    · exact ⟨hne, (u.val, v.val), he, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, (v.val, u.val), he, Or.inr ⟨rfl, rfl⟩⟩

/-- Edge check: endpoints below `n`, non-loop, reverse not in `es`, and both endpoints in `cert`. -/
private def edgeOk (n : ℕ) (es : List (ℕ × ℕ)) (cert : Certificate) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
    !(es.any fun e' => decide (e'.1 = e.2) && decide (e'.2 = e.1)) &&
    (cert.any fun p => decide (p.1 = e.1)) && (cert.any fun p => decide (p.1 = e.2))

/-- Perfect elimination check for a vertex `p` and its suffix `tail` in `cert`. -/
private def peoStep (es : List (ℕ × ℕ)) (p : ℕ × Bool) (tail : Certificate) : Bool :=
  tail.all fun q => tail.all fun r =>
    decide (q.1 = r.1) || !adjList es p.1 q.1 || !adjList es p.1 r.1 || adjList es q.1 r.1

/-- The certificate check on a decoded instance `i = (n, es, K)` and certificate `cert`. -/
private def check (i : DominatingSet.DominatingSetInstance) (cert : Certificate) : Bool :=
  let n := i.1
  let es := i.2.1
  let K := i.2.2
  decide (0 < K) && !decide (n < K) &&
    allTails (fun e tail => tail.all fun e' => !(decide (e.1 = e'.1) && decide (e.2 = e'.2))) es &&
    es.all (edgeOk n es cert) &&
    cert.all (fun p => decide (p.1 < n)) &&
    allTails (fun p tail => tail.all fun q => !decide (p.1 = q.1)) cert &&
    allTails (peoStep es) cert &&
    cert.all (fun p => p.2 || cert.any fun q => q.2 && adjList es q.1 p.1) &&
    decide ((cert.filter fun p => !p.2).length + K = n)

/-- **Soundness.** A passing certificate proves well-formedness (including chordality) and
feasibility. -/
private theorem check_sound {i : DominatingSet.DominatingSetInstance} {cert : Certificate}
    (h : check i cert = true) :
    WellFormed i ∧ DominatingSet.DominatingSetFeasible i := by
  classical
  obtain ⟨n, es, K⟩ := i
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hKpos, hKn⟩, hesNd⟩, hesOk⟩, hcertLt⟩, hcertNd⟩, hcertPeo⟩, hcertDom⟩, hcard⟩ := h
  have hesNodup : es.Nodup := by
    rw [List.Nodup]
    have hp := (allTails_iff_pairwise _ es).mp hesNd
    refine hp.imp fun {a b} hab => ?_
    intro heq
    subst heq
    simp at hab
  have hdsWF : DominatingSet.WellFormed (n, es, K) := by
    refine ⟨hesNodup, fun e he => ?_⟩
    have h1 := hesOk e he
    simp only [edgeOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, List.any_eq_false] at h1
    refine ⟨h1.1.1.1.1.1, h1.1.1.1.1.2, h1.1.1.1.2, fun hrev => ?_⟩
    have := h1.1.1.2 (e.2, e.1) hrev
    simp at this
  -- Build the active vertex list `act : List (Fin n)` from `cert`.
  let act : List (Fin n) := cert.attach.map fun ⟨p, hp⟩ => ⟨p.1, hcertLt p hp⟩
  have hcertFstNd : (cert.map Prod.fst).Nodup := by
    rw [List.Nodup]
    have hp := (allTails_iff_pairwise _ cert).mp hcertNd
    rw [List.pairwise_map]
    refine hp.imp fun {a b} hab => ?_
    simpa [ne_eq] using hab
  have hactNd : act.Nodup := by
    have hmap : act.map Fin.val = cert.map Prod.fst := by
      apply List.ext_getElem <;> simp [act]
    exact List.Nodup.of_map Fin.val (hmap ▸ hcertFstNd)
  -- Every vertex outside `act` is isolated in `G`.
  let G := DominatingSet.Graph (n, es, K)
  have hisol : ∀ v : Fin n, v ∉ act → ∀ w : Fin n, ¬ G.Adj v w := by
    intro v hv w hadj
    have h1 : (v.val, w.val) ∈ es ∨ (w.val, v.val) ∈ es := hadj.2
    rcases h1 with he | he
    · have hok := hesOk (v.val, w.val) he
      simp only [edgeOk, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hok
      obtain ⟨p, hp, hp1⟩ := hok.1.2
      exact hv (List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, Fin.ext hp1⟩)
    · have hok := hesOk (w.val, v.val) he
      simp only [edgeOk, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hok
      obtain ⟨p, hp, hp2⟩ := hok.2
      exact hv (List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, Fin.ext hp2⟩)
  -- Prepend isolated vertices to `act` to obtain a full PEO of `G`.
  let rest : List (Fin n) := (Finset.univ.filter fun v : Fin n => v ∉ act).toList
  have hrest_mem : ∀ v : Fin n, v ∈ rest ↔ v ∉ act := by
    intro v; simp [rest]
  let full : List (Fin n) := rest ++ act
  have hfullNd : full.Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, hactNd, fun a ha b hb heq => ?_⟩
    subst heq
    exact (hrest_mem a).mp ha hb
  have hfullMem : ∀ v : Fin n, v ∈ full := by
    intro v
    by_cases hv : v ∈ act
    · exact List.mem_append_right _ hv
    · exact List.mem_append_left _ ((hrest_mem v).mpr hv)
  have hact_peo : PerfectList G act := by
    have gen : ∀ (xs : Certificate) (hxs : ∀ p ∈ xs, p.1 < n),
        allTails (peoStep es) xs = true →
        PerfectList G (xs.attach.map fun ⟨p, hp⟩ => ⟨p.1, hxs p hp⟩) := by
      intro xs
      induction xs with
      | nil => intro _ _; trivial
      | cons p tail ih =>
        intro hxs hall
        simp only [allTails, Bool.and_eq_true] at hall
        have hcons : ((p :: tail).attach.map fun ⟨q, hq⟩ => (⟨q.1, hxs q hq⟩ : Fin n)) =
            ⟨p.1, hxs p (List.mem_cons_self ..)⟩ ::
              (tail.attach.map fun ⟨q, hq⟩ => ⟨q.1, hxs q (List.mem_cons_of_mem _ hq)⟩) := by
          simp [List.attach_cons, List.map_map, Function.comp_def]
        rw [hcons, PerfectList]
        refine ⟨?_, ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) hall.2⟩
        intro a ha b hb hab hpa hpb
        obtain ⟨⟨q, hq⟩, -, rfl⟩ := List.mem_map.mp ha
        obtain ⟨⟨r, hr⟩, -, rfl⟩ := List.mem_map.mp hb
        have hstep := hall.1
        simp only [peoStep, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hstep
        have hqr := hstep q hq r hr
        have hne_qr : q.1 ≠ r.1 := fun e => hab (Fin.ext e)
        have ha1 : adjList es p.1 q.1 = true := (adjList_iff_adj ⟨p.1, _⟩ ⟨q.1, _⟩).mpr hpa
        have ha2 : adjList es p.1 r.1 = true := (adjList_iff_adj ⟨p.1, _⟩ ⟨r.1, _⟩).mpr hpb
        rcases hqr with ((h1 | h2) | h3) | h4
        · exact absurd h1 hne_qr
        · rw [ha1] at h2; cases h2
        · rw [ha2] at h3; cases h3
        · exact (adjList_iff_adj ⟨q.1, _⟩ ⟨r.1, _⟩).mp h4
    exact gen cert hcertLt hcertPeo
  have hfull_peo : PerfectList G full := by
    have prep : ∀ (rs : List (Fin n)), (∀ v ∈ rs, v ∉ act) → PerfectList G (rs ++ act) := by
      intro rs
      induction rs with
      | nil => intro _; exact hact_peo
      | cons r rs ih =>
        intro hrs
        simp only [List.cons_append, PerfectList]
        refine ⟨fun a _ b _ _ hra _ => absurd hra (hisol r (hrs r (List.mem_cons_self ..)) a),
          ih fun v hv => hrs v (List.mem_cons_of_mem _ hv)⟩
    exact prep rest fun v hv => (hrest_mem v).mp hv
  have hchordal : NoLongHole G :=
    (noLongHole_iff_isChordal G).mpr (isChordal_of_peoList full hfullNd hfullMem hfull_peo)
  -- Dominating set `S = Uᶜ`, where `U` is the set of vertices marked `false` in `cert`.
  let U : Finset (Fin n) := Finset.univ.filter fun v => (v.val, false) ∈ cert
  let unm := cert.filter fun p => !p.2
  have hunm_eq : U.card = unm.length := by
    let unmFin : List (Fin n) := unm.attach.map fun ⟨p, hp⟩ =>
      ⟨p.1, hcertLt p (List.mem_of_mem_filter hp)⟩
    have hnd_u : unmFin.Nodup := by
      have hsub : (unm.map Prod.fst).Sublist (cert.map Prod.fst) :=
        (List.filter_sublist).map Prod.fst
      have hnd1 : (unm.map Prod.fst).Nodup := hcertFstNd.sublist hsub
      have hmap : unmFin.map Fin.val = unm.map Prod.fst := by
        apply List.ext_getElem <;> simp [unmFin]
      exact List.Nodup.of_map Fin.val (hmap ▸ hnd1)
    have htoFin : unmFin.toFinset = U := by
      ext v
      simp only [List.mem_toFinset, U, Finset.mem_filter, Finset.mem_univ, true_and, unmFin,
        List.mem_map, List.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨⟨a, b⟩, hab, heq⟩
        have hv : a = v.val := congrArg Fin.val heq
        have ⟨hmem, hb⟩ := List.mem_filter.mp hab
        have hbf : b = false := by simpa using hb
        subst hv hbf
        exact hmem
      · intro hv
        exact ⟨(v.val, false), List.mem_filter.mpr ⟨hv, by simp⟩, rfl⟩
    rw [← htoFin, List.toFinset_card_of_nodup hnd_u]
    simp [unmFin]
  let S : Finset (Fin n) := Uᶜ
  have hScard : S.card ≤ K := by
    have h1 : S.card + U.card = n := by
      simp [S, Fintype.card_fin]
    have hcard' : unm.length + K = n := hcard
    omega
  have hSdom : ∀ v : Fin n, v ∈ S ∨ ∃ u ∈ S, G.Adj u v := by
    intro v
    by_cases hv : v ∈ S
    · exact Or.inl hv
    · right
      have hvU : v ∈ U := by simpa [S] using hv
      have hvf : (v.val, false) ∈ cert := (Finset.mem_filter.mp hvU).2
      have hdom := hcertDom (v.val, false) hvf
      simp only [Bool.false_or, List.any_eq_true, Bool.and_eq_true] at hdom
      obtain ⟨q, hqcert, hq2, hadj⟩ := hdom
      let u : Fin n := ⟨q.1, hcertLt q hqcert⟩
      have huS : u ∈ S := by
        simp only [S, Finset.mem_compl, U, Finset.mem_filter, Finset.mem_univ, true_and]
        intro huf
        have hq_eq : q = (q.1, true) := Prod.ext rfl hq2
        rw [hq_eq] at hqcert
        -- Both `(q.1, true)` and `(q.1, false)` appear in `cert`, contradicting `hcertFstNd`.
        obtain ⟨i, hi, heqi⟩ := List.getElem_of_mem hqcert
        obtain ⟨j, hj, heqj⟩ := List.getElem_of_mem huf
        have hij : i ≠ j := fun h => by subst h; rw [heqi] at heqj; cases heqj
        have hf := (List.nodup_iff_injective_getElem.mp hcertFstNd)
          (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩)
          (by simp only [List.getElem_map, heqi, heqj, u])
        exact hij (Fin.val_eq_of_eq hf)
      exact ⟨u, huS, (adjList_iff_adj u v).mp hadj⟩
  exact ⟨⟨hdsWF, hchordal, hKpos, hKn⟩, S, hScard, hSdom⟩

/-- **Completeness.** A well-formed feasible instance admits a short passing certificate. -/
private theorem exists_certificate {i : DominatingSet.DominatingSetInstance}
    (hw : WellFormed i) (hf : DominatingSet.DominatingSetFeasible i) :
    ∃ cert : Certificate, cert.length ≤ 2 * i.2.1.length ∧
      (∀ p ∈ cert, p.1 < i.1) ∧ check i cert = true := by
  classical
  obtain ⟨n, es, K⟩ := i
  obtain ⟨⟨hesNd, hesProp⟩, hchord, hKpos, hKn⟩ := hw
  obtain ⟨S₀, hS₀card, hS₀dom⟩ := hf
  dsimp only at hKpos hKn hS₀card hS₀dom
  -- Extend `S₀` to a dominating set `S` of exact cardinality `K`.
  have hcomp_le : K - S₀.card ≤ S₀ᶜ.card := by
    have := Finset.card_compl_add_card S₀
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcomp_le
  let S : Finset (Fin n) := S₀ ∪ T
  have hS_sup : S₀ ⊆ S := Finset.subset_union_left
  have hS_disj : Disjoint S₀ T :=
    Finset.disjoint_left.mpr fun x hxS hxT => Finset.mem_compl.mp (hTsub hxT) hxS
  have hScard : S.card = K := by
    rw [Finset.card_union_of_disjoint hS_disj, hTcard]
    omega
  have hSdom : ∀ v : Fin n, v ∈ S ∨ ∃ u ∈ S, (DominatingSet.Graph (n, es, K)).Adj u v := by
    intro v
    rcases hS₀dom v with hv | ⟨u, hu, hadj⟩
    · exact Or.inl (hS_sup hv)
    · exact Or.inr ⟨u, hS_sup hu, hadj⟩
  -- Active vertices: all endpoints of edges in `es`.
  let G := DominatingSet.Graph (n, es, K)
  let A : Finset (Fin n) := Finset.univ.filter fun v => ∃ e ∈ es, e.1 = v.val ∨ e.2 = v.val
  have hAcard : A.card ≤ 2 * es.length := by
    let raw : List ℕ := es.flatMap fun e => [e.1, e.2]
    have hraw_len : raw.length = 2 * es.length := by
      induction es with
      | nil => simp [raw]
      | cons e es ih => simp [raw, List.flatMap_cons] at ih ⊢; omega
    have hsub : A.image Fin.val ⊆ raw.toFinset := by
      intro x hx
      obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨e, he, hve⟩ := (Finset.mem_filter.mp hvA).2
      simp only [List.mem_toFinset, raw, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false]
      exact ⟨e, he, hve.imp Eq.symm Eq.symm⟩
    calc A.card = (A.image Fin.val).card :=
          (Finset.card_image_of_injective A Fin.val_injective).symm
      _ ≤ raw.toFinset.card := Finset.card_le_card hsub
      _ ≤ raw.length := List.toFinset_card_le raw
      _ = 2 * es.length := hraw_len
  -- Obtain a PEO of `G.induce A`.
  have hAchord : (G.induce (A : Set (Fin n))).IsChordal :=
    (noLongHole_iff_isChordal _).mp (noLongHole_induce hchord _)
  obtain ⟨m, e, he⟩ := SimpleGraph.isChordal_iff_exists_perfectEliminationOrder.mp hAchord
  have hm : m = A.card := by
    simpa [Fintype.card_fin] using Fintype.card_congr e
  let cert : Certificate := (List.finRange m).map fun j => ((e j).val.val, decide ((e j).val ∈ S))
  refine ⟨cert, by simp [cert, hm, hAcard], ?_, ?_⟩
  · intro p hp
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
    exact (e j).val.isLt
  · simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, not_lt, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hKpos, hKn⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [allTails_iff_pairwise]
      refine hesNd.imp fun {a b} hab => ?_
      rcases eq_or_ne a.1 b.1 with h1 | h1
      · rcases eq_or_ne a.2 b.2 with h2 | h2
        · exact absurd (Prod.ext h1 h2) hab
        · simp [h1, h2]
      · simp [h1]
    · intro ed hed
      obtain ⟨h1, h2, hne, hrev⟩ := hesProp ed hed
      simp only [edgeOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, List.any_eq_false, List.any_eq_true]
      have hm1 : (⟨ed.1, h1⟩ : Fin n) ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ed, hed, Or.inl rfl⟩
      have hm2 : (⟨ed.2, h2⟩ : Fin n) ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ed, hed, Or.inr rfl⟩
      let j1 := e.symm ⟨⟨ed.1, h1⟩, hm1⟩
      let j2 := e.symm ⟨⟨ed.2, h2⟩, hm2⟩
      have hj1 : (e j1).val.val = ed.1 := by
        change (e (e.symm ⟨⟨ed.1, h1⟩, hm1⟩)).val.val = ed.1
        rw [Equiv.apply_symm_apply]
      have hj2 : (e j2).val.val = ed.2 := by
        change (e (e.symm ⟨⟨ed.2, h2⟩, hm2⟩)).val.val = ed.2
        rw [Equiv.apply_symm_apply]
      refine ⟨⟨⟨⟨⟨h1, h2⟩, hne⟩, fun e' he' => ?_⟩,
        ⟨((e j1).val.val, decide ((e j1).val ∈ S)),
          List.mem_map.mpr ⟨j1, List.mem_finRange _, rfl⟩, hj1⟩⟩,
        ⟨((e j2).val.val, decide ((e j2).val ∈ S)),
          List.mem_map.mpr ⟨j2, List.mem_finRange _, rfl⟩, hj2⟩⟩
      by_contra hc
      have heq : e' = (ed.2, ed.1) := Prod.ext hc.1 hc.2
      exact hrev (heq ▸ he')
    · intro p hp
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
      exact (e j).val.isLt
    · rw [allTails_iff_pairwise]
      rw [show cert = (List.finRange m).map _ from rfl, List.pairwise_map]
      refine (List.nodup_finRange m).imp fun {a b} hab => ?_
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro heq
      exact hab (e.injective (Subtype.ext (Fin.ext heq)))
    · -- PEO check on `cert` follows from `he`.
      have hpeo_gen : ∀ (js : List (Fin m)), js.Pairwise (· < ·) →
          allTails (peoStep es)
            (js.map fun j => ((e j).val.val, decide ((e j).val ∈ S))) = true := by
        intro js
        induction js with
        | nil => intro _; rfl
        | cons j tail ih =>
          intro hpw
          obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
          simp only [List.map_cons, allTails, Bool.and_eq_true]
          refine ⟨?_, ih htail⟩
          simp only [peoStep, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
          intro a ha b hb
          by_cases hab : a = b
          · subst hab; exact Or.inl (Or.inl (Or.inl rfl))
          · by_cases hja : adjList es (e j).val.val (e a).val.val = false
            · exact Or.inl (Or.inl (Or.inr hja))
            · by_cases hjb : adjList es (e j).val.val (e b).val.val = false
              · exact Or.inl (Or.inr hjb)
              · right
                have ha' : (G.induce (A : Set (Fin n))).Adj (e j) (e a) :=
                  (adjList_iff_adj (e j).val (e a).val).mp (Bool.eq_true_of_not_eq_false hja)
                have hb' : (G.induce (A : Set (Fin n))).Adj (e j) (e b) :=
                  (adjList_iff_adj (e j).val (e b).val).mp (Bool.eq_true_of_not_eq_false hjb)
                have hab' := (SimpleGraph.isPerfectEliminationOrder_iff.mp he)
                  (hhead a ha) (hhead b hb) hab ha' hb'
                exact (adjList_iff_adj (e a).val (e b).val).mpr hab'
      exact hpeo_gen (List.finRange m) (List.pairwise_lt_finRange m)
    · -- Domination on `cert`.
      intro p hp
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
      by_cases hjS : (e j).val ∈ S
      · exact Or.inl hjS
      · right
        obtain ⟨u, huS, hadj⟩ := (hSdom (e j).val).resolve_left hjS
        have huA : u ∈ A := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hadj.2 with h1 | h2
          · exact ⟨(u.val, (e j).val.val), h1, Or.inl rfl⟩
          · exact ⟨((e j).val.val, u.val), h2, Or.inr rfl⟩
        let k := e.symm ⟨u, huA⟩
        refine ⟨((e k).val.val, decide ((e k).val ∈ S)),
          List.mem_map.mpr ⟨k, List.mem_finRange _, rfl⟩,
          by simpa [k] using huS, ?_⟩
        have hadj' : (Cslib.Complexity.Karp.edgeGraph n es).Adj (e k).val (e j).val := by
          simpa [k, DominatingSet.Graph] using hadj
        exact (adjList_iff_adj (e k).val (e j).val).mpr hadj'
    · -- Cardinality: `(cert.filter (!·.2)).length + K = n`.
      have hSc_sub_A : Sᶜ ⊆ A := by
        intro v hv
        have hvS : v ∉ S := Finset.mem_compl.mp hv
        obtain ⟨u, -, hadj⟩ := (hSdom v).resolve_left hvS
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hadj.2 with h1 | h2
        · exact ⟨(u.val, v.val), h1, Or.inr rfl⟩
        · exact ⟨(v.val, u.val), h2, Or.inl rfl⟩
      have hfilt_len : (cert.filter fun p => !p.2).length = Sᶜ.card := by
        have h1 : (cert.filter fun p => !p.2).length =
            ((List.finRange m).filter fun j => !decide ((e j).val ∈ S)).length := by
          simp [cert, List.filter_map, Function.comp_def]
        rw [h1]
        have hnd : ((List.finRange m).filter fun j => !decide ((e j).val ∈ S)).Nodup :=
          (List.nodup_finRange m).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun j _ => (e j).val) ?_ ?_ ?_
        · intro j hj
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            Bool.not_eq_true', decide_eq_false_iff_not] at hj
          exact Finset.mem_compl.mpr hj
        · intro j₁ _ j₂ _ heq
          exact e.injective (Subtype.ext heq)
        · intro v hv
          refine ⟨e.symm ⟨v, hSc_sub_A hv⟩, ?_, by simp⟩
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            Bool.not_eq_true', decide_eq_false_iff_not]
          simpa using Finset.mem_compl.mp hv
      have hcomp := Finset.card_compl_add_card S
      simp only [Fintype.card_fin] at hcomp
      omega

/-! ### Polynomial-time verification on decoded values -/

private theorem allTails_eq_zipIdx {α : Type} (Q : α → List α → Bool) (l : List α) :
    allTails Q l = l.zipIdx.all fun p => Q p.1 (l.drop (p.2 + 1)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [allTails, ih, List.zipIdx_cons', List.all_cons, List.all_map]
    rfl

private theorem polyCheck :
    PolyRaw (fun z : DominatingSet.DominatingSetInstance × Certificate => check z.1 z.2) := by
  simp only [check, allTails_eq_zipIdx, peoStep, adjList]
  delta edgeOk
  fun_prop

/-- **DOMINATING SET for chordal graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem dominatingSetChordalGraphs_mem_NP :
    dominatingSetChordalGraphsDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ DominatingSet.DominatingSetFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_bool))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_bool))
    ?_ polyCheck (fun _ _ h => check_sound h)
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := DominatingSet.DominatingSetInstance) x <;>
      simp [dominatingSetChordalGraphsDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨cert, hlen, hlt, hok⟩ := exists_certificate hw hf
    refine ⟨cert, hok, ?_⟩
    have hcount : cert.length ≤ (bitEncode i).length := by
      have := PolyRaw.length_le_encode_list i.2.1
      simp only [PolyRaw.length_encode_prod]
      omega
    have hentry : ∀ p ∈ cert, (bitEncode p).length ≤ (bitEncode i).length := by
      intro p hp
      have := PolyRaw.length_encode_nat_mono (hlt p hp).le
      simp only [PolyRaw.length_encode_prod, PolyRaw.encode_bool, List.length_cons, List.length_nil]
      omega
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_one]
    exact (PolyRaw.length_encode_list_le cert _ hentry).trans (Nat.mul_le_mul_right _ hcount)

end MetaMathlibExt.Complexity.NPComplete.DominatingSetChordalGraphs
