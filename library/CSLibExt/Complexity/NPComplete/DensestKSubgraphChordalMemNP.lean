/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DensestKSubgraphChordalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Certificate
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Verifier.Canonical
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.PerfectElimination
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.Linarith

/-!
# K-CLUSTER (DENSEST k-SUBGRAPH) on chordal graphs belongs to NP

An instance `(n, E, k, J)` is a yes-instance of K-CLUSTER on chordal graphs exactly when it is a
yes-instance of DENSEST k-SUBGRAPH, `0 < k`, `0 < J`, and its graph on `Fin n` has no induced
cycle of length at least `4`.

Because `n` is encoded in binary, isolated vertices cannot be listed in polynomial time. No
isolated vertex can lie on an induced cycle of length at least `4`, so chordality of the full
graph is equivalent to chordality of the subgraph induced by the endpoints of `E` (at most `2 |E|`
vertices). By the characterization of chordal graphs via perfect elimination orderings, that
induced subgraph has no induced cycle of length at least `4` if and only if its vertices admit a
perfect elimination ordering.

The certificate packs the marked-edge mask `w₁` for the DENSEST k-SUBGRAPH verifier
(`Cslib.Complexity.DensestKSubgraph.Internal.densestCheck`) together with a list `R` of
`(vertex, rank)` pairs giving an injective ranking of the endpoints of `E` in which every
vertex's higher-ranked neighbors are pairwise adjacent. The verifier runs `densestCheck` on the
instance and the decoded mask, tests `0 < k` and `0 < J`, and checks the ranking by bounded
quantification over the decoded lists.

## References

* [J. R. S. Blair and B. W. Peyton, *An Introduction to Chordal Graphs and Clique Trees*
  (§2.1 Definition 1, p. 2; §2.2 Theorem 2.1, pp. 3–4; §2.3 Lemma 1 and Theorem 2.2,
  p. 5)][blair1992chordal], crediting G. A. Dirac (1961) (not read; unverified) and D. R.
  Fulkerson and O. A. Gross (1965) (not read; unverified).
* D. G. Corneil and Y. Perl, "Clustering and domination in perfect graphs", Discrete Applied
  Mathematics 9(1) (1984), 27-39, doi:10.1016/0166-218X(84)90088-X (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DensestKSubgraphChordal

open SimpleGraph MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits)
open MetaMathlibExt.Complexity.NPComplete.DensestKSubgraph (DensestKSubgraphInstance)
open MetaMathlibExt.Complexity.NPComplete.DecodedInputTests
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.DensestKSubgraph.Internal
  (endpoints densestCheck densestKSubgraphDec_iff_marks)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Chordal graphs and perfect elimination orderings -/

/-- A graph has no induced cycle of length at least `4`. -/
private def NoInducedLongCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ m, 4 ≤ m → ¬ (cycleGraph m).IsIndContained G

private theorem noInducedLongCycle_induce {V : Type*} {G : SimpleGraph V}
    (hG : NoInducedLongCycle G) (s : Set V) : NoInducedLongCycle (G.induce s) :=
  fun m hm h => hG m hm (h.trans (Embedding.induce s).isIndContained)

/-- A finite set `S` separates `a` from `b` in `G` when `a, b ∉ S` and every `a`–`b` walk meets
`S`. -/
private def Separates {V : Type*} (G : SimpleGraph V) (a b : V) (S : Finset V) : Prop :=
  a ∉ S ∧ b ∉ S ∧ ∀ p : G.Walk a b, ∃ v ∈ p.support, v ∈ S

/-- Nonadjacent distinct vertices admit a separator (all remaining vertices). -/
private theorem exists_separates {V : Type*} [Finite V] {G : SimpleGraph V}
    {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b) : ∃ S : Finset V, Separates G a b S := by
  classical
  let := Fintype.ofFinite V
  refine ⟨(Finset.univ.erase a).erase b, by simp, by simp, fun p => ?_⟩
  cases p with
  | nil => exact absurd rfl hab
  | @cons _ w _ h₁ q =>
    cases q with
    | nil => exact absurd h₁ hnadj
    | cons _ _ =>
      refine ⟨w, by simp, ?_⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => hnadj (h ▸ h₁), h₁.ne.symm⟩

/-- In a minimal `a`–`b` separator `S`, every `s ∈ S` has a neighbor reachable from `a` without
meeting `S`. -/
private theorem exists_neighbor_avoiding {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {S : Finset V} (hS : Separates G a b S)
    (hmin : ∀ s ∈ S, ¬ Separates G a b (S.erase s)) {s : V} (hs : s ∈ S) :
    ∃ u : V, G.Adj s u ∧ u ∉ S ∧ ∃ p : G.Walk a u, ∀ v ∈ p.support, v ∉ S := by
  have haS : a ∉ S.erase s := fun h => hS.1 (Finset.mem_of_mem_erase h)
  have hbS : b ∉ S.erase s := fun h => hS.2.1 (Finset.mem_of_mem_erase h)
  have hnot := hmin s hs
  simp only [Separates, haS, hbS, not_false_eq_true, true_and, not_forall, not_exists, not_and]
    at hnot
  obtain ⟨p, hp⟩ := hnot
  have hsp : s ∈ p.support := by
    obtain ⟨v, hvp, hvS⟩ := hS.2.2 p
    by_cases hvs : v = s
    · exact hvs ▸ hvp
    · exact absurd (Finset.mem_erase.mpr ⟨hvs, hvS⟩) (hp v hvp)
  let q := p.takeUntil s hsp
  have hne : a ≠ s := fun h => hS.1 (h ▸ hs)
  have hqnil : ¬ q.Nil := fun h => hne (Walk.Nil.eq h)
  have hpen_adj : G.Adj q.penultimate s := q.adj_penultimate hqnil
  refine ⟨q.penultimate, hpen_adj.symm, ?_, q.dropLast, ?_⟩
  · have hmem : q.penultimate ∈ q.dropLast.support := Walk.end_mem_support _
    have hsub : q.dropLast.support ⊆ p.support := fun v hv =>
      p.support_takeUntil_subset_support hsp
        (by rw [Walk.dropLast, Walk.support_take] at hv; exact List.mem_of_mem_take hv)
    intro hpenS
    by_cases hps : q.penultimate = s
    · exact hpen_adj.ne hps
    · exact hp _ (hsub hmem) (Finset.mem_erase.mpr ⟨hps, hpenS⟩)
  · intro v hv hvS
    have hsub_q : q.dropLast.support ⊆ q.support := by
      intro w hw
      rw [Walk.dropLast, Walk.support_take] at hw
      exact List.mem_of_mem_take hw
    have hv_p : v ∈ p.support := p.support_takeUntil_subset_support hsp (hsub_q hv)
    by_cases hvs : v = s
    · subst hvs
      rw [Walk.dropLast, Walk.support_take] at hv
      have hlen : 0 < q.length :=
        Nat.pos_of_ne_zero (fun h => hqnil (Walk.length_eq_zero_iff.mp h))
      obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hv
      rw [List.length_take] at hk
      have hkq : k < q.length := by
        have := q.length_support
        omega
      rw [List.getElem_take, ← Walk.getVert_eq_support_getElem q hkq.le] at hkv
      rw [p.getVert_takeUntil hsp hkq.le] at hkv
      exact (p.getVert_lt_length_takeUntil_ne hsp hkq) hkv
    · exact hp v hv_p (Finset.mem_erase.mpr ⟨hvs, hvS⟩)

/-- A shortest walk between nonadjacent `x` and `y` whose internal vertices lie in `A` is a
chordless path of length at least `2`. -/
private theorem exists_chordless_walk {V : Type*} {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) (A : Set V)
    (hex : ∃ p : G.Walk x y, ∀ v ∈ p.support, v = x ∨ v = y ∨ v ∈ A) :
    ∃ p : G.Walk x y, 2 ≤ p.length ∧ p.IsPath ∧
      (∀ i, 0 < i → i < p.length → p.getVert i ∈ A) ∧
      (∀ i j, i < j → j ≤ p.length → (G.Adj (p.getVert i) (p.getVert j) ↔ j = i + 1)) := by
  classical
  have hlen_ex : ∃ n, ∃ p : G.Walk x y, p.length = n ∧
      ∀ v ∈ p.support, v = x ∨ v = y ∨ v ∈ A :=
    let ⟨p, hp⟩ := hex; ⟨p.length, p, rfl, hp⟩
  let m := Nat.find hlen_ex
  obtain ⟨p₀, hp₀_len, hp₀_sup⟩ := Nat.find_spec hlen_ex
  have hmin : ∀ q : G.Walk x y, (∀ v ∈ q.support, v = x ∨ v = y ∨ v ∈ A) → m ≤ q.length :=
    fun q hq => Nat.find_min' hlen_ex ⟨q, rfl, hq⟩
  let p : G.Walk x y := p₀.toPath
  have hp_path : p.IsPath := p₀.toPath.property
  have hp_sup : ∀ v ∈ p.support, v = x ∨ v = y ∨ v ∈ A :=
    fun v hv => hp₀_sup v (Walk.support_toPath_subset_support p₀ hv)
  have hp_le : p.length ≤ p₀.length := by
    have hsub := Walk.darts_toPath_subset_darts p₀
    have hnd : p.darts.Nodup := hp_path.isTrail.edges_nodup.of_map _
    have hcard := List.Nodup.length_le_of_subset hnd hsub
    simpa [Walk.length_darts] using hcard
  have hp_len : p.length = m := le_antisymm (hp_le.trans hp₀_len.le) (hmin p hp_sup)
  have hp_ge2 : 2 ≤ p.length := by
    by_contra hlt
    push Not at hlt
    cases hpl : p.length with
    | zero => exact hxy (Walk.Nil.eq (Walk.length_eq_zero_iff.mp hpl))
    | succ k =>
      have hk : k = 0 := by omega
      subst hk
      have h1 : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
      rw [Walk.getVert_zero, show (1 : ℕ) = p.length from hpl.symm, Walk.getVert_length] at h1
      exact hnadj h1
  refine ⟨p, hp_ge2, hp_path, ?_, ?_⟩
  · intro i hi0 hil
    have hmem := hp_sup (p.getVert i) (p.getVert_mem_support i)
    rcases hmem with hx | hy | hA
    · have h0 : p.getVert i = p.getVert 0 := by simpa using hx
      have := hp_path.getVert_injOn (show i ∈ {k | k ≤ p.length} from hil.le)
        (show 0 ∈ {k | k ≤ p.length} from Nat.zero_le _) h0
      omega
    · have hl : p.getVert i = p.getVert p.length := by simpa using hy
      have := hp_path.getVert_injOn (show i ∈ {k | k ≤ p.length} from hil.le)
        (by simp : p.length ∈ {k | k ≤ p.length}) hl
      omega
    · exact hA
  · intro i j hij hjl
    constructor
    · intro hadj
      by_contra hne
      have hlt : i + 1 < j := by omega
      let q : G.Walk x y := (p.take i).append (Walk.cons hadj (p.drop j))
      have hq_sup : ∀ v ∈ q.support, v = x ∨ v = y ∨ v ∈ A := by
        intro v hv
        apply hp_sup v
        rw [Walk.mem_support_append_iff] at hv
        rcases hv with hv | hv
        · rw [Walk.support_take] at hv
          exact List.mem_of_mem_take hv
        · simp only [Walk.support_cons, List.mem_cons] at hv
          rcases hv with rfl | hv
          · exact p.getVert_mem_support i
          · rw [Walk.drop_support_eq_support_drop_min] at hv
            exact List.mem_of_mem_drop hv
      have hq_len : q.length = i + 1 + (p.length - j) := by
        simp only [q, Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length]
        rw [Nat.min_eq_left (by omega : i ≤ p.length)]
        omega
      have hle := hmin q hq_sup
      omega
    · rintro rfl
      exact p.adj_getVert_succ (by omega)

/-- **Dirac's minimal-separator theorem.** In a finite graph with no induced cycle of length at
least `4`, every minimal `a`–`b` separator is a clique (Blair and Peyton 1992, Theorem 2.1,
pp. 3–4). -/
private theorem minimal_separator_isClique {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : NoInducedLongCycle G) {a b : V} {S : Finset V} (hS : Separates G a b S)
    (hmin : ∀ s ∈ S, ¬ Separates G a b (S.erase s)) : G.IsClique (S : Set V) := by
  let comp (c : V) : Set V := {v | v ∉ S ∧ ∃ p : G.Walk c v, ∀ u ∈ p.support, u ∉ S}
  let A : Set V := comp a
  let B : Set V := comp b
  have hAB_disj : ∀ v, v ∈ A → v ∈ B → False := by
    rintro v ⟨-, p, hp⟩ ⟨-, q, hq⟩
    obtain ⟨w, hw, hwS⟩ := hS.2.2 (p.append q.reverse)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
    rcases hw with hw | hw
    · exact hp w hw hwS
    · exact hq w hw hwS
  have hAB_no_edge : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
    rintro u ⟨-, p, hp⟩ v ⟨-, q, hq⟩ huv
    obtain ⟨w, hw, hwS⟩ := hS.2.2 (p.append (Walk.cons huv q.reverse))
    rw [Walk.mem_support_append_iff] at hw
    rcases hw with hw | hw
    · exact hp w hw hwS
    · simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hw
      rcases hw with heq | hw
      · exact hp u (Walk.end_mem_support p) (heq ▸ hwS)
      · exact hq w hw hwS
  have hcomp_walk : ∀ (c u v : V), u ∈ comp c → v ∈ comp c →
      ∃ q : G.Walk u v, ∀ w ∈ q.support, w ∈ comp c := by
    rintro c u v ⟨-, p, hp⟩ ⟨-, q, hq⟩
    refine ⟨p.reverse.append q, fun w hw => ?_⟩
    have hmem_pq : w ∈ p.support ∨ w ∈ q.support := by
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
      exact hw
    rcases hmem_pq with hw' | hw'
    · exact ⟨hp w hw', p.takeUntil w hw',
        fun z hz => hp z (p.support_takeUntil_subset_support hw' hz)⟩
    · exact ⟨hq w hw', q.takeUntil w hw',
        fun z hz => hq z (q.support_takeUntil_subset_support hw' hz)⟩
  have hS_symm : Separates G b a S :=
    ⟨hS.2.1, hS.1, fun p =>
      let ⟨v, hv, hvS⟩ := hS.2.2 p.reverse
      ⟨v, by simpa [Walk.support_reverse] using hv, hvS⟩⟩
  have hmin_symm : ∀ s ∈ S, ¬ Separates G b a (S.erase s) := fun s hs h =>
    hmin s hs ⟨h.2.1, h.1, fun p =>
      let ⟨v, hv, hvS⟩ := h.2.2 p.reverse
      ⟨v, by simpa [Walk.support_reverse] using hv, hvS⟩⟩
  intro x hx y hy hxy
  by_contra hnadj
  have hxS : x ∈ S := hx
  have hyS : y ∈ S := hy
  obtain ⟨a₁, hxa₁, ha₁S, pa₁, hpa₁⟩ := exists_neighbor_avoiding hS hmin hxS
  obtain ⟨a₂, hya₂, ha₂S, pa₂, hpa₂⟩ := exists_neighbor_avoiding hS hmin hyS
  obtain ⟨b₁, hyb₁, hb₁S, pb₁, hpb₁⟩ := exists_neighbor_avoiding hS_symm hmin_symm hyS
  obtain ⟨b₂, hxb₂, hb₂S, pb₂, hpb₂⟩ := exists_neighbor_avoiding hS_symm hmin_symm hxS
  obtain ⟨qa, hqa⟩ := hcomp_walk a a₁ a₂ ⟨ha₁S, pa₁, hpa₁⟩ ⟨ha₂S, pa₂, hpa₂⟩
  obtain ⟨qb, hqb⟩ := hcomp_walk b b₁ b₂ ⟨hb₁S, pb₁, hpb₁⟩ ⟨hb₂S, pb₂, hpb₂⟩
  have hexA : ∃ p : G.Walk x y, ∀ v ∈ p.support, v = x ∨ v = y ∨ v ∈ A := by
    refine ⟨Walk.cons hxa₁ (qa.concat hya₂.symm), fun v hv => ?_⟩
    simp only [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | hv | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hqa v hv))
    · exact Or.inr (Or.inl rfl)
  have hexB : ∃ p : G.Walk y x, ∀ v ∈ p.support, v = y ∨ v = x ∨ v ∈ B := by
    refine ⟨Walk.cons hyb₁ (qb.concat hxb₂.symm), fun v hv => ?_⟩
    simp only [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | hv | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hqb v hv))
    · exact Or.inr (Or.inl rfl)
  obtain ⟨μ, hμ2, hμp, hμA, hμadj⟩ := exists_chordless_walk hxy hnadj A hexA
  obtain ⟨ν, hν2, hνp, hνB, hνadj⟩ :=
    exists_chordless_walk hxy.symm (fun h => hnadj h.symm) B hexB
  set r := μ.length
  set t := ν.length
  have hμr : μ.getVert r = y := Walk.getVert_length μ
  have hνt : ν.getVert t = x := Walk.getVert_length ν
  let f : Fin (r + t) → V := fun k =>
    if k.val < r then μ.getVert k.val else ν.getVert (k.val - r)
  have hfA : ∀ k : Fin (r + t), 0 < k.val → k.val < r → f k ∈ A := by
    intro k hk0 hkr
    simp only [f, hkr, ↓reduceIte]
    exact hμA k.val hk0 hkr
  have hfB : ∀ k : Fin (r + t), r < k.val → f k ∈ B := by
    intro k hkr
    have hnot : ¬ k.val < r := by omega
    simp only [f, hnot, ↓reduceIte]
    exact hνB (k.val - r) (by omega) (by omega)
  have hinj_lt : ∀ i j : Fin (r + t), i.val < j.val → f i ≠ f j := by
    intro i j hlt hij
    by_cases hjr : j.val < r
    · have hir : i.val < r := by omega
      simp only [f, hir, hjr, ↓reduceIte] at hij
      have := hμp.getVert_injOn (show i.val ∈ {k | k ≤ r} from hir.le)
        (show j.val ∈ {k | k ≤ r} from hjr.le) hij
      omega
    · by_cases hir : i.val < r
      · by_cases hi0 : i.val = 0
        · have hfi : f i = x := by simp [f, hi0, show 0 < r by omega]
          rw [hfi] at hij
          by_cases hje : j.val = r
          · have hfj : f j = y := by simp [f, hje]
            exact hxy (hij.trans hfj)
          · exact (hfB j (by omega)).1 (hij ▸ hxS)
        · have hAi : f i ∈ A := hfA i (by omega) hir
          by_cases hje : j.val = r
          · have hfj : f j = y := by simp [f, hje]
            exact hAi.1 ((hij.trans hfj) ▸ hyS)
          · exact hAB_disj (f i) hAi (hij ▸ hfB j (by omega))
      · simp only [f, hir, hjr, ↓reduceIte] at hij
        have := hνp.getVert_injOn (show i.val - r ∈ {k | k ≤ t} by change i.val - r ≤ t; omega)
          (show j.val - r ∈ {k | k ≤ t} by change j.val - r ≤ t; omega) hij
        omega
  have hinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact absurd hij (hinj_lt i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (hinj_lt j i h)
  have hcyc_adj : ∀ {i j : Fin (r + t)}, i.val < j.val →
      ((cycleGraph (r + t)).Adj i j ↔ j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = r + t - 1)) := by
    intro i j hlt
    rw [cycleGraph_adj']
    have h1 : (j - i).val = j.val - i.val := Fin.sub_val_of_le (Fin.le_def.mpr hlt.le)
    have h2 : (i - j).val = r + t - (j.val - i.val) := by
      rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)]
      omega
    rw [h1, h2]
    omega
  have hrel_lt : ∀ {i j : Fin (r + t)}, i.val < j.val →
      (G.Adj (f i) (f j) ↔ (cycleGraph (r + t)).Adj i j) := by
    intro i j hlt
    rw [hcyc_adj hlt]
    by_cases hjr : j.val ≤ r
    · have hfi : f i = μ.getVert i.val := by simp [f, show i.val < r by omega]
      have hfj : f j = μ.getVert j.val := by
        by_cases hjlt : j.val < r
        · simp [f, hjlt]
        · have hje : j.val = r := by omega
          simp [f, hje, hμr]
      rw [hfi, hfj, hμadj i.val j.val hlt hjr]
      omega
    · by_cases hi0 : i.val = 0
      · have hfi : f i = ν.getVert t := by simp [f, hi0, show 0 < r by omega, hνt]
        have hfj : f j = ν.getVert (j.val - r) := by simp [f, show ¬ j.val < r by omega]
        rw [hfi, hfj, SimpleGraph.adj_comm, hνadj (j.val - r) t (by omega) le_rfl]
        omega
      · by_cases hir : i.val < r
        · have hno : ¬ G.Adj (f i) (f j) :=
            hAB_no_edge _ (hfA i (by omega) hir) _ (hfB j (by omega))
          simp only [hno, false_iff]
          omega
        · have hfi : f i = ν.getVert (i.val - r) := by simp [f, hir]
          have hfj : f j = ν.getVert (j.val - r) := by simp [f, show ¬ j.val < r by omega]
          rw [hfi, hfj, hνadj (i.val - r) (j.val - r) (by omega) (by omega)]
          omega
  have hrel : ∀ {i j : Fin (r + t)}, G.Adj (f i) (f j) ↔ (cycleGraph (r + t)).Adj i j := by
    intro i j
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact hrel_lt h
    · have heq : i = j := Fin.ext h
      subst heq
      simp
    · rw [SimpleGraph.adj_comm, (cycleGraph (r + t)).adj_comm]
      exact hrel_lt h
  exact hG (r + t) (by omega) ⟨⟨⟨f, hinj⟩, hrel⟩⟩

universe u

/-- **Dirac's simplicial-vertex lemma.** Every non-complete finite graph with no induced cycle of
length at least `4` has two distinct nonadjacent simplicial vertices (Blair and Peyton 1992,
Lemma 1, p. 5). -/
private theorem exists_two_nonadj_simplicial :
    ∀ (n : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      NoInducedLongCycle G → ∀ {a b : V}, a ≠ b → ¬ G.Adj a b →
        ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
          G.IsClique (G.neighborSet u) ∧ G.IsClique (G.neighborSet v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hG a b hab hnadj
    classical
    let seps := (Finset.univ : Finset V).powerset.filter fun S => Separates G a b S
    have hseps : seps.Nonempty := by
      obtain ⟨S₀, hS₀⟩ := exists_separates hab hnadj
      exact ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS₀⟩⟩
    obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image seps Finset.card hseps
    have hS : Separates G a b S := (Finset.mem_filter.mp hS_mem).2
    have hmin : ∀ s ∈ S, ¬ Separates G a b (S.erase s) := by
      intro s hs hsep
      have hmem : S.erase s ∈ seps :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hsep⟩
      have hle := hS_min (S.erase s) hmem
      have hlt : (S.erase s).card < S.card := Finset.card_erase_lt_of_mem hs
      omega
    have hS_clique : G.IsClique (S : Set V) := minimal_separator_isClique hG hS hmin
    let comp (c : V) : Finset V := Finset.univ.filter fun v =>
      v ∉ S ∧ ∃ p : G.Walk c v, ∀ u ∈ p.support, u ∉ S
    let A : Finset V := comp a
    let B : Finset V := comp b
    have haA : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.1, Walk.nil,
      fun u hu => by rw [Walk.mem_support_nil_iff.mp hu]; exact hS.1⟩
    have hbB : b ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.2.1, Walk.nil,
      fun u hu => by rw [Walk.mem_support_nil_iff.mp hu]; exact hS.2.1⟩
    have hAB_disj : ∀ v, v ∈ A → v ∈ B → False := by
      intro v hvA hvB
      obtain ⟨-, p, hp⟩ := (Finset.mem_filter.mp hvA).2
      obtain ⟨-, q, hq⟩ := (Finset.mem_filter.mp hvB).2
      obtain ⟨w, hw, hwS⟩ := hS.2.2 (p.append q.reverse)
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
      rcases hw with hw | hw
      · exact hp w hw hwS
      · exact hq w hw hwS
    have hAB_no_edge : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
      intro u huA v hvB huv
      obtain ⟨-, p, hp⟩ := (Finset.mem_filter.mp huA).2
      obtain ⟨-, q, hq⟩ := (Finset.mem_filter.mp hvB).2
      obtain ⟨w, hw, hwS⟩ := hS.2.2 (p.append (Walk.cons huv q.reverse))
      rw [Walk.mem_support_append_iff] at hw
      rcases hw with hw | hw
      · exact hp w hw hwS
      · simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hw
        rcases hw with heq | hw
        · exact hp u (Walk.end_mem_support p) (heq ▸ hwS)
        · exact hq w hw hwS
    have hcomp_nbr : ∀ (c : V), ∀ u ∈ comp c, ∀ w, G.Adj u w → w ∈ comp c ∪ S := by
      intro c u hu w huw
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_right _ hwS
      · obtain ⟨-, p, hp⟩ := (Finset.mem_filter.mp hu).2
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS,
          p.concat huw, fun z hz => ?_⟩)
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hp z hz
        · exact hwS
    have side : ∀ (C : Finset V) (c d : V), c ∈ C → d ∉ C ∪ S →
        (∀ u ∈ C, ∀ w, G.Adj u w → w ∈ C ∪ S) →
        ∃ v ∈ C, G.IsClique (G.neighborSet v) := by
      intro C c d hc hd hCadj
      let T : Finset V := C ∪ S
      let H := G.induce (T : Set V)
      have hTcard : Fintype.card ↥(T : Set V) < n := by
        simp only [Finset.coe_sort_coe, Fintype.card_coe]
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, fun h => hd (show d ∈ T from h ▸ Finset.mem_univ d)⟩)
      have hH : NoInducedLongCycle H := noInducedLongCycle_induce hG (T : Set V)
      have lift_simplicial : ∀ z : ↥(T : Set V), z.val ∈ C → H.IsClique (H.neighborSet z) →
          G.IsClique (G.neighborSet z.val) := by
        intro z hzC hcl x hx y hy hxy
        have hxT : x ∈ T := hCadj z.val hzC x hx
        have hyT : y ∈ T := hCadj z.val hzC y hy
        exact hcl (x := ⟨x, hxT⟩) hx (y := ⟨y, hyT⟩) hy (fun h => hxy (congrArg Subtype.val h))
      by_cases hcomp : ∀ x y : ↥(T : Set V), x ≠ y → H.Adj x y
      · refine ⟨c, hc, lift_simplicial ⟨c, Finset.mem_union_left S hc⟩ hc ?_⟩
        intro x _ y _ hxy
        exact hcomp x y hxy
      · push Not at hcomp
        obtain ⟨x, y, hxy, hxnadj⟩ := hcomp
        obtain ⟨u, v, huv, huvnadj, hucl, hvcl⟩ :=
          ih (Fintype.card ↥(T : Set V)) hTcard H rfl hH hxy hxnadj
        by_cases huS : u.val ∈ S
        · have hvS : v.val ∉ S := fun hvS =>
            huvnadj (hS_clique huS hvS (fun h => huv (Subtype.ext h)))
          have hvC : v.val ∈ C := (Finset.mem_union.mp v.property).resolve_right hvS
          exact ⟨v.val, hvC, lift_simplicial v hvC hvcl⟩
        · have huC : u.val ∈ C := (Finset.mem_union.mp u.property).resolve_right huS
          exact ⟨u.val, huC, lift_simplicial u huC hucl⟩
    obtain ⟨vA, hvA, hvA_cl⟩ := side A a b haA
      (fun h => (Finset.mem_union.mp h).elim (fun hbA => hAB_disj b hbA hbB) hS.2.1) (hcomp_nbr a)
    obtain ⟨vB, hvB, hvB_cl⟩ := side B b a hbB
      (fun h => (Finset.mem_union.mp h).elim (fun haB => hAB_disj a haA haB) hS.1) (hcomp_nbr b)
    exact ⟨vA, vB, fun h => hAB_disj vA hvA (h ▸ hvB), hAB_no_edge vA hvA vB hvB, hvA_cl, hvB_cl⟩

/-- **Fulkerson–Gross characterization (sufficiency).** Every finite simple graph with no induced
cycle of length at least `4` admits a perfect elimination ordering (Blair and Peyton 1992,
Theorem 2.2, p. 5). -/
private theorem isChordal_of_noInducedLongCycle :
    ∀ (n : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      NoInducedLongCycle G → G.IsChordal := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hG
    classical
    rcases isEmpty_or_nonempty V with hV | hne
    · refine isChordal_iff_exists_perfectEliminationOrder.mpr
        ⟨0, (Fintype.equivFinOfCardEq (Fintype.card_eq_zero)).symm,
          isPerfectEliminationOrder_iff.mpr fun i => Fin.elim0 i⟩
    · obtain ⟨v₀⟩ := hne
      have hex_simp : ∃ x : V, G.IsClique (G.neighborSet x) := by
        by_cases hcomp : ∀ u v : V, u ≠ v → G.Adj u v
        · exact ⟨v₀, fun u _ v _ huv => hcomp u v huv⟩
        · push Not at hcomp
          obtain ⟨a, b, hab, hnadj⟩ := hcomp
          obtain ⟨u, -, -, -, hucl, -⟩ := exists_two_nonadj_simplicial n G hcard hG hab hnadj
          exact ⟨u, hucl⟩
      obtain ⟨x, hxcl⟩ := hex_simp
      let S : Set V := {y | y ≠ x}
      let H := G.induce S
      have hHcard : Fintype.card ↥S < n := by
        have hlt : (Finset.univ.erase x).card < (Finset.univ : Finset V).card :=
          Finset.card_erase_lt_of_mem (Finset.mem_univ x)
        have hcard_univ : (Finset.univ : Finset V).card = n := hcard
        have heq : Fintype.card ↥S = (Finset.univ.erase x).card := by
          rw [Fintype.card_subtype]
          congr 1
          ext y
          simp [S]
        omega
      have hHch : H.IsChordal :=
        ih (Fintype.card ↥S) hHcard H rfl (noInducedLongCycle_induce hG S)
      obtain ⟨m, e', he'⟩ := isChordal_iff_exists_perfectEliminationOrder.mp hHch
      let e : Fin (m + 1) ≃ V :=
        { toFun := Fin.cases x (fun i => (e' i).val)
          invFun := fun v => if h : v = x then 0 else (e'.symm ⟨v, h⟩).succ
          left_inv := fun i => by
            refine Fin.cases ?_ ?_ i
            · simp
            · intro j
              dsimp only [Fin.cases_succ]
              split
              · rename_i h
                exact absurd h (e' j).property
              · simp
          right_inv := fun v => by
            by_cases h : v = x
            · simp [h]
            · simp [h] }
      refine isChordal_iff_exists_perfectEliminationOrder.mpr ⟨m + 1, e, ?_⟩
      rw [isPerfectEliminationOrder_iff]
      intro i j k hij hik hjk hadj1 hadj2
      refine Fin.cases ?_ ?_ i hij hik hadj1 hadj2
      · intro hj0 hk0 hadj1 hadj2
        exact hxcl hadj1 hadj2 (fun h => hjk (e.injective h))
      · intro i' hij hik hadj1 hadj2
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero
          (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij))
        obtain ⟨k', rfl⟩ := Fin.exists_succ_eq_of_ne_zero
          (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hik))
        exact isPerfectEliminationOrder_iff.mp he' (Fin.succ_lt_succ_iff.mp hij)
          (Fin.succ_lt_succ_iff.mp hik) (fun h => hjk (congrArg Fin.succ h)) hadj1 hadj2

/-! ### Decoded ranking certificate for chordality of a sparse edge list -/

private abbrev Ranking := List (ℕ × ℕ)

/-- Either orientation of an unordered pair occurs in the edge list. -/
private def listedEdge (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  es.any fun e =>
    (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

private theorem listedEdge_iff (es : List (ℕ × ℕ)) (u v : ℕ) :
    listedEdge es u v = true ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  simp only [listedEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hmem
    · exact Or.inr hmem
  · rintro (h | h)
    · exact ⟨(u, v), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), h, Or.inr ⟨rfl, rfl⟩⟩

/-- Every endpoint of every edge in `es` is assigned a rank in `R`. -/
private def coversEnds (es R : Ranking) : Bool :=
  es.all fun e => R.any (fun p => decide (p.1 = e.1)) && R.any (fun p => decide (p.1 = e.2))

/-- Equal vertices in `R` carry equal ranks and distinct vertices carry distinct ranks. -/
private def rankBij (R : Ranking) : Bool :=
  R.all fun p => R.all fun q => decide (p.1 = q.1) == decide (p.2 = q.2)

/-- One triple check of the perfect-elimination condition on `(vertex, rank)` entries. -/
private def peoTriple (es : List (ℕ × ℕ)) (p q t : ℕ × ℕ) : Bool :=
  !(decide (p.2 < q.2) && decide (q.2 < t.2) &&
    listedEdge es p.1 q.1 && listedEdge es p.1 t.1) ||
    listedEdge es q.1 t.1

/-- Every triple of entries in `R` in strictly increasing rank order satisfies the simplicial
condition. -/
private def peoOrder (es R : Ranking) : Bool :=
  R.all fun p => R.all fun q => R.all fun t => peoTriple es p q t

/-- Complete decoded check of a ranking certificate `R` for chordality of `es`. -/
private def peoCheck (es R : Ranking) : Bool :=
  coversEnds es R && rankBij R && peoOrder es R

/-- **Soundness of the ranking check.** A passing ranking certificate rules out every induced
cycle of length at least `4` in `edgeGraph n es`. -/
private theorem peoCheck_sound {n : ℕ} {es R : Ranking} (h : peoCheck es R = true) :
    NoInducedLongCycle (edgeGraph n es) := by
  classical
  simp only [peoCheck, coversEnds, rankBij, peoOrder, peoTriple, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.all_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq,
    decide_eq_decide] at h
  obtain ⟨⟨hcov, hbij⟩, hord⟩ := h
  intro m hm ⟨f⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1val : (1 : Fin (4 + s)).val = 1 := by
    change 1 % (4 + s) = 1; exact Nat.mod_eq_of_lt (by omega)
  have h2val : (2 : Fin (4 + s)).val = 2 := by
    change 2 % (4 + s) = 2; exact Nat.mod_eq_of_lt (by omega)
  have h3val : (3 : Fin (4 + s)).val = 3 := by
    change 3 % (4 + s) = 3; exact Nat.mod_eq_of_lt (by omega)
  have hadj_succ : ∀ a : Fin (4 + s), (cycleGraph (4 + s)).Adj a (a + 1) := fun a => by
    rw [cycleGraph_adj']
    right
    rw [show a + 1 - a = 1 from by abel]
    exact h1val
  have hadj_pred : ∀ a : Fin (4 + s), (cycleGraph (4 + s)).Adj a (a - 1) := fun a => by
    rw [cycleGraph_adj']
    left
    rw [show a - (a - 1) = 1 from by abel]
    exact h1val
  have hmemR : ∀ a : Fin (4 + s), ∃ p ∈ R, p.1 = (f a).val := by
    intro a
    have ha : (edgeGraph n es).Adj (f a) (f (a + 1)) := f.map_adj_iff.mpr (hadj_succ a)
    simp only [edgeGraph, fromRel_adj] at ha
    rcases ha.2 with he | he
    · exact (hcov _ he).1
    · exact (hcov _ he).2
  let pick : Fin (4 + s) → ℕ × ℕ := fun a => Classical.choose (hmemR a)
  have hpick_mem : ∀ a, pick a ∈ R := fun a => (Classical.choose_spec (hmemR a)).1
  have hpick_val : ∀ a, (pick a).1 = (f a).val := fun a => (Classical.choose_spec (hmemR a)).2
  obtain ⟨a₀, -, ha₀_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin (4 + s))) (fun a => (pick a).2)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let a₁ : Fin (4 + s) := a₀ + 1
  let a₂ : Fin (4 + s) := a₀ - 1
  have ha₁_sub_a₂ : a₁ - a₂ = (2 : Fin (4 + s)) := by
    dsimp [a₁, a₂]
    have htwo : (1 : Fin (4 + s)) + 1 = 2 := by
      apply Fin.ext
      rw [Fin.val_add, h1val, h2val]
      exact Nat.mod_eq_of_lt (by omega)
    rw [← htwo]
    abel
  have ha₁_ne : a₁ ≠ a₀ := by
    intro heq
    have h10 : (1 : Fin (4 + s)) = 0 := by
      have := congrArg (· - a₀) heq
      simpa [a₁] using this
    have hv := congrArg Fin.val h10
    rw [h1val] at hv
    simp at hv
  have ha₂_ne : a₂ ≠ a₀ := by
    intro heq
    have h10 : (1 : Fin (4 + s)) = 0 := by
      have := congrArg (a₀ - ·) heq
      simpa [a₂] using this.symm
    have hv := congrArg Fin.val h10
    rw [h1val] at hv
    simp at hv
  have ha₁₂_ne : a₁ ≠ a₂ := by
    intro heq
    have h20 : (2 : Fin (4 + s)) = 0 := by
      rw [← ha₁_sub_a₂, heq, sub_self]
    have hv := congrArg Fin.val h20
    rw [h2val] at hv
    simp at hv
  have hrk_lt : ∀ a, a ≠ a₀ → (pick a₀).2 < (pick a).2 := by
    intro a hne
    have hle := ha₀_min a (Finset.mem_univ a)
    have hne_rk : (pick a₀).2 ≠ (pick a).2 := fun heq => by
      have hv := (hbij _ (hpick_mem a₀) _ (hpick_mem a)).mpr heq
      rw [hpick_val, hpick_val] at hv
      exact hne (f.injective (Fin.ext hv)).symm
    omega
  have h10 : (pick a₀).2 < (pick a₁).2 := hrk_lt a₁ ha₁_ne
  have h20 : (pick a₀).2 < (pick a₂).2 := hrk_lt a₂ ha₂_ne
  have h12_ne : (pick a₁).2 ≠ (pick a₂).2 := fun heq => by
    have hv := (hbij _ (hpick_mem a₁) _ (hpick_mem a₂)).mpr heq
    rw [hpick_val, hpick_val] at hv
    exact ha₁₂_ne (f.injective (Fin.ext hv))
  have hl01 : listedEdge es (pick a₀).1 (pick a₁).1 = true := by
    rw [hpick_val, hpick_val, listedEdge_iff]
    exact ((fromRel_adj _ _ _).mp (f.map_adj_iff.mpr (hadj_succ a₀))).2
  have hl02 : listedEdge es (pick a₀).1 (pick a₂).1 = true := by
    rw [hpick_val, hpick_val, listedEdge_iff]
    exact ((fromRel_adj _ _ _).mp (f.map_adj_iff.mpr (hadj_pred a₀))).2
  have hl12 : listedEdge es (f a₁).val (f a₂).val = true := by
    rcases lt_or_gt_of_ne h12_ne with h12 | h21
    · have ht := hord _ (hpick_mem a₀) _ (hpick_mem a₁) _ (hpick_mem a₂)
      simp only [h10, h12, hl01, hl02, decide_true, Bool.and_true, Bool.true_eq_false,
        false_or] at ht
      simpa only [hpick_val] using ht
    · have ht := hord _ (hpick_mem a₀) _ (hpick_mem a₂) _ (hpick_mem a₁)
      simp only [h20, h21, hl02, hl01, decide_true, Bool.and_true, Bool.true_eq_false,
        false_or] at ht
      rw [hpick_val, hpick_val, listedEdge_iff] at ht
      rw [listedEdge_iff]
      exact ht.symm
  have hadj12 : (edgeGraph n es).Adj (f a₁) (f a₂) := by
    simp only [edgeGraph, fromRel_adj]
    exact ⟨fun h => ha₁₂_ne (f.injective h), (listedEdge_iff _ _ _).mp hl12⟩
  have hcyc12 : (cycleGraph (4 + s)).Adj a₁ a₂ := f.map_adj_iff.mp hadj12
  rw [cycleGraph_adj'] at hcyc12
  rcases hcyc12 with h | h
  · rw [ha₁_sub_a₂, h2val] at h
    omega
  · have h30 : (3 : Fin (4 + s)) = 0 := by
      have heq1 : a₂ - a₁ = (1 : Fin (4 + s)) := Fin.ext (h.trans h1val.symm)
      have hsum : (a₂ - a₁) + (a₁ - a₂) = 0 := by abel
      rw [heq1, ha₁_sub_a₂] at hsum
      have h123 : (1 : Fin (4 + s)) + 2 = 3 := by
        apply Fin.ext
        rw [Fin.val_add, h1val, h2val, h3val]
        exact Nat.mod_eq_of_lt (by omega)
      rwa [h123] at hsum
    have hv := congrArg Fin.val h30
    rw [h3val] at hv
    simp at hv

/-- **Completeness of the ranking check.** Every well-formed chordal instance admits a short
ranking certificate covering the endpoints of its edge list. -/
private theorem peoCheck_complete {n k J : ℕ} {es : List (ℕ × ℕ)}
    (hw : DensestKSubgraph.WellFormed (n, es, k, J)) (hch : NoInducedLongCycle (edgeGraph n es)) :
    ∃ R : Ranking, R.length ≤ 2 * es.length ∧
      (∀ p ∈ R, p.1 < n ∧ p.2 < 2 * es.length) ∧ peoCheck es R = true := by
  classical
  let U : Set (Fin n) := {v | v.val ∈ endpoints es}
  let H := (edgeGraph n es).induce U
  have hHch : H.IsChordal :=
    isChordal_of_noInducedLongCycle (Fintype.card ↥U) H rfl (noInducedLongCycle_induce hch U)
  obtain ⟨m, e, he⟩ := isChordal_iff_exists_perfectEliminationOrder.mp hHch
  have hm_le : m ≤ 2 * es.length := by
    have h1 : m = Fintype.card ↥U := by
      simpa only [Fintype.card_fin] using Fintype.card_congr e
    have h2 : Fintype.card ↥U ≤ (endpoints es).card := by
      have hinj : Function.Injective (fun v : ↥U => (⟨v.val.val, v.property⟩ : ↥(endpoints es))) :=
        fun a b h => Subtype.ext (Fin.ext (congrArg Subtype.val h))
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
    have h3 : (endpoints es).card ≤ 2 * es.length := by
      unfold endpoints
      have hu := Finset.card_union_le (es.map Prod.fst).toFinset (es.map Prod.snd).toFinset
      have hfst := (List.toFinset_card_le (es.map Prod.fst)).trans (List.length_map _).le
      have hsnd := (List.toFinset_card_le (es.map Prod.snd)).trans (List.length_map _).le
      omega
    omega
  let R : Ranking := (List.finRange m).map fun i => ((e i).val.val, i.val)
  refine ⟨R, by simp [R, hm_le], ?_, ?_⟩
  · intro p hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨(e i).val.isLt, i.isLt.trans_le hm_le⟩
  · simp only [peoCheck, coversEnds, rankBij, peoOrder, peoTriple, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_true, beq_iff_eq,
      decide_eq_true_eq, decide_eq_decide]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro ed hed
      obtain ⟨h1, h2, -⟩ := hw.2 ed hed
      have hm1 : ed.1 ∈ endpoints es := by
        simp only [endpoints, Finset.mem_union, List.mem_toFinset, List.mem_map]
        exact Or.inl ⟨ed, hed, rfl⟩
      have hm2 : ed.2 ∈ endpoints es := by
        simp only [endpoints, Finset.mem_union, List.mem_toFinset, List.mem_map]
        exact Or.inr ⟨ed, hed, rfl⟩
      let i₁ := e.symm ⟨⟨ed.1, h1⟩, hm1⟩
      let i₂ := e.symm ⟨⟨ed.2, h2⟩, hm2⟩
      refine ⟨⟨_, List.mem_map.mpr ⟨i₁, List.mem_finRange _, rfl⟩, ?_⟩,
        ⟨_, List.mem_map.mpr ⟨i₂, List.mem_finRange _, rfl⟩, ?_⟩⟩
      · simp [i₁]
      · simp [i₂]
    · intro p hp q hq
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
      constructor
      · intro hval
        exact congrArg Fin.val (e.injective (Subtype.ext (Fin.ext hval)))
      · intro hrk
        exact congrArg (fun k => (e k).val.val) (Fin.ext hrk)
    · intro p hp q hq t ht
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
      by_cases hcond : i.val < j.val ∧ j.val < k.val ∧
          listedEdge es (e i).val.val (e j).val.val = true ∧
          listedEdge es (e i).val.val (e k).val.val = true
      · obtain ⟨hij, hjk, h1, h2⟩ := hcond
        right
        have hij' : i < j := Fin.lt_def.mpr hij
        have hik' : i < k := Fin.lt_def.mpr (hij.trans hjk)
        have hjk' : j ≠ k := Fin.ne_of_lt (Fin.lt_def.mpr hjk)
        have hadj1 : H.Adj (e i) (e j) :=
          ⟨fun h => hij'.ne (e.injective (Subtype.ext h)), (listedEdge_iff _ _ _).mp h1⟩
        have hadj2 : H.Adj (e i) (e k) :=
          ⟨fun h => hik'.ne (e.injective (Subtype.ext h)), (listedEdge_iff _ _ _).mp h2⟩
        have hadj3 : (edgeGraph n es).Adj (e j).val (e k).val :=
          isPerfectEliminationOrder_iff.mp he hij' hik' hjk' hadj1 hadj2
        exact (listedEdge_iff _ _ _).mpr ((fromRel_adj _ _ _).mp hadj3).2
      · left
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_contra h
        push Not at h
        exact hcond ⟨h.1.1.1, h.1.1.2, Bool.eq_true_of_not_eq_false h.1.2,
          Bool.eq_true_of_not_eq_false h.2⟩

/-! ### Polynomial-time checks on the decoded mask and ranking -/

private abbrev Cert := Bits × Ranking

private def check (i : DensestKSubgraphInstance) (c : Cert) : Prop :=
  densestCheck (bitEncode i) c.1 = true ∧ 0 < i.2.2.1 ∧ 0 < i.2.2.2 ∧ peoCheck i.2.1 c.2 = true

private theorem peoPoly {α : Type} [enc : BitstringEncoding α] {E R : α → Ranking}
    (he : Reads E) (hr : Reads R) : Checks (fun z => peoCheck (E z) (R z) = true) := by
  simp only [peoCheck, coversEnds, rankBij, peoOrder, peoTriple, List.all_eq_true,
    List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    beq_iff_eq, decide_eq_true_eq, decide_eq_decide, iff_iff_implies_and_implies, listedEdge_iff]
  apply Checks.and
  · apply Checks.and
    · apply Checks.all he
      exact (Checks.any hr.lift (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst)).and
        (Checks.any hr.lift (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.snd))
    · apply Checks.all hr
      apply Checks.all hr.lift
      have h := Reads.self (α := (α × ℕ × ℕ) × ℕ × ℕ)
      have hu := Checks.eq h.fst.snd.fst h.snd.fst
      have hv := Checks.eq h.fst.snd.snd h.snd.snd
      exact (hu.imp hv).and (hv.imp hu)
  · apply Checks.all hr
    apply Checks.all hr.lift
    apply Checks.all hr.lift.lift
    have h := Reads.self (α := ((α × ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ)
    have hp := h.fst.fst.snd
    have hq := h.fst.snd
    have ht := h.snd
    have edge {u v : ((α × ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ → ℕ} (hu : Reads u) (hv : Reads v) :=
      (Checks.edge he.lift.lift.lift hu hv).or (Checks.edge he.lift.lift.lift hv hu)
    exact ((((Checks.lt hp.snd hq.snd).and (Checks.lt hq.snd ht.snd)).and
      (edge hp.fst hq.fst)).and (edge hp.fst ht.fst)).not.or (edge hq.fst ht.fst)

private theorem checkPoly : Checks (fun z : DensestKSubgraphInstance × Cert => check z.1 z.2) := by
  have h := Reads.self (α := DensestKSubgraphInstance × Cert)
  apply Checks.and
  · -- The parent verifier reads the original instance bits and the decoded mask.
    obtain ⟨W, hW, hw⟩ := h.snd.fst
    have hm := hW.comp (polyDecodeThen Cslib.Complexity.isPolyTime_id ([] : Bits))
    refine ⟨_, (StreamScan.polyPair polyFirstFrame hm).comp
      Cslib.Complexity.DensestKSubgraph.Internal.VerifierMachine.isPolyTime_check, ?_⟩
    intro s z hz
    simp only [Function.comp_apply, hw hz, Option.elim_some, id_eq, densestCheck,
      (decode_pair_fields hz).1, bitDecode_bitEncode]
  apply Checks.and (Checks.lt (Reads.const 0) h.fst.snd.snd.fst)
  exact (Checks.lt (Reads.const 0) h.fst.snd.snd.snd).and (peoPoly h.fst.snd.fst h.snd.snd)

/-! ### Certificate length bound and membership in NP -/

private theorem ranking_length_le {x : Bits} {n k J : ℕ} {es R : Ranking}
    (hx : bitDecode x = some (n, es, k, J)) (hlen : R.length ≤ 2 * es.length)
    (hb : ∀ p ∈ R, p.1 < n ∧ p.2 < 2 * es.length) :
    (bitEncode R).length ≤ 2 * x.length * (12 * x.length + 7) := by
  obtain ⟨hfits, he⟩ := Cslib.Complexity.DensestKSubgraph.Internal.VerifierSpec.decoded_fits hx
  have hR := length_bitEncode_list_le (l := R) (m := 6 * x.length + 3) fun p hp => by
    obtain ⟨h1, h2⟩ := hb p hp
    have := (Nat.size_le_size h1.le).trans hfits.1
    have := size_le_self p.2
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  exact hR.trans (Nat.mul_le_mul (by omega) (by omega))

/-- **K-CLUSTER (DENSEST k-SUBGRAPH) on chordal graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem densestKSubgraphChordal_mem_NP :
    densestKSubgraphChordalDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_checks (check := check)
    (good := fun i => WellFormed i ∧ DensestKSubgraph.DensestKSubgraphFeasible i)
    (fun _ hg => hg.comp Decodable.isSome) (fun _ hg => hg.comp Decodable.isSome)
    (Polynomial.C 24 * (Polynomial.X + 1) ^ 2) (fun x => ?_) checkPoly ?_ ?_
  · cases hx : bitDecode (α := DensestKSubgraphInstance) x <;>
      simp [densestKSubgraphChordalDec, hx]
  · rintro i ⟨w, R⟩ ⟨hd, hk, hJ, hpeo⟩
    have hw : w.length ≤ (bitEncode i).length := by
      simp only [densestCheck, bitDecode_bitEncode, Bool.and_eq_true, beq_iff_eq] at hd
      exact hd.1.1.1.2.trans_le (decoded_middle_list_length_le (bitDecode_bitEncode i))
    have hp := (densestKSubgraphDec_iff_marks (bitEncode i)).mpr ⟨w, hw, hd⟩
    simp only [DensestKSubgraph.densestKSubgraphDec, bitDecode_bitEncode, decide_eq_true_eq] at hp
    exact ⟨⟨hp.1, peoCheck_sound hpeo, hk, hJ⟩, hp.2⟩
  · rintro x ⟨n, es, k, J⟩ hx ⟨⟨hw, hch, hk, hJ⟩, hf⟩
    have hp : DensestKSubgraph.densestKSubgraphDec x = true := by
      simp [DensestKSubgraph.densestKSubgraphDec, hx, hw, hf]
    obtain ⟨w, hwlen, hd⟩ := (densestKSubgraphDec_iff_marks x).mp hp
    obtain ⟨R, hlen, hb, hpeo⟩ := peoCheck_complete hw hch
    refine ⟨(w, R), ⟨?_, hk, hJ, hpeo⟩, ?_⟩
    · simpa only [densestCheck, hx, bitDecode_bitEncode] using hd
    · have := ranking_length_le hx hlen hb
      simp only [length_bitEncode_prod, length_bitEncode_bits, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
      nlinarith

end MetaMathlibExt.Complexity.NPComplete.DensestKSubgraphChordal
