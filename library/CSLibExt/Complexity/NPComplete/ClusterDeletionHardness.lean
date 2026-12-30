/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClusterDeletionDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Combinatorics.Pigeonhole

/-!
# SAT reduces to CLUSTER DELETION

The reduction starts from Karp's CLIQUE instance of the formula: a word `y` coding a graph `G`
with `n` vertices and `e` edges, and a clique size `k`. If `k ≤ n`, the reduced graph has `|y|`
vertices. These are the vertices of `G` and `|y| - n > e` new ones, adjacent to one another and to
every vertex of `G`. The budget is `e + (n - k) * (|y| - n)` deletions, which suffice to reach a
cluster graph exactly when `G` has a clique of `k` vertices. If `n < k`, as for an input that
codes no formula, the image is a malformed instance. The reduction and its proof are derived here.

Source (NP-completeness of the problem):
R. Shamir, R. Sharan and D. Tsur, "Cluster graph modification problems", Discrete Applied
Mathematics 144(1-2) (2004), 173-182, doi:10.1016/j.dam.2004.01.007 (Theorem 12; NP-completeness
first shown by A. Natanzon, *Complexity and approximation of some graph modification problems*,
Master's thesis, Tel Aviv University, 1999).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ClusterDeletion

open BitstringEncoding Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyPack)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

variable {n N k : ℕ} {es : List (ℕ × ℕ)}

/-! ### Joining a graph with a clique -/

-- The increasing pairs below `N` whose larger member is at least `n`.
private def newEdges (n N : ℕ) : List (ℕ × ℕ) :=
  ((List.range N).product (List.range N)).filter fun e => decide (e.1 < e.2) && !decide (e.2 < n)

-- The graph on `n` vertices with edges `es`, joined with a clique on the vertices `n, …, N - 1`.
-- The budget pays for all of `es` and for `n - k` edges at each new vertex.
private def withClique (n N k : ℕ) (es : List (ℕ × ℕ)) : ClusterDeletionInstance :=
  (N, es ++ newEdges n N, es.length + (n - k) * (N - n))

private theorem mem_newEdges {e : ℕ × ℕ} :
    e ∈ newEdges n N ↔ e.1 < e.2 ∧ n ≤ e.2 ∧ e.2 < N := by
  obtain ⟨u, v⟩ := e
  simp [newEdges]
  omega

private theorem increasing (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {e : ℕ × ℕ}
    (h : e ∈ es ++ newEdges n N) : e.1 < e.2 :=
  (List.mem_append.mp h).elim (fun h => (he e h).1) fun h => (mem_newEdges.mp h).1

private theorem wellFormed_withClique (hd : es.Nodup) (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (hN : n ≤ N) : WellFormed (withClique n N k es) := by
  refine ⟨hd.append ((List.nodup_range.product List.nodup_range).filter _) fun e h h' =>
    (mem_newEdges.mp h').2.1.not_gt (he e h).2, fun e h => ?_⟩
  have hlt := increasing he h
  have hlt' : e.2 < N := (List.mem_append.mp h).elim (fun h => (he e h).2.trans_le hN)
    fun h => (mem_newEdges.mp h).2.2
  exact ⟨hlt.trans hlt', hlt', hlt.ne, fun h' => hlt.not_gt (increasing he h')⟩

-- Keep the edges among the clique and the new vertices, and delete all others.
private theorem feasible_of_clique {S : Finset ℕ} (hS : ∀ v ∈ S, v < n)
    (hadj : ∀ u ∈ S, ∀ v ∈ S, u < v → (u, v) ∈ es) :
    ClusterDeletionFeasible (withClique n N S.card es) := by
  let T (u : Fin N) : Prop := u.val ∈ S ∨ n ≤ u.val
  let H : SimpleGraph (Fin N) :=
    { Adj u v := u ≠ v ∧ T u ∧ T v
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have keep {u v : Fin N} (h : u.val < v.val) (hu : T u) (hv : T v) :
      (u.val, v.val) ∈ es ++ newEdges n N := by
    rcases hv with hv | hv
    · exact List.mem_append_left _ (hadj _ (hu.resolve_right (by have := hS _ hv; omega)) _ hv h)
    · exact List.mem_append_right _ (mem_newEdges.mpr ⟨h, hv, v.isLt⟩)
  have cluster : IsClusterGraph H := by
    intro u v hne hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact (hne rfl).elim
    | @tail a b _ hab ih =>
      by_cases ha : u = a
      · exact ha ▸ hab
      · exact ⟨hne, (ih ha).2.1, hab.2.2⟩
  refine ⟨H, fun {u v} h => ⟨h.1, ?_⟩, ?_, cluster⟩
  · exact (lt_or_gt_of_ne h.1).imp (keep · h.2.1 h.2.2) (keep · h.2.2 h.2.1)
  · let D := es.toFinset ∪ (Finset.range n \ S) ×ˢ Finset.Ico n N
    have del {u v : Fin N} (h : (u.val, v.val) ∈ es ++ newEdges n N) (hn : ¬ H.Adj u v) :
        (u.val, v.val) ∈ D := by
      rcases List.mem_append.mp h with h | h
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr h)
      · obtain ⟨hlt, hv, hv'⟩ := mem_newEdges.mp h
        have hu : ¬ T u := fun hu => hn ⟨fun e => hlt.ne (congrArg Fin.val e), hu, Or.inr hv⟩
        simp only [T, not_or, not_le] at hu
        exact Finset.mem_union_right _ (by simp [hu, hv, hv'])
    let G := Graph (withClique n N S.card es)
    have hsub : Sym2.map Fin.val '' (G.edgeSet \ H.edgeSet) ⊆
        (D.image fun e => s(e.1, e.2) : Finset (Sym2 ℕ)) := by
      rintro _ ⟨z, hz, rfl⟩
      induction z using Sym2.ind with
      | h a b =>
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ?_)
        rcases hz.1.2 with h | h
        · exact ⟨_, del h hz.2, rfl⟩
        · exact ⟨_, del h fun h' => hz.2 h'.symm, Sym2.eq_swap⟩
    calc (G.edgeSet \ H.edgeSet).ncard
      _ = (Sym2.map Fin.val '' (G.edgeSet \ H.edgeSet)).ncard :=
        (Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)).symm
      _ ≤ (D.image fun e => s(e.1, e.2)).card :=
        (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)
      _ ≤ es.toFinset.card + ((Finset.range n \ S) ×ˢ Finset.Ico n N).card :=
        Finset.card_image_le.trans (Finset.card_union_le _ _)
      _ ≤ es.length + (n - S.card) * (N - n) := by
        rw [Finset.card_product, Nat.card_Ico, Finset.card_sdiff_of_subset fun v hv =>
          Finset.mem_range.mpr (hS v hv), Finset.card_range]
        exact Nat.add_le_add_right (List.toFinset_card_le _) _

-- Some new vertex keeps its edges to `k` old ones, and any two of these must stay adjacent.
private theorem clique_of_feasible (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (hk : k ≤ n)
    (hN : n + es.length < N) (hf : ClusterDeletionFeasible (withClique n N k es)) :
    ∃ S : Finset ℕ, (∀ v ∈ S, v < n) ∧ S.card = k ∧
      ∀ u ∈ S, ∀ v ∈ S, u < v → (u, v) ∈ es := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ N by omega)
  obtain ⟨H, hle, hdel, hc⟩ := hf
  let old (v : Fin n) : Fin (n + m) := v.castAdd m
  let new (j : Fin m) : Fin (n + m) := j.natAdd n
  have lt (v : Fin n) (j : Fin m) : old v < new j := v.isLt.trans_le (Nat.le_add_right n j)
  let F : Finset (Fin n × Fin m) := {p | ¬ H.Adj (old p.1) (new p.2)}
  have inj : Function.Injective fun p : Fin n × Fin m => s(old p.1, new p.2) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h, -⟩
    · exact Prod.ext (Fin.castAdd_injective _ _ h₁) (Fin.natAdd_injective _ _ h₂)
    · exact ((lt a j).ne h).elim
  have hF : F.card ≤ es.length + (n - k) * (n + m - n) := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ inj]
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans hdel
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨(lt _ _).ne, Or.inl (List.mem_append_right _ (mem_newEdges.mpr
      ⟨lt _ _, Nat.le_add_right n p.2, (new p.2).isLt⟩))⟩, (Finset.mem_filter.mp hp).2⟩
  rw [Nat.add_sub_cancel_left] at hF
  obtain ⟨j, -, hj⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul (s := F) (t := Finset.univ)
    (f := Prod.snd) (n := n - k + 1) (by
      rw [Finset.card_univ, Fintype.card_fin, Nat.mul_succ, Nat.mul_comm m]
      omega)
  let A : Finset (Fin n) := {v | H.Adj (old v) (new j)}
  have hA : k ≤ A.card := by
    have h := Finset.card_le_card_of_injOn (s := Aᶜ) (t := F.filter fun p => p.2 = j)
      (fun v => (v, j)) (fun v hv => by simpa [F, A] using hv) fun _ _ _ _ h => congrArg Prod.fst h
    rw [Finset.card_compl, Fintype.card_fin] at h
    omega
  obtain ⟨B, hB, hcard⟩ := Finset.exists_subset_card_eq hA
  refine ⟨B.map Fin.valEmbedding, fun v hv => ?_, by simpa using hcard, fun u hu v hv huv => ?_⟩
  · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hv
    exact a.isLt
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    have ha := (Finset.mem_filter.mp (hB ha)).2
    have hb := (Finset.mem_filter.mp (hB hb)).2
    have huv : a < b := huv
    have h := hle (hc _ _ ((Fin.castAdd_injective n m).ne huv.ne)
      (ha.reachable.trans hb.symm.reachable))
    rcases h.2 with h | h
    · exact (List.mem_append.mp h).resolve_right fun h =>
        (mem_newEdges.mp h).2.1.not_gt b.isLt
    · exact (huv.not_gt (increasing he h)).elim

/-! ### The reduction -/

-- The arguments are Karp's CLIQUE word, whose length is the number of vertices of the result, and
-- the graph it codes: vertex count, edges, clique size and an unused number.
private def target (p : List Bool × ℕ × List (ℕ × ℕ) × ℕ × ℕ) : ClusterDeletionInstance :=
  if decide (p.2.1 < p.2.2.2.1) then (0, [(0, 0)], 0)
  else withClique p.2.1 p.1.length p.2.2.2.1 p.2.2.1

open PolyRaw (pair fst snd snd_fst snd_snd natLt natAdd natSub natMul const singleton nil length
  rangeLength listMap listFlatMap boolOp)

private theorem polyNewEdges : PolyRaw fun p : List Bool × ℕ => newEdges p.2 p.1.length := by
  have hr : PolyRaw fun p : List Bool × ℕ => List.range p.1.length := fst.comp rangeLength
  have hp := listFlatMap (f := fun (p : List Bool × ℕ) (u : ℕ) =>
    (List.range p.1.length).map (Prod.mk u)) hr (listMap (fst.comp hr) (pair (fst.comp snd) snd))
  have ht : PolyRaw fun q : (List Bool × ℕ) × ℕ × ℕ =>
      decide (q.2.1 < q.2.2) && !decide (q.2.2 < q.1.2) :=
    boolOp (fun a b => a && !b) (snd.comp natLt) ((pair snd_snd (fst.comp snd)).comp natLt)
  refine (listFlatMap (f := fun (p : List Bool × ℕ) (e : ℕ × ℕ) =>
    if decide (e.1 < e.2) && !decide (e.2 < p.2) then [e] else []) hp
      (ht.ite (singleton snd) nil)).congr fun p => ?_
  change _ = ((List.range p.1.length).flatMap _).filter _
  generalize (List.range p.1.length).flatMap _ = l
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    split <;> rfl

private theorem polyTarget : PolyRaw target := by
  have hn : PolyRaw fun p : List Bool × ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.2.1 := snd_fst
  have he : PolyRaw fun p : List Bool × ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.2.2.1 := snd_snd.comp fst
  have hk : PolyRaw fun p : List Bool × ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.2.2.2.1 :=
    snd_snd.comp snd_fst
  have hN : PolyRaw fun p : List Bool × ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.1.length := fst.comp length
  exact ((pair hn hk).comp natLt).ite (const _)
    (pair hN (pair (he.append ((pair fst hn).comp polyNewEdges))
      (natAdd (he.comp length) (natMul (natSub hn hk) (natSub hN hn)))))

private theorem target_correct {bits : List Bool} (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) = clusterDeletionDec
      (bitEncode (target (encodeKG k n bits, n, edgesOfBits n bits, k, k.choose 2))) := by
  have hN : n + (edgesOfBits n bits).length < (encodeKG k n bits).length := by
    have := (edges_sublist n bits).length_le
    simp only [encodeKG, List.length_append, List.length_replicate, List.length_cons]
    omega
  have he := fun e => edge_increasing (n := n) (bits := bits) (e := e)
  rw [Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb, exists_natClique_iff]
  simp only [clusterDeletionDec, bitDecode_bitEncode, decide_eq_true_eq, target]
  split
  · rename_i h
    refine iff_of_false ?_ (by simp [WellFormed])
    rintro ⟨S, hS, rfl, _⟩
    exact h.not_ge (by simpa using Finset.card_le_card fun v hv => Finset.mem_range.mpr (hS v hv))
  · rename_i h
    rw [and_iff_right (wellFormed_withClique ((pairs_nodup n).sublist (edges_sublist n bits)) he
      (by omega))]
    constructor
    · rintro ⟨S, hS, rfl, hadj⟩
      exact feasible_of_clique hS fun u hu v hv huv =>
        (mem_edges hb huv (hS v hv)).mpr (hadj u hu v hv huv)
    · intro hf
      obtain ⟨S, hS, hc, hadj⟩ := clique_of_feasible he (not_lt.mp h) hN hf
      exact ⟨S, hS, hc, fun u hu v hv huv => (mem_edges hb huv (hS v hv)).mp (hadj u hu v hv huv)⟩

private theorem reduceClique_eq (x : List Bool) : ∃ k n bits,
    bits.length = (pairs n).length ∧ reduceClique x = encodeKG k n bits := by
  unfold reduceClique
  split
  · exact ⟨_, _, _, by simp [cliqueBits], rfl⟩
  · exact ⟨1, 0, [], rfl, rfl⟩

/-- **SAT reduces to CLUSTER DELETION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Shamir, Sharan and Tsur (2004), Theorem 12; Natanzon
(1999). -/
public theorem satDec_polyManyOneRed_clusterDeletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec clusterDeletionDec := by
  obtain ⟨F, hF, hFe⟩ := polyTarget
  have hy := isPolyTime_reduceClique
  refine ⟨fun x => F (delimit (bitEncode (reduceClique x)) ++ cliqueToDensest (reduceClique x)),
    (polyPack (hy.comp polyEncode) (hy.comp isPolyTime_cliqueToDensest)).comp hF, fun x => ?_⟩
  obtain ⟨k, n, bits, hb, hx⟩ := reduceClique_eq x
  have hg : cliqueToDensest (encodeKG k n bits) =
      bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by
    rw [cliqueToDensest, decodeKG_encodeKG]
    simp [hb]
  rw [satDec_eq_cliqueDec_reduceClique]
  simp only [hx, hg, ← PolyRaw.encode_pair, hFe]
  exact target_correct hb

end MetaMathlibExt.Complexity.NPComplete.ClusterDeletion
