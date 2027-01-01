/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChordalEdgeDeletionDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.ClampedUnary
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# SAT reduces to CHORDAL EDGE DELETION

This module proves `satDec_polyManyOneRed_chordalEdgeDeletion`: there is a polynomial-time many-one
reduction from SAT (`Cslib.CookLevin.satDec`) to CHORDAL EDGE DELETION (`chordalEdgeDeletionDec`),
the problem of deciding whether deleting at most `K` edges of a finite simple graph can leave a
graph with no induced cycle of length at least `4`. This problem is NP-hard by a theorem of
Natanzon, Shamir and Sharan. The reduction formalized here goes through CLIQUE
(`Cslib.Complexity.Karp.cliqueDec`).

Source for the underlying NP-hardness result:
A. Natanzon, R. Shamir and R. Sharan, *Complexity classification of some edge modification
problems*, Discrete Applied Mathematics 113 (2001), 109-128,
doi:10.1016/S0166-218X(00)00391-7, Theorem 3.6.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChordalEdgeDeletion

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Joining a graph to an independent set -/

/-- All pairs of a vertex below `n` and one of the `m` vertices from `n` on. -/
private def joins (n m : ℕ) : List (ℕ × ℕ) :=
  (List.range n ×ˢ List.range m).map fun p => (p.1, n + p.2)

/-- The graph with edge list `es` on `n` vertices, joined to `m` independent vertices. The budget
`c + m * k` allows `k` missing edges at each of the independent vertices and `c` more. -/
private def target (n m c k : ℕ) (es : List (ℕ × ℕ)) : ChordalEdgeDeletionInstance :=
  (n + m, es ++ joins n m, c + m * k)

private abbrev joined (n m : ℕ) (es : List (ℕ × ℕ)) : SimpleGraph (Fin (n + m)) :=
  edgeGraph (n + m) (es ++ joins n m)

variable {n m c k : ℕ} {es : List (ℕ × ℕ)}

private theorem feasible_target : ChordalEdgeDeletionFeasible (target n m c k es) ↔
    ∃ H : SimpleGraph (Fin (n + m)), H ≤ joined n m es ∧
      ((joined n m es).edgeSet \ H.edgeSet).ncard ≤ c + m * k ∧
        ∀ r, 4 ≤ r → ¬ (SimpleGraph.cycleGraph r).IsIndContained H := Iff.rfl

private theorem mem_joins {u v : ℕ} : (u, v) ∈ joins n m ↔ u < n ∧ n ≤ v ∧ v < n + m := by
  simp only [joins, List.mem_map, List.mem_product, List.mem_range, Prod.mk.injEq, Prod.exists]
  exact ⟨by rintro ⟨i, j, h, rfl, rfl⟩; omega, fun h => ⟨u, v - n, by omega, rfl, by omega⟩⟩

private theorem of_mem (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {u v : ℕ}
    (h : (u, v) ∈ es ++ joins n m) :
    u < n ∧ u < v ∧ v < n + m ∧ (v < n → (u, v) ∈ es) := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨huv, hv⟩ : u < v ∧ v < n := hes _ h
    exact ⟨huv.trans hv, huv, hv.trans_le (Nat.le_add_right n m), fun _ => h⟩
  · obtain ⟨hu, hv, hv'⟩ := mem_joins.mp h
    exact ⟨hu, hu.trans_le hv, hv', fun h' => absurd h' (not_lt.mpr hv)⟩

private theorem target_wellFormed (hd : es.Nodup) (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    WellFormed (target n m c k es) := by
  refine ⟨?_, ?_⟩
  · have hj : (joins n m).Nodup := (List.nodup_range.product List.nodup_range).map fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
    exact hd.append hj fun e he hj' => absurd (hes e he).2 (not_lt.mpr (mem_joins.mp hj').2.1)
  · rintro ⟨u, v⟩ h
    obtain ⟨-, huv, hv, -⟩ := of_mem hes h
    exact ⟨huv.trans hv, hv, huv.ne, fun h' => huv.not_gt (of_mem hes h').2.1⟩

/-! ### A clique leaves a chordal graph -/

/-- If the graph `es` has at most `c` edges and a clique of at least `n - k` vertices, then deleting
every edge except those inside the clique and those from the clique to the independent vertices is a
solution. -/
private theorem feasible_of_clique (hc : es.length ≤ c) {S : Finset ℕ} (hS : ∀ v ∈ S, v < n)
    (hk : n ≤ S.card + k) (hcl : ∀ u ∈ S, ∀ v ∈ S, u < v → (u, v) ∈ es) :
    ChordalEdgeDeletionFeasible (target n m c k es) := by
  classical
  let act (u : Fin (n + m)) : Prop := u.val ∈ S ∨ n ≤ u.val
  let H : SimpleGraph (Fin (n + m)) :=
    { Adj u v := u ≠ v ∧ (u.val ∈ S ∨ v.val ∈ S) ∧ act u ∧ act v
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.1.symm, h.2.2.2, h.2.2.1⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  refine feasible_target.mpr ⟨H, ?_, ?_, ?_⟩
  · have half {u v : Fin (n + m)} (hne : u ≠ v) (hu : u.val ∈ S) (hv : act v) :
        (u.val, v.val) ∈ es ++ joins n m ∨ (v.val, u.val) ∈ es ++ joins n m := by
      rcases hv with hv | hv
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · exact .inl (List.mem_append_left _ (hcl _ hu _ hv h))
        · exact .inr (List.mem_append_left _ (hcl _ hv _ hu h))
      · exact .inl (List.mem_append_right _ (mem_joins.mpr ⟨hS _ hu, hv, v.isLt⟩))
    rintro u v ⟨hne, hu | hv, hu', hv'⟩
    · exact ⟨hne, half hne hu hv'⟩
    · exact ⟨hne, (half hne.symm hv hu').symm⟩
  · -- A deleted edge is listed in `es` or joins one of at most `k` vertices to an independent one.
    let T := es.toFinset ∪ ((Finset.range n \ S) ×ˢ Finset.range m).image fun p => (p.1, n + p.2)
    have hT : T.card ≤ c + m * k := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add
        ((List.toFinset_card_le es).trans hc) (Finset.card_image_le.trans ?_))
      rw [Finset.card_product, Finset.card_range, mul_comm,
        Finset.card_sdiff_of_subset fun v hv => Finset.mem_range.mpr (hS v hv), Finset.card_range]
      exact Nat.mul_le_mul_left m (by omega)
    have half {u v : Fin (n + m)} (hne : u ≠ v) (h : (u.val, v.val) ∈ es ++ joins n m)
        (hn : ¬ H.Adj u v) : (u.val, v.val) ∈ T := by
      rcases List.mem_append.mp h with h | h
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr h)
      · obtain ⟨hu, hv, hv'⟩ := mem_joins.mp h
        have hu' : u.val ∉ S := fun hu' => hn ⟨hne, .inl hu', .inl hu', .inr hv⟩
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u.val, v.val - n), ?_, ?_⟩)
        · simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_range]
          exact ⟨⟨hu, hu'⟩, by omega⟩
        · exact Prod.ext rfl (Nat.add_sub_of_le hv)
    rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)]
    have hsub : Sym2.map Fin.val '' ((joined n m es).edgeSet \ H.edgeSet) ⊆
        (T.image fun p => s(p.1, p.2) : Finset (Sym2 ℕ)) := by
      rintro _ ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨⟨hne, h⟩, hn⟩ := he
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ?_)
        rcases h with h | h
        · exact ⟨_, half hne h hn, rfl⟩
        · exact ⟨_, half hne.symm h fun h' => hn h'.symm, Sym2.eq_swap⟩
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans hT
  · rintro r hr ⟨f⟩
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have adj (i j : ℕ) (hij : i < j) (hj : j < 4) :
        H.Adj (f ⟨i, by omega⟩) (f ⟨j, by omega⟩) ↔ j = i + 1 ∨ (i = 0 ∧ j = q + 3) := by
      rw [f.map_rel_iff, SimpleGraph.cycleGraph_adj']
      grind [Fin.coe_int_sub_eq_ite]
    have h₀₁ := (adj 0 1 (by decide) (by decide)).mpr (.inl rfl)
    have h₁₂ := (adj 1 2 (by decide) (by decide)).mpr (.inl rfl)
    have h₂₃ := (adj 2 3 (by decide) (by decide)).mpr (.inl rfl)
    -- One of two adjacent vertices is in the clique, so it is adjacent to all non-isolated ones.
    rcases h₀₁.2.1 with h | h
    · exact (adj 0 2 (by decide) (by decide)).not.mpr (by omega)
        ⟨f.injective.ne (by simp), .inl h, h₀₁.2.2.1, h₁₂.2.2.2⟩
    · exact (adj 1 3 (by decide) (by decide)).not.mpr (by omega)
        ⟨f.injective.ne (by simp), .inl h, h₀₁.2.2.2, h₂₃.2.2.2⟩

/-! ### A chordal graph within the budget contains a clique -/

private theorem fourCycle {V : Type*} {G : SimpleGraph V} {a b c d : V} (hab : G.Adj a b)
    (hbc : G.Adj b c) (hcd : G.Adj c d) (had : G.Adj a d) (hac : a ≠ c) (hac' : ¬ G.Adj a c)
    (hbd : b ≠ d) (hbd' : ¬ G.Adj b d) : (SimpleGraph.cycleGraph 4).IsIndContained G := by
  have adj : ∀ i j : Fin 4, G.Adj (![a, b, c, d] i) (![a, b, c, d] j) ↔
      (SimpleGraph.cycleGraph 4).Adj i j := by
    simp [-zero_sub, Fin.forall_fin_succ, SimpleGraph.cycleGraph_adj, G.adj_comm, *]
  have inj : Function.Injective ![a, b, c, d] := by
    simp [Function.Injective, Fin.forall_fin_succ, hab.ne, hbc.ne, hcd.ne, had.ne, hac, hbd,
      eq_comm]
  exact ⟨⟨⟨_, inj⟩, adj _ _⟩⟩

/-- If there are more than `c + n * n * (k + 1)` independent vertices, then every solution keeps all
but at most `k` of the edges at some independent vertex whose remaining neighbors form a clique of
the graph `es`. -/
private theorem clique_of_feasible (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (hm : c + n * n * (k + 1) < m) (h : ChordalEdgeDeletionFeasible (target n m c k es)) :
    ∃ S : Finset ℕ, (∀ v ∈ S, v < n) ∧ n ≤ S.card + k ∧
      ∀ u ∈ S, ∀ v ∈ S, u < v → (u, v) ∈ es := by
  classical
  obtain ⟨H, hle, hcard, hch⟩ := feasible_target.mp h
  let b : Fin n → Fin (n + m) := Fin.castAdd m
  let a : Fin m → Fin (n + m) := Fin.natAdd n
  have old {i j : Fin n} (hij : i < j) (hadj : H.Adj (b i) (b j)) : (i.val, j.val) ∈ es :=
    (hle hadj).2.elim (fun h => (of_mem hes h).2.2.2 j.isLt)
      fun h => absurd (of_mem hes h).2.1 (not_lt.mpr (Fin.le_def.mp hij.le))
  have indep (i j : Fin m) : ¬ H.Adj (a i) (a j) := fun hadj =>
    (hle hadj).2.elim (fun h => absurd (of_mem hes h).1 (by simp [a]))
      fun h => absurd (of_mem hes h).1 (by simp [a])
  have hba (i : Fin n) (j : Fin m) : b i ≠ a j := fun h => by
    have := congrArg Fin.val h
    simp only [b, a, Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  let miss (j : Fin m) : Finset (Fin n) := Finset.univ.filter fun i => ¬ H.Adj (b i) (a j)
  have total : ∑ j, (miss j).card ≤ c + m * k := by
    refine le_trans ?_ hcard
    rw [← Finset.card_sigma, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun p => s(b p.2, a p.1)) ?_ ?_ (Set.toFinite _)
    · rintro ⟨j, i⟩ hij
      refine ⟨⟨hba i j, .inl (List.mem_append_right _ (mem_joins.mpr ?_))⟩, ?_⟩
      · simp [b, a]
      · simpa [miss] using hij
    · rintro ⟨j, i⟩ - ⟨j', i'⟩ - h
      rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
      · obtain rfl := Fin.castAdd_injective n m h₁
        obtain rfl := Fin.natAdd_injective m n h₂
        rfl
      · exact absurd h₁ (hba i j')
  by_contra hno
  -- An independent vertex missing at most `k` edges sees two nonadjacent vertices, and no other
  -- independent vertex sees both of them.
  let T : Finset (Fin m) := Finset.univ.filter fun j => (miss j).card ≤ k
  have hT : T.card ≤ n * n := by
    rw [show n * n = (Finset.univ : Finset (Fin n × Fin n)).card by simp]
    refine Finset.card_le_card_of_forall_subsingleton (fun j p => H.Adj (b p.1) (a j) ∧
      H.Adj (b p.2) (a j) ∧ p.1 ≠ p.2 ∧ ¬ H.Adj (b p.1) (b p.2)) (fun j hj => ?_)
      fun p _ i hi j hj => by_contra fun hij => ?_
    · by_contra! hcl
      refine hno ⟨(Finset.univ.filter fun i => H.Adj (b i) (a j)).image Fin.val, by simp, ?_, ?_⟩
      · have h₁ : (Finset.univ.filter fun i => H.Adj (b i) (a j)).card + (miss j).card = n :=
          (Finset.card_filter_add_card_filter_not _).trans (by simp)
        have h₂ : (miss j).card ≤ k := (Finset.mem_filter.mp hj).2
        rw [Finset.card_image_of_injective _ Fin.val_injective]
        omega
      · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
        exact old huv (hcl (u, v) (Finset.mem_univ _) hu hv (Fin.ne_of_lt huv))
    · obtain ⟨-, h₁, h₂, hne, hn⟩ := hi
      obtain ⟨-, h₃, h₄, -, -⟩ := hj
      exact hch 4 le_rfl (fourCycle h₁.symm h₃ h₄.symm h₂.symm
        (fun h => hij (Fin.natAdd_injective m n h)) (indep i j)
        (fun h => hne (Fin.castAdd_injective n m h)) hn)
  have hT' : Tᶜ.card * (k + 1) ≤ c + m * k :=
    calc Tᶜ.card * (k + 1) ≤ ∑ j ∈ Tᶜ, (miss j).card := by
          simpa using Finset.card_nsmul_le_sum Tᶜ (fun j => (miss j).card) (k + 1) fun j hj => by
            simpa [T] using hj
      _ ≤ ∑ j, (miss j).card := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ c + m * k := total
  have h₁ : T.card * (k + 1) + Tᶜ.card * (k + 1) = m * k + m := by
    rw [← add_mul, T.card_add_card_compl, Fintype.card_fin, mul_add_one]
  have h₂ := Nat.mul_le_mul_right (k + 1) hT
  omega

/-! ### The conversion on bit strings -/

private abbrev Word := List Bool

private theorem polyLength : PolyCount List.length :=
  PolyCount.length (f := fun x => x) ⟨Turing.idComputableInPolyTime _⟩

/-- A number given in binary, cut off at the length of the input, can be written in unary. -/
private theorem polyCount_min {f : Word → Word} (hf : IsPolyTime f) :
    PolyCount fun x => min (decodeNat (f x)) x.length := by
  have h := (polyPack hf ⟨Turing.idComputableInPolyTime _⟩).comp isPolyTime_clampedUnary
  simpa [clampedUnary] using PolyCount.length (h.comp polyTail)

private theorem polyJoins {n m : Word → ℕ} (hn : PolyCount n) (hm : PolyCount m) :
    IsPolyTime fun x => bitEncode (joins (n x) (m x)) := by
  have hj := PolyCount.length polyFirstFrame
  have hi : PolyCount fun s => (firstFrame (afterFrame s)).length :=
    PolyCount.length (polyAfterFrame.comp polyFirstFrame)
  have hn' : PolyCount fun s => n (afterFrame (afterFrame s)) :=
    (polyAfterFrame.comp polyAfterFrame).comp hn
  have hm' : PolyCount fun s => m (afterFrame s) := polyAfterFrame.comp hm
  convert polyFlatMapRange (f := fun x i => (List.range (m x)).flatMap fun j =>
    delimit (bitEncode (i, n x + j))) hn (polyFlatMapRange (f := fun s j =>
      delimit (bitEncode ((firstFrame s).length, n (afterFrame s) + j))) hm'
        ((polyPack hi.binary (hn'.add hj).binary).comp polyDelimit)) using 2 with x
  rw [bitEncode_eq_flatMap, joins, List.flatMap_map]
  change (List.product _ _).flatMap _ = _
  simp only [List.product, List.flatMap_assoc, List.flatMap_map]

/-- Reads `k`, `n` and the edge list of a graph from `encodeKG k n bits` and writes the instance
`target`, or the empty string, a no-instance, when `k > n`. -/
private def convertGraph (x : Word) : Word :=
  let y := cliqueToDensest x
  let n := min (decodeNat (firstFrame y)) x.length
  let k := min (decodeNat (firstFrame (afterFrame (afterFrame y)))) x.length
  let m := x.length * x.length * x.length
  if decide (k ≤ n) then
    delimit (bitEncode (n + m)) ++ (delimit (firstFrame (afterFrame y) ++ bitEncode (joins n m)) ++
      bitEncode (x.length + m * k))
  else []

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have hy := isPolyTime_cliqueToDensest
  have hr := hy.comp polyAfterFrame
  have hn := polyCount_min (hy.comp polyFirstFrame)
  have hk := polyCount_min ((hr.comp polyAfterFrame).comp polyFirstFrame)
  have hm := (polyLength.mul polyLength).mul polyLength
  exact polyIte (hk.le hn)
    (polyPack (hn.add hm).binary (polyPack (polyAppend (hr.comp polyFirstFrame) (polyJoins hn hm))
      (polyLength.add (hm.mul hk)).binary)) (polyConst [])

private theorem convertGraph_encodeKG (k : ℕ) {n : ℕ} {bits : Word}
    (hb : bits.length = (pairs n).length) :
    let l := (encodeKG k n bits).length
    convertGraph (encodeKG k n bits) =
      if k ≤ n then bitEncode (target n (l * l * l) l k (edgesOfBits n bits)) else [] := by
  have hy : cliqueToDensest (encodeKG k n bits) = delimit (encodeNat n) ++
      (delimit (bitEncode (edgesOfBits n bits)) ++
        (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
    simp only [cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte]
    rfl
  have hn : n ≤ (encodeKG k n bits).length := by simp [encodeKG]; omega
  have hk : k ≤ (encodeKG k n bits).length := by simp [encodeKG]
  simp only [convertGraph, hy, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
    min_eq_left hn, min_eq_left hk, decide_eq_true_eq]
  split
  · change _ = delimit _ ++ (delimit (bitEncode (_ ++ _)) ++ _)
    simp only [bitEncode_eq_flatMap, List.flatMap_append]
    rfl
  · rfl

/-- The reduction from CLIQUE. The map `isToVc` replaces the size `t` of the wanted clique by
`n - t`; for `t > n` it returns a fixed instance with `k > n`. -/
private theorem convertGraph_correct {t n : ℕ} {bits : Word}
    (hb : bits.length = (pairs n).length) : cliqueDec (encodeKG t n bits) =
      chordalEdgeDeletionDec (convertGraph (isToVc (encodeKG t n bits))) := by
  apply Bool.eq_iff_iff.mpr
  rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb, exists_natClique_iff]
  by_cases ht : t ≤ n
  · have hv : isToVc (encodeKG t n bits) = encodeKG (n - t) n bits := by simp [isToVc, ht]
    rw [hv, convertGraph_encodeKG _ hb, ite_eq_left (Nat.sub_le n t)]
    set l := (encodeKG (n - t) n bits).length with hl
    replace hl : l = n - t + n + bits.length + 2 := by
      simp only [hl, encodeKG, List.length_append, List.length_replicate, List.length_cons]
      omega
    have hes : ∀ e ∈ edgesOfBits n bits, e.1 < e.2 ∧ e.2 < n := fun _ => edge_increasing
    have hsub := edges_sublist n bits
    simp only [chordalEdgeDeletionDec, bitDecode_bitEncode, decide_eq_true_eq,
      target_wellFormed ((pairs_nodup n).sublist hsub) hes, true_and]
    constructor
    · rintro ⟨S, hS, hc, hcl⟩
      have := hsub.length_le
      exact feasible_of_clique (by omega) hS (by omega) fun u hu v hv huv =>
        (mem_edges hb huv (hS v hv)).mpr (hcl u hu v hv huv)
    · intro h
      have hm : l + n * n * (n - t + 1) < l * l * l :=
        calc l + n * n * (n - t + 1) < l * l + l * l * (n - t + 1) :=
              add_lt_add_of_lt_of_le (Nat.lt_mul_self_iff.mpr (by omega))
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))
          _ = l * l * (n - t + 2) := by ring
          _ ≤ l * l * l := Nat.mul_le_mul_left _ (by omega)
      obtain ⟨S, hS, hc, hcl⟩ := clique_of_feasible hes hm h
      obtain ⟨R, hR, hc'⟩ := Finset.exists_subset_card_eq (show t ≤ S.card by omega)
      exact ⟨R, fun v hv => hS v (hR hv), hc', fun u hu v hv huv =>
        (mem_edges hb huv (hS v (hR hv))).mp (hcl u (hR hu) v (hR hv) huv)⟩
  · have hv : isToVc (encodeKG t n bits) = encodeKG 1 0 [] := by simp [isToVc, ht, noKG]
    rw [hv, convertGraph_encodeKG 1 rfl, ite_eq_right (by decide)]
    refine iff_of_false ?_ Bool.false_ne_true
    rintro ⟨S, hS, rfl, -⟩
    exact ht (by simpa using Finset.card_le_card (t := Finset.range n) fun v hv =>
      Finset.mem_range.mpr (hS v hv))

/-- **SAT reduces to CHORDAL EDGE DELETION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Natanzon, Shamir and Sharan (2001), Theorem 3.6. -/
public theorem satDec_polyManyOneRed_chordalEdgeDeletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chordalEdgeDeletionDec := by
  refine ⟨_, (isPolyTime_reduceClique.comp isPolyTime_isToVc).comp polyConvertGraph, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique]
  simp only [Function.comp_apply, reduceClique]
  split
  · exact convertGraph_correct (by simp [cliqueBits])
  · exact convertGraph_correct rfl

end MetaMathlibExt.Complexity.NPComplete.ChordalEdgeDeletion
