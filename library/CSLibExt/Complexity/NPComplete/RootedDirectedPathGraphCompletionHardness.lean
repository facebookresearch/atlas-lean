/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumLinearArrangement
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameRows
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Count
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Interval.Finset.Fin
import MathlibExt.Combinatorics.SimpleGraph.TreeHelly
import MathlibExt.GameTheory.ExplorerDirectorPath

/-!
# SAT reduces to ROOTED DIRECTED PATH GRAPH COMPLETION

The reduction is from MINIMUM LINEAR ARRANGEMENT. The endpoints of the `m` edges of an arrangement
instance get new names below `N = 2 * m` (`rank`), so that isolated vertices are dropped even when
the binary vertex count is large. The graph of the new instance (`gadget`) has a clique of `N`
vertices and a clique of `N * N` slots. The slot `(p, j)` is joined to the vertex `p` and, when `p`
and `j` name the two ends of an edge, also to the vertex `j`.

The construction is a variant, derived here, of the reduction for chordal completions of
M. Yannakakis, *Computing the minimum fill-in is NP-complete*, SIAM Journal on Algebraic and
Discrete Methods 2 (1981), 77-79 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletion

open SimpleGraph

/-! ### Rooted directed path graphs -/

-- The walk of `d` steps up from the vertex `i` of a path graph.
private theorem exists_up {M : ℕ} (i d : ℕ) (h : i + d < M) :
    ∃ p : (pathGraph M).Walk ⟨i, by omega⟩ ⟨i + d, h⟩, p.IsPath ∧
      (∀ e ∈ p.darts, e.fst.val + 1 = e.snd.val) ∧
      ∀ x : Fin M, x ∈ p.support ↔ i ≤ x.val ∧ x.val ≤ i + d := by
  induction d with
  | zero => exact ⟨.nil, .nil, by simp, fun x => by simp [Fin.ext_iff]; omega⟩
  | succ d ih =>
    obtain ⟨p, hp, hd, hs⟩ := ih (by omega)
    have ha : (pathGraph M).Adj ⟨i + d, by omega⟩ ⟨i + (d + 1), h⟩ :=
      pathGraph_adj.mpr (Or.inl rfl)
    refine ⟨p.concat ha, hp.concat (fun hm => ?_) ha, fun e he => ?_, fun x => ?_⟩
    · have := (hs _).mp hm
      simp at this
    · rw [Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hd e he
      · rfl
    · rw [Walk.support_concat, List.mem_append, hs, List.mem_singleton, Fin.ext_iff]
      simp only
      omega

-- An interval graph is a rooted directed path graph, over a path rooted at its first vertex.
private theorem isRootedDirectedPathGraph_of_intervals {n M : ℕ} {H : SimpleGraph (Fin n)}
    (lo hi : Fin n → Fin (M + 1)) (hle : ∀ v, lo v ≤ hi v)
    (hH : ∀ u v, u ≠ v → (H.Adj u v ↔ lo u ≤ hi v ∧ lo v ≤ hi u)) :
    IsRootedDirectedPathGraph H := by
  refine ⟨M + 1, pathGraph (M + 1), 0, isTree_pathGraph_add_one M,
    fun v => Finset.Icc (lo v) (hi v), fun v => ?_, fun u v huv => ?_⟩
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp (hle v))
    obtain ⟨p, hp, hdart, hs⟩ := exists_up (M := M + 1) (lo v).val d (hd ▸ (hi v).isLt)
    refine ⟨_, _, p, hp, fun e he => ?_, ?_⟩
    · have := hdart e he
      simp only [MathlibExt.GameTheory.ExplorerDirectorPath.path_distance, Nat.dist, Fin.val_zero]
      omega
    · ext x
      rw [List.mem_toFinset, hs, Finset.mem_Icc, Fin.le_def, Fin.le_def, hd]
  · rw [hH u v huv]
    constructor
    · rintro ⟨h₁, h₂⟩
      rcases le_total (lo u) (lo v) with h | h
      · exact ⟨lo v, by simp [h, h₂, hle v]⟩
      · exact ⟨lo u, by simp [h, h₁, hle u]⟩
    · rintro ⟨x, hx⟩
      simp only [Finset.mem_inter, Finset.mem_Icc] at hx
      exact ⟨hx.1.1.trans hx.2.2, hx.2.1.trans hx.1.2⟩

-- A cycle on four vertices of a rooted directed path graph has a chord.
private theorem IsRootedDirectedPathGraph.chord {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : IsRootedDirectedPathGraph H) {a b c d : Fin n} (hab : H.Adj a b) (hbc : H.Adj b c)
    (hcd : H.Adj c d) (hda : H.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) :
    H.Adj a c ∨ H.Adj b d := by
  obtain ⟨m, T, r, hT, P, hP, hadj⟩ := hH
  let S (v : Fin n) : Set (Fin m) := {x | x ∈ P v}
  have hS (v : Fin n) : (T.induce (S v)).Connected := by
    obtain ⟨x, y, p, -, -, hp⟩ := hP v
    have h : S v = {x | x ∈ p.support} := by
      ext z
      simp [S, ← hp]
    exact h ▸ p.connected_induce_support
  have meet {u v : Fin n} (h : H.Adj u v) : (S u ∩ S v).Nonempty := by
    obtain ⟨x, hx⟩ := (hadj u v h.ne).mp h
    exact ⟨x, Finset.mem_inter.mp hx⟩
  obtain ⟨x₁, a₁, b₁⟩ := meet hab
  obtain ⟨x₂, b₂, c₂⟩ := meet hbc
  obtain ⟨x₃, c₃, d₃⟩ := meet hcd
  obtain ⟨t, ht⟩ := hT.exists_forall_mem_of_pairwise_inter_nonempty
    {S b, S a ∪ S d, S c ∪ S d} (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hS b, induce_union_connected (hS a).preconnected (hS d).preconnected (meet hda.symm),
        induce_union_connected (hS c).preconnected (hS d).preconnected (meet hcd)⟩) (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨⟨x₁, b₁, b₁⟩, ⟨x₁, b₁, .inl a₁⟩, ⟨x₂, b₂, .inl c₂⟩⟩,
        ⟨⟨x₁, .inl a₁, b₁⟩, ⟨x₁, .inl a₁, .inl a₁⟩, ⟨x₃, .inr d₃, .inr d₃⟩⟩,
        ⟨⟨x₂, .inl c₂, b₂⟩, ⟨x₃, .inr d₃, .inr d₃⟩, ⟨x₂, .inl c₂, .inl c₂⟩⟩⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at ht
  obtain ⟨hb, ha | hd, hc | hd'⟩ := ht
  · exact Or.inl ((hadj a c hac).mpr ⟨t, Finset.mem_inter.mpr ⟨ha, hc⟩⟩)
  · exact Or.inr ((hadj b d hbd).mpr ⟨t, Finset.mem_inter.mpr ⟨hb, hd'⟩⟩)
  all_goals exact Or.inr ((hadj b d hbd).mpr ⟨t, Finset.mem_inter.mpr ⟨hb, hd⟩⟩)

/-! ### The gadget graph -/

section Gadget

open Finset

private abbrev Edges := List (ℕ × ℕ)

variable {N B : ℕ} {D : Edges}

-- The numbers below `N` form the first clique, and `N + (j + N * p)` is the slot `(p, j)`. A pair
-- `a < b` with `a` in the first clique and `b` a slot `(p, j)` is an edge when `a = p`, or when
-- `a = j` and the list `D` of arcs contains `(p, j)`.
private def joined (N : ℕ) (D : Edges) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < e.2) && (decide (e.2 < N) || decide (N ≤ e.1) || decide (e.1 = (e.2 - N) / N) ||
    (decide (e.1 = (e.2 - N) % N) && decide (((e.2 - N) / N, (e.2 - N) % N) ∈ D)))

private def gadget (N : ℕ) (D : Edges) (B : ℕ) : RootedDirectedPathGraphCompletionInstance :=
  (N + N * N, (List.range (N + N * N) ×ˢ List.range (N + N * N)).filter (joined N D), B)

private theorem mem_gadget {e : ℕ × ℕ} : e ∈ (gadget N D B).2.1 ↔
    (e.1 < N + N * N ∧ e.2 < N + N * N) ∧ joined N D e = true := by
  rw [gadget, List.mem_filter, List.mem_product, List.mem_range, List.mem_range]

private theorem lt_of_joined {e : ℕ × ℕ} (h : joined N D e = true) : e.1 < e.2 := by
  simp only [joined, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem gadget_wellFormed : WellFormed (gadget N D B) := by
  refine ⟨(List.nodup_range.product List.nodup_range).filter _, fun e he => ?_⟩
  obtain ⟨hr, hj⟩ := mem_gadget.mp he
  exact ⟨hr.1, hr.2, (lt_of_joined hj).ne,
    fun h => (lt_of_joined hj).asymm (lt_of_joined (mem_gadget.mp h).2)⟩

private theorem gadget_adj {u v : Fin (N + N * N)} (h : u.val < v.val) :
    (Graph (gadget N D B)).Adj u v ↔ joined N D (u, v) = true := by
  change u ≠ v ∧ ((u.val, v.val) ∈ (gadget N D B).2.1 ∨ (v.val, u.val) ∈ (gadget N D B).2.1) ↔ _
  rw [mem_gadget, mem_gadget]
  have hne : u ≠ v := fun he => h.ne (congrArg Fin.val he)
  have hr : joined N D (v.val, u.val) ≠ true := fun he => h.asymm (lt_of_joined he)
  have hu := u.isLt
  have hv := v.isLt
  tauto

-- The vertices of the first clique.
private def vert (a : Fin N) : Fin (N + N * N) := Fin.castAdd (N * N) a

-- The vertices of the second clique.
private def slot (x : Fin N × Fin N) : Fin (N + N * N) := Fin.natAdd N (finProdFinEquiv x)

private theorem vert_injective : Function.Injective (vert (N := N)) := Fin.castAdd_injective _ _

private theorem slot_injective : Function.Injective (slot (N := N)) :=
  (Fin.natAdd_injective _ _).comp finProdFinEquiv.injective

private theorem vert_lt_slot (a : Fin N) (x : Fin N × Fin N) : (vert a).val < (slot x).val := by
  simp only [vert, slot, Fin.val_castAdd, Fin.val_natAdd]
  omega

private theorem vert_ne_slot (a : Fin N) (x : Fin N × Fin N) : vert a ≠ slot x :=
  fun h => (vert_lt_slot a x).ne (congrArg Fin.val h)

@[elab_as_elim]
private theorem gadget_cases {P : Fin (N + N * N) → Prop} (hv : ∀ a, P (vert a))
    (hs : ∀ x, P (slot x)) (v : Fin (N + N * N)) : P v := by
  refine Fin.addCases hv (fun i => ?_) v
  obtain ⟨x, rfl⟩ := finProdFinEquiv.surjective i
  exact hs x

private theorem adj_vert_vert {a c : Fin N} (h : a ≠ c) :
    (Graph (gadget N D B)).Adj (vert a) (vert c) := by
  wlog hac : a.val < c.val generalizing a c
  · exact (this h.symm (by omega)).symm
  rw [gadget_adj hac]
  simp [joined, vert, hac]

private theorem adj_slot_slot {x y : Fin N × Fin N} (h : x ≠ y) :
    (Graph (gadget N D B)).Adj (slot x) (slot y) := by
  have hv : (slot x).val ≠ (slot y).val := fun he => h (slot_injective (Fin.ext he))
  wlog hxy : (slot x).val < (slot y).val generalizing x y
  · exact (this h.symm hv.symm (by omega)).symm
  rw [gadget_adj hxy]
  simp only [joined, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨hxy, Or.inl (Or.inl (Or.inr (by simp [slot])))⟩

private theorem adj_vert_slot {a : Fin N} {x : Fin N × Fin N} :
    (Graph (gadget N D B)).Adj (vert a) (slot x) ↔
      a = x.1 ∨ a = x.2 ∧ ((x.1 : ℕ), (x.2 : ℕ)) ∈ D := by
  have hq : (N + (x.2.val + N * x.1.val) - N) / N = x.1 := by
    rw [Nat.add_sub_cancel_left, Nat.add_mul_div_left _ _ a.pos, Nat.div_eq_of_lt x.2.isLt,
      Nat.zero_add]
  have hr : (N + (x.2.val + N * x.1.val) - N) % N = x.2 := by
    rw [Nat.add_sub_cancel_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2.isLt]
  have hlt := vert_lt_slot a x
  rw [gadget_adj hlt]
  simp only [joined, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  simp only [vert, slot, Fin.val_castAdd, Fin.val_natAdd, finProdFinEquiv_apply_val, hq, hr,
    Fin.ext_iff] at hlt ⊢
  have h₁ : ¬N + (x.2.val + N * x.1.val) < N := by omega
  have h₂ : ¬N ≤ a.val := by omega
  simp [hlt, h₁, h₂]

/-! ### Counting the edges between the cliques -/

-- The number of neighbors of a slot in the first clique.
open scoped Classical in
private noncomputable def slotDegree (H : SimpleGraph (Fin (N + N * N))) (x : Fin N × Fin N) : ℕ :=
  #{a : Fin N | H.Adj (vert a) (slot x)}

-- A sum over the slots whose pair is an arc is a sum over the arcs.
private theorem sum_arcs (hd : D.Nodup) (hb : ∀ e ∈ D, e.1 < N ∧ e.2 < N) (F : ℕ × ℕ → ℕ) :
    (∑ x : Fin N × Fin N, if ((x.1 : ℕ), (x.2 : ℕ)) ∈ D then F (x.1, x.2) else 0) =
      (D.map F).sum := by
  rw [← List.sum_toFinset _ hd, ← sum_filter]
  refine sum_bij (fun x _ => ((x.1 : ℕ), (x.2 : ℕ))) (fun x hx => ?_) (fun x _ y _ h => ?_)
    (fun e he => ?_) fun _ _ => rfl
  · exact List.mem_toFinset.mpr (mem_filter.mp hx).2
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)
  · have he := List.mem_toFinset.mp he
    exact ⟨(⟨e.1, (hb e he).1⟩, ⟨e.2, (hb e he).2⟩), mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩

-- All edges added to the gadget join the two cliques.
open scoped Classical in
private theorem ncard_added (H : SimpleGraph (Fin (N + N * N))) :
    (H.edgeSet \ (Graph (gadget N D B)).edgeSet).ncard = ∑ x : Fin N × Fin N,
      #{a : Fin N | H.Adj (vert a) (slot x) ∧ ¬(Graph (gadget N D B)).Adj (vert a) (slot x)} := by
  let G := Graph (gadget N D B)
  let S : Finset ((Fin N × Fin N) × Fin N) :=
    {p | H.Adj (vert p.2) (slot p.1) ∧ ¬G.Adj (vert p.2) (slot p.1)}
  let f (p : (Fin N × Fin N) × Fin N) : Sym2 (Fin (N + N * N)) := s(vert p.2, slot p.1)
  have hf : Function.Injective f := by
    rintro ⟨x, a⟩ ⟨y, c⟩ h
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
    · exact Prod.ext (slot_injective h₂) (vert_injective h₁)
    · exact (vert_ne_slot _ _ h₁).elim
  have himg : H.edgeSet \ G.edgeSet = f '' S := by
    ext e
    induction e using Sym2.ind with | h u v => ?_
    simp only [Set.mem_image, SetLike.mem_coe, S, mem_filter, mem_univ, true_and, f]
    constructor
    · rintro ⟨h, hn⟩
      cases u using gadget_cases with
      | hv a =>
        cases v using gadget_cases with
        | hv c => exact (hn (adj_vert_vert fun he => h.ne (congrArg vert he))).elim
        | hs x => exact ⟨(x, a), ⟨h, hn⟩, rfl⟩
      | hs x =>
        cases v using gadget_cases with
        | hv a => exact ⟨(x, a), ⟨h.symm, fun h' => hn h'.symm⟩, Sym2.eq_swap⟩
        | hs y => exact (hn (adj_slot_slot fun he => h.ne (congrArg slot he))).elim
    · rintro ⟨p, ⟨h, hn⟩, he⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h, hn⟩
      · exact ⟨h.symm, fun h' => hn h'.symm⟩
  rw [show H.edgeSet \ (Graph (gadget N D B)).edgeSet = f '' S from himg,
    Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => (card_filter _ _).symm

private theorem sum_slotDegree (hd : D.Nodup) (hb : ∀ e ∈ D, e.1 < N ∧ e.2 < N)
    (hne : ∀ e ∈ D, e.1 ≠ e.2) {H : SimpleGraph (Fin (N + N * N))}
    (hG : Graph (gadget N D B) ≤ H) : ∑ x : Fin N × Fin N, slotDegree H x =
      N * N + D.length + (H.edgeSet \ (Graph (gadget N D B)).edgeSet).ncard := by
  classical
  have h₁ (x : Fin N × Fin N) : slotDegree (Graph (gadget N D B)) x =
      1 + if ((x.1 : ℕ), (x.2 : ℕ)) ∈ D then 1 else 0 := by
    simp only [slotDegree, adj_vert_slot]
    split_ifs with h
    · have hx : x.1 ≠ x.2 := fun he => hne _ h (congrArg Fin.val he)
      exact (congrArg card (by ext a; simp [h])).trans (card_pair hx)
    · exact (congrArg card (by ext a; simp [h])).trans (card_singleton x.1)
  have h₂ : N * N + D.length = ∑ x : Fin N × Fin N, slotDegree (Graph (gadget N D B)) x := by
    have h := sum_arcs hd hb fun _ => 1
    simp only [h₁, sum_add_distrib, h]
    simp
  rw [ncard_added, h₂, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [slotDegree]
  rw [← card_filter_add_card_filter_not fun a => (Graph (gadget N D B)).Adj (vert a) (slot x),
    filter_filter, filter_filter]
  congr 2
  exact filter_congr fun a _ => and_iff_right_of_imp fun h => hG h

/-! ### Completions of the gadget and orders of the first clique -/

-- The last position of a neighbor of a slot in the gadget.
private def lastPos (D : Edges) (pos : Equiv.Perm (Fin N)) (x : Fin N × Fin N) : ℕ :=
  pos x.1 + if ((x.1 : ℕ), (x.2 : ℕ)) ∈ D then (pos x.2 : ℕ) - pos x.1 else 0

private theorem sum_lastPos (pos : Equiv.Perm (Fin N)) :
    ∑ x : Fin N × Fin N, (lastPos D pos x + 1) = N * (∑ t ∈ range N, (t + 1)) +
      ∑ x : Fin N × Fin N, if ((x.1 : ℕ), (x.2 : ℕ)) ∈ D then (pos x.2 : ℕ) - pos x.1 else 0 := by
  have h : ∑ x : Fin N × Fin N, ((pos x.1 : ℕ) + 1) = N * (∑ t ∈ range N, (t + 1)) := by
    rw [Fintype.sum_prod_type, sum_range, mul_sum,
      ← Equiv.sum_comp pos fun t : Fin N => N * ((t : ℕ) + 1)]
    simp
  rw [← h, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [lastPos]; omega

private theorem lastPos_lt (pos : Equiv.Perm (Fin N)) (x : Fin N × Fin N) :
    lastPos D pos x < N := by
  have h₁ := (pos x.1).isLt
  have h₂ := (pos x.2).isLt
  rw [lastPos]
  split_ifs <;> omega

-- Every order of the first clique gives a completion by a rooted directed path graph, in which a
-- slot is joined to the vertices up to the last position of its neighbors in the gadget.
private theorem exists_completion (pos : Equiv.Perm (Fin N)) : ∃ H, Graph (gadget N D B) ≤ H ∧
    IsRootedDirectedPathGraph H ∧ ∀ x, slotDegree H x = lastPos D pos x + 1 := by
  let lo : Fin (N + N * N) → Fin (N + 1 + 1) := Fin.addCases (fun a => (pos a).castSucc.succ) 0
  let hi : Fin (N + N * N) → Fin (N + 1 + 1) := Fin.addCases (fun _ => Fin.last _)
    fun i => ⟨lastPos D pos (finProdFinEquiv.symm i) + 1, by
      have := lastPos_lt (D := D) pos (finProdFinEquiv.symm i)
      omega⟩
  have lo_vert (a : Fin N) : (lo (vert a)).val = pos a + 1 := by simp [lo, vert]
  have lo_slot (x : Fin N × Fin N) : (lo (slot x)).val = 0 := by simp [lo, slot]
  have hi_vert (a : Fin N) : (hi (vert a)).val = N + 1 := by simp [hi, vert]
  have hi_slot (x : Fin N × Fin N) : (hi (slot x)).val = lastPos D pos x + 1 := by
    simp only [hi, slot, Fin.addCases_right, Equiv.symm_apply_apply]
  let H : SimpleGraph (Fin (N + N * N)) :=
    { Adj := fun u v => u ≠ v ∧ lo u ≤ hi v ∧ lo v ≤ hi u
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  have cross (a : Fin N) (x : Fin N × Fin N) :
      H.Adj (vert a) (slot x) ↔ (pos a : ℕ) ≤ lastPos D pos x := by
    change vert a ≠ slot x ∧ lo (vert a) ≤ hi (slot x) ∧ lo (slot x) ≤ hi (vert a) ↔ _
    rw [Fin.le_def, Fin.le_def, lo_vert, lo_slot, hi_vert, hi_slot]
    simp [vert_ne_slot a x]
  have side {a : Fin N} {x : Fin N × Fin N} (h : (Graph (gadget N D B)).Adj (vert a) (slot x)) :
      H.Adj (vert a) (slot x) := by
    rw [cross, lastPos]
    rcases adj_vert_slot.mp h with rfl | ⟨rfl, hx⟩
    · omega
    · rw [ite_eq_left hx]
      omega
  refine ⟨H, fun u v h => ?_, isRootedDirectedPathGraph_of_intervals lo hi (fun v => ?_)
    fun u v huv => ⟨fun h => h.2, fun h => ⟨huv, h⟩⟩, fun x => ?_⟩
  · cases u using gadget_cases with
    | hv a =>
      cases v using gadget_cases with
      | hv c => refine ⟨h.ne, ?_, ?_⟩ <;> rw [Fin.le_def, lo_vert, hi_vert] <;> omega
      | hs x => exact side h
    | hs x =>
      cases v using gadget_cases with
      | hv a => exact (side h.symm).symm
      | hs y => refine ⟨h.ne, ?_, ?_⟩ <;> rw [Fin.le_def, lo_slot] <;> omega
  · cases v using gadget_cases with
    | hv a => rw [Fin.le_def, lo_vert, hi_vert]; omega
    | hs x => rw [Fin.le_def, lo_slot]; omega
  · simp only [slotDegree, cross]
    rw [← Fin.card_Iic (⟨lastPos D pos x, lastPos_lt pos x⟩ : Fin N), ← card_map pos.toEmbedding]
    congr 1
    ext t
    simp only [mem_map_equiv, mem_filter, mem_univ, true_and, mem_Iic, Equiv.apply_symm_apply,
      Fin.le_def]

-- In every completion by a rooted directed path graph, some order of the first clique has at least
-- as many vertices joined to each slot.
private theorem exists_positions {H : SimpleGraph (Fin (N + N * N))}
    (hG : Graph (gadget N D B) ≤ H) (hH : IsRootedDirectedPathGraph H) :
    ∃ pos : Equiv.Perm (Fin N), ∀ x, lastPos D pos x + 1 ≤ slotDegree H x := by
  classical
  let S (a : Fin N) : Finset (Fin N × Fin N) := {x | H.Adj (vert a) (slot x)}
  have hS {a : Fin N} {x : Fin N × Fin N} : x ∈ S a ↔ H.Adj (vert a) (slot x) := by simp [S]
  have nested (a c : Fin N) : S a ⊆ S c ∨ S c ⊆ S a := by
    by_contra h
    rw [not_or, not_subset, not_subset] at h
    obtain ⟨⟨x, hxa, hxc⟩, y, hyc, hya⟩ := h
    rw [hS] at hxa hxc hyc hya
    have hac : a ≠ c := by rintro rfl; exact hxc hxa
    have hxy : x ≠ y := by rintro rfl; exact hya hxa
    rcases hH.chord hxa (hG (adj_slot_slot hxy)) hyc.symm (hG (adj_vert_vert hac.symm))
      (vert_ne_slot a y) (vert_ne_slot c x).symm with h | h
    · exact hya h
    · exact hxc h.symm
  -- Order the first clique by decreasing number of slots joined to a vertex.
  let pos : Equiv.Perm (Fin N) := (Tuple.sortDesc fun a => #(S a)).symm
  have mono {a c : Fin N} (h : pos a ≤ pos c) : S c ⊆ S a := by
    have hc := Tuple.antitone_sortDesc (fun a => #(S a)) h
    simp only [Function.comp_apply, pos, Equiv.apply_symm_apply] at hc
    rcases nested a c with h | h
    · exact (eq_of_subset_of_card_le h hc).ge
    · exact h
  have key {v : Fin N} {x : Fin N × Fin N} (h : (Graph (gadget N D B)).Adj (vert v) (slot x)) :
      (pos v : ℕ) + 1 ≤ slotDegree H x := by
    rw [← Fin.card_Iic, ← card_map pos.symm.toEmbedding]
    refine card_le_card fun a ha => ?_
    rw [mem_map_equiv, Equiv.symm_symm, mem_Iic] at ha
    exact mem_filter.mpr ⟨mem_univ _, hS.mp (mono ha (hS.mpr (hG h)))⟩
  refine ⟨pos, fun x => ?_⟩
  have h₁ := key (adj_vert_slot.mpr (Or.inl rfl) : (Graph (gadget N D B)).Adj (vert x.1) (slot x))
  rw [lastPos]
  split_ifs with h
  · have h₂ := key (adj_vert_slot.mpr (Or.inr ⟨rfl, h⟩))
    omega
  · exact h₁

private theorem sum_positions (m : ℕ) : ∑ t ∈ range (2 * m), (t + 1) = m * (2 * m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih]
    ring

private theorem gadget_feasible_iff {m K : ℕ} (hN : N = 2 * m) (hl : D.length = N) (hd : D.Nodup)
    (hb : ∀ e ∈ D, e.1 < N ∧ e.2 < N) (hne : ∀ e ∈ D, e.1 ≠ e.2) :
    RootedDirectedPathGraphCompletionFeasible (gadget N D (K + N * (N + 1) * (m - 1))) ↔
      ∃ pos : Equiv.Perm (Fin N), (∑ x : Fin N × Fin N,
        if ((x.1 : ℕ), (x.2 : ℕ)) ∈ D then (pos x.2 : ℕ) - pos x.1 else 0) ≤ K := by
  have hsum : N * (∑ t ∈ range N, (t + 1)) = N * N + N + N * (N + 1) * (m - 1) := by
    subst hN
    rw [sum_positions]
    cases m with
    | zero => rfl
    | succ m => rw [Nat.add_sub_cancel]; ring
  constructor
  · rintro ⟨(H : SimpleGraph (Fin (N + N * N))), hG, hc, hH⟩
    obtain ⟨pos, hp⟩ := exists_positions hG hH
    have h := (sum_le_sum fun x (_ : x ∈ univ) => hp x).trans
      ((sum_slotDegree hd hb hne hG).le.trans (Nat.add_le_add_left hc _))
    change _ ≤ _ + (K + N * (N + 1) * (m - 1)) at h
    rw [sum_lastPos, hsum, hl] at h
    exact ⟨pos, by omega⟩
  · rintro ⟨pos, hp⟩
    obtain ⟨H, hG, hH, hc⟩ := exists_completion (D := D) (B := K + N * (N + 1) * (m - 1)) pos
    have h := sum_slotDegree hd hb hne hG
    simp only [hc] at h
    rw [sum_lastPos, hsum, hl] at h
    refine ⟨H, hG, Nat.le_of_add_le_add_left (a := N * N + N) (h.symm.le.trans ?_), hH⟩
    change _ ≤ _ + (K + N * (N + 1) * (m - 1))
    omega

end Gadget

/-! ### Renaming the vertices of an arrangement instance -/

section Arrangement

open Finset
open MinimumLinearArrangement (MinimumLinearArrangementInstance MinimumLinearArrangementFeasible)

-- The position of the number `a` in an order of the numbers below `N`.
private def place {N : ℕ} (pos : Equiv.Perm (Fin N)) (a : ℕ) : ℕ :=
  if h : a < N then pos ⟨a, h⟩ else 0

private theorem place_of_lt {N a : ℕ} (pos : Equiv.Perm (Fin N)) (h : a < N) :
    place pos a = pos ⟨a, h⟩ := dite_eq_left h

-- Distinct positions `f` of the entries of a list, renamed by `g`, extend to an order of all names
-- in which no distance is larger.
private theorem exists_order {m : ℕ} {l : List ℕ} {f g : ℕ → ℕ} (hf : Set.InjOn f {a | a ∈ l})
    (hg : Set.InjOn g {a | a ∈ l}) (hlt : ∀ a ∈ l, g a < m) : ∃ pos : Equiv.Perm (Fin m),
      ∀ a ∈ l, ∀ b ∈ l, Nat.dist (place pos (g a)) (place pos (g b)) ≤ Nat.dist (f a) (f b) := by
  let S := l.toFinset.image f
  let r (a : ℕ) : ℕ := Nat.count (· ∈ S) (f a)
  have hS {a : ℕ} (ha : a ∈ l) : f a ∈ S := mem_image_of_mem f (List.mem_toFinset.mpr ha)
  have hr (a : ℕ) (ha : a ∈ l) : r a < m := by
    have hfin : (Set.ofPred (· ∈ S)).Finite := S.finite_toSet
    have h₁ : hfin.toFinset ⊆ S := fun b hb => hfin.mem_toFinset.mp hb
    have h₂ : #l.toFinset ≤ #(range m) := card_le_card_of_injOn g
      (fun b hb => mem_range.mpr (hlt b (List.mem_toFinset.mp hb))) (by simpa using hg)
    rw [card_range] at h₂
    exact (Nat.count_lt_card hfin (hS ha)).trans_le
      ((card_le_card h₁).trans (card_image_le.trans h₂))
  obtain ⟨pos, hpos⟩ := Equiv.Perm.exists_extending_pair
    (fun a : l.toFinset => (⟨g a, hlt a (List.mem_toFinset.mp a.2)⟩ : Fin m))
    (fun a : l.toFinset => (⟨r a, hr a (List.mem_toFinset.mp a.2)⟩ : Fin m))
    (fun a b h => Subtype.ext (hg (List.mem_toFinset.mp a.2) (List.mem_toFinset.mp b.2)
      (congrArg Fin.val h)))
    (fun a b h => Subtype.ext (hf (List.mem_toFinset.mp a.2) (List.mem_toFinset.mp b.2)
      (Nat.count_injective (hS (List.mem_toFinset.mp a.2)) (hS (List.mem_toFinset.mp b.2))
        (congrArg Fin.val h))))
  have hp {a : ℕ} (ha : a ∈ l) : place pos (g a) = r a := by
    rw [place_of_lt pos (hlt a ha)]
    exact congrArg Fin.val (hpos ⟨a, List.mem_toFinset.mpr ha⟩)
  have step {a b : ℕ} (h : f a ≤ f b) : r a ≤ r b ∧ r b ≤ r a + (f b - f a) := by
    have h₁ : r b = r a + Nat.count (fun k => f a + k ∈ S) (f b - f a) := by
      rw [← Nat.count_add, Nat.add_sub_cancel' h]
    have h₂ := Nat.count_le (p := fun k => f a + k ∈ S) (n := f b - f a)
    exact ⟨by omega, by omega⟩
  refine ⟨pos, fun a ha b hb => ?_⟩
  rw [hp ha, hp hb]
  unfold Nat.dist
  rcases le_total (f a) (f b) with h | h
  · have := step h
    omega
  · have := step h
    omega

-- Both orientations of the edges.
private def darts (E : Edges) : Edges := E ++ E.map Prod.swap

-- The endpoints of the edges, with multiplicity.
private def ends (E : Edges) : List ℕ := (darts E).map Prod.fst

private theorem mem_ends {E : Edges} {e : ℕ × ℕ} (he : e ∈ darts E) :
    e.1 ∈ ends E ∧ e.2 ∈ ends E := by
  refine ⟨List.mem_map_of_mem he, List.mem_map.mpr ⟨e.swap, ?_, rfl⟩⟩
  rcases List.mem_append.mp he with h | h
  · exact List.mem_append_right _ (List.mem_map_of_mem h)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    exact List.mem_append_left _ hd

-- An arrangement instance is feasible when some order of the new names has cost at most `K`, and
-- only then.
private theorem arrangement_iff {n N K : ℕ} {E : Edges} (hE : ∀ a ∈ ends E, a < n) {r : ℕ → ℕ}
    (hr : Set.InjOn r {a | a ∈ ends E}) (hlt : ∀ a ∈ ends E, r a < N) :
    MinimumLinearArrangementFeasible (n, E, K) ↔ ∃ pos : Equiv.Perm (Fin N),
      (E.map fun e => Nat.dist (place pos (r e.1)) (place pos (r e.2))).sum ≤ K := by
  constructor
  · rintro ⟨l, hl, hc⟩
    have hm {a : ℕ} (ha : a ∈ ends E) : a ∈ l := hl.mem_iff.mpr (List.mem_range.mpr (hE a ha))
    obtain ⟨pos, hp⟩ := exists_order (f := l.idxOf)
      (fun a ha b _ h => (List.idxOf_inj (hm ha)).mp h) hr hlt
    refine ⟨pos, (List.sum_le_sum fun e he => ?_).trans hc⟩
    obtain ⟨h₁, h₂⟩ := mem_ends (List.mem_append_left _ he)
    exact hp _ h₁ _ h₂
  · rintro ⟨pos, hc⟩
    obtain ⟨ord, ho⟩ := exists_order (f := fun a => place pos (r a)) (g := id) (m := n)
      (fun a ha b hb h => hr ha hb (by
        simp only [place_of_lt pos (hlt a ha), place_of_lt pos (hlt b hb)] at h
        exact congrArg Fin.val (pos.injective (Fin.ext h))))
      Function.injective_id.injOn hE
    let l := List.ofFn fun i => (ord.symm i : ℕ)
    have hl : l.Perm (List.range n) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr
        (Fin.val_injective.comp ord.symm.injective)) List.nodup_range).mpr fun a => ?_
      rw [List.mem_ofFn, List.mem_range]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (ord.symm i).isLt, fun ha => ⟨ord ⟨a, ha⟩, by simp⟩⟩
    have hi {a : ℕ} (ha : a ∈ ends E) : l.idxOf a = place ord a := by
      have h := (hl.nodup_iff.mpr List.nodup_range).idxOf_getElem (ord ⟨a, hE a ha⟩) (by simp [l])
      simpa [l, place_of_lt ord (hE a ha)] using h
    refine ⟨l, hl, (List.sum_le_sum fun e he => ?_).trans hc⟩
    obtain ⟨h₁, h₂⟩ := mem_ends (List.mem_append_left _ he)
    rw [hi h₁, hi h₂]
    exact ho _ h₁ _ h₂

/-! ### The reduction -/

-- The new name of a vertex: the number of smaller endpoints, counted with multiplicity.
private def rank (E : Edges) (a : ℕ) : ℕ := ((ends E).filter fun b => decide (b < a)).length

private theorem rank_lt_rank {E : Edges} {a b : ℕ} (ha : a ∈ ends E) (h : a < b) :
    rank E a < rank E b := by
  have he : (ends E).filter (fun c => decide (c < a)) =
      ((ends E).filter fun c => decide (c < b)).filter fun c => decide (c < a) := by
    rw [List.filter_filter]
    refine List.filter_congr fun c _ => ?_
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    omega
  rw [rank, he]
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true h⟩, by simp⟩

private theorem rank_injOn (E : Edges) : Set.InjOn (rank E) {a | a ∈ ends E} := by
  intro a ha b hb h
  rcases lt_trichotomy a b with h' | h' | h'
  · exact absurd h (rank_lt_rank ha h').ne
  · exact h'
  · exact absurd h (rank_lt_rank hb h').ne'

-- Both orientations of the edges, with the new names.
private def arcs (E : Edges) : Edges := (darts E).map fun e => (rank E e.1, rank E e.2)

private theorem length_arcs (E : Edges) : (arcs E).length = 2 * E.length := by
  simp [arcs, darts, two_mul]

private theorem rank_lt {E : Edges} {a : ℕ} (ha : a ∈ ends E) : rank E a < (arcs E).length := by
  have h : rank E a < (ends E).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨a, ha, by simp⟩
  simpa [ends, arcs] using h

private theorem sum_map_arcs (E : Edges) (F : ℕ × ℕ → ℕ) : ((arcs E).map F).sum =
    (E.map fun e => F (rank E e.1, rank E e.2) + F (rank E e.2, rank E e.1)).sum := by
  rw [arcs, darts, List.map_append, List.map_append, List.sum_append, List.map_map, List.map_map,
    List.map_map, List.sum_map_add]
  rfl

-- The endpoints are below `n` exactly when `n` has the largest possible rank.
private theorem rank_eq_length_iff {n : ℕ} {E : Edges} :
    rank E n = (arcs E).length ↔ ∀ a ∈ ends E, a < n := by
  rw [show (arcs E).length = (ends E).length by simp [arcs, ends], rank,
    List.length_filter_eq_length_iff]
  simp

-- The test that `target` makes.
private theorem wellFormed_iff {n K : ℕ} {E : Edges} :
    MinimumLinearArrangement.WellFormed (n, E, K) ↔
      rank E n = (arcs E).length ∧ (arcs E).Nodup := by
  have hd : (arcs E).Nodup ↔ (darts E).Nodup :=
    ⟨List.Nodup.of_map _, List.Nodup.map_on fun d hd e he h =>
      Prod.ext (rank_injOn E (mem_ends hd).1 (mem_ends he).1 (congrArg Prod.fst h))
        (rank_injOn E (mem_ends hd).2 (mem_ends he).2 (congrArg Prod.snd h))⟩
  rw [rank_eq_length_iff, hd, darts, List.nodup_append, List.nodup_map_iff Prod.swap_injective]
  constructor
  · refine fun hw => ⟨fun a ha => ?_, hw.1, hw.1, fun d hd e he h => ?_⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
      rcases List.mem_append.mp hd with h | h
      · exact (hw.2 d h).1
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
        exact (hw.2 c hc).2.1
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
      subst h
      exact (hw.2 c hc).2.2.2 hd
  · rintro ⟨hn, hd, -, hs⟩
    have no {e : ℕ × ℕ} (he : e ∈ E) : e.swap ∉ E := fun h =>
      hs _ h _ (List.mem_map_of_mem he) rfl
    refine ⟨hd, fun e he => ?_⟩
    obtain ⟨h₁, h₂⟩ := mem_ends (List.mem_append_left _ he)
    exact ⟨hn _ h₁, hn _ h₂, fun h => no he ((Prod.ext h.symm h : e.swap = e) ▸ he), no he⟩

private theorem gadget_arcs_feasible_iff {n K : ℕ} {E : Edges}
    (hw : MinimumLinearArrangement.WellFormed (n, E, K)) :
    RootedDirectedPathGraphCompletionFeasible (gadget (arcs E).length (arcs E)
      (K + (arcs E).length * ((arcs E).length + 1) * (E.length - 1))) ↔
      MinimumLinearArrangementFeasible (n, E, K) := by
  obtain ⟨hn, hd⟩ := wellFormed_iff.mp hw
  have hb : ∀ e ∈ arcs E, e.1 < (arcs E).length ∧ e.2 < (arcs E).length := fun e he => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    exact ⟨rank_lt (mem_ends hd).1, rank_lt (mem_ends hd).2⟩
  have hne : ∀ e ∈ arcs E, e.1 ≠ e.2 := fun e he h => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    have h := rank_injOn E (mem_ends hd).1 (mem_ends hd).2 h
    rcases List.mem_append.mp hd with h' | h'
    · exact (hw.2 d h').2.2.1 h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h'
      exact (hw.2 c hc).2.2.1 h.symm
  rw [gadget_feasible_iff (length_arcs E) rfl hd hb hne,
    arrangement_iff (rank_eq_length_iff.mp hn) (rank_injOn E) fun a ha => rank_lt ha]
  refine exists_congr fun pos => ?_
  have h := sum_arcs hd hb fun e => place pos e.2 - place pos e.1
  have h' (x : Fin (arcs E).length) : place pos x = pos x := place_of_lt pos x.isLt
  simp only [h'] at h
  rw [h, sum_map_arcs]
  exact iff_of_eq (congrArg (· ≤ K) (congrArg List.sum
    (List.map_congr_left fun e _ => Nat.add_comm _ _)))

-- The gadget of an arrangement instance, or a malformed instance if the arrangement instance is.
private def target (i : MinimumLinearArrangementInstance) :
    RootedDirectedPathGraphCompletionInstance :=
  if decide (rank i.2.1 i.1 = (arcs i.2.1).length) && decide (arcs i.2.1).Nodup then
    gadget (arcs i.2.1).length (arcs i.2.1)
      (i.2.2 + (arcs i.2.1).length * ((arcs i.2.1).length + 1) * (i.2.1.length - 1))
  else (0, [(0, 0)], 0)

private theorem target_correct (i : MinimumLinearArrangementInstance) :
    MinimumLinearArrangement.WellFormed i ∧ MinimumLinearArrangementFeasible i ↔
      WellFormed (target i) ∧ RootedDirectedPathGraphCompletionFeasible (target i) := by
  obtain ⟨n, E, K⟩ := i
  by_cases hw : MinimumLinearArrangement.WellFormed (n, E, K)
  · rw [target, ite_eq_left (by simpa using wellFormed_iff.mp hw), gadget_arcs_feasible_iff hw]
    exact and_congr_left' (iff_of_true hw gadget_wellFormed)
  · rw [target, ite_eq_right (by simpa using mt wellFormed_iff.mpr hw)]
    exact iff_of_false (fun h => hw h.1) fun h => by simpa [WellFormed] using h.1

end Arrangement

/-! ### Polynomial time -/

section Computation

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open PolyRaw (comp pair fst snd boolOp natEq natLt const)
open MinimumLinearArrangement (MinimumLinearArrangementInstance minimumLinearArrangementDec)

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem polyFilter {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).filter (p a) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if p a b then [b] else []) hl
    (hp.ite snd.singleton PolyRaw.nil)).congr fun a => ?_
  rw [← List.filterMap_eq_filter, List.filterMap_eq_flatMap_toList]
  exact List.flatMap_congr fun b _ => by cases h : p a b <;> simp [Option.guard, h]

private theorem polyProduct {l : α → List β} {m : α → List γ} (hl : PolyRaw l) (hm : PolyRaw m) :
    PolyRaw fun a => l a ×ˢ m a :=
  PolyRaw.listFlatMap (f := fun a b => (m a).map (Prod.mk b)) hl
    (PolyRaw.listMap (f := fun q c => (q.2, c)) (comp fst hm) (pair (comp fst snd) snd))

private theorem polyNodup : PolyRaw fun l : Edges => decide l.Nodup :=
  ⟨fun x => [FrameCount.countCheck false x [true, true]],
    polyBit ((StreamScan.polyPair polyId (KeyTheorems.PHCollapse.polyConst [true, true])).comp
      (FrameCount.isPolyTime_countCheck false)),
    fun l => congrArg ([·]) (FrameRows.countCheck_bitEncode l)⟩

private theorem polyMem : PolyRaw fun q : Edges × ℕ × ℕ => decide (q.2 ∈ q.1) := by
  have h := polyFilter (l := fun q : Edges × ℕ × ℕ => q.1)
    (p := fun q e => decide (e.1 = q.2.1) && decide (e.2 = q.2.2)) fst
    (boolOp Bool.and (comp (pair (comp snd fst) (comp fst (comp snd fst))) natEq)
      (comp (pair (comp snd snd) (comp fst (comp snd snd))) natEq))
  refine (comp (pair (const 0) (comp h PolyRaw.length)) natLt).congr fun q => ?_
  rw [Bool.eq_iff_iff]
  simp [List.length_pos_iff_exists_mem, Prod.exists]

private theorem polyDarts : PolyRaw darts :=
  PolyRaw.append PolyRaw.id (PolyRaw.listMap (h := fun E : Edges => E) (f := fun _ e => e.swap)
    PolyRaw.id (pair (comp snd snd) (comp snd fst)))

private theorem polyRank : PolyRaw fun q : Edges × ℕ => rank q.1 q.2 := by
  have he : PolyRaw ends := PolyRaw.listMap (f := fun _ (e : ℕ × ℕ) => e.1) polyDarts (comp snd fst)
  have h := polyFilter (l := fun q : Edges × ℕ => ends q.1) (p := fun q b => decide (b < q.2))
    (comp fst he) (comp (pair snd (comp fst snd)) natLt)
  exact comp h PolyRaw.length

private theorem polyArcs : PolyRaw arcs := by
  have h₁ := comp (pair (fst (α := Edges) (β := ℕ × ℕ)) (comp snd fst)) polyRank
  have h₂ := comp (pair (fst (α := Edges) (β := ℕ × ℕ)) (comp snd snd)) polyRank
  exact PolyRaw.listMap (f := fun E e => (rank E e.1, rank E e.2)) polyDarts (pair h₁ h₂)

private theorem polyJoined : PolyRaw fun q : Edges × ℕ × ℕ => joined q.1.length q.1 q.2 := by
  have sub : PolyRaw fun p : ℕ × ℕ => p.1 - p.2 := BinaryNatArith.natSub_raw
  have dv : PolyRaw fun p : ℕ × ℕ => p.1 / p.2 := BinaryNatArith.natDiv_raw
  have md : PolyRaw fun p : ℕ × ℕ => p.1 % p.2 := BinaryNatArith.natMod_raw
  have hN : PolyRaw fun q : Edges × ℕ × ℕ => q.1.length := comp fst PolyRaw.length
  have hu : PolyRaw fun q : Edges × ℕ × ℕ => q.2.1 := comp snd fst
  have hv : PolyRaw fun q : Edges × ℕ × ℕ => q.2.2 := comp snd snd
  have hs := comp (pair hv hN) sub
  have hp := comp (pair hs hN) dv
  have hj := comp (pair hs hN) md
  have hle := comp (pair hN (comp hu PolyRaw.succ)) natLt
  refine (boolOp Bool.and (comp (pair hu hv) natLt) (boolOp Bool.or (boolOp Bool.or
    (boolOp Bool.or (comp (pair hv hN) natLt) hle) (comp (pair hu hp) natEq))
      (boolOp Bool.and (comp (pair hu hj) natEq) (comp (pair fst (pair hp hj)) polyMem)))).congr
        fun q => ?_
  simp [joined]

private theorem polyTarget : PolyRaw target := by
  have add : PolyRaw fun p : ℕ × ℕ => p.1 + p.2 := BinaryNatArith.natAdd_raw
  have mul : PolyRaw fun p : ℕ × ℕ => p.1 * p.2 := BinaryNatArith.natMul_raw
  have sub : PolyRaw fun p : ℕ × ℕ => p.1 - p.2 := BinaryNatArith.natSub_raw
  have hE : PolyRaw fun i : MinimumLinearArrangementInstance => i.2.1 := comp snd fst
  have hD := comp hE polyArcs
  have hN := comp hD PolyRaw.length
  -- The vertex numbers are the positions in a list of the same length.
  have hv : PolyRaw fun i : MinimumLinearArrangementInstance =>
      List.range ((arcs i.2.1).length + (arcs i.2.1).length * (arcs i.2.1).length) :=
    (comp (PolyRaw.append (polyProduct (const [(0, 0)]) hD) (polyProduct hD hD))
      PolyRaw.rangeLength).congr fun i => by simp [List.length_product]
  have hedges := polyFilter (p := fun i : MinimumLinearArrangementInstance =>
    joined (arcs i.2.1).length (arcs i.2.1)) (polyProduct hv hv)
      (comp (pair (comp fst hD) snd) polyJoined)
  have hbound := comp (pair (comp snd snd) (comp (pair (comp (pair hN (comp hN PolyRaw.succ)) mul)
    (comp (pair (comp hE PolyRaw.length) (const 1)) sub)) mul)) add
  exact PolyRaw.ite (boolOp Bool.and (comp (pair (comp (pair hE fst) polyRank) hN) natEq)
    (comp hD polyNodup)) (pair (comp (pair hN (comp (pair hN hN) mul)) add)
      (pair hedges hbound)) (const _)

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := MinimumLinearArrangementInstance) x).elim (0, [(0, 0)], 0) target)

private theorem polyReduce : IsPolyTime reduce :=
  (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat))
    polyTarget (0, [(0, 0)], 0)).comp KeyTheorems.PHCollapse.polyEncode

private theorem reduce_correct (x : List Bool) :
    minimumLinearArrangementDec x = rootedDirectedPathGraphCompletionDec (reduce x) := by
  rw [Bool.eq_iff_iff]
  cases h : bitDecode (α := MinimumLinearArrangementInstance) x with
  | none =>
    simp [minimumLinearArrangementDec, reduce, rootedDirectedPathGraphCompletionDec, h, WellFormed]
  | some i =>
    simpa [minimumLinearArrangementDec, reduce, rootedDirectedPathGraphCompletionDec, h] using
      target_correct i

end Computation

/-- **SAT reduces to ROOTED DIRECTED PATH GRAPH COMPLETION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT36], comment (Gavril, 1977b).
-/
public theorem satDec_polyManyOneRed_rootedDirectedPathGraphCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec rootedDirectedPathGraphCompletionDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    MinimumLinearArrangement.satDec_polyManyOneRed_minimumLinearArrangement
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletion
