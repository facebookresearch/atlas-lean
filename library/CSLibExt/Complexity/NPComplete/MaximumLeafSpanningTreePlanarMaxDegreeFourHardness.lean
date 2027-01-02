/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFourDefs
public import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreePlanarMaxDegreeFourDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFourHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to MAXIMUM LEAF SPANNING TREE on planar graphs of maximum degree 4

This module proves `satDec_polyManyOneRed_maximumLeafSpanningTreePlanarMaxDegreeFour`.

The reduction starts from CONNECTED DOMINATING SET on planar graphs of maximum degree 4 and keeps
the graph. For `k < n`, a graph on `n` vertices has a spanning tree with at least `k` leaves
exactly when it has a connected dominating set of at most `n - k` vertices: the vertices outside
the set are leaves of a spanning tree, and any `k` leaves of a spanning tree can be left out.

This reduction is formalized here. For the underlying NP-hardness result: Garey and Johnson (1979),
[ND2]; Reich (2016).
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreePlanarMaxDegreeFour

open Cslib.Complexity Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open ConnectedDominatingSet (ConnectedDominatingSetInstance ConnectedDominatingSetFeasible)
open MaximumLeafSpanningTree (MaximumLeafSpanningTreeInstance MaximumLeafSpanningTreeFeasible)
open ConnectedDominatingSetPlanarMaxDegreeFour (connectedDominatingSetPlanarMaxDegreeFourDec
  satDec_polyManyOneRed_connectedDominatingSetPlanarMaxDegreeFour)

variable {n k : ℕ} {es : List (ℕ × ℕ)}

private theorem adj_iff {u v : Fin n} : (edgeGraph n es).Adj u v ↔
    u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) := by
  rw [edgeGraph, SimpleGraph.fromRel_adj]

/-! ### Spanning trees with many leaves and connected dominating sets -/

-- The vertices outside a connected dominating set are leaves of some spanning tree: join each of
-- them to a vertex of the set, and each vertex of the set to one that is closer to a root `r`.
private theorem feasible_of_connected {S : Finset (Fin n)} (hes : es.Nodup)
    (hS : ((edgeGraph n es).induce (S : Set (Fin n))).Connected)
    (hdom : ∀ v, v ∈ S ∨ ∃ u ∈ S, (edgeGraph n es).Adj u v) (hk : S.card + k ≤ n) :
    MaximumLeafSpanningTreeFeasible (n, es, k) := by
  classical
  obtain ⟨r, hr⟩ := hS.nonempty
  -- Every vertex except the root `r` has a parent in `S`, of smaller rank.
  have hpar : ∃ rk : Fin n → ℕ, ∀ v, v ≠ r →
      ∃ p ∈ S, (edgeGraph n es).Adj v p ∧ rk p < rk v := by
    let d : Fin n → ℕ := fun v => if h : v ∈ S then
      ((edgeGraph n es).induce (S : Set (Fin n))).dist ⟨r, hr⟩ ⟨v, h⟩ else 0
    refine ⟨fun v => if v ∈ S then d v else Finset.univ.sup d + 1, fun v hv => ?_⟩
    by_cases h : v ∈ S
    · obtain ⟨⟨p, hp⟩, hadj, hdist⟩ := SimpleGraph.exists_parent hS (s := ⟨r, hr⟩) (v := ⟨v, h⟩)
        fun he => hv (congrArg Subtype.val he)
      have hp : p ∈ S := hp
      exact ⟨p, hp, hadj, by simpa [h, hp, d] using Nat.lt_of_succ_le hdist.le⟩
    · obtain ⟨p, hp, hadj⟩ := (hdom v).resolve_left h
      refine ⟨p, hp, hadj.symm, ?_⟩
      simp only [h, hp, ↓reduceIte]
      exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ p))
  obtain ⟨rk, hpar⟩ := hpar
  choose! par hparS hadj hrk using hpar
  -- The tree consists of the entries of `es` that join a vertex `v ≠ r` to its parent.
  let f : Fin n → ℕ × ℕ := fun v => if ((v : ℕ), (par v : ℕ)) ∈ es then (v, par v) else (par v, v)
  have hf : ∀ v, f v = ((v : ℕ), (par v : ℕ)) ∨ f v = ((par v : ℕ), (v : ℕ)) := fun v => by
    simp only [f]
    split_ifs <;> simp
  have hends : ∀ v w : Fin n, (f w).1 = v ∨ (f w).2 = v ↔ v = w ∨ v = par w := fun v w => by
    rcases hf w with e | e <;> simp only [e, Fin.val_inj, eq_comm (b := v)]
    exact or_comm
  have hinj : Set.InjOn f {v | v ≠ r} := fun v hv w hw h => by
    have h₁ := (hends v w).1 (h ▸ (hends v v).2 (Or.inl rfl))
    have h₂ := (hends w v).1 (h ▸ (hends w w).2 (Or.inl rfl))
    refine h₁.resolve_right fun h₁ => (hrk v hv).not_gt ?_
    rcases h₂ with rfl | h₂
    · exact h₁ ▸ hrk w hw
    · rw [← h₂]
      exact h₁ ▸ hrk w hw
  let T := es.filter fun e => decide (∃ v, v ≠ r ∧ f v = e)
  have hT : ∀ e, e ∈ T ↔ ∃ v, v ≠ r ∧ f v = e := fun e => by
    simp only [T, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    rintro ⟨v, hv, rfl⟩
    simp only [f]
    split_ifs with h
    · exact h
    · exact (adj_iff.1 (hadj v hv)).2.resolve_left h
  refine ⟨T, List.filter_sublist, hes.filter _, ?_, ?_, Sᶜ, ?_, fun v hv => ?_⟩
  · have hT' : T.toFinset = (Finset.univ.erase r).image f := by
      ext e
      simp [hT]
    rw [← List.toFinset_card_of_nodup (hes.filter _), hT',
      Finset.card_image_of_injOn (hinj.mono fun v => by simp),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  · have hreach : ∀ m v, rk v ≤ m → (edgeGraph n T).Reachable v r := by
      intro m
      induction m with
      | zero =>
        intro v hv
        by_cases h : v = r
        · rw [h]
        · have := hrk v h
          omega
      | succ m ih =>
        intro v hv
        by_cases h : v = r
        · rw [h]
        · have hvp : (edgeGraph n T).Adj v (par v) := adj_iff.2 ⟨(hadj v h).ne,
            (hf v).imp (fun e => (hT _).2 ⟨v, h, e⟩) fun e => (hT _).2 ⟨v, h, e⟩⟩
          exact hvp.reachable.trans (ih _ (by have := hrk v h; omega))
    exact (SimpleGraph.connected_iff _).2
      ⟨fun u v => (hreach _ u le_rfl).trans (hreach _ v le_rfl).symm, ⟨r⟩⟩
  · rw [Finset.card_compl, Fintype.card_fin]
    dsimp only
    omega
  · have hv : v ∉ S := Finset.mem_compl.1 hv
    refine ⟨f v, ⟨(hT _).2 ⟨v, fun h => hv (h ▸ hr), rfl⟩, (hends v v).2 (Or.inl rfl)⟩, ?_⟩
    rintro e ⟨he, hev⟩
    obtain ⟨w, hw, rfl⟩ := (hT e).1 he
    rcases (hends v w).1 hev with rfl | rfl
    · rfl
    · exact absurd (hparS w hw) hv

-- Leaving out `k < n` leaves of a spanning tree leaves a connected dominating set.
private theorem connected_of_feasible (hk : k < n)
    (hf : MaximumLeafSpanningTreeFeasible (n, es, k)) :
    ConnectedDominatingSetFeasible (n, es, n - k) := by
  classical
  obtain ⟨T, hsub, -, -, hconn, L, hL, hleaf⟩ := hf
  obtain ⟨A, hAL, hA⟩ := Finset.exists_subset_card_eq hL
  dsimp only at hsub hconn hleaf hA
  have hle : ∀ {u v}, (edgeGraph n T).Adj u v → (edgeGraph n es).Adj u v := fun h =>
    adj_iff.2 ((adj_iff.1 h).imp_right (Or.imp (fun h => hsub.subset h) fun h => hsub.subset h))
  have hcard : Aᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hA]
  obtain ⟨r, hr⟩ : Aᶜ.Nonempty := Finset.card_pos.1 (by omega)
  -- A leaf in `A` has only one neighbour in the tree.
  have huniq : ∀ {v x y}, v ∈ A → (edgeGraph n T).Adj v x → (edgeGraph n T).Adj v y → x = y := by
    intro v x y hv hx hy
    obtain ⟨e, -, he⟩ := hleaf v (hAL hv)
    have hedge : ∀ {a}, (edgeGraph n T).Adj v a → e = ((v : ℕ), (a : ℕ)) ∨ e = ((a : ℕ), (v : ℕ)) :=
      fun h => (adj_iff.1 h).2.imp (fun h => (he _ ⟨h, Or.inl rfl⟩).symm)
        fun h => (he _ ⟨h, Or.inr rfl⟩).symm
    have h₁ := hx.ne
    have h₂ := hy.ne
    rcases hedge hx with e₁ | e₁ <;> rcases hedge hy with e₂ | e₂ <;>
      simp only [e₁, Prod.mk.injEq, Fin.val_inj] at e₂ <;> simp_all
  -- So every vertex is connected to `r` outside `A`, or it is in `A` and has such a neighbour.
  let G := (edgeGraph n es).induce ((Aᶜ : Finset (Fin n)) : Set (Fin n))
  let P : Fin n → Prop := fun v => ∃ hv : v ∈ Aᶜ, G.Reachable ⟨r, hr⟩ ⟨v, hv⟩
  have key : ∀ v, P v ∨ v ∈ A ∧ ∃ u, (edgeGraph n T).Adj v u ∧ P u := by
    intro v
    have h := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hconn.preconnected r v)
    induction h with
    | refl => exact Or.inl ⟨hr, .rfl⟩
    | @tail x y _ hxy ih =>
      rcases ih with ⟨hx, hrx⟩ | ⟨hx, u, hxu, hu⟩
      · by_cases hy : y ∈ A
        · exact Or.inr ⟨hy, x, hxy.symm, hx, hrx⟩
        · have hy : y ∈ Aᶜ := Finset.mem_compl.2 hy
          exact Or.inl ⟨hy, hrx.trans (SimpleGraph.Adj.reachable (hle hxy : G.Adj ⟨x, hx⟩ ⟨y, hy⟩))⟩
      · exact Or.inl (huniq hx hxu hxy ▸ hu)
  refine ⟨Aᶜ, hcard.le, fun v => ?_, (SimpleGraph.connected_iff _).2 ⟨?_, ⟨r, hr⟩⟩⟩
  · rcases key v with ⟨hv, -⟩ | ⟨-, u, hvu, hu, -⟩
    · exact Or.inl hv
    · exact Or.inr ⟨u, hu, (hle hvu).symm⟩
  · have hP : ∀ v : ((Aᶜ : Finset (Fin n)) : Set (Fin n)), G.Reachable ⟨r, hr⟩ v := fun ⟨v, hv⟩ =>
      ((key v).resolve_right fun h => Finset.mem_compl.1 hv h.1).2
    exact fun u v => (hP u).symm.trans (hP v)

private theorem feasible_iff (hes : es.Nodup) (hk : k < n) :
    MaximumLeafSpanningTreeFeasible (n, es, k) ↔
      ConnectedDominatingSetFeasible (n, es, n - k) :=
  ⟨connected_of_feasible hk, fun ⟨_, hcard, hdom, hS⟩ =>
    feasible_of_connected hes hS hdom (by dsimp only at hcard; omega)⟩

-- A connected graph on at least two vertices stays connected without a suitable vertex.
private theorem feasible_pred (hn : 1 < n) (hf : ConnectedDominatingSetFeasible (n, es, n)) :
    ConnectedDominatingSetFeasible (n, es, n - 1) := by
  classical
  obtain ⟨S, -, hdom, hS⟩ := hf
  by_cases hcard : S.card ≤ n - 1
  · exact ⟨S, hcard, hdom, hS⟩
  have hu : S = Finset.univ := Finset.eq_univ_of_card _ <| by
    have := S.card_le_univ
    rw [Fintype.card_fin] at this ⊢
    dsimp only at hcard this ⊢
    omega
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have hG : (edgeGraph n es).Connected := by
    rw [hu, Finset.coe_univ] at hS
    exact (SimpleGraph.induceUnivIso _).connected_iff.1 hS
  obtain ⟨v, hv⟩ := hG.exists_connected_induce_compl_singleton_of_finite_nontrivial
  obtain ⟨u, hu⟩ := exists_ne v
  obtain ⟨p, hp, -⟩ := SimpleGraph.exists_parent hG hu.symm
  refine ⟨{v}ᶜ, by simp [Finset.card_compl], fun w => ?_, ?_⟩
  on_goal 2 =>
    rw [Finset.coe_compl, Finset.coe_singleton]
    exact hv
  rcases eq_or_ne w v with rfl | hw
  · exact Or.inr ⟨p, by simpa using hp.ne', hp.symm⟩
  · exact Or.inl (by simpa using hw)

/-! ### The reduction -/

-- The same graph with the bound `n - K`, or `1` when `K = n`. Bounds outside `1, ..., n` go to a
-- malformed instance, and the graph with one vertex to the graph with one edge.
private def toLeaves (i : ConnectedDominatingSetInstance) : MaximumLeafSpanningTreeInstance :=
  if i.2.2 = 0 then (0, [], 0) else if i.1 < i.2.2 then (0, [], 0) else
    if i.1 = 1 then (2, (0, 1) :: i.2.1, 1) else
      (i.1, i.2.1, if i.2.2 = i.1 then 1 else i.1 - i.2.2)

private theorem isPlanar_of_le_two (hn : n ≤ 2) (G : SimpleGraph (Fin n)) : G.IsPlanar := by
  refine Or.inr ⟨fun v => ((v : ℕ), 0), fun v w h => Fin.ext (by simpa using h),
    fun v w h he => h.ne (Fin.ext (by simpa using he)), fun v w x y h h' hne => (hne ?_).elim⟩
  have h₁ := h.ne
  have h₂ := h'.ne
  rw [Set.pair_eq_pair_iff]
  simp only [ne_eq, Fin.ext_iff] at *
  omega

-- One vertex that is adjacent to every other vertex is a connected dominating set.
private theorem feasible_of_star {v : Fin n} (hk : 0 < k)
    (hv : ∀ u, u = v ∨ (edgeGraph n es).Adj v u) : ConnectedDominatingSetFeasible (n, es, k) := by
  refine ⟨{v}, by simpa using Nat.succ_le_of_lt hk,
    fun u => (hv u).imp (by simp) fun h => ⟨v, by simp, h⟩, ?_⟩
  exact (SimpleGraph.connected_iff _).2 ⟨fun a b => Subtype.ext
    ((Finset.mem_singleton.1 a.2).trans (Finset.mem_singleton.1 b.2).symm) ▸ .rfl, ⟨v, by simp⟩⟩

private theorem toLeaves_correct (i : ConnectedDominatingSetInstance) :
    ConnectedDominatingSetPlanarMaxDegreeFour.WellFormed i ∧ ConnectedDominatingSetFeasible i ↔
      WellFormed (toLeaves i) ∧ MaximumLeafSpanningTreeFeasible (toLeaves i) := by
  classical
  obtain ⟨n, es, K⟩ := i
  dsimp only [toLeaves]
  by_cases h₀ : K = 0
  · rw [ite_eq_left h₀]
    exact iff_of_false (fun h => h.1.2.1.ne' h₀) fun h => absurd h.1.1.1 (by decide)
  by_cases h₁ : n < K
  · rw [ite_eq_right h₀, ite_eq_left h₁]
    exact iff_of_false (fun h => h.1.2.2.1.not_gt h₁) fun h => absurd h.1.1.1 (by decide)
  rw [ite_eq_right h₀, ite_eq_right h₁]
  by_cases h₂ : n = 1
  · rw [ite_eq_left h₂]
    subst h₂
    obtain rfl : K = 1 := by omega
    constructor
    · rintro ⟨⟨⟨-, h⟩, -⟩, -⟩
      obtain rfl : es = [] := List.eq_nil_iff_forall_not_mem.2 fun e he => by
        have := h e he
        dsimp only at this
        omega
      refine ⟨⟨⟨by decide, by simp, by simp⟩, isPlanar_of_le_two le_rfl _, fun v =>
        ((SimpleGraph.degree_lt_card_verts v).le.trans (by simp)), by decide, by decide⟩, ?_⟩
      refine (feasible_iff (by simp) (by decide)).2 (feasible_of_star (v := 0) (by decide) ?_)
      simp [Fin.forall_fin_two, adj_iff]
    · rintro ⟨⟨⟨-, hnd, h⟩, -⟩, -⟩
      obtain rfl : es = [] := List.eq_nil_iff_forall_not_mem.2 fun e he => by
        have h₃ := h e (List.mem_cons_of_mem _ he)
        have h₄ := (h (0, 1) List.mem_cons_self).2.2.2
        have h₅ := (List.nodup_cons.1 hnd).1
        obtain ⟨a, b⟩ := e
        dsimp only at h₃ h₄
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by omega
        · exact h₅ he
        · exact h₄ (List.mem_cons_of_mem _ he)
      exact ⟨⟨⟨by simp, by simp⟩, by decide, by decide, isPlanar_of_le_two (by decide) _, fun v =>
        ((SimpleGraph.degree_lt_card_verts v).le.trans (by simp))⟩,
        feasible_of_star (v := 0) (by decide) fun u => Or.inl (Subsingleton.elim _ _)⟩
  rw [ite_eq_right h₂]
  -- On at least two vertices the graph stays the same.
  have hK : ∃ k, (if K = n then 1 else n - K) = k ∧ 0 < k ∧ k < n ∧
      (ConnectedDominatingSetFeasible (n, es, K) ↔
        ConnectedDominatingSetFeasible (n, es, n - k)) := by
    split_ifs with h
    · subst h
      refine ⟨1, rfl, by omega, by omega, feasible_pred (by omega), ?_⟩
      exact fun ⟨S, hcard, h⟩ => ⟨S, hcard.trans (Nat.sub_le _ _), h⟩
    · exact ⟨n - K, rfl, by omega, by omega, by rw [Nat.sub_sub_self (by omega)]⟩
  obtain ⟨k, hk, hk₀, hkn, hiff⟩ := hK
  rw [hk]
  constructor
  · rintro ⟨⟨hwf, -, -, hpl, hdeg⟩, hf⟩
    exact ⟨⟨⟨by dsimp only; omega, hwf⟩, hpl, hdeg, hk₀, hkn.le⟩,
      (feasible_iff hwf.1 hkn).2 (hiff.1 hf)⟩
  · rintro ⟨⟨⟨-, hwf⟩, hpl, hdeg, -, -⟩, hf⟩
    exact ⟨⟨hwf, by dsimp only; omega, by dsimp only; omega, hpl, hdeg⟩,
      hiff.2 ((feasible_iff hwf.1 hkn).1 hf)⟩

private theorem raw_toLeaves : PolyRaw toLeaves := by
  have hn : PolyRaw fun i : ConnectedDominatingSetInstance => i.1 := .fst
  have hE : PolyRaw fun i : ConnectedDominatingSetInstance => i.2.1 := .snd_fst
  have hK : PolyRaw fun i : ConnectedDominatingSetInstance => i.2.2 := .snd_snd
  refine (((hK.pair (.const 0)).comp .natEq).ite (.const (0, [], 0))
    (((hn.pair hK).comp .natLt).ite (.const (0, [], 0)) (((hn.pair (.const 1)).comp .natEq).ite
      ((PolyRaw.const 2).pair (((PolyRaw.const (0, 1)).cons hE).pair (.const 1)))
      (hn.pair (hE.pair (((hK.pair hn).comp .natEq).ite (.const 1) (hn.natSub hK))))))).congr
    fun i => ?_
  simp [toLeaves]

-- Strings that do not decode to an instance go to a malformed instance.
private theorem connectedDominatingSet_polyManyOneRed :
    PolyManyOneRed connectedDominatingSetPlanarMaxDegreeFourDec
      maximumLeafSpanningTreePlanarMaxDegreeFourDec := by
  classical
  have hp : IsPolyTime fun x : List Bool =>
      (bitDecode (α := ConnectedDominatingSetInstance) x).elim (0, [], 0) toLeaves :=
    PolyRaw.decodeElim
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list
        (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) polyCanonical_nat))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat))
      raw_toLeaves (0, [], 0)
  refine ⟨_, hp.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  simp only [connectedDominatingSetPlanarMaxDegreeFourDec,
    maximumLeafSpanningTreePlanarMaxDegreeFourDec, Function.comp_apply, bitDecode_bitEncode]
  cases bitDecode (α := ConnectedDominatingSetInstance) x with
  | none => simp [WellFormed, MaximumLeafSpanningTree.WellFormed]
  | some i =>
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact toLeaves_correct i

/-- **SAT reduces to MAXIMUM LEAF SPANNING TREE on planar graphs of maximum degree 4.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND2]; Reich (2016). -/
public theorem satDec_polyManyOneRed_maximumLeafSpanningTreePlanarMaxDegreeFour :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumLeafSpanningTreePlanarMaxDegreeFourDec :=
  satDec_polyManyOneRed_connectedDominatingSetPlanarMaxDegreeFour.trans
    connectedDominatingSet_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreePlanarMaxDegreeFour
