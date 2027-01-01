/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthLocallyConnectedMemNP
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import MathlibExt.Combinatorics.SimpleGraph.PathwidthLayout
import MathlibExt.Combinatorics.SimpleGraph.TreeHelly
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Finset.Sum
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SAT reduces to TREEWIDTH on locally connected graphs

We compose the SAT reduction to CLIQUE with a construction using two cliques and two
universal vertices. The latter ensure that each open neighbourhood has a universal vertex.
In the right clique each source vertex has a group of copies. The left clique has vertices
indexed by ordered pairs of groups. A path decomposition introduces the groups one at a
time and drops a left vertex once all its neighbours on the right have appeared.

The multiplicities make the bag size critical just after the first `k` groups, where `k` is
the requested clique size. Conversely, in any tree decomposition, the path linking bags
that contain the two cliques forces a bag large enough to test all pairs in a set of size
`k`. The polynomial-time map enumerates the output edges using the unary input parameters.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthLocallyConnected

open MetaMathlibExt.Complexity.NPComplete.Treewidth
open SimpleGraph Finset

private abbrev Pair (n : ℕ) := Fin n × Fin n

private def scale (n : ℕ) : ℕ := n * n + 1

private def copies (n k : ℕ) : ℕ := 2 * scale n * k

private abbrev Left (n : ℕ) := (Pair n × Fin (scale n)) ⊕ Pair n

private abbrev Right (n k : ℕ) := Fin n × Fin (copies n k)

private abbrev Vertex (n k : ℕ) := (Left n ⊕ Right n k) ⊕ Fin 2

private def leftCount (n : ℕ) : ℕ := n * n * scale n + n * n

private def width (n k : ℕ) : ℕ := leftCount n + copies n k + n * n * (k * k) + 1

variable {n k : ℕ}

private def incidence (good : Pair n → Bool) : Left n → Fin n → Prop
  | .inl (p, _), i => i = p.1 ∨ i = p.2
  | .inr p, i => good p = false ∨ i = p.1 ∨ i = p.2

private def gadget (good : Pair n → Bool) (k : ℕ) : SimpleGraph (Vertex n k) where
  Adj u v := u ≠ v ∧ match u, v with
    | .inl (.inl l), .inl (.inr r) => incidence good l r.1
    | .inl (.inr r), .inl (.inl l) => incidence good l r.1
    | _, _ => True
  symm := ⟨by
    rintro ((u | u) | u) ((v | v) | v) ⟨hne, h⟩
    all_goals exact ⟨hne.symm, h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem connected_neighborhood (good : Pair n → Bool) (v : Vertex n k) :
    ((gadget good k).induce ((gadget good k).neighborSet v)).Connected := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, (Sum.inr i : Vertex n k) ≠ v := by
    by_cases h : (Sum.inr 0 : Vertex n k) = v
    · exact ⟨1, by rw [← h]; simp⟩
    · exact ⟨0, h⟩
  let a : Vertex n k := Sum.inr i
  have hAdj (w : Vertex n k) (hw : a ≠ w) : (gadget good k).Adj a w :=
    ⟨hw, trivial⟩
  let u : (gadget good k).neighborSet v := ⟨a, (hAdj v hi).symm⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨u, ?_⟩
  intro w
  by_cases h : a = w.val
  · rw [← (Subtype.ext h : u = w)]
  · apply Adj.reachable
    exact hAdj w.val h

-- A left vertex can leave the bag when all its incident groups are in S.
-- For a proper S this excludes the extra vertex for each missing edge.
private def released (good : Pair n → Bool) (S : Finset (Fin n)) : Finset (Left n) :=
  ((S ×ˢ S) ×ˢ univ).disjSum ((S ×ˢ S).filter fun p => good p)

private def stage (good : Pair n → Bool) (S T : Finset (Fin n)) :
    Finset (Vertex n k) :=
  (((released good S)ᶜ).disjSum (T ×ˢ univ)).disjSum univ

private theorem released_iff (good : Pair n → Bool) {S : Finset (Fin n)} (hS : S ≠ univ)
    (l : Left n) : l ∈ released good S ↔ ∀ i, incidence good l i → i ∈ S := by
  cases l with
  | inl l =>
    obtain ⟨p, c⟩ := l
    simp only [released, inl_mem_disjSum, mem_product, mem_univ, and_true, incidence]
    exact ⟨fun h i hi => hi.elim (fun e => e ▸ h.1) (fun e => e ▸ h.2),
      fun h => ⟨h _ (.inl rfl), h _ (.inr rfl)⟩⟩
  | inr p =>
    simp only [released, inr_mem_disjSum, mem_filter, mem_product, incidence]
    constructor
    · rintro ⟨hp, hg⟩ i (h | h | h)
      · simp_all
      · exact h ▸ hp.1
      · exact h ▸ hp.2
    · intro h
      refine ⟨⟨h _ (.inr (.inl rfl)), h _ (.inr (.inr rfl))⟩, ?_⟩
      cases hg : good p
      · exfalso
        apply hS
        exact eq_univ_of_forall fun i => h i (.inl hg)
      · rfl

private theorem card_stage_add (good : Pair n → Bool) (S T : Finset (Fin n)) :
    (stage (k := k) good S T).card + (S.card * S.card * scale n +
      ((S ×ˢ S).filter fun p => good p).card) =
      leftCount n + T.card * copies n k + 2 := by
  have h := card_add_card_compl (released good S)
  simp only [released, card_disjSum, card_product, card_univ, Fintype.card_fin,
    Fintype.card_sum, Fintype.card_prod] at h
  simp only [stage, released, card_disjSum, card_product, card_univ, Fintype.card_fin, leftCount]
  omega

-- At stage t, b counts good ordered pairs in the first t groups. Completing the square
-- gives a slack of scale n * (t - k)² + b - k², nonnegative even for b = 0 if t ≠ k.
private theorem pivot_bound {t k a b : ℕ} (hk : k ≤ n)
    (he : t = k → k * k ≤ b)
    (hc : a + (t * t * scale n + b) = leftCount n + (t + 1) * copies n k + 2) :
    a ≤ width n k + 1 := by
  have hks : k * k ≤ n * n := Nat.mul_le_mul hk hk
  have e : (a : ℤ) + (scale n : ℤ) * ((t : ℤ) - k)^2 + b =
      (width n k : ℤ) + 1 + k * k := by
    have hi := congrArg (fun x : ℕ => (x : ℤ)) hc
    dsimp [width, copies, scale] at hi ⊢
    linear_combination hi
  have hb : (k * k : ℤ) ≤ (scale n : ℤ) * ((t : ℤ) - k)^2 + b := by
    by_cases h : t = k
    · have hb' : (k : ℤ) * k ≤ b := by exact_mod_cast he h
      simpa [h] using hb'
    · have hne : (t : ℤ) - k ≠ 0 := by omega
      have hp : 1 ≤ ((t : ℤ) - k)^2 := by
        have hpos := sq_pos_of_ne_zero hne
        omega
      have hs : (scale n : ℤ) ≤ (scale n : ℤ) * ((t : ℤ) - k)^2 := by
        have hm := mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg (scale n))
        simpa using hm
      have hs' : (k : ℤ) * k ≤ (scale n : ℤ) := by
        unfold scale
        push_cast
        exact_mod_cast (hks.trans (Nat.le_succ _))
      omega
  omega

private theorem treewidth_of_path_decomposition {V : Type} [Finite V] {G : SimpleGraph V} {m W : ℕ}
    (hm : 0 < m) (B : Fin m → Finset V) (h : G.IsPathDecomposition B)
    (hw : ∀ t, (B t).card ≤ W + 1) : TreewidthAtMost G W := by
  classical
  refine ⟨m, pathGraph _, B, ⟨isTree_pathGraph.mpr hm.ne', h.1, h.2.1, ?_⟩, hw⟩
  intro v
  obtain ⟨r, hr⟩ := h.1 v
  let instNodes : Nonempty {x : Fin m // v ∈ B x} := ⟨⟨r, hr⟩⟩
  refine ⟨fun a b => ?_⟩
  let H := (pathGraph m).induce {x | v ∈ B x}
  have up (i j : {x : Fin m // v ∈ B x}) (hij : i.val ≤ j.val) :
      H.Reachable i j := by
    generalize he : j.val.val - i.val.val = d
    induction d generalizing i with
    | zero =>
      have hh : i = j := Subtype.ext (Fin.ext (by omega))
      rw [hh]
    | succ d ih =>
      let y : Fin m := ⟨i.val.val + 1, by omega⟩
      have hiy : i.val ≤ y := by change i.val.val ≤ i.val.val + 1; omega
      have hyj : y ≤ j.val := by change i.val.val + 1 ≤ j.val.val; omega
      let z : {x : Fin m // v ∈ B x} := ⟨y, h.2.2 v _ _ _ hiy hyj i.2 j.2⟩
      have ha : H.Adj i z := by
        change (pathGraph m).Adj i.val y
        rw [pathGraph_adj]
        simp [y]
      exact ha.reachable.trans (ih z hyj (by change _ - (i.val.val + 1) = d; omega))
  exact (le_total a.val b.val).elim (up a b) (fun hle => (up b a hle).symm)

private def initialSegment (e : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin n) :=
  univ.filter fun i => (e i).val < t

private theorem mem_prefix (e : Equiv.Perm (Fin n)) (t : ℕ) (i : Fin n) :
    i ∈ initialSegment e t ↔ (e i).val < t := by simp [initialSegment]

private theorem card_prefix (e : Equiv.Perm (Fin n)) {t : ℕ} (ht : t ≤ n) :
    (initialSegment e t).card = t := by
  suffices (initialSegment e t).card = (range t).card by simpa only [card_range] using this
  refine card_bij (fun i _ => (e i).val) (fun i hi => mem_range.mpr ((mem_prefix e t i).mp hi))
    (fun i _ j _ h => e.injective (Fin.ext h)) ?_
  intro j hj
  have h := mem_range.mp hj
  let i : Fin n := ⟨j, h.trans_le ht⟩
  exact ⟨e.symm i, (mem_prefix e t _).mpr (by simpa only [e.apply_symm_apply] using h),
    congrArg Fin.val (e.apply_symm_apply i)⟩

private theorem prefix_proper (e : Equiv.Perm (Fin n)) (t : Fin n) : initialSegment e t ≠ univ := by
  intro h
  have he := card_prefix e t.isLt.le
  rw [h, card_univ, Fintype.card_fin] at he
  omega

private theorem prefix_order (S : Finset (Fin n)) :
    ∃ e : Equiv.Perm (Fin n), initialSegment e S.card = S := by
  have h : S.card ≤ n := by simpa using S.card_le_univ
  let f : Fin S.card → Fin n := fun i => Fin.castLE h i
  let g : Fin S.card → Fin n := fun i => (S.equivFin.symm i).val
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair g f
    (Subtype.val_injective.comp S.equivFin.symm.injective) (Fin.castLE_injective h)
  refine ⟨e, ?_⟩
  ext i
  rw [mem_prefix]
  constructor
  · intro hi
    let j : Fin S.card := ⟨(e i).val, hi⟩
    have hj : e (g j) = e i := (he j).trans (Fin.ext rfl)
    rw [← e.injective hj]
    exact (S.equivFin.symm j).property
  · intro hi
    have he' := he (S.equivFin ⟨i, hi⟩)
    change e (S.equivFin.symm (S.equivFin ⟨i, hi⟩)).val = _ at he'
    rw [Equiv.symm_apply_apply] at he'
    rw [he']
    exact (S.equivFin ⟨i, hi⟩).isLt

private theorem stage_left (good : Pair n → Bool) (S T : Finset (Fin n)) (l : Left n) :
    (Sum.inl (Sum.inl l) : Vertex n k) ∈ stage good S T ↔ l ∉ released good S := by
  simp [stage]

private theorem stage_right (good : Pair n → Bool) (S T : Finset (Fin n)) (r : Right n k) :
    (Sum.inl (Sum.inr r) : Vertex n k) ∈ stage good S T ↔ r.1 ∈ T := by
  simp [stage]

private theorem stage_universal (good : Pair n → Bool) (S T : Finset (Fin n)) (u : Fin 2) :
    (Sum.inr u : Vertex n k) ∈ stage good S T := by simp [stage]

private theorem gadget_upper (good : Pair n → Bool) (hk : k < n) (S : Finset (Fin n))
    (hs : S.card = k) (hS : ∀ a ∈ S, ∀ b ∈ S, good (a, b) = true) :
    TreewidthAtMost (gadget good k) (width n k) := by
  classical
  obtain ⟨e, he⟩ := prefix_order S
  let B : Fin n → Finset (Vertex n k) := fun t =>
    stage good (initialSegment e t.val) (initialSegment e (t.val + 1))
  let first : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hleft (l : Left n) : Sum.inl (Sum.inl l) ∈ B first := by
    apply (stage_left ..).mpr
    cases l <;> simp [released, initialSegment, first]
  have hright (r : Right n k) : Sum.inl (Sum.inr r) ∈ B last := by
    apply (stage_right ..).mpr
    exact (mem_prefix ..).mpr (by have := (e r.1).isLt; dsimp [last]; omega)
  have hcross (l : Left n) (r : Right n k) (h : incidence good l r.1) :
      Sum.inl (Sum.inl l) ∈ B (e r.1) ∧ Sum.inl (Sum.inr r) ∈ B (e r.1) := by
    constructor
    · apply (stage_left ..).mpr
      intro hm
      exact (Nat.lt_irrefl _) ((mem_prefix ..).mp
        ((released_iff good (prefix_proper e (e r.1)) l).mp hm _ h))
    · exact (stage_right ..).mpr ((mem_prefix ..).mpr (Nat.lt_succ_self _))
  have huniv (t : Fin n) (u : Fin 2) : Sum.inr u ∈ B t := stage_universal ..
  have cover : ∀ v, ∃ t, v ∈ B t := by
    rintro ((l | r) | u)
    · exact ⟨first, hleft l⟩
    · exact ⟨last, hright r⟩
    · exact ⟨first, huniv _ u⟩
  refine treewidth_of_path_decomposition (by omega) B ⟨cover, ?_, ?_⟩ ?_
  · rintro ((l | r) | u) ((l' | r') | u') ⟨_, h⟩
    · exact ⟨first, hleft _, hleft _⟩
    · exact ⟨e r'.1, hcross l r' h⟩
    · exact ⟨first, hleft _, huniv _ _⟩
    · exact ⟨e r.1, (hcross l' r h).2, (hcross l' r h).1⟩
    · exact ⟨last, hright _, hright _⟩
    · exact ⟨last, hright _, huniv _ _⟩
    · exact ⟨first, huniv _ _, hleft _⟩
    · exact ⟨last, huniv _ _, hright _⟩
    · exact ⟨first, huniv _ _, huniv _ _⟩
  · rintro ((l | r) | u) i j t hij hjt hi ht
    · apply (stage_left ..).mpr
      intro hj
      apply (stage_left ..).mp ht
      refine (released_iff good (prefix_proper e t) l).mpr fun a ha => ?_
      have hm := (released_iff good (prefix_proper e j) l).mp hj a ha
      exact (mem_prefix ..).mpr (((mem_prefix ..).mp hm).trans_le hjt)
    · exact (stage_right ..).mpr ((mem_prefix ..).mpr (by
        have hm := (mem_prefix ..).mp ((stage_right ..).mp hi)
        change i.val ≤ j.val at hij
        omega))
    · exact huniv _ _
  · intro t
    apply pivot_bound hk.le
      (t := t.val) (b := ((initialSegment e t.val ×ˢ initialSegment e t.val).filter
        fun p => good p).card)
    · intro ht
      have hfilter : (S ×ˢ S).filter (fun p => good p) = S ×ˢ S :=
        filter_eq_self.mpr fun p hp => by
          have hm := mem_product.mp hp
          exact hS _ hm.1 _ hm.2
      rw [ht, ← hs, he, hfilter, card_product]
    · simpa only [B, card_prefix e t.isLt.le, card_prefix e (Nat.succ_le_of_lt t.isLt)] using
        card_stage_add (k := k) good (initialSegment e t.val) (initialSegment e (t.val + 1))

private def asDecomposition {V : Type} [Finite V] {G : SimpleGraph V} {m : ℕ}
    {T : SimpleGraph (Fin m)} {B : Fin m → Finset V} (h : IsTreeDecomposition G T B) :
    G.TreeDecomposition where
  ι := Fin m
  T := T
  isTree := h.1
  bag t := B t
  cover := h.2.1
  edge_mem := h.2.2.1
  coherent _ _ _ _ hp ht _ hv :=
    mem_of_path_of_connected_induce h.1.isAcyclic (h.2.2.2 _) hv.1 hv.2 hp ht

private theorem on_path_between {U : Type} {T : SimpleGraph U} (hT : T.IsAcyclic)
    {P : Set U} (hP : (T.induce P).Connected) {x y : U} {p : T.Walk x y} (hp : p.IsPath)
    {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l)
    (hi : p.getVert i ∈ P) (hl : p.getVert l ∈ P) : p.getVert j ∈ P := by
  let q := (p.drop i).take (l - i)
  have he : (p.drop i).getVert (l - i) = p.getVert l := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le (hij.trans hjl)]
  have hm : p.getVert j ∈ q.support := by
    have eq : q.getVert (j - i) = p.getVert j := by
      dsimp only [q]
      rw [Walk.take_getVert, min_eq_right (by omega), Walk.drop_getVert,
        Nat.add_sub_of_le hij]
    exact eq ▸ q.getVert_mem_support (j - i)
  exact mem_of_path_of_connected_induce hT hP hi (by rwa [he]) ((hp.drop i).take _) hm

private theorem gadget_lower (good : Pair n → Bool) (hk : k < n) (hk0 : 0 < k)
    (h : TreewidthAtMost (gadget good k) (width n k)) :
    ∃ S : Finset (Fin n), S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, good (a, b) = true := by
  classical
  obtain ⟨m, T, B, hD, hw⟩ := h
  let D := asDecomposition hD
  let lV : Left n → Vertex n k := fun l => .inl (.inl l)
  let rV : Right n k → Vertex n k := fun r => .inl (.inr r)
  let A : Finset (Vertex n k) := (univ.disjSum ∅).disjSum univ
  let Z : Finset (Vertex n k) := (disjSum ∅ univ).disjSum univ
  have hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → (gadget good k).Adj u v := by
    rintro ((u | u) | u) hu ((v | v) | v) hv hne
    all_goals first | exact ⟨hne, trivial⟩ | simp [A] at hu hv
  have hZ : ∀ u ∈ Z, ∀ v ∈ Z, u ≠ v → (gadget good k).Adj u v := by
    rintro ((u | u) | u) hu ((v | v) | v) hv hne
    all_goals first | exact ⟨hne, trivial⟩ | simp [Z] at hu hv
  obtain ⟨a, ha⟩ := D.exists_bag_superset A hA
  obtain ⟨z, hz⟩ := D.exists_bag_superset Z hZ
  obtain ⟨p, hp⟩ := hD.1.connected.exists_isPath a z
  have hal (l) : lV l ∈ B a := ha (by simp [A, lV])
  have hzr (r) : rV r ∈ B z := hz (by simp [Z, rV])
  -- Each right vertex first appears at the node of its subtree nearest a. Every
  -- incident left vertex must remain present at least up to that node.
  let near (r : Right n k) :=
    Function.argminOn (T.dist a) {x | rV r ∈ B x} (hD.2.1 (rV r))
  have hnear (r) : rV r ∈ B (near r) :=
    Function.argminOn_mem (T.dist a) {x | rV r ∈ B x} (hD.2.1 (rV r))
  have hmin (r) (x : Fin m) (hx : rV r ∈ B x) :
      T.dist a (near r) ≤ T.dist a x :=
    Function.argminOn_le (f := T.dist a) {x | rV r ∈ B x} hx
  have near_path (r) {w : Fin m} (q : T.Walk a w) (hq : q.IsPath) (hr : rV r ∈ B w) :
      near r ∈ q.support := by
    obtain ⟨q', hq', hm⟩ := exists_isPath_mem_support_of_dist_min
      hD.1 (hD.2.2.2 (rV r)) (hnear r) hr (hmin r)
    have e : q' = q := congrArg Subtype.val
      ((hD.1.isAcyclic.subsingleton_path a w).elim ⟨q', hq'⟩ ⟨q, hq⟩)
    exact e ▸ hm
  have indices (r : Right n k) : ∃ j, p.getVert j = near r ∧ j ≤ p.length :=
    Walk.mem_support_iff_exists_getVert.mp (near_path r p hp (hzr r))
  choose start hnode hstart using indices
  have hstay (r) (j : ℕ) (h₁ : start r ≤ j) (h₂ : j ≤ p.length) :
      rV r ∈ B (p.getVert j) :=
    on_path_between hD.1.isAcyclic (hD.2.2.2 (rV r)) hp h₁ h₂
      (by rw [hnode]; exact hnear r) (by rw [p.getVert_length]; exact hzr r)
  have hwait (l : Left n) (r : Right n k) (h : incidence good l r.1)
      (j : ℕ) (hj : j ≤ start r) : lV l ∈ B (p.getVert j) := by
    obtain ⟨x, hl, hr⟩ := hD.2.2.1 (lV l) (rV r) ⟨by simp [lV, rV], h⟩
    obtain ⟨q, hq⟩ := hD.1.connected.exists_isPath a x
    have hm := mem_of_path_of_connected_induce hD.1.isAcyclic (hD.2.2.2 (lV l))
      (hal l) hl hq (near_path r q hq hr)
    exact on_path_between hD.1.isAcyclic (hD.2.2.2 (lV l)) hp (Nat.zero_le j) hj
      (by rw [p.getVert_zero]; exact hal l) (by rwa [hnode])
  have hpos : 0 < copies n k := by unfold copies scale; positivity
  have largest (i : Fin n) : ∃ c : Fin (copies n k), ∀ d, start (i, d) ≤ start (i, c) := by
    obtain ⟨c, _, hc⟩ := exists_max_image (univ : Finset (Fin (copies n k)))
      (fun d => start (i, d)) ⟨⟨0, hpos⟩, mem_univ _⟩
    exact ⟨c, fun d => hc d (mem_univ d)⟩
  choose c hc using largest
  let F (j : ℕ) : Finset (Fin n) := univ.filter fun i => start (i, c i) ≤ j
  have hall : k + 1 ≤ (F p.length).card := by
    have hfull : F p.length = univ := filter_eq_self.mpr fun i _ => hstart (i, c i)
    simpa [hfull] using (Nat.succ_le_of_lt hk)
  have reaches : ∃ j, k + 1 ≤ (F j).card := ⟨p.length, hall⟩
  -- Stop at the first bag with k + 1 complete groups. Several groups can finish
  -- together, so extend the strictly earlier groups to a set of size k.
  let j := Nat.find reaches
  have hj : k + 1 ≤ (F j).card := Nat.find_spec reaches
  have hjlen : j ≤ p.length := Nat.find_min' reaches hall
  let E : Finset (Fin n) := univ.filter fun i => start (i, c i) < j
  have hE : E.card ≤ k := by
    by_cases h0 : j = 0
    · simp [E, h0]
    · have he : E = F (j - 1) := by
        ext i
        simp only [E, F, mem_filter, mem_univ, true_and]
        omega
      rw [he]
      have hh := Nat.find_min reaches (show j - 1 < Nat.find reaches by change j - 1 < j; omega)
      omega
  obtain ⟨S, hES, hS⟩ := exists_superset_card_eq hE (by simpa using hk.le)
  have hSn : S ≠ univ := by
    intro h
    rw [h, card_univ, Fintype.card_fin] at hS
    omega
  have hsub : stage (k := k) good S (F j) ⊆ B (p.getVert j) := by
    rintro ((l | r) | u) hm
    · have h := (stage_left ..).mp hm
      rw [released_iff good hSn] at h
      push Not at h
      obtain ⟨i, hi, hn⟩ := h
      have hj' : j ≤ start (i, c i) := by
        by_contra! hlt
        exact hn (hES (mem_filter.mpr ⟨mem_univ _, hlt⟩))
      exact hwait l (i, c i) hi j hj'
    · have hs := (mem_filter.mp ((stage_right ..).mp hm)).2
      exact hstay r j ((hc r.1 r.2).trans hs) hjlen
    · exact on_path_between hD.1.isAcyclic (hD.2.2.2 (.inr u)) hp (Nat.zero_le j) hjlen
        (by rw [p.getVert_zero]; exact ha (by simp [A])) (by
          rw [p.getVert_length]; exact hz (by simp [Z]))
  have hcard := (card_le_card hsub).trans (hw (p.getVert j))
  have hmul := Nat.mul_le_mul_right (copies n k) hj
  have hstage := card_stage_add (k := k) good S (F j)
  rw [hS] at hstage
  have hnum : leftCount n + (k + 1) * copies n k + 2 =
      (width n k + 1) + k * k * scale n + k * k := by
    simp only [width, copies, scale]
    ring
  have hlarge : k * k ≤ ((S ×ˢ S).filter fun p => good p).card := by omega
  have hfull : (S ×ˢ S).filter (fun p => good p) = S ×ˢ S := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    simpa only [card_product, hS] using hlarge
  refine ⟨S, hS, fun a ha b hb => ?_⟩
  have hm : (a, b) ∈ (S ×ˢ S).filter fun p => good p := by
    rw [hfull]
    exact mem_product.mpr ⟨ha, hb⟩
  exact (mem_filter.mp hm).2

open Cslib.Complexity.Karp
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction

private abbrev Bits := List Bool

private def edgeMatches (a b : Bits) : Bool :=
  let u := Computability.decodeNat (firstFrame a)
  let v := Computability.decodeNat (afterFrame a)
  let x := Computability.decodeNat (firstFrame b)
  let y := Computability.decodeNat (afterFrame b)
  (decide (u = x) && decide (v = y)) || (decide (u = y) && decide (v = x))

private def goodPair (es : Bits) (a b : ℕ) : Bool :=
  decide (a = b) || anyF edgeMatches (bitEncode (a, b)) es

private theorem goodPair_spec (es : List (ℕ × ℕ)) (a b : ℕ) :
    goodPair (bitEncode es) a b = true ↔ a = b ∨ (a, b) ∈ es ∨ (b, a) ∈ es := by
  have e := anyF_decode (P := edgeMatches) (c := bitEncode (a, b))
    (Q := fun p : ℕ × ℕ =>
      (decide (a = p.1) && decide (b = p.2)) || (decide (a = p.2) && decide (b = p.1)))
    (bitDecode_bitEncode es) (by
      intro w q hq
      obtain ⟨u, v⟩ := q
      obtain ⟨hu, hv⟩ := decode_pair_fields hq
      change some (Computability.decodeNat (firstFrame w)) = some u at hu
      change some (Computability.decodeNat (afterFrame w)) = some v at hv
      simp [edgeMatches, PolyRaw.encode_pair, Computability.decode_encodeNat,
        Option.some.inj hu, Option.some.inj hv])
  simp only [goodPair, e, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true]
  constructor
  · rintro (rfl | ⟨⟨x, y⟩, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact .inl rfl
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (rfl | h | h)
    · exact .inl rfl
    · exact .inr ⟨(a, b), h, .inl ⟨rfl, rfl⟩⟩
    · exact .inr ⟨(b, a), h, .inr ⟨rfl, rfl⟩⟩

private def sideCount (n k : ℕ) : ℕ := leftCount n + n * copies n k

private def vertexCount (n k : ℕ) : ℕ := sideCount n k + 2

private def leftLabel (n : ℕ) : Left n ≃ Fin (leftCount n) :=
  (((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv).sumCongr
    finProdFinEquiv).trans finSumFinEquiv

private def label (n k : ℕ) : Vertex n k ≃ Fin (vertexCount n k) :=
  ((((leftLabel n).sumCongr finProdFinEquiv).trans finSumFinEquiv).sumCongr
    (Equiv.refl _)).trans finSumFinEquiv

private theorem label_left (l : Left n) :
    (label n k (.inl (.inl l))).val = (leftLabel n l).val := by
  rfl

private theorem label_right (r : Right n k) :
    (label n k (.inl (.inr r))).val = leftCount n + (finProdFinEquiv r).val := by
  rfl

private theorem label_universal (u : Fin 2) :
    (label n k (.inr u)).val = sideCount n k + u.val := by
  rfl

private theorem leftLabel_regular (p : Pair n) (c : Fin (scale n)) :
    (leftLabel n (.inl (p, c))).val = (finProdFinEquiv (finProdFinEquiv p, c)).val := by
  rfl

private theorem leftLabel_extra (p : Pair n) :
    (leftLabel n (.inr p)).val = n * n * scale n + (finProdFinEquiv p).val := by
  rfl

private theorem prod_index {s t : ℕ} (p : Fin s × Fin t) :
    (finProdFinEquiv p).val / t = p.1.val ∧ (finProdFinEquiv p).val % t = p.2.val := by
  have h := finProdFinEquiv.symm_apply_apply p
  rw [finProdFinEquiv_symm_apply] at h
  exact ⟨congrArg (fun q => (q.1 : Fin s).val) h, congrArg (fun q => (q.2 : Fin t).val) h⟩

private def wireCross (n k : ℕ) (es : Bits) (a b : ℕ) : Bool :=
  let i := (b - leftCount n) / copies n k
  let m := n * n * scale n
  if a < m then
    let p := a / scale n
    decide (i = p / n) || decide (i = p % n)
  else
    let p := a - m
    !goodPair es (p / n) (p % n) || decide (i = p / n) || decide (i = p % n)

private def wireAdj (n k : ℕ) (es : Bits) (a b : ℕ) : Bool :=
  if a < leftCount n ∧ leftCount n ≤ b ∧ b < sideCount n k then wireCross n k es a b
  else true

private theorem wireCross_spec (es : Bits) (l : Left n) (r : Right n k) :
    wireCross n k es (leftLabel n l).val (leftCount n + (finProdFinEquiv r).val) = true ↔
      incidence (fun p => goodPair es p.1.val p.2.val) l r.1 := by
  unfold wireCross
  simp only [Nat.add_sub_cancel_left, (prod_index r).1]
  cases l with
  | inl l =>
    obtain ⟨p, c⟩ := l
    rw [leftLabel_regular, ite_eq_left (finProdFinEquiv (finProdFinEquiv p, c)).isLt,
      (prod_index (finProdFinEquiv p, c)).1, (prod_index p).1, (prod_index p).2]
    simp [incidence, Fin.ext_iff]
  | inr p =>
    rw [leftLabel_extra, ite_eq_right (by omega : ¬ n * n * scale n +
      (finProdFinEquiv p).val < n * n * scale n), Nat.add_sub_cancel_left,
      (prod_index p).1, (prod_index p).2]
    simp [incidence, Fin.ext_iff, or_assoc]

private theorem wireAdj_spec (es : Bits) (u v : Vertex n k)
    (h : (label n k u).val < (label n k v).val) :
    wireAdj n k es (label n k u).val (label n k v).val = true ↔
      (gadget (fun p => goodPair es p.1.val p.2.val) k).Adj u v := by
  have hne : u ≠ v := fun e => (Nat.lt_irrefl _) (e ▸ h)
  cases u with
  | inl u =>
    cases u with
    | inl l =>
      have hl := (leftLabel n l).isLt
      rcases v with (l' | r') | w
      · have hl' := (leftLabel n l').isLt
        simp [wireAdj, label_left, not_le_of_gt hl', gadget, hne]
      · have hr := (finProdFinEquiv r').isLt
        have ht : leftCount n + (finProdFinEquiv r').val < sideCount n k := by
          exact Nat.add_lt_add_left hr _
        simp only [wireAdj, label_left, label_right, hl, Nat.le_add_right, ht, and_self, ite_true]
        simpa only [gadget, ne_eq, hne, not_false_eq_true, true_and] using
          (wireCross_spec (k := k) es l r')
      · have hw : ¬ sideCount n k + w.val < sideCount n k := by omega
        simp [wireAdj, label_universal, hw, gadget, hne]
    | inr r =>
      rcases v with (l' | r') | w
      · have hl' := (leftLabel n l').isLt
        rw [label_right, label_left] at h
        omega
      · simp [wireAdj, label_right, gadget, hne]
      · simp [wireAdj, label_right, gadget, hne]
  | inr w =>
    have hw : ¬ sideCount n k + w.val < leftCount n := by unfold sideCount; omega
    rcases v with (l' | r') | w'
    · simp [wireAdj, label_universal, hw, gadget, hne]
    · simp [wireAdj, label_universal, hw, gadget, hne]
    · simp [wireAdj, label_universal, hw, gadget, hne]

private def instanceOf (n k : ℕ) (es : Bits) : TreewidthInstance :=
  let N := vertexCount n k
  (N, ((List.range N).product (List.range N)).filter
      (fun p => decide (p.1 < p.2) && wireAdj n k es p.1 p.2), width n k)

private theorem mem_edges_instance (n k : ℕ) (es : Bits) (a b : ℕ) :
    (a, b) ∈ (instanceOf n k es).2.1 ↔
      (a < vertexCount n k ∧ b < vertexCount n k) ∧
        a < b ∧ wireAdj n k es a b = true := by
  simp only [instanceOf, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  exact and_congr (List.mem_product.trans (and_congr List.mem_range List.mem_range)) Iff.rfl

private theorem instance_wellFormed (n k : ℕ) (es : Bits) : WellFormed (instanceOf n k es) := by
  refine ⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩
  rintro ⟨a, b⟩ hm
  obtain ⟨⟨ha, hb⟩, hab, _⟩ := (mem_edges_instance ..).mp hm
  exact ⟨ha, hb, hab.ne, fun hr => hab.not_gt ((mem_edges_instance ..).mp hr).2.1⟩

private def instanceIso (n k : ℕ) (es : Bits) :
    gadget (fun p : Pair n => goodPair es p.1.val p.2.val) k ≃g Graph (instanceOf n k es) where
  toEquiv := label n k
  map_rel_iff' := by
    intro u v
    change (Graph (instanceOf n k es)).Adj (label n k u) (label n k v) ↔ _
    have adv (x y : Vertex n k) (h : (label n k x).val < (label n k y).val) :
        (Graph (instanceOf n k es)).Adj (label n k x) (label n k y) ↔
          (gadget (fun p => goodPair es p.1.val p.2.val) k).Adj x y := by
      have hne : (label n k x) ≠ (label n k y) := fun e => h.ne (congrArg Fin.val e)
      change ((label n k x) ≠ (label n k y) ∧
        (((label n k x).val, (label n k y).val) ∈ (instanceOf n k es).2.1 ∨
         ((label n k y).val, (label n k x).val) ∈ (instanceOf n k es).2.1)) ↔ _
      rw [and_iff_right hne]
      simp only [true_and, mem_edges_instance, Fin.isLt, and_self, h, h.not_gt, false_and,
        or_false]
      exact wireAdj_spec es x y h
    rcases lt_trichotomy (label n k u).val (label n k v).val with h | h | h
    · exact adv u v h
    · have he := (label n k).injective (Fin.ext h)
      subst v
      exact ⟨fun h => (h.ne rfl).elim, fun h => (h.ne rfl).elim⟩
    · exact ⟨fun hu => ((adv v u h).mp hu.symm).symm,
        fun hu => ((adv v u h).mpr hu.symm).symm⟩

private theorem width_of_iso {U V : Type} [Finite U] [Finite V] {G : SimpleGraph U}
    {H : SimpleGraph V} (e : G ≃g H) {w : ℕ} (h : TreewidthAtMost G w) :
    TreewidthAtMost H w := by
  obtain ⟨m, T, B, ⟨ht, hv, he, hc⟩, hw⟩ := h
  let B' := fun t => (B t).map e.toEquiv.toEmbedding
  have hm (v : V) (t : Fin m) : v ∈ B' t ↔ e.symm v ∈ B t := by
    change v ∈ (B t).map e.toEquiv.toEmbedding ↔ e.toEquiv.symm v ∈ B t
    rw [Finset.mem_map]
    exact ⟨fun ⟨x, hx, he⟩ => (e.toEquiv.eq_symm_apply.mpr he) ▸ hx,
      fun hv => ⟨_, hv, e.apply_symm_apply v⟩⟩
  refine ⟨m, T, B', ⟨ht, ?_, ?_, ?_⟩, fun t => by simpa [B'] using hw t⟩
  · intro v
    obtain ⟨t, hh⟩ := hv (e.symm v)
    exact ⟨t, (hm ..).mpr hh⟩
  · intro u v h
    obtain ⟨t, hu, hv⟩ := he (e.symm u) (e.symm v) (e.symm.map_rel_iff.mpr h)
    exact ⟨t, (hm ..).mpr hu, (hm ..).mpr hv⟩
  · intro v
    have hs : {t | v ∈ B' t} = {t | e.symm v ∈ B t} := Set.ext (hm v)
    rw [hs]
    exact hc _

private theorem instance_locallyConnected (n k : ℕ) (es : Bits) :
    LocallyConnectedWellFormed (instanceOf n k es) := by
  refine ⟨instance_wellFormed n k es, ?_⟩
  let e := instanceIso n k es
  intro v
  let v' := e.symm v
  let f : (gadget (fun p : Pair n => goodPair es p.1.val p.2.val) k).neighborSet v' ≃
      (Graph (instanceOf n k es)).neighborSet v :=
    e.toEquiv.subtypeEquiv (fun x => by
      change _ ↔ (Graph (instanceOf n k es)).Adj v (e x)
      have he := e.map_rel_iff (a := v') (b := x)
      rw [show e v' = v from e.apply_symm_apply v] at he
      exact he.symm)
  let iso :
      ((gadget (fun p : Pair n => goodPair es p.1.val p.2.val) k).induce _)
        ≃g ((Graph (instanceOf n k es)).induce _) :=
    ⟨f, fun {_ _} => e.map_rel_iff⟩
  exact iso.connected_iff.mp (connected_neighborhood _ v')

private theorem decision_instance (n k : ℕ) (es : Bits) (hk : k < n) (hk0 : 0 < k) :
    treewidthLocallyConnectedDec (bitEncode (instanceOf n k es)) = true ↔
      ∃ S : Finset (Fin n), S.card = k ∧
        ∀ a ∈ S, ∀ b ∈ S, goodPair es a.val b.val = true := by
  rw [treewidthLocallyConnectedDec]
  simp only [bitDecode_bitEncode, decide_eq_true_eq, instance_locallyConnected, true_and]
  constructor
  · intro h
    exact gadget_lower _ hk hk0 (width_of_iso (instanceIso ..).symm h)
  · rintro ⟨S, hs, hgood⟩
    exact width_of_iso (instanceIso ..) (gadget_upper _ hk S hs hgood)

private theorem sourceAdj {bits : Bits} (hb : bits.length = (pairs n).length)
    {a b : Fin n} (hne : a ≠ b) :
    goodPair (bitEncode (edgesOfBits n bits)) a.val b.val = true ↔ (toGraph n bits).Adj a b := by
  rw [goodPair_spec]
  change _ ↔ a ≠ b ∧ adjBits n bits a.val b.val = true
  have hv : a.val ≠ b.val := fun h => hne (Fin.ext h)
  rw [or_iff_right hv, and_iff_right hne]
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : a.val ≠ b.val) with h | h
  · have hn : (b.val, a.val) ∉ edgesOfBits n bits :=
      fun hm => h.not_gt (edge_increasing hm).1
    simpa only [hn, or_false] using mem_edges hb h b.isLt
  · have hn : (a.val, b.val) ∉ edgesOfBits n bits :=
      fun hm => h.not_gt (edge_increasing hm).1
    rw [adjBits_comm]
    simpa only [hn, false_or] using mem_edges hb h a.isLt

-- Padding by an isolated vertex ensures k is strictly below the new group count.
-- A clique of size at least two cannot contain the padding vertex.
private theorem source_clique {bits : Bits} (hb : bits.length = (pairs n).length) (hk : 1 < k) :
    (∃ s : Finset (Fin (n + 1)), s.card = k ∧ ∀ a ∈ s, ∀ b ∈ s,
      goodPair (bitEncode (edgesOfBits n bits)) a.val b.val = true) ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  classical
  constructor
  · rintro ⟨s, hs, hg⟩
    have hbound (a : Fin (n + 1)) (ha : a ∈ s) : a.val < n := by
      obtain ⟨b, hb', hba⟩ := exists_mem_ne (s := s) (by omega : 1 < s.card) a
      rcases (goodPair_spec ..).mp (hg a ha b hb') with h | h | h
      · exact (hba (Fin.ext h.symm)).elim
      · have hh := edge_increasing h
        exact hh.1.trans hh.2
      · exact (edge_increasing h).2
    let e : s ↪ Fin n :=
      ⟨fun a => ⟨a.val.val, hbound a.val a.property⟩,
        fun _ _ h => Subtype.ext (Fin.ext (congrArg (@Fin.val n) h))⟩
    refine ⟨s.attach.map e, ⟨?_, by simpa using hs⟩⟩
    intro a ha b hb' hne
    obtain ⟨a', _, rfl⟩ := mem_map.mp ha
    obtain ⟨b', _, rfl⟩ := mem_map.mp hb'
    exact (sourceAdj hb hne).mp (hg a'.val a'.property b'.val b'.property)
  · rintro ⟨s, hs⟩
    refine ⟨s.map Fin.castSuccEmb, by simpa using hs.card_eq, ?_⟩
    intro a ha b hb'
    obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
    obtain ⟨b', hb'', rfl⟩ := mem_map.mp hb'
    by_cases he : a' = b'
    · exact (goodPair_spec ..).mpr (.inl (congrArg (@Fin.val n) he))
    · exact (sourceAdj hb he).mpr (hs.isClique ha' hb'' he)

private def headerStep (q : Bool × Bool) (b : Bool) : (Bool × Bool) × Bits :=
  if q.2 then
    if b then (q, [true, true]) else ((false, q.1), [false])
  else (q, [b])

private def framedHeader : Bits → Bits := scan headerStep (fun _ => []) (true, true)

private theorem framedHeader_encode (k n : ℕ) (bits : Bits) :
    framedHeader (encodeKG k n bits) =
      delimit (List.replicate k true) ++ (delimit (List.replicate n true) ++ bits) := by
  have htail : ∀ xs, scan headerStep (fun _ => []) (false, false) xs = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons b xs ih => simp [scan, headerStep, ih]
  have hfield (q : Bool) (m : ℕ) (xs : Bits) :
      scan headerStep (fun _ => []) (q, true) (List.replicate m true ++ false :: xs) =
        delimit (List.replicate m true) ++ scan headerStep (fun _ => []) (false, q) xs := by
    induction m with
    | zero => simp [scan, headerStep, delimit]
    | succ m ih => simp [List.replicate_succ, scan, headerStep, delimit, ih]
  simp only [framedHeader, encodeKG, hfield, htail]

private def sourceSize (x : Bits) : ℕ := (firstFrame (afterFrame (framedHeader x))).length

private def sourceBound (x : Bits) : ℕ := (firstFrame (framedHeader x)).length

-- The CLIQUE reduction to DENSEST k-SUBGRAPH already serializes the edge list and
-- rejects inputs of the wrong length. Only its second field is needed here.
private def sourceEdges (x : Bits) : Bits := firstFrame (afterFrame (cliqueToDensest x))

private def yesInstance : TreewidthInstance := (0, [], 0)

private theorem decision_yes : treewidthLocallyConnectedDec (bitEncode yesInstance) = true := by
  simp only [treewidthLocallyConnectedDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp [WellFormed, yesInstance], fun v => Fin.elim0 v⟩, ?_⟩
  exact ⟨1, ⊥, fun _ => ∅, ⟨IsTree.of_subsingleton, fun v => Fin.elim0 v,
    fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩,
    by simp⟩

private def reduce (x : Bits) : Bits :=
  if (cliqueToDensest x).isEmpty || decide (sourceSize x < sourceBound x) then []
  else if sourceBound x ≤ 1 then bitEncode yesInstance
  else bitEncode (instanceOf (sourceSize x + 1) (sourceBound x) (sourceEdges x))

private theorem reduce_correct (x : Bits) :
    cliqueDec x = treewidthLocallyConnectedDec (reduce x) := by
  have hno : treewidthLocallyConnectedDec [] = false := rfl
  cases hd : decodeKG x with
  | none =>
    change kgDec (fun _ k G => ∃ s, G.IsNClique k s) x = _
    rw [kgDec_of_decodeKG_eq_none hd]
    simpa [reduce, cliqueToDensest, hd] using hno.symm
  | some i =>
    obtain ⟨k, n, bits⟩ := i
    obtain rfl := decodeKG_eq_some_iff.mp hd
    rw [Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · have hcode : cliqueToDensest (encodeKG k n bits) =
          bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by
        simp [cliqueToDensest, hb]
      have hne : (cliqueToDensest (encodeKG k n bits)).isEmpty = false := by
        rw [hcode, PolyRaw.encode_pair]
        cases bitEncode n <;> rfl
      simp only [hb, true_and, reduce, sourceBound, sourceSize, framedHeader_encode,
        firstFrame_delimit, afterFrame_delimit, List.length_replicate, hne, Bool.false_or]
      by_cases hkn : n < k
      · simp only [hkn, decide_true, ite_true, hno, Bool.false_eq_true, iff_false]
        rintro ⟨s, hs⟩
        have hc : s.card ≤ n := by simpa using s.card_le_univ
        rw [hs.card_eq] at hc
        omega
      · simp only [hkn, decide_false, Bool.false_eq_true, ite_false]
        by_cases hk : k ≤ 1
        · rw [ite_eq_left hk, decision_yes]
          refine ⟨fun _ => rfl, fun _ => ?_⟩
          obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
            (by simpa using (Nat.le_of_not_gt hkn))
          exact ⟨s, ⟨fun a ha b hb hne =>
            (hne (card_le_one_iff.mp (hs.symm ▸ hk) ha hb)).elim, hs⟩⟩
        · rw [ite_eq_right hk]
          have hes : sourceEdges (encodeKG k n bits) = bitEncode (edgesOfBits n bits) := by
            rw [sourceEdges, hcode, PolyRaw.encode_pair]
            simp only [afterFrame_delimit, PolyRaw.encode_pair, firstFrame_delimit]
          rw [hes, decision_instance _ _ _ (by omega) (by omega)]
          exact (source_clique hb (by omega)).symm
    · simp [hb, reduce, cliqueToDensest, hno]

open BinaryNatArith
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polyDecode)

private theorem edgeMatches_poly :
    IsPolyTime (fun s => edgeMatches (firstFrame s) (afterFrame s)) := by
  let hu := polyFirstFrame.comp polyFirstFrame
  let hv := polyFirstFrame.comp polyAfterFrame
  let hx := polyAfterFrame.comp polyFirstFrame
  let hy := polyAfterFrame.comp polyAfterFrame
  exact IsPolyTime.combine (· || ·)
    (IsPolyTime.combine (· && ·) (polyNatEq hu hx) (polyNatEq hv hy))
    (IsPolyTime.combine (· && ·) (polyNatEq hu hy) (polyNatEq hv hx))

private theorem goodPair_poly {f g : Bits → ℕ} {e : Bits → Bits}
    (hf : IsPolyTime f) (hg : IsPolyTime g) (he : IsPolyTime e) :
    IsPolyTime (fun x => goodPair (e x) (f x) (g x)) := by
  have hnat : IsPolyTime (fun x => decide (f x = g x)) :=
    PolyTime.comp2 hf hg PolyRaw.natEq.isPolyTime
  have hpair : IsPolyTime (fun x => bitEncode (f x, g x)) :=
    (PolyTime.pair hf hg).comp polyEncode
  exact IsPolyTime.combine (· || ·) hnat (polyAnyF edgeMatches_poly hpair he)

private theorem wireAdj_poly {N K a b : Bits → ℕ} {es : Bits → Bits}
    (hn : IsPolyTime N) (hk : IsPolyTime K) (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hes : IsPolyTime es) :
    IsPolyTime (fun x => wireAdj (N x) (K x) (es x) (a x) (b x)) := by
  let plus {f g : Bits → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :=
    PolyTime.comp2 hf hg isPolyTime_natAdd
  let mul {f g : Bits → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :=
    PolyTime.comp2 hf hg isPolyTime_natMul
  let sub {f g : Bits → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :=
    PolyTime.comp2 hf hg isPolyTime_natSub
  let div {f g : Bits → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :=
    PolyTime.comp2 hf hg isPolyTime_natDiv
  let eq {f g : Bits → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :=
    PolyTime.comp2 hf hg PolyRaw.natEq.isPolyTime
  let sq := mul hn hn
  let scaleP := plus sq (PolyTime.const 1)
  let m := mul sq scaleP
  let left := plus m sq
  let copy := mul (mul (PolyTime.const 2) scaleP) hk
  let side := plus left (mul hn copy)
  let group := div (sub hb left) copy
  let first := div ha scaleP
  let second := sub ha m
  let endpoints {p : Bits → ℕ} (h : IsPolyTime p) :=
    IsPolyTime.combine (· || ·) (eq group (div h hn))
      (eq group (PolyTime.comp2 h hn isPolyTime_natMod))
  have het := goodPair_poly (div second hn) (PolyTime.comp2 second hn isPolyTime_natMod) hes
  have hcross := PolyTime.ite (PolyTime.comp2 ha m isPolyTime_natLt)
    (endpoints first) (IsPolyTime.combine (· || ·) (het.comp PolyTime.bnot) (endpoints second))
  have hguard := IsPolyTime.combine (· && ·) (PolyTime.comp2 ha left isPolyTime_natLt)
    (IsPolyTime.combine (· && ·) (PolyTime.comp2 left hb isPolyTime_natLe)
      (PolyTime.comp2 hb side isPolyTime_natLt))
  refine PolyTime.of_eq (PolyTime.ite hguard hcross (PolyTime.const true)) fun x => ?_
  simp only [wireAdj, wireCross, Bool.and_eq_true, decide_eq_true_eq, Bool.or_assoc]
  rfl

private theorem output_edges (n k : ℕ) (es : Bits) :
    bitEncode (instanceOf n k es).2.1 = (List.range (vertexCount n k)).flatMap fun a =>
      (List.range (vertexCount n k)).flatMap fun b =>
        if decide (a < b) && wireAdj n k es a b then delimit (bitEncode (a, b)) else [] := by
  unfold instanceOf
  simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.product,
    List.map_eq_flatMap, List.filter_flatMap,
    List.flatMap_assoc, List.filter_singleton, Bool.cond_eq_ite, apply_ite (List.flatMap _),
    List.flatMap_singleton, List.flatMap_nil]

private theorem instance_poly {N K : Bits → ℕ} {es : Bits → Bits}
    (hn : PolyCount N) (hk : PolyCount K) (hes : IsPolyTime es) :
    IsPolyTime (fun x => bitEncode (instanceOf (N x) (K x) (es x))) := by
  have hsq := hn.mul hn
  have hscale := hsq.add (PolyCount.const 1)
  have hleft := (hsq.mul hscale).add hsq
  have hcopies := ((PolyCount.const 2).mul hscale).mul hk
  have hsize : PolyCount (fun x => vertexCount (N x) (K x)) :=
    (hleft.add (hn.mul hcopies)).add (PolyCount.const 2)
  have hwidth : PolyCount (fun x => width (N x) (K x)) :=
    ((hleft.add hcopies).add (hsq.mul (hk.mul hk))).add (PolyCount.const 1)
  have ha := PolyCount.length (polyAfterFrame.comp polyFirstFrame)
  have hb := PolyCount.length polyFirstFrame
  have hafter := polyAfterFrame.comp polyAfterFrame
  have he : IsPolyTime (fun x => bitEncode (instanceOf (N x) (K x) (es x)).2.1) := by
    simp only [output_edges]
    apply Cslib.Complexity.PolynomialEncoding.polyFlatMapRange hsize
    apply Cslib.Complexity.PolynomialEncoding.polyFlatMapRange
      (n := fun s => vertexCount (N (afterFrame s)) (K (afterFrame s)))
      (polyAfterFrame.comp hsize)
    have hwire := wireAdj_poly (hafter.comp (polyDecode hn.binary))
      (hafter.comp (polyDecode hk.binary)) (polyDecode ha.binary) (polyDecode hb.binary)
      (hafter.comp hes)
    have hp := IsPolyTime.combine (· && ·)
      (PolyTime.comp2 (polyDecode ha.binary) (polyDecode hb.binary) isPolyTime_natLt) hwire
    exact polyIte hp (polyPack ha.binary hb.binary |>.comp polyDelimit) (polyConst [])
  exact polyPack hsize.binary (polyPack he hwidth.binary)

private theorem reduce_poly : IsPolyTime reduce := by
  have hh : IsPolyTime framedHeader := polyScan _ _ _
  have hn : PolyCount sourceSize :=
    PolyCount.length ((hh.comp polyAfterFrame).comp polyFirstFrame)
  have hk : PolyCount sourceBound := PolyCount.length (hh.comp polyFirstFrame)
  have hes : IsPolyTime sourceEdges :=
    (isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyFirstFrame
  have hlt := PolyTime.comp2 (polyDecode hn.binary) (polyDecode hk.binary) isPolyTime_natLt
  unfold reduce
  simpa only [decide_eq_true_eq, Function.comp_apply] using! polyIte (IsPolyTime.combine (· || ·)
    (isPolyTime_cliqueToDensest.comp polyIsEmpty) hlt) (polyConst [])
    (polyIte (hk.le (PolyCount.const 1)) (polyConst (bitEncode yesInstance))
      (instance_poly (hn.add (PolyCount.const 1)) hk hes))

/-- **SAT reduces to TREEWIDTH on locally connected graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: ISGCI, class gc_932, reference [1506]; Arnborg, Corneil and
Proskurowski (1987) (TREEWIDTH). -/
public theorem satDec_polyManyOneRed_treewidthLocallyConnected :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec treewidthLocallyConnectedDec := by
  exact ⟨reduce ∘ reduceClique, isPolyTime_reduceClique.comp reduce_poly,
    fun x => (satDec_eq_cliqueDec_reduceClique x).trans (reduce_correct (reduceClique x))⟩

end MetaMathlibExt.Complexity.NPComplete.TreewidthLocallyConnected
