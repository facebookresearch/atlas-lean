/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith

/-!
# SIMPLE MAX CUT for rooted directed path graphs belongs to NP

This module proves `simpleMaxCutRootedDirectedPathGraphs_mem_NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphs

open SimpleGraph

/-! ### Distances from a root in a tree -/

section Tree

variable {V : Type*} {T : SimpleGraph V}

-- `x` lies on a shortest route from the root `r` to `y`.
private def Below (T : SimpleGraph V) (r x y : V) : Prop :=
  T.dist r y = T.dist r x + T.dist x y

-- Along a walk whose steps all move away from `r`, the distance from `r` grows by the length.
private theorem dist_end_of_down (r : V) {a b : V} (p : T.Walk a b)
    (hp : ∀ d ∈ p.darts, T.dist r d.fst < T.dist r d.snd) :
    T.dist r b = T.dist r a + p.length := by
  induction p with
  | nil => simp
  | @cons u v w h q ih =>
    simp only [Walk.darts_cons, List.mem_cons, forall_eq_or_imp] at hp
    have h₁ := ih hp.2
    have h₂ : T.dist r u < T.dist r v := hp.1
    simp only [Walk.length_cons]
    rcases h.diff_dist_adj (u := r) with h₃ | h₃ | h₃ <;> omega

-- A shortest walk through `x` splits the distance at `x`.
private theorem dist_split (hc : T.Connected) {u v x : V} (w : T.Walk u v)
    (hw : w.length = T.dist u v) (hx : x ∈ w.support) : T.dist u v = T.dist u x + T.dist x v := by
  classical
  have h₁ := dist_le (w.takeUntil x hx)
  have h₂ := dist_le (w.dropUntil x hx)
  have h₃ : T.dist u v ≤ T.dist u x + T.dist x v := hc.dist_triangle
  have h₄ := congrArg Walk.length (w.take_spec hx)
  rw [Walk.length_append] at h₄
  omega

private theorem below_trans (hc : T.Connected) {r x y z : V} (h₁ : Below T r x y)
    (h₂ : Below T r y z) : Below T r x z := by
  have h₃ : T.dist x z ≤ T.dist x y + T.dist y z := hc.dist_triangle
  have h₄ : T.dist r z ≤ T.dist r x + T.dist x z := hc.dist_triangle
  unfold Below at *
  omega

private theorem below_antisymm (hc : T.Connected) {r x y : V} (h₁ : Below T r x y)
    (h₂ : Below T r y x) : x = y := by
  unfold Below at h₁ h₂
  have h₄ : T.dist y x = T.dist x y := dist_comm
  have h₃ : T.dist x y = 0 := by omega
  exact (hc.dist_eq_zero_iff).mp h₃

private theorem below_self (r y : V) : Below T r y y := by
  simp [Below]

private theorem below_root (r y : V) : Below T r r y := by
  simp [Below]

-- On a downward walk every vertex lies between the walk's ends.
private theorem below_of_mem_down (hc : T.Connected) (r : V) {a b x : V} (p : T.Walk a b)
    (hp : ∀ d ∈ p.darts, T.dist r d.fst < T.dist r d.snd) (hx : x ∈ p.support) :
    Below T r a x ∧ Below T r x b := by
  classical
  have hs := p.take_spec hx
  have hq : ∀ d ∈ (p.takeUntil x hx).darts, T.dist r d.fst < T.dist r d.snd := fun d hd =>
    hp d (by rw [← hs, Walk.darts_append]; exact List.mem_append_left _ hd)
  have hq' : ∀ d ∈ (p.dropUntil x hx).darts, T.dist r d.fst < T.dist r d.snd := fun d hd =>
    hp d (by rw [← hs, Walk.darts_append]; exact List.mem_append_right _ hd)
  have h₁ := dist_end_of_down r _ hq
  have h₂ := dist_end_of_down r _ hq'
  have h₃ := dist_le (p.takeUntil x hx)
  have h₄ := dist_le (p.dropUntil x hx)
  have h₅ : T.dist r x ≤ T.dist r a + T.dist a x := hc.dist_triangle
  have h₆ : T.dist r b ≤ T.dist r x + T.dist x b := hc.dist_triangle
  exact ⟨by unfold Below; omega, by unfold Below; omega⟩

-- In a tree, a vertex between the ends of a downward path lies on it: the shortest walks through
-- it form a path with the same ends, and paths are unique.
private theorem mem_of_below (hT : T.IsTree) (r : V) {a b x : V} (p : T.Walk a b) (hpp : p.IsPath)
    (hp : ∀ d ∈ p.darts, T.dist r d.fst < T.dist r d.snd) (h₁ : Below T r a x)
    (h₂ : Below T r x b) : x ∈ p.support := by
  classical
  have hc := hT.connected
  have hl := dist_end_of_down r p hp
  have h₃ := dist_le p
  have h₄ : T.dist r b ≤ T.dist r a + T.dist a b := hc.dist_triangle
  obtain ⟨g₁, -, hg₁⟩ := hc.exists_path_of_dist a x
  obtain ⟨g₂, -, hg₂⟩ := hc.exists_path_of_dist x b
  have hw : (g₁.append g₂).length = T.dist a b := by
    unfold Below at h₁ h₂
    rw [Walk.length_append]
    omega
  have he : g₁.append g₂ = p := congrArg Subtype.val <|
    (hT.isAcyclic.subsingleton_path a b).elim ⟨_, (g₁.append g₂).isPath_of_length_eq_dist hw⟩
      ⟨p, hpp⟩
  rw [← he, Walk.mem_support_append_iff]
  exact Or.inl g₁.end_mem_support

-- In a tree, the vertices between the root and `y` form a chain, ordered by distance.
private theorem below_of_below (hT : T.IsTree) {r x x' y : V} (h₁ : Below T r x y)
    (h₂ : Below T r x' y) (h₃ : T.dist r x ≤ T.dist r x') : Below T r x x' := by
  classical
  have hc := hT.connected
  obtain ⟨g₁, -, hg₁⟩ := hc.exists_path_of_dist r x'
  obtain ⟨g₂, -, hg₂⟩ := hc.exists_path_of_dist x' y
  obtain ⟨g₃, -, hg₃⟩ := hc.exists_path_of_dist r x
  obtain ⟨g₄, -, hg₄⟩ := hc.exists_path_of_dist x y
  have hw : (g₁.append g₂).length = T.dist r y := by
    unfold Below at h₂; rw [Walk.length_append]; omega
  have hw' : (g₃.append g₄).length = T.dist r y := by
    unfold Below at h₁; rw [Walk.length_append]; omega
  have he : g₃.append g₄ = g₁.append g₂ := congrArg Subtype.val <|
    (hT.isAcyclic.subsingleton_path r y).elim ⟨_, (g₃.append g₄).isPath_of_length_eq_dist hw'⟩
      ⟨_, (g₁.append g₂).isPath_of_length_eq_dist hw⟩
  have hx : x ∈ (g₁.append g₂).support := by
    rw [← he, Walk.mem_support_append_iff]
    exact Or.inl g₃.end_mem_support
  rcases (Walk.mem_support_append_iff _ _).mp hx with hx | hx
  · exact dist_split hc g₁ hg₁ hx
  · have h₄ := dist_split hc g₂ hg₂ hx
    unfold Below at h₁ h₂ ⊢
    have h₅ : T.dist x' x = 0 := by omega
    rw [(hc.dist_eq_zero_iff).mp h₅]
    simp


-- Vertices between the root and a common vertex are comparable; equal distances force equality.
private theorem eq_of_below_of_below (hT : T.IsTree) {r x x' y : V} (h₁ : Below T r x y)
    (h₂ : Below T r x' y) (h₃ : T.dist r x = T.dist r x') : x = x' :=
  below_antisymm hT.connected (below_of_below hT h₁ h₂ h₃.le) (below_of_below hT h₂ h₁ h₃.ge)

private theorem dist_lt_of_below (hc : T.Connected) {r x y : V} (h : Below T r x y) (hne : x ≠ y) :
    T.dist r x < T.dist r y := by
  unfold Below at h
  have : T.dist x y ≠ 0 := fun h' => hne ((hc.dist_eq_zero_iff).mp h')
  omega

end Tree

/-! ### Certificates -/

open MaxCut (MaxCutInstance MaxCutFeasible)

-- A certificate: the tree as `(child, parent)` pairs, the list of children, the rows, a side of
-- the cut, the cut edges and their number. A row is a vertex with the nodes of its path in the
-- tree, each node with its position from the top of the path.
private abbrev Cert :=
  List (ℕ × ℕ) × List ℕ × List (ℕ × List (ℕ × ℕ)) × List ℕ × List (ℕ × ℕ) × ℕ

-- The certificate `q` shows the graph of `i` a rooted directed path graph with a cut of size at
-- least `K`.
private def Valid (i : MaxCutInstance) (q : Cert) : Prop :=
  i.2.1.Nodup ∧ (∀ e ∈ i.2.1, e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧ 0 < i.2.2 ∧
    (∀ e ∈ i.2.1, (∃ r ∈ q.2.2.1, r.1 = e.1) ∧ ∃ r ∈ q.2.2.1, r.1 = e.2) ∧
    q.2.1 = q.1.map Prod.fst ∧ q.2.1.Nodup ∧ (∀ t ∈ q.1, t.2 < t.1) ∧
    (∀ r ∈ q.2.2.1, r.1 < i.1 ∧ r.2 ≠ [] ∧ (r.2.map Prod.snd).Nodup ∧
      ∀ x ∈ r.2, x.2 ≠ 0 → ∃ y ∈ r.2, (x.1, y.1) ∈ q.1 ∧ x.2 = y.2 + 1) ∧
    (∀ r ∈ q.2.2.1, ∀ s ∈ q.2.2.1, r.1 ≠ s.1 →
      ((r.1, s.1) ∈ i.2.1 ∨ (s.1, r.1) ∈ i.2.1 ↔ ∃ x ∈ r.2, ∃ y ∈ s.2, x.1 = y.1)) ∧
    q.2.2.2.2.1.Nodup ∧ (∀ e ∈ q.2.2.2.2.1, e ∈ i.2.1) ∧
    (∀ e ∈ q.2.2.2.2.1, (e.1 ∈ q.2.2.2.1 ∧ e.2 ∉ q.2.2.2.1) ∨ (e.1 ∉ q.2.2.2.1 ∧ e.2 ∈ q.2.2.2.1)) ∧
    q.2.2.2.2.1.length = q.2.2.2.2.2 ∧ i.2.2 ≤ q.2.2.2.2.2

-- Size bounds on a certificate, for the length of its encoding.
private def Small (i : MaxCutInstance) (q : Cert) : Prop :=
  q.1.length ≤ 4 * i.2.1.length + 1 ∧
    (∀ t ∈ q.1, t.1 ≤ 4 * i.2.1.length ∧ t.2 ≤ 4 * i.2.1.length) ∧
    q.2.2.1.length ≤ 2 * i.2.1.length ∧
    (∀ r ∈ q.2.2.1, r.2.length ≤ 4 * i.2.1.length + 1 ∧
      ∀ x ∈ r.2, x.1 ≤ 4 * i.2.1.length ∧ x.2 ≤ 4 * i.2.1.length) ∧
    q.2.2.2.1.length ≤ 2 * i.2.1.length ∧ (∀ v ∈ q.2.2.2.1, v < i.1) ∧
    q.2.2.2.2.1.length ≤ i.2.1.length

/-! ### Completeness: compressing a representation -/

-- Keep the root and the ends of the paths of the vertices that edges touch; each kept node hangs
-- below the nearest kept node above it. Two downward paths that meet share the deeper of their
-- tops, which is kept, so the kept nodes of the paths meet exactly when the paths do.
private theorem valid_of_feasible {i : MaxCutInstance} (hw : WellFormed i)
    (hf : MaxCutFeasible i) : ∃ q, Valid i q ∧ Small i q := by
  classical
  obtain ⟨n, es, K⟩ := i
  obtain ⟨⟨hnd, hes⟩, ⟨m, T, r, hT, P, hP, hadj⟩, hK⟩ := hw
  obtain ⟨S, -, cut, hsub, hlen, hcross⟩ := hf
  dsimp only at hnd hes hadj hK hsub hlen hcross
  have hc := hT.connected
  choose a b p hpath hdown hsupp using hP
  -- The vertices that edges touch.
  let V' : Finset (Fin n) := Finset.univ.filter fun v => ∃ e ∈ es, e.1 = v ∨ e.2 = v
  have hV' (v : Fin n) : v ∈ V' ↔ ∃ e ∈ es, e.1 = v ∨ e.2 = v := by simp [V']
  have hV'card : V'.card ≤ 2 * es.length := by
    have hsub' : V'.image Fin.val ⊆ (es.map Prod.fst ++ es.map Prod.snd).toFinset := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨e, he, h | h⟩ := (hV' v).mp hv
      · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, h⟩))
      · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, h⟩))
    have h₁ := Finset.card_le_card hsub'
    rw [Finset.card_image_of_injective _ Fin.val_injective] at h₁
    have h₂ := List.toFinset_card_le (es.map Prod.fst ++ es.map Prod.snd)
    simp only [List.length_append, List.length_map] at h₂
    omega
  -- Vertices of a path are those between its ends.
  have hmem (v : Fin n) (x : Fin m) :
      x ∈ (p v).support ↔ Below T r (a v) x ∧ Below T r x (b v) :=
    ⟨below_of_mem_down hc r (p v) (hdown v),
      fun h => mem_of_below hT r (p v) (hpath v) (hdown v) h.1 h.2⟩
  -- The kept nodes.
  let X : Finset (Fin m) := insert r (V'.image a ∪ V'.image b)
  have hrX : r ∈ X := Finset.mem_insert_self _ _
  have haX (v : Fin n) (hv : v ∈ V') : a v ∈ X :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv))
  have hXcard : X.card ≤ 4 * es.length + 1 := by
    have h₁ : X.card ≤ (V'.image a ∪ V'.image b).card + 1 := Finset.card_insert_le _ _
    have h₂ : (V'.image a ∪ V'.image b).card ≤ (V'.image a).card + (V'.image b).card :=
      Finset.card_union_le _ _
    have h₃ : (V'.image a).card ≤ V'.card := Finset.card_image_le
    have h₄ : (V'.image b).card ≤ V'.card := Finset.card_image_le
    omega
  -- The nearest kept node above a node.
  let A : Fin m → Finset (Fin m) := fun y => X.filter fun z => Below T r z y ∧ z ≠ y
  have hAne (y : Fin m) (hy : y ≠ r) : (A y).Nonempty :=
    ⟨r, Finset.mem_filter.mpr ⟨hrX, below_root r y, Ne.symm hy⟩⟩
  let cp : Fin m → Fin m := fun y =>
    if h : (A y).Nonempty then Classical.choose (Finset.exists_max_image (A y) (T.dist r) h) else r
  have hcp (y : Fin m) (hy : y ≠ r) : cp y ∈ A y ∧ ∀ z ∈ A y, T.dist r z ≤ T.dist r (cp y) := by
    have h := Finset.exists_max_image (A y) (T.dist r) (hAne y hy)
    simp only [cp, hAne y hy, ↓reduceDIte]
    exact Classical.choose_spec h
  -- Kept nodes are numbered by their distance from the root, then by index.
  let key : Fin m → ℕ := fun z => T.dist r z * m + z.val
  have hkey (z : Fin m) : key z = T.dist r z * m + z.val := rfl
  have hkey_inj (x z : Fin m) (h : key x = key z) : x = z := by
    rw [hkey, hkey] at h
    have hx := x.isLt
    have hz := z.isLt
    have h₁ : (T.dist r x * m + x.val) % m = (T.dist r z * m + z.val) % m := by rw [h]
    rw [Nat.mul_add_mod_of_lt hx, Nat.mul_add_mod_of_lt hz] at h₁
    exact Fin.ext h₁
  have hkey_lt (x z : Fin m) (h : T.dist r x < T.dist r z) : key x < key z := by
    rw [hkey, hkey]
    have hx := x.isLt
    have h₁ := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at h₁
    omega
  let idx : Fin m → ℕ := fun x => (X.filter fun z => key z < key x).card
  have hidx_lt (x z : Fin m) (hz : z ∈ X) (h : key z < key x) : idx z < idx x := by
    refine Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans h⟩
    · have := hsub (Finset.mem_filter.mpr ⟨hz, h⟩)
      simp only [Finset.mem_filter, lt_irrefl, and_false] at this
  have hidx_inj (x z : Fin m) (hx : x ∈ X) (hz : z ∈ X) (h : idx x = idx z) : x = z := by
    rcases lt_trichotomy (key x) (key z) with h' | h' | h'
    · exact absurd h (hidx_lt z x hx h').ne
    · exact hkey_inj x z h'
    · exact absurd h (hidx_lt x z hz h').ne'
  have hidx_le (x : Fin m) (hx : x ∈ X) : idx x < X.card :=
    Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => by
      have := hsub hx
      simp only [Finset.mem_filter, lt_irrefl, and_false] at this⟩
  -- Positions along the path of a vertex: the number of kept nodes of the path above.
  let Kp : Fin n → Finset (Fin m) := fun v => X.filter (· ∈ (p v).support)
  let pos : Fin n → Fin m → ℕ := fun v x => ((Kp v).filter fun z => T.dist r z < T.dist r x).card
  have hKp (v : Fin n) (x : Fin m) : x ∈ Kp v ↔ x ∈ X ∧ x ∈ (p v).support := by simp [Kp]
  have haKp (v : Fin n) (hv : v ∈ V') : a v ∈ Kp v :=
    (hKp v _).mpr ⟨haX v hv, (p v).start_mem_support⟩
  have hpos_lt (v : Fin n) (x z : Fin m) (hx : x ∈ Kp v) (h : T.dist r x < T.dist r z) :
      pos v x < pos v z := by
    refine Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans h⟩
    · have := hsub (Finset.mem_filter.mpr ⟨hx, h⟩)
      simp only [Finset.mem_filter, lt_irrefl, and_false] at this
  have hpos_inj (v : Fin n) (x z : Fin m) (hx : x ∈ Kp v) (hz : z ∈ Kp v)
      (h : pos v x = pos v z) : x = z := by
    rcases lt_trichotomy (T.dist r x) (T.dist r z) with h' | h' | h'
    · exact absurd h (hpos_lt v x z hx h').ne
    · exact eq_of_below_of_below hT ((hmem v x).mp ((hKp v x).mp hx).2).2
        ((hmem v z).mp ((hKp v z).mp hz).2).2 h'
    · exact absurd h (hpos_lt v z x hz h').ne'
  have hpos_le (v : Fin n) (x : Fin m) (hx : x ∈ Kp v) : pos v x < X.card :=
    lt_of_lt_of_le (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => by
      have := hsub hx
      simp only [Finset.mem_filter, lt_irrefl, and_false] at this⟩)
      (Finset.card_le_card (Finset.filter_subset _ _))
  -- The kept node of a path just above a kept node `x` is `cp x`.
  have hpred (v : Fin n) (hv : v ∈ V') (x : Fin m) (hx : x ∈ Kp v) (h0 : pos v x ≠ 0) :
      x ≠ r ∧ cp x ∈ Kp v ∧ pos v (cp x) + 1 = pos v x := by
    have hxX := ((hKp v x).mp hx).1
    obtain ⟨hax, hxb⟩ := (hmem v x).mp ((hKp v x).mp hx).2
    have hzero (w : Fin m) (hw : ∀ z ∈ Kp v, T.dist r w ≤ T.dist r z) : pos v w = 0 := by
      simp only [pos, Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_lt]
      exact hw
    have hxa : x ≠ a v := by
      rintro rfl
      exact h0 (hzero _ fun z hz => by
        have := ((hmem v z).mp ((hKp v z).mp hz).2).1
        unfold Below at this
        omega)
    have hxr : x ≠ r := by
      rintro rfl
      exact h0 (hzero _ fun z _ => by simp)
    obtain ⟨hcpA, hcpmax⟩ := hcp x hxr
    have hcpA' := Finset.mem_filter.mp hcpA
    have h₁ := hcpmax _ (Finset.mem_filter.mpr ⟨haX v hv, hax, Ne.symm hxa⟩)
    have hcpK : cp x ∈ Kp v := (hKp v _).mpr ⟨hcpA'.1, (hmem v _).mpr
      ⟨below_of_below hT hax hcpA'.2.1 h₁, below_trans hc hcpA'.2.1 hxb⟩⟩
    have hlt := dist_lt_of_below hc hcpA'.2.1 hcpA'.2.2
    refine ⟨hxr, hcpK, ?_⟩
    have hset : (Kp v).filter (fun z => T.dist r z < T.dist r x) =
        insert (cp x) ((Kp v).filter fun z => T.dist r z < T.dist r (cp x)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hz, hzl⟩
        have hzx : Below T r z x :=
          below_of_below hT ((hmem v z).mp ((hKp v z).mp hz).2).2 hxb hzl.le
        have hle := hcpmax z (Finset.mem_filter.mpr ⟨((hKp v z).mp hz).1, hzx,
          fun h => by rw [h] at hzl; exact lt_irrefl _ hzl⟩)
        rcases hle.lt_or_eq with hlt' | heq
        · exact Or.inr ⟨hz, hlt'⟩
        · exact Or.inl (eq_of_below_of_below hT hzx hcpA'.2.1 heq)
      · rintro (rfl | ⟨hz, hzl⟩)
        · exact ⟨hcpK, hlt⟩
        · exact ⟨hz, hzl.trans hlt⟩
    have hnot : cp x ∉ (Kp v).filter fun z => T.dist r z < T.dist r (cp x) := by simp
    simp only [pos]
    rw [hset, Finset.card_insert_of_notMem hnot]
  -- Two paths meet exactly when they share a kept node.
  have hmeet (u v : Fin n) (hu : u ∈ V') (hv : v ∈ V') :
      ((p u).support.toFinset ∩ (p v).support.toFinset).Nonempty ↔ ∃ x ∈ Kp u, x ∈ Kp v := by
    constructor
    · rintro ⟨x, hx⟩
      simp only [Finset.mem_inter, List.mem_toFinset] at hx
      obtain ⟨hau, hxbu⟩ := (hmem u x).mp hx.1
      obtain ⟨hav, hxbv⟩ := (hmem v x).mp hx.2
      rcases le_total (T.dist r (a u)) (T.dist r (a v)) with h | h
      · exact ⟨a v, (hKp u _).mpr ⟨haX v hv, (hmem u _).mpr
          ⟨below_of_below hT hau hav h, below_trans hc hav hxbu⟩⟩, haKp v hv⟩
      · exact ⟨a u, haKp u hu, (hKp v _).mpr ⟨haX u hu, (hmem v _).mpr
          ⟨below_of_below hT hav hau h, below_trans hc hau hxbv⟩⟩⟩
    · rintro ⟨x, hxu, hxv⟩
      exact ⟨x, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ((hKp u x).mp hxu).2,
        List.mem_toFinset.mpr ((hKp v x).mp hxv).2⟩⟩
  -- The certificate.
  let Tr : List (ℕ × ℕ) := (X.erase r).toList.map fun y => (idx y, idx (cp y))
  let rowOf : Fin n → ℕ × List (ℕ × ℕ) := fun v =>
    (v.val, (Kp v).toList.map fun x => (idx x, pos v x))
  let rows : List (ℕ × List (ℕ × ℕ)) := V'.toList.map rowOf
  let S' : List ℕ := (S.filter fun w => ∃ e ∈ es, e.1 = w ∨ e.2 = w).toList
  have hrows (q : ℕ × List (ℕ × ℕ)) : q ∈ rows ↔ ∃ v ∈ V', rowOf v = q := by simp [rows]
  have hTr (y : Fin m) (hy : y ∈ X) (hyr : y ≠ r) : (idx y, idx (cp y)) ∈ Tr :=
    List.mem_map.mpr ⟨y, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hyr, hy⟩), rfl⟩
  refine ⟨(Tr, Tr.map Prod.fst, rows, S', cut, cut.length), ⟨hnd, fun e he =>
    ⟨(hes e he).2.2.1, (hes e he).2.2.2⟩, hK, fun e he => ?_, rfl, ?_, fun t ht => ?_,
    fun q hq => ?_, fun q hq q' hq' hne => ?_, hsub.nodup hnd, fun e he => hsub.subset he,
    fun e he => ?_, rfl, hlen⟩, ?_⟩
  · have h₁ : (⟨e.1, (hes e he).1⟩ : Fin n) ∈ V' := (hV' _).mpr ⟨e, he, Or.inl rfl⟩
    have h₂ : (⟨e.2, (hes e he).2.1⟩ : Fin n) ∈ V' := (hV' _).mpr ⟨e, he, Or.inr rfl⟩
    exact ⟨⟨_, (hrows _).mpr ⟨_, h₁, rfl⟩, rfl⟩, _, (hrows _).mpr ⟨_, h₂, rfl⟩, rfl⟩
  · simp only [Tr, List.map_map]
    refine List.Nodup.map_on (fun x hx z hz h => ?_) (Finset.nodup_toList _)
    exact hidx_inj x z (Finset.mem_of_mem_erase (Finset.mem_toList.mp hx))
      (Finset.mem_of_mem_erase (Finset.mem_toList.mp hz)) h
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hyr, hyX⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hy)
    have hcpA' := Finset.mem_filter.mp (hcp y hyr).1
    exact hidx_lt y (cp y) hcpA'.1 (hkey_lt _ _ (dist_lt_of_below hc hcpA'.2.1 hcpA'.2.2))
  · obtain ⟨v, hv, rfl⟩ := (hrows q).mp hq
    refine ⟨v.isLt, List.ne_nil_of_mem (List.mem_map_of_mem
      (Finset.mem_toList.mpr (haKp v hv))), ?_, fun x hx hx0 => ?_⟩
    · simp only [rowOf, List.map_map]
      exact List.Nodup.map_on (fun x hx z hz h => hpos_inj v x z (Finset.mem_toList.mp hx)
        (Finset.mem_toList.mp hz) h) (Finset.nodup_toList _)
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      have hz' := Finset.mem_toList.mp hz
      obtain ⟨hzr, hcpK, hpos⟩ := hpred v hv z hz' hx0
      exact ⟨(idx (cp z), pos v (cp z)), List.mem_map.mpr ⟨cp z, Finset.mem_toList.mpr hcpK, rfl⟩,
        hTr z ((hKp v z).mp hz').1 hzr, hpos.symm⟩
  · obtain ⟨u, hu, rfl⟩ := (hrows q).mp hq
    obtain ⟨v, hv, rfl⟩ := (hrows q').mp hq'
    have huv : u ≠ v := fun h => hne (congrArg Fin.val h)
    have h₁ := hadj u v huv
    rw [← hsupp u, ← hsupp v, hmeet u v hu hv] at h₁
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, huv,
      not_false_eq_true, true_and] at h₁
    rw [h₁]
    simp only [rowOf, List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨x, hxu, hxv⟩
      exact ⟨_, ⟨x, hxu, rfl⟩, _, ⟨x, hxv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hxu, rfl⟩, _, ⟨z, hzv, rfl⟩, h⟩
      have hxz := hidx_inj x z ((hKp u x).mp hxu).1 ((hKp v z).mp hzv).1 h
      exact ⟨x, hxu, hxz ▸ hzv⟩
  · have hee := hsub.subset he
    have hS (w : ℕ) (hw : ∃ e ∈ es, e.1 = w ∨ e.2 = w) : w ∈ S' ↔ w ∈ S := by
      simp only [S', Finset.mem_toList, Finset.mem_filter, hw, and_true]
    rw [hS e.1 ⟨e, hee, Or.inl rfl⟩, hS e.2 ⟨e, hee, Or.inr rfl⟩]
    exact hcross e he
  · refine ⟨?_, fun t ht => ?_, ?_, fun q hq => ?_, ?_, fun w hw => ?_, hsub.length_le⟩
    · simp only [Tr, List.length_map, Finset.length_toList]
      exact (Finset.card_erase_le).trans hXcard
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
      obtain ⟨hyr, hyX⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hy)
      have h₁ := hidx_le y hyX
      have h₂ := hidx_le (cp y) (Finset.mem_filter.mp (hcp y hyr).1).1
      dsimp only
      exact ⟨by omega, by omega⟩
    · simp only [rows, List.length_map, Finset.length_toList]
      exact hV'card
    · obtain ⟨v, hv, rfl⟩ := (hrows q).mp hq
      refine ⟨?_, fun x hx => ?_⟩
      · simp only [rowOf, List.length_map, Finset.length_toList]
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hXcard
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        have hz' := Finset.mem_toList.mp hz
        have h₁ := hidx_le z ((hKp v z).mp hz').1
        have h₂ := hpos_le v z hz'
        dsimp only
        exact ⟨by omega, by omega⟩
    · simp only [S', Finset.length_toList]
      have hsub' : S.filter (fun w => ∃ e ∈ es, e.1 = w ∨ e.2 = w) ⊆
          (es.map Prod.fst ++ es.map Prod.snd).toFinset := by
        intro w hw
        obtain ⟨-, e, he, h | h⟩ := Finset.mem_filter.mp hw
        · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, h⟩))
        · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, h⟩))
      have h₁ := Finset.card_le_card hsub'
      have h₂ := List.toFinset_card_le (es.map Prod.fst ++ es.map Prod.snd)
      simp only [List.length_append, List.length_map] at h₂
      omega
    · obtain ⟨-, e, he, h | h⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hw)
      · exact h ▸ (hes e he).1
      · exact h ▸ (hes e he).2.1

/-! ### Soundness: the tree of a certificate -/

open Classical in
-- The parent of node `j` in the certificate's tree: its listed parent, or the root `0`.
private noncomputable def parOf (Tr : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  if h : ∃ p, (j, p) ∈ Tr then Classical.choose h else 0

private theorem parOf_eq {Tr : List (ℕ × ℕ)} (hnd : (Tr.map Prod.fst).Nodup) {j p : ℕ}
    (h : (j, p) ∈ Tr) : parOf Tr j = p := by
  have hex : ∃ p, (j, p) ∈ Tr := ⟨p, h⟩
  simp only [parOf, hex, ↓reduceDIte]
  have h' := Classical.choose_spec hex
  exact congrArg Prod.snd (List.inj_on_of_nodup_map hnd h' h rfl)

private theorem parOf_le {Tr : List (ℕ × ℕ)} (hlt : ∀ t ∈ Tr, t.2 < t.1) (j : ℕ) :
    parOf Tr j ≤ j ∧ (j ≠ 0 → parOf Tr j < j) := by
  unfold parOf
  split_ifs with h
  · have := hlt _ (Classical.choose_spec h)
    exact ⟨this.le, fun _ => this⟩
  · exact ⟨Nat.zero_le _, fun hj => Nat.pos_of_ne_zero hj⟩

-- The number of steps from node `j` up to the root.
private noncomputable def lvlOf (Tr : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  if h : j ≠ 0 ∧ parOf Tr j < j then lvlOf Tr (parOf Tr j) + 1 else 0
termination_by j
decreasing_by exact h.2

private theorem lvlOf_succ {Tr : List (ℕ × ℕ)} (hlt : ∀ t ∈ Tr, t.2 < t.1) {j : ℕ}
    (hj : j ≠ 0) : lvlOf Tr j = lvlOf Tr (parOf Tr j) + 1 := by
  rw [lvlOf]
  simp only [ne_eq, hj, not_false_eq_true, (parOf_le hlt j).2 hj, and_self, ↓reduceDIte]

private theorem lvlOf_zero (Tr : List (ℕ × ℕ)) : lvlOf Tr 0 = 0 := by
  unfold lvlOf
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceDIte]

-- The certificate's tree on the nodes `0, …, m`, rooted at `0`.
@[reducible] private noncomputable def treeOf (Tr : List (ℕ × ℕ)) (hlt : ∀ t ∈ Tr, t.2 < t.1)
    (m : ℕ) : TreewidthDuality.ParentTree.{0} where
  Node := Fin (m + 1)
  root := 0
  parent j := ⟨parOf Tr j, lt_of_le_of_lt (parOf_le hlt j).1 j.isLt⟩
  depth := Fin.val
  fixed := Fin.ext (by
    have := (parOf_le hlt 0).1
    simp only [Fin.val_zero]
    omega)
  down t ht := (parOf_le hlt t).2 (fun h => ht (Fin.ext h))

-- Climbing from a node to the root through parents is a path, as levels drop at each step.
private theorem exists_climb {Tr : List (ℕ × ℕ)} (hlt : ∀ t ∈ Tr, t.2 < t.1) {m : ℕ}
    (j : Fin (m + 1)) : ∃ w : (treeOf Tr hlt m).graph.Walk j 0, w.IsPath ∧
      w.length = lvlOf Tr j ∧ ∀ z ∈ w.support, lvlOf Tr z ≤ lvlOf Tr j := by
  suffices h : ∀ k (j : Fin (m + 1)), j.val = k → ∃ w : (treeOf Tr hlt m).graph.Walk j 0,
      w.IsPath ∧ w.length = lvlOf Tr j ∧ ∀ z ∈ w.support, lvlOf Tr z ≤ lvlOf Tr j from
    h _ j rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j hj
    by_cases h0 : j = 0
    · subst h0
      exact ⟨.nil, .nil, by simp [lvlOf_zero], by simp⟩
    · have hj0 : j.val ≠ 0 := fun h => h0 (Fin.ext h)
      have hl := lvlOf_succ hlt hj0
      obtain ⟨w, hwp, hw, hsup⟩ := ih (parOf Tr j) (hj ▸ (parOf_le hlt j).2 hj0)
        ((treeOf Tr hlt m).parent j) rfl
      have hsup' : ∀ z ∈ w.support, lvlOf Tr z ≤ lvlOf Tr (parOf Tr j) := hsup
      refine ⟨.cons ((treeOf Tr hlt m).adj_parent h0) w, hwp.cons fun hjw => ?_, ?_, ?_⟩
      · have := hsup' _ hjw
        omega
      · rw [Walk.length_cons, hw]
        exact hl.symm
      · intro z hz
        rcases (Walk.mem_support_iff _).mp hz with rfl | hz
        · exact le_rfl
        · have := hsup' z hz
          omega

-- In the certificate's tree, the distance from the root is the level: the climbing path is the
-- only path.
private theorem dist_treeOf {Tr : List (ℕ × ℕ)} (hlt : ∀ t ∈ Tr, t.2 < t.1) {m : ℕ}
    (j : Fin (m + 1)) : (treeOf Tr hlt m).graph.dist 0 j = lvlOf Tr j := by
  have hT := (treeOf Tr hlt m).isTree
  obtain ⟨w, hwp, hw, -⟩ := exists_climb hlt j
  obtain ⟨g, hg, hgl⟩ := hT.connected.exists_path_of_dist 0 j
  have he : g = w.reverse := congrArg Subtype.val <|
    (hT.isAcyclic.subsingleton_path _ _).elim ⟨g, hg⟩ ⟨w.reverse, hwp.reverse⟩
  rw [← hgl, he, Walk.length_reverse, hw]

-- The node `x` of the tree on `0, …, m` (cut off at `m`).
private def nodeOf (m x : ℕ) : Fin (m + 1) := ⟨min x m, Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem nodeOf_val {m x : ℕ} (h : x ≤ m) : (nodeOf m x).val = x := by
  simp [nodeOf, h]

-- The nodes listed in a row, ordered by position, form a downward path of the certificate's tree
-- from the node at position `0`.
private theorem exists_row_walk {Tr : List (ℕ × ℕ)} (hlt : ∀ t ∈ Tr, t.2 < t.1)
    (hnd : (Tr.map Prod.fst).Nodup) {m : ℕ} {L : List (ℕ × ℕ)} (hm : ∀ x ∈ L, x.1 ≤ m)
    (hpos : (L.map Prod.snd).Nodup)
    (hpred : ∀ x ∈ L, x.2 ≠ 0 → ∃ y ∈ L, (x.1, y.1) ∈ Tr ∧ x.2 = y.2 + 1) (k : ℕ) (x : ℕ)
    (hx : (x, k) ∈ L) : ∃ t, (t, 0) ∈ L ∧
      ∃ w : (treeOf Tr hlt m).graph.Walk (nodeOf m t) (nodeOf m x), w.IsPath ∧
        (∀ d ∈ w.darts, (treeOf Tr hlt m).graph.dist 0 d.fst <
          (treeOf Tr hlt m).graph.dist 0 d.snd) ∧
        w.support.toFinset = ((L.filter fun q => q.2 ≤ k).map fun q => nodeOf m q.1).toFinset := by
  have huniq (q q' : ℕ × ℕ) (hq : q ∈ L) (hq' : q' ∈ L) (h : q.2 = q'.2) : q = q' :=
    List.inj_on_of_nodup_map hpos hq hq' h
  induction k generalizing x with
  | zero =>
    refine ⟨x, hx, .nil, .nil, by simp, ?_⟩
    ext z
    simp only [Walk.support_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_singleton, List.mem_toFinset, List.mem_map, List.mem_filter, nonpos_iff_eq_zero,
      decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hq0⟩, rfl⟩
      rw [huniq q (x, 0) hq hx hq0]
  | succ k ih =>
    obtain ⟨y, hy, hxy, hyk⟩ := hpred _ hx (Nat.succ_ne_zero k)
    have hyk' : y.2 = k := by simp only at hyk; omega
    have hy' : (y.1, k) ∈ L := by rw [← hyk']; exact hy
    obtain ⟨t, ht, w, hwp, hwd, hws⟩ := ih y.1 hy'
    have hxm := hm _ hx
    have hym := hm _ hy
    have hpar : parOf Tr x = y.1 := parOf_eq hnd hxy
    have hyx : y.1 < x := hlt _ hxy
    have hx0 : nodeOf m x ≠ 0 := fun h => by
      have := congrArg Fin.val h
      rw [nodeOf_val hxm] at this
      simp only [Fin.val_zero] at this
      omega
    have hparent : (treeOf Tr hlt m).parent (nodeOf m x) = nodeOf m y.1 :=
      Fin.ext (by
        change parOf Tr (nodeOf m x).val = (nodeOf m y.1).val
        rw [nodeOf_val hxm, nodeOf_val hym, hpar])
    have hadj : (treeOf Tr hlt m).graph.Adj (nodeOf m y.1) (nodeOf m x) :=
      hparent ▸ ((treeOf Tr hlt m).adj_parent hx0).symm
    have hlv : (treeOf Tr hlt m).graph.dist 0 (nodeOf m y.1) <
        (treeOf Tr hlt m).graph.dist 0 (nodeOf m x) := by
      rw [dist_treeOf, dist_treeOf, nodeOf_val hxm, nodeOf_val hym,
        lvlOf_succ hlt (by omega : x ≠ 0), hpar]
      omega
    have hnot : nodeOf m x ∉ w.support := fun hz => by
      have := (below_of_mem_down (treeOf Tr hlt m).isTree.connected 0 w hwd hz).2
      unfold Below at this
      omega
    refine ⟨t, ht, w.concat hadj, hwp.concat hnot hadj, fun d hd => ?_, ?_⟩
    · rw [Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact hwd d hd
      · exact hlv
    · rw [Walk.support_concat, List.toFinset_append, hws]
      ext z
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_singleton]
      constructor
      · rintro (⟨q, ⟨hq, hqk⟩, rfl⟩ | rfl)
        · exact ⟨q, ⟨hq, by omega⟩, rfl⟩
        · exact ⟨(x, k + 1), ⟨hx, le_rfl⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hqk⟩, rfl⟩
        rcases Nat.lt_or_ge q.2 (k + 1) with h | h
        · exact Or.inl ⟨q, ⟨hq, by omega⟩, rfl⟩
        · right
          rw [huniq q (x, k + 1) hq hx (by simp only; omega)]

-- The rows' paths are downward paths of the certificate's tree, each other vertex takes a leaf of
-- its own below the root, and the listed cut edges form a cut of the instance.
private theorem wellFormed_of_valid {i : MaxCutInstance} {q : Cert} (h : Valid i q) :
    WellFormed i ∧ MaxCutFeasible i := by
  classical
  obtain ⟨n, es, K⟩ := i
  obtain ⟨Tr, chs, rows, S, C, c⟩ := q
  dsimp only [Valid] at h
  obtain ⟨hnd, hes, hK, hend, rfl, hchs, hlt, hrow, hpair, hCnd, hCsub, hCcross, rfl, hKc⟩ := h
  have hvert (e : ℕ × ℕ) (he : e ∈ es) : e.1 < n ∧ e.2 < n := by
    obtain ⟨⟨r, hr, h₁⟩, t, ht, h₂⟩ := hend e he
    exact ⟨h₁ ▸ (hrow r hr).1, h₂ ▸ (hrow t ht).1⟩
  refine ⟨⟨⟨hnd, fun e he => ⟨(hvert e he).1, (hvert e he).2, (hes e he).1, (hes e he).2⟩⟩, ?_,
    hK⟩, ?_⟩
  · -- A bound on the listed nodes, and the tree on `0, …, M + n`.
    let M : ℕ := (rows.map fun r => (r.2.map Prod.fst).sum).sum
    have hMr (r : ℕ × List (ℕ × ℕ)) (hr : r ∈ rows) (x : ℕ × ℕ) (hx : x ∈ r.2) : x.1 ≤ M := by
      have h₁ : x.1 ≤ (r.2.map Prod.fst).sum := List.le_sum_of_mem (List.mem_map_of_mem hx)
      have h₂ : (r.2.map Prod.fst).sum ≤ M :=
        List.le_sum_of_mem
          (List.mem_map_of_mem (f := fun r : ℕ × List (ℕ × ℕ) => (r.2.map Prod.fst).sum) hr)
      omega
    let m := M + n
    let F := treeOf Tr hlt m
    let Pv : Fin n → Finset (Fin (m + 1)) := fun v =>
      if h : ∃ r ∈ rows, r.1 = v.val then
        ((Classical.choose h).2.map fun q => nodeOf m q.1).toFinset
      else {nodeOf m (M + 1 + v.val)}
    have hiso (w : Fin n) (hw : ¬∃ r ∈ rows, r.1 = w.val) (e : ℕ × ℕ) (he : e ∈ es) :
        e.1 ≠ w.val ∧ e.2 ≠ w.val := by
      obtain ⟨⟨r, hr, h₁⟩, t, ht, h₂⟩ := hend e he
      exact ⟨fun h => hw ⟨r, hr, h₁.trans h⟩, fun h => hw ⟨t, ht, h₂.trans h⟩⟩
    have hleaf (w : Fin n) : (nodeOf m (M + 1 + w.val)).val = M + 1 + w.val :=
      nodeOf_val (by have := w.isLt; omega)
    have hlisted (w : Fin n) (hw : ∃ r ∈ rows, r.1 = w.val) (z : Fin (m + 1)) (hz : z ∈ Pv w) :
        z.val ≤ M := by
      simp only [Pv, hw, ↓reduceDIte, List.mem_toFinset, List.mem_map] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have := hMr _ (Classical.choose_spec hw).1 x hx
      rw [nodeOf_val (by omega)]
      exact this
    refine ⟨m + 1, F.graph, 0, F.isTree, Pv, fun v => ?_, fun u v huv => ?_⟩
    · by_cases h : ∃ r ∈ rows, r.1 = v.val
      · have hR := (Classical.choose_spec h).1
        obtain ⟨-, hne, hpos, hpred⟩ := hrow _ hR
        obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image (Classical.choose h).2.toFinset Prod.snd
          ⟨_, List.mem_toFinset.mpr (List.head_mem hne)⟩
        obtain ⟨t, -, w, hwp, hwd, hws⟩ := exists_row_walk hlt hchs (m := m)
          (fun x hx => (hMr _ hR x hx).trans (Nat.le_add_right _ _)) hpos hpred b.2 b.1
          (List.mem_toFinset.mp hb)
        refine ⟨nodeOf m t, nodeOf m b.1, w, hwp, hwd, ?_⟩
        rw [hws]
        simp only [Pv, h, ↓reduceDIte]
        rw [List.filter_eq_self.mpr fun q hq => by
          simpa using hbmax q (List.mem_toFinset.mpr hq)]
      · refine ⟨nodeOf m (M + 1 + v.val), nodeOf m (M + 1 + v.val), .nil, .nil, by simp, ?_⟩
        simp only [Pv, h, ↓reduceDIte, Walk.support_nil, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq]
    · have hne' : u.val ≠ v.val := fun h => huv (Fin.ext h)
      simp only [Cslib.Complexity.Karp.edgeGraph, fromRel_adj, ne_eq, huv, not_false_eq_true,
        true_and]
      by_cases hu : ∃ r ∈ rows, r.1 = u.val <;> by_cases hv : ∃ r ∈ rows, r.1 = v.val
      · obtain ⟨hRu, hRu'⟩ := Classical.choose_spec hu
        obtain ⟨hRv, hRv'⟩ := Classical.choose_spec hv
        have h₁ := hpair _ hRu _ hRv (by rw [hRu', hRv']; exact hne')
        rw [hRu', hRv'] at h₁
        rw [h₁]
        simp only [Pv, hu, hv, ↓reduceDIte]
        constructor
        · rintro ⟨x, hx, y, hy, hxy⟩
          refine ⟨nodeOf m x.1, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr
            (List.mem_map_of_mem hx), List.mem_toFinset.mpr ?_⟩⟩
          rw [hxy]
          exact List.mem_map_of_mem (f := fun q : ℕ × ℕ => nodeOf m q.1) hy
        · rintro ⟨z, hz⟩
          simp only [Finset.mem_inter, List.mem_toFinset, List.mem_map] at hz
          obtain ⟨⟨x, hx, rfl⟩, y, hy, hyx⟩ := hz
          refine ⟨x, hx, y, hy, ?_⟩
          have h₂ := congrArg Fin.val hyx
          have hxM := hMr _ hRu x hx
          have hyM := hMr _ hRv y hy
          rw [nodeOf_val (by omega), nodeOf_val (by omega)] at h₂
          exact h₂.symm
      · have hv' := hiso v hv
        refine iff_of_false (fun h => ?_) fun ⟨z, hz⟩ => ?_
        · rcases h with h | h
          · exact (hv' _ h).2 rfl
          · exact (hv' _ h).1 rfl
        · have h₁ := hlisted u hu z (Finset.mem_inter.mp hz).1
          have h₂ := (Finset.mem_inter.mp hz).2
          simp only [Pv, hv, ↓reduceDIte, Finset.mem_singleton] at h₂
          rw [h₂, hleaf] at h₁
          omega
      · have hu' := hiso u hu
        refine iff_of_false (fun h => ?_) fun ⟨z, hz⟩ => ?_
        · rcases h with h | h
          · exact (hu' _ h).1 rfl
          · exact (hu' _ h).2 rfl
        · have h₁ := hlisted v hv z (Finset.mem_inter.mp hz).2
          have h₂ := (Finset.mem_inter.mp hz).1
          simp only [Pv, hu, ↓reduceDIte, Finset.mem_singleton] at h₂
          rw [h₂, hleaf] at h₁
          omega
      · have hu' := hiso u hu
        refine iff_of_false (fun h => ?_) fun ⟨z, hz⟩ => ?_
        · rcases h with h | h
          · exact (hu' _ h).1 rfl
          · exact (hu' _ h).2 rfl
        · simp only [Pv, hu, hv, ↓reduceDIte, Finset.mem_inter, Finset.mem_singleton] at hz
          have h₁ := congrArg Fin.val (hz.1.symm.trans hz.2)
          rw [hleaf, hleaf] at h₁
          omega
  · refine ⟨S.toFinset.filter (· < n), fun v hv => (Finset.mem_filter.mp hv).2, es.filter (· ∈ C),
      List.filter_sublist, ?_, fun e he => ?_⟩
    · have hperm : (es.filter (· ∈ C)).Perm C :=
        (List.perm_ext_iff_of_nodup (hnd.filter _) hCnd).mpr fun a => by
          simp only [List.mem_filter, decide_eq_true_eq]
          exact ⟨fun h => h.2, fun h => ⟨hCsub a h, h⟩⟩
      rw [hperm.length_eq]
      exact hKc
    · simp only [List.mem_filter, decide_eq_true_eq] at he
      have hv := hvert e he.1
      simp only [Finset.mem_filter, List.mem_toFinset, hv.1, hv.2, and_true]
      exact hCcross e he.2

/-! ### The check on raw bit strings -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open BanksWinner (natEqRaw arcEqRaw arcRaw arcRaw_eq nodupRaw nodupRaw_nat nodupRaw_pair
  polyNodupRaw)

-- Raw pairs are `δ(a) b`; a raw row is `δ(v) L` with `L` a raw list of `δ(node) position`.
-- Numbers are compared by their decoded values.

-- In the context `δ(n) T`, the raw row `r = δ(v) L`: its vertex is below `n`, it has entries,
-- they are distinct with distinct positions, and every entry `q` not at position `0` has an
-- entry `y` just above it: `T` lists the node of `y` as the parent of the node of `q`, and the
-- position of `q` is one more.
private def rowRaw (c r : List Bool) : Bool :=
  let L := afterFrame r
  decide (decodeNat (firstFrame r) < decodeNat (firstFrame c)) && !frameCountEq [] L &&
    nodupRaw false L &&
    allF (fun L q => allF (fun q y => !natEqRaw (afterFrame q) (afterFrame y) ||
      natEqRaw (firstFrame q) (firstFrame y)) q L) L L &&
    allF (fun c q => (afterFrame q).isEmpty || anyF (fun c y =>
      arcRaw (firstFrame c) (firstFrame (afterFrame c)) (firstFrame y) &&
        decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (afterFrame y) + 1))
      (delimit (firstFrame c) ++ q) (afterFrame c)) (delimit (afterFrame c) ++ L) L

-- In the context `δ(E) r`, the raw rows `r` and `t` have the same vertex, or an edge joins their
-- vertices exactly when their lists share a node.
private def pairRaw (c t : List Bool) : Bool :=
  let r := afterFrame c
  natEqRaw (firstFrame r) (firstFrame t) ||
    ((arcRaw (firstFrame c) (firstFrame r) (firstFrame t) ||
        arcRaw (firstFrame c) (firstFrame t) (firstFrame r)) ==
      anyF (fun M y => anyF (fun y z => natEqRaw (firstFrame y) (firstFrame z)) y M)
        (afterFrame t) (afterFrame r))

-- In the context `S`, the raw edge `e` has exactly one end in `S`.
private def crossRaw (S e : List Bool) : Bool :=
  anyF natEqRaw (firstFrame e) S != anyF natEqRaw (afterFrame e) S

-- The raw instance `x = δ(n) δ(E) K` against the raw certificate
-- `w = δ(T) δ(chs) δ(R) δ(S) δ(C) c`.
private def checkRaw (x w : List Bool) : Bool :=
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  let T := firstFrame w
  let chs := firstFrame (afterFrame w)
  let R := firstFrame (afterFrame (afterFrame w))
  let S := firstFrame (afterFrame (afterFrame (afterFrame w)))
  let C := firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w))))
  let c := afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w))))
  nodupRaw false E &&
    allF (fun E e => !natEqRaw (firstFrame e) (afterFrame e) &&
      !arcRaw E (afterFrame e) (firstFrame e)) E E && !K.isEmpty &&
    allF (fun R e => anyF (fun e r => natEqRaw (firstFrame e) (firstFrame r)) e R &&
      anyF (fun e r => natEqRaw (afterFrame e) (firstFrame r)) e R) R E &&
    all2 (fun _ a t => natEqRaw a (firstFrame t)) [] chs T && nodupRaw true chs &&
    allF (fun _ t => decide (decodeNat (afterFrame t) < decodeNat (firstFrame t))) [] T &&
    allF rowRaw (delimit (firstFrame x) ++ T) R && allF (fun c r => allF pairRaw
      (delimit (firstFrame c) ++ r) (afterFrame c)) (delimit E ++ R) R &&
    nodupRaw false C && allF (fun E e => arcRaw E (firstFrame e) (afterFrame e)) E C &&
    allF crossRaw S C && frameCountEq c C && decide (decodeNat K ≤ decodeNat c)

private theorem checkRaw_eq {x w : List Bool} {i : MaxCutInstance} {q : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some q) : checkRaw x w = true ↔ Valid i q := by
  classical
  obtain ⟨n, es, K⟩ := i
  obtain ⟨Tr, chs, rows, S, C, c⟩ := q
  have nat_of {p : List Bool} {k : ℕ} (h : bitDecode p = some k) : decodeNat p = k :=
    Option.some.inj h
  have pt_of {p : List Bool} {a : ℕ × ℕ} (h : bitDecode p = some a) :
      decodeNat (firstFrame p) = a.1 ∧ decodeNat (afterFrame p) = a.2 :=
    ⟨nat_of (decode_pair_fields h).1, nat_of (decode_pair_fields h).2⟩
  obtain ⟨hn, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hT, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hchs, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hR, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hS, hw₄⟩ := decode_pair_fields hw₃
  obtain ⟨hC, hc⟩ := decode_pair_fields hw₄
  have hedge : allF (fun E e => !natEqRaw (firstFrame e) (afterFrame e) &&
      !arcRaw E (afterFrame e) (firstFrame e)) (firstFrame (afterFrame x))
      (firstFrame (afterFrame x)) = es.all fun e => decide (e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) := by
    refine allF_decode hE fun b e hb => ?_
    obtain ⟨h₁, h₂⟩ := pt_of hb
    rw [natEqRaw, arcRaw_eq hE, h₁, h₂]
    by_cases h₃ : e.1 = e.2 <;> by_cases h₄ : (e.2, e.1) ∈ es <;>
      simp [h₃, h₄, eq_comm (a := e.2)]
  have hends : allF (fun R e => anyF (fun e r => natEqRaw (firstFrame e) (firstFrame r)) e R &&
      anyF (fun e r => natEqRaw (afterFrame e) (firstFrame r)) e R)
      (firstFrame (afterFrame (afterFrame w))) (firstFrame (afterFrame x)) =
      es.all fun e => decide ((∃ r ∈ rows, r.1 = e.1) ∧ ∃ r ∈ rows, r.1 = e.2) := by
    refine allF_decode hE fun b e hb => ?_
    obtain ⟨h₁, h₂⟩ := pt_of hb
    rw [anyF_decode hR (Q := fun r => decide (r.1 = e.1)) fun t r ht => by
        rw [natEqRaw, nat_of (decode_pair_fields ht).1, h₁],
      anyF_decode hR (Q := fun r => decide (r.1 = e.2)) fun t r ht => by
        rw [natEqRaw, nat_of (decode_pair_fields ht).1, h₂]]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
  have hpar : allF (fun _ t => decide (decodeNat (afterFrame t) < decodeNat (firstFrame t))) []
      (firstFrame w) = Tr.all fun t => decide (t.2 < t.1) := by
    refine allF_decode hT fun b t hb => ?_
    obtain ⟨h₁, h₂⟩ := pt_of hb
    rw [h₁, h₂]
  have hrow : allF rowRaw (delimit (firstFrame x) ++ firstFrame w)
      (firstFrame (afterFrame (afterFrame w))) =
      rows.all fun r => decide (r.1 < n ∧ r.2 ≠ [] ∧ (r.2.map Prod.snd).Nodup ∧
        ∀ x ∈ r.2, x.2 ≠ 0 → ∃ y ∈ r.2, (x.1, y.1) ∈ Tr ∧ x.2 = y.2 + 1) := by
    refine allF_decode hR fun b r hb => ?_
    obtain ⟨v, L⟩ := r
    obtain ⟨hv, hL⟩ := decode_pair_fields hb
    have hne : (!frameCountEq [] (afterFrame b)) = decide (L ≠ []) := by
      rw [frameCountEq_decode hL, show decodeNat [] = 0 from rfl]
      cases L <;> simp
    have hsame : allF (fun L q => allF (fun q y => !natEqRaw (afterFrame q) (afterFrame y) ||
        natEqRaw (firstFrame q) (firstFrame y)) q L) (afterFrame b) (afterFrame b) =
        L.all fun q => L.all fun y => decide (q.2 = y.2 → q.1 = y.1) := by
      refine allF_decode hL fun t q ht => ?_
      refine allF_decode hL fun t' y ht' => ?_
      obtain ⟨h₁, h₂⟩ := pt_of ht
      obtain ⟨h₃, h₄⟩ := pt_of ht'
      rw [natEqRaw, natEqRaw, h₁, h₂, h₃, h₄]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      constructor
      · rintro (h | h) h'
        · exact absurd h'.symm h
        · exact h.symm
      · intro h
        by_cases h' : y.2 = q.2
        · exact Or.inr (h h'.symm).symm
        · exact Or.inl h'
    have hpred : allF (fun c q => (afterFrame q).isEmpty || anyF (fun c y =>
        arcRaw (firstFrame c) (firstFrame (afterFrame c)) (firstFrame y) &&
          decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (afterFrame y) + 1))
        (delimit (firstFrame c) ++ q) (afterFrame c)) (delimit (firstFrame w) ++ afterFrame b)
        (afterFrame b) = L.all fun x => decide (x.2 ≠ 0 → ∃ y ∈ L, (x.1, y.1) ∈ Tr ∧
          x.2 = y.2 + 1) := by
      refine allF_decode hL fun t z ht => ?_
      obtain ⟨h₁, h₂⟩ := pt_of ht
      simp only [firstFrame_delimit, afterFrame_delimit]
      rw [anyF_decode hL (Q := fun y => decide ((z.1, y.1) ∈ Tr ∧ z.2 = y.2 + 1))
        fun t' y ht' => by
          obtain ⟨h₃, h₄⟩ := pt_of ht'
          simp only [firstFrame_delimit, afterFrame_delimit, arcRaw_eq hT, h₁, h₂, h₃,
            h₄, List.contains_eq_mem, Bool.decide_and]]
      have h₅ : (afterFrame t).isEmpty = decide (z.2 = 0) := by
        rw [← h₂]
        simp only [decodeNat_eq_zero_iff]
        cases afterFrame t <;> simp
      rw [h₅, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.decide_and,
        Bool.and_eq_true]
      constructor
      · rintro (h | h) h'
        · exact absurd h h'
        · exact h
      · intro h
        by_cases h' : z.2 = 0
        · exact Or.inl h'
        · exact Or.inr (h h')
    simp only [rowRaw, firstFrame_delimit, afterFrame_delimit, nat_of hv, nat_of hn, hne,
      nodupRaw_pair hL, hsame, hpred]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    have hnd : (L.Nodup ∧ ∀ q ∈ L, ∀ y ∈ L, q.2 = y.2 → q.1 = y.1) ↔ (L.map Prod.snd).Nodup :=
      ⟨fun h => h.1.map_on fun q hq y hy hqy => Prod.ext (h.2 q hq y hy hqy) hqy,
        fun h => ⟨h.of_map _, fun q hq y hy hqy =>
          congrArg Prod.fst (List.inj_on_of_nodup_map h hq hy hqy)⟩⟩
    rw [← hnd]
    simp only [and_assoc]
  have hpair : allF (fun c r => allF pairRaw (delimit (firstFrame c) ++ r) (afterFrame c))
      (delimit (firstFrame (afterFrame x)) ++ firstFrame (afterFrame (afterFrame w)))
      (firstFrame (afterFrame (afterFrame w))) =
      rows.all fun r => rows.all fun t => decide (r.1 ≠ t.1 →
        ((r.1, t.1) ∈ es ∨ (t.1, r.1) ∈ es ↔ ∃ y ∈ r.2, ∃ z ∈ t.2, y.1 = z.1)) := by
    refine allF_decode hR fun b r hb => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hR fun b' t hb' => ?_
    obtain ⟨hv, hL⟩ := decode_pair_fields hb
    obtain ⟨hv', hL'⟩ := decode_pair_fields hb'
    have hshare : anyF (fun M y => anyF (fun y z => natEqRaw (firstFrame y) (firstFrame z)) y M)
        (afterFrame b') (afterFrame b) = decide (∃ y ∈ r.2, ∃ z ∈ t.2, y.1 = z.1) := by
      rw [anyF_decode hL (Q := fun y => decide (∃ z ∈ t.2, z.1 = y.1)) fun u y hu => by
        rw [anyF_decode hL' (Q := fun z => decide (z.1 = y.1)) fun u' z hu' => by
          rw [natEqRaw, (pt_of hu).1, (pt_of hu').1]]
        rw [Bool.eq_iff_iff]
        simp only [List.any_eq_true, decide_eq_true_eq]]
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨y, hy, z, hz, h⟩ => ⟨y, hy, z, hz, h.symm⟩,
        fun ⟨y, hy, z, hz, h⟩ => ⟨y, hy, z, hz, h.symm⟩⟩
    simp only [pairRaw, firstFrame_delimit, afterFrame_delimit]
    rw [hshare]
    simp only [natEqRaw, arcRaw_eq hE, nat_of hv, nat_of hv', List.contains_eq_mem]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← Bool.decide_or,
      decide_eq_decide]
    constructor
    · rintro (h | h) hne
      · exact absurd h.symm hne
      · exact h
    · intro h
      by_cases h' : r.1 = t.1
      · exact Or.inl h'.symm
      · exact Or.inr (h h')
  have hsubC : allF (fun E e => arcRaw E (firstFrame e) (afterFrame e))
      (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame
        w))))) = C.all fun e => decide (e ∈ es) := by
    refine allF_decode hC fun b e hb => ?_
    rw [arcRaw_eq hE, (pt_of hb).1, (pt_of hb).2, List.contains_eq_mem]
  have hcross : allF crossRaw (firstFrame (afterFrame (afterFrame (afterFrame w))))
      (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w))))) =
      C.all fun e => decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)) := by
    refine allF_decode hC fun b e hb => ?_
    have hin (a : List Bool) : anyF natEqRaw a (firstFrame (afterFrame (afterFrame (afterFrame
        w)))) = decide (decodeNat a ∈ S) := by
      rw [anyF_decode hS (Q := fun s => decide (s = decodeNat a)) fun u s hu => by
        rw [natEqRaw, nat_of hu]]
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, decide_eq_true_eq, exists_eq_right]
    rw [crossRaw, hin, hin, (pt_of hb).1, (pt_of hb).2]
    by_cases h₁ : e.1 ∈ S <;> by_cases h₂ : e.2 ∈ S <;> simp [h₁, h₂]
  have hzip : chs = Tr.map Prod.fst ↔
      chs.length = Tr.length ∧ ∀ p ∈ chs.zip Tr, p.2.1 = p.1 := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_right_iff, List.forall₂_iff_zip]
    simp only [Prod.forall, eq_comm]
  have hK0 : (afterFrame (afterFrame x)).isEmpty = decide (K = 0) := by
    rw [← nat_of hK]
    simp only [decodeNat_eq_zero_iff]
    cases afterFrame (afterFrame x) <;> simp
  simp only [checkRaw]
  rw [nodupRaw_pair hE, hedge, hK0, hends, all2_decode hchs hT (Q := fun a t => decide (t.1 = a))
    fun a b v t ha hb => by rw [natEqRaw, nat_of ha, nat_of (decode_pair_fields hb).1],
    nodupRaw_nat hchs, hpar, hrow, hpair, nodupRaw_pair hC, hsubC, hcross,
    frameCountEq_decode hC, nat_of hK, nat_of hc]
  simp only [Valid, hzip, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, Nat.pos_iff_ne_zero, ne_eq, and_assoc]

/-! ### The raw check takes polynomial time -/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private theorem polyCheckRaw : IsPolyTime fun s => checkRaw (firstFrame s) (afterFrame s) := by
  have pF {a : List Bool → List Bool} (ha : IsPolyTime a) : IsPolyTime fun s => firstFrame (a s) :=
    ha.comp polyFirstFrame
  have pA {a : List Bool → List Bool} (ha : IsPolyTime a) : IsPolyTime fun s => afterFrame (a s) :=
    ha.comp polyAfterFrame
  have f1 : IsPolyTime fun s => firstFrame s := polyFirstFrame
  have a1 : IsPolyTime fun s => afterFrame s := polyAfterFrame
  have pEq {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s => natEqRaw (a s) (b s) :=
    polyNatEq hb ha
  have pArcEq {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s => arcEqRaw (a s) (b s) :=
    combine Bool.and (polyNatEq (pF hb) (pF ha)) (polyNatEq (pA hb) (pA ha))
  have pArc {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
      (hc : IsPolyTime c) : IsPolyTime fun s => arcRaw (a s) (b s) (c s) :=
    polyAnyF (P := arcEqRaw) (pArcEq f1 a1) (polyPack hb hc) ha
  have pAbove : IsPolyTime fun s =>
      arcRaw (firstFrame (firstFrame s)) (firstFrame (afterFrame (firstFrame s)))
        (firstFrame (afterFrame s)) && decide (decodeNat (afterFrame (afterFrame (firstFrame s))) =
          decodeNat (afterFrame (afterFrame s)) + 1) := by
    have h₁ : IsPolyTime fun s => decide (decodeNat (afterFrame (afterFrame (firstFrame s))) =
        decodeNat (afterFrame (afterFrame s)) + 1) := by
      convert polyNatEq (pA (pA f1)) (polyEncodeAdd (pA a1) (polyConst (encodeNat 1)))
        using 2 with s
      simp
    exact combine Bool.and (pArc (pF f1) (pF (pA f1)) (pF a1)) h₁
  have pRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) := by
    have hL := pA a1
    have hsame : IsPolyTime fun s => allF (fun q y => !natEqRaw (afterFrame q) (afterFrame y) ||
        natEqRaw (firstFrame q) (firstFrame y)) (afterFrame s) (firstFrame s) :=
      polyAllF (P := fun q y => !natEqRaw (afterFrame q) (afterFrame y) ||
        natEqRaw (firstFrame q) (firstFrame y))
        (combine Bool.or (polyNotB (pEq (pA f1) (pA a1))) (pEq (pF f1) (pF a1))) a1 f1
    have hpred : IsPolyTime fun s => (afterFrame (afterFrame s)).isEmpty ||
        anyF (fun c y => arcRaw (firstFrame c) (firstFrame (afterFrame c)) (firstFrame y) &&
          decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (afterFrame y) + 1))
          (delimit (firstFrame (firstFrame s)) ++ afterFrame s) (afterFrame (firstFrame s)) :=
      combine Bool.or ((pA a1).comp polyIsEmpty)
        (polyAnyF (P := fun c y => arcRaw (firstFrame c) (firstFrame (afterFrame c))
          (firstFrame y) && decide (decodeNat (afterFrame (afterFrame c)) =
            decodeNat (afterFrame y) + 1)) pAbove (polyPack (pF f1) a1) (pA f1))
    exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (pF a1) (pF f1)) (polyNotB (polyFrameCountEq (polyConst []) hL)))
      (polyNodupRaw false hL))
      (polyAllF (P := fun L q => allF (fun q y => !natEqRaw (afterFrame q) (afterFrame y) ||
        natEqRaw (firstFrame q) (firstFrame y)) q L) hsame hL hL))
      (polyAllF (P := fun c q => (afterFrame q).isEmpty || anyF (fun c y =>
        arcRaw (firstFrame c) (firstFrame (afterFrame c)) (firstFrame y) &&
          decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (afterFrame y) + 1))
        (delimit (firstFrame c) ++ q) (afterFrame c)) hpred (polyPack (pA f1) hL) hL)
  have pPair : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) := by
    have hr := pA f1
    have hshare : IsPolyTime fun s => anyF (fun y z => natEqRaw (firstFrame y) (firstFrame z))
        (afterFrame s) (firstFrame s) :=
      polyAnyF (P := fun y z => natEqRaw (firstFrame y) (firstFrame z)) (pEq (pF f1) (pF a1))
        a1 f1
    exact combine Bool.or (pEq (pF hr) (pF a1)) (combine (· == ·)
      (combine Bool.or (pArc (pF f1) (pF hr) (pF a1)) (pArc (pF f1) (pF a1) (pF hr)))
      (polyAnyF (P := fun M y => anyF (fun y z => natEqRaw (firstFrame y) (firstFrame z)) y M)
        hshare (pA a1) (pA hr)))
  have pCross : IsPolyTime fun s => crossRaw (firstFrame s) (afterFrame s) :=
    combine (· != ·) (polyAnyF (P := natEqRaw) (pEq f1 a1) (pF a1) f1)
      (polyAnyF (P := natEqRaw) (pEq f1 a1) (pA a1) f1)
  have hE := pF (pA f1)
  have hK := pA (pA f1)
  have hT := pF a1
  have hchs := pF (pA a1)
  have hR := pF (pA (pA a1))
  have hS := pF (pA (pA (pA a1)))
  have hC := pF (pA (pA (pA (pA a1))))
  have hc := pA (pA (pA (pA (pA a1))))
  have hedge : IsPolyTime fun s => !natEqRaw (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) && !arcRaw (firstFrame s) (afterFrame (afterFrame s))
        (firstFrame (afterFrame s)) :=
    combine Bool.and (polyNotB (pEq (pF a1) (pA a1))) (polyNotB (pArc f1 (pA a1) (pF a1)))
  have hend : IsPolyTime fun s => anyF (fun e r => natEqRaw (firstFrame e) (firstFrame r))
      (afterFrame s) (firstFrame s) && anyF (fun e r => natEqRaw (afterFrame e) (firstFrame r))
      (afterFrame s) (firstFrame s) :=
    combine Bool.and
      (polyAnyF (P := fun e r => natEqRaw (firstFrame e) (firstFrame r)) (pEq (pF f1) (pF a1))
        a1 f1)
      (polyAnyF (P := fun e r => natEqRaw (afterFrame e) (firstFrame r)) (pEq (pA f1) (pF a1))
        a1 f1)
  have hzip : IsPolyTime fun s => natEqRaw (firstFrame (afterFrame s))
      (firstFrame (afterFrame (afterFrame s))) :=
    pEq (pF a1) (pF (pA a1))
  have hlt : IsPolyTime fun s => decide (decodeNat (afterFrame (afterFrame s)) <
      decodeNat (firstFrame (afterFrame s))) :=
    polyNatLt (pA a1) (pF a1)
  have hpairs : IsPolyTime fun s => allF pairRaw
      (delimit (firstFrame (firstFrame s)) ++ afterFrame s) (afterFrame (firstFrame s)) :=
    polyAllF (P := pairRaw) pPair (polyPack (pF f1) a1) (pA f1)
  have hsub : IsPolyTime fun s => arcRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    pArc f1 (pF a1) (pA a1)
  have hKc : IsPolyTime fun s => decide (decodeNat (afterFrame (afterFrame (firstFrame s))) ≤
      decodeNat (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame
        (afterFrame s))))))) := by
    convert polyNotB (polyNatLt hc hK) using 2 with s
    simp only [← decide_not, Nat.not_lt]
  simp only [checkRaw]
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNodupRaw false hE)
    (polyAllF (P := fun E e => !natEqRaw (firstFrame e) (afterFrame e) &&
      !arcRaw E (afterFrame e) (firstFrame e)) hedge hE hE))
    (polyNotB (hK.comp polyIsEmpty)))
    (polyAllF (P := fun R e => anyF (fun e r => natEqRaw (firstFrame e) (firstFrame r)) e R &&
      anyF (fun e r => natEqRaw (afterFrame e) (firstFrame r)) e R) hend hR hE))
    (polyAll2 (P := fun _ a t => natEqRaw a (firstFrame t)) hzip (polyConst []) hchs hT))
    (polyNodupRaw true hchs))
    (polyAllF (P := fun _ t => decide (decodeNat (afterFrame t) < decodeNat (firstFrame t))) hlt
      (polyConst []) hT))
    (polyAllF (P := rowRaw) pRow (polyPack (pF f1) hT) hR))
    (polyAllF (P := fun c r => allF pairRaw (delimit (firstFrame c) ++ r) (afterFrame c)) hpairs
      (polyPack hE hR) hR))
    (polyNodupRaw false hC))
    (polyAllF (P := fun E e => arcRaw E (firstFrame e) (afterFrame e)) hsub hE hC))
    (polyAllF (P := crossRaw) pCross hS hC))
    (polyFrameCountEq hc hC)) hKc

/-! ### Membership -/

-- A certificate within the bounds of `Small` has an encoding at most cubic in the length of the
-- encoded instance: its numbers are small, except the vertices, which are below `n`.
private theorem length_cert_le {x : List Bool} {i : MaxCutInstance} {q : Cert}
    (hx : bitDecode x = some i) (hv : Valid i q) (hq : Small i q) :
    (bitEncode q).length ≤ 4000 * (x.length + 1) ^ 3 := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨Tr, chs, rows, S, C, c⟩ := q
  dsimp only [Valid] at hv
  dsimp only [Small] at hq
  obtain ⟨-, -, -, hend, rfl, -, -, hrow, -, -, hCsub, -, rfl, -⟩ := hv
  obtain ⟨hTl, hTb, hRl, hRb, hSl, hSb, hCl⟩ := hq
  have hE : es.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    have h₁ : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
    have h₂ := MinimumEquivalentDigraph.size_decodeNat_le (firstFrame x)
    have h₃ := length_frames x
    rw [h₁] at h₂
    omega
  have hvert (e : ℕ × ℕ) (he : e ∈ es) : e.1 < n ∧ e.2 < n := by
    obtain ⟨⟨r, hr, h₁⟩, t, ht, h₂⟩ := hend e he
    exact ⟨h₁ ▸ (hrow r hr).1, h₂ ▸ (hrow t ht).1⟩
  generalize x.length = m at hE hn ⊢
  have hsz (a : ℕ) : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
  have hlow (a : ℕ) (h : a < n) : a.size ≤ m + 1 := (Nat.size_le_size h.le).trans hn
  have hpt (p : ℕ × ℕ) (h₁ : p.1 ≤ 4 * es.length) (h₂ : p.2 ≤ 4 * es.length) :
      (bitEncode p).length ≤ 12 * m + 1 := by
    have := hsz p.1
    have := hsz p.2
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hT : (bitEncode Tr).length ≤ (4 * m + 1) * (24 * m + 3) :=
    (MinimumEquivalentDigraph.length_encode_list_le Tr (12 * m + 1)
      fun t ht => hpt t (hTb t ht).1 (hTb t ht).2).trans (Nat.mul_le_mul (by omega) (by omega))
  have hchs : (bitEncode (Tr.map Prod.fst)).length ≤ (4 * m + 1) * (8 * m + 1) := by
    refine (MinimumEquivalentDigraph.length_encode_list_le _ (4 * m) fun a ha => ?_).trans
      (Nat.mul_le_mul (by simp only [List.length_map]; omega) (by omega))
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    rw [BinaryNatEncoding.length_bitEncode]
    have := hsz t.1
    have := (hTb t ht).1
    omega
  have hrowB (r : ℕ × List (ℕ × ℕ)) (hr : r ∈ rows) : (bitEncode r).length ≤ 200 * (m + 1) ^ 2 := by
    obtain ⟨hLl, hLb⟩ := hRb r hr
    have hL : (bitEncode r.2).length ≤ (4 * m + 1) * (24 * m + 3) :=
      (MinimumEquivalentDigraph.length_encode_list_le r.2 (12 * m + 1)
        fun p hp => hpt p (hLb p hp).1 (hLb p hp).2).trans (Nat.mul_le_mul (by omega) (by omega))
    have hvl : (bitEncode r.1).length ≤ m + 1 := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact hlow _ (hrow r hr).1
    change (delimit (bitEncode r.1) ++ bitEncode r.2).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith
  have hR : (bitEncode rows).length ≤ 2 * m * (400 * (m + 1) ^ 2 + 1) :=
    (MinimumEquivalentDigraph.length_encode_list_le rows _ hrowB).trans
      (Nat.mul_le_mul (by omega) (by omega))
  have hS : (bitEncode S).length ≤ 2 * m * (2 * m + 3) :=
    (MinimumEquivalentDigraph.length_encode_list_le S (m + 1) fun a ha => by
      rw [BinaryNatEncoding.length_bitEncode]
      exact hlow _ (hSb a ha)).trans (Nat.mul_le_mul (by omega) (by omega))
  have hC : (bitEncode C).length ≤ m * (6 * m + 9) :=
    (MinimumEquivalentDigraph.length_encode_list_le C (3 * m + 4) fun e he => by
      have := hvert e (hCsub e he)
      have h₁ := hlow _ this.1
      have h₂ := hlow _ this.2
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      omega).trans (Nat.mul_le_mul (by omega) (by omega))
  have hc := hsz C.length
  change (delimit (bitEncode Tr) ++ (delimit (bitEncode (Tr.map Prod.fst)) ++
    (delimit (bitEncode rows) ++ (delimit (bitEncode S) ++ (delimit (bitEncode C) ++
      bitEncode C.length))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **SIMPLE MAX CUT for rooted directed path graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutRootedDirectedPathGraphs_mem_NP :
    simpleMaxCutRootedDirectedPathGraphsDec ∈ Cslib.Complexity.NP := by
  -- The verifier: the instance and the certificate decode, and the raw check passes.
  let verify : List Bool × List Bool → Bool := fun q =>
    (bitDecode (α := MaxCutInstance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
      checkRaw q.1 q.2
  have hver : IsPolyTime verify := by
    have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
      Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
    have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
    have hI : PolyDecodable MaxCutInstance :=
      polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hp)
        polyDecodable_nat)
    have hQ : PolyDecodable Cert :=
      polyDecodable_prod (polyDecodable_list hp) (polyDecodable_prod
        (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_list hp)))
          (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
            (polyDecodable_prod (polyDecodable_list hp) polyDecodable_nat))))
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hc : IsPolyTime fun s =>
        checkRaw (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (firstFrame s))
          (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (afterFrame s)) := by
      simpa [Function.comp_def] using (polyPack hx hw).comp polyCheckRaw
    refine polyFromRaw (combine Bool.and (combine Bool.and (hI _ hx) (hQ _ hw)) hc) fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]
  refine ⟨Polynomial.C 4000 * (Polynomial.X + 1) ^ 3, verify, hver, fun x => ?_⟩
  cases hx : bitDecode (α := MaxCutInstance) x with
  | none => simp [simpleMaxCutRootedDirectedPathGraphsDec, hx, verify]
  | some i =>
    simp only [simpleMaxCutRootedDirectedPathGraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨q, hv, hs⟩ := valid_of_feasible hw hf
      refine ⟨bitEncode q, by simpa using length_cert_le hx hv hs, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (checkRaw_eq hx (bitDecode_bitEncode q)).mpr hv
    · rintro ⟨w, -, hv⟩
      cases hq : bitDecode (α := Cert) w with
      | none => simp [verify, hq] at hv
      | some q =>
        simp only [verify, hx, hq, Option.isSome_some, Bool.true_and] at hv
        exact wellFormed_of_valid ((checkRaw_eq hx hq).mp hv)

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphs
