/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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

/-! ### Checking the decoded certificate -/

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (size_le_self)

-- Synthesize the decisions for the individual checks separately.
private instance instDecidableValid (i : MaxCutInstance) (q : Cert) : Decidable (Valid i q) := by
  unfold Valid
  repeat' first | refine @instDecidableAnd _ _ ?_ ?_ | infer_instance

attribute [local fun_prop] PolyRaw.le

private theorem polyValid : PolyRaw (fun z : MaxCutInstance × Cert => decide (Valid z.1 z.2)) := by
  have nodup {α : Type} [inst : DecidableEq α] (l : List α) :
      decide l.Nodup = decide (l.dedup = l) := Bool.decide_congr List.dedup_eq_self.symm
  have impl (p q : Prop) [hp : Decidable p] [hq : Decidable q] :
      decide (¬p → q) = decide (p ∨ q) := Bool.decide_congr or_iff_not_imp_left.symm
  classical
  simp only [Valid, Bool.decide_and, List.decide_forall_mem, List.decide_exists_mem,
    Bool.decide_or, Bool.decide_iff_dist, Bool.beq_eq_decide_eq, ne_eq, decide_not, nodup, impl]
  fun_prop

/-! ### Membership -/

-- A certificate within the bounds of `Small` has an encoding at most cubic in the length of the
-- encoded instance: its numbers are small, except the vertices, which are below `n`.
private theorem length_cert_le {i : MaxCutInstance} {q : Cert} (hv : Valid i q) (hq : Small i q) :
    (bitEncode q).length ≤ 4000 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨Tr, chs, rows, S, C, c⟩ := q
  dsimp only [Valid] at hv
  dsimp only [Small] at hq
  obtain ⟨-, -, -, -, rfl, -, -, hrow, -, -, hCsub, -, rfl, -⟩ := hv
  obtain ⟨hTl, hTb, hRl, hRb, hSl, hSb, hCl⟩ := hq
  have hE : (bitEncode es).length ≤ (bitEncode (n, es, K)).length :=
    (PolyRaw.length_encode_fst_le (es, K)).trans (PolyRaw.length_encode_snd_le (n, es, K))
  have hn : (bitEncode n).length ≤ (bitEncode (n, es, K)).length :=
    PolyRaw.length_encode_fst_le (n, es, K)
  generalize (bitEncode (n, es, K)).length = m at hE hn ⊢
  have hes := (PolyRaw.length_le_encode_list es).trans hE
  have hpt (p : ℕ × ℕ) (h₁ : p.1 ≤ 4 * es.length) (h₂ : p.2 ≤ 4 * es.length) :
      (bitEncode p).length ≤ 12 * m + 1 := by
    have := size_le_self p.1
    have := size_le_self p.2
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hT : (bitEncode Tr).length ≤ (4 * m + 1) * (24 * m + 3) :=
    (PolyRaw.length_encode_list_le Tr (12 * m + 1)
      fun t ht => hpt t (hTb t ht).1 (hTb t ht).2).trans (Nat.mul_le_mul (by omega) (by omega))
  have hchs : (bitEncode (Tr.map Prod.fst)).length ≤ (4 * m + 1) * (8 * m + 1) := by
    refine (PolyRaw.length_encode_list_le _ (4 * m) fun a ha => ?_).trans
      (Nat.mul_le_mul (by simp only [List.length_map]; omega) (by omega))
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    rw [BinaryNatEncoding.length_bitEncode]
    exact (size_le_self t.1).trans ((hTb t ht).1.trans (Nat.mul_le_mul_left _ hes))
  have hrowB (r : ℕ × List (ℕ × ℕ)) (hr : r ∈ rows) : (bitEncode r).length ≤ 200 * (m + 1) ^ 2 := by
    obtain ⟨hLl, hLb⟩ := hRb r hr
    have hL : (bitEncode r.2).length ≤ (4 * m + 1) * (24 * m + 3) :=
      (PolyRaw.length_encode_list_le r.2 (12 * m + 1)
        fun p hp => hpt p (hLb p hp).1 (hLb p hp).2).trans (Nat.mul_le_mul (by omega) (by omega))
    have hvl := (PolyRaw.length_encode_nat_mono (hrow r hr).1.le).trans hn
    rw [PolyRaw.length_encode_prod]
    nlinarith
  have hR : (bitEncode rows).length ≤ 2 * m * (400 * (m + 1) ^ 2 + 1) :=
    (PolyRaw.length_encode_list_le rows _ hrowB).trans (Nat.mul_le_mul (by omega) (by omega))
  have hS : (bitEncode S).length ≤ 2 * m * (2 * m + 1) :=
    (PolyRaw.length_encode_list_le S m fun a ha =>
      (PolyRaw.length_encode_nat_mono (hSb a ha).le).trans hn).trans
        (Nat.mul_le_mul_right _ (by omega))
  have hC : (bitEncode C).length ≤ m * (2 * m + 1) :=
    (PolyRaw.length_encode_list_le C m fun e he =>
      (PolyRaw.length_encode_mem_le (hCsub e he)).trans hE).trans
        (Nat.mul_le_mul_right _ (hCl.trans hes))
  have hc := (size_le_self C.length).trans (hCl.trans hes)
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **SIMPLE MAX CUT for rooted directed path graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutRootedDirectedPathGraphs_mem_NP :
    simpleMaxCutRootedDirectedPathGraphsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  have ci : PolyCanonical MaxCutInstance := polyCanonical_prod cn (polyCanonical_prod cp cn)
  have di : PolyDecodable MaxCutInstance := polyDecodable_prod dn (polyDecodable_prod dp dn)
  have cq : PolyCanonical Cert := polyCanonical_prod cp (polyCanonical_prod (polyCanonical_list cn)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cp))
      (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod cp cn))))
  have dq : PolyDecodable Cert := polyDecodable_prod dp (polyDecodable_prod (polyDecodable_list dn)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dp))
      (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod dp dn))))
  refine mem_NP_of_polyRaw ci di cq dq (P := fun i => WellFormed i ∧ MaxCutFeasible i)
    (fun x => ?_) polyValid (fun i q h => wellFormed_of_valid (of_decide_eq_true h))
    (Polynomial.C 4000 * (Polynomial.X + 1) ^ 3) ?_
  · cases hx : bitDecode (α := MaxCutInstance) x <;>
      simp [simpleMaxCutRootedDirectedPathGraphsDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨q, hv, hs⟩ := valid_of_feasible hw hf
    exact ⟨q, decide_eq_true hv, by simpa using length_cert_le hv hs⟩

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphs
