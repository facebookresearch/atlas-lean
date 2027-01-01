/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan.Transport
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Tactic.Ring
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Group

/-!
# Word bounds for the rotations of tree paths

If two distinct generators of a `PathRotations` family have intersecting supports, they act
doubly transitively on the union of those supports and yield a short commutator moving at
most four points. On a large orbit one conjugate can be chosen to intersect that support
in exactly one point, giving a three-cycle.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan

open Equiv Equiv.Perm Finset

variable {V : Type} [DecidableEq V] [Fintype V] {A : Set (Perm V)} {s : Finset V}

/-- Every generator is a cycle. Two distinct generators with intersecting supports have
orientations in which their lists start with the same nonempty interval. The rest of the
lists are disjoint from that interval and each other, and are not both empty. -/
def PathRotations (A : Set (Perm V)) : Prop :=
  (∀ a ∈ A, a.IsCycle) ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬Disjoint a.support b.support →
    ∃ u x y : List V, u ≠ [] ∧ (x ≠ [] ∨ y ≠ []) ∧ (u ++ x ++ y).Nodup ∧
      (a = (u ++ x).formPerm ∨ a⁻¹ = (u ++ x).formPerm) ∧
      (b = (u ++ y).formPerm ∨ b⁻¹ = (u ++ y).formPerm)

/-- Every ordered pair of distinct points of `s` can be moved to every other such pair. -/
private def Pairs (H : Subgroup (Perm V)) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ∃ g ∈ H, g x = u ∧ g y = v

-- The shared interval has a unique exit `w`. No nonidentity power on the cycle can
-- preserve this interval: that power would fix the exit, and hence every point of the cycle.
private theorem split_pair {a b : Perm V} (ha : a.IsCycle) {w : V}
    (hw : w ∈ a.support) (hw' : w ∈ b.support) (exit : a w ∉ b.support)
    (arc : ∀ z ∈ a.support, z ∈ b.support → z ≠ w → a z = b z)
    {x y : V} (hx : x ∈ a.support) (hy : y ∈ a.support) (hne : x ≠ y) :
    ∃ n : ℕ, (a ^ n) x ∈ b.support ∧ (a ^ n) y ∉ b.support := by
  by_contra! he
  obtain ⟨k, hk⟩ := ha.exists_pow_eq (mem_support.mp hx) (mem_support.mp hy)
  have comm (n : ℕ) (z : V) : (a ^ k) ((a ^ n) z) = (a ^ n) ((a ^ k) z) := by
    rw [← Perm.mul_apply, ← Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
  let C : Set V := ↑a.support ∩ ↑b.support
  have hC : Set.MapsTo (⇑(a ^ k)) C C := by
    rintro z ⟨hz, hz'⟩
    refine ⟨pow_apply_mem_support.mpr hz, ?_⟩
    obtain ⟨n, rfl⟩ := ha.exists_pow_eq (mem_support.mp hx) (mem_support.mp hz)
    rw [comm, hk]
    exact he n hz'
  have bij := ((Set.toFinite C).injOn_iff_bijOn_of_mapsTo hC).mp (a ^ k).injective.injOn
  obtain ⟨z, ⟨hz, hz'⟩, ez⟩ := bij.surjOn (show w ∈ C from ⟨hw, hw'⟩)
  have ze : z = w := by
    by_contra hn
    have ec : a z ∈ C := ⟨apply_mem_support.mpr hz, by
      rw [arc z hz hz' hn]; exact apply_mem_support.mpr hz'⟩
    have eq : (a ^ k) (a z) = a w := by simpa [ez] using comm 1 z
    exact exit (eq ▸ hC ec).2
  subst z
  obtain ⟨m, em⟩ := ha.exists_pow_eq (mem_support.mp hw) (mem_support.mp hx)
  exact hne (by simpa [em, ez, hk] using (comm m w).symm)

private theorem pairs_of_crossing {H : Subgroup (Perm V)} {a b : Perm V}
    (ha : a.IsCycle) (hb : b.IsCycle) (ma : a ∈ H) (mb : b ∈ H) {w : V}
    (wa : w ∈ a.support) (wb : w ∈ b.support) (ea : a w ∉ b.support) (eb : b w ∉ a.support)
    (arc : ∀ z ∈ a.support, z ∈ b.support → z ≠ w → a z = b z) :
    Pairs H (a.support ∪ b.support) := by
  let D (x y : V) := ∃ g ∈ H, g x = a w ∧ g y = b w
  have pull {x y : V} {g : Perm V} (hg : g ∈ H) (h : D (g x) (g y)) : D x y := by
    obtain ⟨f, hf, ex, ey⟩ := h
    exact ⟨f * g, H.mul_mem hf hg, ex, ey⟩
  have cross {x y : V} (hx : x ∈ a.support) (hy : y ∈ b.support)
      (e : x ∉ b.support ∨ y ∉ a.support) : D x y := by
    obtain ⟨i, hi⟩ := ha.exists_pow_eq (mem_support.mp hx)
      (mem_support.mp (apply_mem_support.mpr wa))
    obtain ⟨j, hj⟩ := hb.exists_pow_eq (mem_support.mp hy)
      (mem_support.mp (apply_mem_support.mpr wb))
    rcases e with e | e
    · exact ⟨a ^ i * b ^ j, H.mul_mem (H.pow_mem ma i) (H.pow_mem mb j),
        by rw [Perm.mul_apply, pow_apply_eq_self_of_apply_eq_self (notMem_support.mp e), hi],
        by rw [Perm.mul_apply, hj, pow_apply_eq_self_of_apply_eq_self (notMem_support.mp eb)]⟩
    · exact ⟨b ^ j * a ^ i, H.mul_mem (H.pow_mem mb j) (H.pow_mem ma i),
        by rw [Perm.mul_apply, hi, pow_apply_eq_self_of_apply_eq_self (notMem_support.mp ea)],
        by rw [Perm.mul_apply, pow_apply_eq_self_of_apply_eq_self (notMem_support.mp e), hj]⟩
  have left {x y : V} (hx : x ∈ a.support) (hy : y ∈ a.support) (ne : x ≠ y) : D x y := by
    obtain ⟨n, h₁, h₂⟩ := split_pair ha wa wb ea arc hy hx ne.symm
    exact pull (H.pow_mem ma n) (cross (pow_apply_mem_support.mpr hx) h₁ (.inl h₂))
  have right {x y : V} (hx : x ∈ b.support) (hy : y ∈ b.support) (ne : x ≠ y) : D x y := by
    obtain ⟨n, h₁, h₂⟩ := split_pair hb wb wa eb (fun z p q r => (arc z q p r).symm) hx hy ne
    exact pull (H.pow_mem mb n) (cross h₁ (pow_apply_mem_support.mpr hy) (.inr h₂))
  have allPairs {x y : V} (hx : x ∈ a.support ∪ b.support) (hy : y ∈ a.support ∪ b.support)
      (ne : x ≠ y) : D x y := by
    by_cases hxa : x ∈ a.support
    · by_cases hya : y ∈ a.support
      · exact left hxa hya ne
      · exact cross hxa ((mem_union.mp hy).resolve_left hya) (.inr hya)
    have hxb := (mem_union.mp hx).resolve_left hxa
    by_cases hyb : y ∈ b.support
    · exact right hxb hyb ne
    obtain ⟨n, hn⟩ := hb.exists_pow_eq (mem_support.mp hxb) (mem_support.mp wb)
    apply pull (H.pow_mem mb n)
    apply left (hn.symm ▸ wa) _ ((b ^ n).injective.ne ne)
    rw [pow_apply_eq_self_of_apply_eq_self (notMem_support.mp hyb)]
    exact (mem_union.mp hy).resolve_right hyb
  intro x hx y hy ne u hu v hv ne'
  obtain ⟨g, hg, ex, ey⟩ := allPairs hx hy ne
  obtain ⟨f, hf, eu, ev⟩ := allPairs hu hv ne'
  exact ⟨f⁻¹ * g, H.mul_mem (H.inv_mem hf) hg, by rw [Perm.mul_apply, ex, ← eu]; simp,
    by rw [Perm.mul_apply, ey, ← ev]; simp⟩

-- Away from these four sites the two orders of traversing the paths agree.
private theorem short_commutator {a b : Perm V} {w z : V}
    (wb : w ∈ b.support) (ea : a w ∉ b.support) (eb : b w ∉ a.support)
    (arc : ∀ y ∈ a.support, y ∈ b.support → y ≠ w → a y = b y)
    (back : ∀ y ∈ a.support, y ∈ b.support → y ≠ z → ∃ u, a u = y ∧ b u = y) :
    a * b * a⁻¹ * b⁻¹ ≠ 1 ∧ (a * b * a⁻¹ * b⁻¹).support.card ≤ 4 := by
  let d := a * b * a⁻¹ * b⁻¹
  have eq (x) : d ((b * a) x) = a (b x) := by simp [d]
  constructor
  · intro e
    change d = 1 at e
    have h := eq w
    rw [e, Perm.one_apply, Perm.mul_apply, notMem_support.mp ea, notMem_support.mp eb] at h
    exact ea (h.symm ▸ apply_mem_support.mpr wb)
  let t : Finset V := {w, a⁻¹ w, a⁻¹ z, b⁻¹ z}
  have sub : d.support ⊆ t.map (b * a).toEmbedding := by
    intro y hy
    obtain ⟨x, rfl⟩ := (b * a).surjective y
    refine mem_map.mpr ⟨x, ?_, rfl⟩
    have ne := mem_support.mp hy
    rw [eq, Perm.mul_apply] at ne
    by_contra hn
    simp only [t, mem_insert, mem_singleton, not_or] at hn
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hn
    by_cases hx : x ∈ a.support
    · by_cases kx : x ∈ b.support
      · have ex := arc x hx kx h₁
        have hw : a x ≠ w := fun e => h₂ (by rw [← e]; simp)
        rw [← ex] at ne
        exact ne (arc _ (apply_mem_support.mpr hx) (ex.symm ▸ apply_mem_support.mpr kx) hw)
      · rw [notMem_support.mp kx] at ne
        have e : a x ≠ z := fun e => h₃ (by rw [← e]; simp)
        obtain ⟨u, hu, hv⟩ := back _ (apply_mem_support.mpr hx) (mem_support.mpr ne.symm) e
        have := a.injective hu
        subst u
        exact kx (mem_support.mpr (hv.trans_ne (mem_support.mp hx)))
    · rw [notMem_support.mp hx] at ne
      by_cases kx : x ∈ b.support
      · have e : b x ≠ z := fun e => h₄ (by rw [← e]; simp)
        obtain ⟨u, hu, hv⟩ := back _ (mem_support.mpr ne) (apply_mem_support.mpr kx) e
        have := b.injective hv
        subst u
        exact hx (mem_support.mpr (hu.trans_ne (mem_support.mp kx)))
      · exact ne (by rw [notMem_support.mp kx, notMem_support.mp hx])
  exact (card_le_card sub).trans (by rw [card_map]; exact card_le_four)

private def Mixed (A : Set (Perm V)) (s : Finset V) : Prop :=
  Pairs (Subgroup.closure A) s ∧
    ∃ d : Perm V, Cost A d 6 ∧ d ≠ 1 ∧ d.support ⊆ s ∧ d.support.card ≤ 4

omit [Fintype V] in
private theorem split_rotation (l : List V) (w : V) (x : List V) :
    (l ++ w :: x).formPerm = (l ++ [w]).formPerm * (w :: x).formPerm := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp [List.formPerm_cons_cons]
    | cons b l =>
      simp only [List.cons_append] at ih
      simp only [List.cons_append, List.formPerm_cons_cons a b, ih, mul_assoc]

private theorem branch {l x : List V} {w : V} (hn : (l ++ w :: x).Nodup) (hx : x ≠ []) :
    (l ++ w :: x).formPerm.IsCycle ∧ (l ++ w :: x).formPerm.support = (l ++ w :: x).toFinset ∧
    (l ++ w :: x).formPerm w ∈ x ∧
    ∀ z ∈ l, (l ++ w :: x).formPerm z = (l ++ [w]).formPerm z := by
  have hlen : 2 ≤ (l ++ w :: x).length := by simp; have := List.length_pos_iff.mpr hx; omega
  refine ⟨List.isCycle_formPerm hn hlen, List.support_formPerm_of_nodup _ hn ?_, ?_, ?_⟩
  · intro z h
    simp [h] at hlen
  · obtain ⟨v, t, rfl⟩ := List.exists_cons_of_ne_nil hx
    have he : v ∉ l ++ [w] := by
      intro hv
      exact (List.disjoint_of_nodup_append (show ((l ++ [w]) ++ v :: t).Nodup by
        simpa using hn)) hv List.mem_cons_self
    rw [split_rotation, Perm.mul_apply, List.formPerm_apply_head _ _ _ hn.of_append_right,
      List.formPerm_apply_of_notMem he]
    exact List.mem_cons_self
  · intro z hz
    rw [split_rotation, Perm.mul_apply, List.formPerm_apply_of_notMem (hn.disjoint hz)]

private theorem proper {l x y : List V} {w : V} {i j : ℕ}
    (hn : (l ++ w :: (x ++ y)).Nodup) (hx : x ≠ []) (hy : y ≠ [])
    (ca : Cost A (l ++ w :: x).formPerm i) (cb : Cost A (l ++ w :: y).formPerm j)
    (bound : i + j ≤ 3) : Mixed A (l ++ w :: (x ++ y)).toFinset := by
  let a := (l ++ w :: x).formPerm
  let b := (l ++ w :: y).formPerm
  have hnd : ((l ++ [w]) ++ x ++ y).Nodup := by simpa using hn
  have hx' : (l ++ w :: x).Nodup := by simpa using hnd.of_append_left
  have hy' : (l ++ w :: y).Nodup := by
    have h := (List.nodup_append'.mp hnd.of_append_left).1.append hnd.of_append_right
      (fun _ e => hnd.disjoint (List.mem_append_left _ e))
    simpa using h
  obtain ⟨ha, sa, aw, fa⟩ := branch hx' hx
  obtain ⟨hb, sb, bw, fb⟩ := branch hy' hy
  have dis := hn.of_append_right.of_cons.disjoint
  have wa : w ∈ a.support := by simp [a, sa]
  have wb : w ∈ b.support := by simp [b, sb]
  have ea : a w ∉ b.support := by
    rw [show b.support = _ from sb, List.mem_toFinset, ← List.singleton_append, ← List.append_assoc]
    exact fun e => (List.mem_append.mp e).elim (hnd.of_append_left.disjoint.symm aw) (dis aw)
  have eb : b w ∉ a.support := by
    rw [show a.support = _ from sa, List.mem_toFinset, ← List.singleton_append, ← List.append_assoc]
    exact hnd.disjoint.symm bw
  have common {v} (h : v ∈ a.support) (k : v ∈ b.support) : v ∈ l ∨ v = w := by
    simp only [a, b, sa, sb, List.mem_toFinset, List.mem_append, List.mem_cons] at h k
    exact h.elim Or.inl fun e => e.elim Or.inr fun p =>
      k.elim Or.inl fun f => Or.inr (f.resolve_right (dis p))
  have arc (v) (h : v ∈ a.support) (k : v ∈ b.support) (e : v ≠ w) : a v = b v := by
    have hl := (common h k).resolve_right e
    exact (fa v hl).trans (fb v hl).symm
  let r := (l ++ [w]).formPerm
  have back (v) (h : v ∈ a.support) (k : v ∈ b.support) (e : v ≠ r w) :
      ∃ u, a u = v ∧ b u = v := by
    obtain ⟨u, rfl⟩ := r.surjective v
    have h' : r u ∈ l ++ [w] := by simpa using common h k
    have hu : u ∈ l := (List.mem_append.mp (List.mem_of_formPerm_apply_mem h')).resolve_right
      (by simpa using show u ≠ w from fun q => e (congrArg r q))
    exact ⟨u, fa u hu, fb u hu⟩
  have un : (l ++ w :: (x ++ y)).toFinset = a.support ∪ b.support := by
    ext v
    simp only [a, b, sa, sb, List.mem_toFinset, List.mem_append, List.mem_cons, mem_union]
    tauto
  rw [un]
  obtain ⟨hne, hcard⟩ := short_commutator wb ea eb arc back
  refine ⟨pairs_of_crossing ha hb ca.mem cb.mem wa wb ea eb arc,
    a * b * a⁻¹ * b⁻¹, (((ca.mul cb).mul ca.inv).mul cb.inv).mono (by omega), hne, ?_, hcard⟩
  apply (support_mul_le _ _).trans
  rw [support_inv]
  refine union_subset ((support_mul_le _ _).trans ?_) subset_union_right
  rw [support_inv]
  exact union_subset (support_mul_le _ _) subset_union_left

private theorem with_tail {l x y : List V} {w : V}
    (hn : (l ++ w :: (x ++ y)).Nodup) (hx : x ≠ [])
    (ca : Cost A (l ++ w :: x).formPerm 1) (cb : Cost A (l ++ w :: y).formPerm 1)
    (nb : (l ++ w :: y).formPerm ≠ 1) : Mixed A (l ++ w :: (x ++ y)).toFinset := by
  by_cases hy : y = []
  · subst y
    simp only [List.append_nil] at hn ⊢
    have hl : l ≠ [] := by rintro rfl; simp at nb
    have cp : Cost A (w :: x).formPerm 2 := by
      have h := cb.inv.mul ca
      rwa [split_rotation l w x, inv_mul_cancel_left] at h
    have h' : (l ++ [w]).Nodup := (show ((l ++ [w]) ++ x).Nodup by simpa using hn).of_append_left
    have eq : (l ++ [w]).formPerm = (w :: l).formPerm :=
      List.formPerm_eq_of_isRotated h' List.isRotated_append
    rw [eq] at cb
    have hrot : (w :: (x ++ l)).Nodup := by
      simpa using List.nodup_append_comm.mp hn
    have ht := proper (l := []) (w := w) hrot hx hl cp cb (by decide)
    have un : (l ++ w :: x).toFinset = (w :: (x ++ l)).toFinset := by
      ext z
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
      tauto
    rw [un]
    exact ht
  · exact proper hn hx hy ca cb (by decide)

private theorem overlap (h : PathRotations A) {a b : Perm V} (ha : a ∈ A) (hb : b ∈ A)
    (hne : a ≠ b) (hi : ¬Disjoint a.support b.support) : Mixed A (a.support ∪ b.support) := by
  obtain ⟨u, x, y, hu, hxy, hn, ra, rb⟩ := h.2 a ha b hb hne hi
  have orient {p : Perm V} {t : List V} (hp : p ∈ A) (nd : t.Nodup)
      (eq : p = t.formPerm ∨ p⁻¹ = t.formPerm) :
      Cost A t.formPerm 1 ∧ t.formPerm ≠ 1 ∧ p.support = t.toFinset := by
    have hh : Cost A t.formPerm 1 ∧ t.formPerm.IsCycle ∧ p.support = t.formPerm.support := by
      rcases eq with e | e
      · rw [← e]
        exact ⟨.gen hp, h.1 p hp, rfl⟩
      · rw [← e]
        exact ⟨.inv (.gen hp), (h.1 p hp).inv, (support_inv p).symm⟩
    refine ⟨hh.1, hh.2.1.ne_one, hh.2.2.trans (List.support_formPerm_of_nodup t nd ?_)⟩
    intro v e
    exact hh.2.1.ne_one (by rw [e, List.formPerm_singleton])
  have uy := hn.of_append_left.of_append_left.append hn.of_append_right
    (fun _ e => hn.disjoint (List.mem_append_left _ e))
  obtain ⟨ca, na, sa⟩ := orient ha hn.of_append_left ra
  obtain ⟨cb, nb, sb⟩ := orient hb uy rb
  have un : a.support ∪ b.support = (u ++ (x ++ y)).toFinset := by
    rw [sa, sb]
    ext z
    simp only [List.mem_toFinset, List.mem_append, mem_union]
    tauto
  rw [un]
  obtain ⟨l, w, rfl⟩ : ∃ l w, u = l ++ [w] := ⟨_, _, (List.dropLast_append_getLast hu).symm⟩
  rw [List.append_assoc] at hn
  simp only [List.append_assoc, List.singleton_append] at hn ca cb na nb ⊢
  rcases hxy with hx | hy
  · exact with_tail hn hx ca cb nb
  · have perm : (l ++ w :: (x ++ y)).Perm (l ++ w :: (y ++ x)) :=
      List.Perm.append_left l (List.Perm.cons _ List.perm_append_comm)
    have he : (l ++ w :: (x ++ y)).toFinset = (l ++ w :: (y ++ x)).toFinset := by
      ext z
      exact List.mem_toFinset.trans (perm.mem_iff.trans List.mem_toFinset.symm)
    rw [he]
    exact with_tail (perm.nodup_iff.mp hn) hy cb ca na

omit [DecidableEq V] [Fintype V] in
private theorem separate [Finite V] {H : Subgroup (Perm V)} (h : Pairs H s) (hs : 11 ≤ s.card)
    {t : Finset V} (ht : t ⊆ s) (hc : t.card ≤ 4) {x : V} (hx : x ∈ t) :
    ∃ g ∈ H, g x = x ∧ ∀ y ∈ t, y ≠ x → g y ∉ t := by
  classical
  let _ := Fintype.ofFinite V
  let K := univ.filter (fun g : Perm V => g ∈ H ∧ g x = x)
  have mem (g : Perm V) : g ∈ K ↔ g ∈ H ∧ g x = x := by simp [K]
  have pos : 0 < K.card := card_pos.mpr ⟨1, (mem 1).mpr ⟨H.one_mem, rfl⟩⟩
  let T := t.erase x
  let S := s.erase x
  let F (p : V × V) := K.filter (fun g => g p.1 = p.2)
  -- Translate a fiber once for each possible target. The images are pairwise disjoint.
  have small (p : V × V) (hp : p ∈ T ×ˢ T) : 10 * (F p).card ≤ K.card := by
    obtain ⟨hz, hzt⟩ := mem_erase.mp (mem_product.mp hp).2
    have act (w : V) : ∃ a ∈ H, a x = x ∧ (w ∈ S → a p.2 = w) := by
      by_cases hw : w ∈ S
      · obtain ⟨hwe, hws⟩ := mem_erase.mp hw
        obtain ⟨a, ha, e, f⟩ := h x (ht hx) p.2 (ht hzt) hz.symm x (ht hx) w hws hwe.symm
        exact ⟨a, ha, e, fun _ => f⟩
      · exact ⟨1, H.one_mem, rfl, fun hw' => (hw hw').elim⟩
    choose a ha ex ez using act
    have ten : 10 ≤ S.card := by rw [show S = s.erase x from rfl, card_erase_of_mem (ht hx)]; omega
    refine (Nat.mul_le_mul_right _ ten).trans ?_
    rw [← card_product]
    apply card_le_card_of_injOn (fun q : V × Perm V => a q.1 * q.2)
    · rintro ⟨w, g⟩ hq
      obtain ⟨hg, eg⟩ := (mem g).mp (mem_filter.mp (mem_product.mp hq).2).1
      exact (mem _).mpr ⟨H.mul_mem (ha w) hg, by simp [eg, ex]⟩
    · have at_y (q : V × Perm V) (hq : q ∈ S ×ˢ F p) : (a q.1 * q.2) p.1 = q.1 := by
        obtain ⟨hw, hg⟩ := mem_product.mp hq
        rw [Perm.mul_apply, (mem_filter.mp hg).2, ez _ hw]
      rintro ⟨w, g⟩ hg ⟨u, f⟩ hf eq
      have e : w = u := (at_y _ hg).symm.trans ((congrArg (· p.1) eq).trans (at_y _ hf))
      subst u
      exact Prod.ext rfl (mul_left_cancel (show a w * g = a w * f from eq))
  by_contra! bad
  have cover : K ⊆ (T ×ˢ T).biUnion F := by
    intro g hg
    obtain ⟨ha, he⟩ := (mem g).mp hg
    obtain ⟨y, hy, hn, hz⟩ := bad g ha he
    have hne : g y ≠ x := fun e => hn (g.injective (e.trans he.symm))
    exact mem_biUnion.mpr ⟨(y, g y), mem_product.mpr ⟨mem_erase.mpr ⟨hn, hy⟩,
      mem_erase.mpr ⟨hne, hz⟩⟩, mem_filter.mpr ⟨hg, rfl⟩⟩
  have nine : (T ×ˢ T).card ≤ 9 := by
    have h3 : T.card ≤ 3 := by rw [show T = t.erase x from rfl, card_erase_of_mem hx]; omega
    rw [card_product]
    exact Nat.mul_le_mul h3 h3
  have bound := calc
    10 * K.card ≤ 10 * ∑ p ∈ T ×ˢ T, (F p).card :=
      Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ p ∈ T ×ˢ T, 10 * (F p).card := mul_sum _ _ _
    _ ≤ ∑ _p ∈ T ×ˢ T, K.card := sum_le_sum small
    _ = (T ×ˢ T).card * K.card := by rw [sum_const, smul_eq_mul]
    _ ≤ 9 * K.card := Nat.mul_le_mul_right _ nine
  omega

private theorem meet_one {a b : Perm V} {x : V} (ha : x ∈ a.support) (hb : x ∈ b.support)
    (hi : ∀ y ∈ a.support, y ∈ b.support → y = x) :
    a * b * a⁻¹ * b⁻¹ = swap x (b x) * swap x (a x) := by
  have ax := mem_support.mp ha
  have bx := mem_support.mp hb
  have fixA {y} (hy : y ≠ x) (h : b y ≠ y) : a y = y :=
    notMem_support.mp fun e => hy (hi _ e (mem_support.mpr h))
  have fixB {y} (hy : y ≠ x) (h : a y ≠ y) : b y = y :=
    notMem_support.mp fun e => hy (hi _ (mem_support.mpr h) e)
  have ab : a (b x) = b x := fixA bx (mem_support.mp (apply_mem_support.mpr hb))
  have ba : b (a x) = a x := fixB ax (mem_support.mp (apply_mem_support.mpr ha))
  have ne : b x ≠ a x := fun e => ax (b.injective (e.trans ba.symm)).symm
  suffices a * b = (swap x (b x) * swap x (a x)) * (b * a) by
    rw [this]
    group
  ext y
  simp only [Perm.mul_apply]
  by_cases hy : y = x
  · subst y
    rw [ab, ba, swap_apply_right, swap_apply_left]
  by_cases h : a y = x
  · rw [fixB hy (by rw [h]; exact Ne.symm hy), h, swap_apply_of_ne_of_ne bx ne, swap_apply_right]
  by_cases k : b y = x
  · rw [fixA hy (by rw [k]; exact Ne.symm hy), k, swap_apply_left,
      swap_apply_of_ne_of_ne ax ne.symm]
  have eq : a (b y) = b (a y) := by
    by_cases e : a y = y
    · rw [e]
      by_cases f : b y = y
      · rwa [f]
      · exact fixA k (mem_support.mp (apply_mem_support.mpr (mem_support.mpr f)))
    · rw [fixB hy e, fixB h (mem_support.mp (apply_mem_support.mpr (mem_support.mpr e)))]
  have e₀ : b (a y) ≠ x := by
    by_cases e : a y = y
    · rwa [e]
    · rwa [fixB h (mem_support.mp (apply_mem_support.mpr (mem_support.mpr e)))]
  have e₁ : b (a y) ≠ a x := fun e => hy (a.injective (b.injective (e.trans ba.symm)))
  have e₂ : b (a y) ≠ b x := fun e => h (b.injective e)
  rw [eq, swap_apply_of_ne_of_ne e₀ e₁, swap_apply_of_ne_of_ne e₀ e₂]

private theorem triangle (h : Pairs (Subgroup.closure A) s) (hs : 11 ≤ s.card)
    {d : Perm V} (hd : Cost A d 6) (hne : d ≠ 1) (ht : d.support ⊆ s)
    (hc : d.support.card ≤ 4) (hi : ∀ g ∈ Subgroup.closure A, ∀ x ∈ s, g x ∈ s) :
    ∃ p : Perm V, Cost A p (24 + 4 * Fintype.card V ^ 4) ∧ p.IsThreeCycle ∧ p.support ⊆ s := by
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (mt support_eq_empty_iff.mp hne)
  obtain ⟨g, hg, eg, hg'⟩ := separate h hs ht hc hx
  obtain ⟨f, hf, ef⟩ := shortenOn hg d.support
  have fx := (ef x hx).trans eg
  let b := f * d * f⁻¹
  have eb : b.support = d.support.map f.toEmbedding := support_conj
  have bx : x ∈ b.support := by rw [eb]; exact mem_map.mpr ⟨x, hx, fx⟩
  have meet (y : V) (hy : y ∈ d.support) (hy' : y ∈ b.support) : y = x := by
    rw [eb] at hy'
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy'
    change f z ∈ d.support at hy
    rw [ef z hz] at hy
    have e : z = x := Classical.byContradiction fun e => hg' z hz e hy
    subst z
    exact fx
  have bs : b.support ⊆ s := by
    rw [eb]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
    change f z ∈ s
    rw [ef z hz]
    exact hi g hg z (ht hz)
  have hp : Fintype.card V > 0 := Fintype.card_pos_iff.mpr ⟨x⟩
  have h₁ := hf.mono (Nat.pow_le_pow_right hp hc)
  have h₂ := (h₁.mul hd).mul h₁.inv
  refine ⟨d * b * d⁻¹ * b⁻¹, (((hd.mul h₂).mul hd.inv).mul h₂.inv).mono (by omega), ?_, ?_⟩
  · rw [meet_one hx bx meet]
    apply isThreeCycle_swap_mul_swap_same (mem_support.mp bx).symm (mem_support.mp hx).symm
    intro eq
    exact mem_support.mp bx (meet _ (eq.symm ▸ apply_mem_support.mpr hx) (apply_mem_support.mpr bx))
  · refine (support_mul_le _ _).trans (union_subset ?_ (by rwa [support_inv]))
    refine (support_mul_le _ _).trans (union_subset ?_ (by rwa [support_inv]))
    exact (support_mul_le _ _).trans (union_subset ht bs)

private theorem through_pair (h : Pairs (Subgroup.closure A) s)
    {d : Perm V} {n : ℕ} (hd : Cost A d n) (tri : d.IsThreeCycle) (sub : d.support ⊆ s)
    {x y : V} (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) :
    ∃ u, x ≠ u ∧ y ≠ u ∧ Cost A (swap x y * swap x u) (n + 2 * Fintype.card V ^ 2) := by
  obtain ⟨t, ht⟩ := nonempty_iff_ne_empty.mpr (mt support_eq_empty_iff.mp tri.ne_one)
  obtain ⟨g, hg, ex, ey⟩ := h (d t) (sub (apply_mem_support.mpr ht)) t (sub ht)
    (mem_support.mp ht) x hx y hy ne
  obtain ⟨f, hf, ef⟩ := shortenOn hg {t, d t}
  have fx := (ef (d t) (by simp)).trans ex
  have fy := (ef t (by simp)).trans ey
  have hn := tri.nodup_iff_mem_support.mpr ht
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
    or_false, not_or] at hn
  refine ⟨f (d (d t)), by rw [← fx]; exact f.injective.ne hn.2.1,
    by rw [← fy]; exact f.injective.ne hn.1.2, ?_⟩
  rw [card_insert_of_notMem (by simpa using (mem_support.mp ht).symm), card_singleton] at hf
  have hc := (hf.mul hd).mul hf.inv
  rw [tri.eq_swap_mul_swap_iff_mem_support.mpr ht, ← mul_assoc, mul_swap_eq_swap_mul f,
    mul_assoc _ f, mul_swap_eq_swap_mul f, mul_assoc, mul_assoc, mul_inv_cancel, mul_one,
    fx, fy, swap_comm y x] at hc
  exact hc.mono (by change Fintype.card V ^ 2 + n + Fintype.card V ^ 2 ≤ _; omega)

omit [Fintype V] in
private theorem all_triples [Finite V] {k : ℕ}
    (hp : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ u, x ≠ u ∧ y ≠ u ∧ Cost A (swap x y * swap x u) k)
    {x y z : V} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (hxy : x ≠ y) (hxz : x ≠ z) :
    Cost A (swap x y * swap x z) (4 * k) := by
  let _ := Fintype.ofFinite V
  by_cases hyz : y = z
  · rw [hyz, swap_mul_self]
    exact Cost.one.mono (Nat.zero_le _)
  obtain ⟨u, hxu, hyu, ca⟩ := hp x hx y hy hxy
  obtain ⟨v, hxv, hzv, cb⟩ := hp x hx z hz hxz
  by_cases hu : u = z
  · subst u; exact ca.mono (by omega)
  by_cases hv : v = y
  · subst v; simpa using cb.inv.mono (show k ≤ 4 * k by omega)
  by_cases huv : u = v
  · subst v
    have e := ca.mul cb.inv
    rw [mul_inv_rev, swap_inv, swap_inv, mul_assoc, swap_mul_self_mul] at e
    exact e.mono (by omega)
  let a := (swap x y * swap x u)⁻¹
  let b := (swap x z * swap x v)⁻¹
  have ax : a x = y := by simp [a, swap_apply_of_ne_of_ne hxy.symm hyu]
  have bx : b x = z := by simp [b, swap_apply_of_ne_of_ne hxz.symm hzv]
  have meet (t : V) (ht : t ∈ b.support) (ht' : t ∈ a.support) : t = x := by
    rw [show b = _ from rfl, support_inv] at ht
    rw [show a = _ from rfl, support_inv] at ht'
    have h₁ := support_mul_le _ _ ht
    have h₂ := support_mul_le _ _ ht'
    simp only [support_swap hxy, support_swap hxz, support_swap hxu, support_swap hxv,
      mem_union, mem_insert, mem_singleton] at h₁ h₂
    grind only
  have e := meet_one (mem_support.mpr (bx.trans_ne hxz.symm))
    (mem_support.mpr (ax.trans_ne hxy.symm)) meet
  rw [ax, bx] at e
  rw [← e]
  exact (((cb.inv.mul ca.inv).mul cb.inv.inv).mul ca.inv.inv).mono (by omega)

private theorem even_cost {p : Perm V} (hs : p.support ⊆ s) (he : sign p = 1) {k : ℕ}
    (ht : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → Cost A (swap x y * swap x z) k) :
    Cost A p (Fintype.card V * (2 * k)) := by
  obtain ⟨l, el, hl, ht'⟩ := cycle_swaps p
  have pair {a b : Perm V} (ha : a ∈ l) (hb : b ∈ l) : Cost A (a * b) (2 * k) := by
    obtain ⟨x, y, ne, same, rfl⟩ := ht' _ ha
    obtain ⟨u, v, ne', same', rfl⟩ := ht' _ hb
    have hx := hs (mem_support.mpr fun e => ne (same.eq_of_left e))
    have hy := hs (mem_support.mpr fun e => ne (same.eq_of_right e))
    have hu := hs (mem_support.mpr fun e => ne' (same'.eq_of_left e))
    have hv := hs (mem_support.mpr fun e => ne' (same'.eq_of_right e))
    by_cases h : x = u
    · subst u; exact (ht x hx y hy v hv ne ne').mono (by omega)
    have h' := (ht x hx y hy u hu ne h).mul (ht u hu x hx v hv (Ne.symm h) ne')
    rw [swap_comm u x, mul_assoc, swap_mul_self_mul, ← two_mul] at h'
    exact h'
  have cost (w : List (Perm V)) (hw : w ⊆ l) (even : sign w.prod = 1) :
      Cost A w.prod (w.length * (2 * k)) := by
    induction w using List.twoStepInduction with
    | nil => simpa using (Cost.one (A := A))
    | singleton a =>
      obtain ⟨x, y, hn, _, rfl⟩ := ht' a (hw List.mem_cons_self)
      rw [List.prod_singleton, sign_swap hn] at even
      exact absurd even (by decide)
    | cons_cons a b w ih _ =>
      have ha : a ∈ l := hw (by simp)
      have hb : b ∈ l := hw (by simp)
      have hpair := pair ha hb
      obtain ⟨x, y, n, _, rfl⟩ := ht' _ ha
      obtain ⟨u, v, m, _, rfl⟩ := ht' _ hb
      simp only [List.prod_cons, sign_mul, sign_swap n, sign_swap m, neg_mul, one_mul,
        neg_neg] at even
      have htail := ih (fun _ h => hw (by simp [h])) even
      rw [List.prod_cons, List.prod_cons, ← mul_assoc]
      exact (hpair.mul htail).mono (by simp only [List.length_cons, Nat.succ_mul]; omega)
  rw [← el] at he ⊢
  exact (cost l (by rfl) he).mono (Nat.mul_le_mul_right _ hl)

private theorem inside (ha : ∀ a ∈ A, a.support ⊆ s) {p : Perm V}
    (hp : p ∈ Subgroup.closure A) : p.support ⊆ s := by
  intro x hx
  obtain ⟨a, ha', he⟩ := Set.mem_iUnion₂.mp (support_closure_subset_union A p hp hx)
  exact ha a ha' he

private theorem sort_orbit (h : Pairs (Subgroup.closure A) s)
    (ha : ∀ a ∈ A, a.support ⊆ s) (hd : ∃ d : Perm V, Cost A d 6 ∧ d ≠ 1 ∧ d.support.card ≤ 4)
    {p : Perm V} (hp : p ∈ Subgroup.closure A) :
    Cost A p (10 ^ 7 * (Fintype.card V + 1) ^ 5) := by
  let n := Fintype.card V
  have pos (i : ℕ) : 1 ≤ (n + 1) ^ i := Nat.one_le_pow i (n + 1) (by omega)
  by_cases hs : 11 ≤ s.card
  · obtain ⟨d, hd, nd, cd⟩ := hd
    have stay (g) (hg : g ∈ Subgroup.closure A) (x) (hx : x ∈ s) : g x ∈ s := by
      by_cases eg : g x = x
      · exact eg.symm ▸ hx
      exact inside ha hg (apply_mem_support.mpr (mem_support.mpr eg))
    obtain ⟨q, hq, tq, sq⟩ := triangle h hs hd nd (inside ha hd.mem) cd stay
    have even (f : Perm V) (hf : f ∈ Subgroup.closure A) (ef : sign f = 1) :
        Cost A f (240 * (n + 1) ^ 5) := by
      refine (even_cost (inside ha hf) ef (fun _ hx _ hy _ hz =>
        all_triples (fun _ hu _ hv => through_pair h hq tq sq hu hv) hx hy hz)).mono ?_
      have h4 : n ^ 4 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ _) _
      have h2 : n ^ 2 ≤ (n + 1) ^ 4 := (Nat.pow_le_pow_left (Nat.le_succ _) 2).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
      calc
        _ ≤ (n + 1) * (240 * (n + 1) ^ 4) := by
          apply Nat.mul_le_mul (Nat.le_succ n)
          change 2 * (4 * (24 + 4 * n ^ 4 + 2 * n ^ 2)) ≤ _
          have := pos 4
          omega
        _ = _ := by ring
    by_cases ep : sign p = 1
    · exact (even p hp ep).mono (Nat.mul_le_mul_right _ (by decide))
    have odd : ∃ a ∈ A, sign a = -1 := by
      by_contra! hn
      apply ep
      clear ep
      induction hp using Subgroup.closure_induction with
      | mem a h => exact (Int.units_eq_one_or _).resolve_right (hn a h)
      | one => exact sign_one
      | mul a b _ _ ha hb => rw [sign_mul, ha, hb, one_mul]
      | inv a _ h => rw [sign_inv, h]
    obtain ⟨a, ma, ea⟩ := odd
    have ca : Cost A a 1 := .gen ma
    have h' := even (a⁻¹ * p) ((Subgroup.closure A).mul_mem ca.inv.mem hp) (by
      rw [sign_mul, sign_inv, ea, (Int.units_eq_one_or _).resolve_left ep]; simp)
    have e := ca.mul h'
    rw [mul_inv_cancel_left] at e
    exact e.mono (by change _ ≤ 10 ^ 7 * (n + 1) ^ 5; have := pos 5; omega)
  · have h10 : s.card ≤ 10 := by omega
    refine (small_orbit hp ha).mono ((Nat.factorial_le h10).trans ?_)
    exact (by decide : Nat.factorial 10 ≤ 10 ^ 7).trans (Nat.le_mul_of_pos_right _ (pos 5))

omit [DecidableEq V] [Fintype V] in
private theorem broaden {B : Set (Perm V)} (sub : A ⊆ B) {g : Perm V} {n} (h : Cost A g n) :
    Cost B g n := by
  induction h with
  | one => exact .one
  | gen h => exact .gen (sub h)
  | mul _ _ g h => exact g.mul h
  | inv _ g => exact g.inv
  | mono _ le g => exact g.mono le

private theorem add_cycle {a b : Perm V} (h : PathRotations A) (ha : a ∈ A) (hb : b ∈ A)
    (sa : a.support ⊆ s) (hne : a ≠ b) (hi : ¬Disjoint a.support b.support)
    (hp : Pairs (Subgroup.closure A) s) : Pairs (Subgroup.closure A) (s ∪ b.support) := by
  let H := Subgroup.closure A
  obtain ⟨w, wa, wb⟩ := Finset.not_disjoint_iff.mp hi
  have mb := h.1 b hb
  have move {x y : V} (hx : x ∈ s ∪ b.support) (hy : y ∈ s ∪ b.support) (ne : x ≠ y) :
      ∃ g ∈ H, g x ∈ s ∧ g y ∈ s := by
    have step {u v : V} (hu : u ∈ b.support) (hv : v ∈ s ∪ b.support) (hn : v ∉ b.support) :
        ∃ g ∈ H, g u ∈ s ∧ g v ∈ s := by
      obtain ⟨k, hk⟩ := mb.exists_pow_eq (mem_support.mp hu) (mem_support.mp wb)
      refine ⟨b ^ k, H.pow_mem (Subgroup.subset_closure hb) k, hk.symm ▸ sa wa, ?_⟩
      rw [pow_apply_eq_self_of_apply_eq_self (notMem_support.mp hn)]
      exact (mem_union.mp hv).resolve_right hn
    by_cases bx : x ∈ b.support
    · by_cases by' : y ∈ b.support
      · obtain ⟨g, mg, ex, ey⟩ := (overlap h ha hb hne hi).1 x (mem_union_right _ bx)
          y (mem_union_right _ by') ne w (mem_union_left _ wa) (a w)
          (mem_union_left _ (apply_mem_support.mpr wa)) (mem_support.mp wa).symm
        exact ⟨g, mg, ex.symm ▸ sa wa, ey.symm ▸ sa (apply_mem_support.mpr wa)⟩
      · exact step bx hy by'
    · by_cases by' : y ∈ b.support
      · obtain ⟨g, mg, ey, ex⟩ := step by' hx bx
        exact ⟨g, mg, ex, ey⟩
      · exact ⟨1, H.one_mem, (mem_union.mp hx).resolve_right bx,
          (mem_union.mp hy).resolve_right by'⟩
  intro x hx y hy ne u hu v hv ne'
  obtain ⟨f, hf, fx, fy⟩ := move hx hy ne
  obtain ⟨g, hg, gu, gv⟩ := move hu hv ne'
  obtain ⟨k, hk, kx, ky⟩ := hp _ fx _ fy (f.injective.ne ne) _ gu _ gv (g.injective.ne ne')
  exact ⟨g⁻¹ * (k * f), H.mul_mem (H.inv_mem hg) (H.mul_mem hk hf),
    by simp only [Perm.mul_apply, kx]; simp, by simp only [Perm.mul_apply, ky]; simp⟩

private theorem part {B : Set (Perm V)} (h : PathRotations A) (sub : B ⊆ A) : PathRotations B :=
  ⟨fun a ha => h.1 a (sub ha), fun a ha b hb => h.2 a (sub ha) b (sub hb)⟩

-- Grow a family until no remaining rotation touches it. A second rotation sharing even one
-- point supplies double transitivity. Every later addition preserves that property.
private theorem block (h : PathRotations A) (hA : A.Nonempty) (hs : ∀ a ∈ A, a.support ⊆ s) :
    ∃ B ⊆ A, ∃ t : Finset V, t.Nonempty ∧ t ⊆ s ∧ (∀ a ∈ B, a.support ⊆ t) ∧
      (∀ b ∈ A \ B, Disjoint b.support t) ∧ (Mixed B t ∨ ∃ a, B = {a}) := by
  classical
  let Good : Set (Set (Perm V)) := {B | B ⊆ A ∧ ∃ t : Finset V,
    t.Nonempty ∧ t ⊆ s ∧ (∀ a ∈ B, a.support ⊆ t) ∧ (∀ x ∈ t, ∃ a ∈ B, x ∈ a.support) ∧
      (Mixed B t ∨ ∃ a, B = {a} ∧ t = a.support)}
  have nonempty : Good.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨{a}, Set.singleton_subset_iff.mpr ha, a.support,
      nonempty_iff_ne_empty.mpr (mt support_eq_empty_iff.mp (h.1 a ha).ne_one), hs a ha,
      by simp, fun x hx => ⟨a, rfl, hx⟩, .inr ⟨a, rfl, rfl⟩⟩
  obtain ⟨B, ⟨sub, t, ht, ts, contained, cover, alt⟩, maximal⟩ :=
    (Set.toFinite Good).exists_maximal nonempty
  refine ⟨B, sub, t, ht, ts, contained, ?_, alt.imp_right fun ⟨a, ha, _⟩ => ⟨a, ha⟩⟩
  rintro b ⟨hb, notb⟩
  by_contra hd
  obtain ⟨x, xb, xt⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨a, ha, xa⟩ := cover x xt
  have ne : a ≠ b := fun e => notb (e ▸ ha)
  have hi : ¬Disjoint a.support b.support := Finset.not_disjoint_iff.mpr ⟨x, xa, xb⟩
  let C := insert b B
  have sub' : C ⊆ A := Set.insert_subset hb sub
  have bc : B ⊆ C := Set.subset_insert _ _
  have hc := part h sub'
  have mc : b ∈ C := Set.mem_insert _ _
  have good : C ∈ Good := by
    refine ⟨sub', t ∪ b.support, ⟨x, mem_union_right _ xb⟩, union_subset ts (hs b hb),
      ?_, ?_, Or.inl ?_⟩
    · intro c hc'
      rcases Set.mem_insert_iff.mp hc' with rfl | hc'
      · exact subset_union_right
      · exact (contained c hc').trans subset_union_left
    · intro y hy
      rcases mem_union.mp hy with hy | hy
      · obtain ⟨c, hc', he⟩ := cover _ hy
        exact ⟨c, bc hc', he⟩
      · exact ⟨b, mc, hy⟩
    · rcases alt with ⟨pairs, d, cost, nd, ds, dc⟩ | ⟨u, eu, et⟩
      · refine ⟨add_cycle hc (bc ha) mc (contained _ ha) ne hi ?_,
          d, broaden bc cost, nd, ds.trans subset_union_left, dc⟩
        intro i p j q r k m l n o
        obtain ⟨f, hf, e⟩ := pairs i p j q r k m l n o
        exact ⟨f, Subgroup.closure_mono bc hf, e⟩
      · have eq : a = u := Set.mem_singleton_iff.mp (eu ▸ ha)
        rw [et, ← eq]
        exact overlap hc (bc ha) mc ne hi
  exact notb (maximal good bc mc)

private theorem split_product {B : Set (Perm V)}
    (disj : ∀ a ∈ B, ∀ b ∈ A \ B, Disjoint a.support b.support)
    {p : Perm V} (hp : p ∈ Subgroup.closure A) :
    ∃ g ∈ Subgroup.closure B, ∃ f ∈ Subgroup.closure (A \ B), p = g * f := by
  let H := Subgroup.closure B
  let K := Subgroup.closure (A \ B)
  have comm {x y} (hx : x ∈ H) (hy : y ∈ K) : Commute x y :=
    (disjoint_iff_disjoint_support.mpr
      (disjoint_support_closure_of_disjoint_support disj x hx y hy)).commute
  induction hp using Subgroup.closure_induction with
  | mem a ha =>
    by_cases h : a ∈ B
    · exact ⟨a, Subgroup.subset_closure h, 1, K.one_mem, (mul_one _).symm⟩
    · exact ⟨1, H.one_mem, a, Subgroup.subset_closure ⟨ha, h⟩, (one_mul _).symm⟩
  | one => exact ⟨1, H.one_mem, 1, K.one_mem, (one_mul _).symm⟩
  | mul _ _ _ _ ix iy =>
    obtain ⟨g, hg, f, hf, rfl⟩ := ix
    obtain ⟨u, hu, v, hv, rfl⟩ := iy
    exact ⟨g * u, H.mul_mem hg hu, f * v, K.mul_mem hf hv,
      by rw [mul_assoc, ← mul_assoc f, (comm hu hf).symm.eq, mul_assoc u, mul_assoc]⟩
  | inv _ _ ix =>
    obtain ⟨g, hg, f, hf, rfl⟩ := ix
    exact ⟨g⁻¹, H.inv_mem hg, f⁻¹, K.inv_mem hf,
      by rw [(comm hg hf).eq, mul_inv_rev]⟩

omit [DecidableEq V] in
private theorem single {a p : Perm V} (ha : a.IsCycle) (hp : p ∈ Subgroup.closure {a}) :
    Cost {a} p (10 ^ 7 * (Fintype.card V + 1) ^ 5) := by
  classical
  rw [← Subgroup.zpowers_eq_closure, mem_zpowers_iff_mem_range_orderOf] at hp
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
  have cost (i : ℕ) : Cost {a} (a ^ i) i := by
    induction i with
    | zero => rw [pow_zero]; exact .one
    | succ i ih => rw [pow_succ]; exact ih.mul (.gen rfl)
  have le := mem_range.mp hn
  rw [ha.orderOf] at le
  apply (cost n).mono
  have b : Fintype.card V + 1 ≤ (Fintype.card V + 1) ^ 5 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos (Fintype.card V)) (by decide : 1 ≤ 5)
  exact le.le.trans (a.support.card_le_univ.trans ((Nat.le_succ _).trans
    (b.trans (Nat.le_mul_of_pos_left _ (by decide)))))

/-- On `n` points, every element generated by a family satisfying `PathRotations` is a product
of at most `10 ^ 7 * (n + 1) ^ 6` generators and their inverses. -/
theorem rotation_cost (h : PathRotations A) {p : Perm V} (hp : p ∈ Subgroup.closure A) :
    Cost A p (10 ^ 7 * (Fintype.card V + 1) ^ 6) := by
  classical
  let k := 10 ^ 7 * (Fintype.card V + 1) ^ 5
  have all (t : Finset V) (ht : ∀ a ∈ A, a.support ⊆ t) : Cost A p (t.card * k) := by
    induction t using Finset.strongInductionOn generalizing A p with
    | _ t ih =>
      rcases A.eq_empty_or_nonempty with rfl | hA
      · rw [Subgroup.closure_empty, Subgroup.mem_bot] at hp
        subst p
        exact Cost.one.mono (Nat.zero_le _)
      obtain ⟨B, sub, s, hs, st, sin, sout, alt⟩ := block h hA ht
      obtain ⟨g, hg, f, hf, rfl⟩ := split_product (B := B)
        (fun a ha b hb => (sout _ hb).symm.mono_left (sin _ ha)) hp
      have cg : Cost B g k := by
        rcases alt with ⟨mix, d, cd, nd, _, dc⟩ | ⟨a, rfl⟩
        · exact sort_orbit mix sin ⟨d, cd, nd, dc⟩ hg
        · exact single (h.1 _ (sub rfl)) hg
      have lt : t \ s ⊂ t := by
        obtain ⟨x, hx⟩ := hs
        exact ⟨sdiff_subset, fun e => (mem_sdiff.mp (e (st hx))).2 hx⟩
      have rest : A \ B ⊆ A := Set.sdiff_subset
      have cf := ih _ lt (part h rest) hf (fun a ha x hx =>
        mem_sdiff.mpr ⟨ht a ha.1 hx, Finset.disjoint_left.mp (sout a ha) hx⟩)
      refine ((broaden sub cg).mul (broaden rest cf)).mono ?_
      rw [add_comm, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (card_lt_card lt)
  refine (all univ (fun _ _ => subset_univ _)).mono ?_
  rw [card_univ, pow_succ _ 5, ← mul_assoc (10 ^ 7), mul_comm (Fintype.card V) k]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

end MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan
