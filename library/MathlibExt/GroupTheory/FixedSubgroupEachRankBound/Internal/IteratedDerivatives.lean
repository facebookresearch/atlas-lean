/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.AffineReturn
public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Registers
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Iterated derivatives of turns

Let `r` be a train track representative with `r.Bounded N` and at most `N / 2` orbits of edges.
Illegal turns have registers bounded in terms of `N`. The registers of the iterated derivatives of a
turn stay bounded between two times at which they are bounded.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

open FreeGroup

variable {n : ℕ}

namespace Rep

section General

variable {G : Type} [Group G] {α : G ≃* G} {J : Type} (r : Rep α J)

/-- The origin of an oriented representative edge. -/
@[expose] public def org (τ : J × Bool) : r.V := if τ.2 then r.T.t τ.1 else r.T.o τ.1

/-- The iterated derivatives of an edge at a vertex. -/
@[expose] public noncomputable def drvs (v : r.V) (a : G × J) : ℕ → G × J
  | 0 => a
  | l + 1 => r.drv (r.f^[l] v) (drvs v a l)

variable {r}

-- A vertex of an edge is a translate of an end of the representative of its orbit.
public theorem exists_org {e : G × J} {x : r.V} (h : r.T.At e x) :
    ∃ s, x = e.1 • r.org (e.2, s) := by
  rcases h with h | h
  · exact ⟨false, h.symm⟩
  · exact ⟨true, h.symm⟩

-- A translate of a representative edge is at the translates of its ends.
public theorem at_org (g : G) (τ : J × Bool) : r.T.At (g, τ.1) (g • r.org τ) := by
  obtain ⟨j, s⟩ := τ
  cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

-- The two ends of an edge are different.
public theorem org_inj {g : G} {j : J} {s s' : Bool} (h : g • r.org (j, s) = g • r.org (j, s')) :
    s = s' := by
  have hj : r.T.Joins (g, j) (r.T.src (g, j)) (r.T.tgt (g, j)) := Or.inl ⟨rfl, rfl⟩
  cases s <;> cases s'
  · rfl
  · exact (hj.ne h).elim
  · exact (hj.ne h.symm).elim
  · rfl

namespace IsTrainTrack

variable (h : r.IsTrainTrack)
include h

private theorem drv_smul (g : G) {x : r.V} {e : G × J} (he : r.T.At e x) :
    r.drv (g • x) (g * e.1, e.2) = (α g * (r.drv x e).1, (r.drv x e).2) := by
  have h1 := h.drv_dir (he.smul g)
  rw [Tree.far_smul, r.f_smul, r.f_smul] at h1
  exact h1.unique ((h.drv_dir he).smul (α g))

private theorem drvs_at {v : r.V} {a : G × J} (ha : r.T.At a v) (l : ℕ) :
    r.T.At (r.drvs v a l) (r.f^[l] v) := by
  induction l with
  | zero => exact ha
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact h.drv_at ih

omit h in
private theorem drvs_add (v : r.V) (a : G × J) (k l : ℕ) :
    r.drvs (r.f^[k] v) (r.drvs v a k) l = r.drvs v a (k + l) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [← add_assoc, drvs, drvs, ih, ← Function.iterate_add_apply, add_comm l k]

-- For a train track map, the images of the ends of representative edges and the derivatives there
-- are given by some `w` and `δ`.
public theorem exists_drv_data : ∃ (w : J × Bool → G) (δ : J × Bool → J × Bool),
    ∀ τ, r.f (r.org τ) = w τ • r.org (δ τ) ∧ r.drv (r.org τ) (1, τ.1) = (w τ, (δ τ).1) := by
  have key : ∀ τ : J × Bool, ∃ (g : G) (τ' : J × Bool), r.f (r.org τ) = g • r.org τ' ∧
      r.drv (r.org τ) (1, τ.1) = (g, τ'.1) := by
    intro τ
    have h1 : r.T.At (1, τ.1) (r.org τ) := by simpa using at_org (r := r) 1 τ
    obtain ⟨s, hs⟩ := exists_org (h.drv_at h1)
    exact ⟨_, _, hs, rfl⟩
  choose w δ hw using key
  exact ⟨w, δ, hw⟩

private theorem drv_data {w : J × Bool → G} {δ : J × Bool → J × Bool}
    (hw : ∀ τ, r.f (r.org τ) = w τ • r.org (δ τ) ∧ r.drv (r.org τ) (1, τ.1) = (w τ, (δ τ).1))
    {v : r.V} {a : G × J} {s : Bool} (hv : v = a.1 • r.org (a.2, s)) (l : ℕ) :
    r.f^[l] v = (r.drvs v a l).1 • r.org (δ^[l] (a.2, s)) ∧
      (r.drvs v a l).2 = (δ^[l] (a.2, s)).1 ∧
      (r.drvs v a (l + 1)).1 = α (r.drvs v a l).1 * w (δ^[l] (a.2, s)) := by
  have hstep : ∀ l, r.f^[l] v = (r.drvs v a l).1 • r.org (δ^[l] (a.2, s)) →
      (r.drvs v a l).2 = (δ^[l] (a.2, s)).1 →
      r.drvs v a (l + 1) = (α (r.drvs v a l).1 * w (δ^[l] (a.2, s)), (δ^[l + 1] (a.2, s)).1) := by
    intro l h1 h2
    set τ := δ^[l] (a.2, s) with hτ
    have h3 : r.T.At (1, τ.1) (r.org τ) := by simpa using at_org (r := r) 1 τ
    have h4 := h.drv_smul (r.drvs v a l).1 h3
    rw [(hw τ).2] at h4
    rw [drvs, h1, Function.iterate_succ_apply', ← hτ, ← h4]
    congr 1
    exact Prod.ext (mul_one _).symm h2
  have key : ∀ l, r.f^[l] v = (r.drvs v a l).1 • r.org (δ^[l] (a.2, s)) ∧
      (r.drvs v a l).2 = (δ^[l] (a.2, s)).1 := by
    intro l
    induction l with
    | zero => exact ⟨hv, rfl⟩
    | succ l ih =>
      rw [hstep l ih.1 ih.2]
      refine ⟨?_, rfl⟩
      rw [Function.iterate_succ_apply', ih.1, r.f_smul, (hw _).1, Function.iterate_succ_apply',
        mul_smul]
  exact ⟨(key l).1, (key l).2, by rw [hstep l (key l).1 (key l).2]⟩

-- For a train track map with at most `N / 2` orbits of edges, if some iterate of the derivative
-- identifies two edges at a vertex, then the `N`-th iterate does.
private theorem drvs_eq_of_not_legal [Fintype J] {N : ℕ} (hJ : 2 * Fintype.card J ≤ N) {v : r.V}
    {a b : G × J} (ha : r.T.At a v) (hb : r.T.At b v) (hab : ¬ r.LegalTurn v a b) :
    r.drvs v a N = r.drvs v b N := by
  -- some iterates are equal
  have hmerge : ∀ k {v : r.V} {a b : G × J}, r.T.At a v → r.T.At b v → r.Merge k v {a, b} →
      r.drvs v a k = r.drvs v b k := by
    intro k
    induction k with
    | zero => intro v a b _ _ hk; exact hk a (by simp) b (by simp)
    | succ k ih =>
      intro v a b ha hb hk
      obtain ⟨I, hI, hI', hII⟩ := hk
      have key : ∀ e ∈ ({a, b} : Set (G × J)), r.T.At e v → r.drv v e ∈ I := by
        intro e he hex
        obtain ⟨d, hd, hd'⟩ := hII e he
        obtain ⟨y, hy, hy', hy''⟩ := hd'
        have : r.drv v e = d := by
          rw [← h.dirE_drv hex (by rw [im_eq hy]; exact hy'')]
          exact Tree.dirE_self hy'
        rwa [this]
      have h1 := ih (h.drv_at ha) (h.drv_at hb) (hI'.mono (by
        rintro e (rfl | rfl)
        · exact key _ (by simp) ha
        · exact key _ (by simp) hb))
      have h2 := drvs_add v a 1 k
      have h3 := drvs_add v b 1 k
      rw [add_comm] at h2 h3
      rw [← h2, ← h3]
      exact h1
  simp only [LegalTurn, not_forall, not_not] at hab
  obtain ⟨k, hk⟩ := hab
  have hk := hmerge k ha hb hk
  have hlater : ∀ l, k ≤ l → r.drvs v a l = r.drvs v b l := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => exact hk
    | succ l _ ih => rw [drvs, drvs, ih]
  obtain ⟨w, δ, hw⟩ := h.exists_drv_data
  obtain ⟨s, hs⟩ := exists_org ha
  obtain ⟨s', hs'⟩ := exists_org hb
  have hda := h.drv_data hw hs
  have hdb := h.drv_data hw hs'
  have hty : ∀ l, k ≤ l → δ^[l] (a.2, s) = δ^[l] (b.2, s') := by
    intro l hl
    have h1 : (δ^[l] (a.2, s)).1 = (δ^[l] (b.2, s')).1 := by
      rw [← (hda l).2.1, ← (hdb l).2.1, hlater l hl]
    refine Prod.ext h1 ?_
    have h2 := (hda l).1
    rw [(hdb l).1, ← hlater l hl] at h2
    refine (org_inj (r := r) (g := (r.drvs v a l).1) (j := (δ^[l] (a.2, s)).1) ?_).symm
    rw [Prod.mk.eta]
    refine Eq.trans ?_ h2
    congr 2
    exact Prod.ext h1 rfl
  have hcard : Fintype.card (J × Bool) ≤ N := by
    rw [Fintype.card_prod, Fintype.card_bool]; omega
  have hper : ∀ p : J × Bool, δ^[N + k * N.factorial] p = δ^[N] p := fun p =>
    MetaMathlibExt.FreeGroupOrbit.Internal.eventually_periodic (δ := δ) (τ := fun t => δ^[t] p)
        hcard
      (fun t => Function.iterate_succ_apply' _ _ _) le_rfl k
  have hNty : δ^[N] (a.2, s) = δ^[N] (b.2, s') := by
    rw [← hper, ← hper]
    exact hty _ ((Nat.le_mul_of_pos_right k (Nat.factorial_pos N)).trans (Nat.le_add_left _ _))
  -- from time `N` on the types agree, and different edges of one type stay different
  have hback : ∀ i, r.drvs v a (N + i) = r.drvs v b (N + i) → r.drvs v a N = r.drvs v b N := by
    intro i
    induction i with
    | zero => exact id
    | succ i ih =>
      intro h1
      apply ih
      have h2 := congrArg Prod.fst h1
      rw [← add_assoc, (hda _).2.2, (hdb _).2.2] at h2
      have h3 : δ^[N + i] (a.2, s) = δ^[N + i] (b.2, s') := by
        rw [add_comm, Function.iterate_add_apply, Function.iterate_add_apply, hNty]
      rw [h3] at h2
      refine Prod.ext (α.injective (mul_right_cancel h2)) ?_
      rw [(hda _).2.1, (hdb _).2.1, h3]
  exact hback k (hlater _ (Nat.le_add_left _ _))

end IsTrainTrack

end General

section Free

variable {φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)} {J : Type} {r : Rep φ J} {N : ℕ}

namespace Bounded

-- In this namespace `r` is a train track representative with `r.Bounded N`.
variable (hN : r.Bounded N) (h : r.IsTrainTrack)
include hN h

-- Registers of iterated derivatives grow at most exponentially.
public theorem norm_drvs_le {v : r.V} {a b : FreeGroup (Fin n) × J} (ha : r.T.At a v)
    (hb : r.T.At b v) (l : ℕ) :
    ((r.drvs v a l).1⁻¹ * (r.drvs v b l).1).norm + (2 * N + 2) ≤
      (N + 2) ^ l * ((a.1⁻¹ * b.1).norm + (2 * N + 2)) := by
  induction l with
  | zero => simp [drvs]
  | succ l ih =>
    have h1 := hN.norm_drv_le h (h.drvs_at ha l) (h.drvs_at hb l)
    rw [pow_succ', mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left _ ih)
    change ((r.drv _ _).1⁻¹ * (r.drv _ _).1).norm + _ ≤ _
    nlinarith

private theorem norm_le_drvs {v : r.V} {a b : FreeGroup (Fin n) × J} (ha : r.T.At a v)
    (hb : r.T.At b v) (l : ℕ) :
    (a.1⁻¹ * b.1).norm + (2 * N + 2) ≤
      (N + 2) ^ l * (((r.drvs v a l).1⁻¹ * (r.drvs v b l).1).norm + (2 * N + 2)) := by
  induction l with
  | zero => simp [drvs]
  | succ l ih =>
    have h1 := hN.norm_le_drv h (h.drvs_at ha l) (h.drvs_at hb l)
    refine ih.trans ?_
    rw [pow_succ, mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    change _ ≤ (N + 2) * (((r.drv _ _).1⁻¹ * (r.drv _ _).1).norm + _)
    nlinarith

-- If there are at most `N / 2` orbits of edges, illegal turns have registers at most
-- `(N + 2) ^ N * (2 * N + 2)`.
public theorem norm_le_of_not_legal [Fintype J] (hJ : 2 * Fintype.card J ≤ N) {v : r.V}
    {a b : FreeGroup (Fin n) × J} (ha : r.T.At a v) (hb : r.T.At b v)
    (hab : ¬ r.LegalTurn v a b) : (a.1⁻¹ * b.1).norm ≤ (N + 2) ^ N * (2 * N + 2) := by
  have h1 := hN.norm_le_drvs h ha hb N
  rw [h.drvs_eq_of_not_legal hJ ha hb hab, inv_mul_cancel, FreeGroup.norm_one, zero_add] at h1
  omega

-- Let there be at most `N / 2` orbits of edges. If the registers of a turn and of its `m`-th
-- iterated derivative are at most `B`, then those of the iterated derivatives in between are at
-- most `affineBound n N B`.
public theorem norm_drvs_le_affine [Fintype J] (hJ : 2 * Fintype.card J ≤ N) {v : r.V}
    {a b : FreeGroup (Fin n) × J} (ha : r.T.At a v) (hb : r.T.At b v) {m B : ℕ}
    (h0 : (a.1⁻¹ * b.1).norm ≤ B)
    (hm : ((r.drvs v a m).1⁻¹ * (r.drvs v b m).1).norm ≤ B) {t : ℕ} (ht : t ≤ m) :
    ((r.drvs v a t).1⁻¹ * (r.drvs v b t).1).norm ≤
      MetaMathlibExt.FreeGroupOrbit.Internal.affineBound n N B := by
  obtain ⟨w, δ, hw⟩ := h.exists_drv_data
  obtain ⟨s, hs⟩ := exists_org ha
  obtain ⟨s', hs'⟩ := exists_org hb
  have hda := h.drv_data hw hs
  have hdb := h.drv_data hw hs'
  have hcard : Fintype.card (J × Bool) ≤ N := by
    rw [Fintype.card_prod, Fintype.card_bool]; omega
  refine MetaMathlibExt.FreeGroupOrbit.Internal.affine_return (δ := δ) (w := w) (φ := φ)
    (r := fun t => (r.drvs v a t).1⁻¹ * (r.drvs v b t).1)
    (τ := fun t => δ^[t] (a.2, s)) (τ' := fun t => δ^[t] (b.2, s')) hN.img hN.inv
    (fun τ => ?_) hcard (fun t _ => ?_) (fun t => Function.iterate_succ_apply' _ _ _)
    (fun t => Function.iterate_succ_apply' _ _ _) h0 hm ht
  · have h1 : r.T.At ((1 : FreeGroup (Fin n)), τ.1) (r.org τ) := by
      simpa using at_org (r := r) 1 τ
    have h2 := hN.frame _ _ (h.drv_mem h1)
    rw [(hw τ).2] at h2
    simpa using h2
  · rw [(hda t).2.2, (hdb t).2.2, _root_.map_mul, _root_.map_inv]
    group

end Bounded

end Free

end Rep

end MetaMathlibExt.FreeSplitting.Internal
