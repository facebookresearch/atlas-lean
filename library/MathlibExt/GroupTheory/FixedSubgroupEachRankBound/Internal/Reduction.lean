/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.LegalLength
public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Runs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.EdgeOrder
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Sinks

/-!
# Chains of nearly fixed elements

The defect of an element `g` is `g⁻¹ * φ g`, and that of an edge is the defect of its group element.
Let `r.Nice N` hold and `N ≤ R`. If the elements of any two edges at a common fixed vertex, with
defects of length at most `vtxB n N R`, are joined by a chain with a given bound, then so are those
of any two edges with defects of length at most `R`, with the bound `redB`.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

open FreeGroup

/-- Elements at distance at most `K`, both moved at most by `K`. -/
@[expose] public def Near {n : ℕ} (φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (K : ℕ)
    (g h : FreeGroup (Fin n)) : Prop :=
  (g⁻¹ * h).norm ≤ K ∧ (g⁻¹ * φ g).norm ≤ K ∧ (h⁻¹ * φ h).norm ≤ K

/-- Elements that are equal, or joined by a chain of elements moved at most by `K` with steps of
length at most `K`. -/
@[expose] public def Linked {n : ℕ} (φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (K : ℕ) :
    FreeGroup (Fin n) → FreeGroup (Fin n) → Prop := Relation.ReflTransGen (Near φ K)

section Linked

variable {n : ℕ} {φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)} {K K' : ℕ}
  {g h k : FreeGroup (Fin n)}

private theorem norm_inv_mul_comm (g h : FreeGroup (Fin n)) : (g⁻¹ * h).norm = (h⁻¹ * g).norm := by
  rw [← norm_inv_eq]; congr 1; group

private theorem Near.symm (H : Near φ K g h) : Near φ K h g :=
  ⟨by rw [norm_inv_mul_comm]; exact H.1, H.2.2, H.2.1⟩

private theorem Linked.symm (H : Linked φ K g h) : Linked φ K h g := by
  induction H with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact Relation.ReflTransGen.head h2.symm ih

-- Two chains can be joined at a common end.
public theorem Linked.trans (H : Linked φ K g h) (H' : Linked φ K h k) : Linked φ K g k :=
  Relation.ReflTransGen.trans H H'

-- A chain is also a chain for a larger bound.
public theorem Linked.mono (hK : K ≤ K') (H : Linked φ K g h) : Linked φ K' g h := by
  induction H with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact ih.tail ⟨h2.1.trans hK, h2.2.1.trans hK, h2.2.2.trans hK⟩

-- Two near elements are joined by a chain.
public theorem Near.linked (H : Near φ K g h) : Linked φ K g h := Relation.ReflTransGen.single H

-- If `N` bounds the lengths of the images of the generators, the length of the defect grows at most
-- by `N + 2` times the length of the step from `g` to `h`.
public theorem defect_le {N : ℕ} (hN : ∀ i, (φ (of i)).norm ≤ N) (g h : FreeGroup (Fin n)) :
    (h⁻¹ * φ h).norm ≤ (g⁻¹ * φ g).norm + (N + 2) * (g⁻¹ * h).norm := by
  have h1 : h⁻¹ * φ h = (g⁻¹ * h)⁻¹ * (g⁻¹ * φ g) * φ (g⁻¹ * h) := by
    rw [_root_.map_mul, _root_.map_inv]; group
  have h2 := FreeGroup.norm_mul_le ((g⁻¹ * h)⁻¹ * (g⁻¹ * φ g)) (φ (g⁻¹ * h))
  have h3 := FreeGroup.norm_mul_le (g⁻¹ * h)⁻¹ (g⁻¹ * φ g)
  have h4 := Rep.norm_apply_le (ψ := φ) hN (g⁻¹ * h)
  rw [norm_inv_eq] at h3
  rw [h1]
  linarith

end Linked

namespace Rep

variable {n : ℕ} {φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)} {J : Type} [Fintype J] {r : Rep φ J}
  {N : ℕ}

/-- The bound for the chain given by a run. -/
@[expose] public def linkB (n N M B : ℕ) : ℕ := (N + 3) * (M * runB n N M B) + N

-- Runs give chains. Let `r.Nice N` hold, and let each edge `a (i + 1)` lie on the image of `a i`,
-- with at most `M` vertices between them. If the registers between the first two and between the
-- last two edges are at most `B`, then the elements of the first and of the last edge are joined by
-- a chain with bound `linkB n N M B`. If there is a step, this also bounds the defect of the last
-- edge.
private theorem Nice.chain_link (h : r.Nice N) {M B m : ℕ} {a : ℕ → FreeGroup (Fin n) × J}
    (hstep : ∀ i < m, a (i + 1) ∈ r.im (a i))
    (hM : ∀ i < m, (r.T.mid (a i) (a (i + 1))).ncard ≤ M)
    (h0 : 0 < m → ∀ w ∈ r.T.mid (a 0) (a 1), r.T.regE w (a 0) (a 1) ≤ B)
    (hm : ∀ i, i + 1 = m → ∀ w ∈ r.T.mid (a i) (a (i + 1)), r.T.regE w (a i) (a (i + 1)) ≤ B) :
    Linked φ (linkB n N M B) (a 0).1 (a m).1 ∧
      (0 < m → ((a m).1⁻¹ * φ (a m).1).norm ≤ linkB n N M B) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact ⟨Relation.ReflTransGen.refl, fun h => absurd h (lt_irrefl 0)⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have R : Run r N M k a (fun i => a (i + 1)) :=
    { tt := h.tt, bd := h.bd, card := h.card, inj := h.inj
      stepa := fun i hi => hstep i (by omega)
      stepb := fun i hi => hstep (i + 1) (by omega)
      mid_le := fun i hi => hM i (by omega) }
  have hreg : ∀ i ≤ k, ((a i).1⁻¹ * (a (i + 1)).1).norm ≤ M * runB n N M B := by
    intro i hi
    refine (norm_path_le fun v hv => R.regE_le_runB (h0 hpos) (hm k rfl) hi hv).trans ?_
    exact Nat.mul_le_mul_right _ (hM i (by omega))
  set q := M * runB n N M B with hq
  have hd : ∀ i ≤ k, ((a i).1⁻¹ * φ (a i).1).norm ≤ q + N := by
    intro i hi
    have h1 := hreg i hi
    have h2 := h.bd.frame _ _ (hstep i (by omega))
    have h3 := FreeGroup.norm_mul_le ((a i).1⁻¹ * (a (i + 1)).1) ((φ (a i).1)⁻¹ * (a (i + 1)).1)⁻¹
    have h4 : (a i).1⁻¹ * (a (i + 1)).1 * ((φ (a i).1)⁻¹ * (a (i + 1)).1)⁻¹ =
      (a i).1⁻¹ * φ (a i).1 := by group
    rw [h4, norm_inv_eq] at h3
    omega
  have hd' : ∀ i ≤ k + 1, ((a i).1⁻¹ * φ (a i).1).norm ≤ linkB n N M B := by
    intro i hi
    have hqq : q + N + (N + 2) * q = linkB n N M B := by unfold linkB; ring
    rcases Nat.lt_or_ge i (k + 1) with h1 | h1
    · exact (hd i (by omega)).trans (by rw [← hqq]; omega)
    · have h2 : i = k + 1 := by omega
      subst h2
      have h3 := defect_le h.bd.img (a k).1 (a (k + 1)).1
      have h4 := hd k le_rfl
      have h5 := Nat.mul_le_mul_left (N + 2) (hreg k le_rfl)
      omega
  refine ⟨?_, fun _ => hd' _ le_rfl⟩
  have key : ∀ i ≤ k + 1, Linked φ (linkB n N M B) (a 0).1 (a i).1 := by
    intro i
    induction i with
    | zero => exact fun _ => Relation.ReflTransGen.refl
    | succ i ih =>
      intro hi
      refine (ih (by omega)).tail ⟨?_, hd' i (by omega), hd' (i + 1) hi⟩
      refine (hreg i (by omega)).trans ?_
      unfold linkB
      rw [← hq]
      nlinarith
  exact key _ le_rfl

/-- The bounds for the registers at vertices which are not images under the `k`-th iterate. -/
@[expose] public def youB (N M B : ℕ) : ℕ → ℕ
  | 0 => B
  | k + 1 => 2 * N + M * (4 * N + (N + 1) * youB N M B k) + B

-- Young vertices. Let `r.Nice N` hold, and let each edge `a (i + 1)` lie on the image of `a i`,
-- with at most `M` vertices between them. If the registers between the first two edges are at most
-- `B`, then a vertex between `a i` and `a (i + 1)` which is not an image under the `k`-th iterate
-- of the map has register at most `youB N M B k`.
private theorem Nice.young (h : r.Nice N) {M B m : ℕ} {a : ℕ → FreeGroup (Fin n) × J}
    (hstep : ∀ i < m, a (i + 1) ∈ r.im (a i))
    (hM : ∀ i < m, (r.T.mid (a i) (a (i + 1))).ncard ≤ M)
    (h0 : 0 < m → ∀ w ∈ r.T.mid (a 0) (a 1), r.T.regE w (a 0) (a 1) ≤ B) (k : ℕ) :
    ∀ i < m, ∀ w ∈ r.T.mid (a i) (a (i + 1)), (∀ v, r.f^[k] v ≠ w) →
      r.T.regE w (a i) (a (i + 1)) ≤ youB N M B k := by
  induction k with
  | zero => intro i hi w hw hk; exact absurd rfl (hk w)
  | succ k ih =>
    intro i hi w hw hk
    unfold youB
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact (h0 hi w hw).trans (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h1 := h.bd.regE_image_le h.tt (z := w) (K := youB N M B k) (hstep j (by omega))
      (hstep (j + 1) hi) (fun v hv hvw => ih j (by omega) v hv fun u hu => hk u (by
        rw [Function.iterate_succ_apply', hu, hvw]))
    refine h1.trans ?_
    have h2 := Nat.mul_le_mul_right (4 * N + (N + 1) * youB N M B k) (hM j (by omega))
    omega

/-- The bound for the defects of edges near an end. -/
@[expose] public def dfcB (N R Q : ℕ) : ℕ := R + (N + 2) * Q

/-- The bound for the registers in the first window. -/
@[expose] public def fstB (N R Q : ℕ) : ℕ := 2 * (N + (dfcB N R Q + N))

/-- The bound for the registers of young vertices next to a sink. -/
@[expose] public def ynsB (N R Q M : ℕ) : ℕ := youB N M (fstB N R Q) N + 2 * (N + Q)

/-- The bound for the chain from an end to a sink. -/
@[expose] public def endLinkB (n N R Q M D : ℕ) : ℕ :=
  linkB n N M (fstB N R Q + D) + dfcB N R Q + Q

-- What is used of a run from an end `s` to the edge `e` at the vertex `z`.
private structure Anchor (r : Rep φ J) (N R Q M : ℕ) (s e : FreeGroup (Fin n) × J) (z : r.V)
    (a a' : FreeGroup (Fin n) × J) : Prop where
  im : a' ∈ r.im a
  dir : r.T.dirE z a = e
  near : (a'.1⁻¹ * e.1).norm ≤ R + N + Q
  size : (r.T.mid a e).ncard ≤ M + (2 * n + 1) ^ (N + Q) * N
  young : ∀ w ∈ r.T.mid a e, (∀ v, r.f^[N] v ≠ w) → r.T.regE w a e ≤ ynsB N R Q M
  link : ∀ D, (∀ w ∈ r.T.mid a e, r.T.regE w a e ≤ D) →
    Linked φ (endLinkB n N R Q M D) s.1 e.1 ∧
      (e.1⁻¹ * φ e.1).norm ≤ endLinkB n N R Q M D
  alt : a' = e ∨ (s.1⁻¹ * e.1).norm ≤ Q

-- Let `r.Nice N` hold. A run of edges with at most `M` vertices in each window gives an anchor, if
-- it starts near an edge `s` of small defect, ends with the direction of `s` at `z`, and `z` sees
-- the edge before the last one in this direction.
private theorem Nice.exists_anchor (h : r.Nice N) {R Q M : ℕ} {s s' e : FreeGroup (Fin n) × J}
    (hs : s' ∈ r.im s) (hR : (s.1⁻¹ * φ s.1).norm ≤ R) {z : r.V} (hz : r.T.dirE z s = e) {m : ℕ}
    {a : ℕ → FreeGroup (Fin n) × J} (hm : a m = e) (h0 : (s.1⁻¹ * (a 0).1).norm ≤ Q)
    (hstep : ∀ i < m, a (i + 1) ∈ r.im (a i))
    (hM : ∀ i < m, (r.T.mid (a i) (a (i + 1))).ncard ≤ M)
    (hdir : ∀ i, i + 1 = m → r.T.dirE z (a i) = e) :
    ∃ a₀ a₀', Anchor r N R Q M s e z a₀ a₀' ∧ ((m = 0 ∧ a₀ = s) ∨ ∃ i, i + 1 = m ∧ a₀ = a i) := by
  have hcard : Fintype.card J ≤ N := by have := h.card; omega
  have hd0 : ((a 0).1⁻¹ * φ (a 0).1).norm ≤ dfcB N R Q := by
    have h1 := defect_le h.bd.img s.1 (a 0).1
    have h2 := Nat.mul_le_mul_left (N + 2) h0
    unfold dfcB; omega
  have hnear0 : Near φ (dfcB N R Q + Q) s.1 (a 0).1 :=
    ⟨by omega, by unfold dfcB; omega, by omega⟩
  have hfst : 0 < m → ∀ w ∈ r.T.mid (a 0) (a 1), r.T.regE w (a 0) (a 1) ≤ fstB N R Q := by
    intro hpos w _
    refine (h.size.regE_le w _ _).trans ?_
    have h1 := h.bd.frame _ _ (hstep 0 hpos)
    have h2 := FreeGroup.norm_mul_le ((a 0).1⁻¹ * φ (a 0).1) ((φ (a 0).1)⁻¹ * (a (0 + 1)).1)
    have h3 : (a 0).1⁻¹ * φ (a 0).1 * ((φ (a 0).1)⁻¹ * (a (0 + 1)).1) =
      (a 0).1⁻¹ * (a 1).1 := by group
    rw [h3] at h2
    unfold fstB
    omega
  have hlink : ∀ D, (∀ i, i + 1 = m → ∀ w ∈ r.T.mid (a i) (a (i + 1)),
      r.T.regE w (a i) (a (i + 1)) ≤ D) → Linked φ (endLinkB n N R Q M D) s.1 e.1 ∧
        (e.1⁻¹ * φ e.1).norm ≤ endLinkB n N R Q M D := by
    intro D hD
    have h1 := h.chain_link (B := fstB N R Q + D) hstep hM
      (fun hp w hw => (hfst hp w hw).trans (by omega))
      (fun i hi w hw => (hD i hi w hw).trans (by omega))
    rw [hm] at h1
    have h2 : linkB n N M (fstB N R Q + D) ≤ endLinkB n N R Q M D := by unfold endLinkB; omega
    have h3 : dfcB N R Q + Q ≤ endLinkB n N R Q M D := by unfold endLinkB; omega
    refine ⟨(hnear0.linked.mono h3).trans (h1.1.mono h2), ?_⟩
    rcases Nat.eq_zero_or_pos m with h4 | h4
    · subst h4
      rw [← hm]
      omega
    · exact (h1.2 h4).trans h2
  rcases Nat.eq_zero_or_pos m with h4 | h4
  · subst h4
    have hse : (s.1⁻¹ * e.1).norm ≤ Q := by rw [← hm]; exact h0
    refine ⟨s, s', ⟨hs, hz, ?_, ?_, ?_, ?_, Or.inr hse⟩, Or.inl ⟨rfl, rfl⟩⟩
    · have h1 := h.bd.frame _ _ hs
      have h2 : s'.1⁻¹ * e.1 = ((φ s.1)⁻¹ * s'.1)⁻¹ * (s.1⁻¹ * φ s.1)⁻¹ * (s.1⁻¹ * e.1) := by group
      have h3 := FreeGroup.norm_mul_le (((φ s.1)⁻¹ * s'.1)⁻¹ * (s.1⁻¹ * φ s.1)⁻¹) (s.1⁻¹ * e.1)
      have h4 := FreeGroup.norm_mul_le ((φ s.1)⁻¹ * s'.1)⁻¹ (s.1⁻¹ * φ s.1)⁻¹
      rw [norm_inv_eq, norm_inv_eq] at h4
      rw [h2]; omega
    · refine (Tree.ncard_mid_le _ _).trans ((h.size.ncard_pth_le hse).trans ?_)
      exact (Nat.mul_le_mul_left _ hcard).trans (Nat.le_add_left _ _)
    · intro w _ _
      refine (h.size.regE_le w _ _).trans ?_
      unfold ynsB; omega
    · intro D _
      exact hlink D fun i hi => by omega
  · obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    refine ⟨a i, e, ⟨by rw [← hm]; exact hstep i (by omega), hdir i rfl, by simp, ?_, ?_, ?_,
      Or.inl rfl⟩, Or.inr ⟨i, rfl, rfl⟩⟩
    · rw [← hm]; exact (hM i (by omega)).trans (Nat.le_add_right _ _)
    · rw [← hm]
      intro w hw hk
      exact (h.young hstep hM hfst N i (by omega) w hw hk).trans (Nat.le_add_right _ _)
    · intro D hD
      refine hlink D fun i' hi' => ?_
      obtain rfl : i' = i := by omega
      rw [hm]; exact hD

/-- The bound for the distance of the two edges `e` and `e'` at a sink `z` in `Nice.meet`, if
`dirE z a' = dirE z b'`. Here `a'` is the edge chosen on an image in the anchor of the first run:
after at least one step it is the last edge `e`, on the image of the edge before it, and without a
step it is an edge on the image of the end `s` where the run starts. The edge `b'` is chosen in the
same way for the second run. -/
@[expose] public def snkB (N R Q : ℕ) : ℕ := 2 * (R + N + Q) + 2 * (N + (R + N + Q))

/-- The bound for the defects of the two edges `e` and `e'` at a sink `z` in the same case
`dirE z a' = dirE z b'`. -/
@[expose] public def sndB (N R Q : ℕ) : ℕ := dfcB N R Q + (N + 2) * snkB N R Q

/-- The bound for the registers at vertices not mapped to a sink `z`, in the opposite case
`dirE z a' ≠ dirE z b'`. -/
@[expose] public def awyB (N R Q : ℕ) : ℕ := 2 * (N + clsB N (N + (R + N + Q)))

/-- The bound for the registers in the last windows of two runs that meet. -/
@[expose] public def mtgB (n N R Q M : ℕ) : ℕ :=
  2 * (N + (N + 1) * (N + (R + N + Q) + sndB N R Q)) +
  ((N + 1) * (2 * N + (2 * (2 * N + (2 * (M + (2 * n + 1) ^ (N + Q) * N) + 1) *
    (4 * N + (N + 1) * ynsB N R Q M)) + (4 * (N + (R + N + Q)) + awyB N R Q))) +
    awyB N R Q + ynsB N R Q M)

/-- The bound for the defects of the edges at a sink. -/
@[expose] public def snkD (n N R Q M : ℕ) : ℕ := endLinkB n N R Q M (mtgB n N R Q M)

/-- The contribution to the bound for the chain between the ends of two runs that meet, before the
bound for the fixed vertex is added. `Nice.meet` gives a chain with bound `mlkB n N R Q M + K'`,
where `K'` is the bound assumed for the chain between the two edges at `z` if `z` is fixed and the
defects of both edges have length at most `snkD n N R Q M`. -/
@[expose] public def mlkB (n N R Q M : ℕ) : ℕ :=
  snkD n N R Q M + snkB N R Q + sndB N R Q + awyB N R Q

-- Two runs that meet give a chain. Let `r.Nice N` hold, and let two anchors lead from `s` and `t`,
-- with defects of length at most `R`, to different edges `e` and `e'` at `z`. Suppose that `e` and
-- `e'` are joined by a chain with bound `K'` if `z` is fixed and their defects have length at most
-- `snkD n N R Q M`. Then `s` and `t` are joined by a chain with bound `mlkB n N R Q M + K'`.
private theorem Nice.meet (h : r.Nice N) {R Q M K' : ℕ} {s t e e' a a' b b' : FreeGroup (Fin n) × J}
    {z : r.V} (hsR : (s.1⁻¹ * φ s.1).norm ≤ R) (htR : (t.1⁻¹ * φ t.1).norm ≤ R)
    (A₁ : Anchor r N R Q M s e z a a') (A₂ : Anchor r N R Q M t e' z b b')
    (hez : r.T.At e z) (hez' : r.T.At e' z) (hne : e ≠ e')
    (hvert : r.f z = z → (e.1⁻¹ * φ e.1).norm ≤ snkD n N R Q M →
      (e'.1⁻¹ * φ e'.1).norm ≤ snkD n N R Q M → Linked φ K' e.1 e'.1) :
    Linked φ (mlkB n N R Q M + K') s.1 t.1 := by
  set κ₁ := R + N + Q with hκ₁
  have hsnd : ∀ D, snkD n N R Q M ≤ mlkB n N R Q M + D := by intro D; unfold mlkB; omega
  -- directions of the images
  have hκ : ∀ {e a' : FreeGroup (Fin n) × J}, r.T.At e z → (a'.1⁻¹ * e.1).norm ≤ κ₁ →
      ((r.T.dirE z a').1⁻¹ * a'.1).norm ≤ N + κ₁ := by
    intro e a' he hn
    by_cases h1 : z ∈ r.T.mid a' e
    · have h2 := h.size.norm_le (Tree.dirE_mem_pth h1)
      rw [norm_inv_mul_comm]; omega
    · rw [Tree.mem_mid, not_not, Tree.dirE_self he] at h1
      rw [h1, norm_inv_mul_comm]; omega
  have hκa := hκ hez A₁.near
  have hκb := hκ hez' A₂.near
  -- it is enough to bound the registers in the last windows
  have hfin : (∀ w ∈ r.T.mid a e, r.T.regE w a e ≤ mtgB n N R Q M) →
      (∀ w ∈ r.T.mid b e', r.T.regE w b e' ≤ mtgB n N R Q M) →
      (r.f z = z ∨ (e.1⁻¹ * e'.1).norm ≤ mlkB n N R Q M) →
      Linked φ (mlkB n N R Q M + K') s.1 t.1 := by
    intro h1 h2 h3
    obtain ⟨l1, d1⟩ := A₁.link _ h1
    obtain ⟨l2, d2⟩ := A₂.link _ h2
    refine (l1.mono (hsnd K')).trans (Linked.trans ?_ (l2.symm.mono (hsnd K')))
    rcases h3 with h3 | h3
    · exact (hvert h3 d1 d2).mono (Nat.le_add_left _ _)
    · exact Near.linked ⟨by omega, d1.trans (hsnd K'), d2.trans (hsnd K')⟩
  by_cases hdir : r.T.dirE z a' = r.T.dirE z b'
  · -- the images are near each other, so one of the edges is near an end
    have h1 : (e.1⁻¹ * e'.1).norm ≤ snkB N R Q := by
      have e1 : e.1⁻¹ * e'.1 = (a'.1⁻¹ * e.1)⁻¹ * ((r.T.dirE z a').1⁻¹ * a'.1)⁻¹ *
          ((r.T.dirE z b').1⁻¹ * b'.1) * (b'.1⁻¹ * e'.1) := by rw [hdir]; group
      have e2 := FreeGroup.norm_mul_le ((a'.1⁻¹ * e.1)⁻¹ * ((r.T.dirE z a').1⁻¹ * a'.1)⁻¹ *
          ((r.T.dirE z b').1⁻¹ * b'.1)) (b'.1⁻¹ * e'.1)
      have e3 := FreeGroup.norm_mul_le ((a'.1⁻¹ * e.1)⁻¹ * ((r.T.dirE z a').1⁻¹ * a'.1)⁻¹)
          ((r.T.dirE z b').1⁻¹ * b'.1)
      have e4 := FreeGroup.norm_mul_le (a'.1⁻¹ * e.1)⁻¹ ((r.T.dirE z a').1⁻¹ * a'.1)⁻¹
      rw [norm_inv_eq, norm_inv_eq] at e4
      have e5 := A₁.near
      have e6 := A₂.near
      rw [e1]; unfold snkB; omega
    have hdf : ∀ {s e : FreeGroup (Fin n) × J}, (s.1⁻¹ * φ s.1).norm ≤ R →
        (s.1⁻¹ * e.1).norm ≤ Q → (e.1⁻¹ * φ e.1).norm ≤ dfcB N R Q := by
      intro s e hs hse
      have h2 := defect_le h.bd.img s.1 e.1
      have h3 := Nat.mul_le_mul_left (N + 2) hse
      unfold dfcB; omega
    have hstep : ∀ {e e' : FreeGroup (Fin n) × J}, (e.1⁻¹ * φ e.1).norm ≤ dfcB N R Q →
        (e.1⁻¹ * e'.1).norm ≤ snkB N R Q → (e'.1⁻¹ * φ e'.1).norm ≤ sndB N R Q := by
      intro e e' he hee
      have h2 := defect_le h.bd.img e.1 e'.1
      have h3 := Nat.mul_le_mul_left (N + 2) hee
      unfold sndB; omega
    have hd : (e.1⁻¹ * φ e.1).norm ≤ sndB N R Q ∧ (e'.1⁻¹ * φ e'.1).norm ≤ sndB N R Q := by
      have h1' : (e'.1⁻¹ * e.1).norm ≤ snkB N R Q := by rw [norm_inv_mul_comm]; exact h1
      rcases A₁.alt with h2 | h2
      · rcases A₂.alt with h3 | h3
        · rw [h2, h3, Tree.dirE_self hez, Tree.dirE_self hez'] at hdir
          exact (hne hdir).elim
        · have h4 := hdf htR h3
          exact ⟨hstep h4 h1', h4.trans (Nat.le_add_right _ _)⟩
      · have h4 := hdf hsR h2
        exact ⟨h4.trans (Nat.le_add_right _ _), hstep h4 h1⟩
    have hreg : ∀ {a a' e : FreeGroup (Fin n) × J}, a' ∈ r.im a → (a'.1⁻¹ * e.1).norm ≤ κ₁ →
        (e.1⁻¹ * φ e.1).norm ≤ sndB N R Q → ∀ w, r.T.regE w a e ≤ mtgB n N R Q M := by
      intro a a' e ha hae he w
      have h2 := h.bd.frame _ _ ha
      have h3 : φ (a.1⁻¹ * e.1) = ((φ a.1)⁻¹ * a'.1) * (a'.1⁻¹ * e.1) * (e.1⁻¹ * φ e.1) := by
        rw [_root_.map_mul, _root_.map_inv]; group
      have h4 := FreeGroup.norm_mul_le (((φ a.1)⁻¹ * a'.1) * (a'.1⁻¹ * e.1)) (e.1⁻¹ * φ e.1)
      have h5 := FreeGroup.norm_mul_le ((φ a.1)⁻¹ * a'.1) (a'.1⁻¹ * e.1)
      rw [← h3] at h4
      have h6 := norm_apply_le (ψ := φ.symm) h.bd.inv (φ (a.1⁻¹ * e.1))
      rw [MulEquiv.symm_apply_apply] at h6
      have h7 : (N + 1) * (φ (a.1⁻¹ * e.1)).norm ≤ (N + 1) * (N + κ₁ + sndB N R Q) :=
        Nat.mul_le_mul_left _ (by omega)
      refine (h.size.regE_le w _ _).trans ?_
      have h8 : 2 * (N + (a.1⁻¹ * e.1).norm) ≤ 2 * (N + (N + 1) * (N + κ₁ + sndB N R Q)) := by omega
      refine h8.trans ?_
      unfold mtgB
      exact Nat.le_add_right _ _
    refine hfin (fun w _ => hreg A₁.im A₁.near hd.1 w) (fun w _ => hreg A₂.im A₂.near hd.2 w)
      (Or.inr (h1.trans ?_))
    unfold mlkB; omega
  · -- vertices that are not mapped to `z` have small registers
    have hsink : ∀ w, r.f w ≠ z → r.T.regE w a b ≤ awyB N R Q := fun w hw =>
      h.bd.sink h.size A₁.im A₂.im (Tree.mem_mid.2 hdir) hκa hκb hw
    have hzab : z ∈ r.T.mid a b := by rw [Tree.mem_mid, A₁.dir, A₂.dir]; exact hne
    have heP : e ∈ r.T.pth a b := by rw [← A₁.dir]; exact Tree.dirE_mem_pth hzab
    have heP' : e' ∈ r.T.pth a b := by rw [← A₂.dir]; exact Tree.dirE_mem_pth' hzab
    have hr1 : ∀ w ∈ r.T.mid a e, r.T.regE w a e = r.T.regE w a b := by
      intro w hw
      refine Tree.regE_congr rfl ?_
      exact (Tree.dirE_of_mem_pth heP w).resolve_left (Ne.symm hw)
    have hr2 : ∀ w ∈ r.T.mid b e', r.T.regE w b e' = r.T.regE w a b := by
      intro w hw
      rw [Tree.regE_comm w a b]
      refine Tree.regE_congr rfl ?_
      exact (Tree.dirE_of_mem_pth heP' w).resolve_right (Ne.symm hw)
    have hsplit : ∀ w ∈ r.T.mid a b, w ≠ z → w ∈ r.T.mid a e ∨ w ∈ r.T.mid b e' := by
      intro w hw hwz
      by_contra hcon
      push Not at hcon
      simp only [Tree.mem_mid, not_not] at hcon hw
      refine hw (hcon.1.trans (Eq.trans ?_ hcon.2.symm))
      exact (Tree.dir_of_at hwz hez).unique (Tree.dir_of_at hwz hez')
    have hyoung : ∀ w ∈ r.T.mid a b, w ≠ z → (∀ v, r.f^[N] v ≠ w) →
        r.T.regE w a b ≤ ynsB N R Q M := by
      intro w hw hwz hk
      rcases hsplit w hw hwz with h1 | h1
      · rw [← hr1 w h1]; exact A₁.young w h1 hk
      · rw [← hr2 w h1]; exact A₂.young w h1 hk
    have hsub1 : ∀ w ∈ r.T.mid a e, w ∈ r.T.mid a b ∧ w ≠ z := by
      intro w hw
      refine ⟨?_, ?_⟩
      · rw [Tree.mem_mid, ← (Tree.dirE_of_mem_pth heP w).resolve_left (Ne.symm hw)]; exact hw
      · rintro rfl
        exact hw (A₁.dir.trans (Tree.dirE_self hez).symm)
    have hsub2 : ∀ w ∈ r.T.mid b e', w ∈ r.T.mid a b ∧ w ≠ z := by
      intro w hw
      refine ⟨?_, ?_⟩
      · rw [Tree.mem_mid, ← (Tree.dirE_of_mem_pth heP' w).resolve_right (Ne.symm hw)]
        exact Ne.symm hw
      · rintro rfl
        exact hw (A₂.dir.trans (Tree.dirE_self hez').symm)
    -- all registers except the one at `z` are small
    have hall : ∀ w ∈ r.T.mid a b, w ≠ z → r.T.regE w a b ≤ mtgB n N R Q M := by
      intro w hw hwz
      by_cases h1 : r.f w = z
      swap
      · refine (hsink w h1).trans ?_
        unfold mtgB; omega
      by_cases h2 : ∃ v, r.f^[N] v = w
      swap
      · push Not at h2
        refine (hyoung w hw hwz h2).trans ?_
        unfold mtgB; omega
      obtain ⟨v₀, hv₀⟩ := h2
      have hinj : ∀ v, v ≠ w → r.f v = r.f w → ∀ u, r.f^[N] u ≠ v := by
        intro v hvw hfv u hu
        refine hvw ?_
        rw [← hu, ← hv₀]
        exact h.inj u v₀ (by rw [hu, hv₀, hfv])
      have h3 : r.f z ≠ z := by
        intro h3
        have h4 : r.f^[N] z = z := Function.iterate_fixed h3 N
        exact hinj z (Ne.symm hwz) (h3.trans h1.symm) z h4
      have h4 := h.bd.regE_le_image h.tt hw A₁.im A₂.im (K := ynsB N R Q M) (by
        intro v hv hvw hfv
        have hvz : v ≠ z := by rintro rfl; exact h3 (hfv.trans h1)
        exact hyoung v hv hvz (hinj v hvw hfv))
      have h5 : r.T.regE (r.f w) a' b' ≤ 4 * (N + κ₁) + awyB N R Q := by
        rw [h1]
        have e1 := Tree.regE_triangle (T := r.T) z a' e b'
        have e2 := Tree.regE_triangle (T := r.T) z e e' b'
        have e3 : r.T.regE z e e' = r.T.regE z a b := by
          refine Tree.regE_congr ?_ ?_
          · rw [A₁.dir, Tree.dirE_self hez]
          · rw [A₂.dir, Tree.dirE_self hez']
        have e4 := hsink z h3
        have e5 := h.size.regE_le z a' e
        have e6 := h.size.regE_le z b' e'
        rw [Tree.regE_comm] at e6
        have e7 := A₁.near
        have e8 := A₂.near
        omega
      have h6 : (r.T.mid a b).ncard ≤ 2 * (M + (2 * n + 1) ^ (N + Q) * N) + 1 := by
        have e1 : r.T.mid a b ⊆ (r.T.mid a e ∪ r.T.mid b e') ∪ {z} := by
          intro w hw
          by_cases hwz : w = z
          · exact Or.inr hwz
          · exact Or.inl (hsplit w hw hwz)
        have e2 := Set.ncard_le_ncard e1 (((r.T.mid_finite a e).union (r.T.mid_finite b e')).union
          (Set.finite_singleton z))
        have e3 := Set.ncard_union_le (r.T.mid a e ∪ r.T.mid b e') {z}
        have e4 := Set.ncard_union_le (r.T.mid a e) (r.T.mid b e')
        rw [Set.ncard_singleton] at e3
        have e5 := A₁.size
        have e6 := A₂.size
        omega
      have h7 := Nat.mul_le_mul_right (4 * N + (N + 1) * ynsB N R Q M) h6
      have h8 : (N + 1) * (2 * N + (2 * (2 * N + (r.T.mid a b).ncard *
          (4 * N + (N + 1) * ynsB N R Q M)) + r.T.regE (r.f w) a' b')) ≤
          (N + 1) * (2 * N + (2 * (2 * N + (2 * (M + (2 * n + 1) ^ (N + Q) * N) + 1) *
          (4 * N + (N + 1) * ynsB N R Q M)) + (4 * (N + κ₁) + awyB N R Q))) :=
        Nat.mul_le_mul_left _ (by omega)
      refine (h4.trans h8).trans ?_
      unfold mtgB
      rw [← hκ₁]
      omega
    refine hfin (fun w hw => ?_) (fun w hw => ?_) ?_
    · rw [hr1 w hw]; exact hall w (hsub1 w hw).1 (hsub1 w hw).2
    · rw [hr2 w hw]; exact hall w (hsub2 w hw).1 (hsub2 w hw).2
    · by_cases h1 : r.f z = z
      · exact Or.inl h1
      · right
        have h2 := hsink z h1
        have h3 : r.T.regE z a b = (e.1⁻¹ * e'.1).norm := by
          unfold Tree.regE; rw [A₁.dir, A₂.dir]
        rw [h3] at h2
        refine h2.trans ?_
        unfold mlkB; omega

/-- The radius of the neighbourhoods of the ends. -/
@[expose] public def radB (N R : ℕ) : ℕ := N + (2 * N + R)

/-- The threshold for the defects in the hypothesis of `Nice.linked` on fixed vertices: only the
elements of edges at a common fixed vertex whose defects have length at most `vtxB n N R` are
assumed to be joined by a chain. -/
@[expose] public def vtxB (n N R : ℕ) : ℕ := snkD n N R (radB N R) (winB n N (R + N))

/-- The bound for the chain between two edges. -/
@[expose] public def redB (n N R K' : ℕ) : ℕ :=
  mlkB n N R (radB N R) (winB n N (R + N)) + K' + (2 * radB N R + R)

-- Let `r.Nice N` hold and `N ≤ R`. If the elements of any two edges at a common fixed vertex, with
-- defects of length at most `vtxB n N R`, are joined by a chain with bound `K'`, then the elements
-- of any two edges with defects of length at most `R` are joined by a chain with bound
-- `redB n N R K'`. The induction is on the number of vertices between them.
public theorem Nice.linked (h : r.Nice N) {R K' : ℕ} (hNR : N ≤ R)
    (hvert : ∀ (z : r.V) (e e' : FreeGroup (Fin n) × J), r.f z = z → r.T.At e z → r.T.At e' z →
      (e.1⁻¹ * φ e.1).norm ≤ vtxB n N R → (e'.1⁻¹ * φ e'.1).norm ≤ vtxB n N R →
      Linked φ K' e.1 e'.1) (k : ℕ) :
    ∀ s t : FreeGroup (Fin n) × J, (r.T.mid s t).ncard ≤ k → (s.1⁻¹ * φ s.1).norm ≤ R →
      (t.1⁻¹ * φ t.1).norm ≤ R → Linked φ (redB n N R K') s.1 t.1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s t hk hsR htR
    set P := r.T.pth s t with hP
    by_cases hfix : ∃ c ∈ P, c ≠ s ∧ c ≠ t ∧ c ∈ r.im c
    · obtain ⟨c, hc, hcs, hct, hcc⟩ := hfix
      have hcR : (c.1⁻¹ * φ c.1).norm ≤ R := by
        rw [norm_inv_mul_comm]; exact (h.bd.frame c c hcc).trans hNR
      have h1 := Tree.ncard_mid_add hc
      have h2 : 0 < (r.T.mid s c).ncard :=
        (Set.ncard_pos (r.T.mid_finite _ _)).2 (Tree.mid_nonempty (Ne.symm hcs))
      have h3 : 0 < (r.T.mid c t).ncard :=
        (Set.ncard_pos (r.T.mid_finite _ _)).2 (Tree.mid_nonempty hct)
      exact (ih _ (by omega) s c le_rfl hsR hcR).trans (ih _ (by omega) c t le_rfl hcR htR)
    push Not at hfix
    obtain ⟨x, y, w1, w2⟩ := r.T.exists_window s t
    obtain ⟨s', hs⟩ : ∃ s', s' ∈ r.im s := by
      obtain ⟨d, hd⟩ := Tree.exists_dir (T := r.T) (h.tt.ne w1.1.joins_far)
      exact ⟨d, by rw [im_eq w1.1.joins_far]; exact hd.2⟩
    obtain ⟨t', ht⟩ : ∃ t', t' ∈ r.im t := by
      obtain ⟨d, hd⟩ := Tree.exists_dir (T := r.T) (h.tt.ne w2.1.joins_far)
      exact ⟨d, by rw [im_eq w2.1.joins_far]; exact hd.2⟩
    have hnear : ∀ {s d : FreeGroup (Fin n) × J}, (s.1⁻¹ * φ s.1).norm ≤ R → d ∈ r.im s →
        (s.1⁻¹ * d.1).norm ≤ R + N := by
      intro s d hs hd
      have h1 := FreeGroup.norm_mul_le (s.1⁻¹ * φ s.1) ((φ s.1)⁻¹ * d.1)
      have h2 : s.1⁻¹ * φ s.1 * ((φ s.1)⁻¹ * d.1) = s.1⁻¹ * d.1 := by group
      rw [h2] at h1
      have h3 := h.bd.frame s d hd
      omega
    set C := 2 * N + R with hC
    set A : Set (FreeGroup (Fin n) × J) :=
      {e | ∃ d ∈ P, (s.1⁻¹ * d.1).norm ≤ C ∧ e ∈ r.T.pth s d} with hA
    set B : Set (FreeGroup (Fin n) × J) :=
      {e | ∃ d ∈ P, (t.1⁻¹ * d.1).norm ≤ C ∧ e ∈ r.T.pth d t} with hB
    have hAn : ∀ e ∈ A, (s.1⁻¹ * e.1).norm ≤ radB N R := by
      rintro e ⟨d, -, h1, h2⟩
      have := h.size.norm_le h2
      unfold radB; omega
    have hBn : ∀ e ∈ B, (t.1⁻¹ * e.1).norm ≤ radB N R := by
      rintro e ⟨d, -, h1, h2⟩
      rw [Tree.pth_comm] at h2
      have := h.size.norm_le h2
      unfold radB; omega
    by_cases hdisj : ∃ e ∈ A, e ∈ B
    · obtain ⟨e, heA, heB⟩ := hdisj
      refine Near.linked ⟨?_, ?_, ?_⟩
      · have h1 := hAn e heA
        have h2 := hBn e heB
        have h3 := FreeGroup.norm_mul_le (s.1⁻¹ * e.1) (t.1⁻¹ * e.1)⁻¹
        have h4 : s.1⁻¹ * e.1 * (t.1⁻¹ * e.1)⁻¹ = s.1⁻¹ * t.1 := by group
        rw [h4, norm_inv_eq] at h3
        unfold redB; omega
      · unfold redB; omega
      · unfold redB; omega
    push Not at hdisj
    have hA0 : ∀ e ∈ P, (s.1⁻¹ * e.1).norm ≤ C → e ∈ A := fun e he h1 =>
      ⟨e, he, h1, Tree.right_mem_pth _ _⟩
    have hB0 : ∀ e ∈ P, (t.1⁻¹ * e.1).norm ≤ C → e ∈ B := fun e he h1 =>
      ⟨e, he, h1, Tree.left_mem_pth _ _⟩
    have hsA : s ∈ A := hA0 s (Tree.left_mem_pth _ _) (by simp)
    have htB : t ∈ B := hB0 t (Tree.right_mem_pth _ _) (by simp)
    have hside : ∀ {s s' e : FreeGroup (Fin n) × J} {x : r.V}, r.T.At s x → s' ∈ r.im s →
        (s.1⁻¹ * φ s.1).norm ≤ R → ¬ (s.1⁻¹ * e.1).norm ≤ C → r.T.sd e (r.f x) = r.T.sd e x := by
      intro s s' e x hx hs hsR he
      have h1 : e ∉ r.im s := fun h1 => he ((hnear hsR h1).trans (by omega))
      have h2 : e ∉ r.T.pth s s' := fun h2 => he (by
        have := h.size.norm_le h2
        have := hnear hsR hs
        omega)
      have h3 : s ≠ e := by rintro rfl; exact he (by simp)
      rw [sd_image_end hx hs h1 h2, Tree.sd_at hx h3]
    have H : r.Ends s t x y A B :=
      { dx := w1, dy := w2, sA := hsA, tB := htB
        A_sub := by rintro e ⟨d, hd, -, h2⟩; exact (Tree.pth_trans hd h2).1
        B_sub := by
          rintro e ⟨d, hd, -, h2⟩
          rw [hP, Tree.pth_comm] at hd
          rw [Tree.pth_comm] at h2 ⊢
          exact (Tree.pth_trans hd h2).1
        A_down := by
          rintro e ⟨d, hd, h1, h2⟩ c hc
          exact ⟨d, hd, h1, (Tree.pth_trans h2 hc).1⟩
        B_up := by
          rintro e ⟨d, hd, h1, h2⟩ c hc
          refine ⟨d, hd, h1, ?_⟩
          rw [Tree.pth_comm] at h2 hc ⊢
          exact (Tree.pth_trans h2 hc).1
        disj := hdisj
        sdx := fun e he h1 _ => hside w1.1 hs hsR fun h2 => h1 (hA0 e he h2)
        sdy := fun e he _ h1 => hside w2.1 ht htR fun h2 => h1 (hB0 e he h2)
        no_fix := hfix }
    obtain ⟨z, e, e', hez, hez', hne, hze, hze', heP, heP', ⟨m, a, ha1, ha2, ha3, ha4, ha5⟩,
      m', b, hb1, hb2, hb3, hb4, hb5⟩ := H.exists_sink
    have hwin : ∀ {m : ℕ} {a : ℕ → FreeGroup (Fin n) × J}, (∀ i < m, a (i + 1) ∈ r.im (a i)) →
        (∀ i ≤ m, a i ∈ P) → ∀ i < m, (r.T.mid (a i) (a (i + 1))).ncard ≤ winB n N (R + N) :=
      fun h1 h2 i hi => h.window_le hs ht (hnear hsR hs) (hnear htR ht) (h2 i (by omega))
        (h2 (i + 1) (by omega)) (h1 i hi)
    obtain ⟨a₀, a₀', A₁, -⟩ := h.exists_anchor hs hsR hze ha1 (hAn _ ha2) ha3 (hwin ha3 ha4)
      (fun i hi => (Tree.dirE_of_mem_pth (ha5 i hi) z).elim (fun h1 => h1.trans hze)
        fun h1 => h1.trans (Tree.dirE_self hez))
    obtain ⟨b₀, b₀', A₂, -⟩ := h.exists_anchor ht htR hze' hb1 (hBn _ hb2) hb3 (hwin hb3 hb4)
      (fun i hi => (Tree.dirE_of_mem_pth (hb5 i hi) z).elim
        (fun h1 => h1.trans (Tree.dirE_self hez')) fun h1 => h1.trans hze')
    refine (h.meet (K' := K') hsR htR A₁ A₂ hez hez' hne fun hz h1 h2 =>
      hvert z e e' hz hez hez' h1 h2).mono ?_
    unfold redB; omega

end Rep

end MetaMathlibExt.FreeSplitting.Internal
