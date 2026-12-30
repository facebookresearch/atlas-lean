/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.CutAlgebra
import MathlibExt.GraphTheory.PlanarQueueNumber.RayDirection
public import Mathlib.Order.Prod.Lex.Basic

/-! # Eliminating the first edge of an even subgraph by an empty triangle -/

namespace PlanarQueueNumber.Geometry.Faces

open SimpleGraph

/-- **Area-preserving sweep coordinates.** Orientation-preserving coordinates with distinct
horizontal coordinates for all labels. -/
public structure SweepChart {V : Type*} (f : V → ℝ × ℝ) where
  /-- **Horizontal coordinate.** -/
  x : V → ℝ
  /-- **Vertical coordinate.** -/
  y : V → ℝ
  /-- **Distinct abscissas.** The horizontal projection separates the vertices. -/
  inj : Function.Injective x
  /-- **Area preservation.** The new coordinates preserve signed double area. -/
  area : ∀ a b c, Orient f a b c = (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a)

/-- **Separating the abscissas.** An injective finite placement admits orientation-preserving
sweep coordinates. -/
public theorem exists_sweepChart {V : Type*} [Finite V] {f : V → ℝ × ℝ} (hi : Function.Injective f)
    :
    Nonempty (SweepChart f) := by
  let D := {e : V × V // e.1 ≠ e.2}
  let w (e : D) := f e.val.2 - f e.val.1
  have hn (e : D) : w e ≠ (0,0) := fun h => e.property (hi (sub_eq_zero.mp h)).symm
  obtain ⟨s,hs⟩ := exists_avoiding_slope w hn
  refine ⟨⟨fun a => s * (f a).1 - (f a).2, fun a => (f a).1, ?_, ?_⟩⟩
  · intro a b he
    by_contra hne
    apply hs ⟨(a,b),hne⟩
    change (f b).2 - (f a).2 = s * ((f b).1 - (f a).1)
    linarith
  · intro a b c
    simp only [Orient,cross,Prod.fst_sub,Prod.snd_sub]
    ring

/-- **Sweep order.** Order key for a rightward edge: first its starting abscissa, then its slope.
-/
@[expose] public noncomputable def SweepChart.key {V : Type*} {f : V → ℝ × ℝ} (C : SweepChart f)
    (a b : V) : ℝ ×ₗ ℝ := toLex (C.x a,(C.y b - C.y a)/(C.x b - C.x a))

private theorem slope_iff {V : Type*} {f : V → ℝ × ℝ} (C : SweepChart f) {a b c : V}
    (hx : C.x a < C.x b) (hy : C.x a < C.x c) : C.key a b < C.key a c ↔ 0 < Orient f a b c := by
  simp only [SweepChart.key,Prod.Lex.toLex_lt_toLex,lt_self_iff_false,true_and,false_or, C.area]
  rw [div_lt_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy)]
  constructor <;> intro h <;> linarith

-- Distinct rightward edges have distinct sweep keys in general position.
public theorem SweepChart.edge_key_inj {V : Type*} {f : V → ℝ × ℝ} (C : SweepChart f)
    (hgp : GeneralPosition f) {a b u v : V} (hab : C.x a < C.x b) (huv : C.x u < C.x v)
    (he : C.key a b = C.key u v) : a = u ∧ b = v := by
  have hax : C.x a = C.x u := congrArg (fun z => (ofLex z).1) he
  obtain rfl := C.inj hax
  refine ⟨rfl,?_⟩
  by_contra hne
  have h₁ := (slope_iff C hab huv).not.mp he.ge.not_gt
  have h₂ := (slope_iff C huv hab).not.mp he.le.not_gt
  have hreal : Orient f a b v ≠ 0 := orient_ne_zero hgp (fun h => hab.ne (congrArg C.x h))
    hne (fun h => huv.ne (congrArg C.x h))
  rw [orient_swap_bc] at h₂
  apply hreal
  linarith

private theorem second_neighbor {V : Type*} [Finite V] {K : SimpleGraph V} (he : EvenDegrees K)
    {a b : V} (hab : K.Adj a b) : ∃ w, K.Adj a w ∧ w ≠ b := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  by_contra! hn
  have hset : K.neighborFinset a = {b} := by
    ext w
    simp only [mem_neighborFinset,Finset.mem_singleton]
    exact ⟨hn w,fun h => h ▸ hab⟩
  have hd := he a
  rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree,hset,
    Finset.card_singleton] at hd
  exact (by decide : ¬ Even (1 : ℕ)) hd

/-- **Sweeping an even subgraph.** At the first rightward edge of a nonempty even subgraph
(ordered by start and slope), one can flip a triangular face whose two other edges are later in
the same sweep. -/
public theorem SweepChart.forward_face {V : Type*} [Finite V] {f : V → ℝ × ℝ} (C : SweepChart f)
    {G K : SimpleGraph V} (hgp : GeneralPosition f) (hm : Maximal (fun H => CrossingFree H f) G)
    (hsub : K ≤ G) (he : EvenDegrees K) {a b : V} (hab : K.Adj a b) (hx : C.x a < C.x b)
    (hmin : ∀ u v, K.Adj u v → C.x u < C.x v → C.key a b ≤ C.key u v) :
    ∃ c, EmptyTri f G a b c ∧ C.x a < C.x c ∧ C.key a b < C.key a c := by
  let finiteV : Fintype V := Fintype.ofFinite V
  obtain ⟨w,haw,hwb⟩ := second_neighbor he hab
  have hw : C.x a < C.x w := by
    rcases lt_trichotomy (C.x a) (C.x w) with h | h | h
    · exact h
    · exact (haw.ne (C.inj h)).elim
    · exact ((hmin w a haw.symm h).not_gt (Prod.Lex.left _ _ h)).elim
  have hneq : C.key a b ≠ C.key a w := fun h => hwb (C.edge_key_inj hgp hx hw h).2.symm
  have hbw := (slope_iff C hx hw).mp (lt_of_le_of_ne (hmin a w haw hw) hneq)
  have ep : EdgeCompatible f = (fun H => CrossingFree H f) := funext
    fun _ => propext edgeCompatible_iff
  obtain ⟨c,hc,first⟩ := exists_emptyTri_left_first hgp (ep.symm ▸ hm) (hsub hab) ⟨w,hbw⟩
  have hcx : C.x a < C.x c := by
    by_cases hwc : w = c
    · exact hwc ▸ hw
    have hcw := first w (hsub haw) hbw hwc
    have iden : (C.x c-C.x a) * Orient f a b w =
        (C.x b-C.x a) * Orient f a c w + (C.x w-C.x a) * Orient f a b c := by
      simp only [C.area]; ring
    have hp : 0 < (C.x c-C.x a)*Orient f a b w := by
      rw [iden]; exact add_pos (mul_pos (sub_pos.mpr hx) hcw) (mul_pos (sub_pos.mpr hw) hc.1)
    exact sub_pos.mp ((mul_pos_iff_of_pos_right hbw).mp hp)
  exact ⟨c,hc,hcx,(slope_iff C hx hcx).mpr hc.1⟩

end PlanarQueueNumber.Geometry.Faces
