/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.MeshKappa
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The loop of a quadrilateral face

Around a quadrilateral face of a mesh drawing run sixteen arcs: for each side, the core of its
edge wall, the core of the connector at the next corner, a piece of that corner's vertex wall
and the core of the next connector backwards. They form a simple loop.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

namespace MeshDrawing

variable {α β : Type} (D : MeshDrawing α β) (ends : β → α × α)

/- The edge `e` joins the two different vertices `x` and `y`. -/
def Joins (x y : α) (e : β) : Prop :=
  (ends e = (x, y) ∨ ends e = (y, x)) ∧ x ≠ y

theorem dgam_props {x y : α} {e : β} (h : Joins ends x y e)
    (oe : D.ok (.conn (ends e).1 e) ∧ D.ok (.conn (ends e).2 e)) :
    (D.dgam ends x e).head? = some (D.gend ends x e) ∧
    (D.dgam ends x e).getLast? = some (D.gend ends y e) ∧
    (∀ c ∈ D.dgam ends x e, c ∈ D.wall (.conn x e) → c = D.gend ends x e) ∧
    (∀ c ∈ D.dgam ends x e, c ∈ D.wall (.conn y e) → c = D.gend ends y e) ∧
    2 ≤ (D.dgam ends x e).length ∧ (D.dgam ends x e).Nodup ∧
    (D.dgam ends x e).IsChain GridAdj ∧ (∀ c ∈ D.dgam ends x e, c ∈ D.wall (.edge e)) := by
  obtain ⟨he | he, hxy⟩ := h
  · rw [he] at oe
    obtain ⟨cx, cy, hh, hl, h1, h2, h3, h4, h5, h6, h7, h8⟩ := D.gamma_props x y e hxy oe.1 oe.2
    have e1 : D.dgam ends x e = D.gamma x y e := by simp [dgam, gam, he]
    have g1 : D.gend ends x e = cx := by simp [gend, gam, he, hh]
    have g2 : D.gend ends y e = cy := by simpa [gend, gam, he, hl] using fun h => absurd h hxy
    rw [e1, g1, g2]
    exact ⟨hh, hl, h3, h4, h5, h6, h7, h8⟩
  · rw [he] at oe
    obtain ⟨cy, cx, hh, hl, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      D.gamma_props y x e hxy.symm oe.1 oe.2
    have e1 : D.dgam ends x e = (D.gamma y x e).reverse := by simp [dgam, gam, he, hxy.symm]
    have g1 : D.gend ends x e = cx := by simp [gend, gam, he, hl, hxy.symm]
    have g2 : D.gend ends y e = cy := by simp [gend, gam, he, hh]
    rw [e1, g1, g2]
    refine ⟨by rw [List.head?_reverse, hl], by rw [List.getLast?_reverse, hh],
      fun c hc => h4 c (List.mem_reverse.mp hc), fun c hc => h3 c (List.mem_reverse.mp hc),
      by simpa using h5, List.nodup_reverse.mpr h6, ?_, fun c hc => h8 c (List.mem_reverse.mp hc)⟩
    exact List.isChain_reverse.mpr (h7.imp fun a b hab =>
      (by simp only [GridAdj] at hab ⊢; omega : GridAdj b a))

/- Where the core of the connector of `x` on `e` reaches the vertex wall. -/
noncomputable def kend (x : α) (e : β) : ℕ × ℕ := (D.kap ends x e).getLast?.getD (0, 0)

/- The piece of the vertex wall of `x` between the connectors on `e` and `e'`. -/
noncomputable def piece (x : α) (e e' : β) : List (ℕ × ℕ) :=
  between (D.wall (.vert x)) ((D.wall (.vert x)).idxOf (D.kend ends x e))
    ((D.wall (.vert x)).idxOf (D.kend ends x e'))

theorem kend_mem {x : α} {e : β} (he : (ends e).1 ≠ (ends e).2)
    (oe : D.ok (.conn (ends e).1 e) ∧ D.ok (.conn (ends e).2 e))
    (hx : x = (ends e).1 ∨ x = (ends e).2) :
    (D.kap ends x e).getLast? = some (D.kend ends x e) ∧ D.kend ends x e ∈ D.wall (.vert x) ∧
      D.kend ends x e ∈ D.wall (.conn x e) := by
  obtain ⟨cv, -, hl, hcv, -, -, -, -, -, hsub⟩ := D.kap_props ends x e he hx oe.1 oe.2
  have : D.kend ends x e = cv := by simp [kend, hl]
  rw [this]
  exact ⟨hl, hcv, hsub _ (List.mem_of_getLast? hl)⟩

theorem piece_props {x : α} {e e' : β} (hee : e ≠ e') (he : (ends e).1 ≠ (ends e).2)
    (oe : D.ok (.conn (ends e).1 e) ∧ D.ok (.conn (ends e).2 e))
    (oe' : D.ok (.conn (ends e').1 e') ∧ D.ok (.conn (ends e').2 e')) (ov : D.ok (.vert x))
    (hx : x = (ends e).1 ∨ x = (ends e).2) (he' : (ends e').1 ≠ (ends e').2)
    (hx' : x = (ends e').1 ∨ x = (ends e').2) :
    (D.piece ends x e e').head? = some (D.kend ends x e) ∧
    (D.piece ends x e e').getLast? = some (D.kend ends x e') ∧
    2 ≤ (D.piece ends x e e').length ∧ (D.piece ends x e e').Nodup ∧
    (D.piece ends x e e').IsChain GridAdj ∧ ∀ c ∈ D.piece ends x e e', c ∈ D.wall (.vert x) := by
  obtain ⟨-, h1, h2⟩ := D.kend_mem ends he oe hx
  obtain ⟨-, h1', h2'⟩ := D.kend_mem ends he' oe' hx'
  have oxe : D.ok (.conn x e) := by rcases hx with rfl | rfl; exacts [oe.1, oe.2]
  have oxe' : D.ok (.conn x e') := by rcases hx' with rfl | rfl; exacts [oe'.1, oe'.2]
  have hP := D.path (.vert x) ov
  have hi := List.idxOf_lt_length_of_mem h1
  have hj := List.idxOf_lt_length_of_mem h1'
  have gi := List.getElem_idxOf hi
  have gj := List.getElem_idxOf hj
  have hne : (D.wall (.vert x)).idxOf (D.kend ends x e) ≠
    (D.wall (.vert x)).idxOf (D.kend ends x e') := by
    intro hidx
    have : D.kend ends x e = D.kend ends x e' := by rw [← gi, ← gj]; exact getElem_congr rfl hidx _
    exact D.disj (.conn x e) (.conn x e') oxe oxe' (by simp [hee]) (by simp [MWall.Adj]) _ h2
      (this ▸ h2')
  refine ⟨by rw [piece, head?_between hi, List.getElem?_eq_getElem hi, gi],
    by rw [piece, getLast?_between hj, List.getElem?_eq_getElem hj, gj], ?_,
    nodup_between hP.2.1 _ _, isChain_between hP.2.2 _ _, fun c hc => between_sub hc⟩
  change 2 ≤ (between _ _ _).length
  rw [length_between hi hj]; omega

theorem joins_inc {x y : α} {e : β} (h : Joins ends x y e) :
    (ends e).1 ≠ (ends e).2 ∧ (x = (ends e).1 ∨ x = (ends e).2) ∧
      (y = (ends e).1 ∨ y = (ends e).2) := by
  obtain ⟨he | he, hxy⟩ := h <;> rw [he] <;> simp [hxy, hxy.symm]

/- The sixteen arcs around a quadrilateral face `x 0, e 0, x 1, e 1, x 2, e 2, x 3, e 3`. -/
noncomputable def faceArc (x : Fin 4 → α) (e : Fin 4 → β) (k : Fin 16) : List (ℕ × ℕ) :=
  let i : Fin 4 := ⟨k.val / 4, by omega⟩
  if k.val % 4 = 0 then D.dgam ends (x i) (e i)
  else if k.val % 4 = 1 then D.kap ends (x (i + 1)) (e i)
  else if k.val % 4 = 2 then D.piece ends (x (i + 1)) (e i) (e (i + 1))
  else (D.kap ends (x (i + 1)) (e (i + 1))).reverse

/- The wall carrying each arc. -/
def faceWall (x : Fin 4 → α) (e : Fin 4 → β) (k : Fin 16) : MWall α β :=
  let i : Fin 4 := ⟨k.val / 4, by omega⟩
  if k.val % 4 = 0 then .edge (e i)
  else if k.val % 4 = 1 then .conn (x (i + 1)) (e i)
  else if k.val % 4 = 2 then .vert (x (i + 1))
  else .conn (x (i + 1)) (e (i + 1))

theorem faceArc_m0 (x : Fin 4 → α) (e : Fin 4 → β) (k : Fin 16) (i : Fin 4) (hi : i.val = k.val / 4)
    (h : k.val % 4 = 0) : D.faceArc ends x e k = D.dgam ends (x i) (e i) := by
  have : i = ⟨k.val / 4, by omega⟩ := Fin.ext hi
  rw [this]; simp [faceArc, h]

theorem faceArc_m1 (x : Fin 4 → α) (e : Fin 4 → β) (k : Fin 16) (i : Fin 4) (hi : i.val = k.val / 4)
    (h : k.val % 4 = 1) : D.faceArc ends x e k = D.kap ends (x (i + 1)) (e i) := by
  have : i = ⟨k.val / 4, by omega⟩ := Fin.ext hi
  rw [this]; simp [faceArc, h]

theorem faceArc_m2 (x : Fin 4 → α) (e : Fin 4 → β) (k : Fin 16) (i : Fin 4) (hi : i.val = k.val / 4)
    (h : k.val % 4 = 2) : D.faceArc ends x e k = D.piece ends (x (i + 1)) (e i) (e (i + 1)) := by
  have : i = ⟨k.val / 4, by omega⟩ := Fin.ext hi
  rw [this]; simp [faceArc, h]

theorem faceArc_m3 (x : Fin 4 → α) (e : Fin 4 → β) (k : Fin 16) (i : Fin 4) (hi : i.val = k.val / 4)
    (h : k.val % 4 = 3) : D.faceArc ends x e k = (D.kap ends (x (i + 1)) (e (i + 1))).reverse := by
  have : i = ⟨k.val / 4, by omega⟩ := Fin.ext hi
  rw [this]; simp [faceArc, h]

theorem succ_ne_fin4 (i : Fin 4) : i ≠ i + 1 := (fin_add_one_ne (by norm_num) i).symm

private theorem fin16_succ (k : Fin 16) (r : ℕ) (hr : k.val % 4 = r) (hr3 : r < 3) :
    (k + 1).val % 4 = r + 1 ∧ (k + 1).val / 4 = k.val / 4 := by
  have hk := k.isLt
  have : k.val ≠ 15 := by omega
  rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def]; simp; omega)]
  omega

private theorem fin16_succ3 (k : Fin 16) (hr : k.val % 4 = 3) :
    (k + 1).val % 4 = 0 ∧ (⟨(k + 1).val / 4, by omega⟩ : Fin 4) = ⟨k.val / 4, by omega⟩ + 1 := by
  have hk := k.isLt
  have e1 : (k + 1).val = (k.val + 1) % 16 := by rw [Fin.val_add]; rfl
  constructor
  · rw [e1]; omega
  · ext
    simp only [Fin.val_add, e1]
    change (k.val + 1) % 16 / 4 = (k.val / 4 + 1 % 4) % 4
    omega

theorem faceWall_ok {x : Fin 4 → α} {e : Fin 4 → β}
    (hok : ∀ i, D.ok (.conn (ends (e i)).1 (e i)) ∧ D.ok (.conn (ends (e i)).2 (e i)))
    (hov : ∀ i, D.ok (.vert (x i))) (J : ∀ i, Joins ends (x i) (x (i + 1)) (e i)) (k : Fin 16) :
    D.ok (faceWall x e k) := by
  have conn : ∀ i j, (x j = (ends (e i)).1 ∨ x j = (ends (e i)).2) → D.ok (.conn (x j) (e i)) := by
    intro i j h; rcases h with h | h <;> rw [h]; exacts [(hok i).1, (hok i).2]
  set i : Fin 4 := ⟨k.val / 4, by omega⟩
  have J0 := joins_inc ends (J i)
  have J1 := joins_inc ends (J (i + 1))
  unfold faceWall
  split_ifs
  · exact (D.okc _ _ (hok i).1).2
  · exact conn i (i + 1) J0.2.2
  · exact hov _
  · exact conn (i + 1) (i + 1) J1.2.1

section FaceProof

variable {x : Fin 4 → α} {e : Fin 4 → β} (hx : Function.Injective x) (he : Function.Injective e)
  (J : ∀ i, Joins ends (x i) (x (i + 1)) (e i))
variable (hok : ∀ i, D.ok (.conn (ends (e i)).1 (e i)) ∧ D.ok (.conn (ends (e i)).2 (e i)))
  (hov : ∀ i, D.ok (.vert (x i)))
include hx he in
private theorem faceWall_sep (k l : Fin 16) (h1 : l ≠ k) (h2 : l ≠ k + 1) (h3 : k ≠ l + 1) :
    faceWall x e k ≠ faceWall x e l ∧ ¬ (faceWall x e k).Adj (faceWall x e l) := by
  fin_cases k <;> fin_cases l <;> simp_all [faceWall, MWall.Adj, hx.eq_iff, he.eq_iff]

include he J hok hov

theorem faceArc_sub (k : Fin 16) : ∀ c ∈ D.faceArc ends x e k, c ∈ D.wall (faceWall x e k) := by
  intro c hc
  set i : Fin 4 := ⟨k.val / 4, by omega⟩ with hi
  have J0 := joins_inc ends (J i)
  have J1 := joins_inc ends (J (i + 1))
  unfold faceArc at hc
  unfold faceWall
  simp only [← hi] at hc ⊢
  split_ifs at hc ⊢
  · exact (D.dgam_props ends (J i) (hok i)).2.2.2.2.2.2.2 c hc
  · exact (D.kap_props ends _ _ J0.1 J0.2.2 (hok i).1 (hok i).2).choose_spec.2.2.2.2.2.2.2.2 c hc
  · exact (D.piece_props ends (he.ne (succ_ne_fin4 i)) J0.1 (hok i) (hok (i + 1))
      (hov (i + 1)) J0.2.2 J1.1 J1.2.1).2.2.2.2.2 c hc
  · exact (D.kap_props ends _ _ J1.1 J1.2.1 (hok (i + 1)).1
      (hok (i + 1)).2).choose_spec.2.2.2.2.2.2.2.2 c (List.mem_reverse.mp hc)

private theorem faceArc_basic (k : Fin 16) : 2 ≤ (D.faceArc ends x e k).length ∧
    (D.faceArc ends x e k).Nodup ∧ (D.faceArc ends x e k).IsChain GridAdj := by
  set i : Fin 4 := ⟨k.val / 4, by omega⟩ with hi
  have J0 := joins_inc ends (J i)
  have J1 := joins_inc ends (J (i + 1))
  unfold faceArc
  simp only [← hi]
  split_ifs
  · obtain ⟨-, -, -, -, h5, h6, h7, -⟩ := D.dgam_props ends (J i) (hok i); exact ⟨h5, h6, h7⟩
  · obtain ⟨_, -, -, -, -, -, h5, h6, h7, -⟩ :=
      D.kap_props ends _ _ J0.1 J0.2.2 (hok i).1 (hok i).2; exact ⟨h5, h6, h7⟩
  · obtain ⟨-, -, h5, h6, h7, -⟩ := D.piece_props ends (he.ne (succ_ne_fin4 i)) J0.1 (hok i)
      (hok (i + 1)) (hov (i + 1)) J0.2.2 J1.1 J1.2.1
    exact ⟨h5, h6, h7⟩
  · obtain ⟨_, -, -, -, -, -, h5, h6, h7, -⟩ :=
      D.kap_props ends _ _ J1.1 J1.2.1 (hok (i + 1)).1 (hok (i + 1)).2
    refine ⟨by simpa using h5, List.nodup_reverse.mpr h6, List.isChain_reverse.mpr (h7.imp
      fun a b hab => (by simp only [GridAdj] at hab ⊢; omega : GridAdj b a))⟩

private theorem faceArc_link (k : Fin 16) :
    (D.faceArc ends x e (k + 1)).head? = (D.faceArc ends x e k).getLast? ∧
    ∀ c, c ∈ D.faceArc ends x e k → c ∈ D.faceArc ends x e (k + 1) →
      (D.faceArc ends x e k).getLast? = some c := by
  set i : Fin 4 := ⟨k.val / 4, by omega⟩ with hi
  have J0 := joins_inc ends (J i)
  have J1 := joins_inc ends (J (i + 1))
  obtain ⟨d1, d2, -, d4, -, -, -, d8⟩ := D.dgam_props ends (J i) (hok i)
  obtain ⟨cv, k1, k2, k3, k4, k5, -, -, -, k9⟩ :=
    D.kap_props ends _ _ J0.1 J0.2.2 (hok i).1 (hok i).2
  obtain ⟨cv', k1', k2', k3', k4', k5', -, -, -, k9'⟩ :=
    D.kap_props ends _ _ J1.1 J1.2.1 (hok (i + 1)).1 (hok (i + 1)).2
  obtain ⟨p1, p2, -, -, -, p6⟩ := D.piece_props ends (he.ne (succ_ne_fin4 i)) J0.1 (hok i)
    (hok (i + 1)) (hov (i + 1)) J0.2.2 J1.1 J1.2.1
  obtain ⟨m1, -, -⟩ := D.kend_mem ends J0.1 (hok i) J0.2.2
  obtain ⟨m1', -, -⟩ := D.kend_mem ends J1.1 (hok (i + 1)) J1.2.1
  rw [k2, Option.some.injEq] at m1
  rw [k2', Option.some.injEq] at m1'
  have hr : k.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases (show k.val % 4 = 0 ∨ k.val % 4 = 1 ∨ k.val % 4 = 2 ∨ k.val % 4 = 3 by omega)
    with h | h | h | h
  · obtain ⟨s1, s2⟩ := fin16_succ k 0 h (by norm_num)
    rw [D.faceArc_m0 ends x e k i rfl h, D.faceArc_m1 ends x e (k + 1) i (by simp [hi, s2]) s1]
    refine ⟨by rw [k1, d2], fun c hc1 hc2 => ?_⟩
    rw [d4 c hc1 (k9 c hc2), d2]
  · obtain ⟨s1, s2⟩ := fin16_succ k 1 h (by norm_num)
    rw [D.faceArc_m1 ends x e k i rfl h, D.faceArc_m2 ends x e (k + 1) i (by simp [hi, s2]) s1]
    refine ⟨by rw [p1, k2, m1], fun c hc1 hc2 => ?_⟩
    rw [k2, k5 c hc1 (p6 c hc2)]
  · obtain ⟨s1, s2⟩ := fin16_succ k 2 h (by norm_num)
    rw [D.faceArc_m2 ends x e k i rfl h, D.faceArc_m3 ends x e (k + 1) i (by simp [hi, s2]) s1]
    refine ⟨by rw [List.head?_reverse, k2', p2, m1'], fun c hc1 hc2 => ?_⟩
    rw [p2, k5' c (List.mem_reverse.mp hc2) (p6 c hc1), m1']
  · obtain ⟨s1, s2⟩ := fin16_succ3 k h
    obtain ⟨d1', -, d3', -, -, -, -, d8'⟩ := D.dgam_props ends (J (i + 1)) (hok (i + 1))
    have hv : (i + 1).val = (k + 1).val / 4 := by
      have := congrArg Fin.val s2
      simp only at this
      rw [← this]
    rw [D.faceArc_m3 ends x e k i rfl h, D.faceArc_m0 ends x e (k + 1) (i + 1) hv s1]
    refine ⟨by rw [List.getLast?_reverse, k1', d1'], fun c hc1 hc2 => ?_⟩
    rw [List.getLast?_reverse, k1']
    have hcg : c ∈ D.gam ends (e (i + 1)) := by
      unfold dgam at hc2; split_ifs at hc2
      · exact hc2
      · exact List.mem_reverse.mp hc2
    rw [k4' c (List.mem_reverse.mp hc1) hcg]

include hx in
/- **The sixteen arcs around a quadrilateral face form a cyclic chain.** -/
theorem face_arcCycle : ArcCycle (D.faceArc ends x e) where
  two k := (D.faceArc_basic ends he J hok hov k).1
  nodup k := (D.faceArc_basic ends he J hok hov k).2.1
  chain k := (D.faceArc_basic ends he J hok hov k).2.2
  link k := (D.faceArc_link ends he J hok hov k).1
  consec k c h1 h2 := (D.faceArc_link ends he J hok hov k).2 c h1 h2
  disj k l h1 h2 h3 c hc hc' := by
    obtain ⟨w1, w2⟩ := faceWall_sep hx he k l h1 h2 h3
    exact D.disj _ _ (D.faceWall_ok ends hok hov J k) (D.faceWall_ok ends hok hov J l) w1 w2 c
      (D.faceArc_sub ends he J hok hov k c hc) (D.faceArc_sub ends he J hok hov l c hc')

include hx in
/- **The loop of a quadrilateral face is simple.** -/
theorem face_simpleLoop : SimpleLoop (arcLoop (D.faceArc ends x e)) :=
  simpleLoop_arcLoop (by norm_num) (D.face_arcCycle ends hx he J hok hov)

end FaceProof

end MeshDrawing

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
