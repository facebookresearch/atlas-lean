/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Stair
import Mathlib.Tactic.FinCases

/-!
# Soundness of a pin

A pin is the mesh of a grid of `(k + 5) × (2 k + 10)` cells with two staircases, each with a host
and its partner. If `k ≥ 1`, then in any drawing of a pin with the properties in `PinData`, each
host has a straight tip holding every point where it meets a path that avoids all walls of the pin
and also meets the other host.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

/- A cell of the grid with the door into cell `r + 1` as a side is cell `r` or cell `r + 1`. -/
private theorem door_cell_of (k oy : ℕ) (b : Bool) (r : ℕ) {c : ℕ × ℕ} {i : Fin 4}
    (h : cCe c i = door k oy b (r + 1)) : c = cell k oy b (r + 1) ∨ c = cell k oy b r := by
  unfold door at h
  rcases step_succ_cell k oy b r with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1, h2] at h
    obtain ⟨x, y⟩ := c
    fin_cases i <;> simp [cCe, Prod.ext_iff] at h
    · right; simp [Prod.ext_iff]; omega
    · left; rw [h2]; simp [Prod.ext_iff]; omega
  · rw [ite_eq_right (by rw [h1]; simp), h2] at h
    obtain ⟨x, y⟩ := c
    fin_cases i <;> simp [cCe, Prod.ext_iff] at h
    · left; rw [h2]; simp [Prod.ext_iff]; omega
    · right; simp [Prod.ext_iff]; omega

namespace MeshDrawing

variable {k : ℕ} {D : MeshDrawing (ℕ × ℕ) ((ℕ × ℕ) × Bool)} (hD : D.ok = gOk (k + 5) (2 * k + 10))

private theorem cell_valid {oy : ℕ} (hoy : oy ≤ k + 5) (b : Bool) {r : ℕ} (hr : r ≤ 2 * k + 4) :
    (cell k oy b r).1 < k + 5 ∧ (cell k oy b r).2 < 2 * k + 10 := by
  have := cell_bound k oy b hr; omega

/- The cell `r` of a chain, as a cell of the grid. -/
private def cellC (oy : ℕ) (b : Bool) (r : ℕ) : Cell (k + 5) (2 * k + 10) :=
  if h : (cell k oy b r).1 < k + 5 ∧ (cell k oy b r).2 < 2 * k + 10 then ⟨cell k oy b r, h⟩
  else ⟨(0, 0), by omega, by omega⟩

private theorem cellC_val {oy : ℕ} (hoy : oy ≤ k + 5) (b : Bool) {r : ℕ} (hr : r ≤ 2 * k + 4) :
    (cellC (k := k) oy b r).1 = cell k oy b r := by
  unfold cellC; rw [dite_eq_left (cell_valid hoy b hr)]

/- The chain of a staircase as a chain of faces of the grid drawing. -/
private def stairNoodle {oy : ℕ} (hoy : oy ≤ k + 5) (b : Bool) (m : ℕ) (hm : m ≤ 2 * k + 4) :
    (gridSys D hD).Noodle where
  m := m
  F := cellC oy b
  E := door k oy b
  fl r hr := by
    rcases door_prev k oy b r with h | h
    · exact ⟨1, by simp only [gridSys]; rw [cellC_val hoy b (by omega)]; exact h.symm⟩
    · exact ⟨2, by simp only [gridSys]; rw [cellC_val hoy b (by omega)]; exact h.symm⟩
  fr r h1 hr := by
    rcases door_self k oy b r with h | h
    · exact ⟨3, by simp only [gridSys]; rw [cellC_val hoy b (by omega)]; exact h.symm⟩
    · exact ⟨0, by simp only [gridSys]; rw [cellC_val hoy b (by omega)]; exact h.symm⟩
  only r s h1 h2 hs hE := by
    obtain ⟨i, hi⟩ := hE
    simp only [gridSys] at hi
    rw [cellC_val hoy b (by omega)] at hi
    exact door_side k oy b hi
  finj r s hr hs h := by
    have := congrArg Subtype.val h
    rw [cellC_val hoy b (by omega), cellC_val hoy b (by omega)] at this
    exact cell_inj k oy b this
  einj r s _ _ _ _ h := door_inj k oy b h

private theorem cellC_ext {oy oy' : ℕ} (hoy : oy ≤ k + 5) (hoy' : oy' ≤ k + 5) {b b' : Bool}
    {r r' : ℕ}
    (hr : r ≤ 2 * k + 4) (hr' : r' ≤ 2 * k + 4) (h : cell k oy b r = cell k oy' b' r') :
    cellC (k := k) oy b r = cellC oy' b' r' :=
  Subtype.ext (by rw [cellC_val hoy b hr, cellC_val hoy' b' hr', h])

private theorem room_orient {oy : ℕ} (hoy : oy ≤ k + 5) {t : ℕ} (ht : t ≤ k) :
    FaceSys.RoomOrient (stairNoodle hD hoy true (2 * k + 4) le_rfl)
      (stairNoodle hD hoy false (2 * k + 3) (by omega)) t := by
  have hv : (cellC (k := k) oy true (2 * t + 2)).1 = (t + 2, t + 2 + oy) := by
    rw [cellC_val hoy true (by omega), cell_room k oy true ht]
  refine ⟨cellC_ext hoy hoy (by omega) (by omega)
    (by rw [cell_room k oy false ht, cell_room k oy true ht]), ?_⟩
  simp only [stairNoodle, gridSys]
  rw [hv]
  cases hd : dirU k t
  · obtain ⟨u1, u2⟩ := room_doors' k oy true ht (by simp [hd])
    obtain ⟨v1, v2⟩ := room_doors k oy false ht (by simp [hd])
    exact ⟨0, 2, 3, 1, u1, u2, v1, v2, .inr ⟨.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩⟩
  · obtain ⟨u1, u2⟩ := room_doors k oy true ht (by simp [hd])
    obtain ⟨v1, v2⟩ := room_doors' k oy false ht (by simp [hd])
    exact ⟨3, 1, 0, 2, u1, u2, v1, v2, .inl ⟨.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩⟩

include hD in
private theorem hends_grid {e : (ℕ × ℕ) × Bool} :
    ∀ z, D.ok (.conn z e) → z = (gEnds e).1 ∨ z = (gEnds e).2 := by
  intro z h; rw [hD] at h; exact h.2

/- A face with the door into cell `r + 1` as a side is cell `r` or cell `r + 1`. -/
private theorem door_faces {oy : ℕ} (hoy : oy ≤ k + 5) (b : Bool) {r : ℕ} (hr : r + 1 ≤ 2 * k + 4)
    (F'' : Cell (k + 5) (2 * k + 10)) (hE : (gridSys D hD).IsEdge F'' (door k oy b (r + 1))) :
    F'' = cellC oy b r ∨ F'' = cellC oy b (r + 1) := by
  obtain ⟨i, hi⟩ := hE
  simp only [gridSys] at hi
  rcases door_cell_of k oy b r hi with h | h
  · right; exact Subtype.ext (by rw [cellC_val hoy b hr]; exact h)
  · left; exact Subtype.ext (by rw [cellC_val hoy b (by omega)]; exact h)

/- The row offset of staircase `s`. -/
def oyOf (k : ℕ) (s : Bool) : ℕ := if s then k + 5 else 0

theorem oyOf_le (k : ℕ) (s : Bool) : oyOf k s ≤ k + 5 := by unfold oyOf; split_ifs <;> omega

/- A drawing of the walls of a pin, of its two hosts `u` and of its two partners `v`, with what
`pin_sound` needs. The hosts and partners are grid paths with at most `k` bends that meet no wall
but their doors and touch the first and the last of them, and a partner avoids the doors of its
host. All points have positive coordinates, no point of a wall has two odd coordinates, and disjoint
walls are apart. Meetings between hosts and partners are not part of the data. -/
structure PinData (k : ℕ) (D : MeshDrawing (ℕ × ℕ) ((ℕ × ℕ) × Bool)) where
  hD : D.ok = gOk (k + 5) (2 * k + 10)
  par : ∀ w, D.ok w → ∀ c ∈ D.wall w, ¬ OddOdd c
  apart : FaceSys.Apart D
  wc : ∀ w, D.ok w → ∀ c ∈ D.wall w, 1 ≤ c.1 ∧ 1 ≤ c.2
  u : Bool → List (ℕ × ℕ)
  v : Bool → List (ℕ × ℕ)
  gu : ∀ s, IsGridPath (u s)
  gv : ∀ s, IsGridPath (v s)
  bu : ∀ s, bends (u s) ≤ k
  bv : ∀ s, bends (v s) ≤ k
  wu : ∀ s, ∀ c ∈ u s, ∀ w, D.ok w → c ∈ D.wall w →
    ∃ r, 1 ≤ r ∧ r ≤ 2 * k + 5 ∧ w = .edge (door k (oyOf k s) true r)
  wv : ∀ s, ∀ c ∈ v s, ∀ w, D.ok w → c ∈ D.wall w →
    ∃ r, 1 ≤ r ∧ r ≤ 2 * k + 4 ∧ w = .edge (door k (oyOf k s) false r)
  cu : ∀ s, ∀ c ∈ u s, 1 ≤ c.1 ∧ 1 ≤ c.2
  cv : ∀ s, ∀ c ∈ v s, 1 ≤ c.1 ∧ 1 ≤ c.2
  tu1 : ∀ s, ∃ c ∈ u s, c ∈ D.wall (.edge (door k (oyOf k s) true 1))
  tu2 : ∀ s, ∃ c ∈ u s, c ∈ D.wall (.edge (door k (oyOf k s) true (2 * k + 5)))
  tv1 : ∀ s, ∃ c ∈ v s, c ∈ D.wall (.edge (door k (oyOf k s) false 1))
  tv2 : ∀ s, ∃ c ∈ v s, c ∈ D.wall (.edge (door k (oyOf k s) false (2 * k + 4)))
  av : ∀ s, ∀ c ∈ v s, ∀ r, 1 ≤ r → r ≤ 2 * k + 5 → c ∉ D.wall (.edge (door k (oyOf k s) true r))

private theorem exit_only (hD : D.ok = gOk (k + 5) (2 * k + 10)) {oy : ℕ} (hoy : oy ≤ k + 5)
    (F'' : Cell (k + 5) (2 * k + 10))
    (hE : (gridSys D hD).IsEdge F'' (door k oy true (2 * k + 5))) :
    F'' = cellC oy true (2 * k + 4) := by
  obtain ⟨i, hi⟩ := hE
  simp only [gridSys] at hi
  rcases door_cell_of k oy true (2 * k + 4) hi with h | h
  · exfalso; rw [cell_last3] at h; have := F''.2.1; rw [h] at this; simp at this
  · exact Subtype.ext (by rw [cellC_val hoy true le_rfl]; exact h)

private theorem last_door_v (k oy : ℕ) :
    door k oy false (2 * k + 4) = cCe (cell k oy false (2 * k + 4)) 0 := by
  have r1 : roomOf k (2 * k + 4) = k := by simp [roomOf]
  have hs : step k false (2 * k + 4) = (0, 1) := by simp [step, r1, dirU_k]
  unfold door; rw [ite_eq_right (by rw [hs]; simp)]; simp [cCe]

/- The chains of the two hosts of a pin have no cell in common. -/
private theorem stairs_disj {s : Bool} {r r' : ℕ} (hr : r ≤ 2 * k + 4) (hr' : r' ≤ 2 * k + 4) :
    cellC (k := k) (oyOf k s) true r ≠ cellC (oyOf k (!s)) true r' := by
  intro h
  have := congrArg Subtype.val h
  rw [cellC_val (oyOf_le k s) true hr, cellC_val (oyOf_le k (!s)) true hr'] at this
  have b1 := cell_bound k (oyOf k s) true hr
  have b2 := cell_bound k (oyOf k (!s)) true hr'
  rw [this] at b1
  cases s <;> simp [oyOf] at b1 b2 <;> omega

/- **The tips of a pin.** Let `k ≥ 1`. In a drawing of a pin as in `PinData`, each host has a
straight piece holding every point where it meets a path that avoids all walls and also meets the
other host. -/
theorem pin_sound (hk : 1 ≤ k) (P : PinData k D) (s : Bool) :
    ∃ T : List (ℕ × ℕ), T <:+: P.u s ∧ T ≠ [] ∧ bends T = 0 ∧
      ∀ w : List (ℕ × ℕ), w.IsChain GridAdj → (∀ c ∈ w, ∀ wl, D.ok wl → c ∉ D.wall wl) →
        ∀ p ∈ w, p ∈ P.u s → (∃ q ∈ w, q ∈ P.u (!s)) → p ∈ T := by
  have hD := P.hD
  have hG := grid_good hD (by omega) (by omega) P.par
  set Nu := stairNoodle hD (oyOf_le k s) true (2 * k + 4) le_rfl
  set Nv := stairNoodle hD (oyOf_le k s) false (2 * k + 3) (by omega)
  set Nu' := stairNoodle hD (oyOf_le k (!s)) true (2 * k + 4) le_rfl
  have hostU : Nu.Host (P.u s) := ⟨(P.gu s).2.2, P.wu s, P.cu s⟩
  have hostV : Nv.Host (P.v s) := ⟨(P.gv s).2.2, P.wv s, P.cv s⟩
  have hostU' : Nu'.Host (P.u (!s)) := ⟨(P.gu (!s)).2.2, P.wu (!s), P.cu (!s)⟩
  have hends : ∀ (e : (ℕ × ℕ) × Bool) z, D.ok (.conn z e) → z = (gEnds e).1 ∨ z = (gEnds e).2 :=
    fun e => hends_grid hD (e := e)
  -- touching the first doors
  have first : ∀ (N : (gridSys D hD).Noodle) (oy : ℕ) (hoy : oy ≤ k + 5) (b : Bool)
    (u : List (ℕ × ℕ)),
      N.Host u → (∀ r, N.F r = cellC oy b r) → (∀ r, N.E r = door k oy b r) → 1 ≤ N.m →
      (∃ c ∈ u, c ∈ D.wall (.edge (door k oy b 1))) →
      ∃ t, ∃ _ : t < u.length, level (FaceSys.Noodle.pos N u t) ≤ 1 := by
    intro N oy hoy b u hu hF hE hm ⟨c, hc, hcw⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
    refine ⟨t, ht, FaceSys.Noodle.touch_first hG hu ht hm (by rw [hE]; exact hcw) (fun F'' h => ?_)
      (fun z hz => by rw [hE] at hz ⊢; exact hends _ z hz) (fun c hc => P.wc _ (by
        rw [hD]; have := (N.door_ok 1 le_rfl (by omega)); rw [hD] at this; exact this) c hc)⟩
    rw [hE] at h
    rw [hF, hF]
    exact door_faces hD hoy b (r := 0) (by omega) F'' h
  obtain ⟨i0, hi0, l0⟩ := first Nu _ (oyOf_le k s) true _ hostU (fun _ => rfl) (fun _ => rfl)
    (by simp [Nu, stairNoodle]) (P.tu1 s)
  obtain ⟨j0, hj0, m0⟩ := first Nv _ (oyOf_le k s) false _ hostV (fun _ => rfl) (fun _ => rfl)
    (by simp [Nv, stairNoodle]) (P.tv1 s)
  obtain ⟨i0', hi0', l0'⟩ := first Nu' _ (oyOf_le k (!s)) true _ hostU' (fun _ => rfl)
    (fun _ => rfl) (by simp [Nu', stairNoodle]) (P.tu1 (!s))
  -- touching the last doors
  obtain ⟨i1, hi1, l1⟩ : ∃ t, ∃ _ : t < (P.u s).length,
      2 * k + 3 ≤ level (FaceSys.Noodle.pos Nu (P.u s) t) := by
    obtain ⟨c, hc, hcw⟩ := P.tu2 s
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
    have := FaceSys.Noodle.touch_exit hG hostU ht (by exact hcw)
      (fun F'' h => exit_only hD (oyOf_le k s) F'' h) (fun z hz => hends _ z hz)
    exact ⟨t, ht, le_trans (show 2 * k + 3 ≤ 2 * k + 4 by omega) this⟩
  obtain ⟨j1, hj1, m1⟩ : ∃ t, ∃ _ : t < (P.v s).length,
      2 * k + 3 ≤ level (FaceSys.Noodle.pos Nv (P.v s) t) := by
    obtain ⟨c, hc, hcw⟩ := P.tv2 s
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
    have := FaceSys.Noodle.touch_last hG hostV ht (by exact hcw)
      (G := cellC (oyOf k s) false (2 * k + 4)) (jG := 0)
      (by simp only [gridSys, Nv, stairNoodle]; rw [cellC_val (oyOf_le k s) false le_rfl]
          exact (last_door_v k _).symm)
      (fun r hr h => by
        have := congrArg Subtype.val h
        simp only [Nv, stairNoodle] at hr this
        rw [cellC_val (oyOf_le k s) false le_rfl, cellC_val (oyOf_le k s) false (by omega)] at this
        have := cell_inj k _ false this; omega)
      (fun F'' h => by
        have := door_faces hD (oyOf_le k s) false (r := 2 * k + 3) le_rfl F'' h
        simpa [Nv, stairNoodle] using this)
      (fun z hz => hends _ z hz) (fun c hc => P.wc _ (by
        rw [hD]; have := (Nv.door_ok (Nv.m + 1) (by omega) le_rfl); rw [hD] at this; exact this) c
          hc)
    exact ⟨t, ht, le_trans (show 2 * k + 3 ≤ 2 * k + 3 by omega) this⟩
  -- the tip
  obtain ⟨T, hT, hTne, hTb, hTm⟩ := FaceSys.pin hG P.apart hk (by simp [Nu, stairNoodle])
    (by simp [Nv, stairNoodle]) (fun t ht => room_orient hD (oyOf_le k s) ht) hostU hostV
    (P.gu s) (P.gv s) (P.bu s) (P.bv s) (fun c hc r h1 h2 => P.av s c hc r h1 h2) hi0 hi1 l0 l1
    hj0 hj1 m0 m1
  refine ⟨T, hT, hTne, hTb, fun w hw hwall p hpw hpu ⟨q, hqw, hqu⟩ => ?_⟩
  have hwoff : ∀ c ∈ w, ∀ F, c ∉ (gridSys D hD).loop F := fun c hc F hl => by
    obtain ⟨kk, hk'⟩ := (gridSys D hD).mem_loop.mp hl
    exact hwall c hc _ ((gridSys D hD).wall_ok F kk) ((gridSys D hD).arc_sub F kk c hk')
  obtain ⟨t1, ht1, rfl⟩ := List.mem_iff_getElem.mp hpu
  obtain ⟨t2, ht2, rfl⟩ := List.mem_iff_getElem.mp hqu
  have top2 := FaceSys.Noodle.top_out hG hostU' (by simp [Nu', stairNoodle])
    (fun F'' h => exit_only hD (oyOf_le k (!s)) F'' h) hi0' l0'
  have hpos := FaceSys.Noodle.seal_top hG (N1 := Nu) (N2 := Nu')
    (fun r hr s' hs' => stairs_disj (s := s) hr hs') top2 hw hwoff ht1 ht2 hpw hqw
  exact hTm t1 ht1 (by rw [hpos]; simp [level, Nu, stairNoodle])

end MeshDrawing

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
