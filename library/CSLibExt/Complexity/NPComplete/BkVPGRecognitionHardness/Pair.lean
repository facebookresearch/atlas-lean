/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.NoodleWalk
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.FaceHex

/-!
# Meetings of two hosts in their rooms

In a good system of faces, two hosts crossing a common face between opposite sides, one between one
pair of sides and the other between the other pair, meet inside the face. Along ascents through
common rooms, this gives one meeting per room crossing.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition StatMech.Lattice

/- The inner points of a list between positions `s` and `e`. -/
private def inner' (u : List (ℕ × ℕ)) (s e : ℕ) : List (ℕ × ℕ) := (u.drop (s + 1)).take (e - s - 1)

private theorem inner'_spec {u : List (ℕ × ℕ)} {s e : ℕ} (hse : s + 1 < e) (he : e < u.length) :
    u[s] :: inner' u s e ++ [u[e]] = sub u s e ∧ inner' u s e ≠ [] ∧
    ∀ c ∈ inner' u s e, ∃ i, ∃ hi : i < u.length, s < i ∧ i < e ∧ u[i] = c := by
  refine ⟨?_, ?_, ?_⟩
  · apply List.ext_getElem
    · simp [inner', sub]; omega
    · intro n h1 h2
      simp only [inner', sub, List.length_cons, List.length_append, List.length_take,
        List.length_drop] at h1 h2
      by_cases hn : n < e - s
      · rw [List.getElem_append_left (by simp [inner']; omega)]
        rcases n with _ | n
        · simp [sub]
        · simp only [List.getElem_cons_succ, inner', sub, List.getElem_take, List.getElem_drop]
          congr 1; omega
      · rw [List.getElem_append_right (by simp [inner']; omega)]
        simp only [inner', sub, List.getElem_take, List.getElem_drop, List.length_take,
          List.length_drop, List.length_cons, List.getElem_singleton]
        congr 1; omega
  · intro h
    have := congrArg List.length h
    simp [inner'] at this; omega
  · intro c hc
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hc
    simp only [inner', List.length_take, List.length_drop] at hn
    exact ⟨s + 1 + n, by omega, by omega, by omega, by simp [inner']⟩

private theorem chain_sub_inner {u : List (ℕ × ℕ)} (hu : u.IsChain GridAdj) {s e : ℕ}
    (hse : s + 1 < e)
    (he : e < u.length) : (u[s] :: inner' u s e ++ [u[e]]).IsChain GridAdj := by
  rw [(inner'_spec hse he).1]
  exact hu.infix (sub_infix u s e)

private theorem chain_sub_inner_rev {u : List (ℕ × ℕ)} (hu : u.IsChain GridAdj) {s e : ℕ}
    (hse : s + 1 < e)
    (he : e < u.length) : (u[e] :: (inner' u s e).reverse ++ [u[s]]).IsChain GridAdj := by
  have h := chain_sub_inner hu hse he
  have : u[e] :: (inner' u s e).reverse ++ [u[s]] = (u[s] :: inner' u s e ++ [u[e]]).reverse := by
    simp
  rw [this]
  exact List.isChain_reverse.mpr (h.imp fun a b hab => by simp only [GridAdj] at hab ⊢; omega)

namespace MeshDrawing

namespace FaceSys

variable {α β : Type} {D : MeshDrawing α β} {ends : β → α × α}
  {ι : Type} (S : FaceSys D ends ι)

private theorem clean_conn {c : ℕ × ℕ} (hc : Clean (D := D) c) {z : α} {f : β}
    (h : D.ok (.conn z f)) :
    c ∉ D.wall (.conn z f) := fun hw => by
  obtain ⟨f', hf'⟩ := hc _ h hw
  cases hf'

/- **Two crossings of a room meet.** In a good system, a crossing of a face between two opposite
sides and a crossing between the other two sides, both with their ends on no vertex wall or
connector and with their inner points on the side of the face, share an inner point. -/
private theorem room_meet (hG : S.Good) (R : ι) {u v : List (ℕ × ℕ)} (hu : u.IsChain GridAdj)
    (hv : v.IsChain GridAdj) {s e s' e' : ℕ} (hse : s + 1 < e) (he : e < u.length)
    (hse' : s' + 1 < e') (he' : e' < v.length) {a b a' b' : Fin 4}
    (hus : u[s] ∈ D.gam ends (S.ce R a)) (hue : u[e] ∈ D.gam ends (S.ce R b))
    (hvs : v[s'] ∈ D.gam ends (S.ce R a')) (hve : v[e'] ∈ D.gam ends (S.ce R b'))
    (cus : Clean (D := D) u[s]) (cue : Clean (D := D) u[e]) (cvs : Clean (D := D) v[s'])
    (cve : Clean (D := D) v[e'])
    (hor : ((a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1) ∧ (a' = 0 ∧ b' = 2 ∨ a' = 2 ∧ b' = 0)) ∨
      ((a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) ∧ (a' = 1 ∧ b' = 3 ∨ a' = 3 ∧ b' = 1)))
    (inu : ∀ i (hi : i < u.length), s < i → i < e → S.PtIn R u[i])
    (inv : ∀ j (hj : j < v.length), s' < j → j < e' → S.PtIn R v[j]) :
    ∃ i j, ∃ (hi : i < u.length) (hj : j < v.length), s < i ∧ i < e ∧ s' < j ∧ j < e' ∧
      u[i] = v[j] := by
  obtain ⟨ω, r, -, -, hside, -⟩ := S.omega_val hG R
  set fl : Bool := decide (ω ≠ 0)
  obtain ⟨-, hNu, memu⟩ := inner'_spec hse he
  obtain ⟨-, hNv, memv⟩ := inner'_spec hse' he'
  have inN : ∀ (w : List (ℕ × ℕ)) (s e : ℕ) (hw : ∀ i (hi : i < w.length),
    s < i → i < e → S.PtIn R w[i])
      (hm : ∀ c ∈ inner' w s e, ∃ i, ∃ hi : i < w.length, s < i ∧ i < e ∧ w[i] = c),
      ∀ c ∈ inner' w s e, c ∉ arcLoop (D.faceArc ends (S.cx R) (S.ce R)) ∧
        (wind (csteps (arcLoop (D.faceArc ends (S.cx R) (S.ce R)))) ((c.1 : ℤ), (c.2 : ℤ)) ≠ 0 ↔
          fl = true) := by
    intro w s e hw hm c hc
    obtain ⟨i, hi, h1, h2, rfl⟩ := hm c hc
    obtain ⟨hoff, hin⟩ := hw i hi h1 h2
    refine ⟨hoff, ?_⟩
    have := (hside _).mp hin
    change wind (csteps (S.loop R)) _ ≠ 0 ↔ _
    rw [this]; simp [fl]
  have inNr : ∀ (w : List (ℕ × ℕ)) (s e : ℕ) (hw : ∀ i (hi : i < w.length),
    s < i → i < e → S.PtIn R w[i])
      (hm : ∀ c ∈ inner' w s e, ∃ i, ∃ hi : i < w.length, s < i ∧ i < e ∧ w[i] = c),
      ∀ c ∈ (inner' w s e).reverse, c ∉ arcLoop (D.faceArc ends (S.cx R) (S.ce R)) ∧
        (wind (csteps (arcLoop (D.faceArc ends (S.cx R) (S.ce R)))) ((c.1 : ℤ), (c.2 : ℤ)) ≠ 0 ↔
          fl = true) := fun w s e hw hm c hc => inN w s e hw hm c (List.mem_reverse.mp hc)
  have k1 : D.ok (.conn (S.cx R 2) (S.ce R 1)) := S.okc_of R 1 (S.inc R 1).2.1
  have k3 : D.ok (.conn (S.cx R 0) (S.ce R 3)) := S.okc_of R 3 (S.inc R 3).2.1
  have k0 : D.ok (.conn (S.cx R 1) (S.ce R 0)) := S.okc_of R 0 (S.inc R 0).2.1
  have k2 : D.ok (.conn (S.cx R 3) (S.ce R 2)) := S.okc_of R 2 (S.inc R 2).2.1
  have hex := fun {p p' q q' : ℕ × ℕ} => D.hex_face ends (S.hx R) (S.he R) (S.J R) (S.hok R)
    (S.hov R) fl
    (p := p) (p' := p') (q := q) (q' := q')
  -- a common inner point of the two crossings
  suffices h : ∃ c ∈ inner' u s e, c ∈ inner' v s' e' by
    obtain ⟨c, hc1, hc2⟩ := h
    obtain ⟨i, hi, h1, h2, rfl⟩ := memu c hc1
    obtain ⟨j, hj, h3, h4, h5⟩ := memv _ hc2
    exact ⟨i, j, hi, hj, h1, h2, h3, h4, h5.symm⟩
  rcases hor with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
  · -- `u` crosses between sides 1 and 3, `v` between sides 0 and 2
    rcases hu' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨c, h1, h2⟩ := hex (mem_dgam.mpr hus) (clean_conn cus k1) (mem_dgam.mpr hue)
        (clean_conn cue k3) (mem_dgam.mpr hvs) (clean_conn cvs k0) (mem_dgam.mpr hve)
        (clean_conn cve k2) hNu (chain_sub_inner hu hse he) (inN u s e inu memu) hNv
        (chain_sub_inner hv hse' he') (inN v s' e' inv memv)
      exact ⟨c, h2, h1⟩
    · obtain ⟨c, h1, h2⟩ := hex (mem_dgam.mpr hus) (clean_conn cus k1) (mem_dgam.mpr hue)
        (clean_conn cue k3) (mem_dgam.mpr hve) (clean_conn cve k0) (mem_dgam.mpr hvs)
        (clean_conn cvs k2) hNu (chain_sub_inner hu hse he) (inN u s e inu memu)
        (by simpa using hNv) (chain_sub_inner_rev hv hse' he') (inNr v s' e' inv memv)
      exact ⟨c, h2, List.mem_reverse.mp h1⟩
    · obtain ⟨c, h1, h2⟩ := hex (mem_dgam.mpr hue) (clean_conn cue k1) (mem_dgam.mpr hus)
        (clean_conn cus k3) (mem_dgam.mpr hvs) (clean_conn cvs k0) (mem_dgam.mpr hve)
        (clean_conn cve k2) (by simpa using hNu) (chain_sub_inner_rev hu hse he)
        (inNr u s e inu memu) hNv (chain_sub_inner hv hse' he') (inN v s' e' inv memv)
      exact ⟨c, List.mem_reverse.mp h2, h1⟩
    · obtain ⟨c, h1, h2⟩ := hex (mem_dgam.mpr hue) (clean_conn cue k1) (mem_dgam.mpr hus)
        (clean_conn cus k3) (mem_dgam.mpr hve) (clean_conn cve k0) (mem_dgam.mpr hvs)
        (clean_conn cvs k2) (by simpa using hNu) (chain_sub_inner_rev hu hse he)
        (inNr u s e inu memu) (by simpa using hNv) (chain_sub_inner_rev hv hse' he')
        (inNr v s' e' inv memv)
      exact ⟨c, List.mem_reverse.mp h2, List.mem_reverse.mp h1⟩
  · -- `u` crosses between sides 0 and 2, `v` between sides 1 and 3
    rcases hu' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨c, h1, h2⟩ := hex (mem_dgam.mpr hvs) (clean_conn cvs k1) (mem_dgam.mpr hve)
        (clean_conn cve k3) (mem_dgam.mpr hus) (clean_conn cus k0) (mem_dgam.mpr hue)
        (clean_conn cue k2) hNv (chain_sub_inner hv hse' he') (inN v s' e' inv memv) hNu
        (chain_sub_inner hu hse he) (inN u s e inu memu)
      exact ⟨c, h1, h2⟩
    · obtain ⟨c, h1, h2⟩ := hex (mem_dgam.mpr hve) (clean_conn cve k1) (mem_dgam.mpr hvs)
        (clean_conn cvs k3) (mem_dgam.mpr hus) (clean_conn cus k0) (mem_dgam.mpr hue)
        (clean_conn cue k2) (by simpa using hNv) (chain_sub_inner_rev hv hse' he')
        (inNr v s' e' inv memv) hNu (chain_sub_inner hu hse he) (inN u s e inu memu)
      exact ⟨c, h1, List.mem_reverse.mp h2⟩
    · obtain ⟨c, h1, h2⟩ := hex (mem_dgam.mpr hvs) (clean_conn cvs k1) (mem_dgam.mpr hve)
        (clean_conn cve k3) (mem_dgam.mpr hue) (clean_conn cue k0) (mem_dgam.mpr hus)
        (clean_conn cus k2) hNv (chain_sub_inner hv hse' he') (inN v s' e' inv memv)
        (by simpa using hNu) (chain_sub_inner_rev hu hse he) (inNr u s e inu memu)
      exact ⟨c, List.mem_reverse.mp h1, h2⟩
    · obtain ⟨c, h1, h2⟩ := hex (mem_dgam.mpr hve) (clean_conn cve k1) (mem_dgam.mpr hvs)
        (clean_conn cvs k3) (mem_dgam.mpr hue) (clean_conn cue k0) (mem_dgam.mpr hus)
        (clean_conn cus k2) (by simpa using hNv) (chain_sub_inner_rev hv hse' he')
        (inNr v s' e' inv memv) (by simpa using hNu) (chain_sub_inner_rev hu hse he)
        (inNr u s e inu memu)
      exact ⟨c, List.mem_reverse.mp h1, List.mem_reverse.mp h2⟩

variable {S}

/- Room `t` of two chains: the same face, entered and left by the first chain through two opposite
sides and by the second through the other two. -/
def RoomOrient (Nu Nv : S.Noodle) (t : ℕ) : Prop :=
  Nv.F (2 * t + 2) = Nu.F (2 * t + 2) ∧ ∃ a b a' b' : Fin 4,
    Nu.E (2 * t + 2) = S.ce (Nu.F (2 * t + 2)) a ∧ Nu.E (2 * t + 3) = S.ce (Nu.F (2 * t + 2)) b ∧
    Nv.E (2 * t + 2) = S.ce (Nu.F (2 * t + 2)) a' ∧ Nv.E (2 * t + 3) = S.ce (Nu.F (2 * t + 2)) b' ∧
    (((a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1) ∧ (a' = 0 ∧ b' = 2 ∨ a' = 2 ∧ b' = 0)) ∨
      ((a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) ∧ (a' = 1 ∧ b' = 3 ∨ a' = 3 ∧ b' = 1)))

/- An ascent of a host through the rooms, as given by `walk_ascent`. -/
def Ascent (N : S.Noodle) (u : List (ℕ × ℕ)) (k i0 : ℕ) (a b : ℕ → ℕ) : Prop :=
  (∀ t ≤ k, i0 ≤ a t ∧ a t + 1 < b t ∧ b t < u.length ∧
    Noodle.pos N u (a t) = .inr (2 * t + 2) ∧ Noodle.pos N u (b t) = .inr (2 * t + 3) ∧
    ∀ i, a t < i → i < b t → Noodle.pos N u i = .inl (2 * t + 2)) ∧
  (∀ t < k, b t < a (t + 1))

/- **Meetings in the rooms.** In a good system, let two hosts ascend through `k + 1` common rooms
that they cross in perpendicular directions. Then they meet inside each room crossing. -/
theorem ascent_meet (hG : S.Good) {Nu Nv : S.Noodle} {k : ℕ} (hmu : 2 * k + 3 ≤ Nu.m)
    (hmv : 2 * k + 3 ≤ Nv.m) (room : ∀ t ≤ k, RoomOrient Nu Nv t) {u v : List (ℕ × ℕ)}
    (hu : Nu.Host u) (hv : Nv.Host v) {i0 j0 : ℕ} {a b c d : ℕ → ℕ}
    (au : Ascent Nu u k i0 a b) (av : Ascent Nv v k j0 c d) :
    ∀ t ≤ k, ∃ i j, ∃ (hi : i < u.length) (hj : j < v.length),
      a t < i ∧ i < b t ∧ c t < j ∧ j < d t ∧ u[i] = v[j] := by
  intro t ht
  obtain ⟨hRv, α, β', α', β'', e1, e2, e3, e4, hor⟩ := room t ht
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := au.1 t ht
  obtain ⟨-, g2, g3, g4, g5, g6⟩ := av.1 t ht
  set R := Nu.F (2 * t + 2)
  have gd : ∀ (w : List (ℕ × ℕ)) (i : ℕ) (hi : i < w.length), w.getD i (0, 0) = w[i] :=
    fun w i hi => List.getD_eq_getElem _ _ hi
  have us := (Noodle.pos_inr_spec h4).2.2
  have ue := (Noodle.pos_inr_spec h5).2.2
  have vs := (Noodle.pos_inr_spec g4).2.2
  have ve := (Noodle.pos_inr_spec g5).2.2
  rw [gd u _ (by omega), e1] at us
  rw [gd u _ (by omega), e2] at ue
  rw [gd v _ (by omega), e3] at vs
  rw [gd v _ (by omega), e4] at ve
  exact S.room_meet hG R hu.chain hv.chain h2 h3 g2 g3 us ue vs ve
    (Noodle.host_clean hu (List.getElem_mem _)) (Noodle.host_clean hu (List.getElem_mem _))
    (Noodle.host_clean hv (List.getElem_mem _)) (Noodle.host_clean hv (List.getElem_mem _)) hor
    (fun i hi h1 h1' => by
      have := Noodle.pos_inl_spec (h6 i h1 h1') (by omega)
      rw [gd u i hi] at this; exact this)
    (fun j hj h1 h1' => by
      have := Noodle.pos_inl_spec (g6 j h1 h1') (by omega)
      rw [gd v j hj, hRv] at this; exact this)

end FaceSys

end MeshDrawing

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
