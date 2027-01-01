/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Pair
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Straight

/-!
# The tip of a host

Let `k ≥ 1`, in a good system of faces whose disjoint walls are apart. Let the chains of a host and
of its partner share `k + 1` rooms, crossed in perpendicular directions, let both paths have at most
`k` bends and reach both a level at most `1` and a level at least `2 k + 3`, and let the partner
avoid the doors of the host. Then the two paths meet at least once in every room; so the host has no
bend after its last room and none before its first, and it cannot pass the rooms a second time
inside a straight piece. Hence all its points at levels at least `2 k + 3` lie on one straight
piece, its tip.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition StatMech.Lattice

/- `two_mul_le_bends_of_sausage` with the meeting positions increasing only up to `k`. -/
private theorem two_mul_le_bends_of_sausage' {P Q : List (ℕ × ℕ)} (hP : IsGridPath P)
    (hQ : IsGridPath Q) {k : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ t < k, f t < f (t + 1)) (hg : ∀ t < k, g t < g (t + 1)) (hfk : f k < P.length)
    (hgk : g k < Q.length) (hmeet : ∀ t ≤ k, P[f t]? = Q[g t]?)
    (hlink : ∀ t < k, sub P (f t) (f (t + 1)) ≠ sub Q (g t) (g (t + 1))) :
    2 * k ≤ bends P + bends Q := by
  set f' : ℕ → ℕ := fun t => if t ≤ k then f t else f k + (t - k)
  set g' : ℕ → ℕ := fun t => if t ≤ k then g t else g k + (t - k)
  have ef : ∀ t ≤ k, f' t = f t := fun t ht => by simp [f', ht]
  have eg : ∀ t ≤ k, g' t = g t := fun t ht => by simp [g', ht]
  have mf : StrictMono f' := strictMono_nat_of_lt_succ fun t => by
    simp only [f']
    by_cases h1 : t + 1 ≤ k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]; exact hf t (by omega)
    · rw [ite_eq_right h1]
      by_cases h2 : t ≤ k
      · rw [ite_eq_left h2]; have : t = k := by omega
        subst this; omega
      · rw [ite_eq_right h2]; omega
  have mg : StrictMono g' := strictMono_nat_of_lt_succ fun t => by
    simp only [g']
    by_cases h1 : t + 1 ≤ k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]; exact hg t (by omega)
    · rw [ite_eq_right h1]
      by_cases h2 : t ≤ k
      · rw [ite_eq_left h2]; have : t = k := by omega
        subst this; omega
      · rw [ite_eq_right h2]; omega
  refine two_mul_le_bends_of_sausage hP hQ mf mg (by rw [ef k le_rfl]; exact hfk)
    (by rw [eg k le_rfl]; exact hgk) (fun t ht => by rw [ef t ht, eg t ht]; exact hmeet t ht)
    (fun t ht => by rw [ef t ht.le, ef (t + 1) ht, eg t ht.le, eg (t + 1) ht]; exact hlink t ht)

private theorem isGridPath_reverse {P : List (ℕ × ℕ)} (h : IsGridPath P) : IsGridPath P.reverse :=
  ⟨by simpa using h.1, List.nodup_reverse.mpr h.2.1,
   List.isChain_reverse.mpr (h.2.2.imp fun a b hab => by simp only [GridAdj] at hab ⊢; omega)⟩

private theorem getD_reverse {u : List (ℕ × ℕ)} {t : ℕ} (ht : t < u.length) :
    u.reverse.getD t (0, 0) = u.getD (u.length - 1 - t) (0, 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getD_eq_getElem _ _ (by omega),
    List.getElem_reverse]

namespace MeshDrawing

namespace FaceSys

variable {α β : Type} {D : MeshDrawing α β} {ends : β → α × α}
  {ι : Type} {S : FaceSys D ends ι}

namespace Noodle

variable {N : S.Noodle}

private theorem pos_reverse {u : List (ℕ × ℕ)} {t : ℕ} (ht : t < u.length) :
    pos N u.reverse t = pos N u (u.length - 1 - t) := by
  unfold pos; rw [getD_reverse ht]

private theorem host_reverse {u : List (ℕ × ℕ)} (hu : N.Host u) : N.Host u.reverse :=
  ⟨List.isChain_reverse.mpr (hu.chain.imp fun a b hab => by simp only [GridAdj] at hab ⊢; omega),
   fun c hc => hu.walls c (List.mem_reverse.mp hc),
     fun c hc => hu.coords c (List.mem_reverse.mp hc)⟩

private theorem door_wall_of_pos {u : List (ℕ × ℕ)} {t r : ℕ} (ht : t < u.length)
    (h : pos N u t = .inr r) :
    1 ≤ r ∧ r ≤ N.m + 1 ∧ u[t] ∈ D.wall (.edge (N.E r)) := by
  obtain ⟨h1, h2, h3⟩ := pos_inr_spec h
  rw [List.getD_eq_getElem _ _ ht] at h3
  exact ⟨h1, h2, gam_wall r h1 h2 _ h3⟩

end Noodle

/- **No descent before an ascent.** In the setting of `pin`, let the partner ascend through the
rooms, and let the host be straight up to position `a0` and at level at most `1` at a position
`i0 ≤ a0`. Then the host has no point at level at least `2 k + 3` before `i0`: that pass would meet
the partner `k + 1` times, in reverse order, inside a straight piece. -/
private theorem no_descent (hG : S.Good) (hA : Apart D) {Nu Nv : S.Noodle} {k : ℕ} (hk : 1 ≤ k)
    (hmu : 2 * k + 3 ≤ Nu.m) (hmv : 2 * k + 3 ≤ Nv.m) (room : ∀ t ≤ k, RoomOrient Nu Nv t)
    {u v : List (ℕ × ℕ)} (hu : Nu.Host u) (hv : Nv.Host v) (hug : IsGridPath u) (hvg : IsGridPath v)
    (hvk : bends v ≤ k)
    (vavoid : ∀ c ∈ v, ∀ r, 1 ≤ r → r ≤ Nu.m + 1 → c ∉ D.wall (.edge (Nu.E r)))
    {i0 a0 j0 : ℕ} {c d : ℕ → ℕ} (av : Ascent Nv v k j0 c d) (hia : i0 ≤ a0) (ha0 : a0 < u.length)
    (hstr : bends (u.take (a0 + 1)) = 0) (l0 : level (Noodle.pos Nu u i0) ≤ 1)
    {j : ℕ} (hj : j < i0) (lj : 2 * k + 3 ≤ level (Noodle.pos Nu u j)) : False := by
  set n := u.length
  have hu' := Noodle.host_reverse hu
  obtain ⟨W, hd⟩ := Noodle.host_walk hG hA hu'
  have hn' : u.reverse.length = n := List.length_reverse
  have p0 : Noodle.pos Nu u.reverse (n - 1 - i0) = Noodle.pos Nu u i0 := by
    rw [Noodle.pos_reverse (by omega)]; congr 1; omega
  have pj : Noodle.pos Nu u.reverse (n - 1 - j) = Noodle.pos Nu u j := by
    rw [Noodle.pos_reverse (by omega)]; congr 1; omega
  obtain ⟨a', b', hab', hord', -⟩ := walk_ascent W hd (i0 := n - 1 - i0) (i1 := n - 1 - j) (k := k)
    (by rw [p0]; exact l0) (by omega) (by omega) (by rw [pj]; exact lj)
  have au' : Ascent Nu u.reverse k (n - 1 - i0) a' b' := ⟨hab', hord'⟩
  have meet := ascent_meet hG hmu hmv room hu' hv au' av
  have meet' : ∀ t, ∃ i j, t ≤ k → ∃ (hi : i < u.reverse.length) (hj : j < v.length),
      a' t < i ∧ i < b' t ∧ c t < j ∧ j < d t ∧ u.reverse[i] = v[j] := by
    intro t
    by_cases ht : t ≤ k
    · obtain ⟨i, j, h⟩ := meet t ht; exact ⟨i, j, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h ht⟩
  choose fi gj hm using meet'
  -- the straight piece, reversed
  set P := (u.take (a0 + 1)).reverse
  have hPl : P.length = a0 + 1 := by simp [P]; omega
  have hPg : IsGridPath P := isGridPath_reverse (by
    have := isGridPath_sub hug (i := 0) (j := a0) (by omega) ha0
    simpa [sub] using this)
  have hPb : bends P = 0 := by rw [bends_reverse]; exact hstr
  have Pget : ∀ q (hq : q < P.length), P[q] = u[a0 - q]'(by omega) := by
    intro q hq
    simp only [P, List.getElem_reverse, List.getElem_take]
    congr 1; simp; omega
  have rget : ∀ i (hi : i < u.reverse.length), u.reverse[i] = u[n - 1 - i]'(by omega) := by
    intro i hi; rw [List.getElem_reverse]
  set f : ℕ → ℕ := fun t => fi t + a0 + 1 - n
  have bnd : ∀ t ≤ k, n - a0 ≤ fi t ∧ fi t < n := by
    intro t ht
    obtain ⟨h1, -⟩ := hab' t ht
    obtain ⟨hi, -, h2, h3, -, -, -⟩ := hm t ht
    rw [hn'] at hi
    omega
  have key : 2 * k ≤ bends P + bends v := by
    refine two_mul_le_bends_of_sausage' hPg hvg (f := f) (g := gj) (fun t ht => ?_) (fun t ht => ?_)
      (by have := bnd k le_rfl; simp only [f]; omega) (hm k le_rfl).2.1 (fun t ht => ?_)
      (fun t ht => ?_)
    · obtain ⟨-, -, h1, h2, -⟩ := hm t ht.le
      obtain ⟨-, -, h1', h2', -⟩ := hm (t + 1) ht
      have h3 := hord' t ht
      have := bnd t ht.le
      have := bnd (t + 1) ht
      simp only [f]; omega
    · obtain ⟨-, -, -, -, h1, h2, -⟩ := hm t ht.le
      obtain ⟨-, -, -, -, h1', h2', -⟩ := hm (t + 1) ht
      have h3 := av.2 t ht
      omega
    · have hb := bnd t ht
      obtain ⟨hi, hj, -, -, -, -, he⟩ := hm t ht
      have hf : f t < P.length := by simp only [f]; omega
      rw [List.getElem?_eq_getElem hf, List.getElem?_eq_getElem hj, Pget _ hf]
      congr 1
      rw [← he, rget]
      congr 1; simp only [f]; omega
    · intro heq
      obtain ⟨-, -, h1, h2, h3, h4, -⟩ := hm t ht.le
      obtain ⟨-, -, h5, h6, h7, h8, -⟩ := hm (t + 1) ht
      obtain ⟨-, -, hb3, -, hb5, -⟩ := hab' t ht.le
      have hord := hord' t ht
      have b1 := bnd t ht.le
      have b2 := bnd (t + 1) ht
      -- the door point of `u` between the two meetings
      set q := b' t + a0 + 1 - n
      have hq : q < P.length := by omega
      have hmem : P[q] ∈ sub P (f t) (f (t + 1)) :=
        mem_sub_of (by simp only [f]; omega) (by simp only [f]; omega) hq
      rw [heq] at hmem
      have hv' : P[q] ∈ v := (sub_infix _ _ _).subset hmem
      obtain ⟨r1, r2, hw⟩ := Noodle.door_wall_of_pos (by rw [hn']; omega) hb5
      rw [Pget _ hq] at hv'
      have : u[a0 - q]'(by omega) = u.reverse[b' t]'(by rw [hn']; omega) := by
        rw [rget]; congr 1; omega
      rw [this] at hv'
      exact vavoid _ hv' _ r1 r2 hw
  rw [hPb] at key
  omega

/- **The tip of an ascending host**: `pin` when each of the two paths has a point at level at most
`1` before one at level at least `2 k + 3`. -/
private theorem pin_up (hG : S.Good) (hA : Apart D) {Nu Nv : S.Noodle} {k : ℕ} (hk : 1 ≤ k)
    (hmu : 2 * k + 3 ≤ Nu.m) (hmv : 2 * k + 3 ≤ Nv.m) (room : ∀ t ≤ k, RoomOrient Nu Nv t)
    {u v : List (ℕ × ℕ)} (hu : Nu.Host u) (hv : Nv.Host v) (hug : IsGridPath u) (hvg : IsGridPath v)
    (huk : bends u ≤ k) (hvk : bends v ≤ k)
    (vavoid : ∀ c ∈ v, ∀ r, 1 ≤ r → r ≤ Nu.m + 1 → c ∉ D.wall (.edge (Nu.E r)))
    {i0 i1 j0 j1 : ℕ} (hi : i0 < i1) (hi1 : i1 < u.length) (l0 : level (Noodle.pos Nu u i0) ≤ 1)
    (l1 : 2 * k + 3 ≤ level (Noodle.pos Nu u i1)) (hj : j0 < j1) (hj1 : j1 < v.length)
    (m0 : level (Noodle.pos Nv v j0) ≤ 1) (m1 : 2 * k + 3 ≤ level (Noodle.pos Nv v j1)) :
    ∃ T : List (ℕ × ℕ), T <:+: u ∧ T ≠ [] ∧ bends T = 0 ∧
      ∀ j (hj : j < u.length), 2 * k + 3 ≤ level (Noodle.pos Nu u j) → u[j] ∈ T := by
  obtain ⟨Wu, hdu⟩ := Noodle.host_walk hG hA hu
  obtain ⟨Wv, hdv⟩ := Noodle.host_walk hG hA hv
  obtain ⟨a, b, hab, hord, hlate⟩ := walk_ascent Wu hdu l0 hi hi1 l1 (k := k)
  obtain ⟨c, d, hcd, hord', -⟩ := walk_ascent Wv hdv m0 hj hj1 m1 (k := k)
  have au : Ascent Nu u k i0 a b := ⟨hab, hord⟩
  have av : Ascent Nv v k j0 c d := ⟨hcd, hord'⟩
  have meet := ascent_meet hG hmu hmv room hu hv au av
  obtain ⟨s1, -, s3, -⟩ := straight_of_meetings hug hvg huk hvk (fun t ht => (hab t ht).2.2.1) meet
    (fun t ht hb hv' => by
      obtain ⟨r1, r2, hw⟩ := Noodle.door_wall_of_pos hb (hab t ht.le).2.2.2.2.1
      exact vavoid _ hv' _ r1 r2 hw)
    (fun t ht => (hord t ht).le) (fun t ht => (hord' t ht).le)
  refine ⟨u.drop (b k), (List.drop_suffix _ _).isInfix, by
    have := (hab k le_rfl).2.2.1; intro h; have := congrArg List.length h; simp at this; omega,
    s1, fun j hj hl => ?_⟩
  by_cases hji : i0 ≤ j
  · have := hlate j hji hj hl
    rw [List.mem_iff_getElem]
    exact ⟨j - b k, by simp; omega, by simp; congr 1; omega⟩
  · exact (no_descent hG hA hk hmu hmv room hu hv hug hvg hvk vavoid av (hab 0 (by omega)).1
      (by have := (hab 0 (by omega)).2.2.1; have := (hab 0 (by omega)).2.1; omega) s3 l0
      (by omega) hl).elim

/- **The tip of a host.** Let `k ≥ 1`, in a good system of faces whose disjoint walls are apart. Let
the chains of a host and of its partner share `k + 1` rooms, crossed in perpendicular directions.
Let both be grid paths with at most `k` bends, each with a point at level at most `1` and one at
level at least `2 k + 3`, and let the partner avoid the doors of the host. Then the host has a
straight piece holding all its points at levels at least `2 k + 3`. -/
theorem pin (hG : S.Good) (hA : Apart D) {Nu Nv : S.Noodle} {k : ℕ} (hk : 1 ≤ k)
    (hmu : 2 * k + 3 ≤ Nu.m) (hmv : 2 * k + 3 ≤ Nv.m) (room : ∀ t ≤ k, RoomOrient Nu Nv t)
    {u v : List (ℕ × ℕ)} (hu : Nu.Host u) (hv : Nv.Host v) (hug : IsGridPath u) (hvg : IsGridPath v)
    (huk : bends u ≤ k) (hvk : bends v ≤ k)
    (vavoid : ∀ c ∈ v, ∀ r, 1 ≤ r → r ≤ Nu.m + 1 → c ∉ D.wall (.edge (Nu.E r)))
    {i0 i1 j0 j1 : ℕ} (hi0 : i0 < u.length) (hi1 : i1 < u.length)
    (l0 : level (Noodle.pos Nu u i0) ≤ 1) (l1 : 2 * k + 3 ≤ level (Noodle.pos Nu u i1))
    (hj0 : j0 < v.length) (hj1 : j1 < v.length)
    (m0 : level (Noodle.pos Nv v j0) ≤ 1) (m1 : 2 * k + 3 ≤ level (Noodle.pos Nv v j1)) :
    ∃ T : List (ℕ × ℕ), T <:+: u ∧ T ≠ [] ∧ bends T = 0 ∧
      ∀ j (hj : j < u.length), 2 * k + 3 ≤ level (Noodle.pos Nu u j) → u[j] ∈ T := by
  -- first make the partner ascend
  obtain ⟨v', hv', hvg', hvk', vavoid', j0', j1', hj', hj1', m0', m1'⟩ :
      ∃ v' : List (ℕ × ℕ), Nv.Host v' ∧ IsGridPath v' ∧ bends v' ≤ k ∧
        (∀ c ∈ v', ∀ r, 1 ≤ r → r ≤ Nu.m + 1 → c ∉ D.wall (.edge (Nu.E r))) ∧
        ∃ j0' j1', j0' < j1' ∧ j1' < v'.length ∧ level (Noodle.pos Nv v' j0') ≤ 1 ∧
          2 * k + 3 ≤ level (Noodle.pos Nv v' j1') := by
    rcases Nat.lt_or_ge j0 j1 with h | h
    · exact ⟨v, hv, hvg, hvk, vavoid, j0, j1, h, hj1, m0, m1⟩
    · have hne : j0 ≠ j1 := fun e => by subst e; omega
      refine ⟨v.reverse, Noodle.host_reverse hv,
        isGridPath_reverse hvg, by rw [bends_reverse]; exact hvk,
        fun c hc => vavoid c (List.mem_reverse.mp hc), v.length - 1 - j0, v.length - 1 - j1,
        by omega, by simp; omega, ?_, ?_⟩
      · rw [Noodle.pos_reverse (by omega)]; rw
          [show v.length - 1 - (v.length - 1 - j0) = j0 by omega]
        exact m0
      · rw [Noodle.pos_reverse (by omega)]; rw
          [show v.length - 1 - (v.length - 1 - j1) = j1 by omega]
        exact m1
  rcases Nat.lt_or_ge i0 i1 with h | h
  · exact pin_up hG hA hk hmu hmv room hu hv' hug hvg' huk hvk' vavoid' h hi1 l0 l1 hj' hj1' m0' m1'
  · have hne : i0 ≠ i1 := fun e => by subst e; omega
    have p0 : Noodle.pos Nu u.reverse (u.length - 1 - i0) = Noodle.pos Nu u i0 := by
      rw [Noodle.pos_reverse (by omega)]; congr 1; omega
    have p1 : Noodle.pos Nu u.reverse (u.length - 1 - i1) = Noodle.pos Nu u i1 := by
      rw [Noodle.pos_reverse (by omega)]; congr 1; omega
    obtain ⟨T, hT, hTne, hTb, hTm⟩ := pin_up hG hA hk hmu hmv room (Noodle.host_reverse hu) hv'
      (isGridPath_reverse hug) hvg' (by rw [bends_reverse]; exact huk) hvk' vavoid'
      (i0 := u.length - 1 - i0) (i1 := u.length - 1 - i1) (by omega) (by simp; omega)
      (by rw [p0]; exact l0) (by rw [p1]; exact l1) hj' hj1' m0' m1'
    refine ⟨T.reverse, ?_, by simpa using hTne, by rw [bends_reverse]; exact hTb, fun j hj hl => ?_⟩
    · have := hT.reverse; simpa using this
    · have pj : Noodle.pos Nu u.reverse (u.length - 1 - j) = Noodle.pos Nu u j := by
        rw [Noodle.pos_reverse (by omega)]; congr 1; omega
      have := hTm (u.length - 1 - j) (by simp; omega) (by rw [pj]; exact hl)
      rw [List.getElem_reverse] at this
      rw [List.mem_reverse]
      convert this using 2; omega

end FaceSys

end MeshDrawing

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
