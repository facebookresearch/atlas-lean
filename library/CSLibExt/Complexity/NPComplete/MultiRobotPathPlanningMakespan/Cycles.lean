/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan.Tree
import Mathlib.Data.List.Cycle
import Mathlib.Tactic.Ring

/-!
# Slides around cycles with at least two holes

Comparing a chord with its tree path rotates the occupied sites of the resulting cycle.
A branch or a second chord allows exchanges of consecutive robots. On an isolated cycle
one can instead realize any cyclic shift directly.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan

open Equiv Equiv.Perm SimpleGraph Finset Painting

namespace CycleOrder

variable {V : Type} [DecidableEq V] [Fintype V] {G T : SimpleGraph V}
  {f g k : Board V} {L : List V} {x y : V} {B C : Finset V}

-- Keep both the time bound and the colors when composing routes.
private def Run (G : SimpleGraph V) (f g : Board V) (n : ℕ) : Prop :=
  ∃ e : ↥(occ f) ≃ ↥(occ g), Within G _ _ e n ∧ Shows f g e

private theorem Run.of {e : B ≃ C} {n} (h : Within G B C e n) (s : Shows f g e) :
    Run G f g n := by
  obtain ⟨rfl, rfl, t⟩ := s
  exact ⟨e, h, rfl, rfl, t⟩

private theorem Run.refl (G : SimpleGraph V) (f : Board V) : Run G f f 0 :=
  ⟨_, ⟨0, le_rfl, .nil _⟩, rfl, rfl, fun _ => rfl⟩

private theorem Run.append {n m} (h : Run G f g n) (t : Run G g k m) : Run G f k (n + m) := by
  obtain ⟨_, he, s⟩ := h
  obtain ⟨_, hd, u⟩ := t
  exact ⟨_, he.append hd, s.append u⟩

private theorem Run.mem {U : Set (Board V)} {n} (h : Run G f g n) (st : Stable G U) (hf : f ∈ U) :
    g ∈ U := by
  obtain ⟨_, ⟨_, _, he⟩, t⟩ := h
  exact (st.along he t).mp hf

private theorem Run.step (adj : G.Adj x y) (hx : f x ≠ none) (hy : f y = none) :
    Run G f (shift f x y) 1 := by
  obtain ⟨e, he, h, _⟩ := shift_slide rfl adj hx hy
  exact ⟨e, ⟨1, le_rfl, he⟩, h⟩

omit [Fintype V] in
private theorem up {e : B ≃ C} {n} (le : T ≤ G) (h : Slides T B C e n) : Slides G B C e n := by
  induction h with
  | nil => exact .nil _
  | slide e adj src dst mv => exact .slide e (le adj) src dst mv
  | append _ _ h k => exact h.append k
  | reverse _ h => exact h.reverse

-- The path obtained by cutting the cycle at a chosen edge. Vertices off it are isolated.
private def line (L : List V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => ∃ u v, L = u ++ x :: y :: v

omit [DecidableEq V] [Fintype V] in
private theorem line_le (chain : L.IsChain G.Adj) : line L ≤ G := by
  intro x y h
  rcases ((fromRel_adj _ _ _).mp h).2 with ⟨u, v, e⟩ | ⟨u, v, e⟩
  · exact List.isChain_iff_forall_rel_of_append_cons_cons.mp chain e
  · exact (List.isChain_iff_forall_rel_of_append_cons_cons.mp chain e).symm

omit [DecidableEq V] [Fintype V] in
private theorem line_reach (nd : L.Nodup) (hx : x ∈ L) (hy : y ∈ L) :
    (line L).Reachable x y := by
  classical
  have h : L.IsChain (line L).Adj := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    rintro a b u v h
    have d : (a :: b :: v).Nodup := (h ▸ nd : (u ++ a :: b :: v).Nodup).of_append_right
    exact (fromRel_adj _ _ _).mpr ⟨fun e => (List.nodup_cons.mp d).1 (by simp [e]),
      Or.inl ⟨u, v, h⟩⟩
  have ne : L ≠ [] := List.ne_nil_of_mem hx
  let w := Walk.ofSupport L ne h
  have path (z : V) (hz : z ∈ L) : (line L).Reachable (L.head ne) z :=
    ⟨w.takeUntil z (by simpa [w] using hz)⟩
  exact (path x hx).symm.trans (path y hy)

omit [Fintype V] in
private theorem away (ax : x ∉ L) (ay : y ∉ L) (f : Board V) :
    L.filterMap (shift f x y) = L.filterMap f := by
  apply List.filterMap_congr
  intro z hz
  rw [shift_apply, swap_apply_of_ne_of_ne (by grind) (by grind)]

omit [Fintype V] in
private theorem consecutive {u v : List V} (nd : (u ++ x :: y :: v).Nodup)
    (vac : f x = none ∨ f y = none) :
    (u ++ x :: y :: v).filterMap (shift f x y) = (u ++ x :: y :: v).filterMap f := by
  obtain ⟨_, d, dis⟩ := List.nodup_append'.mp nd
  have xu : x ∉ u := dis.symm List.mem_cons_self
  have yu : y ∉ u := dis.symm (by simp)
  simp only [List.nodup_cons, List.mem_cons, not_or] at d
  rw [List.filterMap_append, away xu yu, List.filterMap_append]
  simp only [List.filterMap_cons, shift_apply, swap_apply_left, swap_apply_right,
    away d.1.2 d.2.1]
  rcases vac with h | h <;> rw [h]

omit [Fintype V] in
private theorem line_view (nd : L.Nodup) (adj : (line L).Adj x y)
    (vac : f x = none ∨ f y = none) : L.filterMap (shift f x y) = L.filterMap f := by
  rcases ((fromRel_adj _ _ _).mp adj).2 with ⟨u, v, rfl⟩ | ⟨u, v, rfl⟩
  · exact consecutive nd vac
  · rw [shift_comm]; exact consecutive nd vac.symm

private theorem cut_route (chain : L.IsChain G.Adj) (nd : L.Nodup) {e : ↥(occ f) ≃ C} {n}
    (h : Within (line L) _ _ e n) :
    ∃ g, Run G f g n ∧ occ g = C ∧ L.filterMap g = L.filterMap f ∧ ∀ z ∉ L, g z = f z := by
  obtain ⟨m, le, he⟩ := h
  obtain ⟨g, t⟩ := show_transport f e rfl
  let U : Set (Board V) := {k | L.filterMap k = L.filterMap f ∧ ∀ z ∉ L, k z = f z}
  have st : Stable (line L) U := by
    rintro k ⟨view, out⟩ x y adj _ hy
    refine ⟨(line_view nd adj (Or.inr hy)).trans view, fun z hz => ?_⟩
    have mem : x ∈ L ∧ y ∈ L := by
      rcases ((fromRel_adj _ _ _).mp adj).2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
    rw [shift_apply, swap_apply_of_ne_of_ne (by grind) (by grind), out z hz]
  exact ⟨g, .of ⟨m, le, up (line_le chain) he⟩ t, t.finish,
    (st.along he t).mp ⟨rfl, fun _ _ => rfl⟩⟩

private theorem align_line (chain : L.IsChain G.Adj) (nd : L.Nodup)
    (sz : (occ f).card = C.card) (out : ∀ z ∉ L, z ∈ occ f ↔ z ∈ C) :
    ∃ g, Run G f g (Fintype.card V ^ 2) ∧ occ g = C ∧ L.filterMap g = L.filterMap f ∧
      ∀ z ∉ L, g z = f z := by
  obtain ⟨_, h⟩ := align_on (G := line L) (by
    intro x hx nx y hy ny
    exact line_reach nd (by_contra fun n => nx ((out x n).mp hx))
      (by_contra fun n => ny ((out y n).mpr hy))) sz
  exact cut_route chain nd h

private theorem sweep (chain : L.IsChain G.Adj) (nd : L.Nodup) (mx : x ∈ L) (my : y ∈ L)
    (hx : f x ≠ none) (hy : f y = none) :
    ∃ g, Run G f g (Fintype.card V) ∧ occ g = occ (shift f x y) ∧
      L.filterMap g = L.filterMap f ∧ ∀ z ∉ L, g z = f z := by
  obtain ⟨w, hw⟩ := (line_reach nd mx my).exists_isPath
  obtain ⟨_, h⟩ := along w (B := occ f) (by simpa) (by simp [hy])
  obtain ⟨g, r, e, view, out⟩ := cut_route chain nd (h.mono hw.length_lt.le)
  refine ⟨g, r, ?_, view, out⟩
  rw [e]; ext z
  simp only [mem_insert, mem_erase, mem_occ, shift_apply, swap_apply_def]
  split_ifs <;> grind

-- Sliding over the cut, then sweeping back, leaves the same occupied set and advances the
-- ordered list of colors one place. The same cut can be used for every following turn.
omit [Fintype V] in
private theorem across {m : List V} (nd : (x :: (m ++ [y])).Nodup) (hx : f x ≠ none)
    (hy : f y = none) : (x :: (m ++ [y])).filterMap (shift f x y) =
      ((x :: (m ++ [y])).filterMap f).rotate 1 := by
  have nx : x ∉ m := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
  have ny : y ∉ m := nd.tail.disjoint.symm (by simp)
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists.mp hx
  simp [away nx ny, ← ha, hy, List.rotate_cons_succ]

private theorem turns {m : List V} (chain : (x :: (m ++ [y])).IsChain G.Adj)
    (nd : (x :: (m ++ [y])).Nodup) (adj : G.Adj x y) (hx : f x ≠ none) (hy : f y = none)
    (n : ℕ) : ∃ g, Run G f g (n * (1 + Fintype.card V)) ∧ occ g = occ f ∧
      (x :: (m ++ [y])).filterMap g = ((x :: (m ++ [y])).filterMap f).rotate n ∧
      ∀ z ∉ x :: (m ++ [y]), g z = f z := by
  induction n with
  | zero => exact ⟨f, by simpa using Run.refl G f, rfl, by simp, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨g, r, eg, view, out⟩ := ih
    have gx : g x ≠ none := mem_occ.mp (eg.symm ▸ mem_occ.mpr hx)
    have gy : g y = none := by
      have : y ∉ occ g := by simp [eg, hy]
      simpa using this
    obtain ⟨k, rk, ek, vk, ok⟩ := sweep (f := shift g x y) (x := y) (y := x)
      chain nd (by simp) (by simp) (by simpa) (by simpa)
    rw [Nat.succ_mul]
    refine ⟨k, r.append ((Run.step adj gx gy).append rk), ?_, ?_, fun z hz => ?_⟩
    · rw [ek, shift_comm _ y x, shift_twice, eg]
    · rw [vk, across nd gx gy, view, List.rotate_rotate]
    · rw [ok z hz, shift_apply, swap_apply_of_ne_of_ne (by grind) (by simp at hz; tauto),
        out z hz]

omit [DecidableEq V] in
private theorem read_back (m : occ f = occ g) (v : L.filterMap f = L.filterMap g)
    (z : V) (hz : z ∈ L) : f z = g z := by
  have eq (i : V) : f i = none ↔ g i = none := by
    have h : i ∈ occ f ↔ i ∈ occ g := by rw [m]
    simpa [mem_occ] using not_congr h
  induction L with
  | nil => simp at hz
  | cons x l ih =>
    have hx := eq x
    rcases a : f x with _ | a
    · have b := hx.mp a
      rw [List.filterMap_cons_none a, List.filterMap_cons_none b] at v
      exact (List.mem_cons.mp hz).elim (by rintro rfl; exact a.trans b.symm) (ih v)
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists.mp (show g x ≠ none by grind)
      rw [List.filterMap_cons_some a, List.filterMap_cons_some hb.symm, List.cons.injEq] at v
      exact (List.mem_cons.mp hz).elim (by rintro rfl; rw [a, v.1, hb]) (ih v.2)

omit [DecidableEq V] [Fintype V] in
private theorem read_rotation {K : List V} (r : L.IsRotated K) (f : Board V) :
    (L.filterMap f).IsRotated (K.filterMap f) := by
  obtain ⟨i, e⟩ := r
  rw [← e, List.rotate_eq_drop_append_take_mod, List.filterMap_append]
  have h := List.isRotated_append (l := (L.take (i % L.length)).filterMap f)
    (l' := (L.drop (i % L.length)).filterMap f)
  rwa [← List.filterMap_append, List.take_append_drop] at h

private theorem Run.reverse {n} (h : Run G f g n) : Run G g f n := by
  obtain ⟨_, r, t⟩ := h
  exact ⟨_, r.reverse, t.reverse⟩

private theorem Run.bound {n} (h : Run G f g n) {e : B ≃ C} (t : Shows f g e)
    (labels : ∀ i : B, f i = some (i : V)) : Within G B C e n := by
  obtain ⟨rfl, rfl, ht⟩ := t
  obtain ⟨d, hd, hs⟩ := h
  have eq : d = e := by
    apply Equiv.ext
    intro i
    apply e.symm.injective
    apply Subtype.ext
    apply Option.some.inj
    rw [← labels, ← labels, ← ht, ← ht, apply_symm_apply, apply_symm_apply, hs.carries, ht]
  exact eq ▸ hd

private def OnlyCycle (G : SimpleGraph V) (L : List V) : Prop :=
  (∀ z, z ∈ L) ∧ ∀ ⦃a b⦄, G.Adj a b → ∃ K, L.IsRotated K ∧ (line K).Adj a b

-- On an isolated cycle any slide preserves the cyclic order. Align the occupied sets at
-- the same cut, realize the required rotation, then undo the final alignment.
private theorem pure {m : List V} (chain : (x :: (m ++ [y])).IsChain G.Adj)
    (nd : (x :: (m ++ [y])).Nodup) (adj : G.Adj x y) (only : OnlyCycle G (x :: (m ++ [y])))
    (size : C.card = B.card) (hx : x ∈ C) (hy : y ∉ C) {p : Perm B} {n}
    (hp : Slides G B B p n) : Within G B B p (3 * (Fintype.card V + 1) ^ 2) := by
  let L := x :: (m ++ [y])
  let f : Board V := fun z => if z ∈ B then some z else none
  have of₀ : occ f = B := by ext; simp [f]
  obtain ⟨g, t⟩ := show_transport f p of₀
  have st : Stable G {k : Board V | (L.filterMap f).IsRotated (L.filterMap k)} := by
    intro k hk a b edge _ hb
    obtain ⟨K, rot, h⟩ := only.2 edge
    change (L.filterMap f).IsRotated (L.filterMap k) at hk
    apply hk.trans
    apply (read_rotation rot k).trans
    apply List.IsRotated.trans _ (read_rotation rot (shift k a b)).symm
    rw [line_view (rot.nodup_iff.mp nd) h (Or.inr hb)]
  have rot : (L.filterMap f).IsRotated (L.filterMap g) :=
    (st.along hp t).mp (List.IsRotated.refl _)
  obtain ⟨a, ra, ea, va, _⟩ := align_line (f := f) (C := C) chain nd (by rw [of₀, size])
    (fun z nz => (nz (only.1 z)).elim)
  obtain ⟨b, rb, eb, vb, _⟩ := align_line (f := g) (C := C) chain nd (by rw [t.finish, size])
    (fun z nz => (nz (only.1 z)).elim)
  obtain ⟨i, hi, eq⟩ := List.isRotated_iff_mod.mp rot
  obtain ⟨k, rk, ek, vk, _⟩ := turns (f := a) chain nd adj
    (by rw [← mem_occ, ea]; exact hx) (by simpa [← ea] using hy) i
  have kb : k = b := by
    funext z
    exact read_back (ek.trans (ea.trans eb.symm)) (by rw [vk, va, vb]; exact eq) z (only.1 z)
  subst k
  refine ((ra.append rk).append rb.reverse).bound t (fun i => by simp [f]) |>.mono ?_
  have lim : L.length ≤ Fintype.card V :=
    (List.toFinset_card_of_nodup nd).symm.le.trans (card_le_univ _)
  have le := Nat.mul_le_mul_right (1 + Fintype.card V)
    (hi.trans ((List.length_filterMap_le f L).trans lim))
  ring_nf at le ⊢
  omega

private def Varied (f : Board V) (L : List V) : Prop :=
  ∃ c ∈ L.filterMap f, ∃ d ∈ L.filterMap f, c ≠ d

omit [Fintype V] [DecidableEq V] in
private theorem Varied.rotate {K : List V} (var : Varied f L) (r : L.IsRotated K) :
    Varied f K := by
  obtain ⟨c, hc, d, hd, ne⟩ := var
  exact ⟨c, (read_rotation r f).mem_iff.mp hc, d, (read_rotation r f).mem_iff.mp hd, ne⟩

omit [Fintype V] [DecidableEq V] in
private theorem Varied.distinct (var : Varied f L) :
    ∃ i ∈ L, ∃ j ∈ L, f i ≠ none ∧ f j ≠ none ∧ i ≠ j := by
  obtain ⟨c, hc, d, hd, ne⟩ := var
  obtain ⟨i, hi, ei⟩ := List.mem_filterMap.mp hc
  obtain ⟨j, hj, ej⟩ := List.mem_filterMap.mp hd
  exact ⟨i, hi, j, hj, by simp [ei], by simp [ej], by grind⟩

omit [Fintype V] [DecidableEq V] in
private theorem Varied.pair (var : Varied f L) :
    ∃ n c d u, (L.filterMap f).rotate n = c :: d :: u ∧ c ≠ d := by
  by_contra! no
  have chain : (L.filterMap f).IsChain Eq := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro a b t w h
    exact no t.length a b (w ++ t) (by rw [h, List.rotate_append_length_eq]; rfl)
  obtain ⟨c, hc, d, hd, ne⟩ := var
  generalize L.filterMap f = l at chain hc hd
  cases l with
  | nil => simp at hc
  | cons a t =>
    have all (z) (hz : z ∈ a :: t) : a = z := by
      rcases List.mem_cons.mp hz with rfl | hz
      · rfl
      exact chain.rel_cons hz
    exact ne ((all _ hc).symm.trans (all _ hd))

variable {S : Set (Board V)} {p a b d : V}

-- Pack any two consecutive tokens at the first two sites of the chosen order. A hole is
-- kept at the last site and another at the spare neighbor, on or off the cycle.
private theorem fork_contradiction {m : List V} (st : Stable G S) (fork : Fork G S) (hf : f ∈ S)
    (nd : (p :: a :: (m ++ [b])).Nodup) (chain : (p :: a :: (m ++ [b])).IsChain G.Adj)
    (pb : G.Adj p b) (pd : G.Adj p d) (ad : a ≠ d) (bd : b ≠ d)
    (var : Varied f (p :: a :: (m ++ [b])))
    (space : ((occ f) ∩ (p :: a :: (m ++ [b])).toFinset).card ≤
      ((p :: a :: (m ++ [b])).toFinset \ {b, d}).card)
    (external : d ∉ p :: a :: (m ++ [b]) → f d = none) : False := by
  let L := p :: a :: (m ++ [b])
  let X := L.toFinset
  have pa := (List.isChain_cons_cons.mp chain).1
  have ab : a ≠ b := by
    have h := (List.nodup_cons.mp nd.tail).1
    simp only [List.mem_append, List.mem_singleton, not_or] at h
    exact h.2
  have sub : ({p, a} : Finset V) ⊆ X \ {b, d} := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simp [X, L, pb.ne, pd.ne]
    · obtain rfl := mem_singleton.mp hz
      simp [X, L, ab, ad]
  have enough : ({p, a} : Finset V).card ≤ (occ f ∩ X).card := by
    obtain ⟨i, hi, j, hj, fi, fj, ne⟩ := var.distinct
    have h : ({i, j} : Finset V) ⊆ occ f ∩ X := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨mem_occ.mpr fi, List.mem_toFinset.mpr hi⟩
      · exact mem_inter.mpr ⟨mem_occ.mpr fj, List.mem_toFinset.mpr hj⟩
    simpa [card_pair pa.ne, card_pair ne] using card_le_card h
  obtain ⟨M, lm, um, sz⟩ := exists_subsuperset_card_eq sub enough space
  have ms : M ⊆ X := um.trans sdiff_subset
  have outside : ∀ z ∉ L, z ∈ occ f ↔ z ∈ (occ f \ X) ∪ M := by
    intro z hz
    have zx : z ∉ X := by simpa [X]
    simp [zx, show z ∉ M from fun h => zx (ms h)]
  have size : (occ f).card = ((occ f \ X) ∪ M).card := by
    rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (ms k)),
      sz, card_sdiff_add_card_inter]
  obtain ⟨g, r, eg, view, out⟩ := align_line chain nd size outside
  have on (z) (hz : z ∈ ({p, a} : Finset V)) : g z ≠ none :=
    mem_occ.mp (by rw [eg]; exact mem_union_right _ (lm hz))
  have off (z) (hz : z ∈ ({b, d} : Finset V)) : g z = none := by
    by_cases hx : z ∈ X
    · have nm : z ∉ M := fun h => (mem_sdiff.mp (um h)).2 hz
      have : z ∉ occ g := by simp [eg, hx, nm]
      simpa using this
    have nz : z ∉ L := by simpa [X] using hx
    have zd : z = d := (mem_insert.mp hz).resolve_left (by rintro rfl; simp [L] at nz) |>
      mem_singleton.mp
    subst z; exact (out d nz).trans (external nz)
  obtain ⟨n, c, e, u, eq, ne⟩ := var.pair
  obtain ⟨k, run, ok, read, _⟩ := turns (m := a :: m) chain nd pb (on _ (by simp))
    (off _ (by simp)) n
  have mask (z) : k z = none ↔ g z = none := by
    have h : z ∈ occ k ↔ z ∈ occ g := by rw [ok]
    simpa using not_congr h
  have kp := mt (mask p).mp (on p (by simp))
  have ka := mt (mask a).mp (on a (by simp))
  have same := fork (run.mem st (r.mem st hf)) pa pb pd bd kp ka
    ((mask b).mpr (off _ (by simp))) ((mask d).mpr (off _ (by simp)))
  obtain ⟨z, ez⟩ := Option.ne_none_iff_exists.mp ka
  have list : (p :: a :: (m ++ [b])).filterMap k = c :: e :: u :=
    read.trans ((congrArg (fun l => l.rotate n) view).trans eq)
  simp only [List.filterMap_cons_some (same.trans ez.symm), List.filterMap_cons_some ez.symm,
    List.cons.injEq] at list
  exact ne (list.1.symm.trans list.2.1)

omit [DecidableEq V] [Fintype V] in
private theorem reroot (cy : Cycle.Chain G.Adj L) (len : 3 ≤ L.length) (mp : p ∈ L) :
    ∃ a m b, L.IsRotated (p :: a :: (m ++ [b])) ∧
      (p :: a :: (m ++ [b])).IsChain G.Adj ∧ G.Adj p b := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem mp
  have r : (u ++ p :: v).IsRotated (p :: (v ++ u)) := List.isRotated_append
  have h : 2 ≤ (v ++ u).length := by simp at len ⊢; omega
  generalize v ++ u = t at h r
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (show t ≠ [] by rintro rfl; simp at h)
  have nt : t ≠ [] := by rintro rfl; simp at h
  let b := t.getLast nt
  let m := t.dropLast
  have e : t = m ++ [b] := (List.dropLast_append_getLast nt).symm
  rw [e] at r
  rw [Cycle.coe_eq_coe.mpr r, Cycle.chain_ne_nil _ (by simp)] at cy
  have z : (p :: a :: (m ++ [b])).getLast (by simp) = b := by
    simp [List.getLast_cons]
  rw [z] at cy
  exact ⟨a, m, b, r, cy.tail, cy.rel.symm⟩

-- Carry a vacancy through the exterior until it is next to the cycle. No site on the
-- cycle changes, and the walk need not be simple.
omit [Fintype V] in
private theorem outer_hole (st : Stable G S) (hf : f ∈ S) (nx : x ∉ L) (hx : f x = none)
    (hy : y ∈ L) (w : G.Walk x y) :
    ∃ g ∈ S, ∃ p ∈ L, ∃ d ∉ L, G.Adj p d ∧ g d = none ∧ ∀ i ∈ L, g i = f i := by
  induction w generalizing f with
  | nil => exact (nx hy).elim
  | @cons x z y h w ih =>
    by_cases mz : z ∈ L
    · exact ⟨f, hf, z, mz, x, nx, h.symm, hx, fun _ _ => rfl⟩
    obtain ⟨g, hg, p, mp, d, nd, pd, gd, eq⟩ :=
      ih (st.slide hf h (Or.inl hx)) mz (by simpa) hy
    refine ⟨g, hg, p, mp, d, nd, pd, gd, fun i hi => ?_⟩
    rw [eq i hi, shift_apply, swap_apply_of_ne_of_ne (by grind) (by grind)]

omit [Fintype V] in
private theorem branch_vacant [Finite V] (st : Stable G S) (fork : Fork G S) (hf : f ∈ S)
    (cy : Cycle.Chain G.Adj L) (len : 3 ≤ L.length) (nd : L.Nodup) (var : Varied f L)
    (mp : p ∈ L) (dd : d ∉ L) (pd : G.Adj p d) (hd : f d = none)
    (hole : ∃ y ∈ L, f y = none) : False := by
  let _ := Fintype.ofFinite V
  obtain ⟨a, m, b, r, chain, pb⟩ := reroot cy len mp
  let K := p :: a :: (m ++ [b])
  have dk : d ∉ K := mt r.mem_iff.mpr dd
  have ad : a ≠ d := by rintro rfl; simp [K] at dk
  have bd : b ≠ d := by rintro rfl; simp [K] at dk
  refine fork_contradiction st fork hf (r.nodup_iff.mp nd) chain pb pd ad bd (var.rotate r)
    ?_ (fun _ => hd)
  obtain ⟨y, hy, fy⟩ := hole
  have miss : (occ f ∩ K.toFinset) ⊂ K.toFinset := by
    refine ⟨inter_subset_right, fun h => ?_⟩
    have t := (mem_inter.mp (h (List.mem_toFinset.mpr (r.mem_iff.mp hy)))).1
    exact mem_occ.mp t fy
  have lt := card_lt_card miss
  have eq : K.toFinset \ {b, d} = K.toFinset.erase b := by
    ext i; simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase, List.mem_toFinset]; grind
  change (occ f ∩ K.toFinset).card ≤ (K.toFinset \ {b, d}).card
  rw [eq, card_erase_of_mem (by simp [K])]
  omega

-- If all exterior sites are occupied, move one more token onto the cycle. There is still a
-- vacancy on the cycle, and now there is also one immediately outside it.
private theorem nonspanning (hG : G.Connected) (st : Stable G S) (fork : Fork G S) (hf : f ∈ S)
    (holes : ∀ g ∈ S, (occ g).card + 2 ≤ Fintype.card V)
    (cy : Cycle.Chain G.Adj L) (chain : L.IsChain G.Adj) (len : 3 ≤ L.length) (nd : L.Nodup)
    (var : Varied f L) (my : y ∈ L) (hy : f y = none) (nx : x ∉ L) : False := by
  by_cases ext : ∃ d ∉ L, f d = none
  · obtain ⟨d, dl, fd⟩ := ext
    obtain ⟨w⟩ := hG d y
    obtain ⟨g, hg, p, mp, b, bn, pb, gb, same⟩ := outer_hole st hf dl fd my w
    have vg : Varied g L := by unfold Varied; rw [List.filterMap_congr same]; exact var
    exact branch_vacant st fork hg cy len nd vg mp bn pb gb ⟨y, my, (same y my).trans hy⟩
  push Not at ext
  obtain ⟨w⟩ := hG y x
  obtain ⟨dart, _, mp, dn⟩ := w.exists_boundary_dart {i | i ∈ L} my nx
  let p := dart.fst
  let d := dart.snd
  change p ∈ L at mp
  change d ∉ L at dn
  have pd : G.Adj p d := dart.adj
  have setup : ∃ g ∈ S, g p = none ∧ Varied g L ∧ ∀ i ∉ L, g i ≠ none := by
    by_cases fp : f p = none
    · exact ⟨f, hf, fp, var, ext⟩
    obtain ⟨g, r, eg, view, out⟩ := sweep chain nd mp my fp hy
    have gp : p ∉ occ g := by simp [eg, hy]
    exact ⟨g, r.mem st hf, by simpa using gp, by unfold Varied; rw [view]; exact var,
      fun i n => by rw [out i n]; exact ext i n⟩
  obtain ⟨g, hg, gp, vg, out⟩ := setup
  let k := shift g d p
  have hk : k ∈ S := st hg pd.symm (out _ dn) gp
  have add : ∀ c ∈ L.filterMap g, c ∈ L.filterMap k := by
    intro c hc
    obtain ⟨i, hi, gi⟩ := List.mem_filterMap.mp hc
    have ip : i ≠ p := by grind
    have id : i ≠ d := fun e => dn (e ▸ hi)
    exact List.mem_filterMap.mpr ⟨i, hi, by simpa [k, swap_apply_of_ne_of_ne id ip]⟩
  obtain ⟨c, hc, e, he, ne⟩ := vg
  have vk : Varied k L := ⟨c, add c hc, e, add e he, ne⟩
  refine branch_vacant st fork hk cy len nd vk mp dn pd (by simp [k, gp]) ?_
  by_contra! no
  have sub : univ.erase d ⊆ occ k := by
    intro i hi
    rw [mem_occ]
    by_cases il : i ∈ L
    · exact no _ il
    have ip : i ≠ p := fun e => il (e.symm ▸ mp)
    simpa [k, swap_apply_of_ne_of_ne (mem_erase.mp hi).1 ip] using out i il
  have le := card_le_card sub
  rw [card_erase_of_mem (mem_univ _), card_univ] at le
  have := holes k hk
  omega

-- A varied coloring on a cycle with a vacancy forces the entire graph to be that cycle.
private theorem isolated (hG : G.Connected) (st : Stable G S) (fork : Fork G S) (hf : f ∈ S)
    (holes : ∀ g ∈ S, (occ g).card + 2 ≤ Fintype.card V)
    (cy : Cycle.Chain G.Adj L) (chain : L.IsChain G.Adj) (len : 3 ≤ L.length) (nd : L.Nodup)
    (var : Varied f L) (my : y ∈ L) (hy : f y = none) : OnlyCycle G L := by
  have span (x : V) : x ∈ L := by_contra (nonspanning hG st fork hf holes cy chain len nd var my hy)
  refine ⟨span, fun p d pd => ?_⟩
  obtain ⟨a, m, b, r, path, pb⟩ := reroot cy len (span p)
  let K := p :: a :: (m ++ [b])
  by_cases ad : a = d
  · subst d
    exact ⟨K, r, (fromRel_adj _ _ _).mpr ⟨pd.ne, Or.inl ⟨[], m ++ [b], rfl⟩⟩⟩
  by_cases bd : b = d
  · subst d
    have t : L.IsRotated (b :: p :: a :: m) :=
      r.trans (List.isRotated_concat b (p :: a :: m))
    exact ⟨_, t, (fromRel_adj _ _ _).mpr ⟨pd.ne, Or.inr ⟨[], a :: m, rfl⟩⟩⟩
  have all : K.toFinset = univ := by
    ext z; exact iff_of_true (List.mem_toFinset.mpr (r.mem_iff.mp (span z))) (mem_univ _)
  exfalso
  refine fork_contradiction st fork hf (r.nodup_iff.mp nd) path pb pd ad bd (var.rotate r) ?_
    (fun h => (h (r.mem_iff.mp (span d))).elim)
  change (occ f ∩ K.toFinset).card ≤ (K.toFinset \ {b, d}).card
  rw [all, inter_univ, card_sdiff_of_subset (subset_univ _), card_univ, card_pair bd]
  have := holes f hf
  omega

-- When the order is not varied, the direct slide over the cut has exactly the colors of
-- the sweep down the path. Consequently a failure of stability detects two distinct colors.
omit [Fintype V] in
private theorem varied_of_failure [Finite V] {U : Set (Board V)} {m : List V} (st : Stable T U)
    (hf : f ∈ U)
    (chain : (x :: (m ++ [y])).IsChain T.Adj) (nd : (x :: (m ++ [y])).Nodup)
    (hx : f x ≠ none) (hy : f y = none) (bad : shift f x y ∉ U) :
    Varied f (x :: (m ++ [y])) := by
  let _ := Fintype.ofFinite V
  let L := x :: (m ++ [y])
  obtain ⟨g, r, eg, view, out⟩ := sweep chain nd (by simp) (by simp) hx hy
  by_contra no
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists.mp hx
  have ma : a ∈ L.filterMap f := List.mem_filterMap.mpr ⟨x, List.mem_cons_self, ha.symm⟩
  have rep : L.filterMap f = List.replicate (L.filterMap f).length a :=
    List.eq_replicate_iff.mpr ⟨rfl, fun b hb => by_contra fun ne => no ⟨b, hb, a, ma, ne⟩⟩
  have eq : L.filterMap g = L.filterMap (shift f x y) := by
    refine view.trans ((show L.filterMap f = (L.filterMap f).rotate 1 by
      rw [rep, List.rotate_replicate]).trans (across nd hx hy).symm)
  have same : g = shift f x y := by
    funext z
    by_cases hz : z ∈ L
    · exact read_back eg eq _ hz
    have zx : z ≠ x := by rintro rfl; simp [L] at hz
    have zy : z ≠ y := by rintro rfl; simp [L] at hz
    rw [out z hz, shift_apply, swap_apply_of_ne_of_ne zx zy]
  exact bad (same ▸ r.mem st hf)

end CycleOrder

open CycleOrder in
/-- In a connected graph with `n` vertices and at least two holes, each realizable loop either
needs at most `3 * (n + 1) ^ 2` slides or belongs to the group generated by `Exchanges`. -/
theorem many_holes {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {B : Finset V} (hb : B.card + 2 ≤ Fintype.card V) {p : Perm B} {n} (hp : Slides G B B p n) :
    Within G B B p (3 * (Fintype.card V + 1) ^ 2) ∨ p ∈ Subgroup.closure (Exchanges G B) := by
  by_cases mem : p ∈ Subgroup.closure (Exchanges G B)
  · exact Or.inr mem
  obtain ⟨S, st, fork, size, T, le, conn, U, sub, stab, fail⟩ := obstruction hG hp mem
  unfold Stable at fail
  push Not at fail
  obtain ⟨f, hf, x, y, adj, hx, hy, bad⟩ := fail
  obtain ⟨w, hw⟩ := conn.exists_isPath x y
  have path : ∃ m, w.support = x :: (m ++ [y]) := by
    cases w with
    | nil => exact (adj.ne rfl).elim
    | cons h q => exact ⟨q.support.dropLast, by rw [q.dropLast_support_concat]; rfl⟩
  obtain ⟨m, eq⟩ := path
  have chain := w.isChain_adj_support
  have nd := hw.support_nodup
  rw [eq] at chain nd
  have len : 3 ≤ (x :: (m ++ [y])).length := by
    cases m with
    | nil => exact (bad (stab hf chain.rel hx hy)).elim
    | cons => simp
  have var := varied_of_failure stab hf chain nd hx hy bad
  have pathG := chain.imp (fun _ _ h => le h)
  have cy : Cycle.Chain G.Adj (x :: (m ++ [y])) := by
    rw [Cycle.chain_ne_nil _ (by simp), List.getLast_cons (by simp), List.getLast_append_singleton]
    exact List.isChain_cons_cons.mpr ⟨adj.symm, pathG⟩
  have only := isolated hG st fork (sub hf) (fun g h => by rw [size g h]; exact hb)
    cy pathG len nd var (by simp) hy
  exact Or.inl (pure pathG nd adj only (size f (sub hf)) (mem_occ.mpr hx) (by simp [hy]) hp)

end MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan
