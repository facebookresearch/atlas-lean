/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Unfold
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Weld
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Slots

/-!
# Reading the wires from the painted corners

The south side of the seed row separates the contacts from the outlets.
A contour entering that row either circles a filler or takes the west turn
into a seed. After inserting the switch detours, read the resulting intervals
and the eight cells of each seed in the reference permutation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse
open Block Net Switch
open scoped Classical

variable {A : Type} [DecidableEq A] (N : Net A) (i : OrientalHouseInstance)
  (S : Sewing) (mark : A × Track → S.White × Fin 4) (cut : S.White × Fin 4)
  (U : Point → ℕ × ℕ)

namespace InkTransfer

/-- For core widths one through six, the corners after marks are pre-seed.
Such corners avoid marks, ports and spurs, and their successors are pre-seed
or enter a seed at position four. -/
def PreRule (pre : ∀ w t, (Core.sewing w t).White × Fin 4 → Prop) : Prop :=
  ∀ w (_lo : 1 ≤ w) (hi : w ≤ 6) t,
    let c := (Core.sewing w t).seams.contour
    (∀ j, pre w t (c (Core.mark hi t j))) ∧
    ∀ x, pre w t x →
      (∀ j, x ≠ Core.mark hi t j ∧ x ≠ Core.port hi t j ∧ ¬Core.Spur j t x.1.val) ∧
      (pre w t (c x) ∨ ∃ j, c x = Core.seedCorner hi t j 4)

section
open Core

variable {w : ℕ} {t : Bool} (hi : w ≤ 6) (b : (sewing w t).White)

include hi in
private theorem no_spur (row : b.val.2 = -20) (used : (sewing w t).Used b 2)
    (j : Fin (2 * w)) : ¬ Spur j t b.val := by
  intro h
  have e := (leaf_used hi h 2).mp used
  simp [row] at e

-- The only way off a filler in the seed row is back to the south.
include hi in
private theorem blank_side (row : b.val.2 = -20) (off : ¬ OnTrack w b.val)
    (free : ¬ Reserved w t b.val) {d : Fin 4} (h : (sewing w t).Used b d) : d = 2 := by
  have none (p) (edge : Parent w t p b.val) : False := by
    generalize eq : b.val = q at edge
    cases edge with
    | path j k hk hl => exact off ⟨j, k + 1, by omega, hl, eq.symm⟩
    | spur j p hp =>
      unfold spurParent at eq
      split at eq
      · exact free (.inr ⟨j, by rw [eq]; exact ⟨hp.1, .inl rfl⟩⟩)
      · obtain ⟨k, hk, hl, pos⟩ := (spur hi hp).2.2
        exact off ⟨j, k, hk, hl, pos.trans eq.symm⟩
    | blank =>
      rw [eq] at row
      unfold guide at row
      split_ifs at row <;> dsimp only at row <;> omega
  have e := parent_single hi (h.2.resolve_right (none _)) (.blank _ b.property.1 free off)
  rw [guide, ite_eq_right (by omega), ite_eq_left (Or.inr row)] at e
  fin_cases d <;> simp [delta, Prod.ext_iff] at e ⊢

-- On a trunk the west side of this row is bonded to the first seed block.
private theorem seed_entry (row : b.val.2 = -20) (onPath : OnTrack w b.val) :
    ∃ j, (sewing w t).seams.contour (b, 3) = seedCorner hi t j 4 := by
  obtain ⟨j, k, hk, -, pos⟩ := onPath
  have col : b.val.1 = outlet j := by
    have h := bounds hi j
    have ht : height j ≤ 12 := by unfold height column; split_ifs <;> omega
    rw [← pos] at row ⊢
    unfold track at row ⊢
    split_ifs at row ⊢ <;> dsimp only at row ⊢ <;> omega
  have sp : Spur j t (outlet j - 1, -20) := ⟨rfl, .inl rfl⟩
  let a := leaf sp hi
  have used : (sewing w t).Used a 1 := (leaf_used hi sp 1).mpr (by simp)
  have e : (sewing w t).exchange (a, 1) = (b, 3) := by
    rw [Sewing.cross _ used]
    refine Prod.ext (Subtype.ext ?_) rfl
    simp [Sewing.other, a, leaf, delta, Prod.ext_iff, col, row]
  refine ⟨j, ?_⟩
  change (((sewing w t).exchange (b, 3)).1, finRotate 4 ((sewing w t).exchange (b, 3)).2) = _
  rw [← e, Sewing.invol]
  rfl

/-- For widths one through six, select the pre-seed corners uniformly from just
the core width and cut bit. -/
theorem core_pre : ∃ pre, PreRule pre := by
  let south (w : ℕ) (t : Bool) (x : (sewing w t).White × Fin 4) :=
    -19 ≤ x.1.val.2 ∨ (x.1.val.2 = -20 ∧ (sewing w t).Used x.1 2 ∧
      (OnTrack w x.1.val → x.2 = 3))
  refine ⟨fun w t x => south w t x ∧ ∃ hi : w ≤ 6, ∃ j,
    Orbit.ToMark (sewing w t).seams.contour (stop hi t) (j, true) x, ?_⟩
  intro w lo hi t c
  let T := sewing w t
  have step (b : T.White) (d : Fin 4) :
      c (b, d) = ((T.exchange (b, d)).1, (T.exchange (b, d)).2 + 1) := by
    change ((T.exchange (b, d)).1, finRotate 4 (T.exchange (b, d)).2) = _
    rw [finRotate_apply]
  have below (b : T.White) (d : Fin 4) (row : -19 ≤ b.val.2) : south w t (c (b, d)) := by
    rw [step]
    by_cases used : T.Used b d
    · rw [T.cross used]
      by_cases north : d = 0
      · subst d
        rcases row.eq_or_lt with eq | lt
        · exact .inr ⟨by simp [Sewing.other, delta, ← eq], T.facing _ _ used, fun _ => rfl⟩
        exact .inl (by simp [Sewing.other, delta]; omega)
      left
      change -19 ≤ (b.val + delta d).2
      fin_cases d <;> simp [delta] at north ⊢ <;> omega
    rw [T.fixed used]
    exact .inl row
  constructor
  · intro j
    refine ⟨below _ _ ?_, hi, j, first_return hi t lo j false⟩
    change -19 ≤ (track j 1).2
    rw [(ends hi j).2.1]
    split <;> simp
  rintro ⟨b, d⟩ ⟨hs, _, j, path⟩
  have ne : (b, d) ≠ stop hi t (j, true) := by
    intro h
    rw [h] at hs
    change south w t (port hi t j) at hs
    simp [south, port, block, (ends hi j).2.2] at hs
  have advance : (∀ a, (b, d) ≠ stop hi t a) ∧
      Orbit.ToMark c (stop hi t) (j, true) (c (b, d)) := by
    generalize eq : (b, d) = x at path ne ⊢
    cases path with
    | here => exact (ne rfl).elim
    | step away next => exact ⟨away, next⟩
  have free (k : Fin (2 * w)) : ¬ Spur k t b.val := by
    rcases hs with row | ⟨row, used, -⟩
    · change -19 ≤ b.val.2 at row
      rintro ⟨-, h⟩
      omega
    exact no_spur hi b row used k
  refine ⟨fun k => ⟨advance.1 (k, false), advance.1 (k, true), free k⟩, ?_⟩
  suffices south w t (c (b, d)) ∨ ∃ k, c (b, d) = seedCorner hi t k 4 from
    this.imp_left fun h => ⟨h, hi, j, advance.2⟩
  rcases hs with row | ⟨row, used, west⟩
  · exact .inl (below b d row)
  by_cases onPath : OnTrack w b.val
  · rw [show d = 3 from west onPath]
    exact .inr (seed_entry hi b row onPath)
  left
  rw [step]
  by_cases h : T.Used b d
  · have clear : ¬ Reserved w t b.val := by
      rintro (bad | ⟨k, hk⟩)
      · exact b.property.2 bad
      exact free k hk
    have hd := blank_side hi b row onPath clear h
    subst d
    rw [T.cross h]
    exact .inl (by change -19 ≤ (b.val + delta 2).2; simp [delta, show b.val.2 = -20 from row])
  rw [T.fixed h]
  exact .inr ⟨row, used, fun a => (onPath a).elim⟩

end

/-- The transported intervals, separated seed footprints and raw white paint,
including the turns at the seeds and the cut, in the physical drawing. -/
def WhiteInk : Prop :=
  let c := S.seams.contour
  let xy := S.atCorner
  let marked := Set.range mark
  let out := fun x => if x ∈ marked then x.2 else S.arrow x
  let into := fun x => if x ∈ marked then x.2 + 2 else S.arrow x
  ∃ (pre : S.White × Fin 4 → Prop) (seed : A × Track → Fin 8 → S.White × Fin 4)
    (origin : A × Track → Point) (dir : A × Track → Fin 4),
    (∀ j, pre (c (mark j))) ∧
    (∀ x, pre x → x ∉ marked ∧ x ≠ cut ∧ x ≠ c cut ∧ (∀ j k, x ≠ seed j k) ∧
      (pre (c x) ∨ ∃ j, c x = seed j 4)) ∧
    (∀ j k, xy (seed j k) = place (origin j) (dir j) (spot k) ∧ seed j k ∉ marked ∧
      seed j k ≠ cut ∧ seed j k ≠ c cut ∧
      U (xy (seed j k)) = (Paint.seed (dir j) k).encode (0, 0)) ∧
    (∀ j k l r, Neighbor (xy (seed j k)) (xy (seed l r)) → j = l) ∧
    (∀ j (k : Fin 7), c (seed j (Core.walk k.castSucc)) = seed j (Core.walk k.succ)) ∧
    (∀ j, let x := c.symm (seed j 4)
          x ∉ marked ∧ S.arrow x = dir j ∧ into (c.symm x) ≠ dir j ∧
          S.arrow (seed j 5) = dir j + 2 ∧ out (c (seed j 5)) ≠ dir j + 2) ∧
    cut ∉ marked ∧ c cut ∉ marked ∧ cut ≠ c cut ∧ S.arrow (c cut) ≠ out (c (c cut)) ∧
    U (xy cut) = (3, 0) ∧ U (xy (c cut)) = (2, code (S.arrow (c cut))) ∧
    ∀ x, x ≠ cut → x ≠ c cut → (∀ j k, x ≠ seed j k) →
      ((U (xy x)).1 % 8, (U (xy x)).2) =
        if pre x then (0, code (into (c.symm x))) else (1, code (out x))

open Net.Ports

/-- An embedding with the given seams, marks, cut, white positions and switch
spokes satisfies the routing rules if the board reads the indicated white ink
and the spokes have label six. -/
theorem routing (E : N.Embedding S.White i) (he : E.seams = S.seams) (hm : E.mark = mark)
    (hz : E.cut = cut) (white : ∀ x, pos (E.cells (.inl x)) = S.atCorner x)
    (spoke : ∀ j, let x := mark j
      pos (E.cells (.inr (.inl j))) = S.atCorner x + delta x.2 ∧
      pos (E.cells (.inr (.inr j))) = S.atCorner (S.seams.contour x) + delta x.2 ∧
      (U (pos (E.cells (.inr (.inl j))))).1 = 6 ∧ (U (pos (E.cells (.inr (.inr j))))).1 = 6)
    (read : ∀ x : Cell i, entry i x = U (pos x)) (ink : WhiteInk S mark cut U) :
    E.ports.Routing := by
  let P := E.ports
  let W := P.edges.white
  let c := S.seams.contour
  let out := fun x => if x ∈ Set.range mark then x.2 else S.arrow x
  let into := fun x => if x ∈ Set.range mark then x.2 + 2 else S.arrow x
  obtain ⟨pre, seed, origin, dir, first, next, data, apart, chain, turns, -, startFree, -, bend,
    finishInk, startInk, plain⟩ := ink
  have inj : Function.Injective W := fun _ _ e => Sum.inl.inj (E.cells.injective e)
  have fixed (x) : P.Fixed (W x) := by
    intro j
    change E.cells (.inl x) ≠ E.cells (.inr (.inl j))
    simp
  have location (x) : pos (W x) = S.atCorner x := white x
  have label (x) : entry i (W x) = U (S.atCorner x) := by rw [read, location]
  have start : P.start = W (c cut) := by
    change W (E.seams.contour E.cut) = _
    rw [he, hz]
  have finish : P.finish = W cut := congrArg W hz
  have along (x) (h : x ∉ Set.range mark) : P.base (W x) = W (c x) := by
    have free (j) : x ≠ E.mark j := by rw [hm]; exact fun e => h ⟨j, e.symm⟩
    refine (P.edges.along x free).trans (congrArg W ?_)
    change E.seams.contour x = _
    rw [he]
  have leave (j) : P.base (P.edges.send j) = W (c (mark j)) := by
    refine (P.edges.leave j).trans (congrArg W ?_)
    change E.seams.contour (E.mark j) = _
    rw [he, hm]
  have digits (j) : role (P.edges.send j) = 6 ∧ role (P.edges.recv j) = 6 := by
    obtain ⟨-, -, a, b⟩ := spoke j
    change role (E.cells (.inr (.inr j))) = 6 ∧ role (E.cells (.inr (.inl j))) = 6
    rw [role, role, read, read, a, b]
    exact ⟨rfl, rfl⟩
  -- A marked edge is replaced by a pair of spokes, so the directions on
  -- departure and arrival are opposite there rather than equal.
  have direct (x) : MovesInDirection (W x) (W (c x)) (code (S.arrow x)) := by
    rw [moves, location, location]
    exact S.next_corner x
  have departure (x) : MovesInDirection (W x) (P.base (W x)) (code (out x)) := by
    by_cases h : x ∈ Set.range mark
    · rw [show out x = x.2 from ite_eq_left h]
      obtain ⟨j, rfl⟩ := h
      have e : P.base (W (mark j)) = P.edges.recv j := by
        rw [← hm]; exact P.edges.enter j
      rw [moves, e, location]
      exact (spoke j).1
    rw [along x h, show out x = S.arrow x from ite_eq_right h]
    exact direct x
  have arrival (x) : MovesInDirection (P.base.symm (W x)) (W x) (code (into (c.symm x))) := by
    obtain ⟨y, rfl⟩ := c.surjective x
    rw [Equiv.symm_apply_apply]
    by_cases h : y ∈ Set.range mark
    · rw [show into y = y.2 + 2 from ite_eq_left h]
      obtain ⟨j, rfl⟩ := h
      rw [P.base.symm_apply_eq.mpr (leave j).symm]
      have m : MovesInDirection (W (c (mark j))) (P.edges.send j) (code (mark j).2) := by
        rw [moves, location]
        exact (spoke j).2.1
      rw [← (by decide : ∀ d : Fin 4, back (code d) = Block.code (d + 2)) (mark j).2]
      exact m.rev
    rw [P.base.symm_apply_eq.mpr (along y h).symm, show into y = S.arrow y from ite_eq_right h]
    exact direct y
  let ordinary := fun x => x ≠ cut ∧ x ≠ c cut ∧ ∀ j k, x ≠ seed j k
  have paint (x) (hx : ordinary x) : (role (W x), (entry i (W x)).2) =
      if pre x then (0, code (into (c.symm x))) else (1, code (out x)) := by
    rw [role, label]
    exact plain x hx.1 hx.2.1 hx.2.2
  have preInk (x) (h : pre x) : role (W x) = 0 ∧ (entry i (W x)).2 = code (into (c.symm x)) := by
    obtain ⟨-, a, b, d, -⟩ := next x h
    exact Prod.mk.inj ((paint x ⟨a, b, d⟩).trans (ite_eq_left h))
  have seedInk (j k) : entry i (W (seed j k)) = (Paint.seed (dir j) k).encode (0, 0) :=
    (label _).trans (data j k).2.2.2.2
  have seedRole (j k) : 4 ≤ role (W (seed j k)) ∧ role (W (seed j k)) ≤ 5 := by
    rw [role, seedInk, Paint.encode]
    split <;> norm_num
  have classify (z) : (role z ≤ 1 ∧ ∃ x, z = W x ∧ ordinary x) ∨
      (4 ≤ role z ∧ role z ≤ 5 ∧ ∃ j k, z = W (seed j k)) ∨
      (role z = 2 ∧ z = P.start) ∨ (role z = 3 ∧ z = P.finish) ∨
      role z = 6 ∧ ∃ j, z = P.edges.recv j ∨ z = P.edges.send j := by
    rcases P.edges.total z with ⟨x, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · change (role (W x) ≤ 1 ∧ _) ∨ _
      by_cases e : x = cut
      · subst x
        exact .inr (.inr (.inr (.inl ⟨by rw [role, label, finishInk]; rfl, finish.symm⟩)))
      by_cases a : x = c cut
      · subst x
        exact .inr (.inr (.inl ⟨by rw [role, label, startInk]; rfl, start.symm⟩))
      by_cases hs : ∃ j k, x = seed j k
      · obtain ⟨j, k, rfl⟩ := hs
        exact .inr (.inl ⟨(seedRole j k).1, (seedRole j k).2, j, k, rfl⟩)
      have hx : ordinary x := ⟨e, a, fun j k heq => hs ⟨j, k, heq⟩⟩
      refine .inl ⟨?_, x, rfl, hx⟩
      have val := paint x hx
      split at val <;> simp [(Prod.mk.inj val).1]
    · exact .inr (.inr (.inr (.inr ⟨(digits j).2, j, .inl rfl⟩)))
    · exact .inr (.inr (.inr (.inr ⟨(digits j).1, j, .inr rfl⟩)))
  have wire (z) (h : role z ≤ 1) : ∃ x, z = W x ∧ ordinary x := by
    rcases classify z with ⟨-, hw⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩
    · exact hw
    all_goals omega
  -- Every equal-label neighbor of a seed cell lies in that same footprint.
  have sites (j) : ∃ q : Site P, q.t.f = W (seed j 4) ∧ q.t.g = W (seed j 5) ∧
      ∀ k, q.Contains (W (seed j k)) := by
    let F : Footprint i := {
      origin := origin j
      dir := dir j
      atCell := fun k => W (seed j k)
      position := fun k => (location _).trans (data j k).1
      marked := fun k => seedInk j k
      internal := by
        intro k
        have coord : Function.Injective (@coords i) := fun _ _ h =>
          Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
        obtain ⟨-, -, a, b, -⟩ := data j k
        rw [← P.first, ← P.last, start, finish]
        exact ⟨fun h => b (inj (coord h)), fun h => a (inj (coord h))⟩
      alone := by
        intro k y d m e
        have eq : role (W (seed j k)) = role y := congrArg (· % 8) e
        have bounds := seedRole j k
        rcases classify y with ⟨a, -⟩ | ⟨-, -, l, r, rfl⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩
        · omega
        · have near := adjacent.mp ⟨d, m⟩
          rw [location, location] at near
          exact ⟨r, by rw [apart j k l r near]⟩
        all_goals omega }
    obtain ⟨free, enter, -, exitDir, -⟩ := turns j
    have prev : P.base.symm (W (seed j 4)) = W (c.symm (seed j 4)) := by
      rw [Equiv.symm_apply_eq, along _ free, Equiv.apply_symm_apply]
    have link (k : Fin 7) : P.base (W (seed j (Core.walk k.castSucc))) =
        W (seed j (Core.walk k.succ)) := by rw [along _ (data j _).2.1, chain]
    let q : Site P := {
      u := frame (dir j)
      t := F.seed
      enter := by
        change MovesInDirection (P.base.symm (W (seed j 4))) (W (seed j 4)) (code (dir j))
        rw [prev, ← enter]
        simpa only [Equiv.apply_symm_apply] using direct (c.symm (seed j 4))
      chain := ⟨link 0, link 1, link 2, link 3, link 4, link 5, link 6⟩
      leave := by
        change MovesInDirection (W (seed j 5)) (P.base (W (seed j 5))) (code (dir j + 2))
        rw [along _ (data j 5).2.1, ← exitDir]
        exact direct _
      fixed := ⟨by change P.Fixed (P.base.symm (W (seed j 4))); rw [prev]; exact fixed _,
        fixed _, fixed _, fixed _, fixed _, fixed _, fixed _, fixed _, fixed _⟩ }
    refine ⟨q, rfl, rfl, fun k => ?_⟩
    fin_cases k <;> simp [Site.Contains, q, F, Footprint.seed]
  have unique : Function.Injective Block.code := by unfold Function.Injective; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, digits⟩
  · change MovesInDirection P.start (P.base P.start) (entry i P.start).2
    rw [start, along _ startFree, label, startInk]
    exact direct _
  · change (entry i P.finish).2 = 0
    rw [finish, label, finishInk]
  · intro j
    rw [leave]
    exact (preInk _ (first j)).1
  · intro z hz
    obtain ⟨x, rfl, hx⟩ := wire z (by omega)
    have hp : pre x := by
      by_contra no
      have eq := (paint x hx).trans (ite_eq_right no)
      exact Nat.zero_ne_one (hz.symm.trans (Prod.mk.inj eq).1)
    obtain ⟨free, -, -, -, cont⟩ := next x hp
    rw [(preInk x hp).2]
    refine ⟨arrival x, ?_⟩
    rw [along x free]
    rcases cont with h | ⟨j, h⟩
    · exact .inl (preInk _ h).1
    obtain ⟨q, eq, -⟩ := sites j
    refine .inr ⟨⟨q, by rw [eq, h]⟩, fun m => ?_⟩
    obtain ⟨-, fwd, turn, -⟩ := turns j
    have prev : c.symm (seed j 4) = x := c.symm_apply_eq.mpr h.symm
    rw [prev] at fwd turn
    exact turn ((unique (m.code (direct x))).trans fwd)
  · intro z hz
    obtain ⟨x, rfl, hx⟩ := wire z (by omega)
    obtain ⟨p, rfl⟩ := c.surjective x
    have post : ¬ pre (c p) := fun h => Nat.zero_ne_one ((preInk _ h).1.symm.trans hz)
    have free : p ∉ Set.range mark := by rintro ⟨j, rfl⟩; exact post (first j)
    rw [(Prod.mk.inj ((paint _ hx).trans (ite_eq_right post))).2]
    refine ⟨departure _, ?_⟩
    rw [P.base.symm_apply_eq.mpr (along p free).symm]
    have turn (e : S.arrow p ≠ out (c p)) : ¬ MovesInDirection (W p) (W (c p)) (code (out (c p))) :=
      fun m => e (unique ((direct p).code m))
    by_cases initial : p = c cut
    · subst p
      exact .inr ⟨.inl start.symm, turn bend⟩
    by_cases hs : ∃ j k, p = seed j k
    · obtain ⟨j, k, rfl⟩ := hs
      rcases (by decide : ∀ k : Fin 8, k = 5 ∨ ∃ a : Fin 7, k = Core.walk a.castSucc) k with
        rfl | ⟨a, rfl⟩
      · obtain ⟨q, -, eq, -⟩ := sites j
        obtain ⟨-, -, -, dir5, next5⟩ := turns j
        exact .inr ⟨.inr ⟨q, eq.symm⟩, turn (by rw [dir5]; exact next5.symm)⟩
      exact (hx.2.2 j _ (chain j a)).elim
    have hp : ordinary p := ⟨fun e => hx.2.1 (congrArg c e), initial, fun j k e => hs ⟨j, k, e⟩⟩
    have no : ¬ pre p := by
      intro h
      rcases (next p h).2.2.2.2 with h | ⟨j, e⟩
      · exact post h
      exact hx.2.2 j 4 e
    exact .inl (Prod.mk.inj ((paint p hp).trans (ite_eq_right no))).1
  · intro z hf hn hs he
    rcases classify z with ⟨a, -⟩ | ⟨-, -, j, k, rfl⟩ | ⟨-, a⟩ | ⟨-, a⟩ | ⟨-, j, e⟩
    · omega
    · obtain ⟨q, -, -, cover⟩ := sites j
      exact .inr (.inr ⟨q, cover k⟩)
    · exact (hs a).elim
    · exact (he a).elim
    exact (e.elim (hf j) (hn j)).elim

end InkTransfer

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
