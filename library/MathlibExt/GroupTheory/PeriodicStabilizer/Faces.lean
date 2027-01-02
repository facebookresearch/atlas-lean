/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Tiles

/-!
# Ordinary faces in a minimal diagram

A bigon on its own cannot have a single marked vertex or two marks of different
values when both twist maps are injective and the action is compatible. For
cyclically closed square readings, a bigon sharing an edge with another face can
be absorbed into it. Thus every remaining face is a square. Choose one bare
reading and one system of twists per square, consistently across all its darts.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open Equiv Equiv.Perm MulOpposite

variable {D G H C L : Type*} [Group G] [Group H] {j : Bool → H →* G}
  {S : Bool → G → G → G → G → Prop} {F J : Perm D} {s : Finset D} {a b x : D}
  {t : D → Bool} {w : D → G} [Finite D] [MulAction Gᵐᵒᵖ C] {p : D → C} {v : Bool → C → L}

private theorem rooted (h : Minimal (Tile j S) v s F J t p w) (rot : Rotates S) (ha : a ∈ s) :
    ∃ xs, Circuit F a xs ∧ Tile j S (t a) (w a) (xs.map w) := by
  obtain ⟨d, l, c, e, r⟩ := h.tiles a ha
  have hd := face_mem h.face ha e
  obtain ⟨n, rfl⟩ := e.symm.exists_nat_pow_eq
  clear e ha
  induction n with
  | zero => simpa using (show ∃ xs, Circuit F d xs ∧ Tile j S (t d) (w d) (xs.map w)
      from ⟨l, c, r⟩)
  | succ n ih =>
    obtain ⟨_ | ⟨x, xs⟩, k, u⟩ := ih
    · exact (u.nonempty rfl).elim
    have fx : F ((F ^ n) d) = x := k.route.1
    have hn := face_mem h.face hd ((SameCycle.refl F d).pow_right (n := n))
    have tx : t x = !(t ((F ^ n) d)) := Bool.eq_not_of_ne (fx ▸ h.faceType _ hn)
    rw [pow_succ', Perm.mul_apply, fx]
    refine ⟨xs ++ [(F ^ n) d], k.rotate (xs := []), ?_⟩
    rw [tx, List.map_append, List.map_singleton]
    exact Tile.turn rot (by simpa only [List.map_cons] using u)

omit [Finite D] in
private theorem isolated (h : Diagram s F J t p (values v t p) w)
    (ok : Compatible j S v) (inj : ∀ i, Function.Injective (j i))
    (ha : a ∈ s) (c : Circuit F a [x]) (hj : J a = x)
    {g : H} (ea : w a = j (t a) g) (ex : w x = (j (!(t a)) g)⁻¹) : False := by
  classical
  have ax : F a = x := c.route.1
  have xa : F x = a := c.route.2
  have hx : x ∈ s := ax ▸ (h.face a).mpr ha
  have ja : J x = a := hj ▸ h.paired a ha
  have neq : a ≠ x := fun e => c.nodup.notMem (by simp [e])
  have fa : (F * J) a = a := by rw [Perm.mul_apply, hj, xa]
  have fx : (F * J) x = x := by rw [Perm.mul_apply, ja, ax]
  have eq := h.toSphere.pair ha ax xa hj ja
  have ng : g ≠ 1 := by
    intro eg
    obtain ⟨d, hd, m⟩ := h.bad.present
    rw [eq, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact m ((balanced_fixed fa).mpr (by simp [ea, eg]))
    exact m ((balanced_fixed fx).mpr (by simp [ex, eg]))
  have ne (i) : j i g ≠ 1 := fun e => ng (inj i (e.trans (map_one _).symm))
  have ma : marked (F * J) w a := fun e => ne _ (ea.symm.trans ((balanced_fixed fa).mp e))
  have mx : marked (F * J) w x := fun e =>
    ne _ (inv_eq_one.mp (ex.symm.trans ((balanced_fixed fx).mp e)))
  have pc : p x = p a := hj ▸ h.matchColor a ha
  have tc : t x = !(t a) := Bool.eq_not_of_ne (ax ▸ h.faceType a ha)
  have fixed := h.step x hx
  rw [xa, ea, pc] at fixed
  have ev : values v t p a = values v t p x := by
    rw [values, values, pc, tc]
    exact ok.bridge _ _ ng _ fixed
  exact neq (SameCycle.eq_of_left (h.bad.apart a ha ma x hx mx ev) fa)

private theorem no_bigon (h : Minimal (Tile j S) v s F J t p w)
    (ok : Compatible j S v) (inj : ∀ i, Function.Injective (j i)) (rot : Rotates S)
    (ha : a ∈ s) (c : Circuit F a [x])
    {g : H} (ea : w a = j (t a) g) (ex : w x = (j (!(t a)) g)⁻¹) : False := by
  have hb := (h.partner _).mpr ha
  obtain ⟨_ | ⟨y, ys⟩, k, u⟩ := rooted h rot hb
  · exact (u.nonempty rfl).elim
  have tx : t x = !(t a) := Bool.eq_not_of_ne (c.route.1 ▸ h.faceType a ha)
  have tb := Bool.eq_not_of_ne (h.partnerType a ha)
  have e : F.SameCycle a (J a) := by
    apply h.same_face ha rfl c k
    apply Mosaic.tile
    have q := Tile.retwist (l := ys.map w) (y := w y) u g⁻¹
    rw [tx, ea, ex]
    simpa [tb] using q
  have hj : J a = x := by
    have ne : J a ≠ a := fun e => h.partnerType a ha (congrArg t e)
    simpa [ne] using c.mem_iff.mpr e
  exact isolated h.toDiagram ok inj ha c hj ea ex

/-- In a finite minimal diagram with injective twist maps, a compatible action and
cyclically closed square readings, every selected dart begins a square reading. -/
theorem Minimal.square (h : Minimal (Tile j S) v s F J t p w)
    (ok : Compatible j S v) (inj : ∀ i, Function.Injective (j i)) (rot : Rotates S)
    (ha : a ∈ s) :
    ∃ b c d, Circuit F a [b, c, d] ∧
    ∃ x y z r g k m n, S (t a) x y z r ∧
      w a = twist j (t a) n x g ∧ w b = twist j (!(t a)) g y k ∧
      w c = twist j (t a) k z m ∧ w d = twist j (!(t a)) m r n := by
  obtain ⟨l, c, u⟩ := rooted h rot ha
  generalize ex : w a = X, el : l.map w = L' at u
  cases u with
  | two g =>
    obtain ⟨b, bs, rfl, eb, eb'⟩ := List.map_eq_cons_iff.mp el
    obtain rfl := List.map_eq_nil_iff.mp eb'
    exact (no_bigon h ok inj rot ha c ex eb).elim
  | @four x y z r sq g k m n =>
    obtain ⟨b, bs, rfl, eb, eb'⟩ := List.map_eq_cons_iff.mp el
    obtain ⟨e, es, rfl, ee, ee'⟩ := List.map_eq_cons_iff.mp eb'
    obtain ⟨d, ds, rfl, ed, ed'⟩ := List.map_eq_cons_iff.mp ee'
    obtain rfl := List.map_eq_nil_iff.mp ed'
    exact ⟨b, e, d, c, x, y, z, r, g, k, m, n, sq, rfl, eb, ee, ed⟩

/-- Each selected dart starts a four-cycle with an allowed bare reading and
the turn at its successor has the prescribed twists. The same functions `r`
and `g` supply the bare labels and outgoing twists for every selected dart. -/
structure Squares (j : Bool → H →* G) (S : Bool → G → G → G → G → Prop)
    (s : Finset D) (F : Perm D) (t : D → Bool) (w r : D → G) (g : D → H) : Prop where
  /-- Each selected dart starts a four-cycle. -/
  cycle : ∀ a ∈ s, Circuit F a [F a, F (F a), F (F (F a))]
  /-- Each selected dart starts an allowed bare square reading. -/
  bare : ∀ a ∈ s, S (t a) (r a) (r (F a)) (r (F (F a))) (r (F (F (F a))))
  /-- The turn after a selected dart has the prescribed twists on both sides. -/
  label : ∀ a ∈ s, w (F a) = twist j (t (F a)) (g a) (r (F a)) (g (F a))

private theorem local_square (h : Minimal (Tile j S) v s F J t p w)
    (ok : Compatible j S v) (inj : ∀ i, Function.Injective (j i)) (rot : Rotates S)
    (ha : a ∈ s) :
    ∃ (r : D → G) (g : D → H), ∀ e, F.SameCycle a e →
      S (t e) (r e) (r (F e)) (r (F (F e))) (r (F (F (F e)))) ∧
        w (F e) = twist j (t (F e)) (g e) (r (F e)) (g (F e)) := by
  classical
  obtain ⟨b, c, d, cir, x, y, z, u, k, l, m, n, sq, ea, eb, ec, ed⟩ := h.square ok inj rot ha
  have fab : F a = b := cir.route.1
  have fbc : F b = c := cir.route.2.1
  have fcd : F c = d := cir.route.2.2.1
  have fda : F d = a := cir.route.2.2.2
  have hb := (h.face _).mpr ha
  rw [fab] at hb
  have hc := (h.face _).mpr hb
  rw [fbc] at hc
  have tb : t b = !(t a) := Bool.eq_not_of_ne (fab ▸ h.faceType a ha)
  have tc : t c = t a := by
    simpa [tb, fbc] using Bool.eq_not_of_ne (h.faceType b hb)
  have td : t d = !(t a) := by
    simpa [tc, fcd] using Bool.eq_not_of_ne (h.faceType c hc)
  have nd := cir.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd, _⟩ := nd
  let r (e) := if e = a then x else if e = b then y else if e = c then z else u
  let g (e) := if e = a then k else if e = b then l else if e = c then m else n
  refine ⟨r, g, ?_⟩
  have sq' : S (t a) z u x y := by simpa using rot (rot sq)
  intro e he
  have mem := cir.mem_iff.mpr he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;>
    simp [r, g, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd,
      fab, fbc, fcd, fda,
      tb, tc, td, ea, eb, ec, ed, sq, rot sq, sq', rot sq']

/-- Choose a coherent set of bare labels and side twists on all faces
under the hypotheses of `Minimal.square`. -/
theorem Minimal.squares (h : Minimal (Tile j S) v s F J t p w)
    (ok : Compatible j S v) (inj : ∀ i, Function.Injective (j i)) (rot : Rotates S) :
    ∃ r g, Squares j S s F t w r g := by
  classical
  let rep (a : D) := (Quotient.mk (SameCycle.setoid F) a).out
  have rel (a : D) : F.SameCycle (rep a) a :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (SameCycle.setoid F) a))
  have step (a : D) : rep (F a) = rep a :=
    congrArg Quotient.out (Quotient.sound ((SameCycle.refl F a).apply_left))
  have ex (a : D) : ∃ (r : D → G) (g : D → H), ∀ e, a ∈ s → F.SameCycle a e →
      S (t e) (r e) (r (F e)) (r (F (F e))) (r (F (F (F e)))) ∧
        w (F e) = twist j (t (F e)) (g e) (r (F e)) (g (F e)) := by
    by_cases ha : a ∈ s
    · obtain ⟨r, g, k⟩ := local_square h ok inj rot ha
      exact ⟨r, g, fun e _ => k e⟩
    exact ⟨fun _ => 1, fun _ => 1, fun _ u => (ha u).elim⟩
  choose r g k using ex
  have here (a) (ha : a ∈ s) := k (rep a) a (face_mem h.face ha (rel a).symm) (rel a)
  refine ⟨fun a => r (rep a) a, fun a => g (rep a) a, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, c, d, cir, _⟩ := h.square ok inj rot ha
    rw [show F a = b from cir.route.1, show F b = c from cir.route.2.1,
      show F c = d from cir.route.2.2.1]
    exact cir
  · intro a ha
    simpa only [step] using (here a ha).1
  intro a ha
  simpa only [step] using (here a ha).2

end MathlibExt.GroupTheory.PeriodicStabilizer
