/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.TernaryRows
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

/-!
# Ternary labels in a neighbourhood of a 3-transposition
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal

variable {G : Type} [Group G] {D : Set G} {e : G}

private def R (x y : G) := x * y * x⁻¹

private def apart (x y : G) := Commute x y ∧ x ≠ y

open Classical in
private noncomputable def colour (e x t : G) : ZMod 3 :=
  if apart x t then 0 else if apart (R e x) t then -1 else 1

private def near (D : Set G) (e : G) := {x | x ∈ D ∧ ¬ apart e x}

private noncomputable def J (D : Set G) (e : G) (x t : near D e) := colour e x t

private lemma along {x y : G} (c : Commute x y) : R x y = y := by
  rw [R, c.eq, mul_inv_cancel_right]

private lemma reflect (g x y : G) : R g (R x y) = R (R g x) (R g y) := by
  simp [R, mul_assoc]

private lemma sym_apart (x y : G) : apart x y ↔ apart y x :=
  ⟨fun c => ⟨c.1.symm, c.2.symm⟩, fun c => ⟨c.1.symm, c.2.symm⟩⟩

private lemma shift_apart (g x y : G) : apart (R g x) (R g y) ↔ apart x y := by
  change apart (MulAut.conj g x) (MulAut.conj g y) ↔ _
  simp only [apart, Commute, SemiconjBy, ← map_mul, ne_eq, EmbeddingLike.apply_eq_iff_eq]

private lemma colour_zero (e x t : G) : colour e x t = 0 ↔ apart x t := by
  classical
  unfold colour
  split_ifs <;> simp_all

private lemma colour_one (e x t : G) : colour e x t = 1 ↔ ¬ apart x t ∧ ¬ apart (R e x) t := by
  classical
  unfold colour
  split_ifs <;> simp_all [show (-1 : ZMod 3) ≠ 1 by decide]

private structure Space (D : Set G) (e : G) : Prop where
  mem : e ∈ D
  stable : ∀ g, ∀ x ∈ D, R g x ∈ D
  sq : ∀ x ∈ D, x ^ 2 = 1
  exchange : ∀ x ∈ D, ∀ y ∈ D, ¬ Commute x y → R x y = R y x
  separate : ∀ x ∈ D, ∀ y ∈ D, (∀ t ∈ D, apart x t ↔ apart y t) → x = y
  moves : ∀ z ∈ D, ∃ x ∈ near D e, ¬ Commute x z
  parity : ∀ x ∈ near D e, ∀ y ∈ near D e, ¬ Commute x y →
    ∀ t ∈ near D e, apart (R x y) t ↔ colour e x t = -colour e x y * colour e y t

namespace Space

variable (s : Space D e)
include s

private lemma twice {x : G} (hx : x ∈ D) (t : G) : R x (R x t) = t := by
  change MulAut.conj x (MulAut.conj x t) = t
  rw [← MulAut.mul_apply, ← map_mul, ← pow_two, s.sq _ hx, map_one]
  rfl

private lemma near_map {z : G} (c : Commute z e) {t : G} (ht : t ∈ near D e) :
    R z t ∈ near D e := by
  refine ⟨s.stable _ _ ht.1, ?_⟩
  have q := shift_apart z e t
  rw [along c] at q
  exact mt q.mp ht.2

private lemma colour_sym {x y : G} (_hx : x ∈ near D e) (_hy : y ∈ near D e) :
    colour e x y = colour e y x := by
  classical
  have eq : apart (R e x) y ↔ apart (R e y) x := by
    rw [← shift_apart e (R e x) y, s.twice s.mem, sym_apart]
  simp only [colour, sym_apart x y, eq]

private lemma diagonal {x : G} (hx : x ∈ near D e) : colour e x x = 1 := by
  rw [colour_one]
  refine ⟨fun a => a.2 rfl, fun h => ?_⟩
  by_cases c : Commute e x
  · exact h.2 (along c)
  have m := h.1
  rw [s.exchange _ s.mem _ hx.1 c] at m
  have q := m.map (MulAut.conj x)
  change Commute (R x (R x e)) (R x x) at q
  rw [s.twice hx.1, along (Commute.refl _)] at q
  exact c q

omit s in
private lemma base {x : G} (hx : x ∈ near D e) : colour e e x = 1 := by
  rw [colour_one, along (Commute.refl _)]
  exact ⟨hx.2, hx.2⟩

private lemma dual {x y : G} (hx : x ∈ near D e) (hy : y ∈ near D e) :
    colour e (R e x) y = -1 - colour e x y := by
  classical
  have excl (a : apart x y) (b : apart (R e x) y) : False := by
    by_cases c : Commute e x
    · exact hx.2 ⟨c, fun h => hy.2 (h.symm ▸ a)⟩
    rw [s.exchange _ s.mem _ hx.1 c] at b
    have m := b.1.map (MulAut.conj x)
    change Commute (R x (R x e)) (R x y) at m
    rw [s.twice hx.1, along a.1] at m
    by_cases eq : e = y
    · exact c (eq.symm ▸ a.1.symm)
    exact hy.2 ⟨m, eq⟩
  simp only [colour, s.twice s.mem]
  split_ifs with a b c <;> first | decide | exact (excl b a).elim

private lemma far_label {x y : G} (hx : x ∈ near D e) (_hy : y ∈ near D e)
    (c : ¬ Commute x y) : apart e (R x y) ↔ colour e x y = -1 := by
  classical
  have eq : apart e (R x y) ↔ apart (R e x) y := by
    rw [← shift_apart x e (R x y), s.twice hx.1]
    by_cases m : Commute e x
    · have ex : e = x := by by_contra ne; exact hx.2 ⟨m, ne⟩
      subst x; rfl
    rw [s.exchange _ s.mem _ hx.1 m]
  rw [eq]
  have n : ¬ apart x y := fun h => c h.1
  simp only [colour, ite_eq_right n]
  split_ifs <;> simp_all [show (1 : ZMod 3) ≠ -1 by decide]

private lemma inside {x y : G} (hx : x ∈ near D e) (hy : y ∈ near D e) (c : ¬ Commute x y)
    (hz : R x y ∈ near D e) (t : G) (ht : t ∈ near D e) :
    colour e (R x y) t = -colour e x t - colour e y t := by
  have xy := (colour_one e x y).mpr ⟨fun m => c m.1, by
    intro m
    have q : apart e (R x y) := by
      rw [s.far_label hx hy c]
      classical
      rw [colour, ite_eq_right (fun h => c h.1), ite_eq_left m]
    exact hz.2 q⟩
  have test (u : G) (hu : u ∈ near D e) : colour e (R x y) u = 0 ↔
      colour e x u = -1 * colour e y u := by
    rw [colour_zero, s.parity x hx y hy c u hu, xy]
  have q := test (R e t) (s.near_map (Commute.refl _) ht)
  have d (a : G) (ha : a ∈ near D e) : colour e a (R e t) = -1 - colour e a t := by
    rw [s.colour_sym ha (s.near_map (Commute.refl _) ht), s.dual ht ha, s.colour_sym ht ha]
  rw [d _ hz, d _ hx, d _ hy] at q
  exact (show ∀ a b z : ZMod 3, (z = 0 ↔ a = -1 * b) →
    (-1 - z = 0 ↔ -1 - a = -1 * (-1 - b)) → z = -a - b by decide) _ _ _ (test t ht) q

private lemma third_back {x y : G} (hx : x ∈ D) (hy : y ∈ D) (c : ¬ Commute x y) :
    R (R x y) x = y := by
  have q := reflect x y x
  rw [along (Commute.refl x), s.exchange y hy x hx (fun h => c h.symm), s.twice hx] at q
  exact q.symm

private lemma conjugate_moves {x y : G} (hx : x ∈ D) (_hy : y ∈ D) (c : ¬ Commute x y) :
    ¬ Commute x (R x y) := by
  intro h
  have eq := along h
  rw [s.twice hx] at eq
  exact c (mul_inv_eq_iff_eq_mul.mp eq.symm)

omit s in
private lemma fixed_iff (g t : G) : R g t = t ↔ Commute g t :=
  ⟨fun h => mul_inv_eq_iff_eq_mul.mp h, along⟩

private lemma detect {z : G} (hz : z ∈ D) (far : apart e z)
    {x : G} (hx : x ∈ near D e) (m : ¬ Commute z x) {t : G} (ht : t ∈ near D e) :
    colour e x t = colour e (R z x) t ↔ Commute z t := by
  have hy := s.near_map far.1.symm hx
  have n : ¬ Commute x (R z x) := by
    rw [s.exchange _ hz _ hx.1 m]
    exact s.conjugate_moves hx.1 hz (fun c => m c.symm)
  have eq : R x (R z x) = z := by rw [s.exchange _ hz _ hx.1 m, s.twice hx.1]
  have sign := (s.far_label hx hy n).mp (by rwa [eq])
  have q := s.parity x hx _ hy n t ht
  rw [eq, sign, neg_neg, one_mul] at q
  have ne : z ≠ t := fun h => ht.2 (h ▸ far)
  exact q.symm.trans (and_iff_left ne)

private lemma inject : Function.Injective (J D e) := by
  intro x y eq
  apply Subtype.ext
  apply s.separate _ x.property.1 _ y.property.1
  intro t ht
  have same (u : G) (hu : u ∈ near D e) : colour e u x = colour e u y := by
    rw [s.colour_sym hu x.property, s.colour_sym hu y.property]
    exact congrFun eq ⟨u, hu⟩
  by_cases far : apart e t
  · obtain ⟨u, hu, nc⟩ := s.moves _ ht
    have n := fun (c : Commute t u) => nc c.symm
    have nx : x.val ≠ t := fun e => x.property.2 (e.symm ▸ far)
    have ny : y.val ≠ t := fun e => y.property.2 (e.symm ▸ far)
    rw [apart, apart, and_iff_left nx, and_iff_left ny]
    have sub : Commute t x.val ↔ Commute t y.val := by
      rw [← s.detect ht far hu n x.property, ← s.detect ht far hu n y.property,
        same _ hu, same _ (s.near_map far.1.symm hu)]
    exact ⟨fun h => (sub.mp h.symm).symm, fun h => (sub.mpr h.symm).symm⟩
  rw [sym_apart, sym_apart y.val, ← colour_zero e, ← colour_zero e, same t ⟨ht, far⟩]

private lemma add {x y : G} (hx : x ∈ near D e) (hy : y ∈ near D e) (c : colour e x y = 1) :
    ∃ w ∈ near D e, ∀ t ∈ near D e, colour e w t = -colour e x t - colour e y t := by
  by_cases comm : Commute x y
  · have eq : x = y := by
      by_contra ne
      exact ((colour_one _ _ _).mp c).1 ⟨comm, ne⟩
    subst y
    exact ⟨x, hx, fun t _ => (show ∀ z : ZMod 3, z = -z - z by decide) _⟩
  have mem : R x y ∈ near D e :=
    ⟨s.stable _ _ hy.1, fun h => (by decide : (1 : ZMod 3) ≠ -1)
      (c.symm.trans ((s.far_label hx hy comm).mp h))⟩
  exact ⟨_, mem, s.inside hx hy comm mem⟩

private lemma finite (a b : G) (ha : a ∈ near D e) (hb : b ∈ near D e)
    (ab : colour e a b = 1) (na : a ≠ e) (nb : b ≠ e) (ne : a ≠ b) (nf : R e a ≠ b)
    (S : Set G) (fs : S.Finite) (sub : S ⊆ near D e)
    (gen : ∀ W : Set G, S ⊆ W → (∀ x ∈ S, ∀ y ∈ W, R x y ∈ W) → D ⊆ W) :
    D.Finite := by
  let U := {x : D | x.val ∈ near D e}
  let r (x y : D) : D := ⟨R x y, s.stable _ _ y.property⟩
  let inc (x : U) : near D e := ⟨x.val.val, x.property⟩
  let lift (x : G) (h : x ∈ near D e) : U := ⟨⟨x, h.1⟩, h⟩
  let j (x y : U) := colour e (inc x) (inc y)
  let flip (x : U) := lift _ (s.near_map (Commute.refl e) x.property)
  let T := (fun x : U => x.val.val) ⁻¹' S
  have inj : Function.Injective (fun x : U => x.val.val) := fun _ _ h =>
    Subtype.ext (Subtype.ext h)
  have ji : Function.Injective j := by
    intro x y h
    apply inj
    have same : J D e (inc x) = J D e (inc y) := by
      funext t
      exact congrFun h (lift t t.property)
    exact congrArg (fun z : near D e => z.val) (s.inject same)
  have em : e ∈ near D e := ⟨s.mem, fun q => q.2 rfl⟩
  refine finiteOfTernaryRows U r j flip (fun x t => s.colour_sym x.property t.property)
    (fun x => s.diagonal x.property) (fun x t => s.dual x.property t.property) ?_ ji
    (e := lift e em) (a := lift _ ha) (b := lift _ hb) (fun t => base t.property) ab
    (fun h => na (congrArg (fun x : U => x.val.val) h))
    (fun h => nb (congrArg (fun x : U => x.val.val) h))
    (fun h => ne (congrArg (fun x : U => x.val.val) h))
    (fun h => nf (congrArg (fun x : U => x.val.val) h)) ?_ ?_ T (fs.preimage inj.injOn) ?_
  · intro x y h
    obtain ⟨w, hw, spec⟩ := s.add x.property y.property h
    exact ⟨lift _ hw, fun t => spec _ t.property⟩
  · intro x y h
    by_cases c : Commute x.val.val y.val.val
    · exact Or.inl (Subtype.ext (along c))
    exact Or.inr fun t => s.inside x.property y.property c h _ t.property
  · intro z zn
    have far : apart e z := by by_contra h; exact zn ⟨z.property, h⟩
    let f (x : U) := lift _ (s.near_map far.1.symm x.property)
    have test (x : U) : f x = x ↔ Commute z.val x.val.val := by
      rw [← inj.eq_iff]
      exact fixed_iff _ _
    refine ⟨f, fun _ => rfl, fun x => inj (s.twice z.property x.val.val), ?_, ?_, ?_, ?_, ?_⟩
    · intro x t
      change colour e (R z.val x.val.val) t.val.val = colour e x.val.val (R z.val t.val.val)
      have h (u : G) : apart (R z.val u) t.val.val ↔ apart u (R z.val t.val.val) := by
        rw [← shift_apart z.val (R z.val u) t.val.val, s.twice z.property]
      have comm : R e (R z.val x.val.val) = R z.val (R e x.val.val) := by
        rw [reflect e z.val, along far.1]
      unfold colour
      rw [comm, h x.val.val, h (R e x.val.val)]
    · intro x m t
      exact (s.detect z.property far x.property (mt (test x).mpr m) t.property).trans (test t).symm
    · intro x m
      have nc := mt (test x).mpr m
      rw [show j (f x) x = j x (f x) from s.colour_sym (f x).property x.property]
      have n : ¬ Commute x.val.val (R z.val x.val.val) := by
        rw [s.exchange _ z.property _ x.property.1 nc]
        exact s.conjugate_moves x.property.1 z.property (fun c => nc c.symm)
      apply (s.far_label x.property (f x).property n).mp
      change apart e (R x.val.val (R z.val x.val.val))
      rw [s.exchange _ z.property _ x.property.1 nc, s.twice x.property.1]
      exact far
    · intro x y eq
      have nc : ¬ Commute x.val.val y.val.val := by
        intro c
        have yz : z = y.val := eq.trans (Subtype.ext (along c))
        exact zn (yz.symm ▸ (show y.val ∈ U from y.property))
      have h : z.val = R x.val.val y.val.val := congrArg Subtype.val eq
      exact ⟨inj (by change R z.val x.val.val = y.val.val; rw [h, s.third_back x.property.1
        y.property.1 nc]), fun a => nc (by rw [a])⟩
    · intro x
      by_cases c : Commute x.val.val z.val
      · exact Or.inl (Subtype.ext (along c))
      exact Or.inr (Subtype.ext (s.exchange _ x.property.1 _ z.property c))
  · intro W start step y
    let W' := (Subtype.val : D → G) '' W
    have hw : S ⊆ W' := fun x hx => ⟨(lift x (sub hx)).val, start _ hx, rfl⟩
    have act : ∀ x ∈ S, ∀ y ∈ W', R x y ∈ W' := by
      rintro x hx _ ⟨u, hu, rfl⟩
      exact ⟨_, step (lift x (sub hx)) hx u hu, rfl⟩
    obtain ⟨v, hv, e⟩ := gen W' hw act y.property
    exact Subtype.val_injective e ▸ hv

end Space

/- Parity of the four face types on every clique through a fixed base point. -/
@[expose] public def EvenAt (D : Set G) (e : G) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ t ∈ D,
  ¬ Commute e x → ¬ Commute e y → ¬ Commute e t →
  ¬ Commute x y → ¬ Commute x t → ¬ Commute y t →
    let nonfull := fun a b c : G => Commute (a * b * a⁻¹) c ∧ a * b * a⁻¹ ≠ c
    (nonfull x y t ↔ (nonfull e x t ↔ (nonfull e x y ↔ nonfull e y t)))

private lemma colour_negative (e x t : G) (n : ¬ apart x t) :
    colour e x t = -1 ↔ apart (R e x) t := by
  classical
  simp only [colour, ite_eq_right n]
  split_ifs <;> simp_all [show (1 : ZMod 3) ≠ -1 by decide]

private lemma parity_of_even (he : e ∈ D) (sq : ∀ x ∈ D, x ^ 2 = 1)
    (cross : ∀ x ∈ D, ∀ y ∈ D, ¬ Commute x y → R x y = R y x) (ev : EvenAt D e)
    {x y t : G} (hx : x ∈ near D e) (hy : y ∈ near D e) (c : ¬ Commute x y)
    (ht : t ∈ near D e) : apart (R x y) t ↔ colour e x t = -colour e x y * colour e y t := by
  have twice {z : G} (hz : z ∈ D) (u : G) : R z (R z u) = u := by
    change MulAut.conj z (MulAut.conj z u) = u
    rw [← MulAut.mul_apply, ← map_mul, ← pow_two, sq _ hz, map_one]
    rfl
  have non {a b : G} (m : ¬ Commute a b) : ¬ apart a b := fun h => m h.1
  have nz {a b : G} (m : ¬ Commute a b) : colour e a b ≠ 0 := mt (colour_zero e a b).mp (non m)
  have same (a b : G) : colour e a b = colour e b a := by
    classical
    have q : apart (R e a) b ↔ apart (R e b) a := by
      rw [← shift_apart e (R e a) b, twice he, sym_apart]
    simp only [colour, sym_apart a b, q]
  have diag {a : G} (ha : a ∈ near D e) : colour e a a = 1 := by
    apply (colour_one _ _ _).mpr
    refine ⟨fun h => h.2 rfl, fun h => ?_⟩
    by_cases m : Commute e a
    · exact h.2 (along m)
    rw [cross _ he _ ha.1 m, ← shift_apart a, twice ha.1, along (Commute.refl a)] at h
    exact ha.2 h
  have left (a b : G) (ha : a ∈ near D e) (n : ¬ Commute a b)
      (m : Commute a t) : apart (R a b) t ↔ colour e a t = -colour e a b * colour e b t := by
    have lhs : apart (R a b) t ↔ apart b t := by
      have eq := shift_apart a b t
      rwa [along m] at eq
    rw [lhs, ← colour_zero e b t]
    by_cases eq : a = t
    · subst t
      rw [diag ha, same b a]
      exact (show ∀ r : ZMod 3, r ≠ 0 → (r = 0 ↔ 1 = -r * r) by decide) _ (nz n)
    rw [(colour_zero _ _ _).mpr ⟨m, eq⟩]
    exact (show ∀ r z : ZMod 3, r ≠ 0 → (z = 0 ↔ 0 = -r * z) by decide) _ _ (nz n)
  by_cases xt : Commute x t
  · exact left x y hx c xt
  by_cases yt : Commute y t
  · rw [cross _ hx.1 _ hy.1 c, left y x hy (fun h => c h.symm) yt, same y x]
    exact (show ∀ a b z : ZMod 3, z ≠ 0 → (b = -z * a ↔ a = -z * b) by decide) _ _ _ (nz c)
  have test (a b d : ZMod 3) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
      (a = -1 ↔ (b = -1 ↔ d = -1)) ↔ a = -b * d := by
    exact (show ∀ a b d : ZMod 3, a ≠ 0 → b ≠ 0 → d ≠ 0 →
      ((a = -1 ↔ (b = -1 ↔ d = -1)) ↔ a = -b * d) by decide) a b d ha hb hd
  rw [← test _ _ _ (nz xt) (nz c) (nz yt), colour_negative e _ _ (non xt),
    colour_negative e _ _ (non c), colour_negative e _ _ (non yt)]
  have base (a : G) (h : a ∈ near D e) (m : Commute e a) : a = e := by
    by_contra n; exact h.2 ⟨m, fun e => n e.symm⟩
  by_cases ex : Commute e x
  · obtain rfl := base _ hx ex
    simp only [along (Commute.refl _), non c, non xt, false_iff, not_not]
  by_cases ey : Commute e y
  · obtain rfl := base _ hy ey
    have n : ¬ apart (R y x) y := by
      rw [← shift_apart y, twice hy.1, along (Commute.refl _)]
      exact non c
    rw [cross _ hx.1 _ hy.1 c]
    simp only [along (Commute.refl _), non yt, n, iff_self, iff_true]
  by_cases et : Commute e t
  · obtain rfl := base _ ht et
    have n (a : G) (m : ¬ Commute t a) : ¬ apart (R t a) t := by
      rw [← shift_apart t, twice ht.1, along (Commute.refl _), sym_apart]
      exact non m
    have eq : apart (R x y) t ↔ apart (R t x) y := by
      rw [← shift_apart x (R x y) t, twice hx.1, ← cross _ ht.1 _ hx.1 ex, sym_apart]
    simp only [eq, n x ex, n y ey, false_iff, iff_false, not_not]
  exact ev _ hx.1 _ hy.1 _ ht.1 ex ey et c xt yt

open Subgroup

/- An even base with a full triangle and separated open rows yields a finite point set. -/
public theorem finiteEvenAt (he : e ∈ D)
    (stable : ∀ g : G, ∀ x ∈ D, g * x * g⁻¹ ∈ D)
    (sq : ∀ x ∈ D, x ^ 2 = 1)
    (cross : ∀ x ∈ D, ∀ y ∈ D, ¬ Commute x y → x * y * x⁻¹ = y * x * y⁻¹)
    (sep : ∀ x ∈ D, ∀ y ∈ D, (∀ t ∈ D, (Commute x t ∧ x ≠ t) ↔ (Commute y t ∧ y ≠ t)) → x = y)
    (gen : closure D = ⊤)
    (normal : ∀ H : Subgroup G, H.Normal → e ∈ H → H = ⊤)
    (move : ∀ x ∈ D, ∃ g : G, ¬ Commute x g)
    (support : ∀ N : Set G, closure N = ⊤ → ∃ S : Set G, S.Finite ∧ S ⊆ N ∧ closure S = ⊤)
    {a b : G} (ha : a ∈ D) (hb : b ∈ D) (ea : ¬ Commute e a) (eb : ¬ Commute e b)
    (ab : ¬ Commute a b) (et : ¬ Commute (e * a * e⁻¹) b) (ev : EvenAt D e) : D.Finite := by
  have moves (U : Set G) (hu : closure U = ⊤) (z : G) (hz : z ∈ D) :
      ∃ x ∈ U, ¬ Commute x z := by
    by_contra! h
    have c : z ∈ centralizer U := mem_centralizer_iff.mpr fun x hx => (h x hx).eq
    rw [← centralizer_closure, hu] at c
    obtain ⟨g, hg⟩ := move z hz
    exact hg (show Commute g z from mem_centralizer_iff.mp c g (mem_top _)).symm
  have em : e ∈ near D e := ⟨he, fun h => h.2 rfl⟩
  let H := closure (near D e)
  have hn : H.Normal := by
    rw [← normalizer_eq_top_iff, eq_top_iff, ← gen]
    apply (closure_le _).mpr
    intro x hx
    by_cases h : x ∈ near D e
    · exact le_normalizer (subset_closure h)
    have c : Commute x e := by
      by_contra ne
      exact h ⟨hx, fun a => ne a.1.symm⟩
    have acts (g : G) (ce : Commute g e) (y : G) (hy : y ∈ H) : g * y * g⁻¹ ∈ H := by
      have le : H ≤ H.comap (MulAut.conj g).toMonoidHom := by
        apply (closure_le _).mpr
        intro u hu
        apply subset_closure (k := near D e)
        have eq := shift_apart g e u
        rw [along ce] at eq
        exact ⟨stable _ _ hu.1, mt eq.mp hu.2⟩
      exact le hy
    apply mem_normalizer_iff.mpr
    intro y
    exact ⟨acts x c y, fun m => by simpa [mul_assoc] using acts x⁻¹ c.inv_left _ m⟩
  have full : closure (near D e) = ⊤ := normal H hn (subset_closure em)
  have sp : Space D e := ⟨he, stable, sq, cross, sep, moves _ full,
    fun _ hx _ hy c _ ht => parity_of_even he sq cross ev hx hy c ht⟩
  obtain ⟨S, fs, sub, genS⟩ := support _ full
  refine sp.finite a b ⟨ha, fun h => ea h.1⟩ ⟨hb, fun h => eb h.1⟩
    ((colour_one _ _ _).mpr ⟨fun h => ab h.1, fun h => et h.1⟩)
    (fun h => ea (by rw [h])) (fun h => eb (by rw [h])) (fun h => ab (by rw [h]))
    (fun h => et (show Commute (R e a) b from by rw [h])) S fs sub ?_
  intro W st step t ht
  obtain ⟨x, hx, n⟩ := moves S genS t ht
  have orbit (g : G) : R g x ∈ W := by
    have m : g ∈ closure S := by rw [genS]; exact mem_top _
    induction m using closure_induction_left with
    | one => simpa [R] using st hx
    | mul_left y hy g _ ih => simpa [R, mul_assoc] using step _ hy _ ih
    | inv_mul_cancel y hy g _ ih =>
      have i : y⁻¹ = y := inv_eq_of_mul_eq_one_right
        (by simpa only [pow_two] using sq _ (sub hy).1)
      rw [i]
      simpa [R, mul_assoc] using step _ hy _ ih
  have q := orbit (x * t)
  rw [show R (x * t) x = R x (R t x) by simp [R, mul_assoc],
    ← sp.exchange _ (sub hx).1 _ ht n, sp.twice (sub hx).1] at q
  exact q

end MathlibExt.GroupTheory.ThreeTranspositions.Internal
