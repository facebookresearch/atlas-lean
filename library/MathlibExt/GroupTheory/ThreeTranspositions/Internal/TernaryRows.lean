/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic

/-!
# Differences of ternary incidence rows

For a symmetric ternary matrix of neighbour labels, suppose taking the third point
of a rich pair adds the two rows and negates the result. A label-preserving involution
whose nonzero row differences have common support acts with proportional differences.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal

variable {X : Type} {j : X → X → ZMod 3} {flip act : X → X}

private def align (u v : X → ZMod 3) : Prop := u = v ∨ u = -v

private lemma align.symm {u v : X → ZMod 3} (h : align u v) : align v u := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_neg _).symm

private lemma align.trans {u v w : X → ZMod 3} (h : align u v) (k : align v w) : align u w := by
  rcases h with rfl | rfl
  · exact k
  · rcases k with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)

private def diff (j : X → X → ZMod 3) (act : X → X) (x t : X) := j x t - j (act x) t

private structure Labels (j : X → X → ZMod 3) (flip act : X → X) : Prop where
  sym : ∀ x t, j x t = j t x
  diag : ∀ x, j x x = 1
  dual : ∀ x t, j (flip x) t = -1 - j x t
  invol : Function.Involutive act
  equi : ∀ x t, j (act x) t = j x (act t)
  supp : ∀ x, act x ≠ x → ∀ t, diff j act x t = 0 ↔ act t = t
  self : ∀ x, act x ≠ x → diff j act x x = -1
  add : ∀ x y, j x y = 1 → ∃ w, ∀ t, j w t = -j x t - j y t
  rich : ∀ x, act x ≠ x → ∃ y, j x y = 1 ∧ (∃ t, j y t ≠ 1) ∧
    (∃ t, j x t ≠ j y t) ∧ (∃ t, -j x t - j y t ≠ 1)

namespace Labels

variable (l : Labels j flip act)

include l

private lemma ds (x t : X) : diff j act x t = diff j act t x := by
  unfold diff
  rw [l.equi, l.sym x t, l.sym x (act t)]

private lemma fixed {x : X} (h : act x = x) (t : X) : diff j act x t = 0 := by
  rw [l.ds, diff, l.equi, h, sub_self]

private lemma other (x : X) : diff j act (act x) = -diff j act x := by
  funext t
  simp [diff, l.invol x]

private lemma neg (x : X) : diff j act (flip x) = -diff j act x := by
  funext t
  simp only [diff, Pi.neg_apply, l.equi, l.dual]
  abel

private lemma dadd {x y z : X} (hz : ∀ t, j z t = -j x t - j y t) (t : X) :
    diff j act z t = -diff j act x t - diff j act y t := by
  simp only [diff, l.equi, hz]
  abel

private lemma near {x y : X} (hx : act x ≠ x) (hy : act y ≠ y) (h : j x y = 1) :
    align (diff j act x) (diff j act y) := by
  obtain ⟨z, hz⟩ := l.add x y h
  by_cases q : act z = z
  · right
    funext t
    have eq := l.dadd hz t
    rw [l.fixed q] at eq
    exact (show ∀ a b : ZMod 3, 0 = -a - b → a = -b by decide) _ _ eq
  left
  funext t
  by_cases ht : act t = t
  · rw [(l.supp x hx t).mpr ht, (l.supp y hy t).mpr ht]
  have v := mt (l.supp z q t).mp ht
  rw [l.dadd hz] at v
  exact (show ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → -a - b ≠ 0 → a = b by decide)
    _ _ (mt (l.supp x hx t).mp ht) (mt (l.supp y hy t).mp ht) v

private lemma propagate {k x y : X} (hk : act k = k) (hx : act x ≠ x)
    (hy : act y ≠ y) (h : j k x = 1) (n : ¬ align (diff j act x) (diff j act y)) : j k y = 1 := by
  have pair {u : X} (hu : act u ≠ u) (e : j k u = 1)
      (nu : ¬ align (diff j act u) (diff j act y)) :
      j u y ≠ 1 ∧ -j k y - j u y ≠ 1 := by
    obtain ⟨w, hw⟩ := l.add k u e
    have dw : diff j act w = -diff j act u := by
      funext t
      rw [l.dadd hw, l.fixed hk, neg_zero, zero_sub, Pi.neg_apply]
    have mw : act w ≠ w := by
      intro eq
      have q := l.fixed eq u
      rw [dw, Pi.neg_apply, l.self _ hu, neg_neg] at q
      exact one_ne_zero q
    rw [← hw]
    exact ⟨fun m => nu (l.near hu hy m),
      fun m => nu ((show align (diff j act w) (diff j act u) from Or.inr dw).symm.trans
        (l.near mw hy m))⟩
  have h' : j k (act x) = 1 := by rw [← l.equi, hk, h]
  have hx' : act (act x) ≠ act x := fun e => hx (l.invol.injective e)
  have n' : ¬ align (diff j act (act x)) (diff j act y) := fun e =>
    n ((show align (diff j act (act x)) (diff j act x) from Or.inr (l.other x)).symm.trans e)
  have ne : j x y - j (act x) y ≠ 0 := mt (l.supp x hx y).mp hy
  exact (show ∀ a b c : ZMod 3, a - b ≠ 0 → (a ≠ 1 ∧ -c - a ≠ 1) →
    (b ≠ 1 ∧ -c - b ≠ 1) → c = 1 by decide) _ _ _ ne (pair hx h n) (pair hx' h' n')

private lemma choose_fixed {x : X} (hx : act x ≠ x) :
    ∃ k, act k = k ∧ j k x = 1 ∧ ∃ t, j k t ≠ 1 := by
  obtain ⟨y, xy, ny, ⟨t₀, neq⟩, nz⟩ := l.rich x hx
  by_cases hy : act y = y
  · exact ⟨y, hy, (l.sym y x).trans xy, ny⟩
  have use {u : X} (hu : j x u = 1) (du : diff j act u x = 1)
      (n : ∃ t, -j x t - j u t ≠ 1) : ∃ k, act k = k ∧ j k x = 1 ∧ ∃ t, j k t ≠ 1 := by
    obtain ⟨k, hk⟩ := l.add x u hu
    have dk : diff j act k x = 0 := by rw [l.dadd hk, l.self _ hx, du, neg_neg, sub_self]
    have f : act k = k := (l.supp x hx k).mp ((l.ds _ _).trans dk)
    obtain ⟨t, nt⟩ := n
    refine ⟨k, f, ?_, t, (hk t).symm ▸ nt⟩
    rw [hk, l.diag, l.sym u x, hu]
    decide
  by_cases a : diff j act y x = 1
  · exact use xy a nz
  have d : diff j act y x ≠ 0 := mt (l.supp y hy x).mp hx
  have neg : diff j act (flip y) x = 1 := by
    rw [l.neg, Pi.neg_apply]
    exact (show ∀ a : ZMod 3, a ≠ 0 → a ≠ 1 → -a = 1 by decide) _ d a
  have xy' : j x (flip y) = 1 := by rw [l.sym, l.dual, l.sym y x, xy]; decide
  have n : ∃ t, -j x t - j (flip y) t ≠ 1 := by
    by_contra! h
    have eq (t : X) : j x t = j y t := by
      have i := h t
      rw [l.dual] at i
      exact (show ∀ a b : ZMod 3, -a - (-1 - b) = 1 → a = b by decide) _ _ i
    exact neq (eq t₀)
  exact use xy' neg n

private lemma proportional {x y : X} (hx : act x ≠ x) (hy : act y ≠ y) :
    align (diff j act x) (diff j act y) := by
  by_contra bad
  obtain ⟨k, hk, kx, t, nt⟩ := l.choose_fixed hx
  have spread {u v : X} (hu : act u = u) (hv : act v ≠ v) (uv : j u v = 1)
      {a : X} (ha : act a ≠ a) : j u a = 1 := by
    by_cases va : align (diff j act v) (diff j act a)
    · obtain ⟨w, hw, nw⟩ : ∃ w, act w ≠ w ∧ ¬ align (diff j act v) (diff j act w) := by
        by_cases vx : align (diff j act v) (diff j act x)
        · exact ⟨y, hy, fun vy => bad (vx.symm.trans vy)⟩
        · exact ⟨x, hx, vx⟩
      exact l.propagate hu hw ha (l.propagate hu hv hw uv nw) (fun wa => nw (va.trans wa.symm))
    · exact l.propagate hu hv ha uv va
  have allk {a : X} (ha : act a ≠ a) := spread hk hx kx ha
  have ht : act t = t := by by_contra h; exact nt (allk h)
  have move {a b : X} (ha : act a ≠ a) (hb : ∀ t, j b t = -j k t - j a t) : act b ≠ b := by
    intro h
    have e := l.dadd hb a
    rw [l.fixed h, l.fixed hk, l.self a ha] at e
    exact (by decide : (0 : ZMod 3) ≠ -0 - -1) e
  have prod {a : X} (ha : act a ≠ a) (at' : j a t = 1) : False := by
    obtain ⟨b, hb⟩ := l.add k a (allk ha)
    have q := move ha hb
    have e := spread ht ha ((l.sym _ _).trans at') q
    rw [l.sym, hb, at'] at e
    exact nt ((show ∀ a : ZMod 3, -a - 1 = 1 → a = 1 by decide) _ e)
  have check {a : X} (ha : act a ≠ a) : j a t ≠ 1 ∧ -j k t - j a t ≠ 1 := by
    obtain ⟨b, hb⟩ := l.add k a (allk ha)
    have q := move ha hb
    exact ⟨prod ha, fun e => prod q ((hb t).trans e)⟩
  have fx : act (flip x) ≠ flip x := by
    intro h
    have e := l.fixed h x
    rw [l.neg, Pi.neg_apply, l.self _ hx, neg_neg] at e
    exact one_ne_zero e
  have m := check fx
  rw [l.dual] at m
  exact nt ((show ∀ a b : ZMod 3, (a ≠ 1 ∧ -b - a ≠ 1) →
    (-1 - a ≠ 1 ∧ -b - (-1 - a) ≠ 1) → b = 1 by decide) _ _ (check hx) m)

end Labels

private def richPair (j : X → X → ZMod 3) (a b : X) : Prop :=
  j a b = 1 ∧ (∃ t, j b t ≠ 1) ∧ (∃ t, j a t ≠ j b t) ∧ (∃ t, -j a t - j b t ≠ 1)

private lemma rich_at (sym : ∀ x t, j x t = j t x) (diag : ∀ x, j x x = 1)
    (dual : ∀ x t, j (flip x) t = -1 - j x t)
    (add : ∀ x y, j x y = 1 → ∃ w, ∀ t, j w t = -j x t - j y t)
    {a b : X} (na : ∃ t, j a t ≠ 1) (pair : richPair j a b)
    (x : X) : ∃ y, richPair j x y := by
  classical
  obtain ⟨ab, nb, ne, nd⟩ := pair
  by_contra! bad
  have pin {u : X} (hu : ∃ t, j u t ≠ 1) (xu : j x u = 1) :
      (∀ t, j x t = j u t) ∨ (∀ t, -j x t - j u t = 1) := by
    by_cases m : ∀ t, j x t = j u t
    · exact Or.inl m
    right
    intro t
    by_contra h
    push Not at m
    exact bad u ⟨xu, hu, m, t, h⟩
  have one {v : X} (h : j x v = 1) (k : ∃ t, j v t ≠ 1) {t : X} : j v t = 1 → j x t = 1 := by
    intro e
    rcases pin k h with a | a
    · exact (a t).trans e
    · exact (show ∀ z w : ZMod 3, -z - w = 1 → w = 1 → z = 1 by decide) _ _ (a t) e
  have xa : j x a ≠ 1 := by
    intro h
    have g := one h na ab
    rcases pin na h with h'|h' <;> rcases pin nb g with g'|g'
    · obtain ⟨t, p⟩ := ne
      exact p ((h' t).symm.trans (g' t))
    · obtain ⟨t, p⟩ := nd
      exact p (by rw [← h' t]; exact g' t)
    · obtain ⟨t, p⟩ := nd
      apply p
      rw [← g' t]
      exact (show ∀ z w : ZMod 3, -z - w = 1 → -w - z = 1 by decide) _ _ (h' t)
    · obtain ⟨t, p⟩ := ne
      exact p (sub_right_inj.mp ((h' t).trans (g' t).symm))
  have xb : j x b ≠ 1 := fun h => xa (one h nb ((sym _ _).trans ab))
  have force {u : X} (ub : j u b = 1) (nd' : ∃ t, -j u t - j b t ≠ 1) :
      -j x u - j x b ≠ 1 := by
    obtain ⟨w, hw⟩ := add u b ub
    intro e
    have xw : j x w = 1 := by rw [sym, hw, sym u x, sym b x]; exact e
    have nw : ∃ t, j w t ≠ 1 := by
      obtain ⟨t, ht⟩ := nd'
      exact ⟨t, by rwa [hw]⟩
    exact xb (one xw nw (by rw [hw, ub, diag]; decide))
  have fb : j (flip a) b = 1 := by rw [dual, ab]; decide
  obtain ⟨t, nt⟩ := ne
  have z := force fb ⟨t, by
    rw [dual]
    exact (show ∀ r s : ZMod 3, r ≠ s → -(-1 - r) - s ≠ 1 by decide) _ _ nt⟩
  rw [sym x (flip a), dual, sym a x] at z
  exact (show ∀ r s : ZMod 3, r ≠ 1 → s ≠ 1 → -r - s ≠ 1 → -(-1 - r) - s ≠ 1 → False
    by decide) _ _ xa xb (force ab nd) z

/- Row differences across a moving pair agree up to sign in a ternary neighbourhood. -/
private theorem ternaryRankOne (sym : ∀ x t, j x t = j t x) (diag : ∀ x, j x x = 1)
    (dual : ∀ x t, j (flip x) t = -1 - j x t) (invol : Function.Involutive act)
    (equi : ∀ x t, j (act x) t = j x (act t))
    (supp : ∀ x, act x ≠ x → ∀ t, j x t = j (act x) t ↔ act t = t)
    (self : ∀ x, act x ≠ x → j (act x) x = -1)
    (add : ∀ x y, j x y = 1 → ∃ w, ∀ t, j w t = -j x t - j y t)
    (inj : Function.Injective j) {e a b : X} (base : ∀ t, j e t = 1)
    (ab : j a b = 1) (na : a ≠ e) (nb : b ≠ e) (ne : a ≠ b) (nf : flip a ≠ b)
    {x y : X} (hx : act x ≠ x) (hy : act y ≠ y) :
    j x - j (act x) = j y - j (act y) ∨ j x - j (act x) = -(j y - j (act y)) := by
  have non {u : X} (nu : u ≠ e) : ∃ t, j u t ≠ 1 := by
    by_contra! h
    exact nu (inj (funext fun t => (h t).trans (base t).symm))
  have pair : richPair j a b := by
    refine ⟨ab, non nb, ?_, ?_⟩
    · by_contra! h
      exact ne (inj (funext h))
    · by_contra! h
      apply nf
      apply inj
      funext t
      rw [dual]
      exact (show ∀ r s : ZMod 3, -r - s = 1 → -1 - r = s by decide) _ _ (h t)
  have l : Labels j flip act := by
    refine ⟨sym, diag, dual, invol, equi, ?_, ?_, add, ?_⟩
    · intro u hu t
      rw [diff, sub_eq_zero, supp u hu]
    · intro u hu
      rw [diff, diag, self u hu]; decide
    · exact fun u _ => rich_at sym diag dual add (non na) pair u
  exact l.proportional hx hy

/- A finitely generated reflection system with ternary neighbourhood labels is finite. -/
public theorem finiteOfTernaryRows {V : Type} (U : Set V) (r : V → V → V)
    (j : U → U → ZMod 3) (flip : U → U)
    (sym : ∀ x t, j x t = j t x) (diag : ∀ x, j x x = 1)
    (dual : ∀ x t, j (flip x) t = -1 - j x t)
    (add : ∀ x y, j x y = 1 → ∃ w, ∀ t, j w t = -j x t - j y t)
    (inj : Function.Injective j) {e a b : U} (base : ∀ t, j e t = 1)
    (ab : j a b = 1) (na : a ≠ e) (nb : b ≠ e) (ne : a ≠ b) (nf : flip a ≠ b)
    (inside : ∀ x y : U, ∀ h : r x y ∈ U, r x y = y.val ∨
      ∀ t, j ⟨r x y, h⟩ t = -j x t - j y t)
    (outside : ∀ z ∉ U, ∃ act : U → U, (∀ t : U, (act t).val = r z t) ∧
      Function.Involutive act ∧ (∀ x t, j (act x) t = j x (act t)) ∧
      (∀ x, act x ≠ x → ∀ t, j x t = j (act x) t ↔ act t = t) ∧
      (∀ x, act x ≠ x → j (act x) x = -1) ∧
      (∀ x y : U, z = r x y → act x = y ∧ x ≠ y) ∧
      ∀ x : U, r x z = z ∨ r x z = (act x).val)
    (S : Set U) (fin : S.Finite)
    (generate : ∀ W : Set V, (∀ x ∈ S, (x : U).val ∈ W) →
      (∀ x ∈ S, ∀ y ∈ W, r (x : U).val y ∈ W) → ∀ y, y ∈ W) : Finite V := by
  classical
  have : Finite S := fin
  let key (t : U) (x : S) := j x.val t
  have eq (t u : U) (h : key t = key u) : t = u := by
    let good (x : U) := j x t = j x u
    let W := {z : V | (∃ x : U, good x ∧ x.val = z) ∨
      (z ∉ U ∧ ∃ x y : U, good x ∧ good y ∧ z = r x y)}
    have gs (x : U) (hx : x ∈ S) : good x := congrFun h ⟨x, hx⟩
    have start (x : U) (hx : x ∈ S) : x.val ∈ W := Or.inl ⟨x, gs x hx, rfl⟩
    have step (x : U) (hx : x ∈ S) (z : V) (hz : z ∈ W) : r x z ∈ W := by
      have gx := gs x hx
      rcases hz with ⟨y, gy, rfl⟩ | ⟨far, v, w, gv, gw, vw⟩
      · by_cases mem : r x y ∈ U
        · rcases inside x y mem with fixed | linear
          · exact Or.inl ⟨y, gy, fixed.symm⟩
          · refine Or.inl ⟨⟨r x y, mem⟩, ?_, rfl⟩
            unfold good at gx gy ⊢
            rw [linear, linear, gx, gy]
        exact Or.inr ⟨mem, x, y, gx, gy, rfl⟩
      obtain ⟨f, _, inv, eqv, supp, self, recover, rule⟩ := outside z far
      rcases rule x with fixed | hit
      · rw [fixed]
        exact Or.inr ⟨far, v, w, gv, gw, vw⟩
      refine Or.inl ⟨f x, ?_, hit.symm⟩
      by_cases moved : f x = x
      · rwa [moved]
      obtain ⟨fv, diff⟩ := recover v w vw
      have mv : f v ≠ v := by rw [fv]; exact diff.symm
      have sign := ternaryRankOne sym diag dual inv eqv supp self add inj base ab na nb ne nf
        moved mv
      rw [fv] at sign
      unfold good at gx gv gw ⊢
      rcases sign with pos | neg
      · have l := congrFun pos t
        have m := congrFun pos u
        simp only [Pi.sub_apply, gx, gv, gw] at l m
        exact sub_right_inj.mp (l.trans m.symm)
      · have l := congrFun neg t
        have m := congrFun neg u
        simp only [Pi.sub_apply, Pi.neg_apply, gx, gv, gw] at l m
        exact sub_right_inj.mp (l.trans m.symm)
    apply inj
    funext x
    rw [sym t x, sym u x]
    rcases generate W start step x.val with ⟨v, gv, eq⟩ | ⟨n, _⟩
    · exact (show v = x from Subtype.ext eq) ▸ gv
    · exact (n x.property).elim
  have : Finite U := Finite.of_injective key (fun {t u} h => eq t u h)
  let W := (U : Set V) ∪ Set.range (fun p : U × U => r p.1 p.2)
  have start (x : U) (_ : x ∈ S) : x.val ∈ W := Or.inl x.property
  have step (x : U) (_ : x ∈ S) (z : V) (hz : z ∈ W) : r x z ∈ W := by
    by_cases mem : z ∈ U
    · exact Or.inr ⟨(x, ⟨z, mem⟩), rfl⟩
    obtain ⟨f, _, _, _, _, _, _, rule⟩ := outside z mem
    rcases rule x with h | h
    · rwa [h]
    · rw [h]; exact Or.inl (f x).property
  have fw : W.Finite := (Set.toFinite U).union (Set.finite_range _)
  exact Finite.of_injective (fun z => (⟨z, generate W start step z⟩ : W))
    (fun _ _ h => congrArg Subtype.val h)

end MathlibExt.GroupTheory.ThreeTranspositions.Internal
