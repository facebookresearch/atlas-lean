/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Unfold
public import CSLibExt.Complexity.NPComplete.OrientalHouse.ContourTransfer

/-!
# Extending a rank on the compressed contacts to all blocks

A value constant on successive stops is constant on a closed contour.
Use the level of any stop for every block on its contour. The name of
the descending stop is constant as well, so at most one such side occurs
on the whole contour. Outside the active fragments use the filler rank,
shifted above all the levels of the stops.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.ContourTransfer

open Orbit Equiv Perm

variable {B K J : Type} [Finite B] {s c : Seams B} {active : B → Prop}
  {stub : K → B × Fin 4} {mate turn : K → K}

/-- Geometry of the closed and joined fragments without a choice of rank. -/
structure Wiring (s c : Seams B) (active : B → Prop) (stub : K → B × Fin 4)
    (mate turn : K → K) : Prop where
  forest : c.Forest
  inj : Function.Injective stub
  idle (x : B × Fin 4) : ¬active x.1 → c.across x = x
  paired (k) : active (stub k).1 ∧ c.across (stub k) = stub k ∧ s.across (stub k) = stub (mate k)
  keep (x) : c.across x ≠ x → s.across x = c.across x
  rest (x : B × Fin 4) : active x.1 → active (s.across x).1 → x ∉ Set.range stub →
    s.across x = c.across x
  cover (x : B × Fin 4) : active x.1 → ∃ k, ToMark c.contour stub k x
  step (k) : ToMark c.contour stub (turn k) (c.contour (stub k))

variable (h : Wiring s c active stub mate turn)

include h in
theorem constant {V : Type} (v : K → V) (same : ∀ k, v (turn k) = v k) {a b : K}
    (path : c.contour.SameCycle (stub a) (stub b)) : v a = v b := by
  have next (x) (hx : ∃ k, ToMark c.contour stub k x ∧ v a = v k) :
      ∃ k, ToMark c.contour stub k (c.contour x) ∧ v a = v k := by
    obtain ⟨k, e, hk⟩ := hx
    cases e with
    | here => exact ⟨turn k, h.step k, hk.trans (same k).symm⟩
    | step _ tail => exact ⟨k, tail, hk⟩
  obtain ⟨n, hn⟩ := path.exists_nat_pow_eq
  have hit (k : ℕ) : ∃ j, ToMark c.contour stub j ((c.contour ^ k) (stub a)) ∧ v a = v j := by
    induction k with
    | zero => exact ⟨a, .here, rfl⟩
    | succ k ih => rw [pow_succ', Perm.mul_apply]; exact next _ ih
  obtain ⟨j, walk, eq⟩ := hit n
  rw [hn] at walk
  exact eq.trans (congrArg v (walk.unique h.inj .here))

/-- Every inactive block has one descending side and all other bonds lead to children. -/
def Filler (s : Seams B) (active : B → Prop) (f : B → ℕ) : Prop :=
  ∀ b, ¬active b → ∃ d,
    (active (s.across (b, d)).1 ∨ f (s.across (b, d)).1 < f b) ∧
    ∀ e, e ≠ d → s.across (b, e) ≠ (b, e) →
      ¬active (s.across (b, e)).1 ∧ f b < f (s.across (b, e)).1

include h in
theorem ranked (level : K → ℕ) (parent : K → Option K) (cap : ℕ)
    (low : ∀ k, level k < cap ∧ level (turn k) = level k ∧ parent (turn k) = parent k ∧
      (mate k ≠ k → level (mate k) ≠ level k) ∧ (level (mate k) < level k → parent k = some k))
    (f : B → ℕ) (down : Filler s active f)
    (tag : J → K) (ht : Function.Injective tag) (order : Perm J)
    (all : ∀ k, ∃ j, ToMark (turn ∘ mate) tag j k)
    (next : ∀ j, ToMark (turn ∘ mate) tag (order j) ((turn ∘ mate) (tag j))) :
    ∃ rank, Joined s (stub ∘ tag) order c active stub mate (turn ∘ mate) tag rank := by
  classical
  have choose (b : B) (a : active b) := h.cover (b, 0) a
  let r (b : B) := if a : active b then level (choose b a).choose else cap + f b
  have small (b) (a : active b) : r b < cap := by
    rw [show r b = _ from dite_eq_left a]
    exact (low _).1
  have large (b) (a : ¬active b) : r b = cap + f b := by simp [r, a]
  have same (x : B × Fin 4) (a : active x.1) (k) (p : c.contour.SameCycle x (stub k)) :
      r x.1 = level k := by
    simp only [r, a, dite_true]
    apply constant h level (fun k => (low k).2.1)
    exact (choose x.1 a).choose_spec.same.symm.trans ((c.corners h.forest x.1 0 x.2).trans p)
  have value (k) : r (stub k).1 = level k := same _ (h.paired k).1 _ .rfl
  have stable (x) : r (c.across x).1 = r x.1 := by
    by_cases a : active x.1
    · have b : active (c.across x).1 := by
        by_contra off
        have e := h.idle _ off
        rw [c.invol] at e
        exact off (e ▸ a)
      obtain ⟨k, path⟩ := h.cover x a
      exact (same (c.contour x) b k path.same.apply_left).trans (same x a k path.same).symm
    rw [h.idle x a]
  have blank (x : B × Fin 4) (a : active x.1) (b : ¬active (s.across x).1) :
      r x.1 < r (s.across x).1 := by rw [large _ b]; exact (small _ a).trans_le (by omega)
  have idle (b) (off : ¬active b) : ∃ d, r (s.across (b, d)).1 < r b ∧
      ∀ e, e ≠ d → s.across (b, e) ≠ (b, e) → r b < r (s.across (b, e)).1 := by
    obtain ⟨d, hd, rise⟩ := down b off
    refine ⟨d, ?_, fun e ne used => ?_⟩
    · rw [large b off]
      by_cases a : active (s.across (b, d)).1
      · exact (small _ a).trans_le (by omega)
      rw [large _ a]
      exact Nat.add_lt_add_left (hd.resolve_left a) _
    obtain ⟨a, lt⟩ := rise e ne used
    rw [large b off, large _ a]
    omega
  have old (x y) (path : c.contour.SameCycle x y) (a : ¬active x.1) : y.1 = x.1 := by
    obtain ⟨n, rfl⟩ := path.exists_nat_pow_eq
    clear path
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      change (c.across _).1 = x.1
      rw [h.idle _ (by rw [ih]; exact a), ih]
  have lower (x) (live : active x.1) (lt : r (s.across x).1 < r x.1) :
      ∃ k, x = stub k ∧ parent k = some k := by
    have new : s.across x ≠ c.across x := fun he => by rw [he, stable] at lt; omega
    have b : active (s.across x).1 := by_contra fun off => (not_lt_of_ge (blank x live off).le) lt
    have inside : x ∈ Set.range stub := by_contra fun off => new (h.rest x live b off)
    obtain ⟨k, rfl⟩ := inside
    rw [(h.paired k).2.2, value, value] at lt
    exact ⟨k, rfl, (low k).2.2.2.2 lt⟩
  refine ⟨r, h.forest, h.inj, ht, rfl, h.idle, h.paired, h.keep, h.rest, stable, ?_, ?_,
    fun b a => ⟨_, (idle b a).choose_spec.1⟩, blank, h.cover, fun k => h.step (mate k), all, next⟩
  · intro x new
    by_cases a : active x.1
    · by_cases b : active (s.across x).1
      · have inside : x ∈ Set.range stub := by_contra fun off => new (h.rest x a b off)
        obtain ⟨k, rfl⟩ := inside
        rw [(h.paired k).2.2, value, value]
        apply Ne.symm
        apply (low k).2.2.2.1
        intro eq
        exact new (by rw [(h.paired k).2.2, eq, (h.paired k).2.1])
      exact (blank _ a b).ne
    rw [h.idle x a] at new
    obtain ⟨d, lt, rise⟩ := idle _ a
    by_cases e : x.2 = d
    · rw [← e] at lt; exact lt.ne'
    exact (rise x.2 e new).ne
  intro x y path lx ly
  by_cases a : active x.1
  · have b : active y.1 := by_contra fun off => off ((old y x path.symm off) ▸ a)
    obtain ⟨i, rfl, pi⟩ := lower x a lx
    obtain ⟨j, rfl, pj⟩ := lower y b ly
    have he := constant h parent (fun k => (low k).2.2.1) path
    rw [pi, pj] at he
    exact congrArg stub (Option.some.inj he)
  obtain ⟨b, d⟩ := x
  obtain ⟨t, e⟩ := y
  have he : t = b := old (b, d) (t, e) path a
  subst t
  obtain ⟨k, -, rise⟩ := idle b a
  have only (i) (lt : r (s.across (b, i)).1 < r b) : i = k := by
    by_contra ne
    exact (rise i ne (fun eq => by rw [eq] at lt; exact (lt_irrefl _) lt)).not_gt lt
  rw [only d lx, only e ly]

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.ContourTransfer
