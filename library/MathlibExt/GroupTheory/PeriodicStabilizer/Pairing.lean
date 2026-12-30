/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Curvature

/-!
# Pairing the two sides of an identity turn

The boundary consists of a single alternating face with balanced product. At an
identity turn the incoming and outgoing colors agree. For a face of length greater
than two, erase the two sides, multiplying the neighboring turns, and reinstate
them as a partner pair after pairing the shorter boundary. The extra vertex has
degree one. The other modified vertex keeps its balance by the rule for combining
consecutive turns.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open Equiv Equiv.Perm MulOpposite Finset

variable {D : Type} {G C : Type*} [Group G] [MulAction Gᵐᵒᵖ C]
  {U : Bool → Subgroup G} {s : Finset D} {F J : Perm D} {t : D → Bool}
  {p : D → C} {w : D → G} {a b c : D}

/-- A nonempty single face, cyclically alternating between two subgroups,
with trivial cyclic product and a consistent color at every side. -/
structure Boundary (U : Bool → Subgroup G) (s : Finset D) (F : Perm D)
    (t : D → Bool) (p : D → C) (w : D → G) : Prop where
  /-- The face is not empty. -/
  nonempty : s.Nonempty
  /-- The selected darts are invariant. -/
  closed : ∀ d, F d ∈ s ↔ d ∈ s
  /-- The face has just one cycle. -/
  single : ∀ x ∈ s, ∀ y ∈ s, F.SameCycle x y
  /-- Consecutive origins have different types. -/
  flip : ∀ x ∈ s, t (F x) ≠ t x
  /-- Each label lies in the subgroup for its type. -/
  typed : ∀ x ∈ s, w x ∈ U (t x)
  /-- The next corner label advances the color. -/
  step : ∀ x ∈ s, op (w (F x)) • p x = p (F x)
  /-- The cyclic product is trivial. -/
  balanced : ∀ x ∈ s, Balanced F w x

/-- A bipartite sphere pairing with trivial vertex products and identically
colored partners. Inactive darts are fixed by the pairing. -/
structure Pairing (s : Finset D) (F J : Perm D) (t : D → Bool) (p : D → C)
    (w : D → G) : Prop extends BipartiteSphere s F J t where
  /-- The partner permutation fixes every inactive dart. -/
  outside : ∀ d, d ∉ s → J d = d
  /-- Both sides of each edge have the same color. -/
  color : ∀ d ∈ s, p (J d) = p d
  /-- No vertex is marked. -/
  balance : ∀ d ∈ s, Balanced (F * J) w d

private theorem assemble (h : Boundary U s F t p w)
    (out : ∀ d, d ∉ s → J d = d) (pair : ∀ d ∈ s, J (J d) = d)
    (typ : ∀ d ∈ s, t (J d) ≠ t d) (pc : ∀ d ∈ s, p (J d) = p d)
    (bal : ∀ d ∈ s, Balanced (F * J) w d)
    (ct : cycles s J + cycles s (F * J) = s.card + 1) : Pairing s F J t p w := by
  obtain ⟨a, ha⟩ := h.nonempty
  refine ⟨⟨⟨h.nonempty, h.closed, ?_, ?_, ?_⟩, pair, h.flip, typ⟩, out, pc, bal⟩
  · intro d
    by_cases hd : d ∈ s
    · exact iff_of_true (by
        by_contra hn
        have eq := out (J d) hn
        rw [pair _ hd] at eq
        exact hn (eq ▸ hd)) hd
    rw [out _ hd]
  · exact fun x hx y hy => (le_sup_left : SameCycle.setoid F ≤ components F J) (h.single x hx y hy)
  have one : cycles s F = 1 := classes_one ha (h.single a ha)
  omega

variable [DecidableEq D]

private theorem erase_fixed {V : Perm D} (ha : a ∈ s) (f : V a = a) :
    cycles s V = cycles (s.erase a) V + 1 := by
  classical
  let q := Quotient.mk (SameCycle.setoid V)
  have ne : q a ∉ (s.erase a).image q := by
    intro e
    obtain ⟨d, hd, eq⟩ := mem_image.mp e
    exact (mem_erase.mp hd).1 (SameCycle.eq_of_right (Quotient.exact eq) f)
  rw [cycles, cycles, classes_image, classes_image]
  conv_lhs => rw [← insert_erase ha, image_insert]
  exact card_insert_of_notMem ne

private theorem fixed_two {V : Perm D} (ha : V a = a) (ne : a ≠ b) :
    cycles {a, b} V = 2 := by
  have e := erase_fixed (s := {a, b}) (by simp) ha
  rw [e, erase_insert (by simp [ne])]
  have one : cycles {b} V = 1 :=
    classes_one (mem_singleton_self b) (fun _ hd => (mem_singleton.mp hd).symm.sameCycle _)
  rw [one]

variable [Finite D]

private theorem pair_only (h : Boundary U s F t p w) (ha : a ∈ s) (ab : F a = b)
    (ba : F b = a) (unit : w b = 1) : Pairing s F (swap a b) t p w := by
  have hb : b ∈ s := ab ▸ (h.closed _).mpr ha
  have ne : a ≠ b := fun e => h.flip a ha (congrArg t (ab.trans e.symm))
  have c : Circuit F a [b] := ⟨by simp [ne], ab, ba⟩
  have eq : s = {a, b} := by
    ext d
    rw [mem_insert, mem_singleton]
    exact ⟨fun hd => by simpa using c.mem_iff.mpr (h.single a ha d hd),
      by rintro (rfl | rfl) <;> assumption⟩
  have ea : w a = 1 := by simpa [unit] using c.product (h.balanced a ha)
  have pa : p a = p b := by simpa [ab, unit] using h.step a ha
  have na : t b ≠ t a := ab ▸ h.flip a ha
  have fa : (F * swap a b) a = a := by rw [Perm.mul_apply, swap_apply_left, ba]
  have fb : (F * swap a b) b = b := by rw [Perm.mul_apply, swap_apply_right, ab]
  have one : cycles s (swap a b) = 1 := by
    apply classes_one ha
    intro d hd
    rw [eq, mem_insert, mem_singleton] at hd
    change (swap a b).SameCycle a d
    simp [MetaMathlibExt.sameCycle_swap_iff]
    tauto
  apply assemble h _ (by simp) _ _ _ _
  · intro d hd
    simp only [eq, mem_insert, mem_singleton, not_or] at hd
    exact swap_apply_of_ne_of_ne hd.1 hd.2
  · intro d hd
    rw [eq, mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [na, Ne.symm na]
  · intro d hd
    rw [eq, mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [pa]
  · intro d hd
    rw [eq, mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact (balanced_fixed fa).mpr ea
    exact (balanced_fixed fb).mpr unit
  rw [one, eq, fixed_two fa ne, card_pair ne]

/-- Swap incoming arrows first at `b,c`, then at `a,c`. For distinct successive
darts `a,b,c` this redirects the predecessor of `a` to `c` and leaves `a,b` fixed.
-/
def shorten (F : Perm D) (a b c : D) := swap a c * (swap b c * F)

private theorem shorten_face (h : Boundary U s F t p w) (ha : a ∈ s) (ab : F a = b)
    (bc : F b = c) (ac : a ≠ c) (unit : w b = 1) :
    Boundary U ((s.erase b).erase a) (shorten F a b c) t p (combine a c w) := by
  have hb : b ∈ s := ab ▸ (h.closed _).mpr ha
  have hc : c ∈ s := bc ▸ (h.closed _).mpr hb
  have nab : a ≠ b := fun e => h.flip a ha (congrArg t (ab.trans e.symm))
  have nbc : b ≠ c := fun e => h.flip b hb (congrArg t (bc.trans e.symm))
  have ta : t c = t a := by
    rw [← bc, Bool.eq_not_of_ne (h.flip b hb), ← ab,
      Bool.eq_not_of_ne (h.flip a ha), Bool.not_not]
  have pa : p a = p b := by simpa [ab, unit] using h.step a ha
  have step : (swap b c * F) a = c := by rw [Perm.mul_apply, ab, swap_apply_left]
  have mem : c ∈ (s.erase b).erase a := by simp [ac.symm, nbc.symm, hc]
  have eq : combine b c w = w := by
    funext d
    by_cases e : d = b
    · simp [e, combine, unit]
    by_cases f : d = c <;> simp [combine, e, f, unit, nbc.symm]
  have succ (d) (da : d ≠ a) (db : d ≠ b) :
      shorten F a b c d = if F d = a then c else F d := by
    rw [shorten, Perm.mul_apply, Perm.mul_apply,
      swap_apply_of_ne_of_ne (show F d ≠ b from ab ▸ F.injective.ne da)
        (show F d ≠ c from bc ▸ F.injective.ne db)]
    by_cases e : F d = a
    · simp [e]
    rw [swap_apply_of_ne_of_ne e (bc ▸ F.injective.ne db), ite_eq_right e]
  refine ⟨⟨c, mem⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    by_cases e : d = a
    · simp [e, shorten, ab]
    by_cases f : d = b
    · simp [f, shorten, bc, swap_apply_of_ne_of_ne nab.symm nbc]
    rw [succ d e f]
    split_ifs with g
    · have hd := (h.closed d).mp (g ▸ ha)
      simp [mem, e, f, hd]
    simp [e, f, g, show F d ≠ b from ab ▸ F.injective.ne e, h.closed]
  · intro x hx y hy
    simp only [mem_erase] at hx hy
    exact (skip step hx.1 hy.1).mp ((skip bc hx.2.1 hy.2.1).mp (h.single x hx.2.2 y hy.2.2))
  · intro d hd
    simp only [mem_erase] at hd
    rw [succ _ hd.1 hd.2.1]
    split_ifs with e
    · rw [ta, ← e]
      exact h.flip d hd.2.2
    exact h.flip d hd.2.2
  · intro d hd
    simp only [mem_erase] at hd
    rw [combine, ite_eq_right hd.1]
    split_ifs with e
    · rw [e, ta]
      exact (U _).mul_mem (h.typed _ ha) (ta ▸ h.typed c hc)
    exact h.typed d hd.2.2
  · intro d hd
    simp only [mem_erase] at hd
    have he := h.step d hd.2.2
    rw [succ _ hd.1 hd.2.1]
    split_ifs with e
    · rw [e] at he
      rw [combine, ite_eq_right ac.symm, ite_eq_left rfl, op_mul, mul_smul, he, pa, ← bc]
      exact h.step b hb
    rw [combine, ite_eq_right e, ite_eq_right (show F d ≠ c from bc ▸ F.injective.ne hd.2.1)]
    exact he
  intro d hd
  simp only [mem_erase] at hd
  by_contra m
  have k := (marked_combine step ac hd.1).mp m
  rw [← eq] at k
  exact (marked_combine bc nbc hd.2.1).mp k (h.balanced d hd.2.2)

private theorem restore (h : Boundary U s F t p w) (ha : a ∈ s) (ab : F a = b)
    (bc : F b = c) (ac : a ≠ c) (unit : w b = 1)
    (k : Pairing ((s.erase b).erase a) (shorten F a b c) J t p (combine a c w)) :
    Pairing s F (swap a b * J) t p w := by
  let q := (s.erase b).erase a
  let P := swap a b * J
  have hb : b ∈ s := ab ▸ (h.closed _).mpr ha
  have hc : c ∈ s := bc ▸ (h.closed _).mpr hb
  have nab : a ≠ b := fun e => h.flip a ha (congrArg t (ab.trans e.symm))
  have nbc : b ≠ c := fun e => h.flip b hb (congrArg t (bc.trans e.symm))
  have ja : J a = a := k.outside a (by simp)
  have jb : J b = b := k.outside b (by simp)
  have pa : P a = b := by rw [show P = _ from rfl, Perm.mul_apply, ja, swap_apply_left]
  have pb : P b = a := by rw [show P = _ from rfl, Perm.mul_apply, jb, swap_apply_right]
  have same (d) (hd : d ∈ q) : P d = J d := by
    have e := (k.partner d).mpr hd
    exact swap_apply_of_ne_of_ne (mem_erase.mp e).1 (mem_erase.mp (mem_erase.mp e).2).1
  have color : p a = p b := by simpa [ab, unit] using h.step a ha
  have flip : t b ≠ t a := ab ▸ h.flip a ha
  have va : (F * P) a = c := by rw [Perm.mul_apply, pa, bc]
  have vb : (F * P) b = b := by rw [Perm.mul_apply, pb, ab]
  have vert : shorten F a b c * J = swap a c * (F * P) := by
    rw [shorten, show P = swap a b * J from rfl, ← mul_assoc F, mul_swap_eq_swap_mul, ab, bc,
      mul_assoc, mul_assoc]
  have cases' (d) (hd : d ∈ s) : d = a ∨ d = b ∨ d ∈ q := by
    simp only [q, mem_erase]
    tauto
  apply assemble (J := P) h
  · intro d hd
    have da : d ≠ a := fun e => hd (e.symm ▸ ha)
    have db : d ≠ b := fun e => hd (e.symm ▸ hb)
    rw [show P = _ from rfl, Perm.mul_apply, k.outside d (by simp [hd]),
      swap_apply_of_ne_of_ne da db]
  · intro d hd
    rcases cases' d hd with rfl | rfl | e
    · rw [pa, pb]
    · rw [pb, pa]
    rw [same d e, same _ ((k.partner _).mpr e), k.paired _ e]
  · intro d hd
    rcases cases' d hd with rfl | rfl | e
    · rwa [pa]
    · rw [pb]; exact flip.symm
    rw [same d e]
    exact k.partnerType d e
  · intro d hd
    rcases cases' d hd with rfl | rfl | e
    · rw [pa, color]
    · rw [pb, color]
    rw [same d e]
    exact k.color d e
  · have bal (d) (hd : d ∈ q) : Balanced (F * P) w d := by
      have z := k.balance d hd
      rw [vert] at z
      by_contra m
      exact (marked_combine va ac (mem_erase.mp hd).1).mpr m z
    intro d hd
    rcases cases' d hd with rfl | rfl | e
    · have e : (F * P).SameCycle d c := va ▸ (SameCycle.refl _ _).apply_right
      by_contra m
      exact (marked_iff e).mp m (bal c (by simp [q, ac.symm, nbc.symm, hc]))
    · exact (balanced_fixed vb).mpr unit
    exact bal _ e
  have hq : cycles q (shorten F a b c) = 1 :=
    classes_one (a := c) (by simp [q, ac.symm, nbc.symm, hc])
      (fun d hd => (shorten_face h ha ab bc ac unit).single _ (by simp [ac.symm, nbc.symm, hc])
        d hd)
  have hs : a ∈ s.erase b := mem_erase.mpr ⟨nab, ha⟩
  have cj := cycles_split ha hb nab
    (show P.SameCycle a b from pa ▸ (SameCycle.refl _ _).apply_right)
  rw [show P = swap a b * J from rfl, ← mul_assoc, swap_mul_self, one_mul,
    erase_fixed hb jb, erase_fixed hs ja] at cj
  have cv := cycles_split ha hc ac
    (show (F * P).SameCycle a c from va ▸ (SameCycle.refl _ _).apply_right)
  have fa : (swap a c * (F * P)) a = a := by rw [Perm.mul_apply, va, swap_apply_right]
  have fb : (swap a c * (F * P)) b = b := by
    rw [Perm.mul_apply, vb, swap_apply_of_ne_of_ne nab.symm nbc]
  rw [erase_fixed hb fb, erase_fixed hs fa] at cv
  have ct := k.count
  rw [vert, hq] at ct
  have card₁ := card_erase_add_one hb
  have card₂ := card_erase_add_one hs
  change cycles s (swap a b * J) + cycles s (F * P) = s.card + 1
  omega

omit [DecidableEq D] in
/-- On a finite dart type, pair the sides of a single balanced boundary when every
such boundary for the given subgroups, types and colors has an identity turn. The
pairing preserves colors and all vertex products are trivial. -/
theorem Boundary.pair {s : Finset D} {F : Perm D} {w : D → G}
    (h : Boundary U s F t p w)
    (unit : ∀ q P u, Boundary U q P t p u → ∃ d ∈ q, u d = 1) :
    ∃ J, Pairing s F J t p w := by
  classical
  obtain ⟨b, hb, e⟩ := unit _ _ _ h
  let a := F.symm b
  have ab : F a = b := F.apply_symm_apply b
  have ha := (h.closed a).mp (ab.symm ▸ hb)
  by_cases ba : F b = a
  · exact ⟨_, pair_only h ha ab ba e⟩
  have k := shorten_face h ha ab rfl (Ne.symm ba) e
  obtain ⟨J, hp⟩ := k.pair unit
  exact ⟨_, restore h ha ab rfl (Ne.symm ba) e hp⟩
termination_by s.card
decreasing_by
  classical
  exact card_erase_le.trans_lt (card_erase_lt_of_mem hb)

end MathlibExt.GroupTheory.PeriodicStabilizer
