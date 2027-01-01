/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Frame

/-!
# The only collinear triples of macro points

Specialize any one center to either end of its chord without moving two other marks.
A persistent collinearity would then have to survive all choices of endpoints on the
parabola. Two distinct pairs cannot have the same two endpoints.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

variable {n : ℕ} {a b c : Mark n} {e f : Slot n} {v : Fin 3 → ℝ}

private def tag : Mark n → ℝ
  | .inl _ => -1
  | .inr i => i.val

private def ends : Mark n → Hull n → Prop
  | .inl u, p => p = u
  | .inr i, p => p = hub i.lo ∨ p = hub i.hi

private theorem hub_ne (i : Slot n) : hub i.lo ≠ hub i.hi := by
  exact fun h => i.lt.ne (congrArg Prod.fst h)

private theorem tag_ne (h : Sum.inr e ≠ a) : (e.val : ℝ) ≠ tag a := by
  cases a with
  | inl => rw [tag]; exact ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) e.val])
  | inr f =>
    rw [tag]
    intro he
    exact h (congrArg Sum.inr (Fin.ext (Nat.cast_injective he)))

private theorem fixed (a : Mark n) {u w : Fin 3 → ℝ} (h : quad u (tag a) = quad w (tag a)) :
    loc u a = loc w a := by
  cases a with
  | inl => rfl
  | inr e => rw [tag] at h; simp only [loc, h]

private theorem vary (v : Fin 3 → ℝ) (hab : a ≠ b) (hac : a ≠ c) {p : Hull n} (hp : ends a p) :
    ∃ w, loc w a = loc v (.inl p) ∧ loc w b = loc v b ∧ loc w c = loc v c := by
  cases a with
  | inl u =>
    obtain rfl : p = u := hp
    exact ⟨v,rfl,rfl,rfl⟩
  | inr i =>
    have specialize (t : ℝ) := set_quad v (tag_ne hab) (tag_ne hac) (t - scale n)
    rcases hp with rfl | rfl
    · obtain ⟨w,h₁,h₂,h₃⟩ := specialize 0
      exact ⟨w, by simp [loc, h₁], fixed _ h₂, fixed _ h₃⟩
    · obtain ⟨w,h₁,h₂,h₃⟩ := specialize (3 * scale n)
      have h : (scale n : ℝ) + quad w i.val = 3 * scale n := by rw [h₁]; ring
      exact ⟨w, by simp [loc, h], fixed _ h₂, fixed _ h₃⟩

private theorem hull_inj (v : Fin 3 → ℝ) {p q : Hull n}
    (he : (loc v (.inl p)).1 = (loc v (.inl q)).1) : p = q := by
  have hs : 0 < (scale n : ℝ) := by exact_mod_cast scale_pos n
  simp only [loc, Prod.smul_mk, smul_eq_mul] at he
  exact base_injective (Int.cast_injective (mul_left_cancel₀ (by positivity) he))

private theorem curve (v : Fin 3 → ℝ) (p q r : Hull n)
    (h : area (loc v (.inl p)) (loc v (.inl q)) (loc v (.inl r)) = 0) :
    p = q ∨ p = r ∨ q = r := by
  have hs : 0 < (scale n : ℝ) := by exact_mod_cast scale_pos n
  have hd : area (loc v (.inl p)) (loc v (.inl q)) (loc v (.inl r)) =
      (3 * (scale n : ℝ))^2 * ((baseX q : ℝ) - baseX p) *
      ((baseX r : ℝ) - baseX p) * ((baseX r : ℝ) - baseX q) := by
    simp only [loc, Prod.smul_mk, smul_eq_mul, area]
    ring
  rw [hd] at h
  have h₀ : (3 * (scale n : ℝ))^2 ≠ 0 := by positivity
  simp only [mul_eq_zero, h₀, false_or, sub_eq_zero, Int.cast_inj, base_injective.eq_iff] at h
  grind

private theorem choose_ends (h : Stable v n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he : area (loc v a) (loc v b) (loc v c) = 0)
    {p q r : Hull n} (hp : ends a p) (hq : ends b q) (hr : ends c r) :
    p = q ∨ p = r ∨ q = r := by
  obtain ⟨x,hx,_,_⟩ := vary v hab hac hp
  obtain ⟨y,hy,hy',_⟩ := vary x hab.symm hbc hq
  obtain ⟨z,hz,hz',hz''⟩ := vary y hac.symm hbc.symm hr
  have ha := h.line _ _ _ he z
  rw [hz', hy', hx, hz'', hy, hz] at ha
  exact curve v p q r ha

private theorem separate_pairs (hef : e ≠ f) (r : Hull n) :
    ∃ p q, ends (.inr e) p ∧ ends (.inr f) q ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  have h₀ := hub_ne e
  have h₁ := hub_ne f
  have h₂ : ¬ (hub e.lo = hub f.lo ∧ hub e.hi = hub f.hi) := fun h =>
    hef (Slot.unique (congrArg Prod.fst h.1) (congrArg Prod.fst h.2))
  have h₃ : ¬ (hub e.lo = hub f.hi ∧ hub e.hi = hub f.lo) := by
    rintro ⟨hl,hh⟩
    have h := e.lt
    rw [show e.lo = f.hi from congrArg Prod.fst hl,
      show e.hi = f.lo from congrArg Prod.fst hh] at h
    exact h.not_ge f.lt.le
  by_contra! h
  have bad (p q : Hull n) (hp : ends (.inr e) p) (hq : ends (.inr f) q) :
      p = q ∨ p = r ∨ q = r := by
    by_cases h' : p = q
    · exact .inl h'
    · exact .inr (or_iff_not_imp_left.mpr (h p q hp hq h'))
  have h₄ := bad _ _ (.inl rfl) (.inl rfl)
  have h₅ := bad _ _ (.inr rfl) (.inl rfl)
  have h₆ := bad _ _ (.inl rfl) (.inr rfl)
  have h₇ := bad _ _ (.inr rfl) (.inr rfl)
  grind

/-- At stable coefficients the horizontal coordinates of all macro points are distinct. -/
theorem Stable.injective (h : Stable v n) : Function.Injective (fun a : Mark n => (loc v a).1) := by
  have sep {i : Slot n} {a : Mark n} (hne : Sum.inr i ≠ a)
      (hx : (loc v (.inr i)).1 = (loc v a).1) : False := by
    have eq (p : Hull n) (hp : ends (.inr i) p) : (loc v (.inl p)).1 = (loc v a).1 := by
      obtain ⟨w, hw, he, _⟩ := vary v hne hne hp
      rw [← hw, ← he, h.same _ _ hx]
    exact hub_ne i (hull_inj v ((eq _ (.inl rfl)).trans (eq _ (.inr rfl)).symm))
  intro a b he
  by_contra hne
  cases a with
  | inr => exact sep hne he
  | inl a =>
    cases b with
    | inr => exact sep (fun h => hne h.symm) he.symm
    | inl b => exact hne (congrArg Sum.inl (hull_inj v he))

/-- If a center and two other distinct marks are collinear at stable coefficients, the
other marks are exactly its two hubs, in either order. -/
theorem Stable.exception (h : Stable v n) (ha : Sum.inr e ≠ a) (hb : Sum.inr e ≠ b)
    (hne : a ≠ b) (he : area (loc v (.inr e)) (loc v a) (loc v b) = 0) :
    (a = .inl (hub e.lo) ∧ b = .inl (hub e.hi)) ∨
    (a = .inl (hub e.hi) ∧ b = .inl (hub e.lo)) := by
  have hbad {p q r : Hull n} (hp : ends (.inr e) p) (hq : ends a q) (hr : ends b r) :=
    choose_ends h ha hb hne he hp hq hr
  cases a with
  | inr f =>
    obtain ⟨r, hr⟩ : ∃ r, ends b r := by
      cases b with
      | inl u => exact ⟨u, rfl⟩
      | inr j => exact ⟨_, .inl rfl⟩
    obtain ⟨p,q,hp,hq,h₁,h₂,h₃⟩ := separate_pairs (e := e) (f := f)
      (fun h => ha (congrArg Sum.inr h)) r
    exact (hbad hp hq hr).elim (fun h => (h₁ h).elim)
      (fun h => (h₃ (h.resolve_left h₂)).elim)
  | inl q =>
    cases b with
    | inr f =>
      obtain ⟨p,r,hp,hr,h₁,h₂,h₃⟩ := separate_pairs (e := e) (f := f)
        (fun h => hb (congrArg Sum.inr h)) q
      exact (hbad hp (show ends (.inl q) q from rfl) hr).elim (fun h => (h₂ h).elim)
        (fun h => (h₃ (h.resolve_left h₁).symm).elim)
    | inl r =>
      have h₁ := hbad (p := hub e.lo) (.inl rfl) (q := q) rfl (r := r) rfl
      have h₂ := hbad (p := hub e.hi) (.inr rfl) (q := q) rfl (r := r) rfl
      have h₃ := hub_ne e
      grind

/-- The integer test for acceptable macro points: distinct horizontal coordinates and
no collinearity involving a center except with its two hubs. -/
structure Clean (t : Coeff n) : Prop where
  inj : Function.Injective (fun a => (macroPt t a).1)
  only : ∀ e : Slot n, ∀ a b, Sum.inr e ≠ a → Sum.inr e ≠ b → a ≠ b →
    area (macroPt t (.inr e)) (macroPt t a) (macroPt t b) = 0 →
    (a = .inl (hub e.lo) ∧ b = .inl (hub e.hi)) ∨
    (a = .inl (hub e.hi) ∧ b = .inl (hub e.lo))

/-- Some bounded triple passes the integer macro test. -/
theorem clean_exists (n : ℕ) : ∃ t : Coeff n, Clean t := by
  obtain ⟨t,ht⟩ := stable_exists n
  refine ⟨t, ?_, ?_⟩
  · intro a b he
    apply ht.injective
    simp only [loc_eq, he]
  · intro e a b ha hb hne he
    apply ht.exception ha hb hne
    simp only [loc_eq, area]
    unfold area at he
    exact_mod_cast he

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
