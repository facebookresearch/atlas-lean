/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import MathlibExt.GroupTheory.KourovkaNotebookShared
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import MathlibExt.GroupTheory.FreeGroup.ResiduallyFinite
import MathlibExt.GroupTheory.UnitriangularSylow

/-!
# Conjugacy separability of free groups

Two elements of a free group whose images are conjugate in every finite quotient are conjugate.
-/

open MathlibExt.GroupTheory.KourovkaNotebookShared (IsConjugacySeparable)

section Walk

variable {α : Type*} {X : Type*} (σ : α → Equiv.Perm X)

/- The action of one signed letter through a family of permutations. -/
private def stepL (l : α × Bool) (x : X) : X :=
  if l.2 then σ l.1 x else (σ l.1)⁻¹ x

/- Letters applied in the order of the list (the head acts first). -/
private def walk (x : X) (t : List (α × Bool)) : X :=
  t.foldl (fun y l => stepL σ l y) x

private theorem walk_cons (x : X) (l : α × Bool) (t : List (α × Bool)) :
    walk σ x (l :: t) = walk σ (stepL σ l x) t := rfl

private theorem walk_append (x : X) (t t' : List (α × Bool)) :
    walk σ x (t ++ t') = walk σ (walk σ x t) t' := by
  simp [walk, List.foldl_append]

private theorem lift_mk_eq_walk (w : List (α × Bool)) (x : X) :
    FreeGroup.lift σ (FreeGroup.mk w) x = walk σ x w.reverse := by
  induction w with
  | nil => simp [walk, ← FreeGroup.one_eq_mk]
  | cons l w ih =>
    have hmk : FreeGroup.mk (l :: w) = FreeGroup.mk [l] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]; rfl
    rw [hmk, map_mul, Equiv.Perm.mul_apply, ih, List.reverse_cons, walk_append]
    rcases l with ⟨a, b⟩
    cases b
    · have : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := by
        rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
      simp [walk, stepL, this]
    · have : FreeGroup.mk [(a, true)] = FreeGroup.of a := rfl
      simp [walk, stepL, this]

end Walk

section Cycle

variable {α : Type*} [DecidableEq α] {ℓ : ℕ} [NeZero ℓ] (c : ZMod ℓ → α × Bool)
  {Q : Type*} [Group Q] [DecidableEq Q] (q : FreeGroup α →* Q)
  (hc : ∀ i : ZMod ℓ, (c i).1 = (c (i + 1)).1 → (c i).2 = (c (i + 1)).2)

/- The inverse of a signed letter. -/
private def invL (l : α × Bool) : α × Bool := (l.1, !l.2)

/- The partial `a`-successor on the positions of the cycle reading `c`. -/
private def nxt (a : α) (p : ZMod ℓ) : Option (ZMod ℓ) :=
  if c (p - 1) = (a, true) then some (p - 1) else if c p = (a, false) then some (p + 1) else none

omit [NeZero ℓ] in
private theorem nxt_of_true {a : α} {p : ZMod ℓ} (h : c (p - 1) = (a, true)) :
    nxt c a p = some (p - 1) := by
  simp [nxt, h]

include hc in
omit [NeZero ℓ] in
private theorem nxt_of_false {a : α} {p : ZMod ℓ} (h : c p = (a, false)) :
    nxt c a p = some (p + 1) := by
  have h1 : c (p - 1) ≠ (a, true) := fun h' => by
    have := hc (p - 1)
    rw [sub_add_cancel, h, h'] at this
    simp at this
  simp [nxt, h, h1]

omit [NeZero ℓ] in
private theorem nxt_eq_some {a : α} {p r : ZMod ℓ} (h : nxt c a p = some r) :
    (c (p - 1) = (a, true) ∧ r = p - 1) ∨ (c p = (a, false) ∧ r = p + 1) := by
  unfold nxt at h
  by_cases h1 : c (p - 1) = (a, true)
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h
    exact Or.inl ⟨h1, h.symm⟩
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : c p = (a, false)
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h
      exact Or.inr ⟨h2, h.symm⟩
    · simp [h2] at h

include hc in
omit [NeZero ℓ] in
private theorem nxt_injective {a : α} {p p' r : ZMod ℓ} (h : nxt c a p = some r)
    (h' : nxt c a p' = some r) : p = p' := by
  rcases nxt_eq_some c h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
    rcases nxt_eq_some c h' with ⟨h2, e⟩ | ⟨h2, e⟩
  · exact sub_left_injective e
  · exfalso
    have := hc p'
    rw [← e, h2, h1] at this
    simp at this
  · exfalso
    have := hc p
    rw [e, h1, h2] at this
    simp at this
  · exact add_left_injective _ e

include hc in
private theorem exists_extP (a : α) :
    ∃ e : Equiv.Perm (ZMod ℓ), ∀ p r, nxt c a p = some r → e p = r := by
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair
    (fun x : {p : ZMod ℓ // (nxt c a p).isSome} => x.val)
    (fun x : {p : ZMod ℓ // (nxt c a p).isSome} => (nxt c a x.val).get x.2)
    Subtype.val_injective (fun x y hxy => Subtype.ext (nxt_injective c hc
      (Option.eq_some_of_isSome x.2 |>.trans (congrArg some hxy))
      (Option.eq_some_of_isSome y.2)))
  refine ⟨e, fun p r h => ?_⟩
  have := he ⟨p, by simp [h]⟩
  simpa [h] using this

/- A permutation of the positions extending the partial `a`-successor. -/
private noncomputable def extP (a : α) : Equiv.Perm (ZMod ℓ) := (exists_extP c hc a).choose

private theorem extP_spec {a : α} {p r : ZMod ℓ} (h : nxt c a p = some r) : extP c hc a p = r :=
  (exists_extP c hc a).choose_spec p r h

/- Exchange each position lacking an outgoing `a`-edge with the base point of its gadget. -/
private def swapS (a : α) : ZMod ℓ ⊕ ((α × ZMod ℓ) × Q) → ZMod ℓ ⊕ ((α × ZMod ℓ) × Q)
  | .inl p => if nxt c a p = none then .inr ((a, p), 1) else .inl p
  | .inr ((b, p), y) => if b = a ∧ nxt c a p = none ∧ y = 1 then .inl p else .inr ((b, p), y)

omit [NeZero ℓ] in
private theorem swapS_involutive (a : α) : Function.Involutive (swapS c (Q := Q) a) := by
  intro x
  rcases x with p | ⟨⟨b, p⟩, y⟩
  · by_cases h : nxt c a p = none <;> simp [swapS, h]
  · by_cases h : b = a ∧ nxt c a p = none ∧ y = 1
    · obtain ⟨rfl, h2, rfl⟩ := h
      simp [swapS, h2]
    · simp only [swapS, h, ite_false]

/- The permutation acting by `extP` on positions and by `q a` on gadgets. -/
private noncomputable def tauP (a : α) : Equiv.Perm (ZMod ℓ ⊕ ((α × ZMod ℓ) × Q)) :=
  Equiv.sumCongr (extP c hc a)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft (q (FreeGroup.of a))))

/- The permutation by which the generator `a` acts on the cycle with its gadgets. -/
private noncomputable def sigmaP (a : α) : Equiv.Perm (ZMod ℓ ⊕ ((α × ZMod ℓ) × Q)) :=
  tauP c q hc a * (swapS_involutive c a).toPerm

private theorem sigmaP_apply (a : α) (x : ZMod ℓ ⊕ ((α × ZMod ℓ) × Q)) :
    sigmaP c q hc a x = tauP c q hc a (swapS c a x) := rfl

private theorem sigmaP_inv_apply (a : α) (x : ZMod ℓ ⊕ ((α × ZMod ℓ) × Q)) :
    (sigmaP c q hc a)⁻¹ x = swapS c a ((tauP c q hc a)⁻¹ x) := by
  rw [sigmaP, mul_inv_rev, Equiv.Perm.mul_apply]
  rfl

omit [DecidableEq Q] in
private theorem tauP_inl (a : α) (p : ZMod ℓ) :
    tauP c q hc a (.inl p) = .inl (extP c hc a p) := rfl

omit [DecidableEq Q] in
private theorem tauP_inr (a : α) (d : α × ZMod ℓ) (y : Q) :
    tauP c q hc a (.inr (d, y)) = .inr (d, q (FreeGroup.of a) * y) := rfl

omit [DecidableEq Q] in
private theorem tauP_inv_inl (a : α) (p : ZMod ℓ) :
    (tauP c q hc a)⁻¹ (.inl p) = .inl ((extP c hc a)⁻¹ p) := rfl

omit [DecidableEq Q] in
private theorem tauP_inv_inr (a : α) (d : α × ZMod ℓ) (y : Q) :
    (tauP c q hc a)⁻¹ (.inr (d, y)) = .inr (d, (q (FreeGroup.of a))⁻¹ * y) := rfl

omit [NeZero ℓ] in
private theorem swapS_inl_of_ne {a : α} {p : ZMod ℓ} (h : nxt c a p ≠ none) :
    swapS c (Q := Q) a (.inl p) = .inl p := by
  simp [swapS, h]

omit [NeZero ℓ] [DecidableEq Q] in
private theorem nxt_ne_none_of_eq_some {a : α} {p r : ZMod ℓ} (h : nxt c a p = some r) :
    nxt c a p ≠ none := by
  simp [h]

/- Reading the letter before a position moves one step back along the cycle. -/
private theorem step_back (p : ZMod ℓ) :
    stepL (sigmaP c q hc) (c (p - 1)) (.inl p) = .inl (p - 1) := by
  rcases h : c (p - 1) with ⟨a, b⟩
  cases b
  · have hn : nxt c a (p - 1) = some p := by
      rw [nxt_of_false c hc h, sub_add_cancel]
    have he : (extP c hc a)⁻¹ p = p - 1 := by
      rw [Equiv.Perm.inv_eq_iff_eq, extP_spec c hc hn]
    simp only [stepL, Bool.false_eq_true, ↓reduceIte, sigmaP_inv_apply, tauP_inv_inl, he]
    exact swapS_inl_of_ne c (nxt_ne_none_of_eq_some c hn)
  · have hn : nxt c a p = some (p - 1) := nxt_of_true c h
    simp only [stepL, ↓reduceIte, sigmaP_apply, swapS_inl_of_ne c (nxt_ne_none_of_eq_some c hn),
      tauP_inl, extP_spec c hc hn]

/- Reading the inverse of the letter at a position moves one step forward along the cycle. -/
private theorem step_fwd (p : ZMod ℓ) :
    stepL (sigmaP c q hc) (invL (c p)) (.inl p) = .inl (p + 1) := by
  rcases h : c p with ⟨a, b⟩
  cases b
  · have hn : nxt c a p = some (p + 1) := nxt_of_false c hc h
    simp only [invL, Bool.not_false, stepL, ↓reduceIte, sigmaP_apply,
      swapS_inl_of_ne c (nxt_ne_none_of_eq_some c hn), tauP_inl, extP_spec c hc hn]
  · have hn : nxt c a (p + 1) = some p := by
      rw [nxt_of_true c (by rw [add_sub_cancel_right]; exact h), add_sub_cancel_right]
    have he : (extP c hc a)⁻¹ p = p + 1 := by
      rw [Equiv.Perm.inv_eq_iff_eq, extP_spec c hc hn]
    simp only [invL, Bool.not_true, stepL, Bool.false_eq_true, ↓reduceIte, sigmaP_inv_apply,
      tauP_inv_inl, he]
    exact swapS_inl_of_ne c (nxt_ne_none_of_eq_some c hn)

/- A step between two positions of the cycle reads the letter before or the inverse of the
letter at the starting position. -/
private theorem step_inl_inl {l : α × Bool} {p r : ZMod ℓ}
    (h : stepL (sigmaP c q hc) l (.inl p) = .inl r) : l = c (p - 1) ∨ l = invL (c p) := by
  rcases l with ⟨a, b⟩
  cases b
  · simp only [stepL, Bool.false_eq_true, ↓reduceIte, sigmaP_inv_apply, tauP_inv_inl] at h
    set p' := (extP c hc a)⁻¹ p with hp'
    have hp : extP c hc a p' = p := by rw [hp']; simp
    by_cases hn : nxt c a p' = none
    · simp [swapS, hn] at h
    · obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.mp hn
      have := extP_spec c hc hr'
      rw [hp] at this
      subst this
      rcases nxt_eq_some c hr' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        rw [← h2] at h1
        simp [invL, h1]
      · left
        have : p - 1 = p' := by rw [h2]; ring
        rw [this, h1]
  · simp only [stepL, ↓reduceIte, sigmaP_apply] at h
    by_cases hn : nxt c a p = none
    · simp [swapS, hn, tauP_inr] at h
    · obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.mp hn
      rcases nxt_eq_some c hr' with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl h1.symm
      · right
        simp [invL, h1]

/- A step from a position into a gadget enters at one of its two ports. -/
private theorem step_inl_inr {l : α × Bool} {p : ZMod ℓ} {d : α × ZMod ℓ} {y : Q}
    (h : stepL (sigmaP c q hc) l (.inl p) = .inr (d, y)) :
    (l = (d.1, true) ∧ d.2 = p ∧ nxt c d.1 p = none ∧ y = q (FreeGroup.of d.1)) ∨
      (l = (d.1, false) ∧ nxt c d.1 d.2 = none ∧ y = 1 ∧ extP c hc d.1 d.2 = p) := by
  rcases l with ⟨a, b⟩
  cases b
  · simp only [stepL, Bool.false_eq_true, ↓reduceIte, sigmaP_inv_apply, tauP_inv_inl] at h
    by_cases hn : nxt c a ((extP c hc a)⁻¹ p) = none
    · simp only [swapS, hn, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      right
      exact ⟨rfl, hn, rfl, by simp⟩
    · simp only [swapS, hn, ↓reduceIte] at h
      exact absurd h Sum.inl_ne_inr
  · simp only [stepL, ↓reduceIte, sigmaP_apply] at h
    by_cases hn : nxt c a p = none
    · simp only [swapS, hn, ↓reduceIte, tauP_inr, mul_one, Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      left
      exact ⟨rfl, rfl, hn, rfl⟩
    · simp [swapS, hn, tauP_inl] at h

/- A step inside a gadget multiplies its coordinate by the letter. -/
private theorem step_inr_inr {l : α × Bool} {d d' : α × ZMod ℓ} {y y' : Q}
    (h : stepL (sigmaP c q hc) l (.inr (d, y)) = .inr (d', y')) :
    d' = d ∧ y' = q (FreeGroup.mk [l]) * y := by
  rcases l with ⟨a, b⟩
  rcases d with ⟨b', p⟩
  cases b
  · have hmk : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := by
      rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
    simp only [stepL, Bool.false_eq_true, ↓reduceIte, sigmaP_inv_apply, tauP_inv_inr] at h
    by_cases hn : b' = a ∧ nxt c a p = none ∧ (q (FreeGroup.of a))⁻¹ * y = 1
    · simp [swapS, hn] at h
    · simp only [swapS, hn, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, by rw [hmk, map_inv]⟩
  · simp only [stepL, ↓reduceIte, sigmaP_apply] at h
    by_cases hn : b' = a ∧ nxt c a p = none ∧ y = 1
    · simp [swapS, hn, tauP_inl] at h
    · simp only [swapS, hn, ↓reduceIte, tauP_inr, Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩

/- A step from a gadget back to the cycle leaves through one of its two ports. -/
private theorem step_inr_inl {l : α × Bool} {d : α × ZMod ℓ} {y : Q} {r : ZMod ℓ}
    (h : stepL (sigmaP c q hc) l (.inr (d, y)) = .inl r) :
    nxt c d.1 d.2 = none ∧ ((l = (d.1, true) ∧ y = 1) ∨
      (l = (d.1, false) ∧ y = q (FreeGroup.of d.1))) := by
  rcases l with ⟨a, b⟩
  rcases d with ⟨b', p⟩
  cases b
  · simp only [stepL, Bool.false_eq_true, ↓reduceIte, sigmaP_inv_apply, tauP_inv_inr] at h
    by_cases hn : b' = a ∧ nxt c a p = none ∧ (q (FreeGroup.of a))⁻¹ * y = 1
    · obtain ⟨rfl, h2, h3⟩ := hn
      refine ⟨h2, Or.inr ⟨rfl, ?_⟩⟩
      rw [inv_mul_eq_one] at h3
      exact h3.symm
    · simp [swapS, hn] at h
  · simp only [stepL, ↓reduceIte, sigmaP_apply] at h
    by_cases hn : b' = a ∧ nxt c a p = none ∧ y = 1
    · obtain ⟨rfl, h2, rfl⟩ := hn
      exact ⟨h2, Or.inl ⟨rfl, rfl⟩⟩
    · simp [swapS, hn, tauP_inr] at h

/- A walk all of whose prefixes stay in gadgets stays in one gadget and multiplies its
coordinate by the word read. -/
private theorem walk_gadget (t : List (α × Bool)) (d : α × ZMod ℓ) (y : Q)
    (h : ∀ t', t' <+: t → ∃ d' y', walk (sigmaP c q hc) (.inr (d, y)) t' = .inr (d', y')) :
    walk (sigmaP c q hc) (.inr (d, y)) t = .inr (d, q (FreeGroup.mk t.reverse) * y) := by
  induction t generalizing y with
  | nil => simp [walk, ← FreeGroup.one_eq_mk]
  | cons l t ih =>
    obtain ⟨d', y', h1⟩ := h [l] (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
    change stepL (sigmaP c q hc) l (.inr (d, y)) = .inr (d', y') at h1
    obtain ⟨rfl, rfl⟩ := step_inr_inr c q hc h1
    rw [walk_cons, h1, ih]
    · rw [List.reverse_cons, ← FreeGroup.mul_mk, map_mul, mul_assoc]
    · intro t' ht'
      obtain ⟨d'', y'', h2⟩ := h (l :: t') (List.cons_prefix_cons.mpr ⟨rfl, ht'⟩)
      rw [walk_cons, h1] at h2
      exact ⟨d'', y'', h2⟩

/- A walk from a gadget that ends on the cycle leaves the gadgets at some first step. -/
private theorem exists_first_exit (t : List (α × Bool)) (x : ZMod ℓ ⊕ ((α × ZMod ℓ) × Q))
    (hx : ∃ d y, x = .inr (d, y)) (ht : ∃ r, walk (sigmaP c q hc) x t = .inl r) :
    ∃ s e t₂, t = s ++ e :: t₂ ∧
      (∀ s', s' <+: s → ∃ d y, walk (sigmaP c q hc) x s' = .inr (d, y)) ∧
      ∃ r, stepL (sigmaP c q hc) e (walk (sigmaP c q hc) x s) = .inl r := by
  induction t generalizing x with
  | nil =>
    obtain ⟨d, y, rfl⟩ := hx
    obtain ⟨r, hr⟩ := ht
    exact absurd hr (by simp [walk])
  | cons l t ih =>
    rcases hl : stepL (sigmaP c q hc) l x with r | ⟨d', y'⟩
    · refine ⟨[], l, t, rfl, fun s' hs' => ?_, r, hl⟩
      rw [List.prefix_nil.mp hs']
      exact hx
    · obtain ⟨s, e, t₂, rfl, hs, he⟩ :=
        ih (stepL (sigmaP c q hc) l x) ⟨d', y', hl⟩ (by rwa [walk_cons] at ht)
      refine ⟨l :: s, e, t₂, rfl, fun s' hs' => ?_, by rwa [walk_cons]⟩
      rcases s' with _ | ⟨l', s''⟩
      · exact hx
      · obtain ⟨rfl, hs''⟩ := List.cons_prefix_cons.mp hs'
        rw [walk_cons]
        exact hs s'' hs''

omit [DecidableEq α] in
private theorem isReduced_reverse {L : List (α × Bool)} (h : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced L.reverse := by
  unfold FreeGroup.IsReduced at *
  rw [List.isChain_reverse]
  exact h.imp fun a b hab hb => (hab hb.symm).symm

/- A short reduced walk between two positions of the cycle never enters a gadget, provided no
nontrivial reduced word of length at most `L` vanishes in `Q`. -/
private theorem walk_inl_prefix (L : ℕ)
    (hq : ∀ w : List (α × Bool), FreeGroup.IsReduced w → w ≠ [] → w.length ≤ L →
      q (FreeGroup.mk w) ≠ 1)
    (t : List (α × Bool)) (ht : FreeGroup.IsReduced t) (hlen : t.length ≤ L) (p : ZMod ℓ)
    (hend : ∃ r, walk (sigmaP c q hc) (.inl p) t = .inl r) :
    ∀ t', t' <+: t → ∃ r, walk (sigmaP c q hc) (.inl p) t' = .inl r := by
  induction t generalizing p with
  | nil =>
    intro t' ht'
    rw [List.prefix_nil.mp ht']
    exact ⟨p, rfl⟩
  | cons l t ih =>
    rcases hl : stepL (sigmaP c q hc) l (.inl p) with p₁ | ⟨d, y⟩
    · have ih' := ih (ht.infix ⟨[l], [], by simp⟩) (by simp at hlen; omega) p₁
        (by rwa [walk_cons, hl] at hend)
      intro t' ht'
      rcases t' with _ | ⟨l', t''⟩
      · exact ⟨p, rfl⟩
      · obtain ⟨rfl, ht''⟩ := List.cons_prefix_cons.mp ht'
        rw [walk_cons, hl]
        exact ih' t'' ht''
    · exfalso
      rw [walk_cons, hl] at hend
      obtain ⟨s, e, t₂, rfl, hs, r, he⟩ := exists_first_exit c q hc t _ ⟨d, y, rfl⟩ hend
      rw [walk_gadget c q hc s d y hs] at he
      obtain ⟨-, hexit⟩ := step_inr_inl c q hc he
      have hred : FreeGroup.IsReduced (l :: (s ++ e :: t₂)) := ht
      have hlen' : s.length + 2 ≤ L := by simp at hlen; omega
      have hpre : FreeGroup.IsReduced (l :: s) :=
        hred.infix ⟨[], e :: t₂, by simp⟩
      have hsuf : FreeGroup.IsReduced (s ++ [e]) :=
        hred.infix ⟨[l], t₂, by simp⟩
      have hs1 : s ≠ [] → q (FreeGroup.mk s.reverse) ≠ 1 := fun hne =>
        hq _ (isReduced_reverse (hpre.infix ⟨[l], [], by simp⟩)) (by simpa using hne)
          (by simp; omega)
      have hmkf : FreeGroup.mk [(d.1, false)] = (FreeGroup.of d.1)⁻¹ := by
        rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
      rcases step_inl_inr c q hc hl with ⟨rfl, -, -, rfl⟩ | ⟨rfl, -, rfl, -⟩ <;>
        rcases hexit with ⟨rfl, hy'⟩ | ⟨rfl, hy'⟩
      · apply hq ((d.1, true) :: s).reverse (isReduced_reverse hpre) (by simp) (by simp; omega)
        rw [List.reverse_cons, ← FreeGroup.mul_mk, map_mul]
        exact hy'
      · rcases s with _ | ⟨l', s'⟩
        · simp [FreeGroup.IsReduced] at hred
        · apply hs1 (List.cons_ne_nil _ _)
          exact mul_right_cancel (hy'.trans (one_mul _).symm)
      · rcases s with _ | ⟨l', s'⟩
        · simp [FreeGroup.IsReduced] at hred
        · apply hs1 (List.cons_ne_nil _ _)
          simpa using hy'
      · apply hq (s ++ [(d.1, false)]).reverse (isReduced_reverse hsuf) (by simp) (by simp; omega)
        rw [List.reverse_append, List.reverse_singleton, ← FreeGroup.mul_mk, map_mul, hmkf,
          map_inv, ← hy', mul_one, inv_mul_cancel]

/- A reduced walk that stays on the cycle runs around it in one direction. -/
private theorem walk_inl_cases (t : List (α × Bool)) (ht : FreeGroup.IsReduced t) (p : ZMod ℓ)
    (hall : ∀ t', t' <+: t → ∃ r, walk (sigmaP c q hc) (.inl p) t' = .inl r) :
    (walk (sigmaP c q hc) (.inl p) t = .inl (p - t.length) ∧
        ∀ i (hi : i < t.length), t[i] = c (p - 1 - i)) ∨
      (walk (sigmaP c q hc) (.inl p) t = .inl (p + t.length) ∧
        ∀ i (hi : i < t.length), t[i] = invL (c (p + i))) := by
  induction t generalizing p with
  | nil => left; simp [walk]
  | cons l t ih =>
    obtain ⟨r, hr⟩ := hall [l] (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
    change stepL (sigmaP c q hc) l (.inl p) = .inl r at hr
    have hall' : ∀ p', stepL (sigmaP c q hc) l (.inl p) = .inl p' →
        ∀ t', t' <+: t → ∃ r, walk (sigmaP c q hc) (.inl p') t' = .inl r := by
      intro p' hp' t' ht'
      obtain ⟨r', h'⟩ := hall (l :: t') (List.cons_prefix_cons.mpr ⟨rfl, ht'⟩)
      rw [walk_cons, hp'] at h'
      exact ⟨r', h'⟩
    have htail : FreeGroup.IsReduced t := ht.infix ⟨[l], [], by simp⟩
    rcases step_inl_inl c q hc hr with hl | hl
    · subst hl
      have hstep := step_back c q hc p
      rcases ih htail (p - 1) (hall' _ hstep) with ⟨hw, hi⟩ | ⟨hw, hi⟩
      · left
        refine ⟨by rw [walk_cons, hstep, hw, List.length_cons]; congr 1; push_cast; ring,
          fun i hi' => ?_⟩
        rcases i with _ | i
        · simp
        · simp only [List.getElem_cons_succ]
          rw [hi i (by simpa using hi')]
          congr 1
          push_cast
          ring
      · rcases t with _ | ⟨l', t'⟩
        · left
          simp [hstep, walk]
        · exfalso
          have h0 := hi 0 (by simp)
          simp only [List.getElem_cons_zero, Nat.cast_zero, add_zero] at h0
          have := (List.isChain_cons_cons.mp ht).1
          rw [h0] at this
          simp [invL] at this
    · subst hl
      have hstep := step_fwd c q hc p
      rcases ih htail (p + 1) (hall' _ hstep) with ⟨hw, hi⟩ | ⟨hw, hi⟩
      · rcases t with _ | ⟨l', t'⟩
        · right
          simp [hstep, walk]
        · exfalso
          have h0 := hi 0 (by simp)
          simp only [List.getElem_cons_zero, Nat.cast_zero, sub_zero, add_sub_cancel_right] at h0
          have := (List.isChain_cons_cons.mp ht).1
          rw [h0] at this
          simp [invL] at this
      · right
        refine ⟨by rw [walk_cons, hstep, hw, List.length_cons]; congr 1; push_cast; ring,
          fun i hi' => ?_⟩
        rcases i with _ | i
        · simp
        · simp only [List.getElem_cons_succ]
          rw [hi i (by simpa using hi')]
          congr 2
          push_cast
          ring

omit [DecidableEq α] [NeZero ℓ] in
/- The word read along the cycle from position `p` for `m` steps. -/
private def cycWord (p : ZMod ℓ) (m : ℕ) : List (α × Bool) := List.ofFn fun i : Fin m => c (p + i)

omit [DecidableEq α] [NeZero ℓ] in
private theorem cycWord_add (p : ZMod ℓ) (a b : ℕ) :
    cycWord c p (a + b) = cycWord c p a ++ cycWord c (p + a) b := by
  simp only [cycWord, List.ofFn_add]
  congr 2
  funext j
  simp [add_assoc]

omit [DecidableEq α] [NeZero ℓ] in
private theorem mk_cycWord_mul (p : ZMod ℓ) (k : ℕ) :
    FreeGroup.mk (cycWord c p (k * ℓ)) = FreeGroup.mk (cycWord c p ℓ) ^ k := by
  induction k with
  | zero => simp [cycWord, ← FreeGroup.one_eq_mk]
  | succ k ih =>
    rw [Nat.succ_mul, cycWord_add, ← FreeGroup.mul_mk, ih, pow_succ]
    congr 3
    simp

omit [DecidableEq α] in
private theorem isConj_mk_cycWord (p : ZMod ℓ) (m : ℕ) (hm : (m : ZMod ℓ) = 0) :
    IsConj (FreeGroup.mk (cycWord c 0 m)) (FreeGroup.mk (cycWord c p m)) := by
  have h1 := cycWord_add c 0 p.val m
  have h2 := cycWord_add c 0 m p.val
  rw [add_comm m p.val, h1, zero_add, ZMod.natCast_zmod_val, zero_add, hm] at h2
  have h3 := congrArg FreeGroup.mk h2
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk] at h3
  refine isConj_iff.mpr ⟨(FreeGroup.mk (cycWord c 0 p.val))⁻¹, ?_⟩
  rw [inv_inv, mul_assoc, ← h3]
  group

omit [DecidableEq α] in
private theorem isReduced_rotate {A B : List (α × Bool)}
    (h : FreeGroup.IsCyclicallyReduced (A ++ B)) : FreeGroup.IsReduced (B ++ A) := by
  obtain ⟨hr, hcyc⟩ := h
  unfold FreeGroup.IsReduced at *
  rw [List.isChain_append] at hr ⊢
  obtain ⟨hA, hB, -⟩ := hr
  refine ⟨hB, hA, fun x hx y hy => hcyc x ?_ y ?_⟩
  · rw [List.getLast?_append]
    simp [Option.mem_def.mp hx]
  · rw [List.head?_append]
    simp [Option.mem_def.mp hy]

omit [DecidableEq α] in
private theorem isCyclicallyReduced_reverse {V : List (α × Bool)}
    (h : FreeGroup.IsCyclicallyReduced V) : FreeGroup.IsCyclicallyReduced V.reverse := by
  refine ⟨isReduced_reverse h.1, fun a ha b hb hab => ?_⟩
  rw [List.getLast?_reverse] at ha
  rw [List.head?_reverse] at hb
  exact (h.2 b hb a ha hab.symm).symm

omit [DecidableEq α] in
private theorem isConj_mk_append_comm (A B : List (α × Bool)) :
    IsConj (FreeGroup.mk (A ++ B)) (FreeGroup.mk (B ++ A)) := by
  refine isConj_iff.mpr ⟨(FreeGroup.mk A)⁻¹, ?_⟩
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  group

/- **Short loops of the cycle with gadgets.** If no nontrivial reduced word of length at most `L`
vanishes in `Q`, a cyclically reduced word of length at most `L` that fixes a point winds around
the cycle: its length is a multiple `k * ℓ` and it is conjugate to the `k`-th power of the cyclic
word or to its inverse. -/
private theorem fixed_point (L : ℕ)
    (hq : ∀ w : List (α × Bool), FreeGroup.IsReduced w → w ≠ [] → w.length ≤ L →
      q (FreeGroup.mk w) ≠ 1)
    (V : List (α × Bool)) (hV : FreeGroup.IsCyclicallyReduced V) (hne : V ≠ [])
    (hlen : V.length ≤ L) (x : ZMod ℓ ⊕ ((α × ZMod ℓ) × Q))
    (hx : FreeGroup.lift (sigmaP c q hc) (FreeGroup.mk V) x = x) :
    ∃ k : ℕ, V.length = k * ℓ ∧
      (IsConj (FreeGroup.mk V) (FreeGroup.mk (cycWord c 0 ℓ) ^ k) ∨
        IsConj (FreeGroup.mk V) (FreeGroup.mk (cycWord c 0 ℓ) ^ k)⁻¹) := by
  rw [lift_mk_eq_walk] at hx
  have hT := isCyclicallyReduced_reverse hV
  -- a rotation of the walk is a closed walk through a point of the cycle
  obtain ⟨t₀, p, hlen₀, hconj₀, hred₀, hclosed, hall⟩ :
      ∃ (t₀ : List (α × Bool)) (p : ZMod ℓ), t₀.length = V.length ∧
        IsConj (FreeGroup.mk V) (FreeGroup.mk t₀.reverse) ∧ FreeGroup.IsReduced t₀ ∧
        walk (sigmaP c q hc) (.inl p) t₀ = .inl p ∧
        ∀ t', t' <+: t₀ → ∃ r, walk (sigmaP c q hc) (.inl p) t' = .inl r := by
    by_cases hcore : ∃ t', t' <+: V.reverse ∧ ∃ r, walk (sigmaP c q hc) x t' = .inl r
    · obtain ⟨t', ⟨t'', ht⟩, r, hr⟩ := hcore
      have h1 : walk (sigmaP c q hc) (.inl r) t'' = x := by
        rw [← hr, ← walk_append, ht, hx]
      have hclosed : walk (sigmaP c q hc) (.inl r) (t'' ++ t') = .inl r := by
        rw [walk_append, h1, hr]
      have hred : FreeGroup.IsReduced (t'' ++ t') := isReduced_rotate (ht ▸ hT)
      have hlen' : (t'' ++ t').length = V.length := by
        rw [← List.length_reverse (as := V), ← ht]
        simp [add_comm]
      refine ⟨t'' ++ t', r, hlen', ?_, hred, hclosed,
        walk_inl_prefix c q hc L hq _ hred (by omega) r ⟨r, hclosed⟩⟩
      have hV' : V = (t' ++ t'').reverse := by rw [ht, List.reverse_reverse]
      rw [hV', List.reverse_append, List.reverse_append]
      exact isConj_mk_append_comm _ _
    · exfalso
      push Not at hcore
      have hgad : ∀ t', t' <+: V.reverse →
          ∃ d y, walk (sigmaP c q hc) x t' = .inr (d, y) := fun t' ht' => by
        rcases h : walk (sigmaP c q hc) x t' with r | ⟨d, y⟩
        · exact absurd h (hcore t' ht' r)
        · exact ⟨d, y, rfl⟩
      obtain ⟨d, y, hxy⟩ := hgad [] List.nil_prefix
      change x = .inr (d, y) at hxy
      subst hxy
      rw [walk_gadget c q hc _ d y hgad, List.reverse_reverse] at hx
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and, mul_eq_right] at hx
      exact hq V hV.1 hne hlen hx
  have hm0 : ∀ m : ℕ, (m : ZMod ℓ) = 0 → ∃ k, m = k * ℓ := fun m hm => by
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff m ℓ).mp hm
    exact ⟨k, by rw [hk, mul_comm]⟩
  rcases walk_inl_cases c q hc t₀ hred₀ p hall with ⟨hw, hi⟩ | ⟨hw, hi⟩
  · rw [hclosed, Sum.inl.injEq, eq_comm, sub_eq_self] at hw
    obtain ⟨k, hk⟩ := hm0 _ hw
    refine ⟨k, hlen₀ ▸ hk, Or.inl ?_⟩
    have hrev : t₀.reverse = cycWord c p t₀.length := by
      apply List.ext_getElem (by simp [cycWord])
      intro j hj hj'
      rw [List.getElem_reverse, hi _ (by simp at hj; omega)]
      simp only [cycWord, List.getElem_ofFn]
      congr 1
      simp only [List.length_reverse] at hj
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hw]
      push_cast
      ring
    rw [hrev] at hconj₀
    refine hconj₀.trans ?_
    rw [← mk_cycWord_mul, ← hk]
    exact (isConj_mk_cycWord c p _ hw).symm
  · rw [hclosed, Sum.inl.injEq, eq_comm, add_eq_left] at hw
    obtain ⟨k, hk⟩ := hm0 _ hw
    refine ⟨k, hlen₀ ▸ hk, Or.inr ?_⟩
    have hrev : t₀.reverse = FreeGroup.invRev (cycWord c p t₀.length) := by
      rw [FreeGroup.invRev]
      congr 1
      apply List.ext_getElem (by simp [cycWord])
      intro j hj hj'
      rw [hi j hj]
      simp [cycWord, invL]
    rw [hrev, ← FreeGroup.inv_mk] at hconj₀
    refine hconj₀.trans ?_
    rw [← mk_cycWord_mul, ← hk, isConj_iff]
    obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_mk_cycWord c p _ hw)
    exact ⟨g⁻¹, by rw [← hg]; group⟩

/- A walk reading the letters before the positions met moves back along the cycle. -/
private theorem walk_back_of (t : List (α × Bool)) (p : ZMod ℓ)
    (ht : ∀ i (hi : i < t.length), t[i] = c (p - 1 - i)) :
    walk (sigmaP c q hc) (.inl p) t = .inl (p - t.length) := by
  induction t generalizing p with
  | nil => simp [walk]
  | cons l t ih =>
    have h0 : l = c (p - 1) := by
      have := ht 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.cast_zero, sub_zero] at this
      exact this
    rw [walk_cons, h0, step_back, ih (p - 1) fun i hi => ?_, List.length_cons]
    · congr 1
      push_cast
      ring
    · have := ht (i + 1) (by simpa using hi)
      simp only [List.getElem_cons_succ] at this
      rw [this]
      congr 1
      push_cast
      ring

end Cycle

section Separation

variable {α : Type} [DecidableEq α] [Finite α]

omit [DecidableEq α] [Finite α] in
private theorem mk_ne_one_of_isReduced {w : List (α × Bool)} (hw : FreeGroup.IsReduced w)
    (hne : w ≠ []) : FreeGroup.mk w ≠ 1 := by
  classical
  intro h
  apply hne
  have := congrArg FreeGroup.toWord h
  rwa [FreeGroup.toWord_mk, hw.reduce_eq, FreeGroup.toWord_one] at this

omit [DecidableEq α] in
/- A finite quotient in which no nontrivial reduced word of length at most `L` vanishes. -/
private theorem exists_girth_quotient (L : ℕ) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (q : FreeGroup α →* Q),
      ∀ w : List (α × Bool), FreeGroup.IsReduced w → w ≠ [] → w.length ≤ L →
        q (FreeGroup.mk w) ≠ 1 := by
  classical
  let S := {w : List (α × Bool) | FreeGroup.IsReduced w ∧ w ≠ [] ∧ w.length ≤ L}
  have hS : S.Finite := (List.finite_length_le (α × Bool) L).subset fun w hw => hw.2.2
  have : Finite S := hS.to_subtype
  have hN : ∀ w : S, ∃ H : FiniteIndexNormalSubgroup (FreeGroup α), FreeGroup.mk w.1 ∉ H :=
    fun w => Group.exists_finiteIndexNormalSubgroup_notMem _ (mk_ne_one_of_isReduced w.2.1 w.2.2.1)
  choose H hH using hN
  refine ⟨∀ w : S, FreeGroup α ⧸ (H w).toSubgroup, inferInstance, inferInstance,
    MonoidHom.pi fun w => QuotientGroup.mk' (H w).toSubgroup, ?_⟩
  intro w hw hne hlen hq
  apply hH ⟨w, hw, hne, hlen⟩
  have := congrFun hq ⟨w, hw, hne, hlen⟩
  exact FiniteIndexNormalSubgroup.mem_toSubgroup_iff.mp
    (by simpa [QuotientGroup.eq_one_iff] using this)

omit [DecidableEq α] [Finite α] in
private theorem isCyclicallyReduced_invRev {u : List (α × Bool)}
    (hu : FreeGroup.IsCyclicallyReduced u) :
    FreeGroup.IsCyclicallyReduced (FreeGroup.invRev u) := by
  refine ⟨?_, fun a ha b hb hab => ?_⟩
  · unfold FreeGroup.IsReduced FreeGroup.invRev
    rw [List.isChain_reverse, List.isChain_map]
    exact hu.1.imp fun a b hab h => by simpa using (hab h.symm).symm
  · simp only [FreeGroup.invRev, List.getLast?_reverse, List.head?_reverse, List.head?_map,
      List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have := hu.2 b' hb' a' ha' hab.symm
    simp [this]

omit [DecidableEq α] [Finite α] in
private theorem mk_flatten_replicate (u : List (α × Bool)) (k : ℕ) :
    FreeGroup.mk (List.replicate k u).flatten = FreeGroup.mk u ^ k := by
  induction k with
  | zero => simp [← FreeGroup.one_eq_mk]
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, ← FreeGroup.mul_mk, ih, pow_succ']

omit [DecidableEq α] in
/- **Cyclic words of a free group are told apart by fixed points.** Let `u` and `V` be nonempty
cyclically reduced words such that `V` is conjugate to no power `u ^ k` or `(u ^ k)⁻¹` with
`|V| = k |u|`. Some finite permutation representation of the free group has a point fixed by `u`
and no point fixed by `V`. -/
private theorem exists_perm_fix (u : List (α × Bool)) (hu : FreeGroup.IsCyclicallyReduced u)
    (hne : u ≠ []) (V : List (α × Bool)) (hV : FreeGroup.IsCyclicallyReduced V) (hVne : V ≠ [])
    (hconj : ∀ k : ℕ, V.length = k * u.length →
      ¬ IsConj (FreeGroup.mk V) (FreeGroup.mk u ^ k) ∧
        ¬ IsConj (FreeGroup.mk V) (FreeGroup.mk u ^ k)⁻¹) :
    ∃ (X : Type) (_ : Finite X) (ρ : FreeGroup α →* Equiv.Perm X) (x₀ : X),
      ρ (FreeGroup.mk u) x₀ = x₀ ∧ ∀ x, ρ (FreeGroup.mk V) x ≠ x := by
  classical
  have : NeZero u.length := ⟨by simpa using hne⟩
  obtain ⟨Q, _, _, q, hq⟩ := exists_girth_quotient (α := α) V.length
  let c : ZMod u.length → α × Bool := fun j => u[j.val]'(ZMod.val_lt j)
  have hcnat : ∀ m : ℕ, c (m : ZMod u.length) = u[m % u.length]'(Nat.mod_lt _ (by
      simpa [Nat.pos_iff_ne_zero] using hne)) := fun m => by
    simp [c, ZMod.val_natCast]
  have hpos : 0 < u.length := by simpa [Nat.pos_iff_ne_zero] using hne
  have hc : ∀ i : ZMod u.length, (c i).1 = (c (i + 1)).1 → (c i).2 = (c (i + 1)).2 := by
    intro i
    have e2 : c (i + 1) = u[(i.val + 1) % u.length]'(Nat.mod_lt _ hpos) := by
      have : i + 1 = ((i.val + 1 : ℕ) : ZMod u.length) := by push_cast; simp
      rw [this, hcnat]
    have e1 : c i = u[i.val]'(ZMod.val_lt i) := rfl
    rw [e1, e2]
    have hlt := ZMod.val_lt i
    by_cases h : i.val + 1 < u.length
    · simp only [Nat.mod_eq_of_lt h]
      exact List.isChain_iff_getElem.mp hu.1 _ h
    · have heq : i.val + 1 = u.length := by omega
      simp only [heq, Nat.mod_self]
      apply hu.2
      · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        simp only [Option.mem_def, Option.some.injEq]
        congr 1
        omega
      · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        rfl
  have hcyc : cycWord c 0 u.length = u := by
    apply List.ext_getElem (by simp [cycWord])
    intro j hj hj'
    simp only [cycWord, List.getElem_ofFn, zero_add, hcnat]
    congr 1
    exact Nat.mod_eq_of_lt hj'
  refine ⟨ZMod u.length ⊕ ((α × ZMod u.length) × Q), inferInstance,
    FreeGroup.lift (sigmaP c q hc), .inl 0, ?_, fun x hx => ?_⟩
  · rw [lift_mk_eq_walk, walk_back_of c q hc]
    · simp
    · intro i hi
      simp only [List.length_reverse] at hi
      rw [List.getElem_reverse]
      have : ((0 : ZMod u.length) - 1 - i) = ((u.length - 1 - i : ℕ) : ZMod u.length) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        simp
      rw [this, hcnat]
      simp only [Nat.mod_eq_of_lt (show u.length - 1 - i < u.length by omega)]
  · obtain ⟨k, hk, hk'⟩ := fixed_point c q hc V.length hq V hV hVne le_rfl x hx
    rw [hcyc] at hk'
    rcases hk' with h | h
    · exact (hconj k hk).1 h
    · exact (hconj k hk).2 h

end Separation

section FiniteRank

/- Conjugacy in every finite quotient passes to conjugates. -/
private theorem sep_of_isConj {G : Type*} [Group G] {x x' y y' : G} (hx : IsConj x x')
    (hy : IsConj y y')
    (h : ∀ N : Subgroup G, N.Normal → N.FiniteIndex → ∃ g, g * x * g⁻¹ * y⁻¹ ∈ N) :
    ∀ N : Subgroup G, N.Normal → N.FiniteIndex → ∃ g, g * x' * g⁻¹ * y'⁻¹ ∈ N := by
  obtain ⟨a, rfl⟩ := isConj_iff.mp hx
  obtain ⟨b, rfl⟩ := isConj_iff.mp hy
  intro N hN hfi
  obtain ⟨g, hg⟩ := h N hN hfi
  refine ⟨b * g * a⁻¹, ?_⟩
  have := hN.conj_mem _ hg b
  convert this using 1
  group

private theorem sep_symm {G : Type*} [Group G] {x y : G}
    (h : ∀ N : Subgroup G, N.Normal → N.FiniteIndex → ∃ g, g * x * g⁻¹ * y⁻¹ ∈ N) :
    ∀ N : Subgroup G, N.Normal → N.FiniteIndex → ∃ g, g * y * g⁻¹ * x⁻¹ ∈ N := by
  intro N hN hfi
  obtain ⟨g, hg⟩ := h N hN hfi
  refine ⟨g⁻¹, ?_⟩
  have := hN.conj_mem _ (N.inv_mem hg) g⁻¹
  convert this using 1
  group

/- If `a` and `b` are conjugate in every finite quotient and `a` fixes a point of a finite
permutation representation, then `b` fixes a point too. -/
private theorem fix_of_sep {G X : Type*} [Group G] [Finite X] (ρ : G →* Equiv.Perm X) {a b : G}
    (h : ∀ N : Subgroup G, N.Normal → N.FiniteIndex → ∃ g, g * a * g⁻¹ * b⁻¹ ∈ N) {x₀ : X}
    (hx₀ : ρ a x₀ = x₀) : ∃ x, ρ b x = x := by
  obtain ⟨g, hg⟩ := h ρ.ker inferInstance inferInstance
  simp only [MonoidHom.mem_ker, map_mul, map_inv] at hg
  rw [mul_inv_eq_one] at hg
  refine ⟨ρ g x₀, ?_⟩
  rw [← hg]
  simp [Equiv.Perm.mul_apply, hx₀]

/- In a `p`-group with `p` odd, an element conjugate to its inverse is trivial. -/
private theorem eq_one_of_isConj_inv {G : Type*} [Group G] {p : ℕ} (hp : Odd p)
    (hG : IsPGroup p G) {x : G} (h : IsConj x x⁻¹) : x = 1 := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  have h1 : g * x = x⁻¹ * g := by rw [← hg]; group
  have h2 : g * x⁻¹ = x * g := by
    have h3 : g * x⁻¹ * g⁻¹ = x := by
      have := congrArg (·⁻¹) hg
      simpa [mul_assoc] using this
    calc g * x⁻¹ = (g * x⁻¹ * g⁻¹) * g := by group
      _ = x * g := by rw [h3]
  have hcomm2 : Commute (g ^ 2) x := by
    change g ^ 2 * x = x * g ^ 2
    calc g ^ 2 * x = g * (g * x) := by rw [sq, mul_assoc]
      _ = g * (x⁻¹ * g) := by rw [h1]
      _ = (g * x⁻¹) * g := by rw [mul_assoc]
      _ = (x * g) * g := by rw [h2]
      _ = x * g ^ 2 := by rw [sq, mul_assoc]
  obtain ⟨k, hk⟩ := hG g
  obtain ⟨m, hm⟩ := hp.pow (n := k)
  have hgpow : g = (g ^ 2) ^ (m + 1) := by
    rw [← pow_mul, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, ← hm, pow_succ, hk, one_mul]
  have hcomm : Commute g x := hgpow ▸ hcomm2.pow_left _
  have hxx : x * x = 1 := by
    have : g * x * g⁻¹ = x := by rw [hcomm.eq]; group
    rw [this] at hg
    calc x * x = x⁻¹ * x := by rw [← hg]
      _ = 1 := inv_mul_cancel x
  obtain ⟨j, hj⟩ := hG x
  obtain ⟨m', hm'⟩ := hp.pow (n := j)
  rw [hm', pow_succ, pow_mul, sq, hxx, one_pow, one_mul] at hj
  exact hj

variable {α : Type} [DecidableEq α] [Finite α]

omit [Finite α] in
/- The cyclic reduction of an element of a free group is conjugate to it. -/
private theorem isConj_reduceCyclically (x : FreeGroup α) :
    IsConj (FreeGroup.mk (FreeGroup.reduceCyclically x.toWord)) x := by
  have := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically x.toWord
  refine isConj_iff.mpr ⟨FreeGroup.mk (FreeGroup.reduceCyclically.conjugator x.toWord), ?_⟩
  conv_rhs => rw [← FreeGroup.mk_toWord (x := x), ← this]
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]

section Syllables

omit [Finite α]

/- The signed exponent of a letter. -/
private def sgnL (l : α × Bool) : ℤ := if l.2 then 1 else -1

/- The syllables `(a, e)` of a word: maximal runs of one generator with their exponent sums. -/
private def syl : List (α × Bool) → List (α × ℤ)
  | [] => []
  | l :: L =>
    match syl L with
    | [] => [(l.1, sgnL l)]
    | s :: S => if s.1 = l.1 then (l.1, sgnL l + s.2) :: S else (l.1, sgnL l) :: s :: S

omit [DecidableEq α] in
private theorem mk_singleton (l : α × Bool) : FreeGroup.mk [l] = FreeGroup.of l.1 ^ sgnL l := by
  rcases l with ⟨a, b⟩
  cases b
  · simp only [sgnL, Bool.false_eq_true, ↓reduceIte, Int.reduceNeg, zpow_neg, zpow_one,
      FreeGroup.of, FreeGroup.inv_mk]
    rfl
  · simp only [sgnL, ↓reduceIte, zpow_one]
    rfl

private theorem mk_eq_prod_syl (L : List (α × Bool)) :
    FreeGroup.mk L = ((syl L).map fun s => FreeGroup.of s.1 ^ s.2).prod := by
  induction L with
  | nil => simp [syl, ← FreeGroup.one_eq_mk]
  | cons l L ih =>
    have hmk : FreeGroup.mk (l :: L) = FreeGroup.mk [l] * FreeGroup.mk L := by
      rw [FreeGroup.mul_mk]; rfl
    rw [hmk, ih, mk_singleton]
    simp only [syl]
    rcases h : syl L with _ | ⟨s, S⟩
    · simp
    · simp only
      split_ifs with hs
      · simp only [List.map_cons, List.prod_cons, ← mul_assoc, hs, zpow_add]
      · simp

private theorem syl_eq_nil {L : List (α × Bool)} : syl L = [] ↔ L = [] := by
  constructor
  · intro h
    cases L with
    | nil => rfl
    | cons l L =>
      simp only [syl] at h
      rcases h' : syl L with _ | ⟨s, S⟩ <;> rw [h'] at h <;> simp at h
      split_ifs at h
  · rintro rfl
    rfl

private theorem syl_isChain (L : List (α × Bool)) :
    (syl L).IsChain fun s s' => s.1 ≠ s'.1 := by
  induction L with
  | nil => simp [syl]
  | cons l L ih =>
    simp only [syl]
    rcases h : syl L with _ | ⟨s, S⟩
    · simp
    · rw [h] at ih
      simp only
      split_ifs with hs
      · rcases S with _ | ⟨s', S'⟩
        · simp
        · rw [List.isChain_cons_cons] at ih ⊢
          exact ⟨hs ▸ ih.1, ih.2⟩
      · exact List.IsChain.cons_cons (Ne.symm hs) ih

/- In a reduced word every syllable has nonzero exponent, of the sign of its letters. -/
private theorem syl_head_sign (L : List (α × Bool)) (hL : FreeGroup.IsReduced L) :
    (∀ s ∈ syl L, s.2 ≠ 0) ∧ ∀ l L', L = l :: L' → ∃ e S, syl L = (l.1, e) :: S ∧
      (l.2 = true → 0 < e) ∧ (l.2 = false → e < 0) := by
  induction L with
  | nil => simp [syl]
  | cons l L ih =>
    have hL' : FreeGroup.IsReduced L := hL.infix ⟨[l], [], by simp⟩
    obtain ⟨ih1, ih2⟩ := ih hL'
    have hsgn : (l.2 = true → 0 < sgnL l) ∧ (l.2 = false → sgnL l < 0) := by
      rcases l with ⟨a, b⟩; cases b <;> simp [sgnL]
    rcases L with _ | ⟨l', L''⟩
    · refine ⟨by simp [syl, sgnL]; split_ifs <;> simp, ?_⟩
      rintro l₀ L₀ ⟨rfl, rfl⟩
      exact ⟨_, [], rfl, hsgn⟩
    · obtain ⟨e', S', hS', h1', h2'⟩ := ih2 l' L'' rfl
      have hred := (List.isChain_cons_cons.mp hL).1
      by_cases hs : l'.1 = l.1
      · have hb : l.2 = l'.2 := hred hs.symm
        have hsum : (l.2 = true → 0 < sgnL l + e') ∧ (l.2 = false → sgnL l + e' < 0) := by
          rcases l with ⟨a, b⟩; cases b <;> simp_all [sgnL] <;> omega
        have hsyl : syl (l :: l' :: L'') = (l.1, sgnL l + e') :: S' := by
          simp only [syl] at hS' ⊢
          rw [hS']
          simp [hs]
        refine ⟨fun s hs' => ?_, ?_⟩
        · rw [hsyl, List.mem_cons] at hs'
          rcases hs' with rfl | hs'
          · rcases Bool.eq_false_or_eq_true l.2 with hb' | hb'
            · exact (hsum.1 hb').ne'
            · exact (hsum.2 hb').ne
          · exact ih1 s (by rw [hS']; exact List.mem_cons_of_mem _ hs')
        · rintro l₀ L₀ ⟨rfl, rfl⟩
          exact ⟨_, _, hsyl, hsum⟩
      · have hsyl : syl (l :: l' :: L'') = (l.1, sgnL l) :: (l'.1, e') :: S' := by
          simp only [syl] at hS' ⊢
          rw [hS']
          simp [hs]
        refine ⟨fun s hs' => ?_, ?_⟩
        · rw [hsyl, List.mem_cons] at hs'
          rcases hs' with rfl | hs'
          · rcases l with ⟨a, b⟩; cases b <;> simp [sgnL]
          · exact ih1 s (by rw [hS']; exact hs')
        · rintro l₀ L₀ ⟨rfl, rfl⟩
          exact ⟨_, _, hsyl, hsgn⟩

end Syllables

section Unitriangular

omit [Finite α]

variable (p : ℕ) [Fact p.Prime] (S : List (α × ℤ))

/- The generator of the syllable at position `i`, if any. -/
private def genAt (i : ℕ) : Option α := (S[i]?).map Prod.fst

/- The matrix with entry `1` at `(i, i + 1)` for each syllable `i` of generator `a`. -/
private def nilM (a : α) : Matrix (Fin (S.length + 1)) (Fin (S.length + 1)) (ZMod p) :=
  Matrix.of fun i j => if (j : ℕ) = (i : ℕ) + 1 ∧ genAt S i = some a then 1 else 0

variable (hS : S.IsChain fun s s' => s.1 ≠ s'.1)

include hS in
private theorem nilM_mul_self (a : α) : nilM p S a * nilM p S a = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro l _
  simp only [nilM, Matrix.of_apply]
  split_ifs with h1 h2 <;> simp only [mul_zero, mul_one]
  exfalso
  obtain ⟨hl, hi⟩ := h1
  obtain ⟨-, hl'⟩ := h2
  rw [hl] at hl'
  simp only [genAt, Option.map_eq_some_iff] at hi hl'
  obtain ⟨s, hs, rfl⟩ := hi
  obtain ⟨s', hs', hs'a⟩ := hl'
  obtain ⟨hi1, hs'e⟩ := List.getElem?_eq_some_iff.mp hs'
  obtain ⟨hi0, hse⟩ := List.getElem?_eq_some_iff.mp hs
  have := List.isChain_iff_getElem.mp hS i hi1
  rw [hse, hs'e, hs'a] at this
  exact this rfl

/- The unit `1 + nilM a`, with inverse `1 - nilM a`. -/
private def unitM (a : α) : GL (Fin (S.length + 1)) (ZMod p) :=
  ⟨1 + nilM p S a, 1 - nilM p S a,
    by rw [mul_sub, mul_one, add_mul, one_mul, nilM_mul_self p S hS]; abel,
    by rw [mul_add, mul_one, sub_mul, one_mul, nilM_mul_self p S hS]; abel⟩

private theorem unitM_zpow (a : α) (e : ℤ) :
    (((unitM p S hS a) ^ e : GL (Fin (S.length + 1)) (ZMod p)) :
      Matrix (Fin (S.length + 1)) (Fin (S.length + 1)) (ZMod p)) =
      1 + (e : ZMod p) • nilM p S a := by
  have hval : ((unitM p S hS a : GL (Fin (S.length + 1)) (ZMod p)) :
      Matrix (Fin (S.length + 1)) (Fin (S.length + 1)) (ZMod p)) = 1 + nilM p S a := rfl
  have hinv : (((unitM p S hS a)⁻¹ : GL (Fin (S.length + 1)) (ZMod p)) :
      Matrix (Fin (S.length + 1)) (Fin (S.length + 1)) (ZMod p)) = 1 - nilM p S a := rfl
  induction e using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih, hval, mul_add, mul_one, add_mul, one_mul,
      smul_mul_assoc, nilM_mul_self p S hS, smul_zero, add_zero]
    push_cast
    rw [add_smul, one_smul]
    abel
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih, hinv, mul_sub, mul_one, add_mul, one_mul,
      smul_mul_assoc, nilM_mul_self p S hS, smul_zero, add_zero]
    push_cast
    rw [sub_smul, one_smul]
    abel

/- Multiplying on the right by `1 + e • nilM a` adds `e` times the entry one step to the left
when that step is a syllable of `a`. -/
private theorem mul_one_add_smul_apply_zero
    (A : Matrix (Fin (S.length + 1)) (Fin (S.length + 1)) (ZMod p)) (e : ZMod p) (a : α)
    (c : Fin (S.length + 1)) (m : ℕ) (hm : (c : ℕ) = m + 1) :
    (A * (1 + e • nilM p S a)) 0 c =
      A 0 c + e * (if genAt S m = some a then A 0 ⟨m, by omega⟩ else 0) := by
  rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply,
    smul_eq_mul]
  congr 2
  rw [Finset.sum_eq_single ⟨m, by omega⟩]
  · simp only [nilM, Matrix.of_apply, hm, true_and]
    split_ifs <;> simp
  · intro l _ hl
    have : ¬ ((c : ℕ) = (l : ℕ) + 1 ∧ genAt S l = some a) := by
      rintro ⟨h1, -⟩
      exact hl (Fin.ext (by simp; omega))
    simp [nilM, this]
  · simp

/- The first row of the product of the first `t` syllable matrices vanishes beyond column `t`,
where it is the product of the first `t` exponents. -/
private theorem prod_take_row (t : ℕ) (ht : t ≤ S.length) :
    (∀ c : Fin (S.length + 1), t < (c : ℕ) →
      ((S.map fun s => 1 + (s.2 : ZMod p) • nilM p S s.1).take t).prod 0 c = 0) ∧
    ((S.map fun s => 1 + (s.2 : ZMod p) • nilM p S s.1).take t).prod 0 ⟨t, by omega⟩ =
      ((S.map fun s => (s.2 : ZMod p)).take t).prod := by
  induction t with
  | zero =>
    refine ⟨fun c hc => ?_, by simp⟩
    simp only [List.take_zero, List.prod_nil]
    rw [Matrix.one_apply_ne]
    exact fun h => by rw [← h] at hc; simp at hc
  | succ t ih =>
    have ht' : t < S.length := by omega
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [List.prod_take_succ _ _ (by simpa using ht'), List.prod_take_succ _ _ (by simpa using ht')]
    simp only [List.getElem_map]
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [mul_one_add_smul_apply_zero p S _ _ _ c (c.val - 1) (by omega), ih1 c (by omega)]
      split_ifs
      · rw [ih1 ⟨c.val - 1, by omega⟩ (by simp; omega), mul_zero, add_zero]
      · rw [mul_zero, add_zero]
    · rw [mul_one_add_smul_apply_zero p S _ _ _ ⟨t + 1, by omega⟩ t rfl,
        ih1 ⟨t + 1, by omega⟩ (by simp), zero_add,
        ite_eq_left_of_eq_true _ _ (eq_true (by simp [genAt, ht'])), ih2, mul_comm]

include hS in
/- A syllable expression with nonzero exponents in `ZMod p` survives in the upper unitriangular
matrices. -/
private theorem lift_unitM_ne_one (hne : S ≠ []) (he : ∀ s ∈ S, (s.2 : ZMod p) ≠ 0) :
    FreeGroup.lift (unitM p S hS) ((S.map fun s => FreeGroup.of s.1 ^ s.2).prod) ≠ 1 := by
  have key : ((FreeGroup.lift (unitM p S hS) ((S.map fun s => FreeGroup.of s.1 ^ s.2).prod) :
      GL (Fin (S.length + 1)) (ZMod p)) :
      Matrix (Fin (S.length + 1)) (Fin (S.length + 1)) (ZMod p)) =
      (S.map fun s => 1 + (s.2 : ZMod p) • nilM p S s.1).prod := by
    rw [map_list_prod, ← Units.coeHom_apply, map_list_prod, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro s _
    simp [unitM_zpow p S hS]
  intro h1
  have hval : ((FreeGroup.lift (unitM p S hS) ((S.map fun s => FreeGroup.of s.1 ^ s.2).prod) :
      GL (Fin (S.length + 1)) (ZMod p)) :
      Matrix (Fin (S.length + 1)) (Fin (S.length + 1)) (ZMod p)) 0 ⟨S.length, by omega⟩ =
      ((1 : GL (Fin (S.length + 1)) (ZMod p)) :
        Matrix (Fin (S.length + 1)) (Fin (S.length + 1)) (ZMod p)) 0 ⟨S.length, by omega⟩ := by
    rw [h1]
  rw [key] at hval
  have := (prod_take_row p S S.length le_rfl).2
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at this
  rw [this, Units.val_one, Matrix.one_apply_ne (by
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
    exact fun h => hne (List.eq_nil_of_length_eq_zero h.symm))] at hval
  exact List.prod_ne_zero (by
    simp only [List.mem_map, not_exists, not_and]
    exact fun s hs h0 => he s hs h0) hval

include hS in
private theorem range_lift_unitM_le :
    (FreeGroup.lift (unitM p S hS)).range ≤
      Matrix.GeneralLinearGroup.upperUnitriangular p (S.length + 1) := by
  apply FreeGroup.range_lift_le
  rintro _ ⟨a, rfl⟩
  rw [SetLike.mem_coe, Matrix.GeneralLinearGroup.mem_upperUnitriangular]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · change (1 + nilM p S a) i j = 0
    rw [Matrix.add_apply, Matrix.one_apply_ne (fun h => by subst h; exact lt_irrefl _ hij)]
    have hne : ¬ ((j : ℕ) = (i : ℕ) + 1 ∧ genAt S i = some a) := by
      rintro ⟨h, -⟩
      have : (j : ℕ) < i := hij
      omega
    simp [nilM, hne]
  · change (1 + nilM p S a) i i = 1
    simp [nilM]

end Unitriangular

omit [DecidableEq α] [Finite α] in
/- Every nontrivial element of a free group survives in some finite `p`-group with `p` odd. -/
private theorem exists_oddPGroup_hom (w : FreeGroup α) (hw : w ≠ 1) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P) (ρ : FreeGroup α →* P) (p : ℕ), Odd p ∧
      IsPGroup p P ∧ ρ w ≠ 1 := by
  classical
  have hL : FreeGroup.IsReduced w.toWord := FreeGroup.isReduced_toWord
  have hLne : w.toWord ≠ [] := fun h => hw (FreeGroup.toWord_eq_nil_iff.mp h)
  have hSchain := syl_isChain w.toWord
  obtain ⟨hS0, -⟩ := syl_head_sign w.toWord hL
  have hSne : syl w.toWord ≠ [] := fun h => hLne (syl_eq_nil.mp h)
  have hwS : w = ((syl w.toWord).map fun s => FreeGroup.of s.1 ^ s.2).prod := by
    rw [← mk_eq_prod_syl, FreeGroup.mk_toWord]
  obtain ⟨p, hp, hpp⟩ :=
    Nat.exists_infinite_primes (((syl w.toWord).map fun s => s.2.natAbs).sum + 3)
  have : Fact p.Prime := ⟨hpp⟩
  have hodd : Odd p := hpp.odd_of_ne_two (by omega)
  have he : ∀ s ∈ syl w.toWord, (s.2 : ZMod p) ≠ 0 := by
    intro s hs h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hle : s.2.natAbs ≤ ((syl w.toWord).map fun s => s.2.natAbs).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hs)
    refine hS0 s hs (Int.eq_zero_of_abs_lt_dvd h0 ?_)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (by omega : s.2.natAbs < p)
  refine ⟨Matrix.GeneralLinearGroup.upperUnitriangular p ((syl w.toWord).length + 1),
    inferInstance, inferInstance,
    (FreeGroup.lift (unitM p (syl w.toWord) hSchain)).codRestrict _
      (fun x => range_lift_unitM_le p (syl w.toWord) hSchain ⟨x, rfl⟩), p, hodd,
    IsPGroup.of_card
      (Matrix.GeneralLinearGroup.upperUnitriangular_sylow p ((syl w.toWord).length + 1)).2.2.1,
    fun h => ?_⟩
  apply lift_unitM_ne_one p (syl w.toWord) hSchain hSne he
  rw [← hwS]
  have := congrArg Subtype.val h
  simpa using this

omit [DecidableEq α] in
/- Free groups of finite rank are conjugacy separable. -/
private theorem isConjugacySeparable_of_finite : IsConjugacySeparable (FreeGroup α) := by
  classical
  intro x y h
  have hxu := (isConj_reduceCyclically x).symm
  have hyV := (isConj_reduceCyclically y).symm
  have hu : FreeGroup.IsCyclicallyReduced (FreeGroup.reduceCyclically x.toWord) :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have hV : FreeGroup.IsCyclicallyReduced (FreeGroup.reduceCyclically y.toWord) :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have h' := sep_of_isConj hxu hyV h
  suffices IsConj (FreeGroup.mk (FreeGroup.reduceCyclically x.toWord))
      (FreeGroup.mk (FreeGroup.reduceCyclically y.toWord)) from
    hxu.trans (this.trans hyV.symm)
  generalize FreeGroup.reduceCyclically x.toWord = u at hu h' ⊢
  generalize FreeGroup.reduceCyclically y.toWord = V at hV h' ⊢
  clear hxu hyV h
  have one_of_sep : ∀ z : FreeGroup α, (∀ N : Subgroup (FreeGroup α), N.Normal → N.FiniteIndex →
      ∃ g, g * 1 * g⁻¹ * z⁻¹ ∈ N) → z = 1 := fun z hz => by
    by_contra hz1
    obtain ⟨H, hH⟩ := Group.exists_finiteIndexNormalSubgroup_notMem z hz1
    obtain ⟨g, hg⟩ := hz H.toSubgroup inferInstance inferInstance
    rw [mul_one, mul_inv_cancel, one_mul] at hg
    exact hH (FiniteIndexNormalSubgroup.mem_toSubgroup_iff.mp (inv_mem_iff.mp hg))
  have hmk1 : FreeGroup.mk ([] : List (α × Bool)) = 1 := FreeGroup.one_eq_mk.symm
  by_cases hu0 : u = []
  · subst hu0
    have hV1 : FreeGroup.mk V = 1 := one_of_sep _ fun N hN hfi => by
      obtain ⟨g, hg⟩ := h' N hN hfi
      exact ⟨g, by rwa [hmk1] at hg⟩
    refine isConj_iff.mpr ⟨1, ?_⟩
    rw [hV1, hmk1]
    simp
  by_cases hV0 : V = []
  · subst hV0
    have hu1 : FreeGroup.mk u = 1 := one_of_sep _ fun N hN hfi => by
      obtain ⟨g, hg⟩ := sep_symm h' N hN hfi
      exact ⟨g, by rwa [hmk1] at hg⟩
    refine isConj_iff.mpr ⟨1, ?_⟩
    rw [hu1, hmk1]
    simp
  have hpos : 0 < u.length := List.length_pos_of_ne_nil hu0
  by_cases hc : ∀ k : ℕ, V.length = k * u.length →
      ¬ IsConj (FreeGroup.mk V) (FreeGroup.mk u ^ k) ∧
        ¬ IsConj (FreeGroup.mk V) (FreeGroup.mk u ^ k)⁻¹
  · exfalso
    obtain ⟨X, _, ρ, x₀, hx₀, hfree⟩ := exists_perm_fix u hu hu0 V hV hV0 hc
    obtain ⟨x, hx⟩ := fix_of_sep ρ h' hx₀
    exact hfree x hx
  simp only [not_forall, not_and_or, not_not] at hc
  obtain ⟨k, hk, hk'⟩ := hc
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, zero_mul] at hk
      exact absurd (List.eq_nil_of_length_eq_zero hk) hV0
    · exact h0
  -- a power `U` of `u` or of its inverse, conjugate to `V`, with `|U| = k |u|`
  have power_case : ∀ U : List (α × Bool), FreeGroup.IsCyclicallyReduced U → U ≠ [] →
      U.length = k * u.length → IsConj (FreeGroup.mk V) (FreeGroup.mk U) → 2 ≤ k → False := by
    intro U hU hU0 hUlen hVU hk2
    have hconj : ∀ k' : ℕ, u.length = k' * U.length →
        ¬ IsConj (FreeGroup.mk u) (FreeGroup.mk U ^ k') ∧
          ¬ IsConj (FreeGroup.mk u) (FreeGroup.mk U ^ k')⁻¹ := by
      intro k' hk'
      exfalso
      rw [hUlen] at hk'
      rcases Nat.eq_zero_or_pos k' with h0 | h0
      · rw [h0, zero_mul] at hk'
        omega
      · nlinarith
    obtain ⟨X, _, ρ, x₀, hx₀, hfree⟩ := exists_perm_fix U hU hU0 u hu hu0 hconj
    obtain ⟨x, hx⟩ := fix_of_sep ρ (sep_symm (sep_of_isConj (IsConj.refl _) hVU h')) hx₀
    exact hfree x hx
  have hlen_rep : ∀ w : List (α × Bool), w.length = u.length →
      (List.replicate k w).flatten.length = k * u.length := fun w hw => by
    simp [List.length_flatten, List.sum_replicate, hw]
  have hne_rep : ∀ w : List (α × Bool), w.length = u.length → (List.replicate k w).flatten ≠ [] :=
    fun w hw h0 => by
      have := hlen_rep w hw
      rw [h0, List.length_nil] at this
      rcases Nat.mul_eq_zero.mp this.symm with h | h <;> omega
  have hlen_inv : (FreeGroup.invRev u).length = u.length := FreeGroup.invRev_length
  rcases hk' with hk' | hk'
  · by_cases hk2 : k = 1
    · subst hk2
      simpa using hk'.symm
    · exfalso
      refine power_case (List.replicate k u).flatten (hu.flatten_replicate k) (hne_rep u rfl)
        (hlen_rep u rfl) ?_ (by omega)
      rwa [mk_flatten_replicate]
  · by_cases hk2 : k = 1
    · exfalso
      subst hk2
      rw [pow_one] at hk'
      have hu1 : FreeGroup.mk u ≠ 1 := mk_ne_one_of_isReduced hu.1 hu0
      obtain ⟨P, _, _, ρ, p, hp, hP, hρ⟩ := exists_oddPGroup_hom _ hu1
      have h'' := sep_of_isConj (IsConj.refl _) hk' h'
      obtain ⟨g, hg⟩ := h'' ρ.ker inferInstance inferInstance
      simp only [MonoidHom.mem_ker, map_mul, map_inv, inv_inv] at hg
      rw [mul_eq_one_iff_eq_inv] at hg
      exact hρ (eq_one_of_isConj_inv hp hP (isConj_iff.mpr ⟨ρ g, hg⟩))
    · exfalso
      refine power_case (List.replicate k (FreeGroup.invRev u)).flatten
        ((isCyclicallyReduced_invRev hu).flatten_replicate k) (hne_rep _ hlen_inv)
        (hlen_rep _ hlen_inv) ?_ (by omega)
      rwa [mk_flatten_replicate, ← FreeGroup.inv_mk, inv_pow]

end FiniteRank

section AnyRank

/- Conjugacy in every finite quotient passes to retracts. -/
private theorem isConj_of_retract {G H : Type*} [Group G] [Group H] (hH : IsConjugacySeparable H)
    (r : G →* H) (i : H →* G) {x y : G} (hx : i (r x) = x) (hy : i (r y) = y)
    (h : ∀ N : Subgroup G, N.Normal → N.FiniteIndex → ∃ g, g * x * g⁻¹ * y⁻¹ ∈ N) :
    IsConj x y := by
  have hr : IsConj (r x) (r y) := by
    refine hH _ _ fun N _ _ => ?_
    obtain ⟨g, hg⟩ := h (N.comap r) inferInstance inferInstance
    exact ⟨r g, by simpa using hg⟩
  rw [← hx, ← hy]
  exact i.map_isConj hr

/- The words in finitely many letters lie in a retract of finite rank. -/
private theorem exists_retract {α : Type*} (s : List (α × Bool)) :
    ∃ (n : ℕ) (r : FreeGroup α →* FreeGroup (Fin n)) (i : FreeGroup (Fin n) →* FreeGroup α),
      ∀ w ⊆ s, i (r (FreeGroup.mk w)) = FreeGroup.mk w := by
  classical
  let S : Finset α := (s.map Prod.fst).toFinset
  let e : S ≃ Fin S.card := S.equivFin
  let r : FreeGroup α →* FreeGroup (Fin S.card) :=
    FreeGroup.lift fun a => if ha : a ∈ S then FreeGroup.of (e ⟨a, ha⟩) else 1
  let i : FreeGroup (Fin S.card) →* FreeGroup α := FreeGroup.map fun k => (e.symm k : α)
  refine ⟨S.card, r, i, fun w hw => ?_⟩
  induction w with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons l w ih =>
    obtain ⟨hl, hw⟩ := List.cons_subset.mp hw
    have ha : l.1 ∈ S := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
    have h1 : i (r (FreeGroup.of l.1)) = FreeGroup.of l.1 := by simp [r, i, ha]
    have hmk : FreeGroup.mk (l :: w) = FreeGroup.mk [l] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]; rfl
    have h2 : i (r (FreeGroup.mk [l])) = FreeGroup.mk [l] := by
      obtain ⟨a, b⟩ := l
      cases b
      · rw [show FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ by
          rw [FreeGroup.of, FreeGroup.inv_mk]; rfl, map_inv, map_inv, h1]
      · exact h1
    rw [hmk, map_mul, map_mul, h2, ih hw]

end AnyRank

/-- **Free groups are conjugacy separable.** Let `F` be a free group on any set of generators. If
the images of two elements of `F` are conjugate in the quotient of `F` by every normal subgroup of
finite index, then the two elements are conjugate in `F`.

Source: for finite rank, E. Stebe, Proc. Amer. Math. Soc. 26 (1970), and J. L. Dyer, Separating
conjugates in free-by-finite groups, J. London Math. Soc. (2) 20 (1979); formalized here for every
rank. -/
public theorem FreeGroup.isConjugacySeparable (α : Type*) :
    IsConjugacySeparable (FreeGroup α) := by
  classical
  intro x y h
  obtain ⟨n, r, i, hi⟩ := exists_retract (x.toWord ++ y.toWord)
  refine isConj_of_retract isConjugacySeparable_of_finite r i ?_ ?_ h
  · simpa only [FreeGroup.mk_toWord] using hi x.toWord (List.subset_append_left _ _)
  · simpa only [FreeGroup.mk_toWord] using hi y.toWord (List.subset_append_right _ _)
