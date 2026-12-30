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
  rw [FreeGroup.lift_mk, walk, List.foldl_reverse]
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih]
    rcases l with ⟨a, _ | _⟩ <;> rfl

end Walk

section Cycle

variable {α : Type*} [DecidableEq α] {ℓ : ℕ} [NeZero ℓ] (c : ZMod ℓ → α × Bool)
  {Q : Type*} [Group Q] [DecidableEq Q] (q : FreeGroup α →* Q)
  (hc : ∀ i : ZMod ℓ, (c i).1 = (c (i + 1)).1 → (c i).2 = (c (i + 1)).2)

/- The inverse of a signed letter. -/
private def invL (l : α × Bool) : α × Bool := (l.1, !l.2)

omit [DecidableEq α] in
/- The inverse of a letter undoes its step. -/
private theorem stepL_invL {X : Type*} {σ : α → Equiv.Perm X} {l : α × Bool} {x y : X}
    (h : stepL σ l x = y) : stepL σ (invL l) y = x := by
  subst h
  rcases l with ⟨a, _ | _⟩ <;> simp [stepL, invL]

/- The partial `a`-successor on the positions of the cycle reading `c`. -/
private def nxt (a : α) (p : ZMod ℓ) : Option (ZMod ℓ) :=
  if c (p - 1) = (a, true) then some (p - 1) else if c p = (a, false) then some (p + 1) else none

include hc in
omit [NeZero ℓ] in
/- When no two consecutive letters of `c` cancel, the partial `a`-successor of `p` is `r` exactly
when `r` is the position before `p` and the letter there is `a`, or `r` is the position after `p`
and the letter at `p` is the inverse of `a`. -/
private theorem nxt_eq_some {a : α} {p r : ZMod ℓ} : nxt c a p = some r ↔
    (c (p - 1) = (a, true) ∧ r = p - 1) ∨ (c p = (a, false) ∧ r = p + 1) := by
  have := hc (p - 1)
  rw [sub_add_cancel] at this
  grind [nxt]

include hc in
omit [NeZero ℓ] in
private theorem nxt_injective {a : α} {p p' r : ZMod ℓ} (h : nxt c a p = some r)
    (h' : nxt c a p' = some r) : p = p' := by
  have := hc p
  have := hc p'
  grind [nxt_eq_some]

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

/- The permutation by which the generator `a` acts on the cycle with its gadgets: `swapS`, then
`extP` on positions and `q a` on gadgets. No two consecutive letters of `c` may cancel. -/
private noncomputable def sigmaP (a : α) : Equiv.Perm (ZMod ℓ ⊕ ((α × ZMod ℓ) × Q)) :=
  Equiv.sumCongr (extP c hc a)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft (q (FreeGroup.of a)))) *
      (swapS_involutive c a).toPerm

private theorem sigmaP_inl (a : α) (p : ZMod ℓ) : sigmaP c q hc a (.inl p) =
    if nxt c a p = none then .inr ((a, p), q (FreeGroup.of a)) else .inl (extP c hc a p) := by
  by_cases h : nxt c a p = none <;> simp [sigmaP, swapS, h]

private theorem sigmaP_inr (a : α) (d : α × ZMod ℓ) (y : Q) : sigmaP c q hc a (.inr (d, y)) =
    if d.1 = a ∧ nxt c a d.2 = none ∧ y = 1 then .inl (extP c hc a d.2)
      else .inr (d, q (FreeGroup.of a) * y) := by
  by_cases h : d.1 = a ∧ nxt c a d.2 = none ∧ y = 1 <;> simp [sigmaP, swapS, h]

/- When no two consecutive letters of `c` cancel, a step between two positions of the cycle reads
the letter before the first one and moves one step back, or reads the inverse of the letter there
and moves one step forward. -/
private theorem step_inl_inl {l : α × Bool} {p r : ZMod ℓ} :
    stepL (sigmaP c q hc) l (.inl p) = .inl r ↔
      (l = c (p - 1) ∧ r = p - 1) ∨ (l = invL (c p) ∧ r = p + 1) := by
  have key (a : α) (p r : ZMod ℓ) : sigmaP c q hc a (.inl p) = .inl r ↔ nxt c a p = some r := by
    rcases h : nxt c a p with _ | r'
    · simp [sigmaP_inl, h]
    · simp [sigmaP_inl, h, extP_spec c hc h]
  rcases l with ⟨a, _ | _⟩
  · refine (Equiv.Perm.inv_eq_iff_eq.trans eq_comm).trans ((key a r p).trans ?_)
    grind [invL, nxt_eq_some]
  · refine (key a p r).trans ?_
    grind [invL, nxt_eq_some]

/- When no two consecutive letters of `c` cancel, a step from a position into a gadget reads the
generator of the gadget and arrives at its image in `Q`, or reads the inverse of the generator and
arrives at `1`. -/
private theorem step_inl_inr {l : α × Bool} {p : ZMod ℓ} {d : α × ZMod ℓ} {y : Q}
    (h : stepL (sigmaP c q hc) l (.inl p) = .inr (d, y)) :
    (l = (d.1, true) ∧ y = q (FreeGroup.of d.1)) ∨ (l = (d.1, false) ∧ y = 1) := by
  rcases l with ⟨a, _ | _⟩
  · have := stepL_invL h
    simp only [invL, stepL, sigmaP_inr] at this
    grind
  · simp only [stepL, sigmaP_inl] at h
    grind

/- A step inside a gadget multiplies its coordinate by the letter. -/
private theorem step_inr_inr {l : α × Bool} {d d' : α × ZMod ℓ} {y y' : Q}
    (h : stepL (sigmaP c q hc) l (.inr (d, y)) = .inr (d', y')) :
    d' = d ∧ y' = q (FreeGroup.mk [l]) * y := by
  rcases l with ⟨a, _ | _⟩
  · have hq : q (FreeGroup.mk [(a, false)]) = (q (FreeGroup.of a))⁻¹ := map_inv q (.of a)
    have := stepL_invL h
    simp only [invL, stepL, sigmaP_inr] at this
    rw [hq, eq_inv_mul_iff_mul_eq]
    grind
  · have hq : FreeGroup.mk [(a, true)] = FreeGroup.of a := rfl
    simp only [stepL, sigmaP_inr] at h
    grind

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
      have hpre : FreeGroup.IsReduced (l :: s) := ht.infix ⟨[], e :: t₂, by simp⟩
      have hsuf : FreeGroup.IsReduced (s ++ [e]) := ht.infix ⟨[l], t₂, by simp⟩
      have hlen' : s.length + 2 ≤ L := by simp at hlen; omega
      have hq' (w : List (α × Bool)) (hw : FreeGroup.IsReduced w) (hne : w ≠ [])
          (hwL : w.length ≤ L) : q (FreeGroup.mk w.reverse) ≠ 1 :=
        hq _ (isReduced_reverse hw) (by simpa using hne) (by simpa using hwL)
      have hs1 (h : l = invL e) : q (FreeGroup.mk s.reverse) ≠ 1 := by
        refine hq' s (hpre.infix ⟨[l], [], by simp⟩) ?_ (by omega)
        rintro rfl
        simp [FreeGroup.IsReduced, h, invL] at ht
      rcases step_inl_inr c q hc hl with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        rcases step_inl_inr c q hc (stepL_invL he) with ⟨h2, hy⟩ | ⟨h2, hy⟩
      · exact hs1 (h1.trans h2.symm) (mul_eq_right.mp hy)
      · refine hq' (l :: s) hpre (by simp) (by simp; omega) ?_
        rw [List.reverse_cons, ← FreeGroup.mul_mk, map_mul, h1]
        exact hy
      · refine hq' (s ++ [e]) hsuf (by simp) (by simp; omega) ?_
        obtain ⟨a, b⟩ := e
        obtain ⟨rfl, rfl⟩ : a = d.1 ∧ b = false := by simpa [invL] using h2
        rw [mul_one] at hy
        rw [List.reverse_append, ← FreeGroup.mul_mk, map_mul, hy]
        exact (congrArg (· * _) (map_inv q (.of d.1))).trans (inv_mul_cancel _)
      · exact hs1 (h1.trans h2.symm) ((mul_one _).symm.trans hy)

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

omit [DecidableEq α] [NeZero ℓ] in
private theorem cycWord_succ (p : ZMod ℓ) (n : ℕ) :
    cycWord c p (n + 1) = c p :: cycWord c (p + 1) n := by
  rw [add_comm n, cycWord_add]
  simp [cycWord]

omit [DecidableEq α] [NeZero ℓ] in
private theorem cycWord_succ' (p : ZMod ℓ) (n : ℕ) :
    cycWord c p (n + 1) = cycWord c p n ++ [c (p + n)] := by
  rw [cycWord_add]
  simp [cycWord]

/- When no two consecutive letters of `c` cancel, the word of `n` letters read along the cycle from
`p` maps the position `p + n` to `p`. -/
private theorem lift_cycWord (p : ZMod ℓ) (n : ℕ) :
    FreeGroup.lift (sigmaP c q hc) (FreeGroup.mk (cycWord c p n)) (.inl (p + n)) = .inl p := by
  rw [lift_mk_eq_walk]
  induction n with
  | zero => simp [cycWord, walk]
  | succ n ih =>
    rw [cycWord_succ', List.reverse_append, List.reverse_singleton, List.singleton_append,
      walk_cons, (step_inl_inl c q hc).2 (.inl ⟨?_, rfl⟩)]
    · simpa [← add_assoc] using ih
    · simp [← add_assoc]

/- When no two consecutive letters of `c` cancel, a reduced walk that stays on the cycle runs around
it in one direction: for some `n` it is the word of `n` letters ending at its start, reversed, or
the word of `n` letters beginning there with every letter inverted. -/
private theorem walk_inl_cases (t : List (α × Bool)) (ht : FreeGroup.IsReduced t) (p : ZMod ℓ)
    (hall : ∀ t', t' <+: t → ∃ r, walk (sigmaP c q hc) (.inl p) t' = .inl r) :
    ∃ n : ℕ, t = (cycWord c (p - n) n).reverse ∨ t = (cycWord c p n).map invL := by
  induction t generalizing p with
  | nil => exact ⟨0, .inl rfl⟩
  | cons l t ih =>
    obtain ⟨r, hr⟩ := hall [l] (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
    obtain ⟨n, hn⟩ := ih (ht.infix ⟨[l], [], by simp⟩) r fun t' ht' => by
      obtain ⟨r', h'⟩ := hall (l :: t') (List.cons_prefix_cons.mpr ⟨rfl, ht'⟩)
      exact ⟨r', by rwa [walk_cons, show stepL _ l _ = _ from hr] at h'⟩
    rcases (step_inl_inl c q hc).1 hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hn with rfl | rfl
    · refine ⟨n + 1, .inl ?_⟩
      rw [cycWord_succ', show p - (n + 1 : ℕ) = p - 1 - n by push_cast; ring, sub_add_cancel,
        List.reverse_append]
      rfl
    · rcases n with _ | n
      · exact ⟨1, .inl (by simp [cycWord])⟩
      · simp [FreeGroup.IsReduced, cycWord_succ, invL] at ht
    · rcases n with _ | n
      · exact ⟨1, .inr (by simp [cycWord])⟩
      · simp [FreeGroup.IsReduced, cycWord_succ', invL] at ht
    · exact ⟨n + 1, .inr (by rw [cycWord_succ, List.map_cons])⟩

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
  obtain ⟨n, r, hn, hVn, h⟩ : ∃ (n : ℕ) (r : ZMod ℓ), (n : ZMod ℓ) = 0 ∧ V.length = n ∧
      (IsConj (FreeGroup.mk V) (FreeGroup.mk (cycWord c r n)) ∨
        IsConj (FreeGroup.mk V) (FreeGroup.mk (cycWord c r n))⁻¹) := by
    rw [← List.reverse_reverse t₀, ← lift_mk_eq_walk] at hclosed
    obtain ⟨n, rfl | rfl⟩ := walk_inl_cases c q hc t₀ hred₀ p hall
    · rw [List.reverse_reverse] at hconj₀ hclosed
      have := lift_cycWord c q hc (p - n) n
      rw [sub_add_cancel, hclosed, Sum.inl.injEq, eq_comm, sub_eq_self] at this
      exact ⟨n, _, this, by simp [← hlen₀, cycWord], .inl hconj₀⟩
    · rw [show ((cycWord c p n).map invL).reverse = FreeGroup.invRev (cycWord c p n) from rfl,
        ← FreeGroup.inv_mk] at hconj₀ hclosed
      rw [map_inv, Equiv.Perm.inv_eq_iff_eq] at hclosed
      have := Sum.inl_injective (Equiv.injective _ ((lift_cycWord c q hc p n).trans hclosed))
      exact ⟨n, p, add_eq_left.mp this, by simp [← hlen₀, cycWord], .inr hconj₀⟩
  obtain ⟨k, rfl⟩ := (ZMod.natCast_eq_zero_iff n ℓ).mp hn
  have h0 := isConj_mk_cycWord c r _ hn
  rw [mul_comm, mk_cycWord_mul] at h0
  refine ⟨k, by rw [hVn, mul_comm], ?_⟩
  rw [mul_comm] at h
  refine h.imp (·.trans h0.symm) (·.trans ?_)
  obtain ⟨g, hg⟩ := isConj_iff.mp h0.symm
  exact isConj_iff.mpr ⟨g, by rw [← conj_inv, hg]⟩

end Cycle

section Separation

variable {α : Type} [DecidableEq α] [Finite α]

omit [DecidableEq α] [Finite α] in
private theorem mk_ne_one_of_isReduced {w : List (α × Bool)} (hw : FreeGroup.IsReduced w)
    (hne : w ≠ []) : FreeGroup.mk w ≠ 1 := by
  classical
  exact fun h => hne (by simpa [hw.reduce_eq] using congrArg FreeGroup.toWord h)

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
  refine isCyclicallyReduced_reverse ?_
  simp only [FreeGroup.IsCyclicallyReduced, FreeGroup.IsReduced, List.isChain_map,
    List.getLast?_map, List.head?_map, Option.mem_def, Option.map_eq_some_iff] at hu ⊢
  grind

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
  have hcyc : cycWord c 0 u.length = u := by
    refine List.ext_getElem (by simp [cycWord]) fun j hj hj' => ?_
    simp [cycWord, c, ZMod.val_natCast, Nat.mod_eq_of_lt hj']
  have hc : ∀ i : ZMod u.length, (c i).1 = (c (i + 1)).1 → (c i).2 = (c (i + 1)).2 := by
    intro i
    have hlt := ZMod.val_lt i
    have e : c (i + 1) = u[(i.val + 1) % u.length]'(Nat.mod_lt _ (by omega)) := by
      simp [c, ZMod.val_add, ZMod.val_one_eq_one_mod]
    rw [e]
    by_cases h : i.val + 1 < u.length
    · simp only [Nat.mod_eq_of_lt h]
      exact List.isChain_iff_getElem.mp hu.1 _ h
    · have heq : i.val + 1 = u.length := by omega
      simp only [heq, Nat.mod_self]
      refine hu.2 _ ?_ _ (by simp [List.head?_eq_getElem?])
      simp [List.getLast?_eq_getElem?, c, ← heq]
  refine ⟨ZMod u.length ⊕ ((α × ZMod u.length) × Q), inferInstance,
    FreeGroup.lift (sigmaP c q hc), .inl 0, ?_, fun x hx => ?_⟩
  · simpa [hcyc] using lift_cycWord c q hc 0 u.length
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
  have h1 : SemiconjBy g x x⁻¹ := by rw [SemiconjBy, ← hg]; group
  have h2 : SemiconjBy (g * g) x x := by simpa using h1.inv_right.mul_left h1
  obtain ⟨k, hk⟩ := hG g
  obtain ⟨m, hm⟩ := hp.pow (n := k)
  have hgpow : (g * g) ^ (m + 1) = g := by
    rw [← sq, ← pow_mul, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, ← hm, pow_succ, hk, one_mul]
  have h3 : Commute g x := hgpow ▸ Commute.pow_left h2 _
  have hxx : x * x = 1 := mul_eq_one_iff_eq_inv.mpr (mul_right_cancel (h3.eq.symm.trans h1.eq))
  obtain ⟨j, hj⟩ := hG x
  obtain ⟨m', hm'⟩ := hp.pow (n := j)
  rwa [hm', pow_succ, pow_mul, sq, hxx, one_pow, one_mul] at hj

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
  rcases l with ⟨a, _ | _⟩ <;> simp [sgnL] <;> rfl

private theorem mk_eq_prod_syl (L : List (α × Bool)) :
    FreeGroup.mk L = ((syl L).map fun s => FreeGroup.of s.1 ^ s.2).prod := by
  induction L with
  | nil => simp [syl, ← FreeGroup.one_eq_mk]
  | cons l L ih =>
    rw [show FreeGroup.mk (l :: L) = FreeGroup.mk [l] * FreeGroup.mk L from rfl, ih, mk_singleton]
    simp only [syl]
    rcases h : syl L with _ | ⟨s, S⟩
    · simp
    · simp only
      split_ifs with hs
      · simp only [List.map_cons, List.prod_cons, ← mul_assoc, hs, zpow_add]
      · simp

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

/- In a nonempty reduced word the first syllable has the generator of the first letter and an
exponent of its sign, and the other syllables have nonzero exponents. -/
private theorem syl_cons (l : α × Bool) (L : List (α × Bool)) (hL : FreeGroup.IsReduced (l :: L)) :
    ∃ e S, syl (l :: L) = (l.1, e) :: S ∧ 0 < sgnL l * e ∧ ∀ s ∈ S, s.2 ≠ 0 := by
  have hl : sgnL l * sgnL l = 1 := by unfold sgnL; split_ifs <;> rfl
  induction L generalizing l with
  | nil => exact ⟨sgnL l, [], rfl, by omega, by simp⟩
  | cons l' L ih =>
    obtain ⟨hred, hL'⟩ := FreeGroup.isReduced_cons_cons.mp hL
    obtain ⟨e, S, hS, he, h0⟩ := ih l' hL' (by unfold sgnL; split_ifs <;> rfl)
    rw [syl, hS]
    by_cases hs : l'.1 = l.1
    · have : sgnL l' = sgnL l := by simp [sgnL, hred hs.symm]
      exact ⟨sgnL l + e, S, by simp [hs], by rw [mul_add, hl, ← this]; omega, h0⟩
    · exact ⟨sgnL l, (l'.1, e) :: S, by simp [hs], by omega,
        List.forall_mem_cons.mpr ⟨right_ne_zero_of_mul he.ne', h0⟩⟩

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
  obtain ⟨l, L, hL⟩ := List.exists_cons_of_ne_nil (mt FreeGroup.toWord_eq_nil_iff.mp hw)
  obtain ⟨e, S, hS, he, h0⟩ := syl_cons l L (hL ▸ FreeGroup.isReduced_toWord)
  rw [← hL] at hS
  have hS0 : ∀ s ∈ (l.1, e) :: S, s.2 ≠ 0 :=
    List.forall_mem_cons.mpr ⟨right_ne_zero_of_mul he.ne', h0⟩
  have hSne := List.cons_ne_nil (l.1, e) S
  have hSchain := syl_isChain w.toWord
  have hwS := mk_eq_prod_syl w.toWord
  rw [FreeGroup.mk_toWord, hS] at hwS
  rw [hS] at hSchain
  generalize (l.1, e) :: S = T at *
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes ((T.map fun s => s.2.natAbs).sum + 3)
  have : Fact p.Prime := ⟨hpp⟩
  have he : ∀ s ∈ T, (s.2 : ZMod p) ≠ 0 := by
    intro s hs h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hle : s.2.natAbs ≤ (T.map fun s => s.2.natAbs).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hs)
    exact hS0 s hs (Int.eq_zero_of_abs_lt_dvd h0 (by rw [Int.abs_eq_natAbs]; omega))
  refine ⟨Matrix.GeneralLinearGroup.upperUnitriangular p (T.length + 1),
    inferInstance, inferInstance,
    (FreeGroup.lift (unitM p T hSchain)).codRestrict _
      (fun x => range_lift_unitM_le p T hSchain ⟨x, rfl⟩), p, hpp.odd_of_ne_two (by omega),
    IsPGroup.of_card
      (Matrix.GeneralLinearGroup.upperUnitriangular_sylow p (T.length + 1)).2.2.1,
    fun h => lift_unitM_ne_one p T hSchain hSne he ?_⟩
  rw [← hwS]
  simpa using congrArg Subtype.val h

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
  by_cases hu0 : u = []
  · subst hu0
    rw [one_of_sep _ h']
    exact .refl _
  by_cases hV0 : V = []
  · subst hV0
    rw [one_of_sep _ (sep_symm h')]
    exact .refl _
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
  have hk1 : 0 < k := Nat.pos_of_ne_zero fun h0 => hV0 (by simpa [h0] using hk)
  -- if `V` is conjugate to `w ^ k` for a cyclically reduced word `w` as long as `u`, then `k = 1`:
  -- otherwise a permutation representation tells `u` and `V` apart
  have power_case (w : List (α × Bool)) (hw : FreeGroup.IsCyclicallyReduced w)
      (hwu : w.length = u.length) (hVw : IsConj (FreeGroup.mk V) (FreeGroup.mk w ^ k)) :
      k = 1 := by
    by_contra hk2
    have hlen : (List.replicate k w).flatten.length = k * u.length := by simp [hwu]
    rw [← mk_flatten_replicate] at hVw
    obtain ⟨X, _, ρ, x₀, hx₀, hfree⟩ := exists_perm_fix _ (hw.flatten_replicate k)
      (List.ne_nil_of_length_pos (hlen ▸ Nat.mul_pos hk1 hpos)) u hu hu0 fun k' hk' => by
        rw [hlen] at hk'
        rcases Nat.eq_zero_or_pos k' with rfl | h0
        · omega
        · nlinarith [show 2 ≤ k by omega]
    obtain ⟨x, hx⟩ := fix_of_sep ρ (sep_symm (sep_of_isConj (IsConj.refl _) hVw h')) hx₀
    exact hfree x hx
  rcases hk' with hk' | hk'
  · obtain rfl := power_case u hu rfl hk'
    simpa using hk'.symm
  · exfalso
    obtain rfl := power_case (FreeGroup.invRev u) (isCyclicallyReduced_invRev hu)
      FreeGroup.invRev_length (by rwa [← FreeGroup.inv_mk, inv_pow])
    rw [pow_one] at hk'
    obtain ⟨P, _, _, ρ, p, hp, hP, hρ⟩ :=
      exists_oddPGroup_hom _ (mk_ne_one_of_isReduced hu.1 hu0)
    obtain ⟨g, hg⟩ := sep_of_isConj (IsConj.refl _) hk' h' ρ.ker inferInstance inferInstance
    simp only [MonoidHom.mem_ker, map_mul, map_inv, inv_inv] at hg
    rw [mul_eq_one_iff_eq_inv] at hg
    exact hρ (eq_one_of_isConj_inv hp hP (isConj_iff.mpr ⟨ρ g, hg⟩))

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
    have h2 : i (r (FreeGroup.mk [l])) = FreeGroup.mk [l] := by
      rcases l with ⟨a, _ | _⟩
      · rw [show FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ from rfl, map_inv, map_inv, h1]
      · exact h1
    rw [show FreeGroup.mk (l :: w) = FreeGroup.mk [l] * FreeGroup.mk w from rfl, map_mul, map_mul,
      h2, ih hw]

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
