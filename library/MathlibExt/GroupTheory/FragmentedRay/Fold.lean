/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FragmentedRay.Ray

/-!
# Contraction of directed traversal counts

A traversal is specified by its starting time, direction and layer. On folding a double tile
at the central seam, its three versions have the same position and layer. The three side bits
change by `b`, `c`, `b ^^ c`, so they cannot all finish on the opposite side.
-/

@[expose] public section
noncomputable section
namespace FragmentedRay
open Equiv Finset

/-- Time, direction of travel (`true` for left), and layer at one end of a traversal. -/
abbrev Token := ℕ × Bool × Fin 5

namespace Word
variable {w : Word} {z v L : ℤ} {k n s t : ℕ} {d : Bool} {p q : Point}

private def coord (z L : ℤ) (d : Bool) (x : ℕ) : ℤ := if d then z + L - 1 - x else x - z

private def travel (w : Word) (p : Point) (z L : ℤ) (d : Bool) (s t : ℕ) : Prop :=
  Crosses (fun u => coord z L d (w.path p u).1) 0 (L - 1) s t

open scoped Classical in
private def starts (w : Word) (n : ℕ) (z L : ℤ) : Finset Token :=
  ((range n) ×ˢ (univ : Finset (Bool × Fin 5))).filter fun e =>
    ∃ p t, t ≤ n ∧ w.travel p z L e.2.1 e.1 t ∧ (w.path p e.1).2 = e.2.2

private theorem starts_iff {i : Fin 5} : (s, d, i) ∈ w.starts n z L ↔
    ∃ p t, t ≤ n ∧ w.travel p z L d s t ∧ (w.path p s).2 = i := by
  simp only [starts, mem_filter, mem_product, mem_range, mem_univ, and_true]
  exact and_iff_right_of_imp fun ⟨_, _, ht, h, _⟩ => h.1.trans_le ht

private theorem travel.first (h : w.travel p z L d s t) (hL : 2 < L) (hz : 2 ∣ z)
    (hl : 2 ∣ L) : w.act s = transport 0 (w.path p s).2 ∧
    coord z L d (w.path p (s + 1)).1 = 1 ∧ (w.path p (s + 1)).2 = (w.path p s).2 := by
  simp only [travel, Crosses] at h
  have init := h.2.1
  have next : 0 < coord z L d (w.path p (s + 1)).1 := by
    rcases Nat.eq_or_lt_of_le h.1 with e | e
    · change s + 1 = t at e
      rw [e, h.2.2.1]
      omega
    · exact (h.2.2.2 _ (by omega) e).1
  rw [w.step] at next ⊢
  generalize w.path p s = x at init next ⊢
  have hg := w.mem s
  generalize w.act s = g at hg next ⊢
  rcases hg with ⟨⟨j, i⟩, rfl⟩ | ⟨⟨m, a, b, c⟩, rfl⟩
  · change 0 < coord z L d (if x.2 = i then move j x.1 else x.1) at next
    split at next
    next hi =>
      subst i
      have e := move_eq j x.1
      unfold coord at init next
      have hj : j = 0 := by
        by_contra hn
        simp only [advance, ite_eq_right hn] at e
        split_ifs at init next e <;> omega
      subst j
      refine ⟨rfl, ?_, rfl⟩
      change coord z L d (if x.2 = x.2 then move 0 x.1 else x.1) = 1
      simp only [coord]
      simp only [advance] at e
      split_ifs at init next e ⊢ <;> omega
    next => omega
  · simp only [gate_apply] at next
    omega

private theorem travel.copy (h : w.travel p z (2 ^ k) d s t) (hk : 2 ≤ k)
    (hz : 2 ^ k ∣ z) (hv : 2 ^ k ∣ v) (h₀ : 0 ≤ v) :
    ∃ q, w.travel q v (2 ^ k) d s t ∧ (w.path q s).2 = (w.path p s).2 ∧
      (w.path q t).2 = (w.path p t).2 := by
  have hL : (2 : ℤ) < 2 ^ k := by
    have := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hk
    omega
  have hl : (2 : ℤ) ∣ 2 ^ k := dvd_pow_self _ (by omega)
  have ez := hl.trans hz
  have ev := hl.trans hv
  let x := (w.path p s).1
  have init : coord z (2 ^ k) d x = 0 := h.2.1
  have pos : 0 ≤ (x : ℤ) - z + v := by unfold coord at init; split at init <;> omega
  obtain ⟨q, hq⟩ := (w.prefix s).surjective (((x : ℤ) - z + v).toNat, (w.path p s).2)
  change w.path q s = _ at hq
  have eq (u : ℕ) (lo : s ≤ u) (hi : u ≤ t) :
      relative z (w.path p u) = relative v (w.path q u) := by
    induction u, lo using Nat.le_induction with
    | base =>
      rw [hq]
      simp only [relative, Int.toNat_of_nonneg pos, add_sub_cancel_right, x]
    | succ u lo ih =>
      specialize ih (by omega)
      have e : (w.path p u).1 - z = (w.path q u).1 - v := congrArg Prod.fst ih
      have lay : (w.path p u).2 = (w.path q u).2 := congrArg (@Prod.snd ℤ (Fin 5)) ih
      rw [w.step, w.step]
      rcases lo.eq_or_lt with rfl | hu
      · rw [(h.first hL ez hl).1]
        simp only [relative, transport, coe_fn_mk, ← lay, Prod.mk.injEq, and_true]
        have hp := move_eq 0 (w.path p s).1
        have hq' := move_eq 0 (w.path q s).1
        simp only [advance] at hp hq'
        split_ifs at hp hq' ⊢ <;> omega
      · apply letter_congr (w.mem u) ih (by omega)
        have hh := h.2.2.2 u hu hi
        dsimp only [coord] at hh
        let y := bond (w.path p u).1 - z
        have l : 0 < y := by unfold y bond; split at hh <;> omega
        have r : y < 2 ^ k := by unfold y bond; split at hh <;> omega
        have e₁ : bond (w.path p u).1 = z + y := by unfold y; omega
        have e₂ : bond (w.path q u).1 = v + y := by unfold y bond; omega
        rw [e₁, e₂, dye_add hz l.ne' (by omega) r, dye_add hv l.ne' (by omega) r]
  have co (u : ℕ) (lo : s ≤ u) (hi : u ≤ t) : coord v (2 ^ k) d (w.path q u).1 =
      coord z (2 ^ k) d (w.path p u).1 := by
    have e : (w.path p u).1 - z = (w.path q u).1 - v := congrArg Prod.fst (eq u lo hi)
    unfold coord
    split <;> omega
  simp only [travel, Crosses] at h ⊢
  refine ⟨q, ⟨h.1, (co s le_rfl h.1.le).trans h.2.1, (co t h.1.le le_rfl).trans h.2.2.1,
    fun u l r => ?_⟩, congrArg (@Prod.snd ℤ (Fin 5)) (eq s le_rfl h.1.le).symm,
    congrArg (@Prod.snd ℤ (Fin 5)) (eq t h.1.le le_rfl).symm⟩
  rw [co u l.le r.le]
  exact h.2.2.2 u l r

private theorem extract (h : w.travel p z L d s t) {a b : ℤ}
    (ha : 0 ≤ a) (hb : b < L) (hab : a < b) :
    ∃ i j, s ≤ i ∧ j ≤ t ∧ Crosses (fun u => coord z L d (w.path p u).1) a b i j := by
  simp only [travel, Crosses] at h
  apply cut (x := fun u => coord z L d (w.path p u).1) h.1.le hab (h.2.1.le.trans ha)
    (by have e := h.2.2.1; omega)
  intro u _ _
  have := w.speed p u
  unfold coord
  split <;> omega

private theorem inside (h : w.travel p 0 (16 * L) d s t)
    (lo : L < z) (hi : z + L < 16 * L) :
    ∃ i j, s < i ∧ j < t ∧ w.travel p (z - L) (2 * L) d i j := by
  let a := if d then 16 * L - z - L else z - L
  have ha : 0 < a := by unfold a; split <;> omega
  have hb : a + 2 * L < 16 * L := by unfold a; split <;> omega
  obtain ⟨i, j, hs, ht, ij, xi, xj, m⟩ := extract h ha.le
    (by omega : a + 2 * L - 1 < 16 * L) (by omega)
  have sub (x : ℕ) : coord (z - L) (2 * L) d x = coord 0 (16 * L) d x - a := by
    unfold coord a
    split <;> omega
  simp only [travel, Crosses] at h ⊢
  dsimp only at xi xj m
  refine ⟨i, j, hs.lt_of_ne ?_, ht.lt_of_ne ?_, ij, by rw [sub, xi]; omega,
    by rw [sub, xj]; omega, ?_⟩
  · intro e
    subst i
    rw [h.2.1] at xi
    omega
  · intro e
    subst j
    rw [h.2.2.1] at xj
    omega
  · intro u l r
    have := m u l r
    rw [sub]
    omega

private theorem inject (w : Word) (n : ℕ) (lo : L < z) (hi : z + L < 16 * L) :
    (w.starts n 0 (16 * L)).card ≤ (w.starts n (z - L) (2 * L)).card := by
  let A := w.starts n 0 (16 * L)
  let B := w.starts n (z - L) (2 * L)
  have sub (a : A) : ∃ (b : B) (p : Point) (t : ℕ), a.val.2.1 = b.val.2.1 ∧
      w.travel p 0 (16 * L) a.val.2.1 a.val.1 t ∧ (w.path p a.val.1).2 = a.val.2.2 ∧
      a.val.1 < b.val.1 ∧ b.val.1 < t ∧ (w.path p b.val.1).2 = b.val.2.2 ∧
      coord (z - L) (2 * L) b.val.2.1 (w.path p b.val.1).1 = 0 := by
    obtain ⟨⟨s, d, l⟩, h⟩ := a
    obtain ⟨p, t, ht, hp, e⟩ := starts_iff.mp h
    obtain ⟨i, j, hs, hj, h'⟩ := inside hp lo hi
    have m : (i, d, (w.path p i).2) ∈ B := starts_iff.mpr ⟨p, j, hj.le.trans ht, h', rfl⟩
    exact ⟨⟨_, m⟩, p, t, rfl, hp, e, hs, h'.1.trans hj, rfl, h'.2.1⟩
  choose f P T H using sub
  apply card_le_card_of_injective (f := f)
  intro a b e
  have ha := H a
  rw [e] at ha
  obtain ⟨da, u, xa, ia, ja, ea, ra⟩ := ha
  obtain ⟨db, v, xb, ib, jb, eb, rb⟩ := H b
  have eq : P a = P b := by
    apply (w.prefix (f b).val.1).injective
    apply Prod.ext _ (ea.trans eb.symm)
    unfold coord at ra rb
    split_ifs at ra rb <;> omega
  rw [eq, da] at u
  rw [eq] at xa
  rw [db] at v
  simp only [travel, Crosses] at u v
  let X := fun t => coord 0 (16 * L) (f b).val.2.1 (w.path (P b) t).1
  have same := visits_unique (bound := fun i => X i = 0 ∨ X i = 16 * L - 1)
    ia ja ib jb (.inl u.2.1) (.inr u.2.2.1) (.inl v.2.1) (.inr v.2.2.1)
    (fun i l r => by have := u.2.2.2 i l r; unfold X; omega)
    (fun i l r => by have := v.2.2.2 i l r; unfold X; omega)
  rw [same.1] at xa
  exact Subtype.ext (Prod.ext same.1 (Prod.ext (da.trans db.symm) (xa.symm.trans xb)))

private theorem restrict (w : Word) (n : ℕ) (hk : 2 ≤ k) (hz : 2 ^ k ∣ z) :
    w.starts n (z - 2 ^ k) (2 * 2 ^ k) ⊆ w.starts n 0 (2 ^ k) := by
  rintro ⟨s, d, l⟩ h
  obtain ⟨p, t, ht, hp, e⟩ := starts_iff.mp h
  have hL : (2 : ℤ) < 2 ^ k := by
    have := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hk
    omega
  obtain ⟨i, j, hs, hj, ij, xi, xj, mid⟩ := extract hp (a := 0) (b := 2 ^ k - 1)
    le_rfl (by omega) (by omega)
  have si : s = i := hs.eq_or_lt.resolve_right fun h =>
    (hp.2.2.2 i h (ij.trans_le hj)).1.ne' xi
  subst i
  let a := if d then z else z - 2 ^ k
  have ha : 2 ^ k ∣ a := by
    unfold a
    split
    · exact hz
    · exact dvd_sub hz (dvd_refl _)
  have h' : w.travel p a (2 ^ k) d s j := by
    have eq : coord a (2 ^ k) d = coord (z - 2 ^ k) (2 * 2 ^ k) d := by
      funext x
      unfold coord a
      split <;> omega
    unfold travel
    rw [eq]
    exact ⟨ij, xi, xj, mid⟩
  obtain ⟨q, hq, eq, _⟩ := h'.copy hk ha (dvd_zero _) le_rfl
  exact starts_iff.mpr ⟨q, j, hj.trans ht, hq, eq.trans e⟩

private def depth (x : ℤ) : ℤ := if x < 0 then -1 - x else x
private def side (x : ℤ) : Bool := decide (x < 0)

private theorem color {x r : ℤ} (hz : 2 ^ k ∣ z) (he : 2 ∣ z) (hr : depth (x - z) = r)
    (hu : r < 2 ^ k - 1) :
    dye (bond x) = if r = 0 then dye z else dye (bond r) := by
  unfold depth at hr
  by_cases e : r = 0
  · have eq : bond x = z := by unfold bond; split at hr <;> omega
    simp [eq, e]
  have l : 0 < bond r := by unfold bond; split at hr <;> omega
  have h : bond r < 2 ^ k := by unfold bond; omega
  rw [ite_eq_right e]
  split at hr
  · have eq : bond x = z + -bond r := by unfold bond; omega
    rw [eq, dye_add hz (by omega) (by omega) (by omega), dye_neg]
  · have eq : bond x = z + bond r := by unfold bond; omega
    rw [eq, dye_add hz l.ne' (by omega) h]

private theorem fold_move (j : Fin 4) (r : ℤ) : ∃ y : ℤ, ∀ (x : ℕ) (z : ℤ) (k : ℕ),
    2 ^ k ∣ z → 2 ∣ z → depth (x - z) = r → r < 2 ^ k - 1 →
    depth (move j x - z) = y ∧ side (move j x - z) =
      (side (x - z) ^^ (decide (r = 0) && enabled j (dye z))) := by
  refine ⟨advance j (dye (bond r)) r, ?_⟩
  intro x z k hz he hr hu
  rw [move_eq, color hz he hr hu]
  by_cases e : r = 0
  · rw [e] at hr ⊢
    have zero : enabled 0 (dye z) = false := by cases dye z <;> rfl
    have small : (x : ℤ) = z ∨ (x : ℤ) = z - 1 := by unfold depth at hr; split at hr <;> omega
    have h₀ : dye (bond 0) = none := by simp [bond, dye]
    simp only [h₀, decide_true, Bool.true_and]
    by_cases hj : j = 0
    · simp only [hj, advance, zero, Bool.xor_false, depth, side]
      constructor
      · split_ifs <;> omega
      · rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        split_ifs <;> omega
    · have ne : enabled j none = false := rfl
      simp only [advance, ite_eq_right hj, ne, Bool.false_eq_true, ↓reduceIte, depth, side]
      constructor
      · split_ifs <;> omega
      · rw [Bool.eq_iff_iff, decide_eq_true_eq]
        cases hm : enabled j (dye z) <;> simp
        split_ifs <;> omega
  · simp only [ite_eq_right e, decide_eq_false e, Bool.false_and, Bool.xor_false]
    have hr' : 0 < r := by unfold depth at hr; split at hr <;> omega
    unfold depth at hr
    constructor
    · unfold depth advance
      split_ifs at hr ⊢ <;> omega
    · unfold side
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      unfold advance
      split_ifs at hr ⊢ <;> omega

private theorem fold_letter {g : Perm Point} (hg : g ∈ alphabet) (r : ℤ) (i : Fin 5) :
    ∃ y a j, ∀ (p : Point) (z : ℤ) (k : ℕ), 2 ^ k ∣ z → 2 ∣ z → dye z ≠ some 0 →
      depth (p.1 - z) = r → r < 2 ^ k - 1 → p.2 = i → depth ((g p).1 - z) = y ∧
        (g p).2 = a ∧ side ((g p).1 - z) =
          (side (p.1 - z) ^^ (decide (r = 0) && enabled j (dye z))) := by
  have zero (m) : enabled 0 m = false := by cases m <;> rfl
  rcases hg with ⟨⟨j, a⟩, rfl⟩ | ⟨⟨m, a, b, c⟩, rfl⟩
  · by_cases e : i = a
    · obtain ⟨y, h⟩ := fold_move j r
      refine ⟨y, i, j, ?_⟩
      rintro ⟨x, l⟩ z k hz he _ hr hu hi
      change l = i at hi
      subst l
      obtain ⟨h₁, h₂⟩ := h x z k hz he hr hu
      simp only [transport, coe_fn_mk, ite_eq_left e, h₁, h₂, and_self]
    · refine ⟨r, i, 0, ?_⟩
      rintro ⟨x, l⟩ z k _ _ _ hr _ hi
      change l = i at hi
      subst l
      simp [transport, e, zero, hr]
  · refine ⟨r, if m = false ∨ dye (bond r) = some 0 then cycle a b c i else i, 0, ?_⟩
    intro p z k hz he hd hr hu hi
    have h : p.1 ∈ marked ↔ dye (bond r) = some 0 := by
      change dye (bond p.1) = some 0 ↔ _
      rw [color hz he hr hu]
      split
      next e => exact iff_of_false hd (by simp [e, bond, dye])
      next => rfl
    cases m <;> simp [gate_apply, hr, h, zero, hi]

private theorem parity (w : Word) (n : ℕ) (hk : 2 ≤ k) {b c e : ℤ}
    (hb : 2 ^ k ∣ b) (hc : 2 ^ k ∣ c) (he : 2 ^ k ∣ e)
    (db : dye b = some 1) (dc : dye c = some 2) (de : dye e = some 3) :
    ∀ i ∈ w.starts n (b - 2 ^ k) (2 * 2 ^ k), i ∈ w.starts n (c - 2 ^ k) (2 * 2 ^ k) →
      i ∉ w.starts n (e - 2 ^ k) (2 * 2 ^ k) := by
  rintro ⟨s, d, i⟩ ab ac ae
  obtain ⟨p, t, _, hp, ep⟩ := starts_iff.mp ab
  obtain ⟨q, u, _, hq, eq⟩ := starts_iff.mp ac
  obtain ⟨r, v, _, hr, er⟩ := starts_iff.mp ae
  have hl : (2 : ℤ) < 2 ^ k := by
    have := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hk
    omega
  have hdv : (2 : ℤ) ∣ 2 ^ k := dvd_pow_self _ (by omega)
  have frame {p : Point} {z : ℤ} {t : ℕ}
      (h : w.travel p (z - 2 ^ k) (2 * 2 ^ k) d s t) (hz : 2 ^ k ∣ z)
      (el : (w.path p s).2 = i) :
      s + 1 ≤ t ∧ depth ((w.path p (s + 1)).1 - z) = 2 ^ k - 2 ∧
      side ((w.path p (s + 1)).1 - z) = !d ∧ (w.path p (s + 1)).2 = i ∧
      depth ((w.path p t).1 - z) = 2 ^ k - 1 ∧ side ((w.path p t).1 - z) = d ∧
      ∀ a, s + 1 ≤ a → a < t → depth ((w.path p a).1 - z) < 2 ^ k - 1 := by
    obtain ⟨_, f, l⟩ := h.first (by omega) (dvd_sub (hdv.trans hz) hdv) (dvd_mul_right _ _)
    simp only [travel, Crosses] at h
    refine ⟨h.1, ?_, ?_, l.trans el, ?_, ?_, ?_⟩
    · unfold coord at f
      unfold depth
      split_ifs at f ⊢ <;> omega
    · cases d <;> simp [coord, side] at f ⊢ <;> omega
    · have he := h.2.2.1
      unfold coord at he
      unfold depth
      split_ifs at he ⊢ <;> omega
    · have hf := h.2.2.1
      cases d <;> simp [coord, side] at hf ⊢ <;> omega
    · intro a h₁ h₂
      have m := h.2.2.2 a h₁ h₂
      unfold coord at m
      unfold depth
      split_ifs at m ⊢ <;> omega
  obtain ⟨pt, pf, ps, pl, pd, pe, pi⟩ := frame hp hb ep
  obtain ⟨qt, qf, qs, ql, qd, qe, qi⟩ := frame hq hc eq
  obtain ⟨rt, rf, rs, rl, rd, re, ri⟩ := frame hr he er
  have sync (a : ℕ) (ha : s + 1 ≤ a) (atp : a ≤ t) (atq : a ≤ u) (atr : a ≤ v) :
      depth ((w.path p a).1 - b) = depth ((w.path q a).1 - c) ∧
      depth ((w.path p a).1 - b) = depth ((w.path r a).1 - e) ∧
      (w.path p a).2 = (w.path q a).2 ∧ (w.path p a).2 = (w.path r a).2 ∧
      (side ((w.path p a).1 - b) ^^ side ((w.path q a).1 - c)) =
        (side ((w.path r a).1 - e) ^^ !d) := by
    induction a, ha using Nat.le_induction with
    | base => simp only [pf, qf, rf, pl, ql, rl, ps, qs, rs, and_self]
    | succ a h ih =>
      obtain ⟨d₁, d₂, l₁, l₂, xor⟩ := ih (by omega) (by omega) (by omega)
      obtain ⟨y, l, j, H⟩ := fold_letter (w.mem a) (depth ((w.path p a).1 - b)) (w.path p a).2
      have hlt := pi a h atp
      obtain ⟨p₁, p₂, p₃⟩ := H _ b k hb (hdv.trans hb) (by simp [db]) rfl hlt rfl
      obtain ⟨q₁, q₂, q₃⟩ := H _ c k hc (hdv.trans hc) (by simp [dc]) d₁.symm hlt l₁.symm
      obtain ⟨r₁, r₂, r₃⟩ := H _ e k he (hdv.trans he) (by simp [de]) d₂.symm hlt l₂.symm
      rw [w.step, w.step, w.step]
      refine ⟨p₁.trans q₁.symm, p₁.trans r₁.symm, p₂.trans q₂.symm, p₂.trans r₂.symm, ?_⟩
      rw [p₃, q₃, r₃, db, dc, de, xor_step xor]
      have bits : ∀ (m : Bool) (j : Fin 4),
          ((m && enabled j (some 1)) ^^ (m && enabled j (some 2))) =
            (m && enabled j (some 3)) := by decide
      rw [bits, Bool.xor_assoc, Bool.xor_assoc, Bool.xor_comm (!d)]
  let m := min t (min u v)
  have m₀ : s + 1 ≤ m := by unfold m; omega
  obtain ⟨h₁, h₂, _, _, xor⟩ := sync m m₀ (by unfold m; omega) (by unfold m; omega)
    (by unfold m; omega)
  have endHit : m = t ∨ m = u ∨ m = v := by unfold m; omega
  have last : depth ((w.path p m).1 - b) = 2 ^ k - 1 := by
    rcases endHit with h | h | h
    · rwa [h]
    · rwa [h₁, h]
    · rwa [h₂, h]
  have mt : m = t := (min_le_left _ _).eq_or_lt.resolve_right fun h => (pi m m₀ h).ne last
  have mu : m = u := by
    by_contra h
    exact (qi m m₀ (by unfold m at *; omega)).ne (h₁.symm.trans last)
  have mv : m = v := by
    by_contra h
    exact (ri m m₀ (by unfold m at *; omega)).ne (h₂.symm.trans last)
  rw [← mt] at pe
  rw [← mu] at qe
  rw [← mv] at re
  simp [pe, qe, re] at xor

private theorem centers (k : ℕ) (i : Fin 4) :
    ∃ z : ℤ, 2 ^ k ∣ z ∧ 2 ^ k < z ∧ z + 2 ^ k < 16 * 2 ^ k ∧ dye z = some i := by
  let j := (i.val + 4 - k % 4) % 4
  have hj : (k + j) % 4 = i.val := by unfold j; omega
  let a : ℤ := if j = 0 then 3 else 1
  refine ⟨2 ^ (k + j) * a, dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _, ?_, ?_, ?_⟩
  · have e : (0 : ℤ) < 2 ^ k := by positivity
    have he : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by unfold j; omega
    rw [pow_add]
    rcases he with h | h | h | h <;> norm_num [a, h]
  · have e : (0 : ℤ) < 2 ^ k := by positivity
    have he : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by unfold j; omega
    rw [pow_add]
    rcases he with h | h | h | h <;> norm_num [a, h] <;> omega
  · rw [dye_odd _ _ (by unfold a; split <;> decide)]
    exact congrArg some (Fin.ext hj)

private theorem shrink (w : Word) (n : ℕ) (hk : 2 ≤ k) :
    3 * (w.starts n 0 (2 ^ (k + 4))).card ≤ 2 * (w.starts n 0 (2 ^ k)).card := by
  obtain ⟨b, hb, bl, bh, db⟩ := centers k 1
  obtain ⟨c, hc, cl, ch, dc⟩ := centers k 2
  obtain ⟨e, he, el, eh, de⟩ := centers k 3
  rw [show (2 : ℤ) ^ (k + 4) = 16 * 2 ^ k by rw [pow_add, mul_comm]; rfl]
  exact three_seams (w.restrict n hk hb) (w.restrict n hk hc) (w.restrict n hk he)
    (w.parity n hk hb hc he db dc de) (w.inject n bl bh) (w.inject n cl ch) (w.inject n el eh)

open scoped Classical in
/-- End records of strict crossings in the first tile of width `2^k` by time `n`. -/
@[no_expose] def arrivals (w : Word) (n k : ℕ) : Finset Token :=
  ((range (n + 1)) ×ˢ (univ : Finset (Bool × Fin 5))).filter fun e =>
    ∃ p s, w.travel p 0 (2 ^ k) e.2.1 s e.1 ∧ (w.path p e.1).2 = e.2.2

/-- Every strict traversal from an aligned port in either direction, ending by `n`, has
its end record in the reference tile when `k ≥ 2`. -/
theorem mem_arrivals (hk : 2 ≤ k) (hz : 2 ^ k ∣ z) (ht : t ≤ n)
    (h : Crosses (fun u => along d z (w.path p u).1) 0 (2 ^ k - 1) s t) :
    (t, d, (w.path p t).2) ∈ w.arrivals n k := by
  classical
  let a := if d then z - 2 ^ k else z
  have ha : 2 ^ k ∣ a := by
    unfold a
    split
    · exact dvd_sub hz (dvd_refl _)
    · exact hz
  have eq : coord a (2 ^ k) d = along d z := by
    funext x
    unfold coord along a
    split <;> omega
  have tr : w.travel p a (2 ^ k) d s t := by unfold travel; rwa [eq]
  obtain ⟨q, hq, _, e⟩ := tr.copy hk ha (dvd_zero _) le_rfl
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht),
    mem_univ _⟩, q, s, hq, e⟩

private theorem ends_le (w : Word) (n k : ℕ) :
    (w.arrivals n k).card ≤ (w.starts n 0 (2 ^ k)).card := by
  classical
  let A := w.arrivals n k
  let B := w.starts n 0 (2 ^ k)
  have pre (a : A) : ∃ (b : B) (p : Point), a.val.2.1 = b.val.2.1 ∧
      w.travel p 0 (2 ^ k) b.val.2.1 b.val.1 a.val.1 ∧ (w.path p b.val.1).2 = b.val.2.2 ∧
      (w.path p a.val.1).2 = a.val.2.2 := by
    obtain ⟨⟨t, d, i⟩, h⟩ := a
    unfold A arrivals at h
    obtain ⟨m, p, s, hp, e⟩ := mem_filter.mp h
    have ht : t ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp m).1)
    have u : (s, d, (w.path p s).2) ∈ B := starts_iff.mpr ⟨p, t, ht, hp, rfl⟩
    exact ⟨⟨_, u⟩, p, rfl, hp, rfl, e⟩
  choose f P H using pre
  apply card_le_card_of_injective (f := f)
  intro a b e
  have ha := H a
  rw [e] at ha
  obtain ⟨da, u, xa, ea⟩ := ha
  obtain ⟨db, v, xb, eb⟩ := H b
  simp only [travel, Crosses] at u v
  have eq : P a = P b := by
    apply (w.prefix (f b).val.1).injective
    apply Prod.ext _ (xa.trans xb.symm)
    have h := u.2.1
    have h' := v.2.1
    unfold coord at h h'
    split_ifs at h h' <;> omega
  rw [eq] at u ea
  have same : a.val.1 = b.val.1 := by
    rcases lt_trichotomy a.val.1 b.val.1 with h | h | h
    · exact ((v.2.2.2 _ u.1 h).2.ne u.2.2.1).elim
    · exact h
    · exact ((u.2.2.2 _ v.1 h).2.ne v.2.2.1).elim
  rw [same] at ea
  exact Subtype.ext (Prod.ext same (Prod.ext (da.trans db.symm) (ea.symm.trans eb)))

/-- At level `2 + 4j`, the number of distinct arrival records by time `n` is bounded by
`10 n (2/3)^j`. -/
theorem arrivals_bound (w : Word) (n j : ℕ) :
    ((w.arrivals n (2 + 4 * j)).card : ℝ) ≤ 10 * n * (2 / 3 : ℝ) ^ j := by
  classical
  apply le_trans (Nat.cast_le.mpr (w.ends_le n _))
  induction j with
  | zero =>
    have h : (w.starts n 0 (2 ^ (2 + 4 * 0))).card ≤ n * 10 := by
      unfold starts
      apply (card_filter_le _ _).trans
      simp
    rw [pow_zero, mul_one, mul_comm (10 : ℝ)]
    exact_mod_cast h
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_succ (2 / 3 : ℝ), ← mul_assoc]
    have h : (3 : ℝ) * (w.starts n 0 (2 ^ (2 + 4 * j + 4))).card ≤
        2 * (w.starts n 0 (2 ^ (2 + 4 * j))).card := by
      exact_mod_cast w.shrink n (show 2 ≤ 2 + 4 * j by omega)
    linarith

end Word
end FragmentedRay
