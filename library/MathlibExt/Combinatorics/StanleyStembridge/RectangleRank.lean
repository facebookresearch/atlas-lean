/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.FindRectangle
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.PiLex
import Mathlib.Data.DFinsupp.WellFounded

/-!
# A decreasing measure for rectangular modular reductions

At threshold `t`, first compare the number of cuts strictly above `t`. Among ties compare the
amount by which the value at that first passage falls short of the end of the constant run
containing `t`. Read these pairs lexicographically, starting at the smallest threshold.
-/

namespace StanleyStembridge.Hessenberg

/-- Lexicographic boundary measure for rectangle reductions. Each entry compares the first
passage above its threshold and then a distance to the next change of cut value. -/
@[expose] public def rank {n : ℕ} (e : Hessenberg n) : Lex (Fin n → Lex (ℕ × ℕ)) :=
  toLex (fun t => toLex (n - e.above t, e.above (e.value t) - e.value (e.above t)))

namespace Rectangle

variable {n : ℕ} {e : Hessenberg n} (s : Rectangle e)

private theorem plateau {k : ℕ} (hl : s.left ≤ k) (hr : k < s.right) : e.value k = s.v := by
  have hk := hr.trans_le s.right_le
  simpa [value, hk] using s.inside ⟨k, hk⟩ hl hr

private theorem val_raised (k : ℕ) : s.raised.value k =
    if s.left ≤ k ∧ k < s.right then s.v + 1 else e.value k := by
  by_cases h : k < n
  · simpa [value, h] using s.raised_cut ⟨k, h⟩
  · have hn : ¬k < s.right := fun hh => h (hh.trans_le s.right_le)
    simp [value, h, hn]

private theorem val_slid (k : ℕ) : s.slid.value k = if k = s.left then s.bottom else
    if s.left ≤ k ∧ k < s.right then s.v + 1 else e.value k := by
  by_cases h : k < n
  · simpa [value, h] using s.slid_cut ⟨k, h⟩
  · have hn : ¬k < s.right := fun hh => h (hh.trans_le s.right_le)
    have he : k ≠ s.left := fun hh => hn (hh ▸ s.width_pos)
    simp [value, h, hn, he]

private theorem above_raised {t : ℕ} (ht : t < s.v) : s.raised.above t = e.above t := by
  unfold above
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, raised_cut]
  split <;> rename_i h
  · rw [s.inside k h.1 h.2]
    omega
  · rfl

private theorem above_slid {t : ℕ} (ht : t < s.bottom) : s.slid.above t = e.above t := by
  unfold above
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, slid_cut]
  have hd := s.depth_pos
  have hw := s.width_pos
  split_ifs with he hi
  · rw [s.inside k he.ge (by omega)]
    omega
  · rw [s.inside k hi.1 hi.2]
    omega
  · rfl

private theorem boundary (s : Rectangle e) : e.above s.bottom = s.left := by
  let i := s.left
  have hroom := s.room
  have hwidth := s.width_pos
  have hright := s.right_le
  have hd := s.depth_pos
  have hv := s.plateau le_rfl hwidth
  have hi : ¬s.left < e.above s.bottom := fun h =>
    hd.not_ge (hv ▸ (value_le_iff (e := e) (by omega)).mpr h)
  have hj : s.left - 1 < n := by omega
  have hprev := s.before (⟨s.left - 1, hj⟩ : Fin n) (by dsimp; omega)
  have hc : e.value (s.left - 1) ≤ s.bottom := by simpa [value, hj] using hprev
  have hh := (value_le_iff (e := e) (t := s.bottom) (by omega)).mp hc
  omega

private abbrev slot (p : Hessenberg n) (t : ℕ) : Lex (ℕ × ℕ) :=
  toLex (n - p.above t, p.above (p.value t) - p.value (p.above t))

private theorem rank_lt_of_slot {p q : Hessenberg n} {t : Fin n} (hlt : slot p t < slot q t)
    (hle : ∀ j : Fin n, j < t → slot p j ≤ slot q j) : rank p < rank q := by
  classical
  let S := Finset.univ.filter fun i : Fin n => i ≤ t ∧ slot p i ≠ slot q i
  have mem (i : Fin n) : i ∈ S ↔ i ≤ t ∧ slot p i ≠ slot q i := by simp [S]
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S id ⟨t, (mem t).mpr ⟨le_rfl, hlt.ne⟩⟩
  obtain ⟨hit, hne⟩ := (mem i).mp hi
  refine ⟨i, fun j hj => ?_, ?_⟩
  · by_contra hn
    exact hj.not_ge (hmin j ((mem j).mpr ⟨hj.le.trans hit, hn⟩))
  · rcases hit.lt_or_eq with h | rfl
    · exact lt_of_le_of_ne (hle i h) hne
    · exact hlt

private theorem val_flat {t : ℕ} (ht : s.bottom ≤ t) (hv : t ≤ s.v) : e.value t = e.value s.v := by
  have hn := s.room.trans (s.width_pos.trans_le s.right_le)
  have ht' := hv.trans_lt hn
  simpa only [value, ht', hn, ↓reduceDIte] using
    s.flat ⟨t, ht'⟩ ⟨s.v, hn⟩ ht hv s.depth_pos.le le_rfl

private theorem raised_ge (i : ℕ) : e.value i ≤ s.raised.value i := by
  rw [s.val_raised]
  split
  · rename_i h; rw [s.plateau h.1 h.2]; omega
  · rfl

private theorem unchanged_before (p : Hessenberg n) (t : ℕ) (h : t < s.left)
    (hp : p = s.raised ∨ p = s.slid) : p.value t = e.value t := by
  rcases hp with rfl | rfl
  · rw [s.val_raised]; split_ifs <;> omega
  · rw [s.val_slid]; split_ifs <;> omega

/-- Raising a reducible plateau strictly decreases the lexicographic boundary measure. -/
public theorem rank_raised_lt : s.raised.rank < e.rank := by
  have hD := s.depth_pos
  have hL := s.room
  have hN := s.width_pos.trans_le s.right_le
  let t : Fin n := ⟨s.bottom, by omega⟩
  apply rank_lt_of_slot (t := t)
  · change slot s.raised s.bottom < slot e s.bottom
    apply Prod.Lex.toLex_lt_toLex.mpr
    rw [s.unchanged_before s.raised s.bottom (by omega) (.inl rfl), s.above_raised hD,
      s.above_raised ((e.value_le_index _).trans_lt hD), s.boundary, s.val_raised,
      s.plateau le_rfl s.width_pos]
    simp only [le_refl, s.width_pos, and_self, ↓reduceIte, lt_self_iff_false, true_and, false_or]
    have hf := s.val_flat le_rfl hD.le
    have hv := (value_le_iff (e := e) (t := e.value s.bottom)
      (lt_of_le_of_lt (e.value_le_index _) (by omega))).mp hf.symm.le
    omega
  · intro j hj
    have h : j.val < s.bottom := hj
    apply Prod.Lex.toLex_le_toLex.mpr
    rw [s.unchanged_before s.raised j (by omega) (.inl rfl), s.above_raised (h.trans hD),
      s.above_raised ((e.value_le_index _).trans_lt (h.trans hD))]
    exact .inr ⟨rfl, Nat.sub_le_sub_left (s.raised_ge _) _⟩

private theorem slid_clip_le {t : Fin n} (ht : t.val < s.bottom)
    (hb : s.bottom = max (e.value (s.left - 1)) (e.start (e.value s.v))) :
    e.above (e.value t) - s.slid.value (e.above t) ≤ e.above (e.value t) - e.value (e.above t) := by
  by_cases he : e.above t = s.left
  · rw [he, s.val_slid]
    simp only [↓reduceIte]
    have hL := s.room
    have hn := s.width_pos.trans_le s.right_le
    have hD := s.depth_pos
    have hp := (value_le_iff (e := e) (i := s.left - 1) t.isLt).mpr (show _ by omega)
    have hst : t.val < e.start (e.value s.v) := by omega
    have hv := (value_lt_iff (e := e) (v := e.value s.v) (i := t)
      ((e.value_le_index _).trans (by omega))).mpr hst
    have hflat := s.val_flat le_rfl hD.le
    have hcut := value_le_iff (e := e) (t := e.value t) (i := s.bottom)
      ((e.value_le_index _).trans_lt t.isLt)
    omega
  · apply Nat.sub_le_sub_left
    simp only [s.val_slid, he, ↓reduceIte]
    split
    · rename_i hi; rw [s.plateau hi.1 hi.2]; omega
    · rfl

/-- With maximal downward displacement, sliding a plateau strictly decreases the same
lexicographic boundary measure as raising it. -/
public theorem rank_slid_lt (hb : s.bottom = max (e.value (s.left - 1)) (e.start (e.value s.v))) :
    s.slid.rank < e.rank := by
  have hD := s.depth_pos
  have hL := s.room
  have hN := s.width_pos.trans_le s.right_le
  let t : Fin n := ⟨s.bottom, by omega⟩
  apply rank_lt_of_slot (t := t)
  · change slot s.slid s.bottom < slot e s.bottom
    apply Prod.Lex.toLex_lt_toLex.mpr
    apply Or.inl
    have hh : s.slid.value s.left = s.bottom := by simp [s.val_slid]
    have hs := (value_le_iff (e := s.slid) (t := s.bottom) (by omega)).mp hh.le
    have hn := s.slid.above_le s.bottom
    rw [s.boundary]
    omega
  · intro j hj
    have h : j.val < s.bottom := hj
    apply Prod.Lex.toLex_le_toLex.mpr
    rw [s.unchanged_before s.slid j (by omega) (.inr rfl), s.above_slid h,
      s.above_slid ((e.value_le_index _).trans_lt h)]
    exact .inr ⟨rfl, s.slid_clip_le h hb⟩

end Rectangle

variable {n : ℕ}

/-- A modular-law function into a rational vector space that vanishes on all parabolic cuts
vanishes everywhere, in every degree (including zero). -/
public theorem eq_zero_on_all_of_parabolic {A : Type*} [AddCommGroup A] [Module ℚ A]
    (F : Hessenberg n → A) (hF : SatisfiesModularLaw F) (hz : ∀ e, e.Parabolic → F e = 0)
    (e : Hessenberg n) : F e = 0 := by
  have hwf : WellFounded (fun x y : Hessenberg n => x.rank < y.rank) :=
    InvImage.wf rank wellFounded_lt
  induction e using hwf.induction with
  | h e ih =>
    by_cases hp : e.Parabolic
    · exact hz e hp
    obtain ⟨s, hs⟩ := exists_maximal_rectangle hp
    have hh := s.reduce F hF
    rw [ih _ s.rank_raised_lt, ih _ (s.rank_slid_lt hs), sub_self, smul_zero, sub_zero] at hh
    let d : ℚ := (s.v + 1 - s.bottom : ℕ)
    have hq : d • F e = 0 := (Nat.cast_smul_eq_nsmul ℚ _ _).trans hh
    have hpos := s.depth_pos
    have hne : d ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc
      F e = (d⁻¹ * d) • F e := by rw [inv_mul_cancel₀ hne, one_smul]
      _ = 0 := by rw [mul_smul, hq, smul_zero]

/-- Two rational vector-valued functions satisfying the two modular laws agree everywhere
once they agree on every parabolic cut.

Source: [A. Abreu and A. Nigro, *Chromatic symmetric functions from the modular law*
(Theorem 1.2, uniqueness assertion; $q=1$ version here)][abreuNigro2021modular]. -/
public theorem modular_unique {A : Type*} [AddCommGroup A] [Module ℚ A] {F H : Hessenberg n → A}
    (hF : SatisfiesModularLaw F) (hH : SatisfiesModularLaw H)
    (hp : ∀ e, e.Parabolic → F e = H e) : F = H := by
  let D (e : Hessenberg n) := F e - H e
  have hD : SatisfiesModularLaw D := by
    intro lo mid hi ht
    simp only [D, sub_add_sub_comm, hF _ _ _ ht, hH _ _ _ ht]
  funext e
  exact sub_eq_zero.mp (eq_zero_on_all_of_parabolic D hD (fun q h => sub_eq_zero.mpr (hp q h)) e)

end StanleyStembridge.Hessenberg
