/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellExchange

/-!
# Admissible reservations in a virtual stock

When there is room and both stocks are valid, an empty or whole draw is admissible, as is any
draw from stock that already fits in the cells. The other rules use a separate whole block or two
activations whose new tips can be exchanged.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

def Ready (c e : ℕ) (K : Stock) (l : Bool) (b : ℕ) : Prop :=
  0 < e ∧ Valid c e K ∧ Valid c (e - 1) (activate K l b)

def JointGap (c e : ℕ) (K : Stock) (l : Bool) (j a : ℕ) : Prop :=
  Gap c (e - 2) (activate (activate K l a) l j) l
    (drawStart K l j) (drawStart (activate K l a) l j)

inductive Admit (c : ℕ) : ℕ → Stock → Bool → ℕ → Prop
  | plain {e K l b} (hr : Ready c e K l b) (h : Auxiliary K l b ∨ K.card ≤ c) :
      Admit c e K l b
  | outside {e K l b m d} (hr : Ready c e K l b) (hw : Whole K m d)
      (hp : drawStart K m d < d) (hs : Separate K l b m d)
      (h : Admit c (e - 1) (activate K m d) l b) : Admit c e K l b
  | direct {e K l b r} (hr : Ready c e K l b) (hb : b < r) (hw : Whole K l r)
      (hp : drawStart K l b < b) (hs : drawStart K l b = drawStart K l r)
      (h₁ : Admit c (e - 1) (activate K l b) l r)
      (h₂ : Admit c (e - 1) (activate K l r) l b)
      (hg : JointGap c e K l b r) : Admit c e K l b
  | pivot {e K l j b} (hr : Ready c e K l b) (hj : j < b)
      (hp : drawStart K l j < j) (hs : drawStart K l j = drawStart K l b)
      (h₁ : Admit c (e - 1) (activate K l j) l b)
      (h₂ : Admit c (e - 1) (activate K l b) l j)
      (hg : JointGap c e K l j b) : Admit c e K l b

variable {c e f b d j r : ℕ} {K : Stock} {l m : Bool}

theorem Admit.ready (h : Admit c e K l b) : Ready c e K l b := by
  cases h <;> assumption

private theorem Ready.mono (h : Ready c e K l b) (hef : e ≤ f) : Ready c f K l b :=
  ⟨h.1.trans_le hef, valid_mono h.2.1 hef, valid_mono h.2.2 (Nat.sub_le_sub_right hef 1)⟩

theorem Admit.mono (h : Admit c e K l b) (hef : e ≤ f) : Admit c f K l b := by
  induction h generalizing f with
  | plain hr h => exact .plain (hr.mono hef) h
  | outside hr hw hp hs _ ih =>
    exact .outside (hr.mono hef) hw hp hs (ih (Nat.sub_le_sub_right hef 1))
  | direct hr hb hw hp hs _ _ hg ih jh =>
    exact .direct (hr.mono hef) hb hw hp hs (ih (Nat.sub_le_sub_right hef 1))
      (jh (Nat.sub_le_sub_right hef 1)) (Gap.mono hg (Nat.sub_le_sub_right hef 2))
  | pivot hr hj hp hs _ _ hg ih jh =>
    exact .pivot (hr.mono hef) hj hp hs (ih (Nat.sub_le_sub_right hef 1))
      (jh (Nat.sub_le_sub_right hef 1)) (Gap.mono hg (Nat.sub_le_sub_right hef 2))

private theorem Ready.trim (h : Ready c e K l b) {x : ℕ} (ht : Trim K m x r) (hk : Thin K)
    (hx : l ≠ m ∨ b ≤ x ∨ r ≤ drawStart K l b) : Ready c e (K - band m x r) l b := by
  obtain ⟨ht', he⟩ := ht.outside hx
  refine ⟨h.1, ht.valid hk h.2.1, ?_⟩
  rw [he]
  exact ht'.valid (hk.mono (activate_le ..)) h.2.2

private theorem below_child {x y : ℕ} {n : Bool}
    (hx : l ≠ m ∨ b ≤ x ∨ r ≤ drawStart K l b) (hy : y ≤ r) :
    l ≠ m ∨ b ≤ x ∨ y ≤ drawStart (activate K n d) l b := by
  rcases hx with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (hy.trans (h.trans (draw_anti (activate_le ..)))))

private theorem joint_transfer {x : ℕ} {H : Stock} (h : JointGap c e K l j b) (hk : Thin K)
    (hx : l ≠ m ∨ j ≤ x ∨ r ≤ drawStart K l j) (hj : drawStart H l j = drawStart K l j)
    (he : activate H l d = activate K l b ∨ ∃ y, y ≤ r ∧ Trim (activate K l b) m x y ∧
      activate H l d = activate K l b - band m x y) : JointGap c e H l j d := by
  unfold JointGap at h ⊢
  rw [hj]
  rcases he with he | ⟨y, hy, ht, he⟩
  · rwa [he]
  have hj' := below_child (d := b) (n := l) hx hy
  obtain ⟨ht', he'⟩ := ht.outside hj'
  rw [he, he', draw_outside hj']
  exact h.trim ht' ((hk.mono (activate_le ..)).mono (activate_le ..))

-- The second child of a direct edge is a whole draw, so validity of the other order suffices.
private theorem admit_whole_child (hr : Ready c e K l b) (hw : Whole K l d)
    (ha : Admit c (e - 1) (activate K l d) l b) : Admit c (e - 1) (activate K l b) l d := by
  obtain ⟨hp, -, hv⟩ := ha.ready
  rw [activate_comm] at hv
  exact .plain ⟨hp, hr.2.2, hv⟩ (.inl (.inl fun h => hw (Multiset.mem_of_le (activate_le ..) h)))

theorem Admit.trim (h : Admit c e K l b) {x : ℕ} (ht : Trim K m x r) (hk : Thin K)
    (hx : l ≠ m ∨ b ≤ x ∨ r ≤ drawStart K l b) : Admit c e (K - band m x r) l b := by
  induction h generalizing r with
  | @plain e K l b hr h =>
    apply Admit.plain (hr.trim ht hk hx)
    rcases h with (hw | hed) | hc
    · exact .inl (.inl fun h => hw (Multiset.mem_of_le (Multiset.sub_le_self ..) h))
    · exact .inl (.inr ((draw_outside hx).trans hed))
    · exact .inr ((Multiset.card_le_card (Multiset.sub_le_self ..)).trans hc)
  | @outside e K l b n d hr hw hp hs ha ih =>
    obtain ⟨y, hy, hwhole, hstart, hres⟩ := ht.follow_whole hw
    have hc : Admit c (e - 1) (activate (K - band m x r) n y) l b := by
      rcases hres with he | ⟨z, hz, htz, he⟩
      · rwa [he]
      · rw [he]
        exact ih htz (hk.mono (activate_le ..)) (below_child hx hz)
    rcases (drawStart_le (K - band m x r) n y).eq_or_lt with he | he
    · rw [activate_empty he] at hc
      exact hc.mono (Nat.sub_le ..)
    refine .outside (hr.trim ht hk hx) hwhole he ?_ hc
    unfold Separate at hs ⊢
    rw [hstart, draw_outside hx]
    exact hs.imp_right fun h => h.imp_right (hy.trans ·)
  | @direct e K l b a hr hb hw hp hs _ ha hg _ ih =>
    obtain ⟨y, -, hwhole, hstart, hres⟩ := ht.follow_whole hw
    have hr' := hr.trim ht hk hx
    have hc : Admit c (e - 1) (activate (K - band m x r) l y) l b := by
      rcases hres with he | ⟨z, hz, htz, he⟩
      · rwa [he]
      · rw [he]
        exact ih htz (hk.mono (activate_le ..)) (below_child hx hz)
    have hs' := (draw_outside hx).trans (hs.trans hstart.symm)
    have hby : b ≤ y := by
      by_contra! hn
      exact hwhole (draw_mem (hs'.le.trans (drawStart_le ..)) hn)
    rcases hby.eq_or_lt with rfl | hlt
    · exact .plain hr' (.inl (.inl hwhole))
    exact .direct hr' hlt hwhole (by rwa [draw_outside hx]) hs'
      (admit_whole_child hr' hwhole hc) hc (joint_transfer hg hk hx (draw_outside hx) hres)
  | @pivot e K l j b hr hj hp hs _ _ hg ih jh =>
    have hx' : l ≠ m ∨ j ≤ x ∨ r ≤ drawStart K l j := by
      rw [hs]
      exact hx.imp_right fun h => h.imp_left (hj.le.trans ·)
    obtain ⟨htj, ej⟩ := ht.outside hx'
    obtain ⟨htb, eb⟩ := ht.outside hx
    refine .pivot (hr.trim ht hk hx) hj (by rwa [draw_outside hx'])
      (by rwa [draw_outside hx', draw_outside hx]) ?_ ?_ ?_
    · rw [ej]
      exact ih htj (hk.mono (activate_le ..)) (below_child hx le_rfl)
    · rw [eb]
      exact jh htb (hk.mono (activate_le ..)) (below_child hx' le_rfl)
    · exact joint_transfer hg hk hx' (draw_outside hx') (.inr ⟨r, le_rfl, htb, eb⟩)

theorem raise_pair (hk : Thin K) (hp : drawStart K l j < j) (hj : j < b)
    (hs : drawStart K l j = drawStart K l b)
    (h₂ : Admit c (e - 1) (activate K l b) l j) (hg : JointGap c e K l j b) :
    ∃ r, b ≤ r ∧ Whole K l r ∧ drawStart K l r = drawStart K l b ∧
      Admit c (e - 1) (activate K l r) l j ∧ JointGap c e K l j r := by
  have hb : drawStart K l b < b := hs.ge.trans_lt (hp.trans hj)
  obtain ⟨r, hr, hw, he, ht⟩ := extend_draw hk hb
  refine ⟨r, hr, hw, he, ?_⟩
  rcases ht with rfl | ⟨ht, hact⟩
  · exact ⟨h₂, hg⟩
  have hx : l ≠ l ∨ j ≤ b ∨ r ≤ drawStart K l j := .inr (.inl hj.le)
  refine ⟨?_, joint_transfer hg hk hx rfl (.inr ⟨r, le_rfl, ht, hact⟩)⟩
  rw [hact]
  exact h₂.trim ht (hk.mono (activate_le ..)) (.inr (.inl hj.le))

private theorem admit_raise (hk : Thin K) (h : Valid c e K) (hp : drawStart K l j < j) (hj : j < b)
    (hs : drawStart K l j = drawStart K l b)
    (h₁ : Admit c (e - 1) (activate K l j) l b)
    (h₂ : Admit c (e - 1) (activate K l b) l j) (hg : JointGap c e K l j b) :
    Admit c e K l j := by
  obtain ⟨r, hr, hw, he, h₂', hg'⟩ := raise_pair hk hp hj hs h₂ hg
  have hv : Ready c e K l j := ⟨by have := h₁.ready.1; omega, h, h₁.ready.2.1⟩
  exact .direct hv (hj.trans_le hr) hw hp (hs.trans he.symm)
    (admit_whole_child hv hw h₂') h₂' hg'

private theorem admit_separate (hk : Thin K) (hr : Ready c e K l b)
    (hs : Separate K l b m d) (h : Admit c (e - 1) (activate K m d) l b) : Admit c e K l b := by
  rcases (drawStart_le K m d).eq_or_lt with hd | hd
  · rw [activate_empty hd] at h
    exact h.mono (Nat.sub_le ..)
  obtain ⟨r, hr', hw, he, ht⟩ := extend_draw hk hd
  have hsep : Separate K l b m r := by
    unfold Separate at hs ⊢
    rw [he]
    rcases hs with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    by_cases hl : l = m
    · subst m
      right; right
      by_contra! hn
      have hp : 0 < drawStart K l b := by omega
      exact drawStart_not_mem hp (draw_mem (b := r) (by omega) (by omega))
    · exact .inl hl
  refine .outside hr hw (he.le.trans_lt (hd.trans_le hr')) hsep ?_
  rcases ht with rfl | ⟨ht, hact⟩
  · exact h
  rw [hact]
  apply h.trim ht (hk.mono (activate_le ..))
  unfold Separate at hsep
  rw [he] at hsep
  exact hsep.imp_right fun h' => h'.imp (fun h₁ => h₁.trans hd.le)
    (fun h₂ => h₂.trans (draw_anti (activate_le ..)))

private theorem admit_first (hk : Thin K) (h : Valid c e K) (he : 2 ≤ e)
    (hne : (l, b) ≠ (m, d)) (h₁ : Admit c (e - 1) (activate K l b) m d)
    (h₂ : Admit c (e - 1) (activate K m d) l b)
    (hg : l = m → drawStart K l b = drawStart K m d → JointGap c e K l (min b d) (max b d)) :
    Admit c e K l b := by
  have hr : Ready c e K l b := ⟨by omega, h, h₁.ready.2.1⟩
  by_cases hs : Separate K l b m d
  · exact admit_separate hk hr hs h₂
  unfold Separate at hs
  push Not at hs
  obtain ⟨rfl, hd, hb⟩ := hs
  rcases lt_trichotomy b d with hlt | hbd | hlt
  · have eq := draw_agree hd.le hlt.le
    have link := hg rfl eq
    rw [min_eq_left hlt.le, max_eq_right hlt.le] at link
    exact admit_raise hk h (eq.le.trans_lt hd) hlt eq h₁ h₂ link
  · exact absurd (by rw [hbd]) hne
  · have eq := draw_agree hb.le hlt.le
    have link := hg rfl eq.symm
    rw [min_eq_right hlt.le, max_eq_left hlt.le] at link
    exact .pivot hr hlt (eq.le.trans_lt hb) eq h₂ h₁ link

theorem admit_diamond (hk : Thin K) (h : Valid c e K) (he : 2 ≤ e)
    (hne : (l, b) ≠ (m, d)) (h₁ : Admit c (e - 1) (activate K l b) m d)
    (h₂ : Admit c (e - 1) (activate K m d) l b)
    (hg : l = m → drawStart K l b = drawStart K m d → JointGap c e K l (min b d) (max b d)) :
    Admit c e K l b ∧ Admit c e K m d := by
  refine ⟨admit_first hk h he hne h₁ h₂ hg, admit_first hk h he (Ne.symm hne) h₂ h₁ ?_⟩
  rintro rfl hs
  rw [min_comm d b, max_comm d b]
  exact hg rfl hs.symm

def Activation (i : FreeCellInstance) (P Q : Profile) : Prop :=
  P.Good i ∧ Q.Good i ∧ ∃ l b, Admit (gc i) (P.spare i) P.stock l b ∧ Q = P.activate l b

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
