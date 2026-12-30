/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2

/-!
# Four Wilf-equivalent sets of four signed patterns

This module proves `signedInvSeq_wilf_b1b0_b0b1_b0b0_b00`: the four-pattern sets
`B₁ = {1̄0̄, 0̄1̄, 0̄0̄, 0̄0}`, `B₂ = {1̄0̄, 0̄1̄, 0̄0̄, 00̄}`,
`B₃ = {1̄0̄, 0̄1̄, 0̄0, 00̄}` and `B₄ = {1̄0, 0̄0, 01̄, 00̄}` satisfy
`B₁ ∼ B₂ ∼ B₃ ∼ B₄`.

The three bijections only move bars, never magnitudes. The middle set `B₃` is the hub:
toggling the bar at every occurrence of a magnitude after its first barred occurrence
exchanges `B₂` with `B₃`, toggling at every occurrence before its last barred occurrence
exchanges `B₁` with `B₃`, and barring every entry below a barred magnitude exchanges `B₃`
with `B₄`, with inverse keeping only the bars of maximal magnitude.

Statements from Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of
Length-2 Signed Patterns*, INTEGERS 26 (2026), Article A74.

A signed inversion sequence of length `n` is `e₁ ⋯ eₙ` with `e_{i+1} ∈ {0, 0̄, 1, 1̄, …, i, ī}`;
here it is `e : Fin n → ℕ × Bool` with `(e i).1 ≤ i` (zero-based positions), the second
component recording a bar. A length-2 signed pattern is one of `00`, `01`, `10` with each letter
possibly barred (twelve patterns); `e` contains it when some `i < j` has `|e_i| |e_j|`
order-isomorphic to `|τ₁| |τ₂|` and `e_i`, `e_j` barred exactly when `τ₁`, `τ₂` are. `Ī_n(B)` is
the set of length-`n` signed inversion sequences avoiding every pattern of `B`, `B ∼ C`
(Wilf-equivalence) means `|Ī_n(B)| = |Ī_n(C)|` for all `n ≥ 0`. In the declarations, the paper's
pattern `1̄0` is `⟨.gt, true, false⟩`, `0̄1̄` is `⟨.lt, true, true⟩`, `00̄` is
`⟨.eq, false, true⟩`, and so on.
-/

namespace MetaMathlibExt

namespace signedInvSeq_wilf_b1b0_b0b1_b0b0_b00

open signedInvSeq_wilf_b1b0_b0b1_b00_b01_1b0 (Seen toggle toggle_bar_of_eq card_eq_of_toggle)

-- Forward toggle family: `fwdPatterns true` is B₂, `fwdPatterns false` is B₃.
private abbrev fwdPatterns (b : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, b⟩, ⟨.eq, false, true⟩}

private theorem fwd_pair (b : Bool) (x y : ℕ × Bool) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉ fwdPatterns b ↔
      (x.2 = true → y.2 = true → x.1 = y.1) ∧
      (x.1 = y.1 → y.2 = (x.2 && !b)) := by
  cases b <;> cases hx : x.2 <;> cases hy : y.2 <;>
    simp [fwdPatterns, SignedPattern2.mk.injEq, compare_gt_iff_gt,
      compare_lt_iff_lt] <;>
    omega

private theorem fwd_avoids_iff {n : ℕ} (b : Bool) (e : Fin n → ℕ × Bool) :
    (∀ p ∈ fwdPatterns b, ¬ SignedInvSeqContains e p) ↔ ∀ i j, i < j →
      (((e i).2 = true → (e j).2 = true → (e i).1 = (e j).1) ∧
      ((e i).1 = (e j).1 → (e j).2 = ((e i).2 && !b))) := by
  simp only [signedInvSeqAvoids_iff_pairs, fwd_pair]

private theorem fwd_mag_eq_of_bars {n : ℕ} {e : Fin n → ℕ × Bool} {b : Bool}
    (h : ∀ p ∈ fwdPatterns b, ¬ SignedInvSeqContains e p) (i j : Fin n)
    (hi : (e i).2 = true) (hj : (e j).2 = true) : (e i).1 = (e j).1 := by
  rw [fwd_avoids_iff] at h
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (h i j hlt).1 hi hj
  · rfl
  · exact ((h j i hgt).1 hj hi).symm

private theorem toggle_avoids {n : ℕ} (e : Fin n → ℕ × Bool) (b : Bool)
    (h : ∀ p ∈ fwdPatterns b, ¬ SignedInvSeqContains e p) :
    ∀ p ∈ fwdPatterns (!b), ¬ SignedInvSeqContains (toggle e) p := by
  have shared := fwd_mag_eq_of_bars h
  rw [fwd_avoids_iff] at h ⊢
  -- Every bar of `toggle e` traces to a bar of `e` of the same magnitude.
  have trace : ∀ k, (toggle e k).2 = true →
      ∃ m, (e m).2 = true ∧ (e m).1 = (e k).1 := by
    intro k hk
    by_cases hseen : Seen e k
    · obtain ⟨m, _, hm, hval⟩ := hseen
      exact ⟨m, hm, hval⟩
    · exact ⟨k, by simpa [toggle, hseen] using hk, rfl⟩
  intro i j hij
  constructor
  · intro hi hj
    obtain ⟨m₁, hm₁, hv₁⟩ := trace i hi
    obtain ⟨m₂, hm₂, hv₂⟩ := trace j hj
    exact hv₁.symm.trans ((shared m₁ m₂ hm₁ hm₂).trans hv₂)
  · exact toggle_bar_of_eq e b (fun i j hlt => (h i j hlt).2) hij

private theorem count_fwd :
    signedInvAvoidCount (fwdPatterns true) = signedInvAvoidCount (fwdPatterns false) := by
  exact (card_eq_of_toggle fwdPatterns toggle_avoids).symm

-- Backward toggle family: `bwdPatterns true` is B₁, `bwdPatterns false` is B₃.
private abbrev bwdPatterns (b : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩, ⟨.eq, b, true⟩}

private theorem bwd_pair (b : Bool) (x y : ℕ × Bool) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉ bwdPatterns b ↔
      ⟨compare y.1 x.1, y.2, x.2⟩ ∉ fwdPatterns b := by
  rw [Std.OrientedOrd.eq_swap]
  cases compare y.1 x.1 <;> cases x.2 <;> cases y.2 <;> cases b <;> decide

-- Reverse only the word for pattern avoidance, not the position-dependent inversion bounds.
private theorem bwd_avoids_iff {n : ℕ} (b : Bool) (e : Fin n → ℕ × Bool) :
    (∀ p ∈ bwdPatterns b, ¬ SignedInvSeqContains e p) ↔
      ∀ p ∈ fwdPatterns b, ¬ SignedInvSeqContains (e ∘ Fin.rev) p := by
  rw [signedInvSeqAvoids_iff_pairs, signedInvSeqAvoids_iff_pairs, Fin.rev_surjective.forall₂]
  simp only [Fin.rev_lt_rev, bwd_pair, Function.comp_apply]
  exact forall_comm

-- A later barred entry has the same magnitude as the entry at `i`.
private def SeenAfter {n : ℕ} (e : Fin n → ℕ × Bool) (i : Fin n) : Prop :=
  ∃ j, i < j ∧ (e j).2 = true ∧ (e j).1 = (e i).1

-- Toggle the bar at every occurrence of a magnitude before its last barred occurrence.
private noncomputable def toggleAfter {n : ℕ} (e : Fin n → ℕ × Bool)
    (i : Fin n) : ℕ × Bool := by
  classical
  exact ((e i).1, if SeenAfter e i then !(e i).2 else (e i).2)

private theorem seen_toggleAfter {n : ℕ} (e : Fin n → ℕ × Bool) (i : Fin n) :
    SeenAfter (toggleAfter e) i ↔ SeenAfter e i := by
  constructor
  · rintro ⟨j, hij, hj, heq⟩
    by_cases h : SeenAfter e j
    · obtain ⟨k, hjk, hk, hval⟩ := h
      exact ⟨k, hij.trans hjk, hk, hval.trans heq⟩
    · exact ⟨j, hij, by simpa [toggleAfter, h] using hj, heq⟩
  · intro h
    -- The last barred occurrence of this magnitude keeps its bar.
    obtain ⟨j₀, hij₀, heq₀, hj₀⟩ := h
    let bars := Finset.univ.filter
      fun j : Fin n => i < j ∧ (e j).1 = (e i).1 ∧ (e j).2 = true
    have hm : j₀ ∈ bars := by simp [bars, hij₀, heq₀, hj₀]
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image bars id ⟨j₀, hm⟩
    obtain ⟨hij, heq, hjb⟩ := (Finset.mem_filter.mp hj).2
    have hlast : ¬ SeenAfter e j := by
      rintro ⟨k, hjk, hk, hval⟩
      exact not_lt_of_ge (hmax k (by simp [bars, hij.trans hjk, hval.trans heq, hk])) hjk
    exact ⟨j, hij, by simpa [toggleAfter, hlast] using hjb, heq⟩

private theorem toggleAfter_involutive {n : ℕ} :
    Function.Involutive (toggleAfter (n := n)) := by
  classical
  intro e
  funext i
  refine Prod.ext (by rfl) ?_
  change (if SeenAfter (toggleAfter e) i then !(toggleAfter e i).2
    else (toggleAfter e i).2) = _
  rw [seen_toggleAfter]
  by_cases h : SeenAfter e i <;> simp [toggleAfter, h]

private theorem toggleAfter_rev {n : ℕ} (e : Fin n → ℕ × Bool) :
    toggleAfter e ∘ Fin.rev = toggle (e ∘ Fin.rev) := by
  classical
  funext i
  have hseen : SeenAfter e i.rev ↔ Seen (e ∘ Fin.rev) i := by
    rw [SeenAfter, Seen, Fin.rev_surjective.exists]
    simp only [Fin.rev_lt_rev, Function.comp_apply]
  simp only [Function.comp_apply, toggleAfter, toggle, hseen]

private theorem toggleAfter_avoids {n : ℕ} (e : Fin n → ℕ × Bool) (b : Bool)
    (h : ∀ p ∈ bwdPatterns b, ¬ SignedInvSeqContains e p) :
    ∀ p ∈ bwdPatterns (!b), ¬ SignedInvSeqContains (toggleAfter e) p := by
  rw [bwd_avoids_iff] at h ⊢
  rw [toggleAfter_rev]
  exact toggle_avoids _ b h

private theorem count_bwd :
    signedInvAvoidCount (bwdPatterns true) = signedInvAvoidCount (bwdPatterns false) := by
  funext n
  apply Nat.card_congr
  exact {
    toFun := fun e => ⟨toggleAfter e.val, e.property.1, toggleAfter_avoids _ true e.property.2⟩
    invFun := fun e => ⟨toggleAfter e.val, e.property.1, toggleAfter_avoids _ false e.property.2⟩
    left_inv := fun e => Subtype.ext (toggleAfter_involutive e.val)
    right_inv := fun e => Subtype.ext (toggleAfter_involutive e.val) }

-- The fourth set B₄.
private abbrev b4Patterns : Finset SignedPattern2 :=
  {⟨.gt, true, false⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩, ⟨.eq, false, true⟩}

private theorem b4_pair (x y : ℕ × Bool) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉ b4Patterns ↔
      (x.1 = y.1 → x.2 = y.2) ∧
      (x.2 = true → y.2 = false → x.1 ≤ y.1) ∧
      (x.2 = false → y.2 = true → y.1 ≤ x.1) := by
  cases hx : x.2 <;> cases hy : y.2 <;>
    simp [b4Patterns, SignedPattern2.mk.injEq, compare_gt_iff_gt,
      compare_lt_iff_lt] <;>
    omega

private theorem b4_avoids_iff {n : ℕ} (e : Fin n → ℕ × Bool) :
    (∀ p ∈ b4Patterns, ¬ SignedInvSeqContains e p) ↔ ∀ i j, i < j →
      (((e i).1 = (e j).1 → (e i).2 = (e j).2) ∧
      ((e i).2 = true → (e j).2 = false → (e i).1 ≤ (e j).1) ∧
      ((e i).2 = false → (e j).2 = true → (e j).1 ≤ (e i).1)) := by
  simp only [signedInvSeqAvoids_iff_pairs, b4_pair]

-- Bar every entry whose magnitude is at most some barred magnitude.
private noncomputable def downClose {n : ℕ} (e : Fin n → ℕ × Bool) (i : Fin n) : ℕ × Bool := by
  classical
  exact ((e i).1, decide (∃ k, (e k).2 = true ∧ (e i).1 ≤ (e k).1))

-- Keep the bar only at entries of maximal barred magnitude.
private noncomputable def keepTop {n : ℕ} (e : Fin n → ℕ × Bool) (i : Fin n) : ℕ × Bool := by
  classical
  exact ((e i).1, decide ((e i).2 = true ∧ ∀ k, (e k).2 = true → (e k).1 ≤ (e i).1))

private theorem downClose_bar {n : ℕ} (e : Fin n → ℕ × Bool) (i : Fin n) :
    (downClose e i).2 = true ↔ ∃ k, (e k).2 = true ∧ (e i).1 ≤ (e k).1 := by
  simp [downClose]

private theorem keepTop_bar {n : ℕ} (e : Fin n → ℕ × Bool) (i : Fin n) :
    (keepTop e i).2 = true ↔
      (e i).2 = true ∧ ∀ k, (e k).2 = true → (e k).1 ≤ (e i).1 := by
  simp [keepTop]

private theorem downClose_bar_le {n : ℕ} (e : Fin n → ℕ × Bool) {i j : Fin n}
    (hi : (downClose e i).2 = true) (hj : (downClose e j).2 = false) :
    (e i).1 ≤ (e j).1 := by
  obtain ⟨k, hk, hle⟩ := (downClose_bar e i).mp hi
  refine le_of_not_gt fun hlt => Bool.eq_false_iff.mp hj ?_
  exact (downClose_bar e j).mpr ⟨k, hk, hlt.le.trans hle⟩

-- Every word closes down to a B₄-avoider, whether or not it avoids B₃.
private theorem downClose_avoids {n : ℕ} (e : Fin n → ℕ × Bool) :
    ∀ p ∈ b4Patterns, ¬ SignedInvSeqContains (downClose e) p := by
  rw [b4_avoids_iff]
  intro i j hij
  refine ⟨?_, downClose_bar_le e, fun hi hj => downClose_bar_le e hj hi⟩
  intro heq
  have heq' : (e i).1 = (e j).1 := heq
  simp [downClose, heq']

private theorem keepTop_avoids {n : ℕ} (e : Fin n → ℕ × Bool)
    (h : ∀ p ∈ b4Patterns, ¬ SignedInvSeqContains e p) :
    ∀ p ∈ fwdPatterns false, ¬ SignedInvSeqContains (keepTop e) p := by
  rw [b4_avoids_iff] at h
  rw [fwd_avoids_iff]
  intro i j hij
  constructor
  · intro hi hj
    obtain ⟨hib, himax⟩ := (keepTop_bar e i).mp hi
    obtain ⟨hjb, hjmax⟩ := (keepTop_bar e j).mp hj
    change (e i).1 = (e j).1
    exact le_antisymm (hjmax i hib) (himax j hjb)
  · intro heq
    have heq' : (e i).1 = (e j).1 := heq
    have h2 := (h i j hij).1 heq'
    simp [keepTop, heq', h2]

private theorem bar_eq_of_mag_eq {n : ℕ} (e : Fin n → ℕ × Bool)
    (h : ∀ i j, i < j → (e i).1 = (e j).1 → (e i).2 = (e j).2)
    (i j : Fin n) (heq : (e i).1 = (e j).1) : (e i).2 = (e j).2 := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact h i j hlt heq
  · rfl
  · exact (h j i hgt heq.symm).symm

private theorem keepTop_downClose {n : ℕ} (e : Fin n → ℕ × Bool)
    (h : ∀ p ∈ fwdPatterns false, ¬ SignedInvSeqContains e p) :
    keepTop (downClose e) = e := by
  have shared := fwd_mag_eq_of_bars h
  rw [fwd_avoids_iff] at h
  have emono := bar_eq_of_mag_eq e fun a b hab heq => by
    simpa using ((h a b hab).2 heq).symm
  funext i
  refine Prod.ext rfl (Bool.eq_iff_iff.mpr ⟨?_, ?_⟩)
  · intro hi
    obtain ⟨hib, himax⟩ := (keepTop_bar (downClose e) i).mp hi
    obtain ⟨m, hm, hle⟩ := (downClose_bar e i).mp hib
    have hfm : (downClose e m).2 = true := (downClose_bar e m).mpr ⟨m, hm, le_rfl⟩
    have hge := himax m hfm
    change (e m).1 ≤ (e i).1 at hge
    have hmeq : (e m).1 = (e i).1 := le_antisymm hge hle
    have hr := emono m i hmeq
    simpa [hm] using hr
  · intro hi
    refine (keepTop_bar _ _).mpr ⟨?_, ?_⟩
    · exact (downClose_bar e i).mpr ⟨i, hi, le_rfl⟩
    · intro k hk
      obtain ⟨m, hm, hle⟩ := (downClose_bar e k).mp hk
      have hmeq : (e m).1 = (e i).1 := shared m i hm hi
      change (e k).1 ≤ (e i).1
      omega

private theorem downClose_keepTop {n : ℕ} (e : Fin n → ℕ × Bool)
    (h : ∀ p ∈ b4Patterns, ¬ SignedInvSeqContains e p) :
    downClose (keepTop e) = e := by
  rw [b4_avoids_iff] at h
  have emono := bar_eq_of_mag_eq e fun a b hab => (h a b hab).1
  -- Every barred magnitude is at most every unbarred magnitude.
  have hle : ∀ a b, (e a).2 = true → (e b).2 = false → (e a).1 ≤ (e b).1 := by
    intro a b ha hb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact (h a b hlt).2.1 ha hb
    · simp [ha] at hb
    · exact (h b a hgt).2.2 hb ha
  funext i
  refine Prod.ext rfl (Bool.eq_iff_iff.mpr ⟨?_, ?_⟩)
  · intro hi
    obtain ⟨m, hm, hle'⟩ := (downClose_bar (keepTop e) i).mp hi
    obtain ⟨hmb, -⟩ := (keepTop_bar e m).mp hm
    have hle'' : (e i).1 ≤ (e m).1 := hle'
    cases hbi : (e i).2
    · have hge : (e m).1 ≤ (e i).1 := hle m i hmb hbi
      have hmeq : (e m).1 = (e i).1 := le_antisymm hge hle''
      have hcon : (e i).2 = true := (emono m i hmeq).symm.trans hmb
      rw [hcon] at hbi
      exact (Bool.false_ne_true hbi.symm).elim
    · rfl
  · intro hi
    -- Bar `i` again via a barred position of maximal magnitude.
    let bars := Finset.univ.filter fun j : Fin n => (e j).2 = true
    have hm : i ∈ bars := by simp [bars, hi]
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image bars (fun j => (e j).1) ⟨i, hm⟩
    have hmb : (e m).2 = true := (Finset.mem_filter.mp hm).2
    have htop : (keepTop e m).2 = true :=
      (keepTop_bar e m).mpr ⟨hmb, fun k hk => hmax k (by simp [bars, hk])⟩
    have hleim : (keepTop e i).1 ≤ (keepTop e m).1 := hmax i (by simp [bars, hi])
    exact (downClose_bar (keepTop e) i).mpr ⟨m, htop, hleim⟩

private theorem count_fg :
    signedInvAvoidCount (fwdPatterns false) = signedInvAvoidCount b4Patterns := by
  funext n
  apply Nat.card_congr
  exact {
    toFun := fun e => ⟨downClose e.val, e.property.1, downClose_avoids _⟩
    invFun := fun e => ⟨keepTop e.val, e.property.1, keepTop_avoids _ e.property.2⟩
    left_inv := fun e => Subtype.ext (keepTop_downClose _ e.property.2)
    right_inv := fun e => Subtype.ext (downClose_keepTop _ e.property.2) }

end signedInvSeq_wilf_b1b0_b0b1_b0b0_b00

open signedInvSeq_wilf_b1b0_b0b1_b0b0_b00 in
/-- **Mansour–Safadi Theorem 7: four Wilf-equivalent four-pattern sets.** Length-2 signed
patterns are written as in the paper, a bar marking a barred letter, and $B \sim C$ means that
for every $n \ge 0$ the number $|\bar I_n(B)|$ of signed inversion sequences of length $n$
avoiding every pattern of $B$ equals $|\bar I_n(C)|$. Then
$\{\bar1\bar0, \bar0\bar1, \bar0\bar0, \bar00\} \sim \{\bar1\bar0, \bar0\bar1, \bar0\bar0, 0\bar0\}
\sim \{\bar1\bar0, \bar0\bar1, \bar00, 0\bar0\} \sim \{\bar10, \bar00, 0\bar1, 0\bar0\}$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 7 (`integers-2026-A74-thm-7`). -/
public theorem signedInvSeq_wilf_b1b0_b0b1_b0b0_b00 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
        ⟨.eq, true, false⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
          ⟨.eq, false, true⟩} ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
        ⟨.eq, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
          ⟨.eq, false, true⟩} ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
        ⟨.eq, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩,
          ⟨.eq, false, true⟩} := by
  have hfwd : fwdPatterns true = {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
      ⟨.eq, false, true⟩} := by decide
  have hfwd' : fwdPatterns false = {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
      ⟨.eq, false, true⟩} := by decide
  have hbwd : bwdPatterns true = {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
      ⟨.eq, true, false⟩} := by decide
  have hmid : bwdPatterns false = fwdPatterns false := by decide
  have hb4 : b4Patterns = {⟨.gt, true, false⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩,
      ⟨.eq, false, true⟩} := rfl
  have h23 : signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
        ⟨.eq, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
        ⟨.eq, false, true⟩} := by
    rw [← hfwd, ← hfwd']
    exact count_fwd
  have h13 : signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
        ⟨.eq, true, false⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
        ⟨.eq, false, true⟩} := by
    rw [← hbwd, ← hfwd', ← hmid]
    exact count_bwd
  have h34 : signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
        ⟨.eq, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩,
          ⟨.eq, false, true⟩} := by
    rw [← hfwd', ← hb4]
    exact count_fg
  exact ⟨h13.trans h23.symm, h23, h34⟩

end MetaMathlibExt
