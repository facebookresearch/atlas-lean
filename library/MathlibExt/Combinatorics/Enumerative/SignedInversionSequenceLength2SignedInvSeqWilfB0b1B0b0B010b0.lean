/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2

/-!
# Wilf-equivalence of two four-pattern sets of signed inversion sequences

This module proves Theorem 4 from Toufik Mansour and Amir Safadi, *Signed Inversion Sequences
Avoiding a Set of Length-2 Signed Patterns*, INTEGERS 26 (2026), Article A74: the two
four-pattern sets `B = {0̄1̄, 0̄0̄, 0̄1, 00̄}` and `C = {0̄1̄, 0̄0, 0̄1, 00̄}` are
Wilf-equivalent, that is, they have equally many avoiders at every length. The two barred-rise
patterns 0̄1̄ and 0̄1 force every barred entry to bound all later magnitudes. The pattern 00̄
and the equal-letter pattern 0̄0̄ (in `B`) or 0̄0 (in `C`) together fix the bar of each later
occurrence of the same magnitude: 00̄ makes it unbarred after an unbarred occurrence, and 0̄0̄
or 0̄0 makes it unbarred or barred, respectively, after a barred occurrence. Toggling the bar
at every
occurrence of a magnitude after its first barred occurrence exchanges the two equal-letter
patterns, giving a bijection between the avoiders of `B` and those of `C`.

Statements from Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of
Length-2 Signed Patterns*, INTEGERS 26 (2026), Article A74.

A signed inversion sequence of length `n` is `e₁ ⋯ eₙ` with `e_{i+1} ∈ {0, 0̄, 1, 1̄, …, i, ī}`;
here it is `e : Fin n → ℕ × Bool` with `(e i).1 ≤ i` (zero-based positions), the second
component recording a bar. A length-2 signed pattern is one of `00`, `01`, `10` with each letter
possibly barred (twelve patterns); `e` contains it when some `i < j` has `|e_i| |e_j|`
order-isomorphic to `|τ₁| |τ₂|` and `e_i`, `e_j` barred exactly when `τ₁`, `τ₂` are. `Ī_n(B)` is
the set of length-`n` signed inversion sequences avoiding every pattern of `B`, `B ∼ C`
(Wilf-equivalence) means `|Ī_n(B)| = |Ī_n(C)|` for all `n ≥ 0`, and
`F_B(x) = ∑_{n ≥ 0} |Ī_n(B)| xⁿ`. In the declarations, the paper's pattern `1̄0` is
`⟨.gt, true, false⟩`, `0̄1̄` is `⟨.lt, true, true⟩`, `00̄` is `⟨.eq, false, true⟩`, and so on.
-/

namespace MetaMathlibExt

namespace signedInvSeq_wilf_b0b1_b0b0_b01_0b0

private abbrev patterns (b : Bool) : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨.eq, true, b⟩, ⟨.lt, true, false⟩, ⟨.eq, false, true⟩}

/-- An earlier barred entry has the same magnitude as the entry at `i`. -/
private def Seen {n : ℕ} (e : Fin n → ℕ × Bool) (i : Fin n) : Prop :=
  ∃ j < i, (e j).2 = true ∧ (e j).1 = (e i).1

-- The two barred-rise patterns give the first conjunct, and the patterns 00̄ and
-- `⟨.eq, true, b⟩` give the second conjunct.
private theorem avoids_iff {n : ℕ} (e : Fin n → ℕ × Bool) (b : Bool) :
    (∀ p ∈ patterns b, ¬ SignedInvSeqContains e p) ↔ ∀ i j, i < j →
      ((e i).2 = true → (e j).1 ≤ (e i).1) ∧
      ((e i).1 = (e j).1 → (e j).2 = ((e i).2 && !b)) := by
  have pair (i j : Fin n) :
      ⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩ ∉ patterns b ↔
        ((e i).2 = true → (e j).1 ≤ (e i).1) ∧
        ((e i).1 = (e j).1 → (e j).2 = ((e i).2 && !b)) := by
    cases hi : (e i).2 <;> cases hj : (e j).2 <;> cases b <;>
      simp [patterns, SignedPattern2.mk.injEq, compare_lt_iff_lt]; omega
  constructor
  · intro h i j hij
    exact (pair i j).mp fun hm => h _ hm ⟨i, j, hij, rfl, rfl, rfl⟩
  · rintro h p hm ⟨i, j, hij, ho, hs, ht⟩
    apply (pair i j).mpr (h i j hij)
    simpa only [ho, hs, ht] using hm

/-- Toggle the bar at every occurrence of a magnitude after its first barred occurrence. -/
private noncomputable def toggle {n : ℕ} (e : Fin n → ℕ × Bool) (i : Fin n) : ℕ × Bool := by
  classical
  exact ((e i).1, if Seen e i then !(e i).2 else (e i).2)

private theorem seen_toggle {n : ℕ} (e : Fin n → ℕ × Bool) (i : Fin n) :
    Seen (toggle e) i ↔ Seen e i := by
  constructor
  · rintro ⟨j, hji, hj, heq⟩
    by_cases h : Seen e j
    · obtain ⟨k, hkj, hk, hval⟩ := h
      exact ⟨k, hkj.trans hji, hk, hval.trans heq⟩
    · exact ⟨j, hji, by simpa [toggle, h] using hj, heq⟩
  · intro h
    -- The first barred occurrence of this magnitude keeps its bar.
    obtain ⟨j, ⟨hji, hj, heq⟩, hmin⟩ := wellFounded_lt.has_min
      {j : Fin n | j < i ∧ (e j).2 = true ∧ (e j).1 = (e i).1} h
    have hfirst : ¬ Seen e j := by
      rintro ⟨k, hkj, hk, hval⟩
      exact hmin k ⟨hkj.trans hji, hk, hval.trans heq⟩ hkj
    exact ⟨j, hji, by simpa [toggle, hfirst] using hj, heq⟩

private theorem toggle_involutive {n : ℕ} : Function.Involutive (toggle (n := n)) := by
  classical
  intro e
  funext i
  refine Prod.ext (by rfl) ?_
  change (if Seen (toggle e) i then !(toggle e i).2 else (toggle e i).2) = _
  rw [seen_toggle]
  by_cases h : Seen e i <;> simp [toggle, h]

private theorem toggle_avoids {n : ℕ} (e : Fin n → ℕ × Bool) (b : Bool)
    (h : ∀ p ∈ patterns b, ¬ SignedInvSeqContains e p) :
    ∀ p ∈ patterns (!b), ¬ SignedInvSeqContains (toggle e) p := by
  rw [avoids_iff] at h ⊢
  intro i j hij
  constructor
  · intro hi
    by_cases hseen : Seen e i
    · obtain ⟨k, hki, hk, hval⟩ := hseen
      exact hval ▸ (h k j (hki.trans hij)).1 hk
    · exact (h i j hij).1 (by simpa [toggle, hseen] using hi)
  · intro heq
    change (e i).1 = (e j).1 at heq
    -- A bar has been seen by `j` exactly when it has been seen by `i` or sits at `i`.
    have hseen : Seen e j ↔ Seen e i ∨ (e i).2 = true := by
      constructor
      · rintro ⟨k, hkj, hk, hval⟩
        rcases lt_trichotomy k i with hki | rfl | hik
        · exact Or.inl ⟨k, hki, hk, hval.trans heq.symm⟩
        · exact Or.inr hk
        · have hsign := (h i k hik).2 (heq.trans hval.symm)
          exact Or.inr (Bool.and_eq_true_iff.mp (hsign.symm.trans hk)).1
      · rintro (⟨k, hki, hk, hval⟩ | hi)
        · exact ⟨k, hki.trans hij, hk, hval.trans heq⟩
        · exact ⟨i, hij, hi, heq⟩
    have earlier : Seen e i → (e i).2 = !b := by
      rintro ⟨k, hki, hk, hval⟩
      simpa [hk] using (h k i hki).2 hval
    have later := (h i j hij).2 heq
    simp only [toggle, hseen, later]
    by_cases hs : Seen e i <;> cases hi : (e i).2 <;> cases b <;> simp_all

end signedInvSeq_wilf_b0b1_b0b0_b01_0b0

open signedInvSeq_wilf_b0b1_b0b0_b01_0b0 in
/-- **Mansour–Safadi Theorem 4.** Write $\bar{I}_n(B)$ for the set of signed inversion
sequences of length $n$ that avoid every length-2 signed pattern in $B$, where a pattern is
one of $00$, $01$, $10$ with a bar over each barred letter. Then for every $n \ge 0$,
$|\bar{I}_n(\{\bar{0}\bar{1}, \bar{0}\bar{0}, \bar{0}1, 0\bar{0}\})| =
|\bar{I}_n(\{\bar{0}\bar{1}, \bar{0}0, \bar{0}1, 0\bar{0}\})|$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 4 (`integers-2026-A74-thm-4`). -/
public theorem signedInvSeq_wilf_b0b1_b0b0_b01_0b0 :
    signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, true, false⟩,
        ⟨.eq, false, true⟩} =
      signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, true, false⟩,
          ⟨.eq, false, true⟩}
    := by
  funext n
  apply Nat.card_congr
  exact {
    toFun := fun e => ⟨toggle e.val, e.property.1, toggle_avoids _ true e.property.2⟩
    invFun := fun e => ⟨toggle e.val, e.property.1, toggle_avoids _ false e.property.2⟩
    left_inv := fun e => Subtype.ext (toggle_involutive e.val)
    right_inv := fun e => Subtype.ext (toggle_involutive e.val) }

end MetaMathlibExt
