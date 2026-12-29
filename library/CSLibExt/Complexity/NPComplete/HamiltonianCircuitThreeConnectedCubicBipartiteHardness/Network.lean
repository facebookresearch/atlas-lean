/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Cuts

/-!
# Connectivity of the scaffold after two losses

Each pair of opposite selector cores shares two cross links, one at each of two
consecutive positions. Hence at most one pair can lose both links. A core containing
two damaged sites instead has all its cross links available at surviving contacts.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

namespace Selector

variable {k : ℕ} {lost P : Site → Prop}

private def Keeps (k : ℕ) (lost P : Site → Prop) :=
  ∀ ⦃x y⦄, belongs k x → belongs k y → scaffold k x y → ¬ lost x → ¬ lost y → (P x ↔ P y)

private def Good (k : ℕ) (lost : Site → Prop) (s : Bool) (i : ℕ) :=
  ∀ p q, 1 ≤ p → p < width k → 1 ≤ q → q < width k → lost (s, i, p) → lost (s, i, q) → p = q

private def shade (k : ℕ) (lost P : Site → Prop) (s : Bool) (i : ℕ) :=
  ∃ p, 1 ≤ p ∧ p < width k ∧ ¬ lost (s, i, p) ∧ P (s, i, p)

private theorem uniform (h : Keeps k lost P) {s : Bool} {i : ℕ} (hi : i < k)
    (g : Good k lost s i) {p : ℕ} (hp : 1 ≤ p) (hp' : p < width k) (ok : ¬ lost (s, i, p)) :
    P (s, i, p) ↔ shade k lost P s i := by
  have E {p q : ℕ} (_ : 1 ≤ p) (h₁ : p < width k) (_ : 1 ≤ q) (h₂ : q < width k)
      (hn : near k p q) (a : ¬ lost (s, i, p)) (b : ¬ lost (s, i, q)) :
      P (s, i, p) ↔ P (s, i, q) :=
    h ⟨hi, h₁⟩ ⟨hi, h₂⟩ (.inl (.inl ⟨rfl, rfl, hn⟩)) a b
  obtain ⟨Q, eq⟩ := core_uniform (k := k) (P := fun z => P (s, i, z))
    (lost := fun z => lost (s, i, z)) (by omega) (fun _ _ => E) g
  refine ⟨fun h => ⟨_, hp, hp', ok, h⟩, ?_⟩
  rintro ⟨q, hq, hq', ok', h⟩
  exact (eq p hp hp' ok).mpr ((eq q hq hq' ok').mp h)

private theorem elsewhere (loss : TwoLosses lost) {s : Bool} {i : ℕ} (bad : ¬ Good k lost s i)
    {b : Bool} {j p : ℕ} (h : b ≠ s ∨ j ≠ i ∨ p = 0) : ¬ lost (b, j, p) := by
  intro hp
  apply bad
  intro x y hx _ hy _ dx dy
  by_contra ne
  have eq := loss dx dy (by simp [ne]) hp
  simp only [Prod.mk.injEq] at eq
  grind

private theorem some_good (hk : 2 ≤ k) (loss : TwoLosses lost) (s : Bool) :
    ∃ i < k, Good k lost s i := by
  by_cases g : Good k lost s 0
  · exact ⟨0, by omega, g⟩
  · refine ⟨1, by omega, ?_⟩
    intro p q _ _ _ _ hp _
    exact (elsewhere loss g (.inr (.inl (by decide))) hp).elim

private def blockedPair (lost : Site → Prop) (i j : ℕ) : Prop :=
  (lost (false, i, 6 * j + 6) ∨ lost (true, j, 6 * i + 6)) ∧
  (lost (false, i, 6 * j + 7) ∨ lost (true, j, 6 * i + 7))

private theorem unique_block (loss : TwoLosses lost) {i j : ℕ} (hb : blockedPair lost i j) :
    (∀ x, lost x → (x.1 = false ∧ x.2.1 = i ∨ x.1 = true ∧ x.2.1 = j)) ∧
    ∀ a b, blockedPair lost a b → a = i ∧ b = j := by
  obtain ⟨x, hx, lx⟩ : ∃ x : Site, lost x ∧
      (x = (false, i, 6 * j + 6) ∨ x = (true, j, 6 * i + 6)) := by
    rcases hb.1 with h | h
    · exact ⟨_, h, .inl rfl⟩
    · exact ⟨_, h, .inr rfl⟩
  obtain ⟨y, hy, ly⟩ : ∃ y : Site, lost y ∧
      (y = (false, i, 6 * j + 7) ∨ y = (true, j, 6 * i + 7)) := by
    rcases hb.2 with h | h
    · exact ⟨_, h, .inl rfl⟩
    · exact ⟨_, h, .inr rfl⟩
  have ne : x ≠ y := by
    rcases lx with rfl | rfl <;> rcases ly with rfl | rfl <;> simp
  constructor
  · intro z hz
    rcases loss hx hy ne hz with rfl | rfl <;> grind
  · intro a b h
    rcases h.1 with h | h <;> have eq := loss hx hy ne h <;>
      rcases lx with rfl | rfl <;> rcases ly with rfl | rfl <;>
      simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and,
        true_and, false_or, or_false] at eq <;> omega

private theorem pair (h : Keeps k lost P) {i j : ℕ} (hi : i < k) (hj : j < k)
    (gi : Good k lost false i) (gj : Good k lost true j) (ok : ¬ blockedPair lost i j) :
    shade k lost P false i ↔ shade k lost P true j := by
  have go (p q) (hp : 1 ≤ p) (hp' : p < width k) (hq : 1 ≤ q) (hq' : q < width k)
      (he : scaffold k (false, i, p) (true, j, q)) (a : ¬ lost (false, i, p))
      (b : ¬ lost (true, j, q)) : shade k lost P false i ↔ shade k lost P true j :=
    (uniform h hi gi hp hp' a).symm.trans ((h ⟨hi, hp'⟩ ⟨hj, hq'⟩ he a b).trans
      (uniform h hj gj hq hq' b))
  by_cases d : lost (false, i, 6 * j + 6) ∨ lost (true, j, 6 * i + 6)
  · have c := not_or.mp (show ¬ (lost (false, i, 6 * j + 7) ∨ lost (true, j, 6 * i + 7))
        from fun e => ok ⟨d, e⟩)
    exact go (6 * j + 7) (6 * i + 7) (by omega) (by unfold width; omega)
      (by omega) (by unfold width; omega)
      (.inl (.inr ⟨by simp, .inr ⟨rfl, rfl, rfl⟩⟩)) c.1 c.2
  · exact go (6 * j + 6) (6 * i + 6) (by omega) (by unfold width; omega)
      (by omega) (by unfold width; omega)
      (.inr ⟨by simp, .inr ⟨rfl, rfl⟩⟩) (not_or.mp d).1 (not_or.mp d).2

private theorem agree (hk : 2 ≤ k) (loss : TwoLosses lost) (h : Keeps k lost P)
    {i j : ℕ} (hi : i < k) (hj : j < k) (gi : Good k lost false i) (gj : Good k lost true j) :
    shade k lost P false i ↔ shade k lost P true j := by
  by_cases hb : blockedPair lost i j
  · obtain ⟨a, ha, hne⟩ : ∃ a < k, a ≠ i := by
      exact ⟨if i = 0 then 1 else 0, by split <;> omega, by split <;> omega⟩
    obtain ⟨b, hb', hne'⟩ : ∃ b < k, b ≠ j := by
      exact ⟨if j = 0 then 1 else 0, by split <;> omega, by split <;> omega⟩
    obtain ⟨only, uniq⟩ := unique_block loss hb
    have ga : Good k lost false a := by
      intro p q _ _ _ _ d _
      have := only _ d
      simp [hne] at this
    have gb : Good k lost true b := by
      intro p q _ _ _ _ d _
      have := only _ d
      simp [hne'] at this
    exact (pair h hi hb' gi gb (fun e => hne' (uniq _ _ e).2)).trans
      ((pair h ha hb' ga gb (fun e => hne (uniq _ _ e).1)).symm.trans
        (pair h ha hj ga gj (fun e => hne (uniq _ _ e).1)))
  · exact pair h hi hj gi gj hb

private theorem cores (hk : 2 ≤ k) (loss : TwoLosses lost) (h : Keeps k lost P) :
    ∃ Q : Prop, ∀ s i p, i < k → 1 ≤ p → p < width k → ¬ lost (s, i, p) →
      (P (s, i, p) ↔ Q) := by
  obtain ⟨i₀, hi₀, gi₀⟩ := some_good hk loss false
  obtain ⟨j₀, hj₀, gj₀⟩ := some_good hk loss true
  let Q := shade k lost P true j₀
  have all_good {s i} (hi : i < k) (g : Good k lost s i) {p} (hp : 1 ≤ p)
      (hp' : p < width k) (ok : ¬ lost (s, i, p)) : P (s, i, p) ↔ Q := by
    refine (uniform h hi g hp hp' ok).trans ?_
    cases s
    · exact agree hk loss h hi hj₀ g gj₀
    · exact (agree hk loss h hi₀ hi gi₀ g).symm.trans (agree hk loss h hi₀ hj₀ gi₀ gj₀)
  refine ⟨Q, fun s i p hi hp hp' ok => ?_⟩
  by_cases g : Good k lost s i
  · exact all_good hi g hp hp' ok
  have safe (j r : ℕ) : ¬ lost (!s, j, r) := elsewhere loss g (.inl (by simp))
  have clean (j) : Good k lost (!s) j := fun _ _ _ _ _ _ h _ => (safe j _ h).elim
  have gap : ¬ lost (s, i, 0) := elsewhere loss g (.inr (.inr rfl))
  have ownBridge : P (s, i, 0) ↔ Q := by
    refine (h (x := (s, i, 0)) (y := (!s, i, 2)) ⟨hi, by simp [width]⟩
      ⟨hi, by simp [width]⟩ (.inr ⟨by simp, .inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩) gap
      (safe i 2)).trans ?_
    exact all_good hi (clean i) (by decide) (by simp [width]) (safe i 2)
  have otherBridge : P (!s, i, 0) ↔ Q := by
    refine (h (x := (!s, i, 0)) (y := (!s, i, 1)) ⟨hi, by simp [width]⟩
      ⟨hi, by simp [width]⟩ (.inl (.inl ⟨rfl, rfl, .inl (.inl ⟨rfl, rfl⟩)⟩))
      (safe i 0) (safe i 1)).trans ?_
    exact all_good hi (clean i) (by decide) (by simp [width]) (safe i 1)
  have localLoss : TwoLosses (fun r => lost (s, i, r)) := by
    intro x y z hx hy ne hz
    have eq := loss hx hy (by simp [ne]) hz
    simpa using eq
  refine core_anchored (k := k) (P := fun r => P (s, i, r) ↔ Q) (by omega) localLoss
    ?_ ?_ ?_ ?_ p hp hp' ok
  · intro x y _ hx _ hy e dx dy
    exact iff_congr (h ⟨hi, hx⟩ ⟨hi, hy⟩ (.inl (.inl ⟨rfl, rfl, e⟩)) dx dy) Iff.rfl
  · intro h₁
    exact (h (x := (s, i, 1)) (y := (s, i, 0)) ⟨hi, by simp [width]⟩
      ⟨hi, by simp [width]⟩ (.inl (.inl ⟨rfl, rfl, .inr (.inl ⟨rfl, rfl⟩)⟩))
      h₁ gap).trans ownBridge
  · intro h₂
    exact (h (x := (s, i, 2)) (y := (!s, i, 0)) ⟨hi, by simp [width]⟩
      ⟨hi, by simp [width]⟩ (.inr ⟨by simp, .inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩⟩)
      h₂ (safe i 0)).trans otherBridge
  · intro j hj
    have linkQ (x y : ℕ) (hx : x < width k) (hy : y < width k) (hy' : 1 ≤ y)
        (edge : scaffold k (s, i, x) (!s, j, y)) (good : ¬ lost (s, i, x)) :
        P (s, i, x) ↔ Q :=
      (h ⟨hi, hx⟩ ⟨hj, hy⟩ edge good (safe j y)).trans
        (all_good hj (clean j) hy' hy (safe j y))
    refine ⟨linkQ _ (6 * i + 6) (by unfold width; omega) (by unfold width; omega)
        (by omega) (.inr ⟨by simp, .inr ⟨rfl, rfl⟩⟩),
      linkQ _ (6 * i + 7) (by unfold width; omega) (by unfold width; omega)
        (by omega) (.inl (.inr ⟨by simp, .inr ⟨rfl, rfl, ?_⟩⟩))⟩
    simp [allowed]

/-- A predicate on the scaffold with at least two directed vertices that is preserved
along every edge between surviving sites is constant there after at most two losses. -/
public theorem scaffold_constant (hk : 2 ≤ k) (loss : TwoLosses lost)
    (h : ∀ ⦃x y⦄, belongs k x → belongs k y → scaffold k x y → ¬ lost x → ¬ lost y →
      (P x ↔ P y)) : ∃ Q : Prop, ∀ x, belongs k x → ¬ lost x → (P x ↔ Q) := by
  obtain ⟨Q, core⟩ := cores hk loss h
  refine ⟨Q, ?_⟩
  rintro ⟨s, i, p⟩ ⟨hi, hp⟩ ok
  change i < k at hi
  change p < width k at hp
  by_cases zero : p = 0
  · subst p
    have direct (t : Bool) (live : ¬ lost (t, i, 0)) (hr : ¬ lost (t, i, 1)) :
        P (t, i, 0) ↔ Q :=
      (h (x := (t, i, 0)) (y := (t, i, 1)) ⟨hi, by simp [width]⟩ ⟨hi, by simp [width]⟩
        (.inl (.inl ⟨rfl, rfl, .inl (.inl ⟨rfl, rfl⟩)⟩)) live hr).trans
        (core t i 1 hi (by decide) (by simp [width]) hr)
    by_cases hr : lost (s, i, 1)
    · by_cases he : lost (!s, i, 2)
      · have safe (z) (hz : z ≠ (s, i, 1)) (hz' : z ≠ (!s, i, 2)) : ¬ lost z :=
          fun dz => (loss hr he (by simp) dz).elim hz hz'
        have hu := safe (!s, i, 0) (by simp) (by simp)
        exact (h (x := (s, i, 0)) (y := (!s, i, 0)) ⟨hi, by simp [width]⟩ ⟨hi, by simp [width]⟩
          (.inl (.inr ⟨by simp, .inl ⟨rfl, rfl, rfl⟩⟩)) ok hu).trans
          (direct (!s) hu (safe (!s, i, 1) (by simp) (by simp)))
      · exact (h (x := (s, i, 0)) (y := (!s, i, 2)) ⟨hi, by simp [width]⟩ ⟨hi, by simp [width]⟩
          (.inr ⟨by simp, .inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩) ok he).trans
          (core (!s) i 2 hi (by decide) (by simp [width]) he)
    · exact direct s ok hr
  · exact core s i p hi (by omega) hp ok

end Selector

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
