/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Games.ParityPlayRecords
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum

/-!
# Witnesses and progress for Eve's record

For finite parity games with positive priorities, we follow the winning statistics on legal
finite or infinite plays. The processed prefix includes the visit declaring victory. The
stationary extension of the history does not process further visits. On an infinite play with
even largest recurring priority, we compare the records just after successive visits to that
priority once higher priorities have ceased, up to and including the declaring update.
-/

@[expose] public section

namespace Cslib.ISequencesAndRecordsWanted.WinningStatistics

open Games ParityGame Finset Filter

variable {V : Type*} [instV : Fintype V] {G : ParityGame V} {n : ℕ}
  {hp : ∀ v, 0 < G.priority v} (S : WinningStatistics G n hp) (π : PrefixPlay G)

local notation "Slot" => Fin (recordTop (V := V) + 1)
local notation "prio" => (G.priority ∘ π.position)

/-- Fix winning statistics with parameter `n` for a finite parity game with positive priorities,
a legal finite or infinite play, a cutoff `m` and peak times. Slot `i` of a record tracks a
sequence when it admits `2^i` visits forming an i-sequence for Eve at or before the slot's
peak, which is before `m`. The entry is the priority at the peak and bounds every priority
from the last selected visit up to (but not including) `m`. Each occupied higher slot must
have at least as large an entry and its specified peak time must precede the whole selection.

Source: ATLAS, *Records witness i-sequences*, the two record invariants. -/
def TracksAt (m : ℕ) (r : G.WinRecord) (peak : Slot → ℕ) (i : Slot) : Prop :=
  ∃ (p : π.times) (w : Fin (2 ^ i.val) ↪o π.times),
    p.val = peak i ∧ p.val < m ∧ prio p = r.entry i ∧
    S.iSequence .even π i.val w ∧ (∀ k, (w k).val ≤ p.val) ∧
    (∀ u : π.times, (∀ k, (w k).val ≤ u.val) → u.val < m → prio u ≤ r.entry i) ∧
    ∀ j > i, r.entry j ≠ 0 → r.entry i ≤ r.entry j ∧ ∀ k, peak j < (w k).val

/-- For a record in a finite parity game and a threshold `c`, sum `2^i` over slots `i`
that hold a positive even priority at least `c`. Zero is the empty marker.

Source: ATLAS, *Records witness i-sequences*, the sum for a recurring priority. -/
def score (r : G.WinRecord) (c : ℕ) : ℕ :=
  ∑ i with 0 < r.entry i ∧ r.entry i % 2 = 0 ∧ c ≤ r.entry i, 2 ^ i.val

-- The highest eligible slot dominates every lower change. In the no-change case an
-- even arrival would have filled the first slot not holding a positive even priority.
private theorem update_cases (r : G.WinRecord) (v : V) (hv : 0 < G.priority v)
    (ht : r.entry (Fin.last _) = 0) :
    let b := G.priority v
    let r' := r.update .even v hv
    (b % 2 ≠ 0 ∧ ∀ j, r'.entry j = r.entry j ∧ (r.entry j ≠ 0 → b ≤ r.entry j)) ∨
      ∃ i, r'.entry i = b ∧ (∀ j < i, r'.entry j = 0) ∧
        (∀ j > i, r'.entry j = r.entry j ∧ (r.entry j ≠ 0 → b ≤ r.entry j)) ∧
        (((r.entry i = 0 ∨ r.entry i % 2 ≠ 0) ∧ b % 2 = 0 ∧
          ∀ j < i, 0 < r.entry j ∧ r.entry j % 2 = 0) ∨ (0 < r.entry i ∧ r.entry i < b)) := by
  classical
  let b := G.priority v
  let s := univ.filter fun i ↦
    ((r.entry i = 0 ∨ r.entry i % 2 ≠ 0) ∧ b % 2 = 0 ∧
      ∀ j < i, 0 < r.entry j ∧ r.entry j % 2 = 0) ∨ (0 < r.entry i ∧ r.entry i < b)
  have he := r.update_entry_of_eligible .even v hv s (fun i ↦ by simp [s, b])
  have bound (j : Slot) (hj : j ∉ s) (h : r.entry j ≠ 0) : b ≤ r.entry j := by
    by_contra! hlt
    exact hj (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨Nat.pos_of_ne_zero h, hlt⟩⟩)
  dsimp only
  cases hm : s.max with
  | bot =>
    have empty := max_eq_bot.mp hm
    left
    refine ⟨fun h ↦ ?_, fun j ↦ ⟨by rw [he, hm], bound j (by simp [empty])⟩⟩
    let bad := univ.filter fun i ↦ r.entry i = 0 ∨ r.entry i % 2 ≠ 0
    have hn : bad.Nonempty := ⟨Fin.last _, mem_filter.mpr ⟨mem_univ _, Or.inl ht⟩⟩
    have hbad := (mem_filter.mp (bad.min'_mem hn)).2
    have hin : bad.min' hn ∈ s := by
      refine mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hbad, h, fun j hj ↦ ?_⟩⟩
      have hgood : ¬(r.entry j = 0 ∨ r.entry j % 2 ≠ 0) := fun e ↦
        hj.not_ge (bad.min'_le j (mem_filter.mpr ⟨mem_univ _, e⟩))
      omega
    simp [empty] at hin
  | coe i =>
    right
    refine ⟨i, by simp [he, hm], fun j hj ↦ by simp [he, hm, hj], fun j hj ↦ ?_,
      (mem_filter.mp (mem_of_max hm)).2⟩
    refine ⟨by simp [he, hm, not_lt.mpr hj.le, hj.ne'], bound j fun h ↦ hj.not_ge ?_⟩
    exact WithBot.coe_le_coe.mp (hm ▸ le_max h)

-- The two blocks have equal length. Their boundary is the only new interval to check.
private theorem join_blocks (t : π.times) (ht : prio t % 2 = 0) {i : ℕ}
    (x y : Fin (2 ^ i) ↪o π.times) (hx : S.iSequence .even π i x)
    (hy : S.iSequence .even π i y) (p : π.times) (he : prio p % 2 = 0)
    (hxp : ∀ k, (x k).val ≤ p.val) (hpy : ∀ k, p.val < (y k).val)
    (hyt : ∀ k, (y k).val ≤ t.val) (heq : ∃ k, y k = t)
    (hmax : ∀ u : π.times, (∀ k, (x k).val ≤ u.val) → u.val < t.val → prio u ≤ prio p) :
    ∃ z : Fin (2 ^ (i + 1)) ↪o π.times, S.iSequence .even π (i + 1) z ∧
      (∀ k, (z k).val ≤ t.val) ∧ (∃ k, z k = t) ∧
      ∀ a : ℕ, (∀ k, a < (x k).val) → (∀ k, a < (y k).val) → ∀ k, a < (z k).val := by
  have size : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ, mul_two]
  let f (k : Fin (2 ^ (i + 1))) := if h : k.val < 2 ^ i then x ⟨k.val, h⟩
    else y ⟨k.val - 2 ^ i, by omega⟩
  have hf : StrictMono f := by
    intro j k hjk
    unfold f
    split_ifs with h₁ h₂ h₃
    · exact x.strictMono (by omega)
    · exact lt_of_le_of_lt (hxp _) (hpy _)
    · omega
    · exact y.strictMono (by change j.val - 2 ^ i < k.val - 2 ^ i; omega)
  let z := OrderEmbedding.ofStrictMono f hf
  obtain ⟨l, hl⟩ := heq
  refine ⟨z, (S.iSequence_law ..).mpr ?_, ?_, ?_, ?_⟩
  · intro j k hjk
    change ∃ u : π.times, (f j).val ≤ u.val ∧ u.val ≤ (f k).val ∧ prio u % 2 = 0 ∧
      ∀ a : π.times, (f j).val ≤ a.val → a.val ≤ (f k).val → prio a ≤ prio u
    unfold f
    split_ifs with h₁ h₂ h₃
    · exact (S.iSequence_law ..).mp hx _ _ hjk
    · let a : Fin (2 ^ i) := ⟨j.val, h₁⟩
      let d : Fin (2 ^ i) := ⟨k.val - 2 ^ i, by omega⟩
      have hlast (b) : x b ≤ x a := x.monotone (by change b.val ≤ j.val; omega)
      have hle (u : π.times) (hu : (x a).val ≤ u.val) (hu' : u.val < t.val) :=
        hmax u (fun b ↦ le_trans (hlast b) hu) hu'
      by_cases h : (y d).val = t.val ∧ prio p ≤ prio t
      · refine ⟨t, (hxp a).trans ((hpy d).le.trans h.1.le), h.1.ge, ht, fun u hu hu' ↦ ?_⟩
        rcases (hu'.trans h.1.le).lt_or_eq with hlt | heq
        · exact (hle u hu hlt).trans h.2
        · rw [Subtype.ext heq]
      · refine ⟨p, hxp a, (hpy d).le, he, fun u hu hu' ↦ ?_⟩
        rcases (hu'.trans (hyt d)).lt_or_eq with hlt | heq
        · exact hle u hu hlt
        · rw [Subtype.ext heq]
          exact le_of_not_ge fun e ↦ h ⟨le_antisymm (hyt d) (heq ▸ hu'), e⟩
    · omega
    · exact (S.iSequence_law ..).mp hy _ _ (by dsimp; omega)
  · intro k
    change (f k).val ≤ t.val
    unfold f
    split
    · exact (hxp _).trans ((hpy l).le.trans (hyt l))
    · exact hyt _
  · refine ⟨⟨2 ^ i + l.val, by omega⟩, ?_⟩
    change f _ = t
    simp [f, hl]
  · intro a ha hb k
    change a < (f k).val
    unfold f
    split
    · exact ha _
    · exact hb _

-- Rule (a) carries the current visit through the occupied lower slots, each time doubling
-- the number of selected visits and retaining the separation from all higher slots.
private theorem carry (t : π.times) (ht : prio t % 2 = 0) (r : G.WinRecord) (peak : Slot → ℕ)
    (h : ∀ j, r.entry j ≠ 0 → S.TracksAt π t.val r peak j) (i : ℕ)
    (hl : ∀ j : Slot, j.val < i → 0 < r.entry j ∧ r.entry j % 2 = 0)
    (hi : i ≤ recordTop (V := V)) :
    ∃ w : Fin (2 ^ i) ↪o π.times, S.iSequence .even π i w ∧
      (∀ k, (w k).val ≤ t.val) ∧ (∃ k, w k = t) ∧
      ∀ j : Slot, i ≤ j.val → r.entry j ≠ 0 → ∀ k, peak j < (w k).val := by
  induction i with
  | zero =>
    let w : Fin (2 ^ 0) ↪o π.times := OrderEmbedding.ofStrictMono (fun _ ↦ t) (by
      intro a b hab
      omega)
    refine ⟨w, (S.iSequence_law ..).mpr (fun a b hab ↦ by omega), fun _ ↦ le_rfl,
      ⟨0, rfl⟩, fun j _ hj _ ↦ ?_⟩
    obtain ⟨p, _, he, hlt, _⟩ := h j hj
    exact he ▸ hlt
  | succ i ih =>
    let a : Slot := ⟨i, by omega⟩
    obtain ⟨ha, he⟩ := hl a (Nat.lt_succ_self i)
    obtain ⟨p, x, hpeak, _, hb, hx, hxp, hmax, hsep⟩ := h a ha.ne'
    obtain ⟨y, hy, hyt, heq, hpy⟩ := ih (fun j hj ↦ hl j (by omega)) (by omega)
    obtain ⟨z, hz, hzt, heq', hxy⟩ := join_blocks S π t ht x y hx hy p (hb ▸ he)
      hxp (by rw [hpeak]; exact hpy a le_rfl ha.ne') hyt heq (by rw [hb]; exact hmax)
    refine ⟨z, hz, hzt, heq', fun j hj hne ↦ ?_⟩
    exact hxy _ (hsep j hj hne).2 (hpy j (by omega) hne)

private theorem tracks_step (t : π.times) (r : G.WinRecord) (peak : Slot → ℕ)
    (h : ∀ j, r.entry j ≠ 0 → S.TracksAt π t.val r peak j) (ht : r.entry (Fin.last _) = 0) :
    let r' := r.update .even (π.position t) (hp _)
    ∃ peak', ∀ j, r'.entry j ≠ 0 → S.TracksAt π (t.val + 1) r' peak' j := by
  let r' := r.update .even (π.position t) (hp _)
  have keep (q : Slot → ℕ) (j : Slot) (hne : r'.entry j ≠ 0)
      (hs : ∀ k ≥ j, r'.entry k = r.entry k ∧ q k = peak k)
      (hle : r.entry j ≠ 0 → prio t ≤ r.entry j) : S.TracksAt π (t.val + 1) r' q j := by
    obtain ⟨hj, hq⟩ := hs j le_rfl
    rw [hj] at hne
    obtain ⟨p, w, he, hpt, hb, hw, hwp, hmax, hsep⟩ := h j hne
    refine ⟨p, w, he.trans hq.symm, by omega, hb.trans hj.symm, hw, hwp, ?_, ?_⟩
    · intro u hu hu'
      rw [hj]
      rcases (Nat.lt_succ_iff.mp hu').lt_or_eq with hlt | heq
      · exact hmax u hu hlt
      · rw [Subtype.ext heq]
        exact hle hne
    · intro k hk
      rw [hj, (hs k hk.le).1, (hs k hk.le).2]
      exact hsep k hk
  rcases update_cases r (π.position t) (hp _) ht with ⟨_, same⟩ | ⟨i, hi, lo, up, rule⟩
  · exact ⟨peak, fun j hj ↦ keep peak j hj (fun k _ ↦ ⟨(same k).1, rfl⟩) (same j).2⟩
  let q := fun j ↦ if j = i then t.val else peak j
  refine ⟨q, fun j hj ↦ ?_⟩
  rcases lt_trichotomy j i with hji | rfl | hij
  · exact (hj (lo j hji)).elim
  · have newBlock : ∃ w : Fin (2 ^ j.val) ↪o π.times, S.iSequence .even π j.val w ∧
        (∀ k, (w k).val ≤ t.val) ∧
        (∀ u : π.times, (∀ k, (w k).val ≤ u.val) → u.val < t.val → prio u ≤ prio t) ∧
        ∀ k > j, r.entry k ≠ 0 → ∀ a, peak k < (w a).val := by
      rcases rule with ⟨_, he, hl⟩ | ⟨hpos, hlt⟩
      · obtain ⟨w, hw, hwt, ⟨l, hl'⟩, hsep⟩ := carry S π t he r peak h j.val hl
          (Nat.le_of_lt_succ j.isLt)
        refine ⟨w, hw, hwt, fun u hu hu' ↦ ?_, fun k hk ↦ hsep k hk.le⟩
        exact (hu'.not_ge (hl' ▸ hu l)).elim
      · obtain ⟨p, w, _, hpt, _, hw, hwp, hmax, hsep⟩ := h j hpos.ne'
        exact ⟨w, hw, fun k ↦ (hwp k).trans hpt.le,
          fun u hu hu' ↦ (hmax u hu hu').trans hlt.le, fun k hk hne ↦ (hsep k hk hne).2⟩
    obtain ⟨w, hw, hwt, hmax, hsep⟩ := newBlock
    refine ⟨t, w, by simp [q], Nat.lt_succ_self _, hi.symm, hw, hwt, ?_, ?_⟩
    · intro u hu hu'
      rw [hi]
      rcases (Nat.lt_succ_iff.mp hu').lt_or_eq with hlt | heq
      · exact hmax u hu hlt
      · rw [Subtype.ext heq]; exact le_rfl
    · intro k hk
      rw [hi, (up k hk).1, show q k = peak k from ite_eq_right hk.ne']
      exact fun hne ↦ ⟨(up k hk).2 hne, hsep k hk hne⟩
  · exact keep q j hj (fun k hk ↦ ⟨(up k (hij.trans_le hk)).1,
      ite_eq_right (hij.trans_le hk).ne'⟩) (up j hij).2

private theorem history_tracks (m : ℕ) (hm : ∀ u < m, u ∈ π.times) :
    ∃ l ≤ m, (∀ u < l, ¬ S.declared .even π u) ∧ (l < m → S.declared .even π l) ∧
      S.history .even π m = S.history .even π l ∧
      ∃ peak, ∀ i, (S.history .even π m).entry i ≠ 0 →
        S.TracksAt π l (S.history .even π m) peak i := by
  induction m with
  | zero =>
    refine ⟨0, le_rfl, by simp, by simp, rfl, fun _ ↦ 0, fun i hi ↦ ?_⟩
    rw [S.history_zero] at hi
    exact (hi ((WinRecord.eq_initial_iff _).mp rfl i)).elim
  | succ m ih =>
    obtain ⟨l, hl, before, stop, eq, peak, hw⟩ := ih (fun u hu ↦ hm u (by omega))
    let t : π.times := ⟨m, hm m (Nat.lt_succ_self _)⟩
    have step := S.history_step .even π t
    change S.history .even π (m + 1) = _ at step
    by_cases h : (S.history .even π m).entry (Fin.last _) = 0
    · have he : ¬ S.declared .even π m := fun e ↦ ((S.declared_law ..).mp e) h
      have hlm : l = m := by
        by_contra hn
        apply he
        rw [S.declared_law, eq]
        exact (S.declared_law ..).mp (stop (lt_of_le_of_ne hl hn))
      subst l
      refine ⟨m + 1, le_rfl, fun u hu ↦ ?_, by simp, rfl, ?_⟩
      · rcases (Nat.lt_succ_iff.mp hu).lt_or_eq with hlt | rfl
        · exact before u hlt
        · exact he
      · rw [step, ite_eq_left h]
        exact tracks_step S π t _ peak hw h
    · have he : S.declared .even π l := (S.declared_law ..).mpr (eq ▸ h)
      rw [step, ite_eq_right h]
      exact ⟨l, by omega, before, fun _ ↦ he, eq, peak, hw⟩

-- The total weight of any set of slots strictly below `i` is less than the weight of `i`.
private theorem lower_sum_lt (i : Slot) (s : Finset Slot) (hs : ∀ j ∈ s, j < i) :
    ∑ j ∈ s, 2 ^ j.val < 2 ^ i.val := by
  have hsub : s.image Fin.val ⊆ range i.val := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (hs j hj)
  calc
    _ = ∑ k ∈ s.image Fin.val, 2 ^ k := (sum_image Fin.val_injective.injOn).symm
    _ ≤ ∑ k ∈ range i.val, 2 ^ k := sum_le_sum_of_subset hsub
    _ < 2 ^ i.val := by
      rw [← Nat.succ_le_iff]
      simpa using (geom_sum_mul_add (1 : ℕ) i.val).le

private theorem score_bound (r : G.WinRecord) (c : ℕ) (h : ¬ r.DeclaredWin) :
    score r c < 2 ^ recordTop (V := V) := by
  refine lower_sum_lt (Fin.last _) _ ?_
  intro j hj
  refine lt_of_le_of_ne (Fin.le_last j) ?_
  rintro rfl
  exact h (mem_filter.mp hj).2.1.ne'

private theorem score_gain {r r' : G.WinRecord} {c : ℕ} (hc : 0 < c) (he : c % 2 = 0)
    (i : Slot) (hi : ¬(0 < r.entry i ∧ r.entry i % 2 = 0 ∧ c ≤ r.entry i))
    (hi' : r'.entry i = c) (same : ∀ j > i, r'.entry j = r.entry j) :
    score r c < score r' c := by
  let active (a : G.WinRecord) :=
    univ.filter fun j ↦ 0 < a.entry j ∧ a.entry j % 2 = 0 ∧ c ≤ a.entry j
  have eq : (active r).filter (i < ·) = (active r').filter (i < ·) := by
    ext j
    by_cases h : i < j
    · simp [active, h, same j h]
    · simp [h]
  have lo : ∑ j ∈ active r with ¬ i < j, 2 ^ j.val < 2 ^ i.val := by
    apply lower_sum_lt
    intro j hj
    obtain ⟨ha, hle⟩ := mem_filter.mp hj
    exact lt_of_le_of_ne (not_lt.mp hle) fun h ↦ hi (h ▸ (mem_filter.mp ha).2)
  have ge : 2 ^ i.val ≤ ∑ j ∈ active r' with ¬ i < j, 2 ^ j.val := by
    apply single_le_sum (f := fun j : Slot ↦ 2 ^ j.val) (a := i) (fun _ _ ↦ Nat.zero_le _)
    simp [active, hi', he, hc]
  change ∑ j ∈ active r, 2 ^ j.val < ∑ j ∈ active r', 2 ^ j.val
  rw [← sum_filter_add_sum_filter_not _ (i < ·), ← sum_filter_add_sum_filter_not (active r')
    (i < ·), eq]
  exact Nat.add_lt_add_left (lo.trans_le ge) _

-- Work backwards from the slot filled by `c`. An intermediate visit below `c` cannot
-- write a higher slot: that would leave a positive entry below `c` above the chosen slot.
private theorem score_growth (hall : ∀ k, k ∈ π.times) (c t : ℕ) (he : c % 2 = 0)
    (ht : prio ⟨t, hall t⟩ = c) (hopen : ¬ S.declared .even π t)
    (m : ℕ) (hm : m ≤ t) (hsmall : ∀ k, m ≤ k → k < t → prio ⟨k, hall k⟩ < c) :
    score (S.history .even π m) c < score (S.history .even π (t + 1)) c := by
  let r := S.history .even π
  have key : ∃ i, ¬(0 < (r m).entry i ∧ (r m).entry i % 2 = 0 ∧ c ≤ (r m).entry i) ∧
      (r (t + 1)).entry i = c ∧ ∀ j > i, (r (t + 1)).entry j = (r m).entry j ∧
        ((r m).entry j ≠ 0 → c ≤ (r m).entry j) := by
    induction hm using Nat.decreasingInduction with
    | self =>
      have htop : (r t).entry (Fin.last _) = 0 :=
        of_not_not fun hn ↦ hopen ((S.declared_law ..).mpr hn)
      let u : π.times := ⟨t, hall t⟩
      have hb : G.priority (π.position u) = c := ht
      have step : r (t + 1) = (r t).update .even (π.position u) (hp _) :=
        (S.history_step .even π u).trans (ite_eq_left htop)
      rw [step]
      rcases update_cases (r t) (π.position u) (hp _) htop with ⟨hne, _⟩ | ⟨i, hi, _, up, rule⟩
      · exact (hne (hb ▸ he)).elim
      · exact ⟨i, by omega, hi.trans hb, fun j hj ↦ ⟨(up j hj).1, hb ▸ (up j hj).2⟩⟩
    | of_succ k hk ih =>
      obtain ⟨i, hi, hi', up⟩ := ih (fun j hj ↦ hsmall j (by omega))
      let u : π.times := ⟨k, hall k⟩
      have hb : G.priority (π.position u) < c := hsmall k le_rfl hk
      have prev : ¬(0 < (r k).entry i ∧ (r k).entry i % 2 = 0 ∧ c ≤ (r k).entry i) ∧
          ∀ j > i, (r (k + 1)).entry j = (r k).entry j := by
        have step := S.history_step .even π u
        change r (k + 1) = _ at step
        by_cases htop : (r k).entry (Fin.last _) = 0
        · rw [ite_eq_left htop] at step
          rcases update_cases (r k) (π.position u) (hp _) htop with ⟨_, eq⟩ | ⟨a, ha, _, high, rule⟩
          · rw [step, (eq i).1] at hi
            exact ⟨hi, fun j _ ↦ by rw [step, (eq j).1]⟩
          have hai : a ≤ i := by
            by_contra! hia
            have hbound := (up a hia).2
            rw [step, ha] at hbound
            exact hb.not_ge (hbound (hp _).ne')
          refine ⟨?_, fun j hj ↦ by rw [step, (high j (hai.trans_lt hj)).1]⟩
          rcases hai.lt_or_eq with hlt | rfl
          · rwa [step, (high i hlt).1] at hi
          · omega
        · rw [ite_eq_right htop] at step
          rw [step] at hi ⊢
          exact ⟨hi, fun _ _ ↦ rfl⟩
      refine ⟨i, prev.1, hi', fun j hj ↦ ?_⟩
      rw [← prev.2 j hj]
      exact up j hj
  obtain ⟨i, hi, hi', up⟩ := key
  have hc : 0 < c := ht ▸ hp _
  exact score_gain hc he i hi hi' fun j hj ↦ (up j hj).1

private theorem eventual_win (hall : ∀ k, k ∈ π.times) (c : ℕ) (he : Even c)
    (hc : ωSequence.IsMaxInfOcc (.mk fun k ↦ prio ⟨k, hall k⟩) c) :
    ∃ m, S.declared .even π m := by
  classical
  have hb (k : ℕ) : prio ⟨k, hall k⟩ ≤ univ.sup G.priority := le_sup (f := G.priority) (mem_univ _)
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hc.eventually_le hb)
  by_contra! h
  have grows (l : ℕ) : ∃ m ≥ a, l ≤ score (S.history .even π m) c := by
    induction l with
    | zero => exact ⟨a, le_rfl, Nat.zero_le _⟩
    | succ l ih =>
      obtain ⟨m, hm, hl⟩ := ih
      have hex : ∃ k, m ≤ k ∧ prio ⟨k, hall k⟩ = c := frequently_atTop.mp hc.1 m
      obtain ⟨hmt, ht⟩ := Nat.find_spec hex
      refine ⟨Nat.find hex + 1, by omega, Nat.succ_le_of_lt (hl.trans_lt ?_)⟩
      refine score_growth S π hall c _ (Nat.even_iff.mp he) ht (h _) m hmt ?_
      intro k hk hk'
      exact lt_of_le_of_ne (ha k (hm.trans hk)) fun e ↦ Nat.find_min hex hk' ⟨hk, e⟩
  obtain ⟨m, _, hge⟩ := grows (2 ^ recordTop (V := V))
  exact hge.not_gt (score_bound _ c ((S.declared_law ..).not.mp (h m)))

/-- **Records witness i-sequences.** Fix a finite parity game with positive priorities and a
legal finite or infinite play `π`. Use Eve's winning statistics with `n` the number of positions
and `ℓ` the least level with `2^ℓ > 2n`.

For any `m` visits available in `π`, let `l` be the number processed: through the first win
if one has been declared, otherwise all `m`. The record at `m` is that at `l`. For a common
choice of peak times, precisely its nonempty slots `i` track i-sequences for Eve within these
`l` visits. Each such entry is the maximum priority from its sequence's end through the last
processed visit, attained at its peak. Every occupied higher slot has at least that value and
peaks before the lower sequence starts. In particular a win at count `m` gives an ℓ-sequence
in the first `m` visits, including when the history has already stopped updating.

If the play is infinite and its largest infinitely recurring priority `c` is even, Eve is
eventually declared the winner. While undeclared, the sum of `2^i` for positive even entries
at least `c` is less than `2^ℓ`. Between consecutive visits to `c` after higher priorities
have ceased, either the record has already stopped before the second visit or this sum is
strictly larger just after the second visit than just after the first.

Source: ATLAS, *Records witness i-sequences* and *i-sequences and records*. The pages cite
C. S. Calude, S. Jain, B. Khoussainov, W. Li and F. Stephan, *Deciding parity games in
quasipolynomial time*, STOC 2017, authors' preprint §2, winning statistics, verification
and Claim 4 (not read; unverified). -/
theorem records_witness_i_sequences (G : ParityGame V) (hpos : ∀ v, 0 < G.priority v)
    (π : PrefixPlay G) :
    let stats := i_sequences_and_records_wanted G (Fintype.card V) rfl hpos
    let ℓ := recordTop (V := V)
    (∀ m : ℕ, (∀ u < m, u ∈ π.times) →
      (∃ l ≤ m, (∀ u < l, ¬ stats.declared .even π u) ∧ (l < m → stats.declared .even π l) ∧
        stats.history .even π m = stats.history .even π l ∧
        ∃ peak, ∀ i, (stats.history .even π m).entry i ≠ 0 ↔
          stats.TracksAt π l (stats.history .even π m) peak i) ∧
      (stats.declared .even π m → 2 * Fintype.card V < 2 ^ ℓ ∧
        ∃ w : Fin (2 ^ ℓ) ↪o π.times, stats.iSequence .even π ℓ w ∧ ∀ k, (w k).val < m)) ∧
    (∀ (hall : ∀ k, k ∈ π.times) (c : ℕ),
      let ps := ωSequence.mk fun k ↦ G.priority (π.position ⟨k, hall k⟩)
      Even c → ps.IsMaxInfOcc c →
        (∃ m, stats.declared .even π m) ∧
        (∀ m, ¬ stats.declared .even π m → score (stats.history .even π m) c < 2 ^ ℓ) ∧
        ∀ s t, s < t → ps s = c → ps t = c → (∀ u, s < u → u < t → ps u ≠ c) →
          (∀ u > s, ps u ≤ ps s) → stats.declared .even π t ∨
            score (stats.history .even π (s + 1)) c < score (stats.history .even π (t + 1)) c) := by
  let stats := i_sequences_and_records_wanted G (Fintype.card V) rfl hpos
  constructor
  · intro m hm
    obtain ⟨l, hl, before, stop, eq, peak, hw⟩ := history_tracks stats π m hm
    refine ⟨⟨l, hl, before, stop, eq, peak, fun i ↦ ⟨hw i, ?_⟩⟩, fun hwin ↦ ?_⟩
    · rintro ⟨p, _, _, _, hb, _⟩
      exact hb ▸ (hpos _).ne'
    · obtain ⟨p, w, _, hpl, _, hseq, hwp, _⟩ := hw (Fin.last _) ((stats.declared_law ..).mp hwin)
      exact ⟨stats.level_spec.1, w, hseq, fun k ↦ (hwp k).trans_lt (hpl.trans_le hl)⟩
  · intro hall c ps he hc
    refine ⟨eventual_win stats π hall c he hc, fun m h ↦
      score_bound _ c ((stats.declared_law ..).not.mp h), ?_⟩
    intro s t hst hs ht hnext hle
    refine or_iff_not_imp_left.mpr fun hopen ↦
      score_growth stats π hall c t (Nat.even_iff.mp he) ht hopen (s + 1) hst ?_
    intro k hk hk'
    exact lt_of_le_of_ne ((hle k hk).trans hs.le) (hnext k hk hk')

end Cslib.ISequencesAndRecordsWanted.WinningStatistics
