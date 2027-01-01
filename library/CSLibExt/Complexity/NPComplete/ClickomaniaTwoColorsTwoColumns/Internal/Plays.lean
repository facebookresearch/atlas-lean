/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Step
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Counting over a whole play

A play that clears the board gives a sequence of states `Q 0, …, Q N`. The `m` white tiles of the
left base column go in `m` different clicks, and each of these clicks is charged to its own
gadget; so none of them takes two separators, and for every gadget the totals match at some time. As
long as the balancer is there, the clicked stacks then add up to `T, 2T, …`, which orders the items.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

open MetaMathlibExt.Complexity.NPComplete.Clickomania

/- The items `a` split into `m` consecutive blocks of total `T` each: `g i < m` is the block of item
`i`, and the blocks before `j` hold total `jT`. -/
def SumOrd (a : List ℕ) (T m : ℕ) : Prop :=
  ∃ g : ℕ → ℕ, (∀ i < a.length, g i < m) ∧
    ∀ j ≤ m, ∑ i ∈ (Finset.range a.length).filter (fun i => g i < j), a.getD i 0 = j * T

theorem Rst_eq (a : List ℕ) (P : Pc → Bool) :
    Rst a P = ∑ i ∈ Finset.range a.length, if P (.st i) then a.getD i 0 else 0 := by
  unfold Rst
  generalize a.length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem sum_eq_range (a : List ℕ) : a.sum = ∑ i ∈ Finset.range a.length, a.getD i 0 := by
  have := Rst_eq a fun _ => true
  simp only [↓reduceIte] at this
  rw [← this, Rst]
  simp only [↓reduceIte]
  rw [map_getD_range]

/- A sequence of states of a play. -/
structure Play (a : List ℕ) (T m N : ℕ) (Q : ℕ → Pc → Bool) (k : ℕ → ℕ) : Prop where
  start : ∀ x, Q 0 x = true
  k0 : k 0 = 2 * m
  step : ∀ t < N, Step a T m (Q t) (Q (t + 1)) (k t) (k (t + 1))
  hb : ∀ t ≤ N, Q t .b = true → k t = 2 * m
  hz : ∀ t ≤ N, Q t .z = true → Q t .b = true
  endc : ∀ j < m, Q N (.c j) = false
  ends : ∀ j < m, Q N (.s j) = false
  endst : ∀ i < a.length, 0 < a.getD i 0 → Q N (.st i) = false
  endz : Q N .z = false
  endk : k N = 0

namespace Play

variable {a : List ℕ} {T m N : ℕ} {Q : ℕ → Pc → Bool} {k : ℕ → ℕ}

/- Pieces never come back. -/
theorem mono (h : Play a T m N Q k) {x : Pc} {t t' : ℕ} (htt : t ≤ t') (ht : t' ≤ N)
    (hx : Q t' x = true) : Q t x = true := by
  induction t' with
  | zero => rwa [Nat.le_zero.1 htt]
  | succ s ih =>
    rcases Nat.lt_or_ge t (s + 1) with h1 | h1
    · exact ih (by omega) (by omega) ((h.step s (by omega)).mono x hx)
    · rwa [show t = s + 1 by omega]

theorem mono' (h : Play a T m N Q k) {x : Pc} {t t' : ℕ} (htt : t ≤ t') (ht : t' ≤ N)
    (hx : Q t x = false) : Q t' x = false := by
  cases hx' : Q t' x with
  | false => rfl
  | true => rw [h.mono htt ht hx'] at hx; exact hx

theorem anti (h : Play a T m N Q k) {t t' : ℕ} (htt : t ≤ t') (ht : t' ≤ N) : k t' ≤ k t := by
  induction t' with
  | zero => rw [Nat.le_zero.1 htt]
  | succ s ih =>
    rcases Nat.lt_or_ge t (s + 1) with h1 | h1
    · exact (h.step s (by omega)).le.trans (ih (by omega) (by omega))
    · rw [show t = s + 1 by omega]

/- The piece `x` goes at time `t`. -/
def Goes (Q : ℕ → Pc → Bool) (N : ℕ) (t : ℕ) (x : Pc) : Prop :=
  t < N ∧ Q t x = true ∧ Q (t + 1) x = false

theorem goes_unique (h : Play a T m N Q k) {x : Pc} {t t' : ℕ} (h1 : Goes Q N t x)
    (h2 : Goes Q N t' x) : t = t' := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  rcases Nat.lt_trichotomy t t' with h' | h' | h'
  · have := h.mono' (show t + 1 ≤ t' by omega) (by omega) a3
    rw [b2] at this; exact absurd this (by simp)
  · exact h'
  · have := h.mono' (show t' + 1 ≤ t by omega) (by omega) b3
    rw [a2] at this; exact absurd this (by simp)

/- A piece gone at time `t'` and present at time `t` goes in between. -/
theorem goes_between {x : Pc} {t t' : ℕ} (htt : t ≤ t') (ht : t' ≤ N)
    (h1 : Q t x = true) (h2 : Q t' x = false) : ∃ s, t ≤ s ∧ s < t' ∧ Goes Q N s x := by
  induction t' with
  | zero => rw [Nat.le_zero.1 htt, h2] at h1; exact absurd h1 (by simp)
  | succ s ih =>
    rcases Nat.lt_or_ge t (s + 1) with h' | h'
    · cases hs : Q s x with
      | true => exact ⟨s, by omega, by omega, by omega, hs, h2⟩
      | false =>
        obtain ⟨r, a1, a2, a3⟩ := ih (by omega) (by omega) hs
        exact ⟨r, a1, by omega, a3⟩
    · rw [show t = s + 1 by omega, h2] at h1; exact absurd h1 (by simp)

/- The time at which the left base goes from height `v + 1` to `v`. -/
theorem drop (h : Play a T m N Q k) {v : ℕ} (hv : v < 2 * m) :
    ∃ t < N, k t = v + 1 ∧ k (t + 1) = v := by
  have key : ∀ t ≤ N, k t ≤ v → ∃ s < t, k s = v + 1 ∧ k (s + 1) = v := fun t => by
    induction t with
    | zero => intro _ hk; rw [h.k0] at hk; omega
    | succ t ih =>
      intro ht hk
      rcases Nat.lt_or_ge v (k t) with h1 | h1
      · have := (h.step t (by omega)).ge
        exact ⟨t, by omega, by omega, by omega⟩
      · obtain ⟨s, hs, e⟩ := ih (by omega) h1
        exact ⟨s, by omega, e⟩
  obtain ⟨t, ht, e⟩ := key N le_rfl (by rw [h.endk]; omega)
  exact ⟨t, ht, e⟩

/- A click that takes a white tile of the left base column. -/
def Base (N : ℕ) (k : ℕ → ℕ) (t : ℕ) : Prop := t < N ∧ k (t + 1) < k t ∧ k t % 2 = 1

/- Such a click is charged to gadget `j`. -/
def Hit (Q : ℕ → Pc → Bool) (N t j : ℕ) : Prop :=
  Goes Q N t (.s j) ∨ (Goes Q N t (.c j) ∧ Q t (.s j) = false)

theorem hit_unique (h : Play a T m N Q k) {t t' j : ℕ} (hj : j < m) (hb : Base N k t)
    (hb' : Base N k t') (h1 : Hit Q N t j) (h2 : Hit Q N t' j) : t = t' := by
  have key : ∀ {t t'}, Base N k t → Base N k t' → Goes Q N t (.s j) →
      Goes Q N t' (.c j) → Q t' (.s j) = false → False := fun {t t'} hb hb' h1 h2 h3 => by
    have htt : t < t' := by
      by_contra hc
      have := h.mono' (show t' ≤ t by omega) (by have := hb.1; omega) h3
      rw [h1.2.1] at this; exact absurd this (by simp)
    have hc := h.mono (show t ≤ t' by omega) h2.1.le h2.2.1
    have := (h.step t hb.1).below hb.2.1 hb.2.2 j hj h1.2.1 h1.2.2 hc
    have := h.mono' (show t + 1 ≤ t' by omega) h2.1.le this
    rw [h2.2.1] at this; exact absurd this (by simp)
  rcases h1 with h1 | ⟨h1, e1⟩ <;> rcases h2 with h2 | ⟨h2, e2⟩
  · exact h.goes_unique h1 h2
  · exact (key hb hb' h1 h2 e2).elim
  · exact (key hb' hb h2 h1 e1).elim
  · exact h.goes_unique h1 h2

theorem hit_exists (h : Play a T m N Q k) {t : ℕ} (hb : Base N k t) : ∃ j < m, Hit Q N t j := by
  obtain ⟨j, hj, h1 | h1⟩ := (h.step t hb.1).unit hb.2.1 hb.2.2
  · exact ⟨j, hj, .inl ⟨hb.1, h1.1, h1.2⟩⟩
  · exact ⟨j, hj, .inr ⟨⟨hb.1, h1.1, h1.2.1⟩, h1.2.2⟩⟩

/- Every way to charge the `m` base clicks reaches every gadget. -/
theorem hit_surj (h : Play a T m N Q k) {bt : Fin m → ℕ} (hbt : ∀ i, Base N k (bt i))
    (hinj : Function.Injective bt) {φ : Fin m → Fin m} (hφ : ∀ i, Hit Q N (bt i) (φ i)) :
    Function.Surjective φ :=
  Finite.injective_iff_surjective.1 fun i i' e =>
    hinj (h.hit_unique (φ i).2 (hbt i) (hbt i') (hφ i) (by rw [e]; exact hφ i'))

/- The base clicks, in the order of the heights. -/
theorem base_times (h : Play a T m N Q k) : ∃ bt : Fin m → ℕ, (∀ i, Base N k (bt i)) ∧
    Function.Injective bt ∧ ∀ t, Base N k t → ∃ i, bt i = t := by
  have := fun i : Fin m => h.drop (v := 2 * i) (by have := i.2; omega)
  choose bt h1 h2 h3 using this
  refine ⟨bt, fun i => ⟨h1 i, by rw [h2, h3]; omega, by rw [h2]; omega⟩, fun i i' e => ?_,
    fun t ht => ?_⟩
  · have := h2 i
    rw [e, h2 i'] at this
    exact Fin.ext (by omega)
  · obtain ⟨b1, b2, b3⟩ := ht
    have b4 := h.anti (Nat.zero_le t) b1.le
    rw [h.k0] at b4
    have b5 := (h.step t b1).ge
    refine ⟨⟨k t / 2, by omega⟩, ?_⟩
    have e1 := h2 ⟨k t / 2, by omega⟩
    have e2 := h3 ⟨k t / 2, by omega⟩
    have e3 := h1 ⟨k t / 2, by omega⟩
    simp only at e1 e2 e3
    rcases Nat.lt_trichotomy (bt ⟨k t / 2, by omega⟩) t with h' | h' | h'
    · have := h.anti (show bt ⟨k t / 2, by omega⟩ + 1 ≤ t by omega) b1.le
      omega
    · exact h'
    · have := h.anti (show t + 1 ≤ bt ⟨k t / 2, by omega⟩ by omega) e3.le
      omega

/- Every gadget is charged by some base click. -/
theorem cover (h : Play a T m N Q k) {j : ℕ} (hj : j < m) : ∃ t, Base N k t ∧ Hit Q N t j := by
  obtain ⟨bt, h1, h2, -⟩ := h.base_times
  have := fun i => h.hit_exists (h1 i)
  choose φ hφ1 hφ2 using this
  obtain ⟨i, hi⟩ := h.hit_surj h1 h2 (φ := fun i => ⟨φ i, hφ1 i⟩) hφ2 ⟨j, hj⟩
  simp only [Fin.mk.injEq] at hi
  exact ⟨bt i, h1 i, hi ▸ hφ2 i⟩

/- A base click takes at most one separator. -/
theorem one_sep (h : Play a T m N Q k) {t j j' : ℕ} (hj : j < m) (hj' : j' < m) (ht : Base N k t)
    (h1 : Goes Q N t (.s j)) (h2 : Goes Q N t (.s j')) : j = j' := by
  classical
  by_contra hne
  obtain ⟨bt, b1, b2, b3⟩ := h.base_times
  have := fun i => h.hit_exists (b1 i)
  choose φ hφ1 hφ2 using this
  obtain ⟨i0, rfl⟩ := b3 t ht
  obtain ⟨i, hi⟩ := h.hit_surj b1 b2
    (φ := fun i => if i = i0 then ⟨j, hj⟩ else ⟨φ i, hφ1 i⟩) (fun i => by
      by_cases hi : i = i0
      · subst hi; simp only [↓reduceIte]; exact .inl h1
      · simp only [hi, ↓reduceIte]; exact hφ2 i) ⟨j', hj'⟩
  by_cases hi0 : i = i0
  · simp only [hi0, ↓reduceIte, Fin.mk.injEq] at hi; exact hne hi
  · simp only [hi0, ↓reduceIte, Fin.mk.injEq] at hi
    exact hi0 (b2 (h.hit_unique hj' (b1 i) (b1 i0) (hi ▸ hφ2 i) (.inl h2)))

/- **Certificates.** At some time the unit below gadget `j`, its whites and its separator are all
there and the totals match. -/
theorem cert (h : Play a T m N Q k) {j : ℕ} (hj : j < m) : ∃ t < N, Q t (sep j) = true ∧
    Q t (.c j) = true ∧ Q t (.s j) = true ∧ Cert a T (Q t) j := by
  -- the first click that takes one of the three
  have key : ∀ t ≤ N, (Q t (sep j) = false ∨ Q t (.c j) = false ∨ Q t (.s j) = false) →
      ∃ s < t, (Q s (sep j) = true ∧ Q s (.c j) = true ∧ Q s (.s j) = true) ∧
        (Q (s + 1) (sep j) = false ∨ Q (s + 1) (.c j) = false ∨ Q (s + 1) (.s j) = false) := by
    intro t
    induction t with
    | zero => intro _ hc; simp [h.start] at hc
    | succ t ih =>
      intro ht hc
      by_cases hall : Q t (sep j) = true ∧ Q t (.c j) = true ∧ Q t (.s j) = true
      · exact ⟨t, by omega, hall, hc⟩
      · obtain ⟨s, hs, e⟩ := ih (by omega) (by
          by_contra hno
          simp only [not_or, Bool.not_eq_false] at hno
          exact hall hno)
        exact ⟨s, by omega, e⟩
  obtain ⟨t, ht, ⟨p1, p2, p3⟩, hc⟩ := key N le_rfl (.inr (.inl (h.endc j hj)))
  refine ⟨t, ht, p1, p2, p3, ?_⟩
  have st := h.step t ht
  by_cases e1 : Q (t + 1) (sep j) = Q (t + 1) (.c j)
  · by_cases e2 : Q (t + 1) (.c j) = Q (t + 1) (.s j)
    · -- all three go at once
      exfalso
      have g1 : Q (t + 1) (.c j) = false := by
        rcases hc with hc | hc | hc
        · rw [← e1]; exact hc
        · exact hc
        · rw [e2]; exact hc
      have gs : Goes Q N t (.s j) := ⟨ht, p3, e2 ▸ g1⟩
      have gsep : Goes Q N t (sep j) := ⟨ht, p1, e1 ▸ g1⟩
      obtain ⟨t1, hb, h1 | ⟨h1, h2⟩⟩ := h.cover hj
      · obtain rfl := h.goes_unique h1 gs
        rcases j with _ | j
        · have := h.hb t1 ht.le (h.hz t1 ht.le p1)
          have := hb.2.2
          omega
        · have := h.one_sep (show j < m by omega) hj hb gsep gs
          omega
      · have : t1 < N := hb.1
        have g : Goes Q N t (.c j) := ⟨ht, p2, g1⟩
        obtain rfl := h.goes_unique h1 g
        rw [p3] at h2; exact absurd h2 (by simp)
    · exact st.upper j hj p2 p3 e2
  · exact st.lower j hj p1 p2 e1

/- Fewer pieces, smaller totals. -/
theorem Rst_mono {P P' : Pc → Bool} (h : ∀ i < a.length, P' (.st i) = true → P (.st i) = true) :
    Rst a P' ≤ Rst a P := by
  rw [Rst_eq, Rst_eq]
  refine Finset.sum_le_sum fun i hi => ?_
  have := h i (Finset.mem_range.1 hi)
  split_ifs with h1 h2 <;> first | omega | exact absurd (this h1) h2

theorem Nsep_mono {P P' : Pc → Bool} (h : ∀ i, P' (.s i) = true → P (.s i) = true) (j : ℕ) :
    Nsep P' j ≤ Nsep P j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Nsep_succ, Nsep_succ]
    have := h j
    split_ifs with h1 h2 <;> first | omega | exact absurd (this h1) h2

theorem Nsep_full {P : Pc → Bool} {j : ℕ} (h : ∀ i < j, P (.s i) = true) : Nsep P j = j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nsep_succ, ih fun i hi => h i (by omega), ite_eq_left (h j (by omega))]

/- When the unit below gadget `j` is there, matching totals mean that the balancer is still there.
-/
theorem cert_b {P : Pc → Bool} (hT : 0 < T) {j : ℕ} (hs : P (sep j) = true) (hc : Cert a T P j) :
    P .b = true ∧ (if P .z then T else 0) + Rst a P + T * Nsep P j = a.sum := by
  unfold Cert at hc
  have hpos : 0 < (if P .z then T else 0) + Rst a P + T * Nsep P j := by
    rcases j with _ | j
    · rw [ite_eq_left (show P .z = true from hs)]; omega
    · rw [Nsep_succ, ite_eq_left (show P (.s j) = true from hs), mul_add, mul_one]; omega
  cases hb : P .b with
  | true => rw [hb, ite_eq_left rfl] at hc; exact ⟨rfl, hc⟩
  | false => rw [hb] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc hpos; omega

/- As long as the balancer is there, no separator but possibly the last one goes. -/
theorem no_waste (h : Play a T m N Q k) (hT : 0 < T) {j t : ℕ} (hj : j + 1 < m)
    (hb : Q t .b = true) (hg : Goes Q N t (.s j)) : False := by
  have ht := hg.1
  obtain ⟨t1, hb1, h1 | ⟨h1, h2⟩⟩ := h.cover (show j < m by omega)
  · obtain rfl := h.goes_unique h1 hg
    have := h.hb t1 ht.le hb
    have := hb1.2.2
    omega
  · have htt : t < t1 := by
      by_contra hc
      have := h.mono' (show t1 ≤ t by omega) ht.le h2
      rw [hg.2.1] at this; exact absurd this (by simp)
    have c1 := h.mono (show t + 1 ≤ t1 by omega) h1.1.le h1.2.1
    have c0 := h.mono (show t ≤ t1 by omega) h1.1.le h1.2.1
    have ce := (h.step t ht).upper j (by omega) c0 hg.2.1 (by rw [c1, hg.2.2]; simp)
    unfold Cert at ce
    rw [ite_eq_left hb] at ce
    obtain ⟨t2, ht2, p1, -, -, ce2⟩ := h.cert hj
    have p1' : Q t2 (.s j) = true := p1
    have h21 : t2 ≤ t := by
      by_contra hc
      have := h.mono' (show t + 1 ≤ t2 by omega) ht2.le hg.2.2
      rw [p1'] at this; exact absurd this (by simp)
    obtain ⟨-, e2⟩ := cert_b hT p1 ce2
    rw [Nsep_succ, ite_eq_left p1'] at e2
    have r1 := Rst_mono (a := a) (P := Q t2) (P' := Q t) fun i _ hi => h.mono h21 ht.le hi
    have r2 := Nat.mul_le_mul_left T
      (Nsep_mono (P := Q t2) (P' := Q t) (fun i hi => h.mono h21 ht.le hi) j)
    have r3 : (if Q t .z = true then T else 0) ≤ if Q t2 .z = true then T else 0 := by
      split_ifs with h3 h4
      · exact le_rfl
      · exact absurd (h.mono h21 ht.le h3) h4
      · exact Nat.zero_le _
      · exact le_rfl
    rw [mul_add] at e2
    omega

theorem sep_stays (h : Play a T m N Q k) (hT : 0 < T) {j t : ℕ} (hj : j + 1 < m) (ht : t ≤ N)
    (hb : Q t .b = true) : Q t (.s j) = true := by
  cases hs : Q t (.s j) with
  | true => rfl
  | false =>
    obtain ⟨s, -, h2, h3⟩ := goes_between (Nat.zero_le t) ht (h.start _) hs
    exact (h.no_waste hT hj (h.mono h2.le ht hb) h3).elim

/- Once the white input unit is gone, the stacks go all at once. -/
theorem Rst_after (h : Play a T m N Q k) (hpos : ∀ i < a.length, 0 < a.getD i 0) {t t' : ℕ}
    (htt : t ≤ t') (ht : t' ≤ N) (hz : Q t .z = false) (hlt : Rst a (Q t') < Rst a (Q t)) :
    Rst a (Q t') = 0 := by
  have : ∃ i < a.length, Q t (.st i) = true ∧ Q t' (.st i) = false := by
    by_contra hno
    push Not at hno
    have := Rst_mono (a := a) (P := Q t') (P' := Q t) fun i hi hs => by
      simpa using hno i hi hs
    omega
  obtain ⟨i, hi, h1, h2⟩ := this
  obtain ⟨s, a1, a2, g⟩ := goes_between htt ht h1 h2
  have hzs := h.mono' a1 (by omega) hz
  rw [Rst_eq]
  refine Finset.sum_eq_zero fun i' hi' => ?_
  have hi' := Finset.mem_range.1 hi'
  have := (h.step s g.1).st_all hzs i hi i' hi' g.2.1 g.2.2 (hpos i hi) (hpos i' hi')
  rw [ite_eq_right (by rw [h.mono' (show s + 1 ≤ t' by omega) ht this]; simp)]

/- **From a play to an order of the items.** -/
theorem sumOrd (h : Play a T m N Q k) (hm : 0 < m) (hT : 0 < T) (hS : a.sum = m * T)
    (hpos : ∀ x ∈ a, 1 ≤ x) : SumOrd a T m := by
  have hpos' : ∀ i < a.length, 0 < a.getD i 0 := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact hpos _ (List.getElem_mem hi)
  have := fun j : Fin m => h.cert j.2
  choose tc h1 h2 h3 h4 h5 using this
  -- the totals at the certificate times
  have e1 : ∀ j : Fin m, Q (tc j) .b = true ∧
      (if Q (tc j) .z then T else 0) + Rst a (Q (tc j)) + T * j = a.sum := fun j => by
    obtain ⟨b1, b2⟩ := cert_b hT (h2 j) (h5 j)
    rw [Nsep_full fun i hi => h.sep_stays hT (by have := j.2; omega) (h1 j).le b1] at b2
    exact ⟨b1, b2⟩
  have hRm : ∀ {t t'}, t ≤ t' → t' ≤ N → Rst a (Q t') ≤ Rst a (Q t) := fun htt ht =>
    Rst_mono fun i _ hi => h.mono htt ht hi
  have mulS : ∀ i : ℕ, T * (i + 1) = T * i + T := fun i => by ring
  -- all but the last certificate come before the white input unit goes
  have e2 : ∀ j : Fin m, (j : ℕ) + 1 < m → Q (tc j) .z = true := fun j hj => by
    by_contra hz
    simp only [Bool.not_eq_true] at hz
    have c1 := (e1 j).2
    have c2 := (e1 ⟨j + 1, hj⟩).2
    rw [ite_eq_right (by simp [hz])] at c1
    simp only [mulS] at c2
    have d1 := (h1 j).le
    have d2 := (h1 ⟨j + 1, hj⟩).le
    rcases Nat.le_total (tc j) (tc ⟨j + 1, hj⟩) with hle | hle
    · have hz' := h.mono' hle d2 hz
      rw [ite_eq_right (by simp [hz'])] at c2
      have := h.Rst_after hpos' hle d2 hz (by omega)
      have hlast : T * j + T = m * T := by omega
      have : (j + 1) * T < m * T := Nat.mul_lt_mul_of_pos_right hj hT
      have : (j + 1 : ℕ) * T = T * j + T := by ring
      omega
    · have := hRm hle d1
      split_ifs at c2 <;> omega
  have e3 : ∀ j : Fin m, (j : ℕ) + 1 < m → Rst a (Q (tc j)) + T * (j + 1) = a.sum := fun j hj => by
    have := (e1 j).2
    rw [ite_eq_left (e2 j hj)] at this
    rw [mulS]; omega
  -- the certificate times come in the order of the gadgets
  have e4 : ∀ j j' : Fin m, j ≤ j' → (j' : ℕ) + 1 < m → tc j ≤ tc j' := fun j j' hjj hj' => by
    by_contra hc
    have c1 := e3 j (by have : (j : ℕ) ≤ j' := hjj; omega)
    have c2 := e3 j' hj'
    have := hRm (show tc j' ≤ tc j by omega) (h1 j).le
    rcases Nat.lt_or_ge j j' with h' | h'
    · have : T * (j + 1 : ℕ) + T ≤ T * (j' + 1) := by
        rw [← mulS]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    · have : j = j' := le_antisymm hjj h'
      subst this
      exact hc le_rfl
  -- the block of an item: the number of certificates at which it is still there
  let present : ℕ → ℕ → Prop := fun i j => ∃ hj : j + 1 < m, Q (tc ⟨j, by omega⟩) (.st i) = true
  classical
  let g : ℕ → ℕ := fun i => ((Finset.range (m - 1)).filter (present i)).card
  have hg : ∀ i, g i < m := fun i => by
    have : g i ≤ (Finset.range (m - 1)).card := Finset.card_filter_le _ _
    rw [Finset.card_range] at this
    omega
  refine ⟨g, fun i _ => hg i, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [Finset.filter_false_of_mem fun i _ => Nat.not_lt_zero _]; simp
  rcases Nat.eq_or_lt_of_le hj with rfl | hjm
  · rw [Finset.filter_true_of_mem fun i _ => hg i, ← sum_eq_range, hS]
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hiff : ∀ i, g i < j + 1 ↔ Q (tc ⟨j, by omega⟩) (.st i) = false := fun i => by
    constructor
    · intro hlt
      by_contra hp
      simp only [Bool.not_eq_false] at hp
      have : Finset.range (j + 1) ⊆ (Finset.range (m - 1)).filter (present i) := fun j' hj' => by
        have hj' := Finset.mem_range.1 hj'
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, ?_⟩
        exact h.mono
          (e4 ⟨j', by omega⟩ ⟨j, by omega⟩ (Fin.mk_le_mk.2 (by omega)) (by simpa using hjm))
          (h1 _).le hp
      have := Finset.card_le_card this
      rw [Finset.card_range] at this
      exact absurd hlt (by simp only [g]; omega)
    · intro hp
      have : (Finset.range (m - 1)).filter (present i) ⊆ Finset.range j := fun j' hj' => by
        obtain ⟨-, hj2, hq⟩ := Finset.mem_filter.1 hj'
        refine Finset.mem_range.2 ?_
        by_contra hc
        have := h.mono'
          (e4 ⟨j, by omega⟩ ⟨j', by omega⟩ (Fin.mk_le_mk.2 (by omega)) (by simpa using hj2))
          (h1 _).le hp
        rw [hq] at this; exact absurd this (by simp)
      have := Finset.card_le_card this
      rw [Finset.card_range] at this
      simp only [g]; omega
  have c := e3 ⟨j, by omega⟩ (by simpa using hjm)
  rw [Finset.filter_congr fun i _ => hiff i, Finset.sum_filter]
  rw [Rst_eq, sum_eq_range] at c
  have split : ∑ i ∈ Finset.range a.length, a.getD i 0 =
      ∑ i ∈ Finset.range a.length, (if Q (tc ⟨j, by omega⟩) (.st i) then a.getD i 0 else 0) +
      ∑ i ∈ Finset.range a.length,
        (if Q (tc ⟨j, by omega⟩) (.st i) = false then a.getD i 0 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases Q (tc ⟨j, by omega⟩) (.st i) <;> simp
  simp only at c
  rw [Nat.mul_comm]
  omega

end Play

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
