/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.StrongInequivalenceOfIanovSchemesDefs
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Foundations.Semantics.LTS.LoopFreePaths
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Fintype.Card

/-!
# Strong inequivalence of Ianov schemes belongs to NP

A certificate follows a designated scheme to a halt. The other scheme is tracked only as long
as it makes the same assignments. Each round uses one predicate valuation for both schemes and
runs their tests up to the next assignment, halt, or test-only loop.
There are at most `S.length * (T.length + 1)` rounds needed for this orientation.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceOfIanovSchemes

open Function

local notation "SchemeInstance" => StrongInequivalenceOfIanovSchemesInstance

private def IsTest (S : IanovScheme) (c : ℕ) : Prop :=
  ∃ r j k, S[c]? = some (1, r, j, k)

private def jump (S : IanovScheme) (u : ℕ → Bool) (c : ℕ) : ℕ :=
  match S[c]? with
  | some (1, r, j, k) => if u r then j - 1 else k - 1
  | _ => c

private theorem jump_test {S : IanovScheme} {u : ℕ → Bool} {c : ℕ}
    (h : IsTest S c) {D : Type} (F : ℕ → D → D) (P : ℕ → D → Bool) (x : D)
    (hu : ∀ r, (∃ j k, S[c]? = some (1, r, j, k)) → u r = P r x) :
    step S F P (c, x) = (jump S u c, x) := by
  obtain ⟨r, j, k, h⟩ := h
  simp [step, jump, h, hu r ⟨j, k, h⟩]

private theorem jump_fixed {S : IanovScheme} {u : ℕ → Bool} {c : ℕ}
    (h : ¬ IsTest S c) : jump S u c = c := by
  unfold jump
  split
  · exact (h ⟨_, _, _, by assumption⟩).elim
  · rfl

private theorem jump_lt {a b : ℕ} {S : IanovScheme} (hs : IsScheme a b S)
    (u : ℕ → Bool) {c : ℕ} (hc : c < S.length) : jump S u c < S.length := by
  rcases hs.2 c hc with ⟨r, -, h, -⟩ | ⟨r, -, j, k, h, hj, hj', hk, hk'⟩ | h
  · simpa [jump, h] using hc
  · simp only [jump, h]
    split <;> omega
  · simpa [jump, h] using hc

private theorem iterate_jump_lt {a b : ℕ} {S : IanovScheme} (hs : IsScheme a b S)
    (u : ℕ → Bool) {c : ℕ} (hc : c < S.length) (n : ℕ) :
    (jump S u)^[n] c < S.length := by
  induction n with
  | zero => exact hc
  | succ n ih => rw [iterate_succ_apply']; exact jump_lt hs u ih

private theorem first_event_le {a b : ℕ} {S : IanovScheme} (hs : IsScheme a b S)
    (u : ℕ → Bool) {c : ℕ} (hc : c < S.length)
    {n : ℕ} (hn : ¬ IsTest S ((jump S u)^[n] c))
    (hprior : ∀ j < n, IsTest S ((jump S u)^[j] c)) : n < S.length := by
  let f (i : Fin (n + 1)) : Fin S.length :=
    ⟨(jump S u)^[i.val] c, iterate_jump_lt hs u hc i.val⟩
  have ordered {i j : ℕ} (hij : i < j) (hj : j ≤ n)
      (he : (jump S u)^[i] c = (jump S u)^[j] c) : False := by
    have hh : (jump S u)^[i + (n - j)] c = (jump S u)^[j + (n - j)] c := by
      simpa only [Nat.add_comm _ (n - j), iterate_add_apply] using
        congrArg ((jump S u)^[n - j]) he
    rw [Nat.add_sub_of_le hj] at hh
    exact hn (hh ▸ hprior _ (by omega))
  have hi : Injective f := by
    intro i j h
    have hv := congrArg Fin.val h
    rcases lt_trichotomy i.val j.val with hlt | he | hgt
    · exact (ordered hlt (by omega) hv).elim
    · exact Fin.ext he
    · exact (ordered hgt (by omega) hv.symm).elim
  simpa using Fintype.card_le_of_injective f hi

private inductive Outcome where
  | assign (r next : ℕ)
  | halt
  | loop
  deriving DecidableEq

private def outcome (S : IanovScheme) (c : ℕ) : Outcome :=
  match S[c]? with
  | some (0, r, _, _) => .assign r (c + 1)
  | some (2, 0, 0, 0) => .halt
  | _ => .loop

private def round (S : IanovScheme) (u : ℕ → Bool) (c : ℕ) : Outcome :=
  outcome S ((jump S u)^[S.length] c)

private def HaltAt {D : Type} (S : IanovScheme) (F : ℕ → D → D) (P : ℕ → D → Bool)
    (cx : ℕ × D) (v : D) (n : ℕ) : Prop :=
  S[((step S F P)^[n] cx).1]? = some (2, 0, 0, 0) ∧ ((step S F P)^[n] cx).2 = v

private abbrev HaltsFrom {D : Type} (S : IanovScheme) (F : ℕ → D → D) (P : ℕ → D → Bool)
    (cx : ℕ × D) (v : D) : Prop :=
  ∃ n, HaltAt S F P cx v n

private theorem halt_fixed {D : Type} {S : IanovScheme} {F : ℕ → D → D}
    {P : ℕ → D → Bool} {c : ℕ} {x : D} (h : S[c]? = some (2, 0, 0, 0)) (n : ℕ) :
    (step S F P)^[n] (c, x) = (c, x) := by
  apply iterate_fixed
  simp [step, h]

private theorem iterate_tests {D : Type} {S : IanovScheme} {F : ℕ → D → D}
    {P : ℕ → D → Bool} {x : D} {u : ℕ → Bool} {c : ℕ}
    (hu : ∀ (r j k d : ℕ), S[d]? = some (1, r, j, k) → u r = P r x)
    {n : ℕ} (h : ∀ j < n, IsTest S ((jump S u)^[j] c)) :
    (step S F P)^[n] (c, x) = ((jump S u)^[n] c, x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih (fun j hj => h j (by omega))]
    exact jump_test (h n (by omega)) F P x fun r ⟨j, k, hj⟩ => hu r j k _ hj

private theorem no_event_of_round_loop {a b : ℕ} {S : IanovScheme} (hs : IsScheme a b S)
    {u : ℕ → Bool} {c : ℕ} (hc : c < S.length)
    (hloop : round S u c = .loop) (n : ℕ) : IsTest S ((jump S u)^[n] c) := by
  classical
  by_contra hn
  have hex : ∃ j, ¬ IsTest S ((jump S u)^[j] c) := ⟨n, hn⟩
  let m := Nat.find hex
  have hm : ¬ IsTest S ((jump S u)^[m] c) := Nat.find_spec hex
  have hprev (j : ℕ) (hj : j < m) : IsTest S ((jump S u)^[j] c) := by
    by_contra h; exact (Nat.find_min' hex h).not_gt hj
  have hb := first_event_le hs u hc hm hprev
  have he : (jump S u)^[S.length] c = (jump S u)^[m] c := by
    rw [← Nat.sub_add_cancel hb.le, iterate_add_apply]
    exact iterate_fixed (jump_fixed hm) _
  unfold round at hloop
  rw [he] at hloop
  rcases hs.2 _ (iterate_jump_lt hs u hc m) with
    ⟨r, -, h, -⟩ | ⟨r, -, j, k, h, -⟩ | h
  · simp [outcome, h] at hloop
  · exact hm ⟨r, j, k, h⟩
  · simp [outcome, h] at hloop

private theorem event_of_round {a b : ℕ} {S : IanovScheme} (hs : IsScheme a b S)
    {u : ℕ → Bool} {c : ℕ} (hc : c < S.length)
    (h : round S u c ≠ .loop) :
    ∃ m, (∀ j < m, IsTest S ((jump S u)^[j] c)) ∧
      outcome S ((jump S u)^[m] c) = round S u c := by
  classical
  have hex : ∃ j, ¬ IsTest S ((jump S u)^[j] c) := by
    refine ⟨S.length, ?_⟩
    rintro ⟨r, j, k, ht⟩
    exact h (by simp [round, outcome, ht])
  have hm := Nat.find_spec hex
  have hprev (j : ℕ) (hj : j < Nat.find hex) : IsTest S ((jump S u)^[j] c) := by
    by_contra hn; exact (Nat.find_min' hex hn).not_gt hj
  have hb := first_event_le hs u hc hm hprev
  have he : (jump S u)^[S.length] c = (jump S u)^[Nat.find hex] c := by
    rw [← Nat.sub_add_cancel hb.le, iterate_add_apply]
    exact iterate_fixed (jump_fixed hm) _
  exact ⟨Nat.find hex, hprev, by rw [round, he]⟩

private theorem outcome_halt {S : IanovScheme} {c : ℕ} (h : outcome S c = .halt) :
    S[c]? = some (2, 0, 0, 0) := by
  unfold outcome at h
  split at h <;> simp_all

private theorem outcome_assign {S : IanovScheme} {c r d : ℕ}
    (h : outcome S c = .assign r d) :
    (∃ j k, S[c]? = some (0, r, j, k)) ∧ d = c + 1 := by
  unfold outcome at h
  split at h <;> simp_all

private theorem round_assign_lt {a b : ℕ} {S : IanovScheme} (hs : IsScheme a b S)
    {u : ℕ → Bool} {c r d : ℕ} (hc : c < S.length)
    (h : round S u c = .assign r d) : d < S.length := by
  obtain ⟨⟨j, k, hh⟩, hd⟩ := outcome_assign h
  rcases hs.2 _ (iterate_jump_lt hs u hc S.length) with
    ⟨r', -, h', hb⟩ | ⟨r', -, j', k', h', -⟩ | h'
  · rwa [hd]
  · rw [hh] at h'; simp at h'
  · rw [hh] at h'; simp at h'

private theorem haltAt_of_event_halt {a b : ℕ} {S : IanovScheme} (hs : IsScheme a b S)
    {D : Type} {F : ℕ → D → D} {P : ℕ → D → Bool} {c : ℕ} {x v : D} {u : ℕ → Bool}
    (hc : c < S.length) (hu : ∀ (r j k d : ℕ), S[d]? = some (1, r, j, k) → u r = P r x)
    (hr : round S u c = .halt) :
    HaltsFrom S F P (c, x) v ↔ x = v := by
  obtain ⟨m, hprev, he⟩ := event_of_round hs hc (u := u) (by simp [hr])
  have hi := iterate_tests (F := F) hu hprev
  have hh := outcome_halt (he.trans hr)
  refine ⟨?_, fun h => ⟨m, by simpa [HaltAt, hi, hh] using h⟩⟩
  rintro ⟨n, hn⟩
  by_cases hnm : n < m
  · have htest := hprev n hnm
    have hj := iterate_tests (F := F) hu (fun j hj => hprev j (hj.trans hnm))
    rcases htest with ⟨r, j, k, ht⟩
    simp [HaltAt, hj, ht] at hn
  · have hf : (step S F P)^[n] (c, x) = ((jump S u)^[m] c, x) := by
      rw [← Nat.sub_add_cancel (Nat.le_of_not_gt hnm), iterate_add_apply, hi, halt_fixed hh]
    exact (by simpa [HaltAt, hf, hh] using hn)

private theorem haltAt_of_event_assign {a b : ℕ} {S : IanovScheme} (hs : IsScheme a b S)
    {D : Type} {F : ℕ → D → D} {P : ℕ → D → Bool} {c r d : ℕ} {x : D} {u : ℕ → Bool}
    (hc : c < S.length) (hu : ∀ (r j k d : ℕ), S[d]? = some (1, r, j, k) → u r = P r x)
    (hr : round S u c = .assign r d) :
    ∃ m, (step S F P)^[m + 1] (c, x) = (d, F r x) ∧
      ∀ v n, HaltAt S F P (c, x) v n →
        ∃ k < n, HaltAt S F P (d, F r x) v k := by
  obtain ⟨m, hprev, he⟩ := event_of_round hs hc (u := u) (by simp [hr])
  obtain ⟨⟨j, k, hh⟩, hd⟩ := outcome_assign (he.trans hr)
  have hi := iterate_tests (F := F) hu hprev
  have heq : (step S F P)^[m + 1] (c, x) = (d, F r x) := by
    rw [iterate_succ_apply', hi]
    simp [step, hh, hd]
  refine ⟨m, heq, ?_⟩
  intro v n hn
  by_cases hle : m + 1 ≤ n
  · refine ⟨n - (m + 1), by omega, ?_⟩
    unfold HaltAt at hn ⊢
    rwa [← Nat.sub_add_cancel hle, iterate_add_apply, heq] at hn
  · rcases Nat.eq_or_lt_of_le (show n ≤ m by omega) with rfl | hlt
    · simp [HaltAt, hi, hh] at hn
    · have hj := iterate_tests (F := F) hu (fun p hp => hprev p (hp.trans hlt))
      obtain ⟨q, j', k', ht⟩ := hprev n hlt
      simp [HaltAt, hj, ht] at hn

private theorem no_halt_of_event_loop {a b : ℕ} {S : IanovScheme} (hs : IsScheme a b S)
    {D : Type} {F : ℕ → D → D} {P : ℕ → D → Bool} {c : ℕ} {x v : D} {u : ℕ → Bool}
    (hc : c < S.length) (hu : ∀ (r j k d : ℕ), S[d]? = some (1, r, j, k) → u r = P r x)
    (hr : round S u c = .loop) : ¬ HaltsFrom S F P (c, x) v := by
  rintro ⟨n, hn⟩
  have hi := iterate_tests (F := F) (n := n) hu (fun j _ => no_event_of_round_loop hs hc hr j)
  obtain ⟨r, j, k, ht⟩ := no_event_of_round_loop hs hc hr n
  simp [HaltAt, hi, ht] at hn

private abbrev PC := ℕ × Option ℕ
private abbrev Label := ℕ × (ℕ → Bool)

private def follow (T : IanovScheme) (u : ℕ → Bool) (r : ℕ) (d : Option ℕ) : Option ℕ :=
  d.bind fun c =>
    match round T u c with
    | .assign s e => if s = r then some e else none
    | _ => none

private def ValidPC (S T : IanovScheme) (p : PC) : Prop :=
  p.1 < S.length ∧ ∀ d, p.2 = some d → d < T.length

private def Advance (S T : IanovScheme) (p : PC) (l : Label) (q : PC) : Prop :=
  round S l.2 p.1 = .assign l.1 q.1 ∧ q.2 = follow T l.2 l.1 p.2

private def Accept (S T : IanovScheme) (p : PC) (u : ℕ → Bool) : Prop :=
  round S u p.1 = .halt ∧ ∀ c, p.2 = some c → round T u c ≠ .halt

private theorem follow_lt {a b : ℕ} {T : IanovScheme} (ht : IsScheme a b T)
    {u : ℕ → Bool} {r : ℕ} {d : Option ℕ} {e : ℕ}
    (hd : ∀ p, d = some p → p < T.length) (he : follow T u r d = some e) : e < T.length := by
  cases d with
  | none => simp [follow] at he
  | some p =>
    cases h : round T u p with
    | halt | loop => simp [follow, h] at he
    | assign s q =>
      by_cases hsr : s = r
      · simp only [follow, Option.bind_some, h, hsr, ite_true, Option.some.injEq] at he
        exact he ▸ round_assign_lt ht (hd p rfl) h
      · simp [follow, h, hsr] at he

private def System (S T : IanovScheme) : Cslib.LTS PC Label where
  Tr p l q := ValidPC S T p ∧ Advance S T p l q ∧ ValidPC S T q

private theorem reaches_accept {a b : ℕ} {S T : IanovScheme}
    (hs : IsScheme a b S) (ht : IsScheme a b T)
    {D : Type} (F : ℕ → D → D) (P : ℕ → D → Bool) (v : D)
    (n : ℕ) (p : PC) (x : D) (hp : ValidPC S T p)
    (hh : HaltAt S F P (p.1, x) v n)
    (hn : ∀ d, p.2 = some d → ¬ HaltsFrom T F P (d, x) v) :
    ∃ q, (System S T).CanReach p q ∧ ValidPC S T q ∧ ∃ u, Accept S T q u := by
  induction n using Nat.strong_induction_on generalizing p x with
  | ind n ih =>
    let u : ℕ → Bool := fun r => P r x
    cases h : round S u p.1 with
    | loop =>
      exact (no_halt_of_event_loop (F := F) (P := P) hs hp.1
        (fun _ _ _ _ _ => rfl) h ⟨n, hh⟩).elim
    | halt =>
      have hx := (haltAt_of_event_halt (F := F) (P := P) hs hp.1
        (fun _ _ _ _ _ => rfl) h).mp ⟨n, hh⟩
      refine ⟨p, ⟨[], .refl⟩, hp, u, h, fun d hd he => hn d hd ?_⟩
      exact (haltAt_of_event_halt ht (hp.2 d hd) (fun _ _ _ _ _ => rfl) he).mpr hx
    | assign r e =>
      let q : PC := (e, follow T u r p.2)
      have hq : ValidPC S T q :=
        ⟨round_assign_lt hs hp.1 h, fun _ he => follow_lt ht hp.2 he⟩
      obtain ⟨_, _, hex⟩ := haltAt_of_event_assign (F := F) (P := P) hs hp.1
        (x := x) (fun _ _ _ _ _ => rfl) h
      obtain ⟨k, hk, hh'⟩ := hex v n hh
      have hn' (d : ℕ) (hd : q.2 = some d) : ¬ HaltsFrom T F P (d, F r x) v := by
        cases hpc : p.2 with
        | none => simp [q, follow, hpc] at hd
        | some c =>
          cases ht' : round T u c with
          | halt | loop => simp [q, follow, hpc, ht'] at hd
          | assign s f =>
            by_cases hsr : s = r
            · subst s
              have hf : follow T u r p.2 = some f := by simp [follow, hpc, ht']
              change follow T u r p.2 = some d at hd
              rw [hf] at hd
              have he := Option.some.inj hd
              subst d
              obtain ⟨j, hj, _⟩ :=
                haltAt_of_event_assign (F := F) (P := P) ht (hp.2 c hpc)
                  (x := x) (fun _ _ _ _ _ => rfl) ht'
              rintro ⟨m, hm⟩
              apply hn c hpc
              exact ⟨m + (j + 1), by simpa only [HaltAt, iterate_add_apply, hj] using hm⟩
            · simp [q, follow, hpc, ht', hsr] at hd
      obtain ⟨z, hz, hz', u', hu'⟩ := ih k hk q (F r x) hq hh' hn'
      obtain ⟨ls, hls⟩ := hz
      exact ⟨z, ⟨(r, u) :: ls, .stepL ⟨hp, ⟨h, rfl⟩, hq⟩ hls⟩, hz', u', hu'⟩

private theorem valid_start {a b : ℕ} {S T : IanovScheme}
    (hs : IsScheme a b S) (ht : IsScheme a b T) : ValidPC S T (0, some 0) := by
  have hS := List.length_pos_iff.mpr hs.1
  have hT := List.length_pos_iff.mpr ht.1
  exact ⟨hS, fun _ h => Option.some.inj h ▸ hT⟩

private theorem shortest_accept {S T : IanovScheme} {p : PC}
    (hp : ValidPC S T p)
    (h : ∃ q, (System S T).CanReach p q ∧ ValidPC S T q ∧ ∃ u, Accept S T q u) :
    ∃ (path : ℕ → PC) (n : ℕ),
      path 0 = p ∧ (System S T).FiniteRun path n ∧
        (∀ j ≤ n, ValidPC S T (path j)) ∧
        (∃ u, Accept S T (path n) u) ∧ n + 1 ≤ S.length * (T.length + 1) := by
  classical
  obtain ⟨q, hq, _, hu⟩ := h
  have hex : ∃ n, ∃ path : ℕ → PC,
      (System S T).FiniteRun path n ∧ path 0 = p ∧ path n = q := by
    obtain ⟨path, n, h₀, h₁, hrun⟩ := Cslib.LTS.exists_finiteRun_of_canReach hq
    exact ⟨n, path, hrun, h₀, h₁⟩
  obtain ⟨path, hrun, h₀, h₁⟩ := Nat.find_spec hex
  have hmin : (System S T).LoopFreePath path (Nat.find hex) :=
    Cslib.LTS.shortest_loopFreePath hrun (fun _ _ ht ht₀ ht₁ =>
      Nat.find_min' hex ⟨_, ht, ht₀.trans h₀, ht₁.trans h₁⟩)
  have hv (j : ℕ) (hj : j ≤ Nat.find hex) : ValidPC S T (path j) := by
    cases j with
    | zero => rwa [h₀]
    | succ j =>
      obtain ⟨_, _, _, hv⟩ := hrun j (by omega)
      exact hv
  refine ⟨path, Nat.find hex, h₀, hrun, hv, h₁.symm ▸ hu, ?_⟩
  let opt (d : Option ℕ) (hd : ∀ k, d = some k → k < T.length) : Option (Fin T.length) :=
    match d with
    | none => none
    | some k => some ⟨k, hd k rfl⟩
  have hopt (d : Option ℕ) (hd : ∀ k, d = some k → k < T.length) :
      (opt d hd).map Fin.val = d := by
    cases d <;> rfl
  let f (j : Fin (Nat.find hex + 1)) : Fin S.length × Option (Fin T.length) :=
    (⟨(path j.val).1, (hv j.val (by omega)).1⟩,
      opt (path j.val).2 (hv j.val (by omega)).2)
  have hf (j : Fin (Nat.find hex + 1)) :
      ((f j).1.val, (f j).2.map Fin.val) = path j.val := by
    change ((path j.val).1, (opt _ _).map Fin.val) = _
    rw [hopt]
  have hi : Injective f := by
    intro j k hjk
    apply hmin.2
    change path j.val = path k.val
    rw [← hf j, ← hf k, hjk]
  simpa using Fintype.card_le_of_injective f hi

private theorem haltsFrom_assign {a b : ℕ} {S : IanovScheme} (hs : IsScheme a b S)
    {D : Type} {F : ℕ → D → D} {P : ℕ → D → Bool} {c r d : ℕ} {x v : D}
    {u : ℕ → Bool} (hc : c < S.length)
    (hu : ∀ (r j k d : ℕ), S[d]? = some (1, r, j, k) → u r = P r x)
    (hr : round S u c = .assign r d) :
    HaltsFrom S F P (c, x) v ↔ HaltsFrom S F P (d, F r x) v := by
  obtain ⟨m, hm, h⟩ := haltAt_of_event_assign hs hc hu hr
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨k, _, hk⟩ := h v n hn
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + (m + 1), by simpa only [HaltAt, iterate_add_apply, hm] using hk⟩

private def interpF (n : ℕ) (label : ℕ → Label) (r : ℕ) : Option ℕ → Option ℕ
  | none => none
  | some j => if j < n ∧ r = (label j).1 then some (j + 1) else none

private def interpP (label : ℕ → Label) (r : ℕ) (x : Option ℕ) : Bool :=
  (label (x.getD 0)).2 r

private theorem sink_stays (S : IanovScheme) (n : ℕ) (label : ℕ → Label)
    (d k : ℕ) : ((step S (interpF n label) (interpP label))^[k] (d, none)).2 = none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    generalize (step S (interpF n label) (interpP label))^[k] (d, none) = z at ih ⊢
    obtain ⟨c, v⟩ := z
    change v = none at ih
    subst v
    unfold step
    split <;> rfl

private theorem sound_path {a b : ℕ} {S T : IanovScheme} (hs : IsScheme a b S)
    (ht : IsScheme a b T) (path : ℕ → PC) (label : ℕ → Label) (n : ℕ)
    (hv : ∀ j ≤ n, ValidPC S T (path j))
    (he : ∀ j < n, Advance S T (path j) (label j) (path (j + 1)))
    (ha : Accept S T (path n) (label n).2) :
    HaltsFrom S (interpF n label) (interpP label) ((path 0).1, some 0) (some n) ∧
      ∀ d, (path 0).2 = some d →
        ¬ HaltsFrom T (interpF n label) (interpP label) (d, some 0) (some n) := by
  suffices H : ∀ (k j : ℕ), j + k = n →
      HaltsFrom S (interpF n label) (interpP label) ((path j).1, some j) (some n) ∧
        ∀ d, (path j).2 = some d →
          ¬ HaltsFrom T (interpF n label) (interpP label) (d, some j) (some n) by
    exact H n 0 (Nat.zero_add n)
  intro k
  induction k with
  | zero =>
    intro j hjk
    have h : j = n := by omega
    subst j
    have hS := haltAt_of_event_halt (F := interpF n label) (P := interpP label)
      hs (hv n le_rfl).1 (x := some n) (v := some n) (fun _ _ _ _ _ => rfl) ha.1
    refine ⟨hS.mpr rfl, fun d hd => ?_⟩
    have hT := ha.2 d hd
    have hb := (hv n le_rfl).2 d hd
    cases h : round T (label n).2 d with
    | halt => exact (hT h).elim
    | loop => exact no_halt_of_event_loop ht hb (fun _ _ _ _ _ => rfl) h
    | assign r e =>
      rw [haltsFrom_assign ht hb (fun _ _ _ _ _ => rfl) h]
      simp only [interpF, lt_irrefl, false_and, ite_false]
      rintro ⟨k, _, hk⟩
      rw [sink_stays] at hk
      cases hk
  | succ k ih =>
    intro j hjk
    have hlt : j < n := by omega
    have ih := ih (j + 1) (by omega)
    obtain ⟨hS, hnext⟩ := he j hlt
    refine ⟨?_, fun d hd => ?_⟩
    · rw [haltsFrom_assign hs (hv j hlt.le).1 (fun _ _ _ _ _ => rfl) hS]
      simpa [interpF, hlt] using ih.1
    · have hb := (hv j hlt.le).2 d hd
      cases h : round T (label j).2 d with
      | halt =>
        rw [haltAt_of_event_halt ht hb (fun _ _ _ _ _ => rfl) h]
        exact fun e => hlt.ne (Option.some.inj e)
      | loop => exact no_halt_of_event_loop ht hb (fun _ _ _ _ _ => rfl) h
      | assign r e =>
        rw [haltsFrom_assign ht hb (fun _ _ _ _ _ => rfl) h]
        by_cases hr : r = (label j).1
        · have hf : (path (j + 1)).2 = some e := by
            rw [hnext, hd]
            simp [follow, h, hr]
          simpa [interpF, hlt, hr] using ih.2 e hf
        · simp only [interpF, hr, and_false, ite_false]
          rintro ⟨k, _, hk⟩
          rw [sink_stays] at hk
          cases hk

private theorem halt_unique {D : Type} {S : IanovScheme} {F : ℕ → D → D} {P : ℕ → D → Bool}
    {x v w : D} (hv : HaltsWith S F P x v) (hw : HaltsWith S F P x w) : v = w := by
  obtain ⟨m, hm, hv⟩ := hv
  obtain ⟨n, hn, hw⟩ := hw
  have stable (a b : ℕ) (hab : a ≤ b)
      (ha : S[((step S F P)^[a] (0, x)).1]? = some (2, 0, 0, 0)) :
      (step S F P)^[b] (0, x) = (step S F P)^[a] (0, x) := by
    rw [← Nat.sub_add_cancel hab, iterate_add_apply]
    exact halt_fixed ha _
  rcases le_total m n with h | h
  · rw [← hv, ← hw, stable m n h hm]
  · rw [← hv, ← hw, stable n m h hn]

private def Separates (S T : IanovScheme) : Prop :=
  ∃ (D : Type) (F : ℕ → D → D) (P : ℕ → D → Bool) (x v : D),
    HaltsWith S F P x v ∧ ¬ HaltsWith T F P x v

private theorem feasible_iff {i : SchemeInstance} :
    StrongInequivalenceOfIanovSchemesFeasible i ↔
      Separates i.2.2.1 i.2.2.2 ∨ Separates i.2.2.2 i.2.2.1 := by
  classical
  constructor
  · rintro ⟨D, F, P, x, ⟨v, w, hv, hw, hne⟩ | ⟨⟨v, hv⟩, hn⟩ | ⟨hn, w, hw⟩⟩
    · exact Or.inl ⟨D, F, P, x, v, hv, fun ht => hne (halt_unique ht hw)⟩
    · exact Or.inl ⟨D, F, P, x, v, hv, fun ht => hn ⟨v, ht⟩⟩
    · exact Or.inr ⟨D, F, P, x, w, hw, fun ht => hn ⟨w, ht⟩⟩
  · rintro (⟨D, F, P, x, v, hv, hn⟩ | ⟨D, F, P, x, w, hw, hn⟩)
    · refine ⟨D, F, P, x, ?_⟩
      by_cases h : ∃ w, HaltsWith i.2.2.2 F P x w
      · obtain ⟨w, hw⟩ := h
        exact Or.inl ⟨v, w, hv, hw, fun e => hn (e.symm ▸ hw)⟩
      · exact Or.inr (Or.inl ⟨⟨v, hv⟩, h⟩)
    · refine ⟨D, F, P, x, ?_⟩
      by_cases h : ∃ v, HaltsWith i.2.2.1 F P x v
      · obtain ⟨v, hv⟩ := h
        exact Or.inl ⟨v, w, hv, hw, fun e => hn (e ▸ hv)⟩
      · exact Or.inr (Or.inr ⟨h, w, hw⟩)

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (Decodable length_bitEncode_list_le length_bitEncode_prod
  size_le_self)

local notation "Bits" => List Bool

private def TailOK {β : Type} (edge : β → β → Prop) (last : β → Prop) :
    β → List β → Prop
  | a, [] => last a
  | a, b :: bs => edge a b ∧ TailOK edge last b bs

private def ChainOK {β : Type} (init : β → Prop) (edge : β → β → Prop) (last : β → Prop) :
    List β → Prop
  | [] => False
  | a :: as => init a ∧ TailOK edge last a as

/-- The start and end counters and the full test trace. -/
private abbrev Trace := ℕ × ℕ × List (ℕ × Bool)

/-- True predicate symbols, a flag for whether the other scheme is tracked, and both traces. -/
private abbrev Row := List ℕ × ℕ × Trace × Trace

/-- The two program lengths and the list of rounds, including the final round. -/
private abbrev Certificate := ℕ × ℕ × List Row

private theorem tailOK_index {α : Type} (edge : α → α → Prop) (last : α → Prop)
    (d a : α) (xs : List α) :
    TailOK edge last a xs ↔
      (∀ j < xs.length, edge ((a :: xs).getD j d) ((a :: xs).getD (j + 1) d)) ∧
        last ((a :: xs).getD xs.length d) := by
  induction xs generalizing a with
  | nil => simp [TailOK]
  | cons b bs ih =>
    rw [TailOK, ih]
    simp only [List.length_cons, List.getD_cons_succ]
    constructor
    · rintro ⟨hab, he, hl⟩
      refine ⟨fun j hj => ?_, hl⟩
      cases j with
      | zero => exact hab
      | succ j => exact he j (by omega)
    · rintro ⟨he, hl⟩
      exact ⟨he 0 (by omega), fun j hj => he (j + 1) (by omega), hl⟩

private theorem chainOK_index {α : Type} {init last : α → Prop} {edge : α → α → Prop}
    (d : α) (xs : List α) :
    ChainOK init edge last xs ↔ ∃ n, xs.length = n + 1 ∧ init (xs.getD 0 d) ∧
      (∀ j < n, edge (xs.getD j d) (xs.getD (j + 1) d)) ∧ last (xs.getD n d) := by
  cases xs with
  | nil => simp [ChainOK]
  | cons a xs =>
    simp [ChainOK, tailOK_index edge last d]

private def InstrOK (nf np n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (q.1 = 0 ∧ q.2.1 < nf ∧ q.2.2.1 = 0 ∧ q.2.2.2 = 0) ∨
    (q.1 = 1 ∧ q.2.1 < np ∧ 0 < q.2.2.1 ∧ ¬ n < q.2.2.1 ∧
      0 < q.2.2.2 ∧ ¬ n < q.2.2.2) ∨
    (q.1 = 2 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0 ∧ q.2.2.2 = 0)

private def wellFormedGate (f p n : ℕ) (S : IanovScheme) : Prop :=
  S.length = n ∧ (∀ q ∈ S, InstrOK f p n q) ∧
    ChainOK (fun _ => True) (fun _ _ => True) (fun q => q.1 ≠ 0) S

private theorem wellFormedGate_iff (f p n : ℕ) (S : IanovScheme) :
    wellFormedGate f p n S ↔ S.length = n ∧ IsScheme f p S := by
  rw [wellFormedGate, chainOK_index (2, 0, 0, 0)]
  constructor
  · rintro ⟨hlen, hq, m, hm, -, -, hlast⟩
    change S.length = m + 1 at hm
    refine ⟨hlen, ?_, fun c hc => ?_⟩
    · intro e
      change S = [] at e
      rw [e] at hm
      simp at hm
    change c < S.length at hc
    have hi := hq S[c] (List.getElem_mem hc)
    generalize he : S[c] = q at hi
    have hg : S[c]? = some q := (List.getElem?_eq_getElem hc).trans (congrArg some he)
    obtain ⟨a, r, j, k⟩ := q
    rcases hi with ⟨ha, hr, hj, hk⟩ | ⟨ha, hr, hj, hj', hk, hk'⟩ | ⟨ha, hr, hj, hk⟩
    · change a = 0 at ha
      change j = 0 at hj
      change k = 0 at hk
      subst a j k
      refine Or.inl ⟨r, hr, hg, ?_⟩
      by_contra hn
      change ¬ c + 1 < S.length at hn
      have hcm : c = m := by omega
      have he : S.getD m (2, 0, 0, 0) = (0, r, 0, 0) := by
        subst m
        rw [List.getD_eq_getElem _ _ hc]
        exact Option.some.inj ((List.getElem?_eq_getElem hc).symm.trans hg)
      apply hlast
      rw [he]
    · change a = 1 at ha
      change S.length = n at hlen
      change 0 < j at hj
      change ¬ n < j at hj'
      change 0 < k at hk
      change ¬ n < k at hk'
      subst a
      exact Or.inr (Or.inl
        ⟨r, hr, j, k, hg, hj, hlen.symm ▸ Nat.le_of_not_gt hj', hk,
          hlen.symm ▸ Nat.le_of_not_gt hk'⟩)
    · change a = 2 at ha
      change r = 0 at hr
      change j = 0 at hj
      change k = 0 at hk
      subst a r j k
      exact Or.inr (Or.inr hg)
  · rintro ⟨hlen, hs⟩
    change S.length = n at hlen
    have hp : 0 < S.length := List.length_pos_iff.mpr hs.1
    refine ⟨hlen, ?_, S.length - 1, by omega, trivial, fun _ _ => trivial, ?_⟩
    · intro q hq
      obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hq
      rcases hs.2 c hc with ⟨r, hr, h, -⟩ | ⟨r, hr, j, k, h, hj, hj', hk, hk'⟩ | h
      · rw [Option.some.inj ((List.getElem?_eq_getElem hc).symm.trans h)]
        exact Or.inl ⟨rfl, hr, rfl, rfl⟩
      · rw [Option.some.inj ((List.getElem?_eq_getElem hc).symm.trans h)]
        exact Or.inr (Or.inl
          ⟨rfl, hr, hj, Nat.not_lt.mpr (hlen ▸ hj'), hk, Nat.not_lt.mpr (hlen ▸ hk')⟩)
      · rw [Option.some.inj ((List.getElem?_eq_getElem hc).symm.trans h)]
        exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
    · have hm : S.length - 1 < S.length := by omega
      rw [List.getD_eq_getElem _ _ hm]
      rcases hs.2 _ hm with ⟨r, -, _, hj⟩ | ⟨r, -, j, k, h, -⟩ | h
      · have he : S.length - 1 + 1 = S.length := Nat.sub_add_cancel hp
        rw [he] at hj
        exact (Nat.lt_irrefl _ hj).elim
      · rw [Option.some.inj ((List.getElem?_eq_getElem hm).symm.trans h)]
        exact Nat.one_ne_zero
      · rw [Option.some.inj ((List.getElem?_eq_getElem hm).symm.trans h)]
        exact (by decide : (2 : ℕ) ≠ 0)

private def marked (l : List ℕ) (r : ℕ) : Bool := decide (r ∈ l)

private def CheckedJump (S : IanovScheme) (v : List ℕ) (c d : ℕ) : Prop :=
  let q := S[c]?.getD (2, 0, 0, 0)
  (q.1 = 1 ∧
    (((∃ r ∈ v, q.2.1 = r) ∧ d + 1 = q.2.2.1) ∨
      (¬ (∃ r ∈ v, q.2.1 = r) ∧ d + 1 = q.2.2.2))) ∨ (q.1 ≠ 1 ∧ d = c)

private theorem checkedJump_iff {a b : ℕ} {S : IanovScheme} (hs : IsScheme a b S)
    (v : List ℕ) {c d : ℕ} (hc : c < S.length) :
    CheckedJump S v c d ↔ d = jump S (marked v) c := by
  rcases hs.2 c hc with ⟨r, -, h, -⟩ | ⟨r, -, j, k, h, hj, -, hk, -⟩ | h
  · simp [CheckedJump, jump, h]
  · by_cases hv : r ∈ v <;> simp [CheckedJump, jump, h, marked, hv] <;> omega
  · simp [CheckedJump, jump, h]

private def TraceOK (S : IanovScheme) (v : List ℕ) (t : Trace) : Prop :=
  t.1 < S.length ∧ t.2.2.length = S.length + 1 ∧
    ∀ j ≤ S.length, (t.2.2.getD j (0, false)).1 = (jump S (marked v))^[j] t.1 ∧
      (j = S.length → (t.2.2.getD j (0, false)).1 = t.2.1)

private def traceGate (S : IanovScheme) (n : ℕ) (v : List ℕ) (t : Trace) : Prop :=
  t.1 < n ∧ t.2.2.length = n + 1 ∧
    ChainOK (fun p => p.1 = t.1) (fun p q => CheckedJump S v p.1 q.1)
      (fun p => p.1 = t.2.1) t.2.2

private theorem traceGate_iff {nf np : ℕ} {S : IanovScheme} {n : ℕ} {v : List ℕ} {t : Trace}
    (hw : IsScheme nf np S) (hl : n = S.length) : traceGate S n v t ↔ TraceOK S v t := by
  rw [traceGate, hl, chainOK_index (0, false), TraceOK]
  constructor
  · rintro ⟨hstart, hlen, m, hm, h₀, hs, hf⟩
    change t.2.2.length = S.length + 1 at hlen
    change t.2.2.length = m + 1 at hm
    have he : m = S.length := by omega
    subst m
    refine ⟨hstart, hlen, fun j hj => ⟨?_, fun e => e.symm ▸ hf⟩⟩
    induction j with
    | zero => exact h₀
    | succ j ih =>
      change j + 1 ≤ S.length at hj
      have hlt := Nat.lt_of_succ_le hj
      have hj' := ih hlt.le
      have hb := iterate_jump_lt hw (marked v) hstart j
      have hc := checkedJump_iff hw v (c := (t.2.2.getD j (0, false)).1)
        (d := (t.2.2.getD (j + 1) (0, false)).1) (by rwa [hj'])
      rw [iterate_succ_apply', ← hj']
      exact hc.mp (hs j hlt)
  · rintro ⟨hstart, hlen, hs⟩
    refine ⟨hstart, hlen, S.length, hlen, (hs 0 (Nat.zero_le _)).1, ?_,
      (hs S.length le_rfl).2 rfl⟩
    intro j hj
    change j < S.length at hj
    have ht := (hs j hj.le).1
    have ht' := (hs (j + 1) (Nat.succ_le_of_lt hj)).1
    have hb := iterate_jump_lt hw (marked v) hstart j
    apply (checkedJump_iff hw v (by rwa [ht])).mpr
    rw [ht, ht', iterate_succ_apply']

private theorem getD_ofFn {α : Type} {n j : ℕ} (f : Fin n → α) (d : α) (h : j < n) :
    (List.ofFn f).getD j d = f ⟨j, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]

private def mkTrace (S : IanovScheme) (v : List ℕ) (c : ℕ) : Trace :=
  (c, (jump S (marked v))^[S.length] c,
    List.ofFn fun j : Fin (S.length + 1) => ((jump S (marked v))^[j.val] c, false))

private theorem mkTrace_ok {S : IanovScheme} {v : List ℕ} {c : ℕ} (h : c < S.length) :
    TraceOK S v (mkTrace S v c) := by
  refine ⟨h, List.length_ofFn, fun j hj => ?_⟩
  simp only [mkTrace, getD_ofFn _ _ (show j < S.length + 1 by omega)]
  exact ⟨trivial, fun e => by rw [e]⟩

private def instrAt (S : IanovScheme) (c : ℕ) : ℕ × ℕ × ℕ × ℕ := S[c]?.getD (2, 0, 0, 0)

private theorem round_trace {a b : ℕ} {S : IanovScheme} {v : List ℕ} {t : Trace}
    (hs : IsScheme a b S) (ht : TraceOK S v t) :
    round S (marked v) t.1 =
      if (instrAt S t.2.1).1 = 0 then .assign (instrAt S t.2.1).2.1 (t.2.1 + 1)
      else if (instrAt S t.2.1).1 = 2 then .halt else .loop := by
  obtain ⟨he, ht'⟩ := ht.2.2 S.length le_rfl
  have hpc := he.symm.trans (ht' rfl)
  have hb : t.2.1 < S.length := hpc ▸ iterate_jump_lt hs (marked v) ht.1 S.length
  rw [round, hpc]
  rcases hs.2 _ hb with ⟨r, -, h, -⟩ | ⟨r, -, j, k, h, -⟩ | h <;>
    simp [instrAt, outcome, h]

private def RowOK (S T : IanovScheme) (r : Row) : Prop :=
  TraceOK S r.1 r.2.2.1 ∧ (r.2.1 = 0 ∨ r.2.1 = 1 ∧ TraceOK T r.1 r.2.2.2)

private def rowPC (r : Row) : PC :=
  (r.2.2.1.1, if r.2.1 = 1 then some r.2.2.2.1 else none)

private def rowLabel (S : IanovScheme) (r : Row) : Label :=
  ((instrAt S r.2.2.1.2.1).2.1, marked r.1)

private theorem RowOK.valid {S T : IanovScheme} {r : Row} (h : RowOK S T r) :
    ValidPC S T (rowPC r) := by
  refine ⟨h.1.1, fun d hd => ?_⟩
  rcases h.2 with h | ⟨h, ht⟩
  · simp [rowPC, h] at hd
  · have he : r.2.2.2.1 = d := by simpa [rowPC, h] using hd
    exact he ▸ ht.1

private def rowGate (z : (SchemeInstance × Certificate) × Row) : Prop :=
  let r := z.2
  traceGate z.1.1.2.2.1 z.1.2.1 r.1 r.2.2.1 ∧
    (r.2.1 = 0 ∨ r.2.1 = 1 ∧ traceGate z.1.1.2.2.2 z.1.2.2.1 r.1 r.2.2.2)

private theorem rowGate_iff {i : SchemeInstance}
    {cert : Certificate} (r : Row) (hs : WellFormed i)
    (h₁ : cert.1 = i.2.2.1.length) (h₂ : cert.2.1 = i.2.2.2.length) :
    rowGate ((i, cert), r) ↔ RowOK i.2.2.1 i.2.2.2 r := by
  simp only [rowGate, traceGate_iff hs.1 h₁, traceGate_iff hs.2 h₂, RowOK]

private def initialGate (r : Row) : Prop :=
  1 = r.2.1 ∧ 0 = r.2.2.1.1 ∧ 0 = r.2.2.2.1

private theorem initialGate_iff (r : Row) : initialGate r ↔ rowPC r = (0, some 0) := by
  unfold initialGate
  by_cases h : r.2.1 = 1
  · simp [rowPC, h, eq_comm]
  · simp [rowPC, h, Ne.symm h]

private theorem track_next {flag pc target : ℕ} (hf : flag = 0 ∨ flag = 1)
    (p : Prop) [Decidable p] :
    (p ∧ flag = 1 ∧ pc = target) ∨ (¬ p ∧ flag = 0) ↔
      (if flag = 1 then some pc else none) = (if p then some target else none) := by
  rcases hf with rfl | rfl <;> by_cases h : p <;> simp [h]

private theorem follow_trace {a b : ℕ} {T : IanovScheme} {r : Row}
    {symbol : ℕ} (ht : IsScheme a b T)
    (hr : r.2.1 = 0 ∨ r.2.1 = 1 ∧ TraceOK T r.1 r.2.2.2) :
    follow T (marked r.1) symbol (rowPC r).2 =
      if r.2.1 = 1 ∧ (instrAt T r.2.2.2.2.1).1 = 0 ∧
          symbol = (instrAt T r.2.2.2.2.1).2.1
      then some (r.2.2.2.2.1 + 1) else none := by
  rcases hr with hr | ⟨hr, htr⟩
  · simp [rowPC, follow, hr]
  · simp only [rowPC, hr, ↓reduceIte, Option.bind_some, follow, true_and]
    rw [round_trace ht htr]
    let q := instrAt T r.2.2.2.2.1
    change (match (if q.1 = 0 then Outcome.assign q.2.1 (r.2.2.2.2.1 + 1)
      else if q.1 = 2 then .halt else .loop) with
      | Outcome.assign s d => if s = symbol then some d else none
      | _ => none) = (if q.1 = 0 ∧ symbol = q.2.1 then some (r.2.2.2.2.1 + 1) else none)
    by_cases h₀ : q.1 = 0
    · rw [ite_eq_left h₀]
      change (if q.2.1 = symbol then some _ else none) = _
      simp only [h₀, true_and]
      by_cases he : q.2.1 = symbol
      · rw [ite_eq_left he, ite_eq_left he.symm]
      · rw [ite_eq_right he, ite_eq_right (Ne.symm he)]
    · have hno : ¬ (q.1 = 0 ∧ symbol = q.2.1) := fun h => h₀ h.1
      rw [ite_eq_right h₀, ite_eq_right hno]
      by_cases h₂ : q.1 = 2
      · rw [ite_eq_left h₂]
      · rw [ite_eq_right h₂]

private def advanceGate (z : (SchemeInstance × Certificate) × Row × Row) : Prop :=
  let r := z.2.1
  let t := z.2.2
  let L := instrAt z.1.1.2.2.1 r.2.2.1.2.1
  let R := instrAt z.1.1.2.2.2 r.2.2.2.2.1
  let matched := r.2.1 = 1 ∧ R.1 = 0 ∧ L.2.1 = R.2.1
  L.1 = 0 ∧ t.2.2.1.1 = r.2.2.1.2.1 + 1 ∧
    ((matched ∧ t.2.1 = 1 ∧ t.2.2.2.1 = r.2.2.2.2.1 + 1) ∨ (¬ matched ∧ t.2.1 = 0))

private theorem advanceGate_iff (z : SchemeInstance × Certificate) (r t : Row)
    (hs : WellFormed z.1)
    (hr : RowOK z.1.2.2.1 z.1.2.2.2 r) (ht : RowOK z.1.2.2.1 z.1.2.2.2 t) :
    advanceGate (z, r, t) ↔
      Advance z.1.2.2.1 z.1.2.2.2 (rowPC r) (rowLabel z.1.2.2.1 r) (rowPC t) := by
  let L := instrAt z.1.2.2.1 r.2.2.1.2.1
  let R := instrAt z.1.2.2.2 r.2.2.2.2.1
  let M := r.2.1 = 1 ∧ R.1 = 0 ∧ L.2.1 = R.2.1
  let c := r.2.2.1.2.1 + 1
  let d := r.2.2.2.2.1 + 1
  change (L.1 = 0 ∧ t.2.2.1.1 = c ∧
    ((M ∧ t.2.1 = 1 ∧ t.2.2.2.1 = d) ∨ (¬ M ∧ t.2.1 = 0))) ↔ _
  change _ ↔ (round _ (marked r.1) r.2.2.1.1 = .assign L.2.1 t.2.2.1.1 ∧
    (rowPC t).2 = follow _ (marked r.1) L.2.1 (rowPC r).2)
  rw [round_trace hs.1 hr.1, follow_trace hs.2 hr.2]
  change _ ↔
    ((if L.1 = 0 then Outcome.assign L.2.1 c else if L.1 = 2 then .halt else .loop) =
      .assign L.2.1 t.2.2.1.1 ∧
      (if t.2.1 = 1 then some t.2.2.2.1 else none) = (if M then some d else none))
  have htflag : t.2.1 = 0 ∨ t.2.1 = 1 := ht.2.imp id And.left
  rw [← track_next htflag M]
  by_cases hL : L.1 = 0
  · simp only [hL, ite_true, Outcome.assign.injEq, true_and]
    exact and_congr eq_comm Iff.rfl
  · by_cases h₂ : L.1 = 2 <;> simp [hL, h₂]

private theorem round_halt_iff {a b : ℕ} {S : IanovScheme} {v : List ℕ} {t : Trace}
    (hs : IsScheme a b S) (ht : TraceOK S v t) :
    round S (marked v) t.1 = .halt ↔ (instrAt S t.2.1).1 = 2 := by
  rw [round_trace hs ht]
  by_cases h : (instrAt S t.2.1).1 = 0
  · simp [h]
  · by_cases h₂ : (instrAt S t.2.1).1 = 2 <;> simp [h, h₂]

private def finalGate (z : (SchemeInstance × Certificate) × Row) : Prop :=
  (instrAt z.1.1.2.2.1 z.2.2.2.1.2.1).1 = 2 ∧
    (z.2.2.1 = 0 ∨ (instrAt z.1.1.2.2.2 z.2.2.2.2.2.1).1 ≠ 2)

private theorem finalGate_iff (z : SchemeInstance × Certificate) (r : Row) (hs : WellFormed z.1)
    (hr : RowOK z.1.2.2.1 z.1.2.2.2 r) :
    finalGate (z, r) ↔ Accept z.1.2.2.1 z.1.2.2.2 (rowPC r) (marked r.1) := by
  change ((instrAt z.1.2.2.1 r.2.2.1.2.1).1 = 2 ∧
    (r.2.1 = 0 ∨ (instrAt z.1.2.2.2 r.2.2.2.2.1).1 ≠ 2)) ↔
    (round _ (marked r.1) r.2.2.1.1 = .halt ∧
      ∀ c, (rowPC r).2 = some c → round _ (marked r.1) c ≠ .halt)
  rw [round_halt_iff hs.1 hr.1]
  rcases hr.2 with hr | ⟨hr, ht⟩
  · simp [rowPC, hr]
  · simp only [hr, Nat.one_ne_zero, false_or, rowPC, ↓reduceIte, Option.some.injEq]
    rw [forall_eq']
    exact and_congr Iff.rfl (not_congr (round_halt_iff hs.2 ht)).symm

private def swap (i : SchemeInstance) :
    SchemeInstance :=
  (i.1, i.2.1, i.2.2.2, i.2.2.1)

private def orientedGate (z : SchemeInstance × Certificate) : Prop :=
  wellFormedGate z.1.1 z.1.2.1 z.2.1 z.1.2.2.1 ∧
    wellFormedGate z.1.1 z.1.2.1 z.2.2.1 z.1.2.2.2 ∧
    (∀ r ∈ z.2.2.2, rowGate (z, r)) ∧
    ChainOK initialGate (fun r t => advanceGate (z, r, t)) (fun r => finalGate (z, r)) z.2.2.2

private def checkGate (z : SchemeInstance × Certificate) : Prop :=
  orientedGate z ∨ orientedGate (swap z.1, z.2)

private theorem orientedGate_iff (i : SchemeInstance)
    (c : Certificate) :
    orientedGate (i, c) ↔
      i.2.2.1.length = c.1 ∧ i.2.2.2.length = c.2.1 ∧ WellFormed i ∧
        (∀ r ∈ c.2.2, RowOK i.2.2.1 i.2.2.2 r) ∧
        ChainOK (fun r => rowPC r = (0, some 0))
          (fun r t => Advance i.2.2.1 i.2.2.2 (rowPC r) (rowLabel i.2.2.1 r) (rowPC t))
          (fun r => Accept i.2.2.1 i.2.2.2 (rowPC r) (marked r.1)) c.2.2 := by
  unfold orientedGate
  rw [wellFormedGate_iff, wellFormedGate_iff]
  change ((_ ∧ _) ∧ (_ ∧ _) ∧ (∀ r ∈ c.2.2, rowGate ((i, c), r)) ∧
    ChainOK _ _ _ c.2.2) ↔ _
  let d : Row := ([], 0, (0, 0, []), (0, 0, []))
  rw [chainOK_index d, chainOK_index d]
  have mem (j n : ℕ) (hlen : c.2.2.length = n + 1) (hj : j ≤ n) :
      c.2.2.getD j d ∈ c.2.2 := by
    have hb : j < c.2.2.length := by omega
    rw [List.getD_eq_getElem _ _ hb]
    exact List.getElem_mem hb
  constructor
  · rintro ⟨⟨h₁, hs⟩, ⟨h₂, ht⟩, hr, n, hlen, h₀, he, hf⟩
    have hW : WellFormed i := ⟨hs, ht⟩
    have h (r : Row) (hm : r ∈ c.2.2) := (rowGate_iff r hW h₁.symm h₂.symm).mp (hr r hm)
    refine ⟨h₁, h₂, hW, h, n, hlen, (initialGate_iff _).mp h₀, fun j hj => ?_, ?_⟩
    · exact (advanceGate_iff _ _ _ hW (h _ (mem j n hlen hj.le))
        (h _ (mem (j + 1) n hlen (by omega)))).mp (he j hj)
    · exact (finalGate_iff _ _ hW (h _ (mem n n hlen le_rfl))).mp hf
  · rintro ⟨h₁, h₂, hW, hr, n, hlen, h₀, he, hf⟩
    refine ⟨⟨h₁, hW.1⟩, ⟨h₂, hW.2⟩, fun r hm =>
      (rowGate_iff r hW h₁.symm h₂.symm).mpr (hr r hm), n, hlen,
      (initialGate_iff _).mpr h₀, fun j hj => ?_, ?_⟩
    · exact (advanceGate_iff _ _ _ hW (hr _ (mem j n hlen hj.le))
        (hr _ (mem (j + 1) n hlen (by omega)))).mpr (he j hj)
    · exact (finalGate_iff _ _ hW (hr _ (mem n n hlen le_rfl))).mpr hf

private theorem oriented_sound {i : SchemeInstance}
    {c : Certificate} (h : orientedGate (i, c)) :
    WellFormed i ∧ Separates i.2.2.1 i.2.2.2 := by
  obtain ⟨_, _, hw, hr, hc⟩ := (orientedGate_iff i c).mp h
  let d : Row := ([], 0, (0, 0, []), (0, 0, []))
  obtain ⟨n, hlen, h₀, he, hf⟩ := (chainOK_index d c.2.2).mp hc
  let row (j : ℕ) := c.2.2.getD j d
  have hv (j : ℕ) (hj : j ≤ n) : ValidPC i.2.2.1 i.2.2.2 (rowPC (row j)) := by
    apply RowOK.valid
    apply hr
    have hb : j < c.2.2.length := by omega
    rw [show row j = c.2.2.getD j d from rfl, List.getD_eq_getElem _ _ hb]
    exact List.getElem_mem hb
  obtain ⟨hp, hq⟩ := sound_path hw.1 hw.2 (fun j => rowPC (row j))
    (fun j => rowLabel i.2.2.1 (row j)) n hv he hf
  change rowPC (row 0) = _ at h₀
  rw [h₀] at hp hq
  exact ⟨hw, Option ℕ, _, _, some 0, some n, hp, hq 0 rfl⟩

private def trueSymbols (S T : IanovScheme) (u : ℕ → Bool) : List ℕ :=
  ((S ++ T).map fun q => q.2.1).filter u

private theorem round_congr_on_tests {S : IanovScheme} {u v : ℕ → Bool}
    (h : ∀ (c r j k : ℕ), S[c]? = some (1, r, j, k) → u r = v r) :
    round S u = round S v := by
  have he : jump S u = jump S v := by
    funext c
    unfold jump
    split
    · rw [h c _ _ _ (by assumption)]
    · rfl
  funext c
  unfold round
  rw [he]

private theorem trueSymbols_round {S T A : IanovScheme} (u : ℕ → Bool)
    (hA : ∀ q ∈ A, q ∈ S ++ T) :
    round A (marked (trueSymbols S T u)) = round A u := by
  apply round_congr_on_tests
  intro c r j k h
  have hm : (1, r, j, k) ∈ A := List.mem_of_getElem? h
  have hmem : r ∈ (S ++ T).map (fun (q : ℕ × ℕ × ℕ × ℕ) => q.2.1) :=
    List.mem_map.mpr ⟨_, hA _ hm, rfl⟩
  cases hval : u r with
  | false =>
    apply decide_eq_false_iff_not.mpr
    intro ha
    have he := (List.mem_filter.mp ha).2
    rw [hval] at he
    cases he
  | true => exact decide_eq_true_eq.mpr (List.mem_filter.mpr ⟨hmem, hval⟩)

private def mkRow (S T : IanovScheme) (p : PC) (u : ℕ → Bool) : Row :=
  let v := trueSymbols S T u
  (v, if p.2.isSome then 1 else 0, mkTrace S v p.1,
    match p.2 with
    | none => (0, 0, [])
    | some d => mkTrace T v d)

private theorem mkRow_pc (S T : IanovScheme) (p : PC) (u : ℕ → Bool) :
    rowPC (mkRow S T p u) = p := by
  obtain ⟨c, _ | d⟩ := p <;> rfl

private theorem mkRow_ok {S T : IanovScheme} {p : PC} (h : ValidPC S T p) (u : ℕ → Bool) :
    RowOK S T (mkRow S T p u) := by
  refine ⟨mkTrace_ok h.1, ?_⟩
  cases hp : p.2 with
  | none => exact Or.inl (by simp [mkRow, hp])
  | some d =>
    right
    refine ⟨by simp [mkRow, hp], ?_⟩
    simpa only [mkRow, hp] using mkTrace_ok (h.2 d hp)

private theorem mkRow_advance {S T : IanovScheme} {p q : PC} {l : Label}
    (h : Advance S T p l q) :
    Advance S T (rowPC (mkRow S T p l.2)) (rowLabel S (mkRow S T p l.2)) q := by
  rw [mkRow_pc]
  have hS := trueSymbols_round l.2 (A := S) (S := S) (T := T)
    (fun _ h => List.mem_append_left _ h)
  have hT := trueSymbols_round l.2 (A := T) (S := S) (T := T)
    (fun _ h => List.mem_append_right _ h)
  have hR : round S (marked (trueSymbols S T l.2)) p.1 = .assign l.1 q.1 := by
    rw [hS]
    exact h.1
  obtain ⟨⟨j, k, hI⟩, _⟩ := outcome_assign hR
  have hL : rowLabel S (mkRow S T p l.2) = (l.1, marked (trueSymbols S T l.2)) := by
    change ((instrAt S ((jump S (marked (trueSymbols S T l.2)))^[S.length] p.1)).2.1,
      marked (trueSymbols S T l.2)) = _
    rw [instrAt, hI]
    rfl
  rw [hL]
  exact ⟨hR, by simpa only [follow, hT] using h.2⟩

private theorem mkRow_accept {S T : IanovScheme} {p : PC} {u : ℕ → Bool}
    (h : Accept S T p u) :
    Accept S T (rowPC (mkRow S T p u)) (marked (mkRow S T p u).1) := by
  rw [mkRow_pc]
  have hS := trueSymbols_round u (A := S) (S := S) (T := T)
    (fun _ h => List.mem_append_left _ h)
  have hT := trueSymbols_round u (A := T) (S := S) (T := T)
    (fun _ h => List.mem_append_right _ h)
  simpa only [mkRow, Accept, hS, hT] using h

private theorem build_certificate {i : SchemeInstance}
    (hi : WellFormed i) (hf : Separates i.2.2.1 i.2.2.2) :
    ∃ (n : ℕ) (path : ℕ → PC) (u : ℕ → ℕ → Bool),
      n + 1 ≤ i.2.2.1.length * (i.2.2.2.length + 1) ∧
      (∀ j ≤ n, ValidPC i.2.2.1 i.2.2.2 (path j)) ∧
      orientedGate (i, i.2.2.1.length, i.2.2.2.length,
        List.ofFn fun j : Fin (n + 1) => mkRow i.2.2.1 i.2.2.2 (path j.val) (u j.val)) := by
  classical
  obtain ⟨D, F, P, x, v, ⟨N, hN⟩, hn⟩ := hf
  have hv := valid_start hi.1 hi.2
  obtain ⟨path, n, hzero, hrun, hvalid, ⟨last, hlast⟩, hlen⟩ :=
    shortest_accept hv (reaches_accept hi.1 hi.2 F P v N (0, some 0) x hv hN (by
      intro d hd
      have hd' : 0 = d := Option.some.inj hd
      exact hd' ▸ hn))
  let label (j : ℕ) : Label := if h : j < n then (hrun j h).choose else (0, last)
  have lstep (j : ℕ) (hj : j < n) :
      Advance i.2.2.1 i.2.2.2 (path j) (label j) (path (j + 1)) := by
    simpa only [label, dite_eq_left hj] using (hrun j hj).choose_spec.2.1
  let u : ℕ → ℕ → Bool := fun j => (label j).2
  let rows := List.ofFn fun j : Fin (n + 1) => mkRow i.2.2.1 i.2.2.2 (path j.val) (u j.val)
  let deflt : Row := ([], 0, (0, 0, []), (0, 0, []))
  refine ⟨n, path, u, hlen, hvalid, (orientedGate_iff _ _).mpr
    ⟨rfl, rfl, hi, ?_, (chainOK_index deflt rows).mpr ?_⟩⟩
  · intro row hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact mkRow_ok (hvalid j.val (by omega)) _
  · have he (j : ℕ) (hj : j ≤ n) :
        rows.getD j deflt = mkRow i.2.2.1 i.2.2.2 (path j) (u j) :=
      getD_ofFn _ _ (by omega)
    refine ⟨n, List.length_ofFn, ?_, fun j hj => ?_, ?_⟩
    · rw [he 0 (Nat.zero_le _), mkRow_pc, hzero]
    · rw [he j hj.le, he (j + 1) (by omega)]
      simpa only [mkRow_pc] using mkRow_advance (lstep j hj)
    · rw [he n le_rfl]
      exact mkRow_accept (by simpa [u, label] using hlast)

private def InputBounds (i : SchemeInstance) (n : ℕ) : Prop :=
  i.2.2.1.length ≤ n ∧ i.2.2.2.length ≤ n ∧
    ∀ q ∈ i.2.2.1 ++ i.2.2.2, q.2.1.size ≤ n + 1

private theorem trace_length {a b : ℕ} {S : IanovScheme} (hs : IsScheme a b S)
    {c B : ℕ} (h : c < S.length) (hB : S.length + 1 ≤ B) (v : List ℕ) :
    (bitEncode (mkTrace S v c)).length ≤ 15 * B ^ 2 := by
  have hpos : 0 < B := by omega
  let xs := (mkTrace S v c).2.2
  have hlen : xs.length = S.length + 1 := List.length_ofFn
  have bound (i : ℕ) (hi : i < S.length) : (bitEncode i).length ≤ B := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (size_le_self i).trans (by omega)
  have hver (z : ℕ × Bool) (hz : z ∈ xs) : (bitEncode z).length ≤ 4 * B := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    have H := bound _ (iterate_jump_lt hs (marked v) h j.val)
    exact (pair_bound H (b := false) (n := 1) le_rfl).trans (by unfold pairSize; omega)
  have hb := length_bitEncode_list_le hver
  have hmul := Nat.mul_le_mul (show xs.length ≤ B by omega)
    (show 2 * (4 * B) + 1 ≤ 9 * B by omega)
  have h1 := bound _ h
  have h2 := bound _ (iterate_jump_lt hs (marked v) h S.length)
  change (bitEncode (c, (jump S (marked v))^[S.length] c, xs)).length ≤ _
  exact (pair_bound h1 (pair_bound h2 (hb.trans hmul))).trans (by
    unfold pairSize
    nlinarith)

private theorem row_length {i : SchemeInstance} {x : Bits}
    (hx : InputBounds i x.length) (hi : WellFormed i) {p : PC}
    (hp : ValidPC i.2.2.1 i.2.2.2 p) (u : ℕ → Bool) :
    (bitEncode (mkRow i.2.2.1 i.2.2.2 p u)).length ≤ 100 * (x.length + 1) ^ 2 := by
  let S := i.2.2.1
  let T := i.2.2.2
  let B := x.length + 1
  let v := trueSymbols S T u
  have hB : 1 ≤ B := by omega
  obtain ⟨hS, hT, hv⟩ := hx
  change S.length ≤ x.length at hS
  change T.length ≤ x.length at hT
  have hvol : v.length ≤ 2 * B := by
    have he := List.length_filter_le u ((S ++ T).map (fun q => q.2.1))
    simp only [List.length_map, List.length_append] at he
    exact he.trans (by omega)
  have hvbit : (bitEncode v).length ≤ 6 * B ^ 2 := by
    have h := length_bitEncode_list_le (m := B) (l := v) (fun a ha => by
      rw [BinaryNatEncoding.length_bitEncode]
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ha).1
      exact hv q hq)
    have hb := Nat.mul_le_mul hvol (show 2 * B + 1 ≤ 3 * B by omega)
    nlinarith [h.trans hb]
  have hsbit := trace_length hi.1 hp.1 (show S.length + 1 ≤ B by omega) v
  have htbit : (bitEncode (match p.2 with
      | none => (0, 0, ([] : List (ℕ × Bool)))
      | some d => mkTrace T v d)).length ≤ 15 * B ^ 2 := by
    cases h : p.2 with
    | none =>
      change 2 ≤ _
      nlinarith
    | some d => exact trace_length hi.2 (hp.2 d h) (show T.length + 1 ≤ B by omega) v
  have hflag : (bitEncode (if p.2.isSome then 1 else 0 : ℕ)).length ≤ 1 := by
    split <;> decide
  change _ ≤ 100 * B ^ 2
  have hpos : 0 < B ^ 2 := pow_pos (by omega) _
  exact (pair_bound hvbit (pair_bound hflag (pair_bound hsbit htbit))).trans (by
    unfold pairSize
    omega)

private theorem bounded_certificate {i : SchemeInstance} {x : Bits}
    (hx : InputBounds i x.length) (hi : WellFormed i) (hf : Separates i.2.2.1 i.2.2.2) :
    ∃ c : Certificate, orientedGate (i, c) ∧
      (bitEncode c).length ≤ 220 * (x.length + 1) ^ 4 := by
  obtain ⟨n, path, u, hn, hp, he⟩ := build_certificate hi hf
  refine ⟨_, he, ?_⟩
  have hS := hx.1
  have hT := hx.2.1
  let B := x.length + 1
  have hB : 1 ≤ B := by omega
  let rows := List.ofFn fun j : Fin (n + 1) => mkRow i.2.2.1 i.2.2.2 (path j.val) (u j.val)
  have hR := length_bitEncode_list_le (l := rows) (m := 100 * B ^ 2) (fun r hr => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact row_length (x := x) hx hi (hp j.val (by omega)) _)
  have hlen : rows.length ≤ B ^ 2 := by
    rw [List.length_ofFn]
    have hb := Nat.mul_le_mul (show i.2.2.1.length ≤ B by omega)
      (show i.2.2.2.length + 1 ≤ B by omega)
    exact hn.trans (by simpa only [pow_two] using hb)
  have hmul : (bitEncode rows).length ≤ 201 * B ^ 4 := by
    have hb : 2 * (100 * B ^ 2) + 1 ≤ 201 * B ^ 2 := by nlinarith
    have hm := hR.trans (Nat.mul_le_mul hlen hb)
    nlinarith
  change (bitEncode (i.2.2.1.length, i.2.2.2.length, rows)).length ≤ 220 * B ^ 4
  have heS := (size_le_self _).trans hS
  have heT := (size_le_self _).trans hT
  have hpow : B ≤ B ^ 4 := by
    simpa using Nat.pow_le_pow_right hB (show 1 ≤ 4 by decide)
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

private theorem check_complete {i : SchemeInstance} {x : Bits}
    (hx : bitDecode x = some i) (hi : WellFormed i)
    (hf : StrongInequivalenceOfIanovSchemesFeasible i) :
    ∃ c : Certificate, checkGate (i, c) ∧ (bitEncode c).length ≤
      220 * (x.length + 1) ^ 4 := by
  have hb : InputBounds i x.length := by
    -- Each symbol is the first field of an instruction's tail. Its frame covers even
    -- the extra bit that normalizing a noncanonical binary number can introduce.
    have symbol {s : Bits} {S : IanovScheme} (hs : bitDecode s = some S) :
        ∀ q ∈ S, q.2.1.size ≤ s.length := by
      have hsum := sum_le_of_decode (fun q : ℕ × ℕ × ℕ × ℕ => q.2.1.size) (fun b q hq => by
        obtain ⟨_, r, rfl, _, hr⟩ := decoded_pair_parts hq
        obtain ⟨u, _, rfl, hu, _⟩ := decoded_pair_parts hr
        have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le u
        rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
          BinaryNatEncoding.length_encodeNat, Option.some.inj hu] at h
        exact h.trans (by simp only [List.length_append, length_delimit]; omega)) hs
      exact fun q hq => (List.le_sum_of_mem (List.mem_map_of_mem hq)).trans hsum
    obtain ⟨_, y, rfl, _, hy⟩ := decoded_pair_parts hx
    obtain ⟨_, z, rfl, _, hz⟩ := decoded_pair_parts hy
    obtain ⟨s, t, rfl, hs, ht⟩ := decoded_pair_parts hz
    simp only [InputBounds, List.length_append, length_delimit, List.mem_append]
    refine ⟨(decoded_list_length_le hs).trans (by omega),
      (decoded_list_length_le ht).trans (by omega), fun q hq => ?_⟩
    exact hq.elim (fun h => (symbol hs q h).trans (by omega))
      (fun h => (symbol ht q h).trans (by omega))
  rcases feasible_iff.mp hf with h | h
  · obtain ⟨c, hc, hl⟩ := bounded_certificate (x := x) hb hi h
    exact ⟨c, Or.inl hc, hl⟩
  · have hbounds : InputBounds (swap i) x.length :=
      ⟨hb.2.1, hb.1, fun q hq => hb.2.2 q (by simpa [swap, List.mem_append, or_comm] using hq)⟩
    obtain ⟨c, hc, hl⟩ := bounded_certificate (x := x) hbounds ⟨hi.2, hi.1⟩ h
    exact ⟨c, Or.inr hc, hl⟩

private theorem check_sound {i : SchemeInstance}
    {c : Certificate} (hc : checkGate (i, c)) :
    WellFormed i ∧ StrongInequivalenceOfIanovSchemesFeasible i := by
  change orientedGate (i, c) ∨ orientedGate (swap i, c) at hc
  rcases hc with h | h
  · obtain ⟨hw, ht⟩ := oriented_sound h
    exact ⟨hw, feasible_iff.mpr (Or.inl ht)⟩
  · obtain ⟨hw, ht⟩ := oriented_sound h
    exact ⟨⟨hw.2, hw.1⟩, feasible_iff.mpr (Or.inr ht)⟩

section Tests

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem testOn {P : β → Prop} {f : α → β} (hp : Test P) (hf : Readable f) :
    Test (fun x => P (f x)) := by
  obtain ⟨F, hF, he⟩ := hf
  obtain ⟨G, hG, hg⟩ := hp
  exact ⟨_, hF.comp hG, fun s x h => hg _ _ (he s x h)⟩

-- Check the first entry, each adjacent pair and the last entry at their list indices.
private theorem chainTest {p : α → List β} {i l : α → β → Prop} {e : α → β → β → Prop}
    [Decodable β] (hp : Readable p) (d : β)
    (hi : Test fun z : α × β => i z.1 z.2)
    (he : Test fun z : α × β × β => e z.1 z.2.1 z.2.2)
    (hl : Test fun z : α × β => l z.1 z.2) :
    Test fun x => ChainOK (i x) (e x) (l x) (p x) := by
  have indices : Readable (fun x => List.range (p x).length) := by
    obtain ⟨P, hP, h⟩ := hp
    obtain ⟨C, hC, hc⟩ := Decodable.canon (α := List β)
    obtain ⟨F, hF, hf⟩ := PolyRaw.rangeLength (α := β)
    refine ⟨_, (hP.comp hC).comp hF, fun s x hs => ?_⟩
    simp only [Function.comp_apply, hc _ _ (h s x hs), hf, bitDecode_bitEncode]
  have indexed (x : α) : ChainOK (i x) (e x) (l x) (p x) ↔
      0 < (p x).length ∧ i x ((p x).getD 0 d) ∧ ∀ j ∈ List.range (p x).length,
        (j + 1 < (p x).length → e x ((p x).getD j d) ((p x).getD (j + 1) d)) ∧
        (j + 1 = (p x).length → l x ((p x).getD j d)) := by
    rw [chainOK_index d]
    simp only [List.mem_range]
    constructor
    · rintro ⟨n, hn, h₀, hstep, hlast⟩
      refine ⟨by omega, h₀, fun j _ => ⟨fun hj => hstep j (by omega), fun hj => ?_⟩⟩
      rwa [show j = n by omega]
    · rintro ⟨hpos, h₀, hnext⟩
      exact ⟨(p x).length - 1, by omega, h₀, fun j hj => (hnext j (by omega)).1 (by omega),
        (hnext _ (by omega)).2 (by omega)⟩
  simp only [indexed]
  have hx : Readable (fun x : α => x) := Readable.input
  have hj : Readable (fun z : α × ℕ => z.2) := Readable.input.snd
  have hk := hj.add (.const 1)
  have hb := hp.lift.get hj d
  apply Test.and (Test.lt (.const 0) hp.len)
  apply Test.and (testOn hi (hx.pair (hp.get (.const 0) d)))
  apply Test.all indices
  exact ((Test.lt hk hp.len.lift).imp (testOn he (hx.lift.pair (hb.pair (hp.lift.get hk d))))).and
    ((Test.eq hk hp.len.lift).imp (testOn hl (hx.lift.pair hb)))

private theorem wellFormedTest {f p n : α → ℕ} {S : α → IanovScheme}
    (hf : Readable f) (hp : Readable p) (hn : Readable n) (hs : Readable S) :
    Test (fun x => wellFormedGate (f x) (p x) (n x) (S x)) := by
  unfold wellFormedGate
  apply Test.and (Test.eq hs.len hn)
  apply Test.and
  · apply Test.all hs
    have h : Readable (fun z : α × ℕ × ℕ × ℕ × ℕ => z.2) := Readable.input.snd
    have a := h.fst
    have r := h.snd.fst
    have j := h.snd.snd.fst
    have k := h.snd.snd.snd
    have z : Readable (fun _ : α × ℕ × ℕ × ℕ × ℕ => (0 : ℕ)) := .const 0
    have assign := (Test.eq a z).and ((Test.lt r hf.lift).and ((Test.eq j z).and (Test.eq k z)))
    have branch := (Test.eq a (.const 1)).and ((Test.lt r hp.lift).and ((Test.lt z j).and
      ((Test.lt hn.lift j).not.and ((Test.lt z k).and (Test.lt hn.lift k).not))))
    have halt := (Test.eq a (.const 2)).and ((Test.eq r z).and ((Test.eq j z).and (Test.eq k z)))
    exact assign.or (branch.or halt)
  · have ht {γ : Type} [BitstringEncoding γ] : Test (fun _ : γ => True) := by
      simpa using Test.eq (Readable.const (Γ := γ) 0) (.const 0)
    apply chainTest hs (2, 0, 0, 0) ht ht
    exact (Test.eq Readable.input.snd.fst (.const 0)).not

private theorem traceTest {S : α → IanovScheme} {n : α → ℕ} {v : α → List ℕ} {t : α → Trace}
    (hs : Readable S) (hn : Readable n) (hv : Readable v) (ht : Readable t) :
    Test (fun x => traceGate (S x) (n x) (v x) (t x)) := by
  unfold traceGate
  apply Test.and (Test.lt ht.fst hn)
  apply Test.and (Test.eq ht.snd.snd.len (hn.add (.const 1)))
  apply chainTest ht.snd.snd (0, false)
  · exact Test.eq Readable.input.snd.fst ht.fst.lift
  · have h : Readable (fun z : α × (ℕ × Bool) × (ℕ × Bool) => z.2) := Readable.input.snd
    have c := h.fst.fst
    have d := h.snd.fst
    have next := d.add (.const 1)
    have q := hs.lift.get c (2, 0, 0, 0)
    have tag := Test.eq q.fst (.const 1)
    have markedTest := Test.mem q.snd.fst hv.lift
    simpa [CheckedJump] using (tag.and ((markedTest.and (Test.eq next q.snd.snd.fst)).or
      (markedTest.not.and (Test.eq next q.snd.snd.snd)))).or (tag.not.and (Test.eq d c))
  · exact Test.eq Readable.input.snd.fst ht.snd.fst.lift

end Tests

private theorem orientedTest : Test orientedGate := by
  have h : Readable (fun z : SchemeInstance × Certificate => z) := Readable.input
  have s := h.fst.snd.snd.fst
  have t := h.fst.snd.snd.snd
  have m := h.snd.fst
  have n := h.snd.snd.fst
  have rows := h.snd.snd.snd
  have r : Readable (fun z : (SchemeInstance × Certificate) × Row => z.2) := Readable.input.snd
  unfold orientedGate
  apply Test.and (wellFormedTest h.fst.fst h.fst.snd.fst m s)
  apply Test.and (wellFormedTest h.fst.fst h.fst.snd.fst n t)
  apply Test.and
  · apply Test.all rows
    exact (traceTest s.lift m.lift r.fst r.snd.snd.fst).and ((Test.eq r.snd.fst (.const 0)).or
      ((Test.eq r.snd.fst (.const 1)).and (traceTest t.lift n.lift r.fst r.snd.snd.snd)))
  apply chainTest rows ([], 0, (0, 0, []), (0, 0, []))
  · exact (Test.eq (.const 1) r.snd.fst).and ((Test.eq (.const 0) r.snd.snd.fst.fst).and
      (Test.eq (.const 0) r.snd.snd.snd.fst))
  · have p : Readable (fun z : (SchemeInstance × Certificate) × Row × Row => z.2) :=
      Readable.input.snd
    have lc := p.fst.snd.snd.fst.snd.fst
    have rc := p.fst.snd.snd.snd.snd.fst
    have L := s.lift.get lc (2, 0, 0, 0)
    have R := t.lift.get rc (2, 0, 0, 0)
    have matched := (Test.eq p.fst.snd.fst (.const 1)).and
      ((Test.eq R.fst (.const 0)).and (Test.eq L.snd.fst R.snd.fst))
    apply Test.and (Test.eq L.fst (.const 0))
    apply Test.and (Test.eq p.snd.snd.snd.fst.fst (lc.add (.const 1)))
    exact (matched.and ((Test.eq p.snd.snd.fst (.const 1)).and
      (Test.eq p.snd.snd.snd.snd.fst (rc.add (.const 1))))).or
        (matched.not.and (Test.eq p.snd.snd.fst (.const 0)))
  · exact (Test.eq (s.lift.get r.snd.snd.fst.snd.fst (2, 0, 0, 0)).fst (.const 2)).and
      ((Test.eq r.snd.fst (.const 0)).or
        (Test.eq (t.lift.get r.snd.snd.snd.snd.fst (2, 0, 0, 0)).fst (.const 2)).not)

private theorem checkPoly : Test checkGate := by
  have h : Readable (fun z : SchemeInstance × Certificate => z) := Readable.input
  have i := h.fst
  have swapped := i.fst.pair (i.snd.fst.pair (i.snd.snd.snd.pair i.snd.snd.fst))
  exact orientedTest.or (testOn orientedTest (swapped.pair h.snd))

/-- **STRONG INEQUIVALENCE OF IANOV SCHEMES belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time.

For membership: Rutledge (1964), per Garey and Johnson (1979), [PO16]. -/
public theorem strongInequivalenceOfIanovSchemes_mem_NP :
    strongInequivalenceOfIanovSchemesDec ∈ Cslib.Complexity.NP := by
  classical
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ StrongInequivalenceOfIanovSchemesFeasible i)
    (check := fun i c => checkGate (i, c))
    (fun _ h => h.comp (Decodable.isSome (α := SchemeInstance)))
    (fun _ h => h.comp (Decodable.isSome (α := Certificate)))
    (Polynomial.C 220 * (Polynomial.X + 1) ^ 4) (fun x => ?_) checkPoly
    (fun _ _ h => check_sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := SchemeInstance) x <;> simp [strongInequivalenceOfIanovSchemesDec, hx]
  · obtain ⟨c, hc, hl⟩ := check_complete hx hg.1 hg.2
    exact ⟨c, hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceOfIanovSchemes
