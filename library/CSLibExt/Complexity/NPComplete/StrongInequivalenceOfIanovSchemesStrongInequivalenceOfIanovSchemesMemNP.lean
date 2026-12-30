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
import CSLibExt.Foundations.Semantics.LTS.LoopFreePaths
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Fintype.Card

/-!
# Strong inequivalence of Ianov schemes belongs to NP

For well-formed schemes `S` and `T` over the same symbols, suppose some interpretation and
initial value make `S` halt with a value that `T` does not halt with. Starting at instruction
one in both schemes, a separating path exists with at most `S.length * (T.length + 1)` rounds,
including the final halt. Each row records the starting counters and a shared predicate
valuation. The verifier computes the test jumps and stops tracking `T` once the assignments
diverge. It checks well-formedness and tries both orientations.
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
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_cons length_bitEncode_le_of_mem
  length_bitEncode_list_le length_bitEncode_prod length_bitEncode_sublist size_le_self)

private def schemeCheck (f p : ℕ) (S : IanovScheme) : Bool :=
  decide (0 < S.length) && (List.range S.length).all fun c =>
    let q := S.getD c (2, 0, 0, 0)
    decide (q.2.1 < f ∧ (q.1 = 0 ∧ q.2.2 = (0, 0)) ∧ c + 1 < S.length) ||
      (decide (q.2.1 < p ∧ q.1 = 1 ∧ 1 ≤ q.2.2.1 ∧ q.2.2.1 ≤ S.length ∧
        1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ S.length) || decide (q = (2, 0, 0, 0)))

private theorem schemeCheck_iff (f p : ℕ) (S : IanovScheme) :
    schemeCheck f p S = true ↔ IsScheme f p S := by
  simp only [schemeCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, List.length_pos_iff, IsScheme]
  refine and_congr Iff.rfl (forall_congr' fun c => forall_congr' fun hc => ?_)
  rw [List.getD_eq_getElem _ _ hc, List.getElem?_eq_getElem hc]
  generalize S[c] = q
  obtain ⟨a, r, j, k⟩ := q
  simp only [Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro (⟨hr, ⟨ha, hjk⟩, hc⟩ | ⟨hr, ha, h⟩ | h)
    · exact .inl ⟨r, hr, ⟨ha, rfl, hjk⟩, hc⟩
    · exact .inr (.inl ⟨r, hr, j, k, ⟨ha, rfl, rfl, rfl⟩, h⟩)
    · exact .inr (.inr h)
  · rintro (⟨s, hs, ⟨ha, rfl, hjk⟩, hc⟩ | ⟨s, hs, i, l, ⟨ha, rfl, rfl, rfl⟩, h⟩ | h)
    · exact .inl ⟨hs, ⟨ha, hjk⟩, hc⟩
    · exact .inr (.inl ⟨hs, ha, h⟩)
    · exact .inr (.inr h)

private def marked (l : List ℕ) (r : ℕ) : Bool := decide (r ∈ l)

-- The first field distinguishes assignment, loop and halt. Only assignments carry data.
private def Outcome.code : Outcome → ℕ × ℕ × ℕ
  | .assign r d => (0, r, d)
  | .loop => (1, 0, 0)
  | .halt => (2, 0, 0)

private def event (S : IanovScheme) (v : List ℕ) (c : ℕ) : ℕ × ℕ × ℕ :=
  (round S (marked v) c).code

private theorem jump_eq (S : IanovScheme) (v : List ℕ) (c : ℕ) :
    jump S (marked v) c =
      let q := S.getD c (2, 0, 0, 0)
      if q.1 = 1 then (if q.2.1 ∈ v then q.2.2.1 - 1 else q.2.2.2 - 1) else c := by
  rcases h : S[c]? with _ | ⟨_ | (_ | a), r, j, k⟩ <;>
    simp [jump, marked, List.getD_eq_getElem?_getD, h]

private theorem outcome_code (S : IanovScheme) (c : ℕ) :
    (outcome S c).code =
      let q := S.getD c (1, 0, 0, 0)
      if q.1 = 0 then (0, q.2.1, c + 1) else if q = (2, 0, 0, 0) then (2, 0, 0) else (1, 0, 0) := by
  simp only [outcome, List.getD_eq_getElem?_getD]
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; rw [h]; rfl
  · rename_i h₀ h₂
    cases h : S[c]? with
    | none => rfl
    | some q =>
      obtain ⟨a, r, j, k⟩ := q
      have ha : a ≠ 0 := by rintro rfl; exact h₀ r j k h
      have hn : (a, r, j, k) ≠ (2, 0, 0, 0) := fun e => h₂ (h.trans (congrArg some e))
      simp only [Outcome.code, Option.getD_some, ha, hn, ↓reduceIte]

-- Even for malformed schemes a jump either keeps the counter or uses a target from the input.
private theorem polyEvent :
    PolyRaw (fun z : IanovScheme × List ℕ × ℕ => event z.1 z.2.1 z.2.2) := by
  have hi := PolyRaw.iterate_ctx (c := fun z : IanovScheme × List ℕ × ℕ => z.2.2)
    (l := fun z => z.1) (g := fun z => jump z.1 (marked z.2.1)) (by fun_prop) (by fun_prop)
    (by simp only [jump_eq]; fun_prop) Polynomial.X (by
      rintro ⟨S, v, c⟩ t -
      simp only [Polynomial.eval_X, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      induction t with
      | zero => rw [iterate_zero_apply]; omega
      | succ t ih =>
        rw [iterate_succ_apply']
        unfold jump
        split
        · rename_i r j k h
          have hb := length_bitEncode_le_of_mem (List.mem_of_getElem? h)
          simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hb
          split
          · exact (Nat.size_le_size (Nat.sub_le j 1)).trans (by omega)
          · exact (Nat.size_le_size (Nat.sub_le k 1)).trans (by omega)
        · exact ih)
  simp only [event, round, outcome_code]
  fun_prop

private theorem event_comp {α : Type} [BitstringEncoding α] {S : α → IanovScheme}
    {v : α → List ℕ} {c : α → ℕ} (hs : PolyRaw S) (hv : PolyRaw v) (hc : PolyRaw c) :
    PolyRaw (fun x => event (S x) (v x) (c x)) :=
  (hs.pair (hv.pair hc)).comp polyEvent

attribute [local fun_prop] event_comp PolyRaw.le

-- A row stores the true symbols, the first counter, and the second counter plus one
-- (zero means that the second scheme is no longer tracked).
private abbrev Row := List ℕ × ℕ × ℕ

private def counter : Option ℕ → ℕ
  | none => 0
  | some d => d + 1

private def tracked : ℕ → Option ℕ
  | 0 => none
  | d + 1 => some d

private theorem tracked_eq (d : ℕ) (p : Option ℕ) : tracked d = p ↔ d = counter p := by
  cases d <;> cases p <;> simp [tracked, counter]

private def rowPC (r : Row) : PC := (r.2.1, tracked r.2.2)

private def rowLabel (S : IanovScheme) (r : Row) : Label :=
  ((event S r.1 r.2.1).2.1, marked r.1)

private def advanceCheck (S T : IanovScheme) (r t : Row) : Bool :=
  let L := event S r.1 r.2.1
  let R := event T r.1 (r.2.2 - 1)
  decide (L.1 = 0 ∧ L.2.2 = t.2.1 ∧
    t.2.2 = if 0 < r.2.2 ∧ R.1 = 0 ∧ R.2.1 = L.2.1 then R.2.2 + 1 else 0)

private theorem advanceCheck_iff (S T : IanovScheme) (r t : Row) :
    advanceCheck S T r t = true ↔ Advance S T (rowPC r) (rowLabel S r) (rowPC t) := by
  unfold advanceCheck Advance rowPC rowLabel event
  dsimp only
  rw [decide_eq_true_eq, tracked_eq]
  cases round S (marked r.1) r.2.1 with
  | halt | loop => simp [Outcome.code]
  | assign s e =>
    cases r.2.2 with
    | zero => simp [follow, tracked, counter, Outcome.code]
    | succ d =>
      cases ht : round T (marked r.1) d with
      | halt | loop => simp [follow, tracked, counter, Outcome.code, ht]
      | assign a b => by_cases ha : a = s <;> simp [follow, tracked, counter, Outcome.code, ht, ha]

private def finalCheck (S T : IanovScheme) (r : Row) : Bool :=
  decide ((event S r.1 r.2.1).1 = 2) &&
    (decide (r.2.2 = 0) || !decide ((event T r.1 (r.2.2 - 1)).1 = 2))

private theorem finalCheck_iff (S T : IanovScheme) (r : Row) :
    finalCheck S T r = true ↔ Accept S T (rowPC r) (marked r.1) := by
  have halt (o : Outcome) : o.code.1 = 2 ↔ o = .halt := by cases o <;> simp [Outcome.code]
  cases h : r.2.2 <;> simp [finalCheck, event, halt, Accept, rowPC, h, tracked]

private def rowAt (rows : List Row) (j : ℕ) : Row := rows.getD j ([], 0, 0)

private def oriented (S T : IanovScheme) (rows : List Row) : Bool :=
  decide (0 < rows.length) && decide ((rowAt rows 0).2 = (0, 1)) &&
    (List.range rows.length).all fun j =>
      if j + 1 < rows.length then advanceCheck S T (rowAt rows j) (rowAt rows (j + 1))
      else finalCheck S T (rowAt rows j)

private theorem oriented_iff (S T : IanovScheme) (rows : List Row) :
    oriented S T rows = true ↔ ∃ n, rows.length = n + 1 ∧ rowPC (rowAt rows 0) = (0, some 0) ∧
      (∀ j < n, Advance S T (rowPC (rowAt rows j)) (rowLabel S (rowAt rows j))
        (rowPC (rowAt rows (j + 1)))) ∧
      Accept S T (rowPC (rowAt rows n)) (marked (rowAt rows n).1) := by
  have start (r : Row) : r.2 = (0, 1) ↔ rowPC r = (0, some 0) := by
    rw [rowPC, Prod.ext_iff, Prod.ext_iff, tracked_eq]; rfl
  simp only [oriented, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, start]
  constructor
  · rintro ⟨⟨hpos, h₀⟩, h⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    refine ⟨n, hn, h₀, fun j hj => (advanceCheck_iff ..).mp ?_, (finalCheck_iff ..).mp ?_⟩
    · simpa only [ite_eq_left (show j + 1 < rows.length by omega)] using h j (by omega)
    · simpa only [ite_eq_right (show ¬ n + 1 < rows.length by omega)] using h n (by omega)
  · rintro ⟨n, hn, h₀, he, hf⟩
    refine ⟨⟨by omega, h₀⟩, fun j hj => ?_⟩
    split
    · exact (advanceCheck_iff ..).mpr (he j (by omega))
    · rw [show j = n by omega]
      exact (finalCheck_iff ..).mpr hf

private theorem oriented_sound {a b : ℕ} {S T : IanovScheme} (hs : IsScheme a b S)
    (ht : IsScheme a b T) {rows : List Row} (h : oriented S T rows = true) : Separates S T := by
  obtain ⟨n, _, h₀, he, hf⟩ := (oriented_iff ..).mp h
  let path j := rowPC (rowAt rows j)
  have hv (j : ℕ) (hj : j ≤ n) : ValidPC S T (path j) := by
    induction j with
    | zero => rw [show path 0 = _ from h₀]; exact valid_start hs ht
    | succ j ih =>
      have hp := ih (by omega)
      obtain ⟨hS, hT⟩ := he j hj
      exact ⟨round_assign_lt hs hp.1 hS, fun d hd => follow_lt ht hp.2 (hT.symm.trans hd)⟩
  obtain ⟨hp, hq⟩ := sound_path hs ht path (fun j => rowLabel S (rowAt rows j)) n hv he hf
  rw [show path 0 = _ from h₀] at hp hq
  exact ⟨Option ℕ, _, _, some 0, some n, hp, hq 0 rfl⟩

private theorem getD_ofFn {α : Type} {n j : ℕ} (f : Fin n → α) (d : α) (h : j < n) :
    (List.ofFn f).getD j d = f ⟨j, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]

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
  (trueSymbols S T u, p.1, counter p.2)

private theorem mkRow_pc (S T : IanovScheme) (p : PC) (u : ℕ → Bool) :
    rowPC (mkRow S T p u) = p := by
  obtain ⟨c, _ | d⟩ := p <;> rfl

private theorem mkRow_advance {S T : IanovScheme} {p q : PC} {l : Label}
    (h : Advance S T p l q) :
    Advance S T (rowPC (mkRow S T p l.2)) (rowLabel S (mkRow S T p l.2)) q := by
  rw [mkRow_pc]
  have hS := trueSymbols_round l.2 (A := S) (S := S) (T := T)
    (fun _ h => List.mem_append_left _ h)
  have hT := trueSymbols_round l.2 (A := T) (S := S) (T := T)
    (fun _ h => List.mem_append_right _ h)
  simpa only [Advance, rowLabel, event, mkRow, hS, h.1, Outcome.code, follow, hT, true_and]
    using h.2

private theorem mkRow_accept {S T : IanovScheme} {p : PC} {u : ℕ → Bool}
    (h : Accept S T p u) :
    Accept S T (rowPC (mkRow S T p u)) (marked (mkRow S T p u).1) := by
  rw [mkRow_pc]
  have hS := trueSymbols_round u (A := S) (S := S) (T := T)
    (fun _ h => List.mem_append_left _ h)
  have hT := trueSymbols_round u (A := T) (S := S) (T := T)
    (fun _ h => List.mem_append_right _ h)
  simpa only [mkRow, Accept, hS, hT] using h

private theorem row_length {S T : IanovScheme} {p : PC} (hp : ValidPC S T p) (u : ℕ → Bool) :
    (bitEncode (mkRow S T p u)).length ≤ 4 * (bitEncode (S ++ T)).length + 2 := by
  have hv : (bitEncode (trueSymbols S T u)).length ≤ (bitEncode (S ++ T)).length := by
    unfold trueSymbols
    apply (length_bitEncode_sublist (List.filter_sublist ..)).trans
    generalize S ++ T = xs
    induction xs with
    | nil => exact le_rfl
    | cons q xs ih =>
      simp only [List.map_cons, length_bitEncode_cons, length_bitEncode_prod]
      omega
  have hd : counter p.2 ≤ T.length := by
    cases h : p.2 with
    | none => exact Nat.zero_le _
    | some d => exact hp.2 d h
  have hlen := PolyRaw.length_le_encode_list (S ++ T)
  rw [List.length_append] at hlen
  simp only [mkRow, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  have hc := (size_le_self _).trans hp.1.le
  have ht := (size_le_self _).trans hd
  omega

private theorem oriented_complete {a b B : ℕ} {S T : IanovScheme} (hs : IsScheme a b S)
    (ht : IsScheme a b T) (hf : Separates S T) (hb : (bitEncode (S ++ T)).length ≤ B) :
    ∃ rows, oriented S T rows = true ∧ (bitEncode rows).length ≤ 8 * (B + 1) ^ 3 := by
  classical
  obtain ⟨D, F, P, x, v, ⟨N, hN⟩, hn⟩ := hf
  have hv := valid_start hs ht
  obtain ⟨path, n, hzero, hrun, hvalid, ⟨last, hlast⟩, hlen⟩ :=
    shortest_accept hv (reaches_accept hs ht F P v N (0, some 0) x hv hN (by
      intro d hd
      have hd' : 0 = d := Option.some.inj hd
      exact hd' ▸ hn))
  let label (j : ℕ) : Label := if h : j < n then (hrun j h).choose else (0, last)
  have lstep (j : ℕ) (hj : j < n) : Advance S T (path j) (label j) (path (j + 1)) := by
    simpa only [label, dite_eq_left hj] using (hrun j hj).choose_spec.2.1
  let rows := List.ofFn fun j : Fin (n + 1) => mkRow S T (path j.val) (label j.val).2
  refine ⟨rows, (oriented_iff ..).mpr ⟨n, List.length_ofFn, ?_, ?_, ?_⟩, ?_⟩
  · rw [rowAt, getD_ofFn _ _ (by omega), mkRow_pc, hzero]
  · intro j hj
    rw [rowAt, rowAt, getD_ofFn _ _ (by omega), getD_ofFn _ _ (by omega)]
    simpa only [mkRow_pc] using mkRow_advance (lstep j hj)
  · rw [rowAt, getD_ofFn _ _ (by omega)]
    exact mkRow_accept (by simpa [label] using hlast)
  · have hsum := (PolyRaw.length_le_encode_list (S ++ T)).trans hb
    rw [List.length_append] at hsum
    have hcount : rows.length ≤ (B + 1) ^ 2 := by
      rw [List.length_ofFn, pow_two]
      exact hlen.trans (Nat.mul_le_mul (by omega) (by omega))
    have hrows := length_bitEncode_list_le (l := rows) (m := 4 * B + 2) (fun r hr => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      exact (row_length (hvalid j.val (by omega)) _).trans (by omega))
    calc
      _ ≤ (B + 1) ^ 2 * (8 * (B + 1)) := hrows.trans (Nat.mul_le_mul hcount (by omega))
      _ = _ := by ring

private def check (z : SchemeInstance × List Row) : Bool :=
  let S := z.1.2.2.1
  let T := z.1.2.2.2
  schemeCheck z.1.1 z.1.2.1 S && schemeCheck z.1.1 z.1.2.1 T &&
    (oriented S T z.2 || oriented T S z.2)

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [schemeCheck, oriented, rowAt, advanceCheck, finalCheck]
  fun_prop

private theorem check_iff (i : SchemeInstance) (rows : List Row) :
    check (i, rows) = true ↔ WellFormed i ∧
      (oriented i.2.2.1 i.2.2.2 rows = true ∨ oriented i.2.2.2 i.2.2.1 rows = true) := by
  simp only [check, Bool.and_eq_true, schemeCheck_iff, Bool.or_eq_true, WellFormed]

/-- **STRONG INEQUIVALENCE OF IANOV SCHEMES belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time.

For membership: Rutledge (1964), per Garey and Johnson (1979), [PO16]. -/
public theorem strongInequivalenceOfIanovSchemes_mem_NP :
    strongInequivalenceOfIanovSchemesDec ∈ Cslib.Complexity.NP := by
  classical
  have hS : PolyCanonical IanovScheme := polyCanonical_list (polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
  have hS' : PolyDecodable IanovScheme := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod hS hS)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod hS' hS')))
    (polyCanonical_list (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_list (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (P := fun i => WellFormed i ∧ StrongInequivalenceOfIanovSchemesFeasible i)
    (fun x => ?_) polyCheck (fun i rows h => ?_) (Polynomial.C 8 * (Polynomial.X + 1) ^ 3)
    (fun i hi => ?_)
  · cases hx : bitDecode (α := SchemeInstance) x <;> simp [strongInequivalenceOfIanovSchemesDec, hx]
  · obtain ⟨hw, h⟩ := (check_iff i rows).mp h
    exact ⟨hw, feasible_iff.mpr (h.imp (oriented_sound hw.1 hw.2) (oriented_sound hw.2 hw.1))⟩
  · obtain ⟨hw, hf⟩ := hi
    rcases feasible_iff.mp hf with h | h
    · obtain ⟨rows, he, hl⟩ := oriented_complete (B := (bitEncode i).length) hw.1 hw.2 h (by
        simp only [PolyRaw.encode_append, List.length_append, length_bitEncode_prod]; omega)
      exact ⟨rows, (check_iff ..).mpr ⟨hw, .inl he⟩, by simpa using hl⟩
    · obtain ⟨rows, he, hl⟩ := oriented_complete (B := (bitEncode i).length) hw.2 hw.1 h (by
        simp only [PolyRaw.encode_append, List.length_append, length_bitEncode_prod]; omega)
      exact ⟨rows, (check_iff ..).mpr ⟨hw, .inr he⟩, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceOfIanovSchemes
