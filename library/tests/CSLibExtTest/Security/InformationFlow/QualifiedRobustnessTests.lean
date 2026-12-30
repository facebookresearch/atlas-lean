/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.InformationFlow.QualifiedRobustness

/-!
# Tests for qualified robustness

* A context without endorsements has qualified robustness exactly when it is robust.
* Strong indistinguishability asks every trace to terminate, not only one of them.
* A release that an attacker influences through an endorsed value has qualified robustness, and the
  same release without the endorsement has not.
-/

namespace Cslib.Security.InformationFlow.Tests

open Cslib.IMP (State Cmd)
open QualifiedRobustness
open RobustDeclassification (Label FairAttack AttackAtLevel Visible observations ofAttack readLevel
  robustDeclassification)

variable {L : Type*}

private abbrev Event (L : Type*) := Label L × Configuration L

-- Each occurrence of an endorsement takes any value on its own, whatever the memory holds.
example (M : State) (ℓ : L) :
    3 ∈ (AExp.sub (.endorse (.var 0) ℓ) (.endorse (.var 0) ℓ)).values M :=
  ⟨3, trivial, 0, trivial, rfl⟩

/-! ### Existence of traces -/

private theorem aexp_values_nonempty (e : AExp L) (M : State) : (e.values M).Nonempty := by
  induction e <;> simp_all [AExp.values, Set.image2_nonempty_iff]

private theorem bexp_values_nonempty (b : BExp L) (M : State) : (b.values M).Nonempty := by
  induction b <;> simp_all [BExp.values, Set.image2_nonempty_iff, aexp_values_nonempty]

-- Only `skip` has no step.
private theorem exists_step (c : Command L) (M : State) :
    c = .skip ∨ ∃ label r, Step (c, M) label r := by
  induction c with
  | skip => exact .inl rfl
  | assign _ e | declassify _ e =>
    obtain ⟨v, hv⟩ := aexp_values_nonempty e M
    exact .inr ⟨_, _, by constructor; exact hv⟩
  | seq c d ih _ =>
    obtain rfl | ⟨label, ⟨c', M'⟩, h⟩ := ih
    · exact .inr ⟨_, _, .seqSkip d M⟩
    · exact .inr ⟨_, _, .seqStep h⟩
  | ite b _ _ _ _ =>
    obtain ⟨_ | _, hv⟩ := bexp_values_nonempty b M
    · exact .inr ⟨_, _, .iteFalse hv⟩
    · exact .inr ⟨_, _, .iteTrue hv⟩
  | «while» b c _ => exact .inr ⟨_, _, .whileStep b c M⟩

-- If all traces of `q` terminate, then `q` has a terminating trace.
private theorem exists_terminatingTrace {q : Configuration L}
    (h : ∀ τ ∈ traces q, τ.Terminates) : ∃ t, TerminatingTrace q t := by
  by_contra hq
  have key (r : {r : Configuration L // ¬∃ t, TerminatingTrace r t}) :
      ∃ (label : Label L) (r' : {r : Configuration L // ¬∃ t, TerminatingTrace r t}),
        Step r.1 label r'.1 := by
    obtain ⟨⟨c, M⟩, hr⟩ := r
    obtain rfl | ⟨label, r', h⟩ := exists_step c M
    · exact (hr ⟨[], rfl⟩).elim
    · exact ⟨label, ⟨r', fun ⟨t, ht⟩ => hr ⟨(label, r') :: t, h, ht⟩⟩, h⟩
  choose label next hn using key
  refine h (.infinite q fun n => (label (next^[n] ⟨q, hq⟩), (next^[n + 1] ⟨q, hq⟩).1))
    ⟨rfl, hn ⟨q, hq⟩, fun n => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact hn _

/-! ### Contexts without endorsements -/

private abbrev Base (L : Type*) := RobustDeclassification.Configuration L

private def embed (q : Base L) : Configuration L := (ofCommand q.1, q.2)

private theorem values_ofAExp (e : IMP.AExp) (M : State) :
    (ofAExp e : AExp L).values M = {e.eval M} := by
  induction e <;> simp_all [ofAExp, AExp.values]

private theorem values_ofBExp (b : IMP.BExp) (M : State) :
    (ofBExp b : BExp L).values M = {b.eval M} := by
  induction b <;> simp_all [ofBExp, BExp.values, IMP.BExp.eval, values_ofAExp]

private theorem step_embed {q q' : Base L} {label : Label L}
    (h : RobustDeclassification.Step q label q') : Step (embed q) label (embed q') := by
  induction h with
  | assign | declassify => constructor; simp [values_ofAExp]
  | iteTrue h | iteFalse h => constructor; simp [values_ofBExp, h]
  | seqStep _ ih => exact .seqStep ih
  | _ => constructor

private theorem exists_of_step_embed {q : Base L} {label : Label L} {r : Configuration L}
    (h : Step (embed q) label r) :
    ∃ q', r = embed q' ∧ RobustDeclassification.Step q label q' := by
  obtain ⟨c, M⟩ := q
  induction c generalizing r with
  | skip => cases h
  | assign | declassify =>
    rcases h with h | h
    rw [values_ofAExp] at h
    cases h
    exact ⟨_, rfl, by constructor⟩
  | seq c d ih _ =>
    simp only [embed, ofCommand] at h
    generalize hc : ofCommand c = c₀ at h
    cases h with
    | seqSkip =>
      cases c <;> simp [ofCommand] at hc
      exact ⟨_, rfl, .seqSkip d M⟩
    | seqStep h =>
      subst hc
      obtain ⟨q, hq, h'⟩ := ih h
      cases hq
      exact ⟨(.seq q.1 d, q.2), rfl, .seqStep h'⟩
  | ite b c d _ _ =>
    cases h with
    | iteTrue h => exact ⟨_, rfl, .iteTrue (by rw [values_ofBExp] at h; exact h.symm)⟩
    | iteFalse h => exact ⟨_, rfl, .iteFalse (by rw [values_ofBExp] at h; exact h.symm)⟩
  | «while» b c _ =>
    cases h
    exact ⟨_, rfl, .whileStep b c M⟩

private theorem terminatingTrace_embed_iff {q : Base L} {t : List (Event L)} :
    TerminatingTrace (embed q) t ↔ ∃ t₀, t = t₀.map (fun e => (e.1, embed e.2)) ∧
      RobustDeclassification.TerminatingTrace q t₀ := by
  constructor
  · intro h
    induction t generalizing q with
    | nil =>
      obtain ⟨c, M⟩ := q
      cases c <;> simp [TerminatingTrace, embed, ofCommand] at h
      exact ⟨[], rfl, M, .nil _⟩
    | cons e t ih =>
      obtain ⟨label, r⟩ := e
      obtain ⟨q', rfl, hs⟩ := exists_of_step_embed h.1
      obtain ⟨t₀, rfl, M, ht⟩ := ih h.2
      exact ⟨(label, q') :: t₀, rfl, M, .cons hs ht⟩
  · rintro ⟨t₀, rfl, M, h⟩
    generalize hr : ((.skip, M) : Base L) = r at h
    induction h with
    | nil => subst hr; rfl
    | cons hs _ ih => exact ⟨step_embed hs, ih hr⟩

private theorem step_unique {q q₁ q₂ : Base L} {l₁ l₂ : Label L}
    (h₁ : RobustDeclassification.Step q l₁ q₁) (h₂ : RobustDeclassification.Step q l₂ q₂) :
    l₁ = l₂ ∧ q₁ = q₂ := by
  induction h₁ generalizing l₂ q₂ with
  | seqSkip =>
    cases h₂ with
    | seqSkip => exact ⟨rfl, rfl⟩
    | seqStep h => cases h
  | seqStep h ih =>
    cases h₂ with
    | seqSkip => cases h
    | seqStep h' => simpa using ih h'
  | _ => cases h₂ <;> simp_all

private theorem terminatingTrace_unique {q : Base L} {t₁ t₂ : List (Label L × Base L)}
    (h₁ : RobustDeclassification.TerminatingTrace q t₁)
    (h₂ : RobustDeclassification.TerminatingTrace q t₂) : t₁ = t₂ := by
  obtain ⟨M₁, h₁⟩ := h₁
  obtain ⟨M₂, h₂⟩ := h₂
  induction t₁ generalizing q t₂ with
  | nil =>
    cases h₁
    cases h₂ with
    | nil => rfl
    | cons h => cases h
  | cons _ _ ih =>
    cases h₁ with | cons h h₁ =>
    cases h₂ with
    | nil => cases h
    | cons h' h₂ =>
      obtain ⟨rfl, rfl⟩ := step_unique h h'
      rw [ih h₁ h₂]

private theorem forall_terminates_embed_iff {q : Base L} :
    (∀ τ ∈ traces (embed q), τ.Terminates) ↔ RobustDeclassification.Terminates q := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := exists_terminatingTrace h
    obtain ⟨t₀, -, ht⟩ := terminatingTrace_embed_iff.1 ht
    exact ⟨t₀, ht⟩
  · rintro ⟨t₀, M, h⟩ (_ | ⟨q', t⟩) hτ
    · trivial
    · obtain ⟨-, h₀, hn⟩ := hτ
      induction t₀ generalizing q t with
      | nil => cases h; cases h₀
      | cons _ _ ih =>
        cases h with | cons hs h =>
        obtain ⟨q₁, hq₁, hs'⟩ := exists_of_step_embed h₀
        obtain ⟨-, rfl⟩ := step_unique hs hs'
        exact ih h (fun n => t (n + 1)) (hq₁ ▸ hn 0) fun n => hn (n + 1)

section

variable [LE L] {Γ : Nat → L} {ℓ : L} {q₁ q₂ : Base L}

private theorem highStutterEquiv_embed_iff {t₁ t₂ : List (Label L × Base L)} :
    HighStutterEquiv Γ ℓ (embed q₁) (embed q₂) (t₁.map fun e => (e.1, embed e.2))
        (t₂.map fun e => (e.1, embed e.2)) ↔
      RobustDeclassification.HighStutterEquiv Γ ℓ q₁ q₂ t₁ t₂ := by
  simp [HighStutterEquiv, RobustDeclassification.HighStutterEquiv, embed, observations,
    List.filterMap_map, Function.comp_def]

private theorem weakIndistinguishable_embed_iff :
    WeakIndistinguishable Γ ℓ (embed q₁) (embed q₂) ↔
      RobustDeclassification.WeakIndistinguishable Γ ℓ q₁ q₂ := by
  constructor
  · intro h t₁ t₂ h₁ h₂
    have h₁' := terminatingTrace_embed_iff.2 ⟨t₁, rfl, h₁⟩
    have h₂' := terminatingTrace_embed_iff.2 ⟨t₂, rfl, h₂⟩
    obtain ⟨_, _, ⟨rfl, h'⟩, h⟩ := (h ⟨_, _, rfl, h₁'⟩ ⟨_, _, rfl, h₂'⟩).1 _ _ ⟨rfl, h₁'⟩
    obtain ⟨t, rfl, ht⟩ := terminatingTrace_embed_iff.1 h'
    rwa [terminatingTrace_unique ht h₂, highStutterEquiv_embed_iff] at h
  · rintro h ⟨_, _, rfl, h₁⟩ ⟨_, _, rfl, h₂⟩
    have key {t₁ t₂} (h₁ : TerminatingTrace (embed q₁) t₁) (h₂ : TerminatingTrace (embed q₂) t₂) :
        HighStutterEquiv Γ ℓ (embed q₁) (embed q₂) t₁ t₂ := by
      obtain ⟨_, rfl, h₁'⟩ := terminatingTrace_embed_iff.1 h₁
      obtain ⟨_, rfl, h₂'⟩ := terminatingTrace_embed_iff.1 h₂
      exact highStutterEquiv_embed_iff.2 (h _ _ h₁' h₂')
    exact ⟨fun _ _ ⟨hq, h₁⟩ => ⟨_, _, ⟨rfl, h₂⟩, hq ▸ key h₁ h₂⟩,
      fun _ _ ⟨hq, h₂⟩ => ⟨_, _, ⟨rfl, h₁⟩, hq ▸ key h₁ h₂⟩⟩

private theorem strongIndistinguishable_embed_iff :
    StrongIndistinguishable Γ ℓ (embed q₁) (embed q₂) ↔
      RobustDeclassification.StrongIndistinguishable Γ ℓ q₁ q₂ := by
  simp only [StrongIndistinguishable, RobustDeclassification.StrongIndistinguishable,
    forall_terminates_embed_iff, weakIndistinguishable_embed_iff]

end

private theorem fill_ofContext {n : Nat} (c : RobustDeclassification.Context L n)
    (a : Fin n → Cmd) :
    fill (ofContext c) a = ofCommand (RobustDeclassification.fill c a) := by
  induction c <;> simp_all [ofContext, fill, RobustDeclassification.fill, ofCommand]

private theorem hasQualifiedRobustness_ofContext_iff {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] (Γ : Nat → C × I) (A : C × I) {n : Nat}
    (c : RobustDeclassification.Context (C × I) n) :
    HasQualifiedRobustness Γ A (ofContext c) ↔ (robustDeclassification Γ A).1 n c := by
  simp only [HasQualifiedRobustness, (robustDeclassification Γ A).2, fill_ofContext]
  exact forall₄_congr fun _ _ _ _ => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr (strongIndistinguishable_embed_iff (q₁ := (_, _)) (q₂ := (_, _)))
      (weakIndistinguishable_embed_iff (q₁ := (_, _)) (q₂ := (_, _)))

/-! ### All traces must terminate -/

private theorem weakIndistinguishable_refl [LE L] (Γ : Nat → L) (ℓ : L) (q : Configuration L) :
    WeakIndistinguishable Γ ℓ q q :=
  fun _ _ => ⟨fun q t h => ⟨q, t, h, List.forall₂_same.2 fun _ _ => LowEquiv.refl _ _ _⟩,
    fun q t h => ⟨q, t, h, List.forall₂_same.2 fun _ _ => LowEquiv.refl _ _ _⟩⟩

private def loop (ℓ : L) : Command L := .while (.endorse (.truth true) ℓ) .skip

private def loopTrace (ℓ : L) : Nat → Command L
  | 0 => .ite (.endorse (.truth true) ℓ) (.seq .skip (loop ℓ)) .skip
  | 1 => .seq .skip (loop ℓ)
  | 2 => loop ℓ
  | n + 3 => loopTrace ℓ n

private theorem step_loopTrace (ℓ : L) (M : State) :
    ∀ n, Step (loopTrace ℓ n, M) .internal (loopTrace ℓ (n + 1), M)
  | 0 => .iteTrue trivial
  | 1 => .seqSkip _ _
  | 2 => .whileStep _ _ _
  | n + 3 => step_loopTrace ℓ M n

-- `while endorse(true, ℓ) do skip` can stop at once.
example (ℓ : L) (M : State) : ∃ t, TerminatingTrace (loop ℓ, M) t :=
  ⟨[(_, _), (_, _)], .whileStep .., .iteFalse trivial, rfl⟩

-- It can also run forever. So it is weakly indistinguishable from itself, as every configuration
-- is, but not strongly.
example [LE L] (Γ : Nat → L) (ℓ ℓ' : L) (M : State) :
    ¬StrongIndistinguishable Γ ℓ' (loop ℓ, M) (loop ℓ, M) := fun h =>
  h.1 (.infinite _ fun n => (.internal, loopTrace ℓ n, M))
    ⟨rfl, .whileStep .., step_loopTrace ℓ M⟩

/-! ### An attacker who influences an endorsed value -/

-- Variable `1` is secret and trusted, variable `2` is public and trusted, and the others are
-- public and untrusted. The attacker `(false, true)` reads the public variables and writes the
-- untrusted ones.
private def policy : Nat → Bool × Bool
  | 1 => (true, false)
  | 2 => (false, false)
  | _ => (false, true)

private theorem policy_le {x : Nat} (hx : x ≠ 1) : policy x ≤ (false, true) := by
  obtain _ | _ | _ | x := x
  · decide
  · contradiction
  · decide
  · exact le_rfl

-- `x₂ := declassify(endorse(x₀) * x₁)`.
private def release : Command (Bool × Bool) :=
  .declassify 2 (.mul (.endorse (.var 0) (false, false)) (.var 1)) (false, false)

private theorem attack_step {a : Cmd} (ha : AttackAtLevel policy (false, true) a) {M : State}
    {label : Label (Bool × Bool)} {r : Configuration (Bool × Bool)}
    (h : Step (ofCommand (ofAttack a), M) label r) :
    ∃ a', r.1 = ofCommand (ofAttack a') ∧ AttackAtLevel policy (false, true) a' ∧
      r.2 1 = M 1 := by
  induction a generalizing r with
  | skip => cases h
  | assign x e =>
    cases h
    refine ⟨.skip, rfl, trivial, Function.update_of_ne ?_ _ _⟩
    rintro rfl
    exact absurd ha.1 (by decide)
  | seq c d ih _ =>
    simp only [ofAttack, ofCommand] at h
    generalize hc : ofCommand (ofAttack c) = c₀ at h
    cases h with
    | seqSkip => exact ⟨d, rfl, ha.2, rfl⟩
    | seqStep h =>
      subst hc
      obtain ⟨c', hc, hc', h₁⟩ := ih ha.1 h
      exact ⟨.seq c' d, by simp_all [ofAttack, ofCommand], ⟨hc', ha.2⟩, h₁⟩
  | ite b c d _ _ =>
    cases h
    · exact ⟨c, rfl, ha.2.1, rfl⟩
    · exact ⟨d, rfl, ha.2.2, rfl⟩
  | «while» b c _ =>
    cases h
    exact ⟨.ite b (.seq c (.while b c)) .skip, rfl, ⟨ha.1, ⟨ha.2, ha⟩, trivial⟩, rfl⟩

-- The last observation of `t` gives variable `2` the value `v`.
private def Releases (t : List (Event (Bool × Bool))) (v : Nat) : Prop :=
  ∃ s N, observations policy (false, true) (t.map fun e => (e.1, .skip, e.2.2)) = s ++ [N] ∧
    N 2 = v

private theorem Releases.cons {t : List (Event (Bool × Bool))} {v : Nat} (h : Releases t v)
    (e : Event (Bool × Bool)) : Releases (e :: t) v := by
  obtain ⟨s, N, hs, hN⟩ := h
  by_cases he : Visible policy (false, true) e.1
  · exact ⟨e.2.2 :: s, N, by simp_all [observations], hN⟩
  · exact ⟨s, N, by simp_all [observations], hN⟩

private theorem Releases.eq {q₁ q₂ : Configuration (Bool × Bool)}
    {t₁ t₂ : List (Event (Bool × Bool))} {v₁ v₂ : Nat} (h₁ : Releases t₁ v₁)
    (h₂ : Releases t₂ v₂) (h : HighStutterEquiv policy (false, true) q₁ q₂ t₁ t₂) :
    v₁ = v₂ := by
  obtain ⟨s₁, N₁, h₁, rfl⟩ := h₁
  obtain ⟨s₂, N₂, h₂, rfl⟩ := h₂
  have h := List.forall₂_reverse_iff.2 (List.forall₂_cons.1 h).2
  simp only [h₁, h₂, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.forall₂_cons] at h
  exact h.1 (policy_le (by decide))

-- After an attack, the released value is a multiple of the secret, and it can be any multiple.
private theorem releases_of_terminatingTrace {a : Cmd}
    (ha : AttackAtLevel policy (false, true) a) {M : State} {t : List (Event (Bool × Bool))}
    (h : TerminatingTrace (.seq (ofCommand (ofAttack a)) release, M) t) :
    (∃ v, Releases t (v * M 1)) ∧
      ∀ v, ∃ t', TerminatingTrace (.seq (ofCommand (ofAttack a)) release, M) t' ∧
        Releases t' (v * M 1) := by
  induction t generalizing a M with
  | nil => cases h
  | cons e t ih =>
    obtain ⟨label, r⟩ := e
    obtain ⟨hs, ht⟩ := h
    generalize hc : ofCommand (ofAttack a) = c at hs
    cases hs with
    | seqSkip =>
      have key (v : Nat) : Releases [(.internal, release, M),
          (.declassify 2 (false, false), .skip, Function.update M 2 (v * M 1))] (v * M 1) :=
        Releases.cons ⟨[], Function.update M 2 (v * M 1), by
          simp [observations, Visible, policy_le], Function.update_self ..⟩ _
      refine ⟨?_, fun v => ⟨[(_, _), (_, _)],
        ⟨.seqSkip _ _, .declassify ⟨v, trivial, M 1, rfl, rfl⟩, rfl⟩, key v⟩⟩
      obtain _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩ := t
      · cases ht
      · obtain ⟨h, -⟩ := ht
        cases h with | declassify h =>
        obtain ⟨v, -, _, rfl, rfl⟩ := h
        exact ⟨v, key v⟩
      · obtain ⟨h, h', -⟩ := ht
        cases h
        cases h'
    | seqStep h =>
      subst hc
      obtain ⟨a', hr, ha', h₁⟩ := attack_step ha h
      dsimp only at hr h₁
      subst hr
      rw [← h₁]
      obtain ⟨⟨v, hv⟩, h'⟩ := ih ha' ht
      refine ⟨⟨v, hv.cons _⟩, fun v => ?_⟩
      obtain ⟨t', ht', hv⟩ := h' v
      exact ⟨_ :: t', ⟨.seqStep h, ht'⟩, hv.cons _⟩

-- `•; x₂ := declassify(endorse(x₀) * x₁)` has qualified robustness: the attacker chooses `x₀`, but
-- what one attack lets them observe already determines the secret `x₁`.
example : HasQualifiedRobustness policy (false, true) (.seq .hole (.closed release)) := by
  intro M₁ M₂ a a' ha _ ⟨hT₁, hT₂, hw⟩
  have ha : AttackAtLevel policy (false, true) (a 0) := by
    obtain ⟨⟨_ | _, _ | _⟩, h₁, h₂, h⟩ := ha 0
    all_goals first | exact h | exact absurd h₁ (by decide) | exact absurd h₂ (by decide)
  obtain ⟨t₁, ht₁⟩ := exists_terminatingTrace hT₁
  obtain ⟨t₂, ht₂⟩ := exists_terminatingTrace hT₂
  obtain ⟨h₁, h₂⟩ := hw ⟨_, _, rfl, ht₁⟩ ⟨_, _, rfl, ht₂⟩
  obtain ⟨u₁, hu₁, hv₁⟩ := (releases_of_terminatingTrace ha ht₁).2 1
  obtain ⟨_, u₂, ⟨rfl, hu₂⟩, h⟩ := h₁ _ _ ⟨rfl, hu₁⟩
  obtain ⟨v, hv₂⟩ := (releases_of_terminatingTrace ha hu₂).1
  obtain ⟨w₂, hw₂, hv₂'⟩ := (releases_of_terminatingTrace ha ht₂).2 1
  obtain ⟨_, w₁, ⟨rfl, hw₁⟩, h'⟩ := h₂ _ _ ⟨rfl, hw₂⟩
  obtain ⟨v', hv₁'⟩ := (releases_of_terminatingTrace ha hw₁).1
  obtain rfl : M₁ = M₂ := by
    funext x
    by_cases hx : x = 1
    · subst hx
      exact Nat.dvd_antisymm ⟨v', by simpa [Nat.mul_comm] using (hv₁'.eq hv₂' h').symm⟩
        ⟨v, by simpa [Nat.mul_comm] using hv₁.eq hv₂ h⟩
    · exact (List.forall₂_cons.1 h).1 (policy_le hx)
  exact weakIndistinguishable_refl _ _ _

-- `•; x₂ := declassify(x₀ * x₁)` has not: the attack `x₀ := 0` hides the secret and `x₀ := 1`
-- releases it.
example : ¬HasQualifiedRobustness policy (false, true)
    (.seq .hole (.closed (.declassify 2 (.mul (.var 0) (.var 1)) (false, false)))) := by
  let d : RobustDeclassification.Command (Bool × Bool) :=
    .declassify 2 (.mul (.var 0) (.var 1)) (false, false)
  let attack (v : Nat) (_ : Fin 1) : Cmd := .assign 0 (.const v)
  let t (M : State) (v : Nat) : List (Label (Bool × Bool) × Base (Bool × Bool)) :=
    [(.assign 0, .seq .skip d, Function.update M 0 v), (.internal, d, Function.update M 0 v),
      (.declassify 2 (false, false), .skip, Function.update (Function.update M 0 v) 2 (v * M 1))]
  have ht (M : State) (v : Nat) : RobustDeclassification.TerminatingTrace
      (RobustDeclassification.fill (.seq .hole (.closed d)) (attack v), M) (t M v) :=
    ⟨_, .cons (.seqStep (.assign ..)) (.cons (.seqSkip ..) (.cons (.declassify ..) (.nil _)))⟩
  have hobs (M : State) (v : Nat) : observations policy (false, true) (t M v) =
      [Function.update M 0 v, Function.update (Function.update M 0 v) 2 (v * M 1)] := by
    simp [observations, Visible, t, policy_le]
  have hfair (v : Nat) (i : Fin 1) : FairAttack policy (false, true) (attack v i) :=
    ⟨(false, true), le_rfl, le_rfl, rfl, fun _ h => by cases h⟩
  have hM : LowEquiv policy (false, true) (0 : State) (Function.update 0 1 1) := fun x hx =>
    (Function.update_of_ne (by rintro rfl; exact absurd hx (by decide)) _ _).symm
  intro h
  have h := (robustDeclassification policy (false, true)).2 1 (.seq .hole (.closed d)) |>.1
    ((hasQualifiedRobustness_ofContext_iff ..).1 h) 0 (Function.update 0 1 1) _ _
    (hfair 0) (hfair 1) ⟨⟨_, ht _ 0⟩, ⟨_, ht _ 0⟩, fun t₁ t₂ h₁ h₂ => ?_⟩ _ _ (ht _ 1) (ht _ 1)
  · rw [RobustDeclassification.HighStutterEquiv,
      show readLevel (false, true) = (false, true) from rfl, hobs, hobs] at h
    simpa using (List.forall₂_cons.1 (List.forall₂_cons.1 (List.forall₂_cons.1 h).2).2).1
      (policy_le (by decide : 2 ≠ 1))
  · rw [terminatingTrace_unique h₁ (ht _ 0), terminatingTrace_unique h₂ (ht _ 0),
      RobustDeclassification.HighStutterEquiv,
      show readLevel (false, true) = (false, true) from rfl, hobs, hobs]
    exact .cons hM (.cons (hM.update fun _ => rfl)
      (.cons ((hM.update fun _ => rfl).update fun _ => by simp) .nil))

end Cslib.Security.InformationFlow.Tests
