/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.NormalForm
public import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.LogSpaceSim

/-! # Direction FO + TC ⊆ NL via single-TC normal form and log-space FO evaluation -/

@[expose] public section

namespace Cslib.Complexity.FOTC.Internal

open _root_.Turing
open Cslib.Complexity.Classes
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.FOTC

-- Section 1: Deterministic run helper for `RegProg` composition.

def AcceptsFrom {R : ℕ} {L : Type} (P : RegProg R L) (x : List Bool) (c : RegCfg R L x) : Prop :=
  ∃ c_f, Relation.ReflTransGen (RegStep P x) c c_f ∧ P.inst c_f.label = .accept

def DetStepTo {R : ℕ} {L : Type} (P : RegProg R L) (x : List Bool)
    (c₁ c₂ : RegCfg R L x) : Prop :=
  (∀ c', RegStep P x c₁ c' ↔ c' = c₂) ∧ P.inst c₁.label ≠ .accept

inductive DetRun {R : ℕ} {L : Type} (P : RegProg R L) (x : List Bool) :
    RegCfg R L x → RegCfg R L x → Prop where
  | refl (c) : DetRun P x c c
  | head {c₁ c₂ c₃} : DetStepTo P x c₁ c₂ → DetRun P x c₂ c₃ → DetRun P x c₁ c₃

theorem detRun_one {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c₁ c₂ : RegCfg R L x} (h : DetStepTo P x c₁ c₂) : DetRun P x c₁ c₂ :=
  DetRun.head h (DetRun.refl c₂)

theorem detRun_trans {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c₁ c₂ c₃ : RegCfg R L x} (h₁ : DetRun P x c₁ c₂) (h₂ : DetRun P x c₂ c₃) :
    DetRun P x c₁ c₃ := by
  induction h₁ with
  | refl => exact h₂
  | head hs _ ih => exact DetRun.head hs (ih h₂)

theorem detRun_acceptsFrom_iff {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c₁ c₂ : RegCfg R L x} (h : DetRun P x c₁ c₂) :
    AcceptsFrom P x c₁ ↔ AcceptsFrom P x c₂ := by
  induction h with
  | refl => exact Iff.rfl
  | head hs _ ih =>
    constructor
    · rintro ⟨c_f, hrt, hacc⟩
      cases hrt using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd hacc hs.2
      | head h1 hrest =>
        have heq := (hs.1 _).mp h1
        subst heq
        exact ih.mp ⟨c_f, hrest, hacc⟩
    · rintro ⟨c_f, hrt, hacc⟩
      obtain ⟨c_f', hrt', hacc'⟩ := ih.mpr ⟨c_f, hrt, hacc⟩
      exact ⟨c_f', Relation.ReflTransGen.head ((hs.1 _).mpr rfl) hrt', hacc'⟩

private theorem not_acceptsFrom_of_reject {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c : RegCfg R L x} (hr : P.inst c.label = .reject) : ¬ AcceptsFrom P x c := by
  rintro ⟨c_f, hrt, hacc⟩
  cases hrt using Relation.ReflTransGen.head_induction_on with
  | refl => rw [hr] at hacc; cases hacc
  | head h1 _ =>
    cases h1 with
    | zero hi | incOk hi | incOv hi | copy hi | eqYes hi | eqNo hi | ltYes hi | ltNo hi
    | guess hi | inMoveLeft hi | inMoveRight hi | inBranchNone hi | inBranchFalse hi
    | inBranchTrue hi | parseNOk hi => rw [hr] at hi; cases hi

private theorem regStep_guess_inv {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c c' : RegCfg R L x} {r next} (hi : P.inst c.label = .guess r next)
    (h : RegStep P x c c') :
    ∃ v, c' = ⟨next, c.inPos, Function.update c.regs r v⟩ := by
  cases h with
  | guess hi' v =>
    rw [hi] at hi'; injection hi' with h1 h2; subst h1 h2; exact ⟨v, rfl⟩
  | _ => simp [hi] at *

private theorem regStep_parseN_inv {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c c' : RegCfg R L x} {r ok} (hi : P.inst c.label = .parseN r ok)
    (h : RegStep P x c c') :
    ∃ pos' v, parseNOutcome x c.inPos x.length.size = some (pos', v) ∧
      c' = ⟨ok, pos', Function.update c.regs r v⟩ := by
  cases h with
  | parseNOk hi' hp =>
    rw [hi] at hi'; injection hi' with h1 h2; subst h1 h2; exact ⟨_, _, hp, rfl⟩
  | _ => simp [hi] at *

-- Single-step deterministic helpers for each non-guessing instruction.

private theorem detStep_zero {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c : RegCfg R L x} {r next} (hi : P.inst c.label = .zero r next) :
    DetStepTo P x c ⟨next, c.inPos, Function.update c.regs r ⟨0, Nat.pow_pos (by omega)⟩⟩ :=
  ⟨fun c' => ⟨fun h => by
      cases h with
      | zero hi' => rw [hi] at hi'; injection hi' with h1 h2; subst h1 h2; rfl
      | _ => simp [hi] at *,
    fun h => h ▸ RegStep.zero hi⟩, by rw [hi]; simp⟩

private theorem detStep_incOk {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c : RegCfg R L x} {r ok ov} (hi : P.inst c.label = .inc r ok ov)
    (hlt : (c.regs r).val + 1 < 2 ^ x.length.size) :
    DetStepTo P x c ⟨ok, c.inPos, Function.update c.regs r ⟨(c.regs r).val + 1, hlt⟩⟩ :=
  ⟨fun c' => ⟨fun h => by
      cases h with
      | incOk hi' hlt' =>
        rw [hi] at hi'; injection hi' with h1 h2 _; subst h1 h2; rfl
      | incOv hi' hov' =>
        rw [hi] at hi'; injection hi' with h1 _ _; subst h1; omega
      | _ => simp [hi] at *,
    fun h => h ▸ RegStep.incOk hi hlt⟩, by rw [hi]; simp⟩

private theorem detStep_copy {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c : RegCfg R L x} {src dst next} (hi : P.inst c.label = .copy src dst next) :
    DetStepTo P x c ⟨next, c.inPos, Function.update c.regs dst (c.regs src)⟩ :=
  ⟨fun c' => ⟨fun h => by
      cases h with
      | copy hi' => rw [hi] at hi'; injection hi' with h1 h2 h3; subst h1 h2 h3; rfl
      | _ => simp [hi] at *,
    fun h => h ▸ RegStep.copy hi⟩, by rw [hi]; simp⟩

private theorem detStep_eqYes {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c : RegCfg R L x} {r₁ r₂ y n} (hi : P.inst c.label = .eq r₁ r₂ y n)
    (he : c.regs r₁ = c.regs r₂) :
    DetStepTo P x c ⟨y, c.inPos, c.regs⟩ :=
  ⟨fun c' => ⟨fun h => by
      cases h with
      | eqYes hi' _ => rw [hi] at hi'; injection hi' with _ _ h3 _; subst h3; rfl
      | eqNo hi' hne' =>
        rw [hi] at hi'; injection hi' with h1 h2 _ _; subst h1 h2; exact absurd he hne'
      | _ => simp [hi] at *,
    fun h => h ▸ RegStep.eqYes hi he⟩, by rw [hi]; simp⟩

private theorem detStep_eqNo {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c : RegCfg R L x} {r₁ r₂ y n} (hi : P.inst c.label = .eq r₁ r₂ y n)
    (hne : c.regs r₁ ≠ c.regs r₂) :
    DetStepTo P x c ⟨n, c.inPos, c.regs⟩ :=
  ⟨fun c' => ⟨fun h => by
      cases h with
      | eqYes hi' he' =>
        rw [hi] at hi'; injection hi' with h1 h2 _ _; subst h1 h2; exact absurd he' hne
      | eqNo hi' _ => rw [hi] at hi'; injection hi' with _ _ _ h4; subst h4; rfl
      | _ => simp [hi] at *,
    fun h => h ▸ RegStep.eqNo hi hne⟩, by rw [hi]; simp⟩

private theorem detStep_ltYes {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c : RegCfg R L x} {r₁ r₂ y n} (hi : P.inst c.label = .lt r₁ r₂ y n)
    (hl : (c.regs r₁).val < (c.regs r₂).val) :
    DetStepTo P x c ⟨y, c.inPos, c.regs⟩ :=
  ⟨fun c' => ⟨fun h => by
      cases h with
      | ltYes hi' _ => rw [hi] at hi'; injection hi' with _ _ h3 _; subst h3; rfl
      | ltNo hi' hge' =>
        rw [hi] at hi'; injection hi' with h1 h2 _ _; subst h1 h2; exact absurd hl hge'
      | _ => simp [hi] at *,
    fun h => h ▸ RegStep.ltYes hi hl⟩, by rw [hi]; simp⟩

private theorem detStep_ltNo {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c : RegCfg R L x} {r₁ r₂ y n} (hi : P.inst c.label = .lt r₁ r₂ y n)
    (hge : ¬ (c.regs r₁).val < (c.regs r₂).val) :
    DetStepTo P x c ⟨n, c.inPos, c.regs⟩ :=
  ⟨fun c' => ⟨fun h => by
      cases h with
      | ltYes hi' hl' =>
        rw [hi] at hi'; injection hi' with h1 h2 _ _; subst h1 h2; exact absurd hl' hge
      | ltNo hi' _ => rw [hi] at hi'; injection hi' with _ _ _ h4; subst h4; rfl
      | _ => simp [hi] at *,
    fun h => h ▸ RegStep.ltNo hi hge⟩, by rw [hi]; simp⟩

private theorem detStep_inMoveLeft {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c : RegCfg R L x} {next} (hi : P.inst c.label = .inMoveLeft next) :
    DetStepTo P x c ⟨next, moveInputPos c.inPos .neg, c.regs⟩ :=
  ⟨fun c' => ⟨fun h => by
      cases h with
      | inMoveLeft hi' => rw [hi] at hi'; injection hi' with h1; subst h1; rfl
      | _ => simp [hi] at *,
    fun h => h ▸ RegStep.inMoveLeft hi⟩, by rw [hi]; simp⟩

private theorem detStep_inMoveRight {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c : RegCfg R L x} {next} (hi : P.inst c.label = .inMoveRight next) :
    DetStepTo P x c ⟨next, moveInputPos c.inPos .pos, c.regs⟩ :=
  ⟨fun c' => ⟨fun h => by
      cases h with
      | inMoveRight hi' => rw [hi] at hi'; injection hi' with h1; subst h1; rfl
      | _ => simp [hi] at *,
    fun h => h ▸ RegStep.inMoveRight hi⟩, by rw [hi]; simp⟩

private theorem detStep_inBranchNone {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c : RegCfg R L x} {nn nf nt} (hi : P.inst c.label = .inBranch nn nf nt)
    (hs : inputTapeAt x c.inPos.val = none) :
    DetStepTo P x c ⟨nn, c.inPos, c.regs⟩ :=
  ⟨fun c' => ⟨fun h => by
      cases h with
      | inBranchNone hi' _ => rw [hi] at hi'; injection hi' with h1 _ _; subst h1; rfl
      | inBranchFalse _ hs' => rw [hs] at hs'; cases hs'
      | inBranchTrue _ hs' => rw [hs] at hs'; cases hs'
      | _ => rw [hi] at *; contradiction,
    fun h => h ▸ RegStep.inBranchNone hi hs⟩, by rw [hi]; simp⟩

private theorem detStep_inBranchFalse {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c : RegCfg R L x} {nn nf nt} (hi : P.inst c.label = .inBranch nn nf nt)
    (hs : inputTapeAt x c.inPos.val = some false) :
    DetStepTo P x c ⟨nf, c.inPos, c.regs⟩ :=
  ⟨fun c' => ⟨fun h => by
      cases h with
      | inBranchNone _ hs' => rw [hs] at hs'; cases hs'
      | inBranchFalse hi' _ => rw [hi] at hi'; injection hi' with _ h2 _; subst h2; rfl
      | inBranchTrue _ hs' => rw [hs] at hs'; cases hs'
      | _ => rw [hi] at *; contradiction,
    fun h => h ▸ RegStep.inBranchFalse hi hs⟩, by rw [hi]; simp⟩

private theorem detStep_inBranchTrue {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c : RegCfg R L x} {nn nf nt} (hi : P.inst c.label = .inBranch nn nf nt)
    (hs : inputTapeAt x c.inPos.val = some true) :
    DetStepTo P x c ⟨nt, c.inPos, c.regs⟩ :=
  ⟨fun c' => ⟨fun h => by
      cases h with
      | inBranchNone _ hs' => rw [hs] at hs'; cases hs'
      | inBranchFalse _ hs' => rw [hs] at hs'; cases hs'
      | inBranchTrue hi' _ => rw [hi] at hi'; injection hi' with _ _ h3; subst h3; rfl
      | _ => rw [hi] at *; contradiction,
    fun h => h ▸ RegStep.inBranchTrue hi hs⟩, by rw [hi]; simp⟩

private theorem detStep_parseNOk {R : ℕ} {L : Type} {P : RegProg R L} {x : List Bool}
    {c : RegCfg R L x} {r ok pos' v} (hi : P.inst c.label = .parseN r ok)
    (hp : parseNOutcome x c.inPos x.length.size = some (pos', v)) :
    DetStepTo P x c ⟨ok, pos', Function.update c.regs r v⟩ :=
  ⟨fun c' => ⟨fun h => by
      cases h with
      | parseNOk hi' hp' =>
        rw [hi] at hi'; injection hi' with h1 h2; subst h1 h2
        rw [hp] at hp'; injection hp' with hpair; injection hpair with h3 h4; subst h3 h4; rfl
      | _ => rw [hi] at *; contradiction,
    fun h => h ▸ RegStep.parseNOk hi hp⟩, by rw [hi]; simp⟩

-- Section 2: Encoding width bounds and `parseNOutcome` exact characterization.

private theorem graph_size_bound {n : ℕ} {b T : List Bool}
    (hT : T.length = n * n) :
    let x := delimit b ++ encodeBoolList T
    n.size ≤ x.length.size ∧ (1 ≤ n → n + 1 < 2 ^ x.length.size) := by
  dsimp only
  have hxlen : (delimit b ++ encodeBoolList T).length = 2 * b.length + 1 + 3 * (n * n) := by
    rw [List.length_append, length_delimit, length_encodeBoolList, hT]
  constructor
  · by_cases hn : n = 0
    · subst hn; simp
    · have h1 : n ≤ n * n := Nat.le_mul_self n
      have hlt : n < (delimit b ++ encodeBoolList T).length := by omega
      exact Nat.size_le.mpr (lt_trans hlt (Nat.size_le.mp (le_refl _)))
  · intro hn1
    have h1 : n ≤ n * n := Nat.le_mul_self n
    have h2 : n + 1 ≤ (delimit b ++ encodeBoolList T).length := by omega
    exact lt_of_le_of_lt h2 (Nat.size_le.mp (le_refl _))

private theorem parseNOutcome_go_delimit (b rest : List Bool) (m fuel : ℕ) (pre : List Bool)
    (hfuel : b.length < fuel) (hbm : pre.length + b.length ≤ m) :
    parseNOutcome.go (delimit (pre ++ b) ++ rest) m fuel (2 * pre.length) pre =
      some (2 * pre.length + (delimit b).length, pre ++ b) := by
  induction b generalizing fuel pre with
  | nil =>
    cases fuel with
    | zero => exact absurd hfuel (Nat.not_lt_zero _)
    | succ fuel =>
      simp only [parseNOutcome.go, List.append_nil, delimit]
      have hget : (delimit pre ++ rest)[2 * pre.length]? = some false := by
        rw [List.getElem?_append_left (by rw [length_delimit]; omega), delimit_getElem?]
        simp
      rw [hget]; rfl
  | cons bit b ih =>
    cases fuel with
    | zero => exact absurd hfuel (Nat.not_lt_zero _)
    | succ fuel =>
      have hget0 : (delimit (pre ++ bit :: b) ++ rest)[2 * pre.length]? = some true := by
        rw [List.getElem?_append_left (by rw [length_delimit]; simp), delimit_getElem?]
        have hlt : 2 * pre.length < 2 * (pre ++ bit :: b).length := by simp
        simp
      have hget1 : (delimit (pre ++ bit :: b) ++ rest)[2 * pre.length + 1]? = some bit := by
        rw [List.getElem?_append_left (by rw [length_delimit]; simp), delimit_getElem?]
        have hlt : 2 * pre.length + 1 < 2 * (pre ++ bit :: b).length := by simp; omega
        have hodd : (2 * pre.length + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * pre.length + 1) / 2 = pre.length := by omega
        rw [ite_eq_left hlt, ite_eq_right hodd, hdiv, List.getElem?_append_right (le_refl _)]
        simp
      have hplt : pre.length < m := by simp at hbm; omega
      simp only [parseNOutcome.go, hget0, hget1, hplt, ↓reduceIte]
      have hrec := ih fuel (pre ++ [bit]) (by simp at hfuel; omega) (by simp at hbm ⊢; omega)
      simp only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append] at hrec
      rw [show 2 * (pre.length + 1) = 2 * pre.length + 2 by omega] at hrec
      rw [hrec, length_delimit, length_delimit, List.length_cons]
      congr 1; congr 1; omega

private theorem parseNOutcome_delimit {b rest : List Bool} {m : ℕ}
    (hsz : (Computability.decodeNat b).size ≤ m) :
    let x := delimit b ++ rest
    ∃ hp : (delimit b).length + 1 < x.length + 2,
      parseNOutcome x 1 m =
        some (⟨(delimit b).length + 1, hp⟩, ⟨Computability.decodeNat b, Nat.size_le.mp hsz⟩) := by
  dsimp only
  have hp : (delimit b).length + 1 < (delimit b ++ rest).length + 2 := by
    rw [List.length_append]; omega
  refine ⟨hp, ?_⟩
  unfold parseNOutcome
  have h1ne : (1 : Fin ((delimit b ++ rest).length + 2)).val = 1 := by
    simp
  have hblen : b.length ≤ m := le_trans (length_le_size_decodeNat b) hsz
  have hfuel : b.length < (delimit b ++ rest).length + 1 := by
    rw [List.length_append, length_delimit]; omega
  have hgo := parseNOutcome_go_delimit b rest m ((delimit b ++ rest).length + 1) []
    hfuel (by simpa using hblen)
  simp only [List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add] at hgo
  simp only [h1ne, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, hgo, hsz, hp, ↓reduceDIte]

private theorem parseNOutcome_sound {x : List Bool} {pos' : Fin (x.length + 2)}
    {v : Fin (2 ^ x.length.size)}
    (h : parseNOutcome x 1 x.length.size = some (pos', v)) :
    ∃ (b rest : List Bool), x = delimit b ++ rest ∧
      Computability.decodeNat b = v.val ∧ pos'.val = (delimit b).length + 1 := by
  have hgoSound : ∀ (fuel p : ℕ) (pre : List Bool) (p' : ℕ) (bits : List Bool),
      parseNOutcome.go x x.length.size fuel p pre = some (p', bits) →
      ∃ (b rest : List Bool), x.drop p = delimit b ++ rest ∧
        bits = pre ++ b ∧ p' = p + (delimit b).length := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ hg; simp [parseNOutcome.go] at hg
    | succ fuel ih =>
      intro p pre p' bits hg
      simp only [parseNOutcome.go] at hg
      cases h0 : x[p]? with
      | none => rw [h0] at hg; cases hg
      | some tag =>
        rw [h0] at hg
        cases tag with
        | false =>
          injection hg with hp'
          injection hp' with hp1 hp2; subst hp1 hp2
          have hplt : p < x.length := by
            by_contra hge; rw [List.getElem?_eq_none (by omega)] at h0; cases h0
          have hdrop : x.drop p = false :: x.drop (p + 1) := by
            rw [List.drop_eq_getElem_cons hplt]
            have := List.getElem?_eq_getElem hplt
            rw [h0] at this; injection this with h; rw [h]
          exact ⟨[], x.drop (p + 1), hdrop, by simp, by simp [delimit]⟩
        | true =>
          cases h1 : x[p + 1]? with
          | none => rw [h1] at hg; cases hg
          | some bit =>
            rw [h1] at hg
            dsimp only at hg
            by_cases hlt : pre.length < x.length.size
            · rw [ite_eq_left hlt] at hg
              obtain ⟨b, rest, hdrop2, hbits, hp'⟩ := ih (p + 2) (pre ++ [bit]) p' bits hg
              have hp1lt : p + 1 < x.length := by
                by_contra hge; rw [List.getElem?_eq_none (by omega)] at h1; cases h1
              have hdrop0 : x.drop p = true :: bit :: x.drop (p + 2) := by
                rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hp1lt]
                have e0 := List.getElem?_eq_getElem (i := p) (l := x) (by omega)
                have e1 := List.getElem?_eq_getElem (i := p + 1) (l := x) hp1lt
                rw [h0] at e0; rw [h1] at e1
                injection e0 with he0; injection e1 with he1; rw [he0, he1]
              refine ⟨bit :: b, rest, by rw [hdrop0, hdrop2]; rfl,
                by simp [hbits], by rw [hp', length_delimit, length_delimit]; simp; omega⟩
            · rw [ite_eq_right hlt] at hg; cases hg
  unfold parseNOutcome at h
  have h1val : (1 : Fin (x.length + 2)).val = 1 := by simp
  rw [h1val] at h
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self] at h
  cases hres : parseNOutcome.go x x.length.size (x.length + 1) 0 [] with
  | none => rw [hres] at h; cases h
  | some pair =>
    rcases pair with ⟨p', bits⟩
    rw [hres] at h
    dsimp only at h
    split_ifs at h with hsz hp
    injection h with heq
    injection heq with hpos hv
    obtain ⟨b, rest, hdrop, hbits, hp'⟩ := hgoSound _ 0 [] p' bits hres
    simp only [List.drop_zero, List.nil_append, Nat.zero_add] at hdrop hbits hp'
    refine ⟨b, rest, hdrop, ?_, ?_⟩
    · have := congrArg Fin.val hv; simpa [hbits] using this
    · have := congrArg Fin.val hpos; simpa [hp'] using this.symm

-- Section 3: Reusable graph-lookup subroutine (`EdgeL` / `edgeInst`).

inductive EdgeL where
  | rew0 | rewLoop | rewDone
  | skipTag | skipDone | skipBit1 | skipBit2
  | rowInit | rowCheck | colInit | colCheck | step1 | step2 | step3 | colInc | rowInc
  | remInit | remCheck | rem1 | rem2 | rem3 | remInc
  | read1 | readBit

instance finite_edgeL : Finite EdgeL := by
  let g : Fin 24 → EdgeL
    | ⟨0, _⟩ => .rew0 | ⟨1, _⟩ => .rewLoop | ⟨2, _⟩ => .rewDone
    | ⟨3, _⟩ => .skipTag | ⟨4, _⟩ => .skipDone | ⟨5, _⟩ => .skipBit1 | ⟨6, _⟩ => .skipBit2
    | ⟨7, _⟩ => .rowInit | ⟨8, _⟩ => .rowCheck | ⟨9, _⟩ => .colInit
    | ⟨10, _⟩ => .colCheck | ⟨11, _⟩ => .step1 | ⟨12, _⟩ => .step2
    | ⟨13, _⟩ => .step3 | ⟨14, _⟩ => .colInc | ⟨15, _⟩ => .rowInc
    | ⟨16, _⟩ => .remInit | ⟨17, _⟩ => .remCheck | ⟨18, _⟩ => .rem1
    | ⟨19, _⟩ => .rem2 | ⟨20, _⟩ => .rem3 | ⟨21, _⟩ => .remInc
    | ⟨22, _⟩ => .read1 | ⟨23, _⟩ => .readBit
    | ⟨_ + 24, h⟩ => absurd h (by omega)
  refine Finite.of_surjective g fun e => ?_
  cases e with
  | rew0 => exact ⟨⟨0, by omega⟩, rfl⟩ | rewLoop => exact ⟨⟨1, by omega⟩, rfl⟩
  | rewDone => exact ⟨⟨2, by omega⟩, rfl⟩ | skipTag => exact ⟨⟨3, by omega⟩, rfl⟩
  | skipDone => exact ⟨⟨4, by omega⟩, rfl⟩ | skipBit1 => exact ⟨⟨5, by omega⟩, rfl⟩
  | skipBit2 => exact ⟨⟨6, by omega⟩, rfl⟩ | rowInit => exact ⟨⟨7, by omega⟩, rfl⟩
  | rowCheck => exact ⟨⟨8, by omega⟩, rfl⟩ | colInit => exact ⟨⟨9, by omega⟩, rfl⟩
  | colCheck => exact ⟨⟨10, by omega⟩, rfl⟩ | step1 => exact ⟨⟨11, by omega⟩, rfl⟩
  | step2 => exact ⟨⟨12, by omega⟩, rfl⟩ | step3 => exact ⟨⟨13, by omega⟩, rfl⟩
  | colInc => exact ⟨⟨14, by omega⟩, rfl⟩ | rowInc => exact ⟨⟨15, by omega⟩, rfl⟩
  | remInit => exact ⟨⟨16, by omega⟩, rfl⟩ | remCheck => exact ⟨⟨17, by omega⟩, rfl⟩
  | rem1 => exact ⟨⟨18, by omega⟩, rfl⟩ | rem2 => exact ⟨⟨19, by omega⟩, rfl⟩
  | rem3 => exact ⟨⟨20, by omega⟩, rfl⟩ | remInc => exact ⟨⟨21, by omega⟩, rfl⟩
  | read1 => exact ⟨⟨22, by omega⟩, rfl⟩ | readBit => exact ⟨⟨23, by omega⟩, rfl⟩

def edgeInst {R : ℕ} {L : Type} (rN rU rV rI rJ : Fin R) (onTrue onFalse : L)
    (emb : EdgeL → L) : EdgeL → RegInst R L
  | .rew0 => .inMoveLeft (emb .rewLoop)
  | .rewLoop => .inBranch (emb .rewDone) (emb .rew0) (emb .rew0)
  | .rewDone => .inMoveRight (emb .skipTag)
  | .skipTag => .inBranch onFalse (emb .skipDone) (emb .skipBit1)
  | .skipDone => .inMoveRight (emb .rowInit)
  | .skipBit1 => .inMoveRight (emb .skipBit2)
  | .skipBit2 => .inMoveRight (emb .skipTag)
  | .rowInit => .zero rI (emb .rowCheck)
  | .rowCheck => .lt rI rU (emb .colInit) (emb .remInit)
  | .colInit => .zero rJ (emb .colCheck)
  | .colCheck => .lt rJ rN (emb .step1) (emb .rowInc)
  | .step1 => .inMoveRight (emb .step2)
  | .step2 => .inMoveRight (emb .step3)
  | .step3 => .inMoveRight (emb .colInc)
  | .colInc => .inc rJ (emb .colCheck) onFalse
  | .rowInc => .inc rI (emb .rowCheck) onFalse
  | .remInit => .zero rJ (emb .remCheck)
  | .remCheck => .lt rJ rV (emb .rem1) (emb .read1)
  | .rem1 => .inMoveRight (emb .rem2)
  | .rem2 => .inMoveRight (emb .rem3)
  | .rem3 => .inMoveRight (emb .remInc)
  | .remInc => .inc rJ (emb .remCheck) onFalse
  | .read1 => .inMoveRight (emb .readBit)
  | .readBit => .inBranch onFalse onFalse onTrue

private theorem inputTapeAt_pos {x : List Bool} {p : ℕ} (hp : 0 < p) :
    inputTapeAt x p = x[p - 1]? :=
  ite_eq_right (by omega)

private theorem moveInputPos_pos_val {n : ℕ} (pos : Fin (n + 2)) (h : pos.val < n + 1) :
    (moveInputPos pos .pos).val = pos.val + 1 := by
  rw [moveInputPos_pos_of_ne_right pos (by omega)]

private theorem moveInputPos_neg_val {n : ℕ} (pos : Fin (n + 2)) (h : 0 < pos.val) :
    (moveInputPos pos .neg).val = pos.val - 1 := by
  rw [moveInputPos_neg_of_ne_left pos (fun he => by
    have : pos.val = 0 := by rw [he]; rfl
    omega)]

private theorem detRun_edgeInst {R : ℕ} {L : Type} (P : RegProg R L)
    (rN rU rV rI rJ : Fin R) (onTrue onFalse : L) (emb : EdgeL → L)
    (hemb : ∀ e, P.inst (emb e) = edgeInst rN rU rV rI rJ onTrue onFalse emb e)
    (hIJ : rI ≠ rJ) (hIN : rI ≠ rN) (hIU : rI ≠ rU) (hIV : rI ≠ rV)
    (hJN : rJ ≠ rN) (hJU : rJ ≠ rU) (hJV : rJ ≠ rV)
    {n : ℕ} {b T : List Bool} (hT : T.length = n * n) (hn : 1 ≤ n)
    (pos : Fin ((delimit b ++ encodeBoolList T).length + 2))
    (regs : Fin R → Fin (2 ^ (delimit b ++ encodeBoolList T).length.size))
    (hrN : (regs rN).val = n) (hu : (regs rU).val < n) (hv : (regs rV).val < n) :
    let x := delimit b ++ encodeBoolList T
    ∃ pos' regs',
      DetRun P x ⟨emb .rew0, pos, regs⟩
        ⟨if T.getD ((regs rU).val * n + (regs rV).val) false then onTrue else onFalse, pos',
          regs'⟩ ∧
      ∀ r, r ≠ rI → r ≠ rJ → regs' r = regs r := by
  dsimp only
  let x := delimit b ++ encodeBoolList T
  have hxlen : x.length = (delimit b).length + 3 * (n * n) := by
    simp [x, List.length_append, length_encodeBoolList, hT]
  have hxpos : 0 < x.length := by rw [hxlen, length_delimit]; omega
  have hbound : n + 1 < 2 ^ x.length.size := (graph_size_bound (b := b) hT).2 hn
  -- Step 1: rewind input head from any `pos` to `1`.
  have hrewLoop : ∀ (p : ℕ) (pos₁ : Fin (x.length + 2)),
      pos₁.val = p → p ≤ x.length →
      DetRun P x ⟨emb .rewLoop, pos₁, regs⟩ ⟨emb .skipTag, 1, regs⟩ := by
    intro p
    induction p with
    | zero =>
      intro pos₁ hp _
      have hsym : inputTapeAt x pos₁.val = none := by simp [inputTapeAt, hp]
      have h1 := detRun_one (detStep_inBranchNone (P := P) (x := x)
        (c := ⟨emb .rewLoop, pos₁, regs⟩) (hemb .rewLoop) hsym)
      have h2 := detRun_one (detStep_inMoveRight (P := P) (x := x)
        (c := ⟨emb .rewDone, pos₁, regs⟩) (hemb .rewDone))
      have hm1 : moveInputPos pos₁ .pos = 1 := by
        apply Fin.ext; rw [moveInputPos_pos_val _ (by omega), hp]; simp
      rw [hm1] at h2
      exact detRun_trans h1 h2
    | succ p ih =>
      intro pos₁ hp hle
      have hsym : inputTapeAt x pos₁.val = some (x[p]'(by omega)) := by
        rw [inputTapeAt_pos (by omega), hp, Nat.add_sub_cancel,
          List.getElem?_eq_getElem (by omega)]
      have h1 : DetRun P x ⟨emb .rewLoop, pos₁, regs⟩ ⟨emb .rew0, pos₁, regs⟩ := by
        cases hb : x[p]'(by omega)
        · rw [hb] at hsym
          exact detRun_one (detStep_inBranchFalse (hemb .rewLoop) hsym)
        · rw [hb] at hsym
          exact detRun_one (detStep_inBranchTrue (hemb .rewLoop) hsym)
      have h2 := detRun_one (detStep_inMoveLeft (P := P) (x := x)
        (c := ⟨emb .rew0, pos₁, regs⟩) (hemb .rew0))
      have hmv : (moveInputPos pos₁ .neg).val = p := by
        rw [moveInputPos_neg_val _ (by omega), hp]; omega
      exact detRun_trans (detRun_trans h1 h2) (ih _ hmv (by omega))
  have hrew0 : DetRun P x ⟨emb .rew0, pos, regs⟩ ⟨emb .skipTag, 1, regs⟩ := by
    have h1 := detRun_one (detStep_inMoveLeft (P := P) (x := x)
      (c := ⟨emb .rew0, pos, regs⟩) (hemb .rew0))
    have hle : (moveInputPos pos .neg).val ≤ x.length := by
      by_cases hp0 : pos.val = 0
      · have : pos = 0 := Fin.ext hp0; rw [this]; simp
      · rw [moveInputPos_neg_val _ (by omega)]; have : pos.val < x.length + 2 := pos.isLt; omega
    exact detRun_trans h1 (hrewLoop _ _ rfl hle)
  -- Step 2: skip `delimit b` from `1` to `1 + (delimit b).length`.
  have hskip : ∀ (rem k : ℕ) (pos₁ : Fin (x.length + 2)),
      b.length - k = rem → k ≤ b.length → pos₁.val = 1 + 2 * k →
      ∃ pos₂ : Fin (x.length + 2), pos₂.val = 1 + (delimit b).length ∧
        DetRun P x ⟨emb .skipTag, pos₁, regs⟩ ⟨emb .rowInit, pos₂, regs⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro k pos₁ hrem hk hp
      have hkeq : k = b.length := by omega
      have hsym : inputTapeAt x pos₁.val = some false := by
        rw [inputTapeAt_pos (by omega), hp, Nat.add_sub_cancel_left,
          List.getElem?_append_left (by rw [length_delimit]; omega), delimit_getElem?, hkeq]
        simp
      have h1 := detRun_one (detStep_inBranchFalse (P := P) (x := x)
        (c := ⟨emb .skipTag, pos₁, regs⟩) (hemb .skipTag) hsym)
      have h2 := detRun_one (detStep_inMoveRight (P := P) (x := x)
        (c := ⟨emb .skipDone, pos₁, regs⟩) (hemb .skipDone))
      refine ⟨moveInputPos pos₁ .pos, ?_, detRun_trans h1 h2⟩
      rw [moveInputPos_pos_val _ (by rw [hp, hxlen, length_delimit]; omega), hp, length_delimit,
        hkeq]
      omega
    | succ rem ih =>
      intro k pos₁ hrem hk hp
      have hklt : k < b.length := by omega
      have hsym : inputTapeAt x pos₁.val = some true := by
        rw [inputTapeAt_pos (by omega), hp, Nat.add_sub_cancel_left,
          List.getElem?_append_left (by rw [length_delimit]; omega), delimit_getElem?]
        simp [hklt]
      have h1 := detRun_one (detStep_inBranchTrue (P := P) (x := x)
        (c := ⟨emb .skipTag, pos₁, regs⟩) (hemb .skipTag) hsym)
      have h2 := detRun_one (detStep_inMoveRight (P := P) (x := x)
        (c := ⟨emb .skipBit1, pos₁, regs⟩) (hemb .skipBit1))
      have h3 := detRun_one (detStep_inMoveRight (P := P) (x := x)
        (c := ⟨emb .skipBit2, moveInputPos pos₁ .pos, regs⟩) (hemb .skipBit2))
      have hp1 : (moveInputPos pos₁ .pos).val = 1 + 2 * k + 1 := by
        rw [moveInputPos_pos_val _ (by rw [hp, hxlen, length_delimit]; omega), hp]
      have hp2 : (moveInputPos (moveInputPos pos₁ .pos) .pos).val = 1 + 2 * (k + 1) := by
        rw [moveInputPos_pos_val _ (by rw [hp1, hxlen, length_delimit]; omega), hp1]; omega
      obtain ⟨pos₂, hpos₂, hrest⟩ := ih (k + 1) _ (by omega) (by omega) hp2
      exact ⟨pos₂, hpos₂, detRun_trans (detRun_trans (detRun_trans h1 h2) h3) hrest⟩
  have h1val : (1 : Fin (x.length + 2)).val = 1 := by simp
  obtain ⟨posAdj, hposAdj, hskipRun⟩ := hskip b.length 0 1 (by omega) (Nat.zero_le _) (by omega)
  -- Step 3: inner column loop advancing `3 * (n - j)` input positions.
  have hcolLoop : ∀ (rem j : ℕ) (base : ℕ) (pos₁ : Fin (x.length + 2))
      (rg : Fin R → Fin (2 ^ x.length.size)),
      n - j = rem → j ≤ n → base + (n - j) ≤ n * n →
      pos₁.val = 1 + (delimit b).length + 3 * base →
      (rg rN).val = n → (rg rJ).val = j →
      ∃ pos₂ rg₂, pos₂.val = 1 + (delimit b).length + 3 * (base + (n - j)) ∧
        DetRun P x ⟨emb .colCheck, pos₁, rg⟩ ⟨emb .rowInc, pos₂, rg₂⟩ ∧
        ∀ r ≠ rJ, rg₂ r = rg r := by
    intro rem
    induction rem with
    | zero =>
      intro j base pos₁ rg hrem hj _ hp hrN' hrJ'
      have hjeq : j = n := by omega
      have h1 := detRun_one (detStep_ltNo (P := P) (x := x) (c := ⟨emb .colCheck, pos₁, rg⟩)
        (hemb .colCheck) (by rw [hrJ', hrN', hjeq]; omega))
      exact ⟨pos₁, rg, by rw [hp, hjeq]; simp, h1, fun _ _ => rfl⟩
    | succ rem ih =>
      intro j base pos₁ rg hrem hj hblt hp hrN' hrJ'
      have h1 := detRun_one (detStep_ltYes (P := P) (x := x) (c := ⟨emb .colCheck, pos₁, rg⟩)
        (hemb .colCheck) (by rw [hrJ', hrN']; omega))
      have h2 := detRun_one (detStep_inMoveRight (P := P) (x := x)
        (c := ⟨emb .step1, pos₁, rg⟩) (hemb .step1))
      have h3 := detRun_one (detStep_inMoveRight (P := P) (x := x)
        (c := ⟨emb .step2, moveInputPos pos₁ .pos, rg⟩) (hemb .step2))
      have h4 := detRun_one (detStep_inMoveRight (P := P) (x := x)
        (c := ⟨emb .step3, moveInputPos (moveInputPos pos₁ .pos) .pos, rg⟩) (hemb .step3))
      set pos' := moveInputPos (moveInputPos (moveInputPos pos₁ .pos) .pos) .pos
      have hp' : pos'.val = 1 + (delimit b).length + 3 * (base + 1) := by
        have p1 : (moveInputPos pos₁ .pos).val = pos₁.val + 1 :=
          moveInputPos_pos_val _ (by rw [hp, hxlen]; omega)
        have p2 : (moveInputPos (moveInputPos pos₁ .pos) .pos).val = pos₁.val + 2 := by
          rw [moveInputPos_pos_val _ (by rw [p1, hp, hxlen]; omega), p1]
        rw [show pos' = moveInputPos (moveInputPos (moveInputPos pos₁ .pos) .pos) .pos from rfl,
          moveInputPos_pos_val _ (by rw [p2, hp, hxlen]; omega), p2, hp]; omega
      have hltJ : (rg rJ).val + 1 < 2 ^ x.length.size := by rw [hrJ']; omega
      have h5 := detRun_one (detStep_incOk (P := P) (x := x) (c := ⟨emb .colInc, pos', rg⟩)
        (hemb .colInc) hltJ)
      set rg' := Function.update rg rJ ⟨(rg rJ).val + 1, hltJ⟩
      obtain ⟨pos₂, rg₂, hpos₂, hrest, hpres⟩ :=
        ih (j + 1) (base + 1) pos' rg' (by omega) (by omega) (by omega) hp'
          (by simp [rg', Function.update_of_ne hJN.symm, hrN'])
          (by simp [rg', hrJ'])
      refine ⟨pos₂, rg₂, by rw [hpos₂]; congr 1; omega,
        detRun_trans (detRun_trans (detRun_trans (detRun_trans
          (detRun_trans h1 h2) h3) h4) h5) hrest,
        fun r hne => by rw [hpres r hne]; simp [rg', Function.update_of_ne hne]⟩
  -- Step 4: outer row loop advancing `3 * (u * n)` input positions.
  have hrowLoop : ∀ (rem i : ℕ) (pos₁ : Fin (x.length + 2))
      (rg : Fin R → Fin (2 ^ x.length.size)),
      (regs rU).val - i = rem → i ≤ (regs rU).val →
      pos₁.val = 1 + (delimit b).length + 3 * (i * n) →
      (rg rN).val = n → (rg rU).val = (regs rU).val → (rg rI).val = i →
      ∃ pos₂ rg₂, pos₂.val = 1 + (delimit b).length + 3 * ((regs rU).val * n) ∧
        DetRun P x ⟨emb .rowCheck, pos₁, rg⟩ ⟨emb .remInit, pos₂, rg₂⟩ ∧
        ∀ r, r ≠ rI → r ≠ rJ → rg₂ r = rg r := by
    intro rem
    induction rem with
    | zero =>
      intro i pos₁ rg hrem hi hp _ hrU' hrI'
      have hieq : i = (regs rU).val := by omega
      have h1 := detRun_one (detStep_ltNo (P := P) (x := x) (c := ⟨emb .rowCheck, pos₁, rg⟩)
        (hemb .rowCheck) (by rw [hrI', hrU', hieq]; omega))
      exact ⟨pos₁, rg, by rw [hp, hieq], h1, fun _ _ _ => rfl⟩
    | succ rem ih =>
      intro i pos₁ rg hrem hi hp hrN' hrU' hrI'
      have hilt : i < (regs rU).val := by omega
      have h1 := detRun_one (detStep_ltYes (P := P) (x := x) (c := ⟨emb .rowCheck, pos₁, rg⟩)
        (hemb .rowCheck) (by rw [hrI', hrU']; omega))
      have h2 := detRun_one (detStep_zero (P := P) (x := x) (c := ⟨emb .colInit, pos₁, rg⟩)
        (hemb .colInit))
      set rg1 := Function.update rg rJ ⟨0, Nat.pow_pos (by omega)⟩
      have hblt : i * n + (n - 0) ≤ n * n := by
        calc i * n + (n - 0) = (i + 1) * n := by rw [Nat.sub_zero, Nat.add_one_mul]
          _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
      obtain ⟨pos₂, rg₂, hpos₂, hcol, hpresCol⟩ :=
        hcolLoop n 0 (i * n) pos₁ rg1 (by omega) (Nat.zero_le _) hblt hp
          (by simp [rg1, Function.update_of_ne hJN.symm, hrN']) (by simp [rg1])
      have hltI : (rg₂ rI).val + 1 < 2 ^ x.length.size := by
        rw [hpresCol rI hIJ]; simp [rg1, Function.update_of_ne hIJ, hrI']; omega
      have h3 := detRun_one (detStep_incOk (P := P) (x := x) (c := ⟨emb .rowInc, pos₂, rg₂⟩)
        (hemb .rowInc) hltI)
      set rg₃ := Function.update rg₂ rI ⟨(rg₂ rI).val + 1, hltI⟩
      have hp₂' : pos₂.val = 1 + (delimit b).length + 3 * ((i + 1) * n) := by
        rw [hpos₂, Nat.sub_zero, ← Nat.add_one_mul]
      obtain ⟨pos₃, rg₄, hpos₃, hrest, hpresRow⟩ :=
        ih (i + 1) pos₂ rg₃ (by omega) (by omega) hp₂'
          (by simp [rg₃, Function.update_of_ne hIN.symm, hpresCol rN hJN.symm, rg1,
            Function.update_of_ne hJN.symm, hrN'])
          (by simp [rg₃, Function.update_of_ne hIU.symm, hpresCol rU hJU.symm, rg1,
            Function.update_of_ne hJU.symm, hrU'])
          (by simp [rg₃, hpresCol rI hIJ, rg1, Function.update_of_ne hIJ, hrI'])
      refine ⟨pos₃, rg₄, hpos₃,
        detRun_trans (detRun_trans (detRun_trans (detRun_trans h1 h2) hcol) h3) hrest,
        fun r h1' h2' => by
          rw [hpresRow r h1' h2']
          simp [rg₃, Function.update_of_ne h1', hpresCol r h2', rg1, Function.update_of_ne h2']⟩
  -- Step 5: remainder loop advancing `3 * v` positions, then read bit at `+ 1`.
  have hremLoop : ∀ (rem j : ℕ) (pos₁ : Fin (x.length + 2))
      (rg : Fin R → Fin (2 ^ x.length.size)),
      (regs rV).val - j = rem → j ≤ (regs rV).val →
      pos₁.val = 1 + (delimit b).length + 3 * ((regs rU).val * n + j) →
      (rg rV).val = (regs rV).val → (rg rJ).val = j →
      ∃ pos₂ rg₂, pos₂.val = 1 + (delimit b).length + 3 * ((regs rU).val * n + (regs rV).val) ∧
        DetRun P x ⟨emb .remCheck, pos₁, rg⟩ ⟨emb .read1, pos₂, rg₂⟩ ∧
        ∀ r ≠ rJ, rg₂ r = rg r := by
    intro rem
    induction rem with
    | zero =>
      intro j pos₁ rg hrem hj hp hrV' hrJ'
      have hjeq : j = (regs rV).val := by omega
      have h1 := detRun_one (detStep_ltNo (P := P) (x := x) (c := ⟨emb .remCheck, pos₁, rg⟩)
        (hemb .remCheck) (by rw [hrJ', hrV', hjeq]; omega))
      exact ⟨pos₁, rg, by rw [hp, hjeq], h1, fun _ _ => rfl⟩
    | succ rem ih =>
      intro j pos₁ rg hrem hj hp hrV' hrJ'
      have hjlt : j < (regs rV).val := by omega
      have hidxLt : (regs rU).val * n + j < n * n := by
        calc (regs rU).val * n + j < (regs rU).val * n + n :=
          Nat.add_lt_add_left (lt_trans hjlt hv) _
          _ = ((regs rU).val + 1) * n := (Nat.add_one_mul _ _).symm
          _ ≤ n * n := Nat.mul_le_mul_right n hu
      have h1 := detRun_one (detStep_ltYes (P := P) (x := x) (c := ⟨emb .remCheck, pos₁, rg⟩)
        (hemb .remCheck) (by rw [hrJ', hrV']; omega))
      have h2 := detRun_one (detStep_inMoveRight (P := P) (x := x)
        (c := ⟨emb .rem1, pos₁, rg⟩) (hemb .rem1))
      have h3 := detRun_one (detStep_inMoveRight (P := P) (x := x)
        (c := ⟨emb .rem2, moveInputPos pos₁ .pos, rg⟩) (hemb .rem2))
      have h4 := detRun_one (detStep_inMoveRight (P := P) (x := x)
        (c := ⟨emb .rem3, moveInputPos (moveInputPos pos₁ .pos) .pos, rg⟩) (hemb .rem3))
      set pos' := moveInputPos (moveInputPos (moveInputPos pos₁ .pos) .pos) .pos
      have hp' : pos'.val = 1 + (delimit b).length + 3 * ((regs rU).val * n + (j + 1)) := by
        have p1 : (moveInputPos pos₁ .pos).val = pos₁.val + 1 :=
          moveInputPos_pos_val _ (by have := hxlen; omega)
        have p2 : (moveInputPos (moveInputPos pos₁ .pos) .pos).val = pos₁.val + 2 := by
          rw [moveInputPos_pos_val _ (by have := hxlen; omega), p1]
        rw [show pos' = moveInputPos (moveInputPos (moveInputPos pos₁ .pos) .pos) .pos from rfl,
          moveInputPos_pos_val _ (by have := hxlen; omega), p2, hp]; omega
      have hltJ : (rg rJ).val + 1 < 2 ^ x.length.size := by rw [hrJ']; omega
      have h5 := detRun_one (detStep_incOk (P := P) (x := x) (c := ⟨emb .remInc, pos', rg⟩)
        (hemb .remInc) hltJ)
      set rg' := Function.update rg rJ ⟨(rg rJ).val + 1, hltJ⟩
      obtain ⟨pos₂, rg₂, hpos₂, hrest, hpres⟩ :=
        ih (j + 1) pos' rg' (by omega) (by omega) hp'
          (by simp [rg', Function.update_of_ne hJV.symm, hrV']) (by simp [rg', hrJ'])
      refine ⟨pos₂, rg₂, hpos₂,
        detRun_trans (detRun_trans (detRun_trans (detRun_trans
          (detRun_trans h1 h2) h3) h4) h5) hrest,
        fun r hne => by rw [hpres r hne]; simp [rg', Function.update_of_ne hne]⟩
  -- Assemble Steps 1-5 and read `T[u * n + v]`.
  have hrowInit := detRun_one (detStep_zero (P := P) (x := x) (c := ⟨emb .rowInit, posAdj, regs⟩)
    (hemb .rowInit))
  set rgA := Function.update regs rI ⟨0, Nat.pow_pos (by omega)⟩
  obtain ⟨posRow, rgB, hposRow, hrowRun, hpresRow⟩ :=
    hrowLoop (regs rU).val 0 posAdj rgA (by omega) (Nat.zero_le _) (by simpa using hposAdj)
      (by simp [rgA, Function.update_of_ne hIN.symm, hrN])
      (by simp [rgA, Function.update_of_ne hIU.symm]) (by simp [rgA])
  have hremInit := detRun_one (detStep_zero (P := P) (x := x) (c := ⟨emb .remInit, posRow, rgB⟩)
    (hemb .remInit))
  set rgC := Function.update rgB rJ ⟨0, Nat.pow_pos (by omega)⟩
  obtain ⟨posBit0, rgD, hposBit0, hremRun, hpresRem⟩ :=
    hremLoop (regs rV).val 0 posRow rgC (by omega) (Nat.zero_le _) (by simpa using hposRow)
      (by simp [rgC, Function.update_of_ne hJV.symm, hpresRow rV hIV.symm hJV.symm, rgA,
        Function.update_of_ne hIV.symm]) (by simp [rgC])
  have hidxLt : (regs rU).val * n + (regs rV).val < n * n := by
    calc (regs rU).val * n + (regs rV).val < (regs rU).val * n + n := Nat.add_lt_add_left hv _
      _ = ((regs rU).val + 1) * n := (Nat.add_one_mul _ _).symm
      _ ≤ n * n := Nat.mul_le_mul_right n hu
  have hread1 := detRun_one (detStep_inMoveRight (P := P) (x := x)
    (c := ⟨emb .read1, posBit0, rgD⟩) (hemb .read1))
  set posBit1 := moveInputPos posBit0 .pos
  have hposBit1 : posBit1.val = 1 + (delimit b).length + 3 * ((regs rU).val * n +
    (regs rV).val) + 1 := by
    rw [show posBit1 = moveInputPos posBit0 .pos from rfl,
      moveInputPos_pos_val _ (by have := hxlen; omega), hposBit0]
  have hsymBit :
      inputTapeAt x posBit1.val = some (T.getD ((regs rU).val * n + (regs rV).val) false) := by
    rw [inputTapeAt_pos (by omega), hposBit1]
    have hsub : 1 + (delimit b).length + 3 * ((regs rU).val * n + (regs rV).val) + 1 - 1 =
        (delimit b).length + (3 * ((regs rU).val * n + (regs rV).val) + 1) := by omega
    rw [hsub, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, encodeBoolList_getElem?]
    have hlt3 : 3 * ((regs rU).val * n + (regs rV).val) + 1 < 3 * T.length := by omega
    have hm0 : (3 * ((regs rU).val * n + (regs rV).val) + 1) % 3 ≠ 0 := by omega
    have hm1 : (3 * ((regs rU).val * n + (regs rV).val) + 1) % 3 = 1 := by omega
    have hd3 : (3 * ((regs rU).val * n + (regs rV).val) + 1) / 3 =
        (regs rU).val * n + (regs rV).val := by omega
    rw [ite_eq_left hlt3, ite_eq_right hm0, ite_eq_left hm1, hd3,
      List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    rfl
  have hreadBit : DetRun P x ⟨emb .readBit, posBit1, rgD⟩
      ⟨if T.getD ((regs rU).val * n + (regs rV).val) false then onTrue else onFalse, posBit1,
        rgD⟩ := by
    cases htb : T.getD ((regs rU).val * n + (regs rV).val) false
    · rw [htb] at hsymBit
      simpa [htb] using detRun_one (detStep_inBranchFalse (P := P) (x := x)
        (c := ⟨emb .readBit, posBit1, rgD⟩) (hemb .readBit) hsymBit)
    · rw [htb] at hsymBit
      simpa [htb] using detRun_one (detStep_inBranchTrue (P := P) (x := x)
        (c := ⟨emb .readBit, posBit1, rgD⟩) (hemb .readBit) hsymBit)
  refine ⟨posBit1, rgD,
    detRun_trans hrew0 (detRun_trans hskipRun (detRun_trans hrowInit (detRun_trans hrowRun
      (detRun_trans hremInit (detRun_trans hremRun (detRun_trans hread1 hreadBit)))))),
    fun r h1' h2' => by
      rw [hpresRem r h2']; simp [rgC, Function.update_of_ne h2', hpresRow r h1' h2', rgA,
        Function.update_of_ne h1']⟩

-- Section 4: Recursive deterministic log-space FO evaluator (`FOLabel` / `foInst`).

def foDepth : TCFO → ℕ
  | .eq _ _ => 0
  | .rel _ _ => 0
  | .not φ => foDepth φ
  | .and φ₁ φ₂ => max (foDepth φ₁) (foDepth φ₂)
  | .or φ₁ φ₂ => max (foDepth φ₁) (foDepth φ₂)
  | .exists φ => foDepth φ + 1
  | .tc _ _ _ => 0

inductive FOLabel : TCFO → Type where
  | entry {φ : TCFO} : FOLabel φ
  | edge {φ : TCFO} (e : EdgeL) : FOLabel φ
  | andL {φ₁ φ₂ : TCFO} (l : FOLabel φ₁) : FOLabel (.and φ₁ φ₂)
  | andR {φ₁ φ₂ : TCFO} (l : FOLabel φ₂) : FOLabel (.and φ₁ φ₂)
  | orL {φ₁ φ₂ : TCFO} (l : FOLabel φ₁) : FOLabel (.or φ₁ φ₂)
  | orR {φ₁ φ₂ : TCFO} (l : FOLabel φ₂) : FOLabel (.or φ₁ φ₂)
  | notIn {φ : TCFO} (l : FOLabel φ) : FOLabel (.not φ)
  | exCheck {φ : TCFO} : FOLabel (.exists φ)
  | exBody {φ : TCFO} (l : FOLabel φ) : FOLabel (.exists φ)
  | exInc {φ : TCFO} : FOLabel (.exists φ)

instance finite_foLabel (φ : TCFO) : Finite (FOLabel φ) := by
  induction φ with
  | eq v₁ v₂ =>
    let g : Unit ⊕ EdgeL → FOLabel (.eq v₁ v₂)
      | .inl () => .entry | .inr e => .edge e
    exact Finite.of_surjective g fun l => by cases l with
      | entry => exact ⟨.inl (), rfl⟩ | edge e => exact ⟨.inr e, rfl⟩
  | rel s args =>
    let g : Unit ⊕ EdgeL → FOLabel (.rel s args)
      | .inl () => .entry | .inr e => .edge e
    exact Finite.of_surjective g fun l => by cases l with
      | entry => exact ⟨.inl (), rfl⟩ | edge e => exact ⟨.inr e, rfl⟩
  | not φ ih =>
    let g : Unit ⊕ EdgeL ⊕ FOLabel φ → FOLabel (.not φ)
      | .inl () => .entry | .inr (.inl e) => .edge e | .inr (.inr l) => .notIn l
    exact Finite.of_surjective g fun l => by cases l with
      | entry => exact ⟨.inl (), rfl⟩ | edge e => exact ⟨.inr (.inl e), rfl⟩
      | notIn l => exact ⟨.inr (.inr l), rfl⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    let g : Unit ⊕ EdgeL ⊕ FOLabel φ₁ ⊕ FOLabel φ₂ → FOLabel (.and φ₁ φ₂)
      | .inl () => .entry | .inr (.inl e) => .edge e
      | .inr (.inr (.inl l)) => .andL l | .inr (.inr (.inr l)) => .andR l
    exact Finite.of_surjective g fun l => by cases l with
      | entry => exact ⟨.inl (), rfl⟩ | edge e => exact ⟨.inr (.inl e), rfl⟩
      | andL l => exact ⟨.inr (.inr (.inl l)), rfl⟩ | andR l => exact ⟨.inr (.inr (.inr l)), rfl⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    let g : Unit ⊕ EdgeL ⊕ FOLabel φ₁ ⊕ FOLabel φ₂ → FOLabel (.or φ₁ φ₂)
      | .inl () => .entry | .inr (.inl e) => .edge e
      | .inr (.inr (.inl l)) => .orL l | .inr (.inr (.inr l)) => .orR l
    exact Finite.of_surjective g fun l => by cases l with
      | entry => exact ⟨.inl (), rfl⟩ | edge e => exact ⟨.inr (.inl e), rfl⟩
      | orL l => exact ⟨.inr (.inr (.inl l)), rfl⟩ | orR l => exact ⟨.inr (.inr (.inr l)), rfl⟩
  | «exists» φ ih =>
    let g : Fin 3 ⊕ EdgeL ⊕ FOLabel φ → FOLabel (.exists φ)
      | .inl ⟨0, _⟩ => .entry | .inl ⟨1, _⟩ => .exCheck | .inl ⟨2, _⟩ => .exInc
      | .inl ⟨_ + 3, h⟩ => absurd h (by omega)
      | .inr (.inl e) => .edge e | .inr (.inr l) => .exBody l
    exact Finite.of_surjective g fun l => by cases l with
      | entry => exact ⟨.inl ⟨0, by omega⟩, rfl⟩ | exCheck => exact ⟨.inl ⟨1, by omega⟩, rfl⟩
      | exInc => exact ⟨.inl ⟨2, by omega⟩, rfl⟩ | edge e => exact ⟨.inr (.inl e), rfl⟩
      | exBody l => exact ⟨.inr (.inr l), rfl⟩
  | tc φ xs ys _ =>
    let g : Unit ⊕ EdgeL → FOLabel (.tc φ xs ys)
      | .inl () => .entry | .inr e => .edge e
    exact Finite.of_surjective g fun l => by cases l with
      | entry => exact ⟨.inl (), rfl⟩ | edge e => exact ⟨.inr e, rfl⟩

-- Register layout `5 + 2 * a + d`:
-- `0 = rN`, `1 = rZero`, `2 = rI`, `3 = rJ`, `4 = rTmp`,
-- `5 + c = rU c`, `5 + a + c = rV c`, `5 + 2 * a + q = rQ q`.

def rN (a d : ℕ) : Fin (5 + 2 * a + d) := ⟨0, by omega⟩
def rZero (a d : ℕ) : Fin (5 + 2 * a + d) := ⟨1, by omega⟩
def rI (a d : ℕ) : Fin (5 + 2 * a + d) := ⟨2, by omega⟩
def rJ (a d : ℕ) : Fin (5 + 2 * a + d) := ⟨3, by omega⟩
def rTmp (a d : ℕ) : Fin (5 + 2 * a + d) := ⟨4, by omega⟩
def rU (a d : ℕ) (c : Fin a) : Fin (5 + 2 * a + d) := ⟨5 + c.val, by omega⟩
def rV (a d : ℕ) (c : Fin a) : Fin (5 + 2 * a + d) := ⟨5 + a + c.val, by omega⟩
def rQ (a d : ℕ) (q : Fin d) : Fin (5 + 2 * a + d) := ⟨5 + 2 * a + q.val, by omega⟩

def varReg (a d k : ℕ) (hk : k ≤ d) (idx : ℕ) : Fin (5 + 2 * a + d) :=
  if h1 : idx < k then rQ a d ⟨k - 1 - idx, by omega⟩
  else if h2 : idx < k + a then rU a d ⟨idx - k, by omega⟩
  else if h3 : idx < k + 2 * a then rV a d ⟨idx - (k + a), by omega⟩
  else rZero a d

def foInst {L : Type} (a d : ℕ) :
    (φ : TCFO) → (k : ℕ) → k + foDepth φ ≤ d → L → L → (FOLabel φ → L) →
    FOLabel φ → RegInst (5 + 2 * a + d) L
  | .eq x y, k, hk, onT, onF, _, .entry =>
      .eq (varReg a d k (by simp [foDepth] at hk; omega) x)
        (varReg a d k (by simp [foDepth] at hk; omega) y) onT onF
  | .eq _ _, _, _, _, _, _, .edge _ => .reject
  | .rel sym args, k, hk, onT, onF, emb, .entry =>
      match sym, args with
      | 0, [x, y] =>
          .lt (varReg a d k (by simp [foDepth] at hk; omega) x)
            (varReg a d k (by simp [foDepth] at hk; omega) y) onT onF
      | 1, [_, _] => .eq (rZero a d) (rZero a d) (emb (.edge .rew0)) onF
      | _, _ => .eq (rZero a d) (rZero a d) onF onF
  | .rel sym args, k, hk, onT, onF, emb, .edge e =>
      match sym, args with
      | 1, [x, y] =>
          edgeInst (rN a d) (varReg a d k (by simp [foDepth] at hk; omega) x)
            (varReg a d k (by simp [foDepth] at hk; omega) y)
            (rI a d) (rJ a d) onT onF (fun e' => emb (.edge e')) e
      | _, _ => .reject
  | .not φ, k, hk, onT, onF, emb, l =>
      match l with
      | .entry => .eq (rZero a d) (rZero a d) (emb (.notIn .entry)) onF
      | .edge _ => .reject
      | .notIn l' => foInst a d φ k (by simpa [foDepth] using hk) onF onT (fun z => emb
        (.notIn z)) l'
  | .and φ₁ φ₂, k, hk, onT, onF, emb, l =>
      match l with
      | .entry => .eq (rZero a d) (rZero a d) (emb (.andL .entry)) onF
      | .edge _ => .reject
      | .andL l' =>
          foInst a d φ₁ k (by simp only [foDepth] at hk; omega)
            (emb (.andR .entry)) onF (fun z => emb (.andL z)) l'
      | .andR l' =>
          foInst a d φ₂ k (by simp only [foDepth] at hk; omega)
            onT onF (fun z => emb (.andR z)) l'
  | .or φ₁ φ₂, k, hk, onT, onF, emb, l =>
      match l with
      | .entry => .eq (rZero a d) (rZero a d) (emb (.orL .entry)) onF
      | .edge _ => .reject
      | .orL l' =>
          foInst a d φ₁ k (by simp only [foDepth] at hk; omega)
            onT (emb (.orR .entry)) (fun z => emb (.orL z)) l'
      | .orR l' =>
          foInst a d φ₂ k (by simp only [foDepth] at hk; omega)
            onT onF (fun z => emb (.orR z)) l'
  | .exists φ, k, hk, onT, onF, emb, l =>
      match l with
      | .entry => .zero (rQ a d ⟨k, by simp only [foDepth] at hk; omega⟩) (emb .exCheck)
      | .edge _ => .reject
      | .exCheck =>
          .lt (rQ a d ⟨k, by simp only [foDepth] at hk; omega⟩) (rN a d)
            (emb (.exBody .entry)) onF
      | .exBody l' =>
          foInst a d φ (k + 1) (by simp only [foDepth] at hk; omega)
            onT (emb .exInc) (fun z => emb (.exBody z)) l'
      | .exInc =>
          .inc (rQ a d ⟨k, by simp only [foDepth] at hk; omega⟩) (emb .exCheck) onF
  | .tc _ _ _, _, _, _, _, _, _ => .reject

private def EnvMatches {a d n m : ℕ} (k : ℕ) (hk : k ≤ d)
    (ρ : ℕ → Fin n) (regs : Fin (5 + 2 * a + d) → Fin (2 ^ m)) : Prop :=
  (regs (rN a d)).val = n ∧ (regs (rZero a d)).val = 0 ∧
  ∀ idx : ℕ, (regs (varReg a d k hk idx)).val = (ρ idx).val

private def RegPreserved {a d m : ℕ} (k : ℕ)
    (regs regs' : Fin (5 + 2 * a + d) → Fin (2 ^ m)) : Prop :=
  ∀ r : Fin (5 + 2 * a + d), r ≠ rI a d → r ≠ rJ a d → r.val < 5 + 2 * a + k → regs' r = regs r

private theorem regPreserved_trans {a d m k : ℕ}
    {r₁ r₂ r₃ : Fin (5 + 2 * a + d) → Fin (2 ^ m)}
    (h1 : RegPreserved k r₁ r₂) (h2 : RegPreserved k r₂ r₃) : RegPreserved k r₁ r₃ :=
  fun r hI hJ hlt => (h2 r hI hJ hlt).trans (h1 r hI hJ hlt)

private theorem envMatches_of_preserved {a d n m k : ℕ} {hk : k ≤ d}
    {ρ : ℕ → Fin n} {regs regs' : Fin (5 + 2 * a + d) → Fin (2 ^ m)}
    (he : EnvMatches k hk ρ regs) (hp : RegPreserved k regs regs') :
    EnvMatches k hk ρ regs' := by
  refine ⟨by rw [hp (rN a d) (by simp [rN, rI]) (by simp [rN, rJ]) (by simp [rN])]; exact he.1,
    by rw [hp (rZero a d) (by simp [rZero, rI]) (by simp [rZero,
      rJ]) (by simp [rZero]; omega)]; exact he.2.1,
    fun idx => ?_⟩
  have hneI : varReg a d k hk idx ≠ rI a d := by
    unfold varReg rI rQ rU rV rZero; split_ifs <;> intro h <;> have :=
      congrArg Fin.val h <;> simp at this <;> omega
  have hneJ : varReg a d k hk idx ≠ rJ a d := by
    unfold varReg rJ rQ rU rV rZero; split_ifs <;> intro h <;> have :=
      congrArg Fin.val h <;> simp at this <;> omega
  have hlt : (varReg a d k hk idx).val < 5 + 2 * a + k := by
    unfold varReg rQ rU rV rZero; split_ifs <;> simp <;> omega
  rw [hp _ hneI hneJ hlt]; exact he.2.2 idx

open Classical in
private theorem detRun_foInst {L : Type} {a d : ℕ} (P : RegProg (5 + 2 * a + d) L)
    {n : ℕ} {b T : List Bool} (hT : T.length = n * n) (hn : 1 ≤ n)
    (φ : TCFO) (hfo : IsFO φ) (k : ℕ) (hk : k + foDepth φ ≤ d)
    (onT onF : L) (emb : FOLabel φ → L)
    (hemb : ∀ l, P.inst (emb l) = foInst a d φ k hk onT onF emb l)
    (ρ : ℕ → Fin n)
    (pos : Fin ((delimit b ++ encodeBoolList T).length + 2))
    (regs : Fin (5 + 2 * a + d) → Fin (2 ^ (delimit b ++ encodeBoolList T).length.size))
    (henv : EnvMatches k (by omega) ρ regs) :
    let x := delimit b ++ encodeBoolList T
    ∃ pos' regs',
      DetRun P x ⟨emb .entry, pos, regs⟩
        ⟨if tcEval (n, T) ρ (tcBase (n, T)) φ then onT else onF, pos', regs'⟩ ∧
      RegPreserved k regs regs' := by
  dsimp only
  let x := delimit b ++ encodeBoolList T
  have hbound : n + 1 < 2 ^ x.length.size := (graph_size_bound (b := b) hT).2 hn
  induction φ generalizing k onT onF ρ pos regs with
  | eq v₁ v₂ =>
    by_cases he : ρ v₁ = ρ v₂
    · have hreg : regs (varReg a d k (by simp [foDepth] at hk; omega) v₁) =
          regs (varReg a d k (by simp [foDepth] at hk; omega) v₂) :=
        Fin.ext (by rw [henv.2.2 v₁, henv.2.2 v₂, he])
      refine ⟨pos, regs, ?_, fun _ _ _ _ => rfl⟩
      simpa [tcEval, he] using detRun_one (detStep_eqYes (P := P) (x := x)
        (c := ⟨emb .entry, pos, regs⟩) (hemb .entry) hreg)
    · have hreg : regs (varReg a d k (by simp [foDepth] at hk; omega) v₁) ≠
          regs (varReg a d k (by simp [foDepth] at hk; omega) v₂) := fun h =>
        he (Fin.ext (by rw [← henv.2.2 v₁, ← henv.2.2 v₂, h]))
      refine ⟨pos, regs, ?_, fun _ _ _ _ => rfl⟩
      simpa [tcEval, he] using detRun_one (detStep_eqNo (P := P) (x := x)
        (c := ⟨emb .entry, pos, regs⟩) (hemb .entry) hreg)
  | rel sym args =>
    cases sym with
    | zero =>
      match args with
      | [v₁, v₂] =>
        by_cases hl : (ρ v₁).val < (ρ v₂).val
        · have hreg : (regs (varReg a d k (by simp [foDepth] at hk; omega) v₁)).val <
              (regs (varReg a d k (by simp [foDepth] at hk; omega) v₂)).val := by
            rw [henv.2.2 v₁, henv.2.2 v₂]; exact hl
          refine ⟨pos, regs, ?_, fun _ _ _ _ => rfl⟩
          simpa [tcEval, tcBase, hl] using detRun_one (detStep_ltYes (P := P) (x := x)
            (c := ⟨emb .entry, pos, regs⟩) (hemb .entry) hreg)
        · have hreg : ¬ (regs (varReg a d k (by simp [foDepth] at hk; omega) v₁)).val <
              (regs (varReg a d k (by simp [foDepth] at hk; omega) v₂)).val := by
            rw [henv.2.2 v₁, henv.2.2 v₂]; exact hl
          refine ⟨pos, regs, ?_, fun _ _ _ _ => rfl⟩
          simpa [tcEval, tcBase, hl] using detRun_one (detStep_ltNo (P := P) (x := x)
            (c := ⟨emb .entry, pos, regs⟩) (hemb .entry) hreg)
      | [] | [_] | _ :: _ :: _ :: _ =>
        refine ⟨pos, regs, ?_, fun _ _ _ _ => rfl⟩
        simpa [tcEval, tcBase] using detRun_one (detStep_eqYes (P := P) (x := x)
          (c := ⟨emb .entry, pos, regs⟩) (hemb .entry) rfl)
    | succ sym =>
      cases sym with
      | zero =>
        match args with
        | [v₁, v₂] =>
          have hjmp := detRun_one (detStep_eqYes (P := P) (x := x)
            (c := ⟨emb .entry, pos, regs⟩) (hemb .entry) rfl)
          have hneI : ∀ idx, rI a d ≠ varReg a d k (by simp [foDepth] at hk; omega) idx :=
            fun idx => by
            unfold varReg rI rQ rU rV rZero; split_ifs <;> intro h <;> have :=
              congrArg Fin.val h <;> simp at this <;> omega
          have hneJ : ∀ idx, rJ a d ≠ varReg a d k (by simp [foDepth] at hk; omega) idx :=
            fun idx => by
            unfold varReg rJ rQ rU rV rZero; split_ifs <;> intro h <;> have :=
              congrArg Fin.val h <;> simp at this <;> omega
          obtain ⟨pos', regs', hedge, hpres⟩ := detRun_edgeInst P (rN a d)
            (varReg a d k (by simp [foDepth] at hk; omega) v₁)
            (varReg a d k (by simp [foDepth] at hk; omega) v₂)
            (rI a d) (rJ a d) onT onF (fun e => emb (.edge e))
            (fun e => hemb (.edge e))
            (by simp [rI, rJ]) (by simp [rI, rN]) (hneI v₁) (hneI v₂)
            (by simp [rJ, rN]) (hneJ v₁) (hneJ v₂)
            hT hn pos regs henv.1 (by rw [henv.2.2 v₁]; exact (ρ v₁).isLt)
            (by rw [henv.2.2 v₂]; exact (ρ v₂).isLt)
          refine ⟨pos', regs', ?_, fun r hI hJ _ => hpres r hI hJ⟩
          have hteq : (if T.getD ((regs (varReg a d k
            (by simp [foDepth] at hk; omega) v₁)).val * n +
                (regs (varReg a d k (by simp [foDepth] at hk; omega) v₂)).val) false = true
              then onT else onF) =
              (if tcEval (n, T) ρ (tcBase (n, T)) (.rel 1 [v₁, v₂]) then onT else onF) := by
            simp only [tcEval, tcBase, tcEdge, List.map_cons, List.map_nil, henv.2.2 v₁,
              henv.2.2 v₂]
          rw [← hteq]
          exact detRun_trans hjmp hedge
        | [] | [_] | _ :: _ :: _ :: _ =>
          refine ⟨pos, regs, ?_, fun _ _ _ _ => rfl⟩
          simpa [tcEval, tcBase] using detRun_one (detStep_eqYes (P := P) (x := x)
            (c := ⟨emb .entry, pos, regs⟩) (hemb .entry) rfl)
      | succ _ =>
        refine ⟨pos, regs, ?_, fun _ _ _ _ => rfl⟩
        simpa [tcEval, tcBase] using detRun_one (detStep_eqYes (P := P) (x := x)
          (c := ⟨emb .entry, pos, regs⟩) (hemb .entry) rfl)
  | not φ ih =>
    have hjmp := detRun_one (detStep_eqYes (P := P) (x := x)
      (c := ⟨emb .entry, pos, regs⟩) (hemb .entry) rfl)
    obtain ⟨pos', regs', hrun, hpres⟩ := ih hfo k (by simpa [foDepth] using hk) onF onT
      (fun l => emb (.notIn l)) (fun l => hemb (.notIn l)) ρ pos regs henv
    refine ⟨pos', regs', ?_, hpres⟩
    have hsw : (if tcEval (n, T) ρ (tcBase (n, T)) φ then onF else onT) =
        (if tcEval (n, T) ρ (tcBase (n, T)) (.not φ) then onT else onF) := by
      simp only [tcEval]; by_cases h : tcEval (n, T) ρ (tcBase (n, T)) φ <;> simp [h]
    rw [← hsw]; exact detRun_trans hjmp hrun
  | and φ₁ φ₂ ih₁ ih₂ =>
    have hjmp := detRun_one (detStep_eqYes (P := P) (x := x)
      (c := ⟨emb .entry, pos, regs⟩) (hemb .entry) rfl)
    obtain ⟨pos₁, regs₁, hrun₁, hpres₁⟩ := ih₁ hfo.1 k (by simp only [foDepth] at hk; omega)
      (emb (.andR .entry)) onF (fun l => emb (.andL l)) (fun l => hemb (.andL l)) ρ pos regs henv
    by_cases h1 : tcEval (n, T) ρ (tcBase (n, T)) φ₁
    · simp only [h1, ↓reduceIte] at hrun₁
      obtain ⟨pos₂, regs₂, hrun₂, hpres₂⟩ := ih₂ hfo.2 k (by simp only [foDepth] at hk; omega)
        onT onF (fun l => emb (.andR l)) (fun l => hemb (.andR l)) ρ pos₁ regs₁
        (envMatches_of_preserved henv hpres₁)
      refine ⟨pos₂, regs₂, ?_, regPreserved_trans hpres₁ hpres₂⟩
      have heq : (if tcEval (n, T) ρ (tcBase (n, T)) φ₂ then onT else onF) =
          (if tcEval (n, T) ρ (tcBase (n, T)) (.and φ₁ φ₂) then onT else onF) := by
        simp [tcEval, h1]
      rw [← heq]; exact detRun_trans (detRun_trans hjmp hrun₁) hrun₂
    · simp only [h1, ↓reduceIte] at hrun₁
      refine ⟨pos₁, regs₁, ?_, hpres₁⟩
      have heq : onF = (if tcEval (n, T) ρ (tcBase (n, T)) (.and φ₁ φ₂) then onT else onF) := by
        simp [tcEval, h1]
      rw [← heq]; exact detRun_trans hjmp hrun₁
  | or φ₁ φ₂ ih₁ ih₂ =>
    have hjmp := detRun_one (detStep_eqYes (P := P) (x := x)
      (c := ⟨emb .entry, pos, regs⟩) (hemb .entry) rfl)
    obtain ⟨pos₁, regs₁, hrun₁, hpres₁⟩ := ih₁ hfo.1 k (by simp only [foDepth] at hk; omega)
      onT (emb (.orR .entry)) (fun l => emb (.orL l)) (fun l => hemb (.orL l)) ρ pos regs henv
    by_cases h1 : tcEval (n, T) ρ (tcBase (n, T)) φ₁
    · simp only [h1, ↓reduceIte] at hrun₁
      refine ⟨pos₁, regs₁, ?_, hpres₁⟩
      have heq : onT = (if tcEval (n, T) ρ (tcBase (n, T)) (.or φ₁ φ₂) then onT else onF) := by
        simp [tcEval, h1]
      rw [← heq]; exact detRun_trans hjmp hrun₁
    · simp only [h1, ↓reduceIte] at hrun₁
      obtain ⟨pos₂, regs₂, hrun₂, hpres₂⟩ := ih₂ hfo.2 k (by simp only [foDepth] at hk; omega)
        onT onF (fun l => emb (.orR l)) (fun l => hemb (.orR l)) ρ pos₁ regs₁
        (envMatches_of_preserved henv hpres₁)
      refine ⟨pos₂, regs₂, ?_, regPreserved_trans hpres₁ hpres₂⟩
      have heq : (if tcEval (n, T) ρ (tcBase (n, T)) φ₂ then onT else onF) =
          (if tcEval (n, T) ρ (tcBase (n, T)) (.or φ₁ φ₂) then onT else onF) := by
        simp [tcEval, h1]
      rw [← heq]; exact detRun_trans (detRun_trans hjmp hrun₁) hrun₂
  | «exists» φ ih =>
    have hklt : k < d := by simp only [foDepth] at hk; omega
    have hinit := detRun_one (detStep_zero (P := P) (x := x)
      (c := ⟨emb .entry, pos, regs⟩) (hemb .entry))
    set rg0 := Function.update regs (rQ a d ⟨k, hklt⟩) ⟨0, Nat.pow_pos (by omega)⟩
    have hpres0 : RegPreserved k regs rg0 := fun r _ _ hlt => by
      have hne : r ≠ rQ a d ⟨k, hklt⟩ := fun h => by subst h; simp [rQ] at hlt
      exact Function.update_of_ne hne _ regs
    have hstepOne : ∀ (q : ℕ) (hqn : q < n) (pos₁ : Fin (x.length + 2))
        (rg₁ : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)),
        RegPreserved k regs rg₁ → (rg₁ (rQ a d ⟨k, hklt⟩)).val = q →
        ∃ pos₂ rg₂,
          DetRun P x ⟨emb .exCheck, pos₁, rg₁⟩
            ⟨if tcEval (n, T) (consEnv ⟨q, hqn⟩ ρ) (tcBase (n, T)) φ then onT else emb .exCheck,
              pos₂, rg₂⟩ ∧
          RegPreserved k regs rg₂ ∧
          (¬ tcEval (n, T) (consEnv ⟨q, hqn⟩ ρ) (tcBase (n, T)) φ →
            (rg₂ (rQ a d ⟨k, hklt⟩)).val = q + 1) := by
      intro q hqn pos₁ rg₁ hpr1 hq1
      have henv1 : EnvMatches k (by omega) ρ rg₁ := envMatches_of_preserved henv hpr1
      have hchk := detRun_one (detStep_ltYes (P := P) (x := x)
        (c := ⟨emb .exCheck, pos₁, rg₁⟩) (hemb .exCheck) (by rw [hq1, henv1.1]; exact hqn))
      have henvSub : EnvMatches (k + 1) (by omega) (consEnv ⟨q, hqn⟩ ρ) rg₁ := by
        refine ⟨henv1.1, henv1.2.1, fun idx => ?_⟩
        cases idx with
        | zero =>
          simp only [varReg, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, Nat.sub_zero,
            consEnv_zero]
          exact hq1
        | succ idx =>
          simp only [consEnv_succ]
          have hvr : varReg a d (k + 1) (by omega) (idx + 1) = varReg a d k (by omega) idx := by
            unfold varReg
            by_cases h1 : idx < k
            · have h1' : idx + 1 < k + 1 := by omega
              rw [dite_eq_left h1', dite_eq_left h1]
              congr 1; apply Fin.ext; simp; omega
            · have h1' : ¬ idx + 1 < k + 1 := by omega
              rw [dite_eq_right h1', dite_eq_right h1]
              by_cases h2 : idx < k + a
              · have h2' : idx + 1 < k + 1 + a := by omega
                rw [dite_eq_left h2', dite_eq_left h2]
                congr 1; apply Fin.ext; simp
              · have h2' : ¬ idx + 1 < k + 1 + a := by omega
                rw [dite_eq_right h2', dite_eq_right h2]
                by_cases h3 : idx < k + 2 * a
                · have h3' : idx + 1 < k + 1 + 2 * a := by omega
                  rw [dite_eq_left h3', dite_eq_left h3]
                  congr 1; apply Fin.ext; simp; omega
                · have h3' : ¬ idx + 1 < k + 1 + 2 * a := by omega
                  rw [dite_eq_right h3', dite_eq_right h3]
          rw [hvr]; exact henv1.2.2 idx
      obtain ⟨pos₂, rg₂, hbody, hpr2⟩ := ih hfo (k + 1) (by simp only [foDepth] at hk; omega)
        onT (emb .exInc) (fun l => emb (.exBody l)) (fun l => hemb (.exBody l))
        (consEnv ⟨q, hqn⟩ ρ) pos₁ rg₁ henvSub
      have hpr12 : RegPreserved k regs rg₂ :=
        regPreserved_trans hpr1 fun r hI hJ hlt => hpr2 r hI hJ (by omega)
      by_cases hsat : tcEval (n, T) (consEnv ⟨q, hqn⟩ ρ) (tcBase (n, T)) φ
      · rw [ite_eq_left hsat] at hbody
        exact ⟨pos₂, rg₂, by rw [ite_eq_left hsat]; exact detRun_trans hchk hbody, hpr12,
          fun h => absurd hsat h⟩
      · rw [ite_eq_right hsat] at hbody
        have hq2 : (rg₂ (rQ a d ⟨k, hklt⟩)).val = q := by
          have := hpr2 (rQ a d ⟨k, hklt⟩) (by simp [rQ, rI, Fin.ext_iff]; omega)
            (by simp [rQ, rJ, Fin.ext_iff]; omega) (by simp [rQ])
          rw [this, hq1]
        have hltQ : (rg₂ (rQ a d ⟨k, hklt⟩)).val + 1 < 2 ^ x.length.size := by rw [hq2]; omega
        have hinc := detRun_one (detStep_incOk (P := P) (x := x)
          (c := ⟨emb .exInc, pos₂, rg₂⟩) (hemb .exInc) hltQ)
        set rg₃ := Function.update rg₂ (rQ a d ⟨k, hklt⟩) ⟨(rg₂ (rQ a d ⟨k, hklt⟩)).val + 1, hltQ⟩
        refine ⟨pos₂, rg₃,
          by rw [ite_eq_right hsat]; exact detRun_trans (detRun_trans hchk hbody) hinc,
          regPreserved_trans hpr12 fun r _ _ hlt =>
            Function.update_of_ne (fun h => by subst h; simp [rQ] at hlt) _ rg₂,
          fun _ => by simp [rg₃, hq2]⟩
    have hpref : ∀ (m₀ : ℕ) (hm : m₀ ≤ n),
        (∀ q (hq : q < m₀), ¬ tcEval (n, T) (consEnv ⟨q, lt_of_lt_of_le hq hm⟩ ρ) (tcBase (n,
          T)) φ) →
        ∃ pos₁ rg₁, DetRun P x ⟨emb .exCheck, pos, rg0⟩ ⟨emb .exCheck, pos₁, rg₁⟩ ∧
          RegPreserved k regs rg₁ ∧ (rg₁ (rQ a d ⟨k, hklt⟩)).val = m₀ := by
      intro m₀
      induction m₀ with
      | zero => intro _ _; exact ⟨pos, rg0, DetRun.refl _, hpres0, by simp [rg0]⟩
      | succ m₀ ihm =>
        intro hm hnone
        obtain ⟨pos₁, rg₁, hp1, hpr1, hq1⟩ := ihm (by omega) fun q hq => hnone q (by omega)
        obtain ⟨pos₂, rg₂, hs1, hpr2, hq2⟩ := hstepOne m₀ (by omega) pos₁ rg₁ hpr1 hq1
        have hns := hnone m₀ (Nat.lt_succ_self m₀)
        rw [ite_eq_right hns] at hs1
        exact ⟨pos₂, rg₂, detRun_trans hp1 hs1, hpr2, hq2 hns⟩
    have hconsEq : ∀ a₀ : Fin n, consEnv a₀ ρ = fun j => match j with | 0 => a₀ | j + 1 => ρ j :=
      fun a₀ => funext fun j => by cases j <;> rfl
    by_cases hex : ∃ a₀ : Fin n, tcEval (n, T) (consEnv a₀ ρ) (tcBase (n, T)) φ
    · have hexNat : ∃ q : ℕ, ∃ hq : q < n, tcEval (n, T) (consEnv ⟨q, hq⟩ ρ) (tcBase (n, T)) φ := by
        obtain ⟨⟨q, hq⟩, hs⟩ := hex; exact ⟨q, hq, hs⟩
      let q₀ := Nat.find hexNat
      obtain ⟨hq₀, hsat₀⟩ := Nat.find_spec hexNat
      have hmin : ∀ q (hq : q < q₀),
          ¬ tcEval (n, T) (consEnv ⟨q, lt_of_lt_of_le hq (le_of_lt hq₀)⟩ ρ) (tcBase (n, T)) φ :=
        fun q hq hs => Nat.find_min hexNat hq ⟨_, hs⟩
      obtain ⟨pos₁, rg₁, hp1, hpr1, hq1⟩ := hpref q₀ (le_of_lt hq₀) hmin
      obtain ⟨pos₂, rg₂, hs1, hpr2, _⟩ := hstepOne q₀ hq₀ pos₁ rg₁ hpr1 hq1
      rw [ite_eq_left hsat₀] at hs1
      refine ⟨pos₂, rg₂, ?_, hpr2⟩
      have hev : tcEval (n, T) ρ (tcBase (n, T)) (.exists φ) := by
        obtain ⟨a₀, ha₀⟩ := hex
        exact ⟨a₀, (congrArg (fun ρ' => tcEval (n, T) ρ' (tcBase (n, T)) φ) (hconsEq a₀)).mp ha₀⟩
      rw [ite_eq_left hev]
      exact detRun_trans (detRun_trans hinit hp1) hs1
    · have hnone : ∀ q (hq : q < n), ¬ tcEval (n, T) (consEnv ⟨q, hq⟩ ρ) (tcBase (n, T)) φ :=
        fun q hq hs => hex ⟨⟨q, hq⟩, hs⟩
      obtain ⟨pos₁, rg₁, hp1, hpr1, hq1⟩ := hpref n (le_refl n) hnone
      have henv1 : EnvMatches k (by omega) ρ rg₁ := envMatches_of_preserved henv hpr1
      have hdone := detRun_one (detStep_ltNo (P := P) (x := x)
        (c := ⟨emb .exCheck, pos₁, rg₁⟩) (hemb .exCheck) (by rw [hq1, henv1.1]; omega))
      refine ⟨pos₁, rg₁, ?_, hpr1⟩
      have hnev : ¬ tcEval (n, T) ρ (tcBase (n, T)) (.exists φ) := by
        rintro ⟨a₀, ha₀⟩
        exact hex ⟨a₀, (congrArg (fun ρ' => tcEval (n, T) ρ' (tcBase (n,
          T)) φ) (hconsEq a₀)).mpr ha₀⟩
      rw [ite_eq_right hnev]
      exact detRun_trans (detRun_trans hinit hp1) hdone
  | tc _ _ _ => exact False.elim hfo

-- Section 5: Complete `RegProg` for `StdReach`, graph validation, and small-graph dispatch.

inductive MainL (a : ℕ) (ψ : TCFO) where
  | start
  | valRowInit | valRowCheck | valColInit | valColCheck
  | valT1 | valMove1 | valT2 | valMove2 | valT3 | valMove3
  | valColInc | valRowInc | valEof
  | checkN0 | small0 | checkN1Copy | checkN1Inc | checkN1Eq
  | small1Edge (e : EdgeL) | small1T | small1F
  | initU (c : Fin a)
  | checkMaxCopy (c : Fin a) | checkMaxInc (c : Fin a) | checkMaxEq (c : Fin a)
  | guessV (c : Fin a) | checkV (c : Fin a)
  | fo (l : FOLabel ψ)
  | copyV (c : Fin a)
  | accept | reject

instance finite_mainL (a : ℕ) (ψ : TCFO) : Finite (MainL a ψ) := by
  let S := Fin 22 ⊕ EdgeL ⊕ Fin a ⊕ Fin a ⊕ Fin a ⊕ Fin a ⊕ Fin a ⊕ Fin a ⊕ FOLabel ψ ⊕ Fin a
  let g : S → MainL a ψ
    | .inl ⟨0, _⟩ => .start | .inl ⟨1, _⟩ => .valRowInit | .inl ⟨2, _⟩ => .valRowCheck
    | .inl ⟨3, _⟩ => .valColInit | .inl ⟨4, _⟩ => .valColCheck | .inl ⟨5, _⟩ => .valT1
    | .inl ⟨6, _⟩ => .valMove1 | .inl ⟨7, _⟩ => .valT2 | .inl ⟨8, _⟩ => .valMove2
    | .inl ⟨9, _⟩ => .valT3 | .inl ⟨10, _⟩ => .valMove3 | .inl ⟨11, _⟩ => .valColInc
    | .inl ⟨12, _⟩ => .valRowInc | .inl ⟨13, _⟩ => .valEof | .inl ⟨14, _⟩ => .checkN0
    | .inl ⟨15, _⟩ => .small0 | .inl ⟨16, _⟩ => .checkN1Copy | .inl ⟨17, _⟩ => .checkN1Inc
    | .inl ⟨18, _⟩ => .checkN1Eq | .inl ⟨19, _⟩ => .small1T | .inl ⟨20, _⟩ => .small1F
    | .inl ⟨21, _⟩ => .accept
    | .inl ⟨_ + 22, h⟩ => absurd h (by omega)
    | .inr (.inl e) => .small1Edge e
    | .inr (.inr (.inl c)) => .initU c
    | .inr (.inr (.inr (.inl c))) => .checkMaxCopy c
    | .inr (.inr (.inr (.inr (.inl c)))) => .checkMaxInc c
    | .inr (.inr (.inr (.inr (.inr (.inl c))))) => .checkMaxEq c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl c)))))) => .guessV c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl c))))))) => .checkV c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl l)))))))) => .fo l
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr c)))))))) => .copyV c
  let S' := S ⊕ Unit
  let g' : S' → MainL a ψ | .inl s => g s | .inr () => .reject
  refine Finite.of_surjective g' fun l => ?_
  cases l with
  | start => exact ⟨.inl (.inl ⟨0, by omega⟩), rfl⟩
  | valRowInit => exact ⟨.inl (.inl ⟨1, by omega⟩), rfl⟩
  | valRowCheck => exact ⟨.inl (.inl ⟨2, by omega⟩), rfl⟩
  | valColInit => exact ⟨.inl (.inl ⟨3, by omega⟩), rfl⟩
  | valColCheck => exact ⟨.inl (.inl ⟨4, by omega⟩), rfl⟩
  | valT1 => exact ⟨.inl (.inl ⟨5, by omega⟩), rfl⟩
  | valMove1 => exact ⟨.inl (.inl ⟨6, by omega⟩), rfl⟩
  | valT2 => exact ⟨.inl (.inl ⟨7, by omega⟩), rfl⟩
  | valMove2 => exact ⟨.inl (.inl ⟨8, by omega⟩), rfl⟩
  | valT3 => exact ⟨.inl (.inl ⟨9, by omega⟩), rfl⟩
  | valMove3 => exact ⟨.inl (.inl ⟨10, by omega⟩), rfl⟩
  | valColInc => exact ⟨.inl (.inl ⟨11, by omega⟩), rfl⟩
  | valRowInc => exact ⟨.inl (.inl ⟨12, by omega⟩), rfl⟩
  | valEof => exact ⟨.inl (.inl ⟨13, by omega⟩), rfl⟩
  | checkN0 => exact ⟨.inl (.inl ⟨14, by omega⟩), rfl⟩
  | small0 => exact ⟨.inl (.inl ⟨15, by omega⟩), rfl⟩
  | checkN1Copy => exact ⟨.inl (.inl ⟨16, by omega⟩), rfl⟩
  | checkN1Inc => exact ⟨.inl (.inl ⟨17, by omega⟩), rfl⟩
  | checkN1Eq => exact ⟨.inl (.inl ⟨18, by omega⟩), rfl⟩
  | small1T => exact ⟨.inl (.inl ⟨19, by omega⟩), rfl⟩
  | small1F => exact ⟨.inl (.inl ⟨20, by omega⟩), rfl⟩
  | accept => exact ⟨.inl (.inl ⟨21, by omega⟩), rfl⟩
  | reject => exact ⟨.inr (), rfl⟩
  | small1Edge e => exact ⟨.inl (.inr (.inl e)), rfl⟩
  | initU c => exact ⟨.inl (.inr (.inr (.inl c))), rfl⟩
  | checkMaxCopy c => exact ⟨.inl (.inr (.inr (.inr (.inl c)))), rfl⟩
  | checkMaxInc c => exact ⟨.inl (.inr (.inr (.inr (.inr (.inl c))))), rfl⟩
  | checkMaxEq c => exact ⟨.inl (.inr (.inr (.inr (.inr (.inr (.inl c)))))), rfl⟩
  | guessV c => exact ⟨.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl c))))))), rfl⟩
  | checkV c => exact ⟨.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl c)))))))), rfl⟩
  | fo l => exact ⟨.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl l))))))))), rfl⟩
  | copyV c => exact ⟨.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr c))))))))), rfl⟩

def mainProg (a : ℕ) (ha : 0 < a) (ψ : TCFO) (b0 b1F b1T : Bool) :
    RegProg (5 + 2 * a + foDepth ψ) (MainL a ψ) where
  start := .start
  inst :=
    let d := foDepth ψ
    fun
    | .start => .parseN (rN a d) .valRowInit
    | .valRowInit => .zero (rI a d) .valRowCheck
    | .valRowCheck => .lt (rI a d) (rN a d) .valColInit .valEof
    | .valColInit => .zero (rJ a d) .valColCheck
    | .valColCheck => .lt (rJ a d) (rN a d) .valT1 .valRowInc
    | .valT1 => .inBranch .reject .reject .valMove1
    | .valMove1 => .inMoveRight .valT2
    | .valT2 => .inBranch .reject .valMove2 .valMove2
    | .valMove2 => .inMoveRight .valT3
    | .valT3 => .inBranch .reject .valMove3 .reject
    | .valMove3 => .inMoveRight .valColInc
    | .valColInc => .inc (rJ a d) .valColCheck .reject
    | .valRowInc => .inc (rI a d) .valRowCheck .reject
    | .valEof => .inBranch .checkN0 .reject .reject
    | .checkN0 => .eq (rN a d) (rZero a d) .small0 .checkN1Copy
    | .small0 => if b0 then .accept else .reject
    | .checkN1Copy => .copy (rZero a d) (rTmp a d) .checkN1Inc
    | .checkN1Inc => .inc (rTmp a d) .checkN1Eq .reject
    | .checkN1Eq => .eq (rN a d) (rTmp a d) (.small1Edge .rew0) (.initU ⟨0, ha⟩)
    | .small1Edge e => edgeInst (rN a d) (rZero a d) (rZero a d) (rI a d) (rJ a d)
        .small1T .small1F .small1Edge e
    | .small1T => if b1T then .accept else .reject
    | .small1F => if b1F then .accept else .reject
    | .initU c =>
        .zero (rU a d c)
          (if h : c.val + 1 < a then .initU ⟨c.val + 1, h⟩ else .checkMaxCopy ⟨0, ha⟩)
    | .checkMaxCopy c => .copy (rU a d c) (rTmp a d) (.checkMaxInc c)
    | .checkMaxInc c => .inc (rTmp a d) (.checkMaxEq c) .reject
    | .checkMaxEq c =>
        .eq (rTmp a d) (rN a d)
          (if h : c.val + 1 < a then .checkMaxCopy ⟨c.val + 1, h⟩ else .accept)
          (.guessV ⟨0, ha⟩)
    | .guessV c => .guess (rV a d c) (.checkV c)
    | .checkV c =>
        .lt (rV a d c) (rN a d)
          (if h : c.val + 1 < a then .guessV ⟨c.val + 1, h⟩ else .fo .entry)
          .reject
    | .fo l => foInst a d ψ 0 (by omega) (.copyV ⟨0, ha⟩) .reject .fo l
    | .copyV c =>
        .copy (rV a d c) (rU a d c)
          (if h : c.val + 1 < a then .copyV ⟨c.val + 1, h⟩ else .checkMaxCopy ⟨0, ha⟩)
    | .accept => .accept
    | .reject => .reject

-- Section 6: Graph validation, `StdReach` loop equivalence, and `mem_NL_of_tcDefinable`.

private theorem encodeBoolList_of_triples :
    ∀ (k : ℕ) (ys : List Bool),
      ys.length = 3 * k →
      (∀ i < k, ys[3 * i]? = some true ∧ ys[3 * i + 2]? = some false) →
      ∃ T : List Bool, T.length = k ∧ ys = encodeBoolList T := by
  intro k
  induction k with
  | zero =>
    intro ys hlen _
    have hy : ys = [] := List.eq_nil_of_length_eq_zero hlen
    exact ⟨[], rfl, hy⟩
  | succ k ih =>
    intro ys hlen htri
    rcases ys with _ | ⟨a, ys₁⟩
    · simp at hlen
    rcases ys₁ with _ | ⟨b, ys₂⟩
    · simp at hlen; omega
    rcases ys₂ with _ | ⟨c, rest⟩
    · simp at hlen; omega
    have h0 := htri 0 (Nat.zero_lt_succ k)
    simp only [Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0
    injection h0.1 with ha; injection h0.2 with hc
    subst ha hc
    have hrest : ∀ i < k, rest[3 * i]? = some true ∧ rest[3 * i + 2]? = some false := fun i hi => by
      have hi' := htri (i + 1) (by omega)
      have e1 : 3 * (i + 1) = (3 * i) + 3 := by omega
      have e2 : 3 * (i + 1) + 2 = (3 * i + 2) + 3 := by omega
      rw [e2] at hi'; rw [e1] at hi'
      simpa [List.getElem?_cons_succ] using hi'
    obtain ⟨T, hTlen, hT⟩ := ih rest (by simp at hlen; omega) hrest
    exact ⟨b :: T, by simp [hTlen], by rw [hT]; rfl⟩

private theorem valTriples_detRun {a : ℕ} (ha : 0 < a) (ψ : TCFO) (b0 b1F b1T : Bool)
    (x : List Bool) (startOff n : ℕ) (hstart : startOff ≤ x.length)
    (pos₀ : Fin (x.length + 2)) (hp₀ : pos₀.val = startOff + 1)
    (regs : Fin (5 + 2 * a + foDepth ψ) → Fin (2 ^ x.length.size))
    (hrN : (regs (rN a (foDepth ψ))).val = n) (hrZ : (regs (rZero a (foDepth ψ))).val = 0) :
    let P := mainProg a ha ψ b0 b1F b1T
    (∃ T : List Bool, T.length = n * n ∧ x.drop startOff = encodeBoolList T) →
      ∃ pos' regs',
        DetRun P x ⟨.valRowInit, pos₀, regs⟩ ⟨.checkN0, pos', regs'⟩ ∧
        (regs' (rN a (foDepth ψ))).val = n ∧ (regs' (rZero a (foDepth ψ))).val = 0 := by
  intro P ⟨T, hTlen, hdrop⟩
  let d := foDepth ψ
  have hxlen : x.length = startOff + 3 * (n * n) := by
    have := congrArg List.length hdrop
    rw [List.length_drop, length_encodeBoolList, hTlen] at this; omega
  have hget : ∀ idx < n * n,
      x[startOff + 3 * idx]? = some true ∧
      x[startOff + 3 * idx + 1]? = some (T.getD idx false) ∧
      x[startOff + 3 * idx + 2]? = some false := fun idx hidx => by
    have hdropAt : ∀ off, x[startOff + off]? = (x.drop startOff)[off]? := fun off => by
      rw [List.getElem?_drop]
    rw [show startOff + 3 * idx + 1 = startOff + (3 * idx + 1) by omega,
      show startOff + 3 * idx + 2 = startOff + (3 * idx + 2) by omega,
      hdropAt (3 * idx), hdropAt (3 * idx + 1), hdropAt (3 * idx + 2), hdrop,
      encodeBoolList_getElem?, encodeBoolList_getElem?, encodeBoolList_getElem?]
    have hlt0 : 3 * idx < 3 * T.length := by omega
    have hlt1 : 3 * idx + 1 < 3 * T.length := by omega
    have hlt2 : 3 * idx + 2 < 3 * T.length := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp [hlt0]
    · have hm0 : (3 * idx + 1) % 3 ≠ 0 := by omega
      have hm1 : (3 * idx + 1) % 3 = 1 := by omega
      have hd3 : (3 * idx + 1) / 3 = idx := by omega
      rw [ite_eq_left hlt1, ite_eq_right hm0, ite_eq_left hm1, hd3,
        List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]; rfl
    · have hm0 : (3 * idx + 2) % 3 ≠ 0 := by omega
      have hm1 : (3 * idx + 2) % 3 ≠ 1 := by omega
      rw [ite_eq_left hlt2, ite_eq_right hm0, ite_eq_right hm1]
  have hbound : 1 ≤ n → n + 1 < 2 ^ x.length.size := fun hn => by
    have h1 : n ≤ n * n := Nat.le_mul_self n
    have h2 : n + 1 ≤ x.length := by omega
    exact lt_of_le_of_lt h2 (Nat.size_le.mp (le_refl _))
  have hcol : ∀ (rem j base : ℕ) (pos₁ : Fin (x.length + 2))
      (rg : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)),
      n - j = rem → j ≤ n → base + (n - j) ≤ n * n →
      pos₁.val = startOff + 1 + 3 * base →
      (rg (rN a d)).val = n → (rg (rJ a d)).val = j →
      ∃ pos₂ rg₂, pos₂.val = startOff + 1 + 3 * (base + (n - j)) ∧
        DetRun P x ⟨.valColCheck, pos₁, rg⟩ ⟨.valRowInc, pos₂, rg₂⟩ ∧
        ∀ r ≠ rJ a d, rg₂ r = rg r := by
    intro rem
    induction rem with
    | zero =>
      intro j base pos₁ rg hrem hj _ hp hrN' hrJ'
      have hjeq : j = n := by omega
      exact ⟨pos₁, rg, by rw [hp, hjeq]; simp,
        detRun_one (detStep_ltNo (P := P) (x := x) (c := ⟨.valColCheck, pos₁, rg⟩) rfl
          (by rw [hrJ', hrN', hjeq]; omega)), fun _ _ => rfl⟩
    | succ rem ih =>
      intro j base pos₁ rg hrem hj hblt hp hrN' hrJ'
      have hlt : j < n := by omega
      have h1 := detRun_one (detStep_ltYes (P := P) (x := x) (c := ⟨.valColCheck, pos₁, rg⟩) rfl
        (by rw [hrJ', hrN']; exact hlt))
      have hg := hget base (by omega)
      have hs1 : inputTapeAt x pos₁.val = some true := by
        rw [inputTapeAt_pos (by omega),
          show pos₁.val - 1 = startOff + 3 * base by omega]
        exact hg.1
      have h2 := detRun_one (detStep_inBranchTrue (P := P) (x := x) (c :=
        ⟨.valT1, pos₁, rg⟩) rfl hs1)
      have h3 := detRun_one (detStep_inMoveRight (P := P) (x := x) (c := ⟨.valMove1, pos₁, rg⟩) rfl)
      set p1 := moveInputPos pos₁ .pos
      have hp1 : p1.val = startOff + 3 * base + 2 := by
        rw [show p1 = moveInputPos pos₁ .pos from rfl, moveInputPos_pos_val _ (by omega), hp]; omega
      have hs2 : inputTapeAt x p1.val = some (T.getD base false) := by
        rw [inputTapeAt_pos (by omega),
          show p1.val - 1 = startOff + 3 * base + 1 by omega]
        exact hg.2.1
      have h4 : DetRun P x ⟨.valT2, p1, rg⟩ ⟨.valMove2, p1, rg⟩ := by
        cases htb : T.getD base false
        · rw [htb] at hs2; exact detRun_one (detStep_inBranchFalse (P := P) (x := x) rfl hs2)
        · rw [htb] at hs2; exact detRun_one (detStep_inBranchTrue (P := P) (x := x) rfl hs2)
      have h5 := detRun_one (detStep_inMoveRight (P := P) (x := x) (c := ⟨.valMove2, p1, rg⟩) rfl)
      set p2 := moveInputPos p1 .pos
      have hp2 : p2.val = startOff + 3 * base + 3 := by
        rw [show p2 = moveInputPos p1 .pos from rfl, moveInputPos_pos_val _ (by omega), hp1]
      have hs3 : inputTapeAt x p2.val = some false := by
        rw [inputTapeAt_pos (by omega),
          show p2.val - 1 = startOff + 3 * base + 2 by omega]
        exact hg.2.2
      have h6 := detRun_one (detStep_inBranchFalse (P := P) (x := x) (c :=
        ⟨.valT3, p2, rg⟩) rfl hs3)
      have h7 := detRun_one (detStep_inMoveRight (P := P) (x := x) (c := ⟨.valMove3, p2, rg⟩) rfl)
      set p3 := moveInputPos p2 .pos
      have hp3 : p3.val = startOff + 1 + 3 * (base + 1) := by
        rw [show p3 = moveInputPos p2 .pos from rfl, moveInputPos_pos_val _ (by omega), hp2]; omega
      have hltJ : (rg (rJ a d)).val + 1 < 2 ^ x.length.size := by
        have := hbound (by omega); rw [hrJ']; omega
      have h8 := detRun_one (detStep_incOk (P := P) (x := x) (c := ⟨.valColInc, p3, rg⟩) rfl hltJ)
      set rg' := Function.update rg (rJ a d) ⟨(rg (rJ a d)).val + 1, hltJ⟩
      obtain ⟨pos₂, rg₂, hpos₂, hrest, hpres⟩ :=
        ih (j + 1) (base + 1) p3 rg' (by omega) (by omega) (by omega) hp3
          (by simp [rg', Function.update_of_ne (by simp [rN, rJ] : rN a d ≠ rJ a d), hrN'])
          (by simp [rg', hrJ'])
      refine ⟨pos₂, rg₂, by rw [hpos₂]; congr 1; omega,
        detRun_trans h1 (detRun_trans h2 (detRun_trans h3 (detRun_trans h4
          (detRun_trans h5 (detRun_trans h6 (detRun_trans h7 (detRun_trans h8 hrest))))))),
        fun r hne => by rw [hpres r hne]; simp [rg', Function.update_of_ne hne]⟩
  have hrow : ∀ (rem i : ℕ) (pos₁ : Fin (x.length + 2))
      (rg : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)),
      n - i = rem → i ≤ n → pos₁.val = startOff + 1 + 3 * (i * n) →
      (rg (rN a d)).val = n → (rg (rI a d)).val = i →
      ∃ pos₂ rg₂, pos₂.val = startOff + 1 + 3 * (n * n) ∧
        DetRun P x ⟨.valRowCheck, pos₁, rg⟩ ⟨.valEof, pos₂, rg₂⟩ ∧
        ∀ r, r ≠ rI a d → r ≠ rJ a d → rg₂ r = rg r := by
    intro rem
    induction rem with
    | zero =>
      intro i pos₁ rg hrem hi hp hrN' hrI'
      have hieq : i = n := by omega
      exact ⟨pos₁, rg, by rw [hp, hieq],
        detRun_one (detStep_ltNo (P := P) (x := x) (c := ⟨.valRowCheck, pos₁, rg⟩) rfl
          (by rw [hrI', hrN', hieq]; omega)), fun _ _ _ => rfl⟩
    | succ rem ih =>
      intro i pos₁ rg hrem hi hp hrN' hrI'
      have hilt : i < n := by omega
      have h1 := detRun_one (detStep_ltYes (P := P) (x := x) (c := ⟨.valRowCheck, pos₁, rg⟩) rfl
        (by rw [hrI', hrN']; exact hilt))
      have h2 := detRun_one (detStep_zero (P := P) (x := x) (c := ⟨.valColInit, pos₁, rg⟩) rfl)
      set rg1 := Function.update rg (rJ a d) ⟨0, Nat.pow_pos (by omega)⟩
      have hblt : i * n + (n - 0) ≤ n * n := by
        calc i * n + (n - 0) = (i + 1) * n := by rw [Nat.sub_zero, Nat.add_one_mul]
          _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
      obtain ⟨pos₂, rg₂, hpos₂, hcolRun, hpresC⟩ :=
        hcol n 0 (i * n) pos₁ rg1 (by omega) (Nat.zero_le _) hblt hp
          (by simp [rg1, Function.update_of_ne (by simp [rN, rJ] : rN a d ≠ rJ a d), hrN'])
          (by simp [rg1])
      have hltI : (rg₂ (rI a d)).val + 1 < 2 ^ x.length.size := by
        have := hbound (by omega)
        rw [hpresC (rI a d) (by simp [rI, rJ])]
        simp [rg1, Function.update_of_ne (by simp [rI, rJ] : rI a d ≠ rJ a d), hrI']; omega
      have h3 := detRun_one (detStep_incOk (P := P) (x := x) (c :=
        ⟨.valRowInc, pos₂, rg₂⟩) rfl hltI)
      set rg₃ := Function.update rg₂ (rI a d) ⟨(rg₂ (rI a d)).val + 1, hltI⟩
      obtain ⟨pos₃, rg₄, hpos₃, hrest, hpresR⟩ :=
        ih (i + 1) pos₂ rg₃ (by omega) (by omega)
          (by rw [hpos₂, Nat.sub_zero, ← Nat.add_one_mul])
          (by simp [rg₃, Function.update_of_ne (by simp [rN, rI] : rN a d ≠ rI a d),
            hpresC (rN a d) (by simp [rN, rJ]), rg1,
            Function.update_of_ne (by simp [rN, rJ] : rN a d ≠ rJ a d), hrN'])
          (by simp [rg₃, hpresC (rI a d) (by simp [rI, rJ]), rg1,
            Function.update_of_ne (by simp [rI, rJ] : rI a d ≠ rJ a d), hrI'])
      refine ⟨pos₃, rg₄, hpos₃,
        detRun_trans h1 (detRun_trans h2 (detRun_trans hcolRun (detRun_trans h3 hrest))),
        fun r h1' h2' => by
          rw [hpresR r h1' h2']
          simp [rg₃, Function.update_of_ne h1', hpresC r h2', rg1, Function.update_of_ne h2']⟩
  have hinit := detRun_one (detStep_zero (P := P) (x := x) (c := ⟨.valRowInit, pos₀, regs⟩) rfl)
  set rg0 := Function.update regs (rI a d) ⟨0, Nat.pow_pos (by omega)⟩
  obtain ⟨posEnd, rgEnd, hposEnd, hrowRun, hpres⟩ :=
    hrow n 0 pos₀ rg0 (by omega) (Nat.zero_le _) (by simpa using hp₀)
      (by
        have hne : rN a d ≠ rI a d := by simp [rN, rI, Fin.ext_iff]
        dsimp only [rg0]; rw [Function.update_of_ne hne]; exact hrN)
      (by simp [rg0])
  have heof : inputTapeAt x posEnd.val = none := by
    rw [inputTapeAt_pos (by omega), List.getElem?_eq_none (by omega)]
  have hfin := detRun_one (detStep_inBranchNone (P := P) (x := x)
    (c := ⟨.valEof, posEnd, rgEnd⟩) rfl heof)
  refine ⟨posEnd, rgEnd, detRun_trans hinit (detRun_trans hrowRun hfin), ?_, ?_⟩
  · change (rgEnd (rN a d)).val = n
    rw [hpres (rN a d) (by simp [rN, rI, Fin.ext_iff]) (by simp [rN, rJ, Fin.ext_iff])]
    have hne : rN a d ≠ rI a d := by simp [rN, rI, Fin.ext_iff]
    dsimp only [rg0]; rw [Function.update_of_ne hne]; exact hrN
  · change (rgEnd (rZero a d)).val = 0
    rw [hpres (rZero a d) (by simp [rZero, rI, Fin.ext_iff]) (by simp [rZero, rJ, Fin.ext_iff])]
    have hne : rZero a d ≠ rI a d := by simp [rZero, rI, Fin.ext_iff]
    dsimp only [rg0]; rw [Function.update_of_ne hne]; exact hrZ

private theorem valTriples_sound {a : ℕ} (ha : 0 < a) (ψ : TCFO) (b0 b1F b1T : Bool)
    (x : List Bool) (startOff n : ℕ) (hstart : startOff ≤ x.length)
    (pos₀ : Fin (x.length + 2)) (hp₀ : pos₀.val = startOff + 1)
    (regs : Fin (5 + 2 * a + foDepth ψ) → Fin (2 ^ x.length.size))
    (hrN : (regs (rN a (foDepth ψ))).val = n)
    (hacc : AcceptsFrom (mainProg a ha ψ b0 b1F b1T) x ⟨.valRowInit, pos₀, regs⟩) :
    ∃ T : List Bool, T.length = n * n ∧ x.drop startOff = encodeBoolList T := by
  let P := mainProg a ha ψ b0 b1F b1T
  let d := foDepth ψ
  -- Walk the deterministic validation loop extracting triple invariants at every `(i, j)`.
  have hcolS : ∀ (rem j base : ℕ) (pos₁ : Fin (x.length + 2))
      (rg : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)),
      n - j = rem → j ≤ n → pos₁.val = startOff + 1 + 3 * base →
      (rg (rN a d)).val = n → (rg (rJ a d)).val = j →
      AcceptsFrom P x ⟨.valColCheck, pos₁, rg⟩ →
      ∃ pos₂ rg₂, pos₂.val = startOff + 1 + 3 * (base + (n - j)) ∧
        startOff + 3 * (base + (n - j)) ≤ x.length ∧
        (∀ t < n - j, x[startOff + 3 * (base + t)]? = some true ∧
          x[startOff + 3 * (base + t) + 2]? = some false) ∧
        AcceptsFrom P x ⟨.valRowInc, pos₂, rg₂⟩ ∧ ∀ r ≠ rJ a d, rg₂ r = rg r := by
    intro rem
    induction rem with
    | zero =>
      intro j base pos₁ rg hrem hj hp hrN' hrJ' hac
      have hjeq : j = n := by omega
      have h1 := detRun_one (detStep_ltNo (P := P) (x := x) (c := ⟨.valColCheck, pos₁, rg⟩) rfl
        (by rw [hrJ', hrN', hjeq]; omega))
      exact ⟨pos₁, rg, by rw [hp, hjeq]; simp, by have := pos₁.isLt; omega,
        fun t ht => by omega, (detRun_acceptsFrom_iff h1).mp hac, fun _ _ => rfl⟩
    | succ rem ih =>
      intro j base pos₁ rg hrem hj hp hrN' hrJ' hac
      have hlt : j < n := by omega
      have h1 := detRun_one (detStep_ltYes (P := P) (x := x) (c := ⟨.valColCheck, pos₁, rg⟩) rfl
        (by rw [hrJ', hrN']; exact hlt))
      have hac1 : AcceptsFrom P x ⟨.valT1, pos₁, rg⟩ := (detRun_acceptsFrom_iff h1).mp hac
      have hs1 : inputTapeAt x pos₁.val = some true := by
        cases h : inputTapeAt x pos₁.val with
        | none =>
          have hd := detRun_one (detStep_inBranchNone (P := P) (x := x)
            (c := ⟨.valT1, pos₁, rg⟩) rfl h)
          exact absurd ((detRun_acceptsFrom_iff hd).mp hac1) (not_acceptsFrom_of_reject rfl)
        | some b =>
          cases b with
          | false =>
            have hd := detRun_one (detStep_inBranchFalse (P := P) (x := x)
              (c := ⟨.valT1, pos₁, rg⟩) rfl h)
            exact absurd ((detRun_acceptsFrom_iff hd).mp hac1) (not_acceptsFrom_of_reject rfl)
          | true => rfl
      have hx0 : x[startOff + 3 * base]? = some true := by
        rw [inputTapeAt_pos (by omega),
          show pos₁.val - 1 = startOff + 3 * base by omega] at hs1
        exact hs1
      have hlt0 : startOff + 3 * base < x.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hx0; cases hx0
      have h2 := detRun_trans
        (detRun_one (detStep_inBranchTrue (P := P) (x := x) (c := ⟨.valT1, pos₁, rg⟩) rfl hs1))
        (detRun_one (detStep_inMoveRight (P := P) (x := x) (c := ⟨.valMove1, pos₁, rg⟩) rfl))
      set p1 := moveInputPos pos₁ .pos
      have hp1 : p1.val = startOff + 3 * base + 2 := by
        rw [show p1 = moveInputPos pos₁ .pos from rfl, moveInputPos_pos_val _ (by omega), hp]; omega
      have hac2 : AcceptsFrom P x ⟨.valT2, p1, rg⟩ := (detRun_acceptsFrom_iff h2).mp hac1
      have hs2 : ∃ b, inputTapeAt x p1.val = some b := by
        cases h : inputTapeAt x p1.val with
        | none =>
          have hd := detRun_one (detStep_inBranchNone (P := P) (x := x)
            (c := ⟨.valT2, p1, rg⟩) rfl h)
          exact absurd ((detRun_acceptsFrom_iff hd).mp hac2) (not_acceptsFrom_of_reject rfl)
        | some b => exact ⟨b, rfl⟩
      obtain ⟨b2, hs2⟩ := hs2
      have hlt1 : startOff + 3 * base + 1 < x.length := by
        rw [inputTapeAt_pos (by omega),
          show p1.val - 1 = startOff + 3 * base + 1 by omega] at hs2
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hs2; cases hs2
      have h3 : DetRun P x ⟨.valT2, p1, rg⟩ ⟨.valT3, moveInputPos p1 .pos, rg⟩ := by
        cases b2 with
        | false =>
          exact detRun_trans
            (detRun_one (detStep_inBranchFalse (P := P) (x := x) (c := ⟨.valT2, p1, rg⟩) rfl hs2))
            (detRun_one (detStep_inMoveRight (P := P) (x := x) (c := ⟨.valMove2, p1, rg⟩) rfl))
        | true =>
          exact detRun_trans
            (detRun_one (detStep_inBranchTrue (P := P) (x := x) (c := ⟨.valT2, p1, rg⟩) rfl hs2))
            (detRun_one (detStep_inMoveRight (P := P) (x := x) (c := ⟨.valMove2, p1, rg⟩) rfl))
      set p2 := moveInputPos p1 .pos
      have hp2 : p2.val = startOff + 3 * base + 3 := by
        rw [show p2 = moveInputPos p1 .pos from rfl, moveInputPos_pos_val _ (by omega), hp1]
      have hac3 : AcceptsFrom P x ⟨.valT3, p2, rg⟩ := (detRun_acceptsFrom_iff h3).mp hac2
      have hs3 : inputTapeAt x p2.val = some false := by
        cases h : inputTapeAt x p2.val with
        | none =>
          have hd := detRun_one (detStep_inBranchNone (P := P) (x := x)
            (c := ⟨.valT3, p2, rg⟩) rfl h)
          exact absurd ((detRun_acceptsFrom_iff hd).mp hac3) (not_acceptsFrom_of_reject rfl)
        | some b =>
          cases b with
          | false => rfl
          | true =>
            have hd := detRun_one (detStep_inBranchTrue (P := P) (x := x)
              (c := ⟨.valT3, p2, rg⟩) rfl h)
            exact absurd ((detRun_acceptsFrom_iff hd).mp hac3) (not_acceptsFrom_of_reject rfl)
      have hx2 : x[startOff + 3 * base + 2]? = some false := by
        rw [inputTapeAt_pos (by omega),
          show p2.val - 1 = startOff + 3 * base + 2 by omega] at hs3
        exact hs3
      have hlt2 : startOff + 3 * base + 2 < x.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hx2; cases hx2
      have h4 := detRun_trans
        (detRun_one (detStep_inBranchFalse (P := P) (x := x) (c := ⟨.valT3, p2, rg⟩) rfl hs3))
        (detRun_one (detStep_inMoveRight (P := P) (x := x) (c := ⟨.valMove3, p2, rg⟩) rfl))
      set p3 := moveInputPos p2 .pos
      have hp3 : p3.val = startOff + 1 + 3 * (base + 1) := by
        rw [show p3 = moveInputPos p2 .pos from rfl, moveInputPos_pos_val _ (by omega), hp2]; omega
      have hac4 : AcceptsFrom P x ⟨.valColInc, p3, rg⟩ := (detRun_acceptsFrom_iff h4).mp hac3
      have hltJ : (rg (rJ a d)).val + 1 < 2 ^ x.length.size := by
        have := (rg (rN a d)).isLt; rw [hrN'] at this; rw [hrJ']; omega
      have h5 := detRun_one (detStep_incOk (P := P) (x := x) (c := ⟨.valColInc, p3, rg⟩) rfl hltJ)
      set rg' := Function.update rg (rJ a d) ⟨(rg (rJ a d)).val + 1, hltJ⟩
      obtain ⟨pos₂, rg₂, hpos₂, hlen₂, htri₂, hacEnd, hpres⟩ :=
        ih (j + 1) (base + 1) p3 rg' (by omega) (by omega) hp3
          (by simp [rg', Function.update_of_ne (by simp [rN, rJ] : rN a d ≠ rJ a d), hrN'])
          (by simp [rg', hrJ']) ((detRun_acceptsFrom_iff h5).mp hac4)
      refine ⟨pos₂, rg₂, by rw [hpos₂]; congr 1; omega, by omega, fun t ht => ?_, hacEnd,
        fun r hne => by rw [hpres r hne]; simp [rg', Function.update_of_ne hne]⟩
      cases t with
      | zero => simpa using ⟨hx0, hx2⟩
      | succ t =>
        have := htri₂ t (by omega)
        rwa [show base + 1 + t = base + (t + 1) by omega] at this
  have hrowS : ∀ (rem i : ℕ) (pos₁ : Fin (x.length + 2))
      (rg : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)),
      n - i = rem → i ≤ n → pos₁.val = startOff + 1 + 3 * (i * n) →
      (rg (rN a d)).val = n → (rg (rI a d)).val = i →
      AcceptsFrom P x ⟨.valRowCheck, pos₁, rg⟩ →
      ∃ pos₂ rg₂, pos₂.val = startOff + 1 + 3 * (n * n) ∧
        startOff + 3 * (n * n) ≤ x.length ∧
        (∀ idx, i * n ≤ idx → idx < n * n →
          x[startOff + 3 * idx]? = some true ∧ x[startOff + 3 * idx + 2]? = some false) ∧
        AcceptsFrom P x ⟨.valEof, pos₂, rg₂⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro i pos₁ rg hrem hi hp hrN' hrI' hac
      have hieq : i = n := by omega
      have h1 := detRun_one (detStep_ltNo (P := P) (x := x) (c := ⟨.valRowCheck, pos₁, rg⟩) rfl
        (by rw [hrI', hrN', hieq]; omega))
      exact ⟨pos₁, rg, by rw [hp, hieq], by subst hieq; have := pos₁.isLt; omega,
        fun _ h1' h2' => by subst hieq; omega, (detRun_acceptsFrom_iff h1).mp hac⟩
    | succ rem ih =>
      intro i pos₁ rg hrem hi hp hrN' hrI' hac
      have hilt : i < n := by omega
      have h1 := detRun_trans
        (detRun_one (detStep_ltYes (P := P) (x := x) (c := ⟨.valRowCheck, pos₁, rg⟩) rfl
          (by rw [hrI', hrN']; exact hilt)))
        (detRun_one (detStep_zero (P := P) (x := x) (c := ⟨.valColInit, pos₁, rg⟩) rfl))
      set rg1 := Function.update rg (rJ a d) ⟨0, Nat.pow_pos (by omega)⟩
      obtain ⟨pos₂, rg₂, hpos₂, _, htriC, hac2, hpresC⟩ :=
        hcolS n 0 (i * n) pos₁ rg1 (by omega) (Nat.zero_le _) hp
          (by simp [rg1, Function.update_of_ne (by simp [rN, rJ] : rN a d ≠ rJ a d), hrN'])
          (by simp [rg1]) ((detRun_acceptsFrom_iff h1).mp hac)
      have hltI : (rg₂ (rI a d)).val + 1 < 2 ^ x.length.size := by
        have := (rg (rN a d)).isLt; rw [hrN'] at this
        rw [hpresC (rI a d) (by simp [rI, rJ])]
        simp [rg1, Function.update_of_ne (by simp [rI, rJ] : rI a d ≠ rJ a d), hrI']; omega
      have h2 := detRun_one (detStep_incOk (P := P) (x := x) (c :=
        ⟨.valRowInc, pos₂, rg₂⟩) rfl hltI)
      set rg₃ := Function.update rg₂ (rI a d) ⟨(rg₂ (rI a d)).val + 1, hltI⟩
      obtain ⟨pos₃, rg₄, hpos₃, hlen₃, htriR, hacEnd⟩ :=
        ih (i + 1) pos₂ rg₃ (by omega) (by omega)
          (by rw [hpos₂, Nat.sub_zero, ← Nat.add_one_mul])
          (by simp [rg₃, Function.update_of_ne (by simp [rN, rI] : rN a d ≠ rI a d),
            hpresC (rN a d) (by simp [rN, rJ]), rg1,
            Function.update_of_ne (by simp [rN, rJ] : rN a d ≠ rJ a d), hrN'])
          (by simp [rg₃, hpresC (rI a d) (by simp [rI, rJ]), rg1,
            Function.update_of_ne (by simp [rI, rJ] : rI a d ≠ rJ a d), hrI'])
          ((detRun_acceptsFrom_iff h2).mp hac2)
      refine ⟨pos₃, rg₄, hpos₃, hlen₃, fun idx hlo hhi => ?_, hacEnd⟩
      by_cases hin : idx < (i + 1) * n
      · have := htriC (idx - i * n) (by rw [Nat.add_one_mul] at hin; omega)
        rwa [Nat.add_sub_of_le hlo] at this
      · exact htriR idx (by omega) hhi
  have hinit := detRun_one (detStep_zero (P := P) (x := x) (c := ⟨.valRowInit, pos₀, regs⟩) rfl)
  set rg0 := Function.update regs (rI a d) ⟨0, Nat.pow_pos (by omega)⟩
  obtain ⟨posEnd, rgEnd, hposEnd, hlen, htri, hacEof⟩ :=
    hrowS n 0 pos₀ rg0 (by omega) (Nat.zero_le _) (by simpa using hp₀)
      (by
        have hne : rN a d ≠ rI a d := by simp [rN, rI, Fin.ext_iff]
        dsimp only [rg0]; rw [Function.update_of_ne hne]; exact hrN)
      (by simp [rg0]) ((detRun_acceptsFrom_iff hinit).mp hacc)
  have heof : inputTapeAt x posEnd.val = none := by
    cases h : inputTapeAt x posEnd.val with
    | none => rfl
    | some b =>
      cases b with
      | false =>
        have hd := detRun_one (detStep_inBranchFalse (P := P) (x := x)
          (c := ⟨.valEof, posEnd, rgEnd⟩) rfl h)
        exact absurd ((detRun_acceptsFrom_iff hd).mp hacEof) (not_acceptsFrom_of_reject rfl)
      | true =>
        have hd := detRun_one (detStep_inBranchTrue (P := P) (x := x)
          (c := ⟨.valEof, posEnd, rgEnd⟩) rfl h)
        exact absurd ((detRun_acceptsFrom_iff hd).mp hacEof) (not_acceptsFrom_of_reject rfl)
  have hxlenEq : x.length = startOff + 3 * (n * n) := by
    rw [inputTapeAt_pos (by omega), List.getElem?_eq_none_iff] at heof
    omega
  apply encodeBoolList_of_triples (n * n) (x.drop startOff) (by rw [List.length_drop]; omega)
  intro idx hidx
  have := htri idx (by simp) hidx
  simpa [List.getElem?_drop, ← Nat.add_assoc] using this

-- Main `StdReach` loop equivalence on valid graphs with `2 ≤ n`.
private theorem tcLoop_acceptsFrom_iff {a : ℕ} (ha : 0 < a) (ψ : TCFO) (hfo : IsFO ψ)
    (b0 b1F b1T : Bool) {n : ℕ} (h2 : 2 ≤ n) {b T : List Bool} (hT : T.length = n * n)
    (s : Fin a → Fin n)
    (pos : Fin ((delimit b ++ encodeBoolList T).length + 2))
    (regs : Fin (5 + 2 * a + foDepth ψ) → Fin (2 ^ (delimit b ++ encodeBoolList T).length.size))
    (hrN : (regs (rN a (foDepth ψ))).val = n) (hrZ : (regs (rZero a (foDepth ψ))).val = 0)
    (hrU : ∀ c : Fin a, (regs (rU a (foDepth ψ) c)).val = (s c).val) :
    let P := mainProg a ha ψ b0 b1F b1T
    let x := delimit b ++ encodeBoolList T
    AcceptsFrom P x ⟨.checkMaxCopy ⟨0, ha⟩, pos, regs⟩ ↔
      Relation.ReflTransGen
        (fun u v : Fin a → Fin n =>
          tcEval (n, T) (tcBodyEnv u v (fun _ => ⟨0, by omega⟩)) (tcBase (n, T)) ψ)
        s (maxTuple n a (by omega)) := by
  intro P x
  let d := foDepth ψ
  have hbound : n + 1 < 2 ^ x.length.size := (graph_size_bound (b := b) hT).2 (by omega)
  -- Helper 1: `checkMaxCopy` from `0` reaches `.accept` iff `s = maxTuple`, else `.guessV 0`.
  have hcheckMax : ∀ (u : Fin a → Fin n) (pos₁ : Fin (x.length + 2))
      (rg : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)),
      (rg (rN a d)).val = n → (rg (rZero a d)).val = 0 →
      (∀ c : Fin a, (rg (rU a d c)).val = (u c).val) →
      ∃ rg', DetRun P x ⟨.checkMaxCopy ⟨0, ha⟩, pos₁, rg⟩
          ⟨if u = maxTuple n a (by omega) then .accept else .guessV ⟨0, ha⟩, pos₁, rg'⟩ ∧
        ∀ r ≠ rTmp a d, rg' r = rg r := by
    intro u pos₁ rg hrN' _ hrU'
    have hloop : ∀ (rem i : ℕ) (hi : i < a)
        (rg₁ : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)),
        a - i = rem → (∀ r ≠ rTmp a d, rg₁ r = rg r) →
        (∀ j : Fin a, j.val < i → (u j).val + 1 = n) →
        ∃ rg', DetRun P x ⟨.checkMaxCopy ⟨i, hi⟩, pos₁, rg₁⟩
            ⟨if u = maxTuple n a (by omega) then .accept else .guessV ⟨0, ha⟩, pos₁, rg'⟩ ∧
          ∀ r ≠ rTmp a d, rg' r = rg r := by
      intro rem
      induction rem with
      | zero => intro i hi _ hrem; omega
      | succ rem ih =>
        intro i hi rg₁ hrem hpr hpre
        have h1 := detRun_one (detStep_copy (P := P) (x := x)
          (c := ⟨.checkMaxCopy ⟨i, hi⟩, pos₁, rg₁⟩) rfl)
        set rg2 := Function.update rg₁ (rTmp a d) (rg₁ (rU a d ⟨i, hi⟩))
        have hltTmp : (rg2 (rTmp a d)).val + 1 < 2 ^ x.length.size := by
          have hneU : rU a d ⟨i, hi⟩ ≠ rTmp a d := by simp [rU, rTmp, Fin.ext_iff]; omega
          simp only [rg2, Function.update_self, hpr (rU a d ⟨i, hi⟩) hneU, hrU']
          have := (u ⟨i, hi⟩).isLt; have := hbound; dsimp only [x] at *; omega
        have h2 := detRun_one (detStep_incOk (P := P) (x := x)
          (c := ⟨.checkMaxInc ⟨i, hi⟩, pos₁, rg2⟩) rfl hltTmp)
        set rg3 := Function.update rg2 (rTmp a d) ⟨(rg2 (rTmp a d)).val + 1, hltTmp⟩
        have htmpVal : (rg3 (rTmp a d)).val = (u ⟨i, hi⟩).val + 1 := by
          have hneU : rU a d ⟨i, hi⟩ ≠ rTmp a d := by simp [rU, rTmp, Fin.ext_iff]; omega
          simp [rg3, rg2, hpr (rU a d ⟨i, hi⟩) hneU, hrU']
        have hnVal : (rg3 (rN a d)).val = n := by
          have hne : rN a d ≠ rTmp a d := by simp [rN, rTmp]
          simp [rg3, rg2, Function.update_of_ne hne, hpr _ hne, hrN']
        have hpr3 : ∀ r ≠ rTmp a d, rg3 r = rg r := fun r hne => by
          simp [rg3, rg2, Function.update_of_ne hne, hpr r hne]
        by_cases heq : (u ⟨i, hi⟩).val + 1 = n
        · have h3 := detRun_one (detStep_eqYes (P := P) (x := x)
            (c := ⟨.checkMaxEq ⟨i, hi⟩, pos₁, rg3⟩) rfl (Fin.ext (by rw [htmpVal, hnVal, heq])))
          by_cases hnext : i + 1 < a
          · simp only [hnext, ↓reduceDIte] at h3
            obtain ⟨rg', hrest, hpr'⟩ := ih (i + 1) hnext rg3 (by omega) hpr3 fun j hj => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjeq
              · exact hpre j hlt
              · have : j = ⟨i, hi⟩ := Fin.ext hjeq; subst this; exact heq
            exact ⟨rg', detRun_trans (detRun_trans (detRun_trans h1 h2) h3) hrest, hpr'⟩
          · simp only [hnext, ↓reduceDIte] at h3
            have humax : u = maxTuple n a (by omega) := funext fun j => by
              apply Fin.ext; simp only [maxTuple]
              rcases Nat.lt_or_eq_of_le (show j.val ≤ i by have := j.isLt; omega) with hlt | hjeq
              · have := hpre j hlt; omega
              · have : j = ⟨i, hi⟩ := Fin.ext hjeq; subst this; omega
            refine ⟨rg3, ?_, hpr3⟩
            rw [ite_eq_left humax]
            exact detRun_trans (detRun_trans h1 h2) h3
        · have h3 := detRun_one (detStep_eqNo (P := P) (x := x)
            (c := ⟨.checkMaxEq ⟨i, hi⟩, pos₁, rg3⟩) rfl
            (fun h => heq (by have := congrArg Fin.val h; rw [htmpVal, hnVal] at this; exact this)))
          have hne : u ≠ maxTuple n a (by omega) := fun h => by
            have := congrArg (fun f => (f ⟨i, hi⟩).val) h
            simp only [maxTuple] at this; omega
          refine ⟨rg3, ?_, hpr3⟩
          rw [ite_eq_right hne]
          exact detRun_trans (detRun_trans h1 h2) h3
    exact hloop a 0 ha rg (by omega) (fun _ _ => rfl) (fun j hj => absurd hj (Nat.not_lt_zero _))
  -- Helper 2: `copyV 0` copies `rV` into `rU` and jumps to `checkMaxCopy 0`.
  have hcopyV : ∀ (t : Fin a → Fin n) (pos₁ : Fin (x.length + 2))
      (rg : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)),
      (∀ c : Fin a, (rg (rV a d c)).val = (t c).val) →
      ∃ rg', DetRun P x ⟨.copyV ⟨0, ha⟩, pos₁, rg⟩ ⟨.checkMaxCopy ⟨0, ha⟩, pos₁, rg'⟩ ∧
        (∀ c : Fin a, (rg' (rU a d c)).val = (t c).val) ∧
        (∀ r, (∀ c : Fin a, r ≠ rU a d c) → rg' r = rg r) := by
    intro t pos₁ rg hrV
    have hloop : ∀ (rem i : ℕ) (hi : i < a)
        (rg₁ : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)),
        a - i = rem →
        (∀ c : Fin a, c.val < i → (rg₁ (rU a d c)).val = (t c).val) →
        (∀ r, (∀ c : Fin a, r ≠ rU a d c) → rg₁ r = rg r) →
        ∃ rg', DetRun P x ⟨.copyV ⟨i, hi⟩, pos₁, rg₁⟩ ⟨.checkMaxCopy ⟨0, ha⟩, pos₁, rg'⟩ ∧
          (∀ c : Fin a, (rg' (rU a d c)).val = (t c).val) ∧
          (∀ r, (∀ c : Fin a, r ≠ rU a d c) → rg' r = rg r) := by
      intro rem
      induction rem with
      | zero => intro i hi _ hrem; omega
      | succ rem ih =>
        intro i hi rg₁ hrem hdone hoth
        have h1 := detRun_one (detStep_copy (P := P) (x := x)
          (c := ⟨.copyV ⟨i, hi⟩, pos₁, rg₁⟩) rfl)
        set rg2 := Function.update rg₁ (rU a d ⟨i, hi⟩) (rg₁ (rV a d ⟨i, hi⟩))
        have hdone2 : ∀ c : Fin a, c.val < i + 1 → (rg2 (rU a d c)).val = (t c).val :=
          fun c hc => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | hceq
          · have hne : rU a d c ≠ rU a d ⟨i, hi⟩ := fun h => by
              have := congrArg Fin.val h; simp [rU] at this; omega
            rw [show rg2 (rU a d c) = rg₁ (rU a d c) from Function.update_of_ne hne _ _]
            exact hdone c hlt
          · have : c = ⟨i, hi⟩ := Fin.ext hceq; subst this
            simp only [rg2, Function.update_self]
            rw [hoth (rV a d ⟨i, hi⟩) (fun c' h => by
              have := congrArg Fin.val h; simp [rV, rU] at this; omega)]
            exact hrV ⟨i, hi⟩
        have hoth2 : ∀ r, (∀ c : Fin a, r ≠ rU a d c) → rg2 r = rg r := fun r h => by
          rw [show rg2 r = rg₁ r from Function.update_of_ne (h ⟨i, hi⟩) _ _]; exact hoth r h
        by_cases hnext : i + 1 < a
        · simp only [hnext, ↓reduceDIte] at h1
          obtain ⟨rg', hrest, hU', hO'⟩ := ih (i + 1) hnext rg2 (by omega) hdone2 hoth2
          exact ⟨rg', detRun_trans h1 hrest, hU', hO'⟩
        · simp only [hnext, ↓reduceDIte] at h1
          exact ⟨rg2, h1, fun c => hdone2 c (by have := c.isLt; omega), hoth2⟩
    exact hloop a 0 ha rg (by omega) (fun c hc => absurd hc (Nat.not_lt_zero _)) (fun _ _ => rfl)
  -- Helper 3: `guessV 0` accepts iff `∃ t : Fin a → Fin n, AcceptsFrom (.fo .entry, rV := t)`.
  have hguessIff : ∀ (pos₁ : Fin (x.length + 2))
      (rg : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)),
      (rg (rN a d)).val = n →
      (AcceptsFrom P x ⟨.guessV ⟨0, ha⟩, pos₁, rg⟩ ↔
        ∃ (t : Fin a → Fin n) (rg' : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)),
          (∀ c : Fin a, (rg' (rV a d c)).val = (t c).val) ∧
          (∀ r, (∀ c : Fin a, r ≠ rV a d c) → rg' r = rg r) ∧
          AcceptsFrom P x ⟨.fo .entry, pos₁, rg'⟩) := by
    intro pos₁ rg hrN'
    have hloop : ∀ (rem i : ℕ) (hi : i < a)
        (rg₁ : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)),
        a - i = rem → (rg₁ (rN a d)).val = n →
        (AcceptsFrom P x ⟨.guessV ⟨i, hi⟩, pos₁, rg₁⟩ ↔
          ∃ (rg' : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)),
            (∀ c : Fin a, i ≤ c.val → (rg' (rV a d c)).val < n) ∧
            (∀ r, (∀ c : Fin a, i ≤ c.val → r ≠ rV a d c) → rg' r = rg₁ r) ∧
            AcceptsFrom P x ⟨.fo .entry, pos₁, rg'⟩) := by
      intro rem
      induction rem with
      | zero => intro i hi _ hrem; omega
      | succ rem ih =>
        intro i hi rg₁ hrem hrN1
        constructor
        · rintro ⟨cf, hrt, hacc⟩
          cases hrt using Relation.ReflTransGen.head_induction_on with
          | refl => simp [P, mainProg] at hacc
          | head hst hrest =>
            obtain ⟨v, hcmid⟩ := regStep_guess_inv (P := P) (x := x) rfl hst
            subst hcmid
            set rg2 := Function.update rg₁ (rV a d ⟨i, hi⟩) v
            have hrN2 : (rg2 (rN a d)).val = n := by
              simp [rg2, Function.update_of_ne (by simp [rN, rV] : rN a d ≠ rV a d ⟨i, hi⟩), hrN1]
            by_cases hvn : v.val < n
            · have hc := detRun_one (detStep_ltYes (P := P) (x := x)
                (c := ⟨.checkV ⟨i, hi⟩, pos₁, rg2⟩) rfl
                (by change (rg2 (rV a d ⟨i, hi⟩)).val < (rg2 (rN a d)).val
                    simp only [rg2, Function.update_self, hrN2]; exact hvn))
              have hac2 : AcceptsFrom P x ⟨if h : i + 1 < a then .guessV ⟨i + 1, h⟩ else .fo .entry,
                  pos₁, rg2⟩ := (detRun_acceptsFrom_iff hc).mp ⟨cf, hrest, hacc⟩
              by_cases hnext : i + 1 < a
              · simp only [hnext, ↓reduceDIte] at hac2
                obtain ⟨rg', hlt', hpr', hacF⟩ := (ih (i + 1) hnext rg2 (by omega) hrN2).mp hac2
                refine ⟨rg', fun c hc => ?_, fun r h => ?_, hacF⟩
                · rcases Nat.eq_or_lt_of_le hc with heq | hgt
                  · have hcEq : c = ⟨i, hi⟩ := Fin.ext heq.symm; subst hcEq
                    rw [hpr' (rV a d ⟨i, hi⟩) (fun c' hc' h' => by
                      have := congrArg Fin.val h'; simp [rV] at this; omega)]
                    simp [rg2, hvn]
                  · exact hlt' c hgt
                · rw [hpr' r (fun c hc => h c (by omega))]
                  exact Function.update_of_ne (h ⟨i, hi⟩ (le_refl i)) _ _
              · simp only [hnext, ↓reduceDIte] at hac2
                refine ⟨rg2, fun c hc => ?_, fun r h => ?_, hac2⟩
                · have hclt := c.isLt
                  have hcEq : c = ⟨i, hi⟩ := Fin.ext (by change c.val = i; omega); subst hcEq
                  simp [rg2, hvn]
                · exact Function.update_of_ne (h ⟨i, hi⟩ (le_refl i)) _ _
            · have hc := detRun_one (detStep_ltNo (P := P) (x := x)
                (c := ⟨.checkV ⟨i, hi⟩, pos₁, rg2⟩) rfl
                (by change ¬ (rg2 (rV a d ⟨i, hi⟩)).val < (rg2 (rN a d)).val
                    simp only [rg2, Function.update_self, hrN2]; exact hvn))
              exact absurd ((detRun_acceptsFrom_iff hc).mp ⟨cf, hrest, hacc⟩)
                (not_acceptsFrom_of_reject rfl)
        · rintro ⟨rg', hlt', hpr', hacF⟩
          set v := rg' (rV a d ⟨i, hi⟩)
          have hvn : v.val < n := hlt' ⟨i, hi⟩ (le_refl i)
          set rg2 := Function.update rg₁ (rV a d ⟨i, hi⟩) v
          have hrN2 : (rg2 (rN a d)).val = n := by
            simp [rg2, Function.update_of_ne (by simp [rN, rV] : rN a d ≠ rV a d ⟨i, hi⟩), hrN1]
          have hstepG : RegStep P x ⟨.guessV ⟨i, hi⟩, pos₁, rg₁⟩ ⟨.checkV ⟨i, hi⟩, pos₁, rg2⟩ :=
            RegStep.guess rfl v
          have hstepC := detRun_one (detStep_ltYes (P := P) (x := x)
            (c := ⟨.checkV ⟨i, hi⟩, pos₁, rg2⟩) rfl
            (by change (rg2 (rV a d ⟨i, hi⟩)).val < (rg2 (rN a d)).val
                simp only [rg2, Function.update_self, hrN2]; exact hvn))
          have hacNext : AcceptsFrom P x
              ⟨if h : i + 1 < a then .guessV ⟨i + 1, h⟩ else .fo .entry, pos₁, rg2⟩ := by
            by_cases hnext : i + 1 < a
            · simp only [hnext, ↓reduceDIte]
              refine (ih (i + 1) hnext rg2 (by omega) hrN2).mpr ⟨rg', fun c hc => hlt' c (by omega),
                fun r hr => ?_, hacF⟩
              by_cases hri : r = rV a d ⟨i, hi⟩
              · subst hri; simp [rg2, v]
              · dsimp only [rg2]; rw [Function.update_of_ne hri]
                exact hpr' r fun c hc => by
                  rcases Nat.eq_or_lt_of_le hc with heq | hgt
                  · have hcEq : c = ⟨i, hi⟩ := Fin.ext heq.symm; subst hcEq; exact hri
                  · exact hr c hgt
            · simp only [hnext, ↓reduceDIte]
              have heqRg : rg2 = rg' := funext fun r => by
                by_cases hri : r = rV a d ⟨i, hi⟩
                · subst hri; simp [rg2, v]
                · dsimp only [rg2]; rw [Function.update_of_ne hri]
                  exact (hpr' r fun c hc => by
                    have hclt := c.isLt
                    have hcEq : c = ⟨i, hi⟩ := Fin.ext (by change c.val = i; omega)
                    subst hcEq; exact hri).symm
              rwa [heqRg]
          obtain ⟨cf, hrt, hacc⟩ := (detRun_acceptsFrom_iff hstepC).mpr hacNext
          exact ⟨cf, Relation.ReflTransGen.head hstepG hrt, hacc⟩
    rw [hloop a 0 ha rg (by omega) hrN']
    constructor
    · rintro ⟨rg', hlt', hpr', hac⟩
      exact ⟨fun c => ⟨(rg' (rV a d c)).val, hlt' c (Nat.zero_le _)⟩, rg',
        fun _ => rfl, fun r hr => hpr' r fun c _ => hr c, hac⟩
    · rintro ⟨t, rg', hV, hpr', hac⟩
      exact ⟨rg', fun c _ => by rw [hV c]; exact (t c).isLt,
        fun r hr => hpr' r fun c => hr c (Nat.zero_le _), hac⟩
  -- Helper 4: `DetRun` decreases or preserves `RelatesInSteps` to any accepting configuration.
  have hdetSteps : ∀ {c₁ c₂ cf : RegCfg (5 + 2 * a + d) (MainL a ψ) x} {k : ℕ},
      DetRun P x c₁ c₂ → Relation.RelatesInSteps (RegStep P x) c₁ cf k → P.inst cf.label = .accept →
      ∃ k' ≤ k, Relation.RelatesInSteps (RegStep P x) c₂ cf k' := by
    intro c₁ c₂ cf k hdr
    induction hdr generalizing k with
    | refl => intro hr _; exact ⟨k, le_refl k, hr⟩
    | head hs _ ih =>
      intro hr hacc
      rcases relatesInSteps_head_cases hr with ⟨hk0, rfl⟩ | ⟨cmid, k', hk', hst, hrest⟩
      · exact absurd hacc hs.2
      · have heq := (hs.1 cmid).mp hst
        subst heq
        obtain ⟨k'', hle, hr''⟩ := ih hrest hacc
        exact ⟨k'', by omega, hr''⟩
  have hguessSteps : ∀ (pos₁ : Fin (x.length + 2))
      (rg : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size))
      (cf : RegCfg (5 + 2 * a + d) (MainL a ψ) x) (k : ℕ),
      (rg (rN a d)).val = n →
      Relation.RelatesInSteps (RegStep P x) ⟨.guessV ⟨0, ha⟩, pos₁, rg⟩ cf k →
      P.inst cf.label = .accept →
      ∃ (t : Fin a → Fin n) (rg' : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)) (k' : ℕ),
        k' < k ∧ (∀ c : Fin a, (rg' (rV a d c)).val = (t c).val) ∧
        (∀ r, (∀ c : Fin a, r ≠ rV a d c) → rg' r = rg r) ∧
        Relation.RelatesInSteps (RegStep P x) ⟨.fo .entry, pos₁, rg'⟩ cf k' := by
    intro pos₁ rg cf k hrN' hr hacc
    have hloop : ∀ (rem i : ℕ) (hi : i < a)
        (rg₁ : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)) (k₁ : ℕ),
        a - i = rem → (rg₁ (rN a d)).val = n →
        Relation.RelatesInSteps (RegStep P x) ⟨.guessV ⟨i, hi⟩, pos₁, rg₁⟩ cf k₁ →
        ∃ (rg' : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)) (k' : ℕ),
          k' < k₁ ∧ (∀ c : Fin a, i ≤ c.val → (rg' (rV a d c)).val < n) ∧
          (∀ r, (∀ c : Fin a, i ≤ c.val → r ≠ rV a d c) → rg' r = rg₁ r) ∧
          Relation.RelatesInSteps (RegStep P x) ⟨.fo .entry, pos₁, rg'⟩ cf k' := by
      intro rem
      induction rem with
      | zero => intro i hi _ _ hrem; omega
      | succ rem ih =>
        intro i hi rg₁ k₁ hrem hrN1 hr1
        rcases relatesInSteps_head_cases hr1 with ⟨hk0, rfl⟩ | ⟨cmid, k₂, hk2, hst, hrest⟩
        · simp [P, mainProg] at hacc
        · obtain ⟨v, hcmid⟩ := regStep_guess_inv (P := P) (x := x) rfl hst
          subst hcmid
          set rg2 := Function.update rg₁ (rV a d ⟨i, hi⟩) v
          have hrN2 : (rg2 (rN a d)).val = n := by
            simp [rg2, Function.update_of_ne (by simp [rN, rV] : rN a d ≠ rV a d ⟨i, hi⟩), hrN1]
          by_cases hvn : v.val < n
          · have hc := detRun_one (detStep_ltYes (P := P) (x := x)
              (c := ⟨.checkV ⟨i, hi⟩, pos₁, rg2⟩) rfl
              (by change (rg2 (rV a d ⟨i, hi⟩)).val < (rg2 (rN a d)).val
                  simp only [rg2, Function.update_self, hrN2]; exact hvn))
            obtain ⟨k₃, hle₃, hr₃⟩ := hdetSteps hc hrest hacc
            by_cases hnext : i + 1 < a
            · simp only [hnext, ↓reduceDIte] at hr₃
              obtain ⟨rg', k', hlt', hvn', hpr', hrF⟩ := ih (i + 1) hnext rg2 k₃ (by omega) hrN2 hr₃
              refine ⟨rg', k', by omega, fun c hc => ?_, fun r h => ?_, hrF⟩
              · rcases Nat.eq_or_lt_of_le hc with heq | hgt
                · have hcEq : c = ⟨i, hi⟩ := Fin.ext heq.symm; subst hcEq
                  rw [hpr' (rV a d ⟨i, hi⟩) (fun c' hc' h' => by
                    have := congrArg Fin.val h'; simp [rV] at this; omega)]
                  simp [rg2, hvn]
                · exact hvn' c hgt
              · rw [hpr' r (fun c hc => h c (by omega))]
                exact Function.update_of_ne (h ⟨i, hi⟩ (le_refl i)) _ _
            · simp only [hnext, ↓reduceDIte] at hr₃
              refine ⟨rg2, k₃, by omega, fun c hc => ?_, fun r h => ?_, hr₃⟩
              · have hclt := c.isLt
                have hcEq : c = ⟨i, hi⟩ := Fin.ext (by change c.val = i; omega); subst hcEq
                simp [rg2, hvn]
              · exact Function.update_of_ne (h ⟨i, hi⟩ (le_refl i)) _ _
          · have hc := detRun_one (detStep_ltNo (P := P) (x := x)
              (c := ⟨.checkV ⟨i, hi⟩, pos₁, rg2⟩) rfl
              (by change ¬ (rg2 (rV a d ⟨i, hi⟩)).val < (rg2 (rN a d)).val
                  simp only [rg2, Function.update_self, hrN2]; exact hvn))
            obtain ⟨k₃, _, hr₃⟩ := hdetSteps hc hrest hacc
            exact absurd ⟨cf, hr₃.reflTransGen, hacc⟩ (not_acceptsFrom_of_reject rfl)
    obtain ⟨rg', k', hlt', hvn', hpr', hrF⟩ := hloop a 0 ha rg k (by omega) hrN' hr
    exact ⟨fun c => ⟨(rg' (rV a d c)).val, hvn' c (Nat.zero_le _)⟩, rg', k', hlt',
      fun _ => rfl, fun r hr' => hpr' r fun c _ => hr' c, hrF⟩
  constructor
  · rintro ⟨cf, hrt, hacc⟩
    obtain ⟨k, hsteps⟩ := hrt.relatesInSteps
    have hfwd : ∀ (k : ℕ) (u : Fin a → Fin n) (pos₁ : Fin (x.length + 2))
        (rg : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)),
        (rg (rN a d)).val = n → (rg (rZero a d)).val = 0 →
        (∀ c : Fin a, (rg (rU a d c)).val = (u c).val) →
        Relation.RelatesInSteps (RegStep P x) ⟨.checkMaxCopy ⟨0, ha⟩, pos₁, rg⟩ cf k →
        Relation.ReflTransGen
          (fun u' v' : Fin a → Fin n =>
            tcEval (n, T) (tcBodyEnv u' v' (fun _ => ⟨0, by omega⟩)) (tcBase (n, T)) ψ)
          u (maxTuple n a (by omega)) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro u pos₁ rg hrN' hrZ' hrU' hst
        by_cases humax : u = maxTuple n a (by omega)
        · subst humax; exact Relation.ReflTransGen.refl
        · obtain ⟨rg1, hcm, hpr1⟩ := hcheckMax u pos₁ rg hrN' hrZ' hrU'
          rw [ite_eq_right humax] at hcm
          obtain ⟨k1, hle1, hr1⟩ := hdetSteps hcm hst hacc
          have hrN1 : (rg1 (rN a d)).val = n := by rw [hpr1 _ (by simp [rN, rTmp]), hrN']
          have hrZ1 : (rg1 (rZero a d)).val = 0 := by rw [hpr1 _ (by simp [rZero, rTmp]), hrZ']
          have hrU1 : ∀ c, (rg1 (rU a d c)).val = (u c).val := fun c => by
            rw [hpr1 _ (by simp [rU, rTmp, Fin.ext_iff]; omega), hrU' c]
          obtain ⟨t, rg2, k2, hlt2, hV2, hpr2, hr2⟩ := hguessSteps pos₁ rg1 cf k1 hrN1 hr1 hacc
          have henv : EnvMatches 0 (Nat.zero_le d) (tcBodyEnv u t (fun _ => ⟨0, by omega⟩)) rg2 :=
            by
            refine ⟨by rw [hpr2 _ (fun c => by simp [rN, rV, Fin.ext_iff]; omega), hrN1],
              by rw [hpr2 _ (fun c => by simp [rZero, rV, Fin.ext_iff]; omega), hrZ1],
                fun idx => ?_⟩
            unfold varReg tcBodyEnv
            simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.zero_add, Nat.sub_zero]
            by_cases h1 : idx < a
            · rw [dite_eq_left h1, dite_eq_left h1, hpr2 _ (fun c h => by
                have := congrArg Fin.val h; simp [rU, rV] at this; omega), hrU1]
            · rw [dite_eq_right h1, dite_eq_right h1]
              by_cases h2' : idx < 2 * a
              · rw [dite_eq_left h2', dite_eq_left h2', hV2]
              · rw [dite_eq_right h2', dite_eq_right h2',
                  hpr2 _ (fun c => by simp [rZero, rV, Fin.ext_iff]; omega), hrZ1]
          obtain ⟨pos2, rg3, hfoRun, hpr3⟩ := detRun_foInst P hT (by omega) ψ hfo 0 (by omega)
            (.copyV ⟨0, ha⟩) .reject .fo (fun _ => rfl) (tcBodyEnv u t (fun _ => ⟨0, by omega⟩))
            pos₁ rg2 henv
          obtain ⟨k3, hle3, hr3⟩ := hdetSteps hfoRun hr2 hacc
          by_cases hsat : tcEval (n, T) (tcBodyEnv u t (fun _ => ⟨0, by omega⟩)) (tcBase (n, T)) ψ
          · simp only [hsat, ↓reduceIte] at hr3
            have hV3 : ∀ c, (rg3 (rV a d c)).val = (t c).val := fun c => by
              rw [hpr3 (rV a d c) (by simp [rV, rI, Fin.ext_iff]; omega)
                (by simp [rV, rJ, Fin.ext_iff]; omega) (by simp [rV]; omega), hV2 c]
            obtain ⟨rg4, hcpRun, hU4, hO4⟩ := hcopyV t pos2 rg3 hV3
            obtain ⟨k4, hle4, hr4⟩ := hdetSteps hcpRun hr3 hacc
            have hrN4 : (rg4 (rN a d)).val = n := by
              rw [hO4 _ (fun c => by simp [rN, rU]),
                hpr3 _ (by simp [rN, rI]) (by simp [rN, rJ]) (by simp [rN]), henv.1]
            have hrZ4 : (rg4 (rZero a d)).val = 0 := by
              rw [hO4 _ (fun c => by simp [rZero, rU, Fin.ext_iff]; omega),
                hpr3 _ (by simp [rZero, rI]) (by simp [rZero, rJ]) (by simp [rZero]; omega),
                  henv.2.1]
            exact Relation.ReflTransGen.head hsat
              (ih k4 (by omega) t pos2 rg4 hrN4 hrZ4 hU4 hr4)
          · simp only [hsat, ↓reduceIte] at hr3
            exact absurd ⟨cf, hr3.reflTransGen, hacc⟩ (not_acceptsFrom_of_reject rfl)
    exact hfwd k s pos regs hrN hrZ hrU hsteps
  · intro hrt
    have hbwd : ∀ u : Fin a → Fin n,
        Relation.ReflTransGen
          (fun u' v' : Fin a → Fin n =>
            tcEval (n, T) (tcBodyEnv u' v' (fun _ => ⟨0, by omega⟩)) (tcBase (n, T)) ψ)
          u (maxTuple n a (by omega)) →
        ∀ (pos₁ : Fin (x.length + 2))
          (rg : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)),
          (rg (rN a d)).val = n → (rg (rZero a d)).val = 0 →
          (∀ c : Fin a, (rg (rU a d c)).val = (u c).val) →
          AcceptsFrom P x ⟨.checkMaxCopy ⟨0, ha⟩, pos₁, rg⟩ := by
      intro u hu
      induction hu using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro pos₁ rg hrN' hrZ' hrU'
        obtain ⟨rg1, hcm, _⟩ := hcheckMax (maxTuple n a (by omega)) pos₁ rg hrN' hrZ' hrU'
        rw [ite_eq_left rfl] at hcm
        exact (detRun_acceptsFrom_iff hcm).mpr ⟨_, Relation.ReflTransGen.refl, rfl⟩
      | head hstep hrest ih =>
        rename_i u t
        intro pos₁ rg hrN' hrZ' hrU'
        obtain ⟨rg1, hcm, hpr1⟩ := hcheckMax u pos₁ rg hrN' hrZ' hrU'
        rw [detRun_acceptsFrom_iff hcm]
        by_cases humax : u = maxTuple n a (by omega)
        · rw [ite_eq_left humax]; exact ⟨_, Relation.ReflTransGen.refl, rfl⟩
        · rw [ite_eq_right humax]
          have hrN1 : (rg1 (rN a d)).val = n := by rw [hpr1 _ (by simp [rN, rTmp]), hrN']
          have hrZ1 : (rg1 (rZero a d)).val = 0 := by rw [hpr1 _ (by simp [rZero, rTmp]), hrZ']
          have hrU1 : ∀ c, (rg1 (rU a d c)).val = (u c).val := fun c => by
            rw [hpr1 _ (by simp [rU, rTmp, Fin.ext_iff]; omega), hrU' c]
          rw [hguessIff pos₁ rg1 hrN1]
          let rg2 : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size) := fun r =>
            if h : 5 + a ≤ r.val ∧ r.val < 5 + 2 * a then
              ⟨(t ⟨r.val - (5 + a), by omega⟩).val,
                lt_trans (t _).isLt (by have := hbound; dsimp only [x] at *; omega)⟩
            else rg1 r
          have hV2 : ∀ c : Fin a, (rg2 (rV a d c)).val = (t c).val := fun c => by
            have hc : 5 + a ≤ (rV a d c).val ∧ (rV a d c).val < 5 + 2 * a := by simp [rV]; omega
            dsimp only [rg2]; rw [dite_eq_left hc]; simp [rV]
          have hpr2 : ∀ r, (∀ c : Fin a, r ≠ rV a d c) → rg2 r = rg1 r := fun r hr => by
            have hnot : ¬ (5 + a ≤ r.val ∧ r.val < 5 + 2 * a) := fun h =>
              hr ⟨r.val - (5 + a), by omega⟩ (Fin.ext (by simp [rV]; omega))
            simp [rg2, hnot]
          have henv : EnvMatches 0 (Nat.zero_le d) (tcBodyEnv u t (fun _ => ⟨0, by omega⟩)) rg2 :=
            by
            refine ⟨by rw [hpr2 _ (fun c => by simp [rN, rV, Fin.ext_iff]; omega), hrN1],
              by rw [hpr2 _ (fun c => by simp [rZero, rV, Fin.ext_iff]; omega), hrZ1],
                fun idx => ?_⟩
            unfold varReg tcBodyEnv
            simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.zero_add, Nat.sub_zero]
            by_cases h1 : idx < a
            · rw [dite_eq_left h1, dite_eq_left h1, hpr2 _ (fun c h => by
                have := congrArg Fin.val h; simp [rU, rV] at this; omega), hrU1]
            · rw [dite_eq_right h1, dite_eq_right h1]
              by_cases h2' : idx < 2 * a
              · rw [dite_eq_left h2', dite_eq_left h2', hV2]
              · rw [dite_eq_right h2', dite_eq_right h2',
                  hpr2 _ (fun c => by simp [rZero, rV, Fin.ext_iff]; omega), hrZ1]
          obtain ⟨pos2, rg3, hfoRun, hpr3⟩ := detRun_foInst P hT (by omega) ψ hfo 0 (by omega)
            (.copyV ⟨0, ha⟩) .reject .fo (fun _ => rfl) (tcBodyEnv u t (fun _ => ⟨0, by omega⟩))
            pos₁ rg2 henv
          rw [ite_eq_left hstep] at hfoRun
          have hV3 : ∀ c, (rg3 (rV a d c)).val = (t c).val := fun c => by
            rw [hpr3 (rV a d c) (by simp [rV, rI, Fin.ext_iff]; omega)
              (by simp [rV, rJ, Fin.ext_iff]; omega) (by simp [rV]; omega), hV2 c]
          obtain ⟨rg4, hcpRun, hU4, hO4⟩ := hcopyV t pos2 rg3 hV3
          have hrN4 : (rg4 (rN a d)).val = n := by
            rw [hO4 _ (fun c => by simp [rN, rU, Fin.ext_iff]; omega),
              hpr3 _ (by simp [rN, rI, Fin.ext_iff]) (by simp [rN, rJ,
                Fin.ext_iff]) (by simp [rN]), henv.1]
          have hrZ4 : (rg4 (rZero a d)).val = 0 := by
            rw [hO4 _ (fun c => by simp [rZero, rU, Fin.ext_iff]; omega),
              hpr3 _ (by simp [rZero, rI, Fin.ext_iff]) (by simp [rZero, rJ, Fin.ext_iff])
                (by simp [rZero]; omega), henv.2.1]
          exact ⟨t, rg2, hV2, hpr2,
            (detRun_acceptsFrom_iff (detRun_trans hfoRun hcpRun)).mpr (ih pos2 rg4 hrN4 hrZ4 hU4)⟩
    exact hbwd s hrt pos regs hrN hrZ hrU

private theorem initU_detRun {a : ℕ} (ha : 0 < a) (ψ : TCFO) (b0 b1F b1T : Bool)
    (x : List Bool) (pos : Fin (x.length + 2))
    (regs : Fin (5 + 2 * a + foDepth ψ) → Fin (2 ^ x.length.size)) :
    let P := mainProg a ha ψ b0 b1F b1T
    ∃ regs', DetRun P x ⟨.initU ⟨0, ha⟩, pos, regs⟩ ⟨.checkMaxCopy ⟨0, ha⟩, pos, regs'⟩ ∧
      (∀ c : Fin a, (regs' (rU a (foDepth ψ) c)).val = 0) ∧
      (∀ r, (∀ c : Fin a, r ≠ rU a (foDepth ψ) c) → regs' r = regs r) := by
  intro P
  let d := foDepth ψ
  have hloop : ∀ (rem i : ℕ) (hi : i < a)
      (rg : Fin (5 + 2 * a + d) → Fin (2 ^ x.length.size)),
      a - i = rem →
      (∀ c : Fin a, c.val < i → (rg (rU a d c)).val = 0) →
      (∀ r, (∀ c : Fin a, r ≠ rU a d c) → rg r = regs r) →
      ∃ regs', DetRun P x ⟨.initU ⟨i, hi⟩, pos, rg⟩ ⟨.checkMaxCopy ⟨0, ha⟩, pos, regs'⟩ ∧
        (∀ c : Fin a, (regs' (rU a d c)).val = 0) ∧
        (∀ r, (∀ c : Fin a, r ≠ rU a d c) → regs' r = regs r) := by
    intro rem
    induction rem with
    | zero => intro i hi _ hrem; omega
    | succ rem ih =>
      intro i hi rg hrem hdone hoth
      have h1 := detRun_one (detStep_zero (P := P) (x := x) (c := ⟨.initU ⟨i, hi⟩, pos, rg⟩) rfl)
      set rg2 := Function.update rg (rU a d ⟨i, hi⟩) ⟨0, Nat.pow_pos (by omega)⟩
      have hdone2 : ∀ c : Fin a, c.val < i + 1 → (rg2 (rU a d c)).val = 0 := fun c hc => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | hceq
        · have hne : rU a d c ≠ rU a d ⟨i, hi⟩ := fun h => by
            have := congrArg Fin.val h; simp [rU] at this; omega
          rw [show rg2 (rU a d c) = rg (rU a d c) from Function.update_of_ne hne _ _]
          exact hdone c hlt
        · have : c = ⟨i, hi⟩ := Fin.ext hceq; subst this; simp [rg2]
      have hoth2 : ∀ r, (∀ c : Fin a, r ≠ rU a d c) → rg2 r = regs r := fun r h => by
        rw [show rg2 r = rg r from Function.update_of_ne (h ⟨i, hi⟩) _ _]; exact hoth r h
      by_cases hnext : i + 1 < a
      · simp only [hnext, ↓reduceDIte] at h1
        obtain ⟨rg', hrest, hU', hO'⟩ := ih (i + 1) hnext rg2 (by omega) hdone2 hoth2
        exact ⟨rg', detRun_trans h1 hrest, hU', hO'⟩
      · simp only [hnext, ↓reduceDIte] at h1
        exact ⟨rg2, h1, fun c => hdone2 c (by have := c.isLt; omega), hoth2⟩
  exact hloop a 0 ha regs (by omega) (fun c hc => absurd hc (Nat.not_lt_zero _)) (fun _ _ => rfl)

open Classical in
theorem mem_NL_of_tcDefinable {K : Set TCOrderedGraph} (hdef : tcDefinable K) :
    tcEncodings K ∈ NL := by
  obtain ⟨φ, emptyIn, hK⟩ := hdef
  obtain ⟨a, ψ, ha, hfo, hnorm⟩ := exists_normal_form φ
  let b0 : Bool := emptyIn
  let b1F : Bool := decide (tcSat (1, [false]) (by omega) φ)
  let b1T : Bool := decide (tcSat (1, [true]) (by omega) φ)
  let d := foDepth ψ
  let P := mainProg a ha ψ b0 b1F b1T
  refine mem_NL_of_regProg (by omega : 0 < 5 + 2 * a + d) P (tcEncodings K) fun x => ?_
  rw [tcEncodings_eq_true_iff]
  have hdispatch : ∀ (n : ℕ) (b T : List Bool) (hT : T.length = n * n)
      (pos : Fin ((delimit b ++ encodeBoolList T).length + 2))
      (regs : Fin (5 + 2 * a + d) → Fin (2 ^ (delimit b ++ encodeBoolList T).length.size)),
      (regs (rN a d)).val = n → (regs (rZero a d)).val = 0 →
      (AcceptsFrom P (delimit b ++ encodeBoolList T) ⟨.checkN0, pos, regs⟩ ↔ (n, T) ∈ K) := by
    intro n b T hT pos regs hrN hrZ
    let x' := delimit b ++ encodeBoolList T
    rw [hK (n, T) hT]
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : DetRun P x' ⟨.checkN0, pos, regs⟩ ⟨.small0, pos, regs⟩ :=
        detRun_one (detStep_eqYes (P := P) (x := x') (c := ⟨.checkN0, pos, regs⟩) rfl
          (Fin.ext (by rw [hrN, hrZ])))
      rw [detRun_acceptsFrom_iff h0]
      simp only [Nat.lt_irrefl, ↓reduceDIte]
      cases hb0 : emptyIn
      · simp only [Bool.false_eq_true, iff_false]
        exact not_acceptsFrom_of_reject (by simp [P, mainProg, b0, hb0])
      · simp only [iff_true]
        exact ⟨_, Relation.ReflTransGen.refl, by simp [P, mainProg, b0, hb0]⟩
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hbound : n + 1 < 2 ^ x'.length.size := (graph_size_bound (b := b) hT).2 hpos
      have hne0 : regs (rN a d) ≠ regs (rZero a d) := fun h =>
        hn0 (by have := congrArg Fin.val h; rw [hrN, hrZ] at this; exact this)
      have h1 := detRun_one (detStep_eqNo (P := P) (x := x') (c := ⟨.checkN0, pos, regs⟩) rfl hne0)
      have h2 := detRun_one (detStep_copy (P := P) (x := x') (c := ⟨.checkN1Copy, pos, regs⟩) rfl)
      set rg1 := Function.update regs (rTmp a d) (regs (rZero a d))
      have hlt1 : (rg1 (rTmp a d)).val + 1 < 2 ^ x'.length.size := by
        simp only [rg1, Function.update_self, hrZ]; have := hbound; dsimp only [x'] at *; omega
      have h3 := detRun_one (detStep_incOk (P := P) (x := x') (c :=
        ⟨.checkN1Inc, pos, rg1⟩) rfl hlt1)
      set rg2 := Function.update rg1 (rTmp a d) ⟨(rg1 (rTmp a d)).val + 1, hlt1⟩
      have htmp2 : (rg2 (rTmp a d)).val = 1 := by simp [rg2, rg1, hrZ]
      have hrN2 : (rg2 (rN a d)).val = n := by
        simp [rg2, rg1, Function.update_of_ne (by simp [rN, rTmp] : rN a d ≠ rTmp a d), hrN]
      have hrZ2 : (rg2 (rZero a d)).val = 0 := by
        simp [rg2, rg1, Function.update_of_ne (by simp [rZero, rTmp] : rZero a d ≠ rTmp a d), hrZ]
      rw [detRun_acceptsFrom_iff (detRun_trans h1 (detRun_trans h2 h3)), dite_eq_left hpos]
      by_cases hn1 : n = 1
      · subst hn1
        have h4 := detRun_one (detStep_eqYes (P := P) (x := x') (c := ⟨.checkN1Eq, pos, rg2⟩) rfl
          (Fin.ext (by rw [hrN2, htmp2])))
        obtain ⟨pos3, rg3, hedge, _⟩ := detRun_edgeInst P (rN a d) (rZero a d) (rZero a d)
          (rI a d) (rJ a d) .small1T .small1F .small1Edge (fun _ => rfl)
          (by simp [rI, rJ]) (by simp [rI, rN]) (by simp [rI, rZero]) (by simp [rI, rZero])
          (by simp [rJ, rN]) (by simp [rJ, rZero]) (by simp [rJ, rZero])
          hT (le_refl 1) pos rg2 hrN2 (by omega) (by omega)
        rw [detRun_acceptsFrom_iff (detRun_trans h4 hedge)]
        have hT1 : ∃ e : Bool, T = [e] := by
          cases T with
          | nil => simp at hT
          | cons e rest =>
            cases rest with
            | nil => exact ⟨e, rfl⟩
            | cons _ _ => simp at hT
        obtain ⟨e, rfl⟩ := hT1
        simp only [hrZ2, Nat.zero_mul, Nat.zero_add, List.getD_cons_zero]
        cases e with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hbf : b1F
          · have hnf : ¬ tcSat (1, [false]) (by omega) φ :=
              decide_eq_false_iff_not.mp hbf
            exact ⟨fun h => absurd h (not_acceptsFrom_of_reject (by simp [P, mainProg, hbf])),
              fun h => absurd h hnf⟩
          · have htf : tcSat (1, [false]) (by omega) φ :=
              of_decide_eq_true hbf
            exact ⟨fun _ => htf, fun _ => ⟨_, Relation.ReflTransGen.refl, by simp [P, mainProg,
              hbf]⟩⟩
        | true =>
          simp only [↓reduceIte]
          cases hbt : b1T
          · have hnt : ¬ tcSat (1, [true]) (by omega) φ :=
              decide_eq_false_iff_not.mp hbt
            exact ⟨fun h => absurd h (not_acceptsFrom_of_reject (by simp [P, mainProg, hbt])),
              fun h => absurd h hnt⟩
          · have htt : tcSat (1, [true]) (by omega) φ :=
              of_decide_eq_true hbt
            exact ⟨fun _ => htt, fun _ => ⟨_, Relation.ReflTransGen.refl, by simp [P, mainProg,
              hbt]⟩⟩
      · have h2le : 2 ≤ n := by omega
        have h4 := detRun_one (detStep_eqNo (P := P) (x := x') (c := ⟨.checkN1Eq, pos, rg2⟩) rfl
          (fun h => hn1 (by have := congrArg Fin.val h; rw [hrN2, htmp2] at this; exact this)))
        obtain ⟨rg3, hinitU, hU3, hO3⟩ := initU_detRun ha ψ b0 b1F b1T x' pos rg2
        have hrN3 : (rg3 (rN a d)).val = n := by
          rw [hO3 _ (fun c => by simp [rN, rU, Fin.ext_iff]; omega), hrN2]
        have hrZ3 : (rg3 (rZero a d)).val = 0 := by
          rw [hO3 _ (fun c => by simp [rZero, rU, Fin.ext_iff]; omega), hrZ2]
        rw [detRun_acceptsFrom_iff (detRun_trans h4 hinitU)]
        have hloop := tcLoop_acceptsFrom_iff ha ψ hfo b0 b1F b1T h2le hT
          (minTuple n a (by omega)) pos rg3 hrN3 hrZ3 (fun c => by simp [hU3 c, minTuple])
        dsimp only at hloop
        rw [hloop, hnorm (n, T) h2le]
        rfl
  constructor
  · rintro ⟨n, T, hmem, hT, b, rfl, hdec⟩
    have hxne : delimit b ++ encodeBoolList T ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [List.length_append, length_delimit, List.length_nil] at this; omega
    refine ⟨hxne, ?_⟩
    have hsz : (Computability.decodeNat b).size ≤ (delimit b ++ encodeBoolList T).length.size := by
      rw [hdec]; exact (graph_size_bound (b := b) hT).1
    obtain ⟨hp, hparse⟩ := parseNOutcome_delimit (rest := encodeBoolList T) hsz
    have hst0 := detRun_one (detStep_parseNOk (P := P) (x := delimit b ++ encodeBoolList T)
      (c := regInitCfg P (delimit b ++ encodeBoolList T)) rfl hparse)
    change AcceptsFrom P (delimit b ++ encodeBoolList T) (regInitCfg P
      (delimit b ++ encodeBoolList T))
    rw [detRun_acceptsFrom_iff hst0]
    set rg0 := Function.update (regInitCfg P (delimit b ++ encodeBoolList T)).regs (rN a d)
      ⟨Computability.decodeNat b, Nat.size_le.mp hsz⟩
    obtain ⟨pos1, rg1, hval, hrN1, hrZ1⟩ := valTriples_detRun ha ψ b0 b1F b1T
      (delimit b ++ encodeBoolList T) (delimit b).length n
      (by rw [List.length_append]; omega) ⟨(delimit b).length + 1, hp⟩ rfl rg0
      (by change (rg0 (rN a d)).val = n; simp [rg0, hdec])
      (by
        change (rg0 (rZero a d)).val = 0
        have hne : rZero a d ≠ rN a d := by simp [rZero, rN, Fin.ext_iff]
        dsimp only [rg0]; rw [Function.update_of_ne hne]; rfl)
      ⟨T, hT, by simp⟩
    exact (detRun_acceptsFrom_iff hval).mpr ((hdispatch n b T hT pos1 rg1 hrN1 hrZ1).mpr hmem)
  · rintro ⟨_, cf, hrt, hacc⟩
    cases hrt using Relation.ReflTransGen.head_induction_on with
    | refl => simp [P, mainProg, regInitCfg] at hacc
    | head hst hrest =>
      obtain ⟨pos1, v, hp, hcmid⟩ := regStep_parseN_inv (P := P) (x := x) rfl hst
      subst hcmid
      obtain ⟨b, rest, hxEq, hdec, hpos⟩ := parseNOutcome_sound hp
      subst hxEq
      set rg0 := Function.update (regInitCfg P (delimit b ++ rest)).regs (rN a d) v
      have hvalAcc : AcceptsFrom P (delimit b ++ rest) ⟨.valRowInit, pos1, rg0⟩ :=
        ⟨cf, hrest, hacc⟩
      obtain ⟨T, hT, hdrop⟩ := valTriples_sound ha ψ b0 b1F b1T (delimit b ++ rest)
        (delimit b).length v.val (by rw [List.length_append]; omega) pos1 hpos rg0
        (by change (rg0 (rN a d)).val = v.val; simp [rg0]) hvalAcc
      simp only [List.drop_left] at hdrop
      subst hdrop
      obtain ⟨pos2, rg2, hvalRun, hrN2, hrZ2⟩ := valTriples_detRun ha ψ b0 b1F b1T
        (delimit b ++ encodeBoolList T) (delimit b).length v.val
        (by rw [List.length_append]; omega) pos1 hpos rg0
        (by change (rg0 (rN a d)).val = v.val; simp [rg0])
        (by
          change (rg0 (rZero a d)).val = 0
          have hne : rZero a d ≠ rN a d := by simp [rZero, rN, Fin.ext_iff]
          dsimp only [rg0]; rw [Function.update_of_ne hne]; rfl)
        ⟨T, hT, by simp⟩
      have hmem : (v.val, T) ∈ K :=
        (hdispatch v.val b T hT pos2 rg2 hrN2 hrZ2).mp
          ((detRun_acceptsFrom_iff hvalRun).mp hvalAcc)
      exact ⟨v.val, T, hmem, hT, b, rfl, hdec⟩

end Cslib.Complexity.FOTC.Internal
