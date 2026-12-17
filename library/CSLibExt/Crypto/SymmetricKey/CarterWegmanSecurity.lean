/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.CarterWegman
public import CSLibExt.Crypto.SymmetricKey.CarterWegmanPRF
import CSLibExt.Crypto.Hash.Birthday

/-!
# Security of the Carter–Wegman MAC with a difference-unpredictable hash

The Carter–Wegman MAC (Boneh and Shoup, Section 7.4, `CarterWegman.carterWegman`) tags a message
`m` under the key `(k₁, k₂)` with `(r, H(k₁, m) + F(k₂, r))` for a fresh uniform randomizer `r`.
This file proves Boneh and Shoup's Theorem 7.9 for a hash `H` that is an `ε`-DUF in the per-pair
form of Definition 7.5 (`CarterWegman.IsDifferenceUnpredictable`): every pair of distinct messages
has every hash difference with probability at most `ε` under a uniform key. That bound takes the
place of the advantage `DUFadv[B_H, H]` of the theorem's difference adversary.

* `IsDifferenceUnpredictable.winProb_macStrongGame_carterWegman_randomFunction_le`: Games 1 and 2
  of the proof. Against the Carter–Wegman MAC built from a truly random function `f : R → T`,
  which serves as its own key, a forger with any coins that makes at most `Q` tagging queries
  outputs a strong forgery (Attack Game 6.1) with probability at most
  `ε + Q² / (2 |R|) + 1 / |T|`. Each term bounds one way to forge in the proof. `ε`: the forgery
  `(m, (r, v))` reuses the randomizer of a signed pair `(mⱼ, (r, vⱼ))`, so that `m ≠ mⱼ` and
  `H(k₁, m) - H(k₁, mⱼ) = v - vⱼ` (equation (7.31)), while the forger's view does not depend on
  `k₁` as long as the tagging queries get distinct randomizers. `Q² / (2 |R|)`: two tagging
  queries get the same randomizer (Remark 7.6). `1 / |T|`: the forgery uses a fresh randomizer
  `r`, and `f(r)` is independent of the forger's view.
* `IsDifferenceUnpredictable.winProb_macStrongGame_carterWegman_le`: Theorem 7.9, bound (7.24),
  with `ε` in place of `DUFadv[B_H, H]`. With the PRF step
  (`CarterWegman.advantage_macStrongGame_carterWegman_eq_prfAdvantage`, equation (7.26)), a forger
  with uniform coins forges with probability at most `PRFadv[B_F, F] + ε + Q² / (2 |R|) + 1 / |T|`
  for the PRF adversary `B_F = CarterWegman.prfReduction H Q A.forge`.

**Not in this file.** The computational form of (7.24), with the advantage of an explicit
difference adversary `B_H` in the difference experiment of Attack Game 7.3; the asymptotic
statement that the MAC is secure; and the nonce-based Theorem 7.10.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 6.1 (Attack Game 6.1) and Section 7.4 (Definition 7.5, Theorem 7.9 and its proof,
  equations (7.24)–(7.31), Remarks 7.5 and 7.6).
-/

@[expose] public section

namespace Cslib.Crypto.CarterWegman

open Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype)

/-- The full run of a forger on a presampled randomizer tape: `runTape` with the Carter–Wegman
answers `(r, H k₁ m + f r)` and the transcript attached by `withLog`, returning the output and
the transcript (`none` if the tape runs out, which the query bound rules out). -/
private def runFullOpt {KH M R T : Type*} [Add T] (H : KH → M → T)
    (c : OracleComp M (R × T) (M × (R × T))) (Q : ℕ) (k1 : KH) (f : R → T)
    (ρ : Fin Q → R) : Option ((M × (R × T)) × List (M × (R × T))) :=
  OracleComp.runTape (fun m r => (r, H k1 m + f r)) none (fun a _ _ => some a)
    (OracleComp.withLog [] c) Q ρ

/-- The win check of Attack Game 6.1 on a full run: the forgery verifies and the signed pair is
not among the logged pairs. -/
private def winPred {KH M R T : Type*} [Add T] [DecidableEq M] [DecidableEq R]
    [DecidableEq T] (H : KH → M → T) (k1 : KH) (f : R → T)
    : Option ((M × (R × T)) × List (M × (R × T))) → Bool
  | none => false
  | some a => decide (a.1.2.2 = H k1 a.1.1 + f a.1.2.1) && decide (a.1 ∉ a.2)

/-- The randomizers appearing in a transcript. -/
private def logRands {M R T : Type*} : List (M × (R × T)) → List R :=
  List.map fun q => q.2.1

/-- The forgery uses a randomizer no tagging query got. -/
private def freshOf {M R T : Type*} [DecidableEq R]
    (V : (M × (R × T)) × List (M × (R × T))) : Bool :=
  decide (V.1.2.1 ∉ logRands V.2)

/-- The win event of Game 1 on the joint space of keys, functions, coins and tapes. -/
private def winEv {KH M R T S : Type*} [Add T] [DecidableEq M] [DecidableEq R]
    [DecidableEq T] (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ)
    : KH × (R → T) × S × (Fin Q → R) → Bool
  | (k1, f, s, ρ) => winPred H k1 f (runFullOpt H (A.forge s) Q k1 f ρ)

/-- The randomizer-collision event, aligned with `collisionGame`. -/
private noncomputable def badEv {KH R T S : Type*} (Q : ℕ)
    : KH × (R → T) × S × (Fin Q → R) → Bool
  | (_, _, _, ρ) => !(@decide (Function.Injective ρ) (Classical.propDecidable _))

/-- The fresh-randomizer event on the joint space. -/
private def freshEv {KH M R T S : Type*} [Add T] [DecidableEq R] (H : KH → M → T)
    (A : MACForger M (R × T) S) (Q : ℕ)
    : KH × (R → T) × S × (Fin Q → R) → Bool
  | (k1, f, s, ρ) => match runFullOpt H (A.forge s) Q k1 f ρ with
    | none => false
    | some V => freshOf V

/-- A win with no collision and a fresh forgery randomizer. -/
private noncomputable def eFresh {KH M R T S : Type*} [Add T] [DecidableEq M] [DecidableEq R]
    [DecidableEq T] (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ)
    : KH × (R → T) × S × (Fin Q → R) → Bool
  | ω => winEv H A Q ω && !badEv Q ω && freshEv H A Q ω

/-- A win with no collision and a reused forgery randomizer. -/
private noncomputable def eReuse {KH M R T S : Type*} [Add T] [DecidableEq M] [DecidableEq R]
    [DecidableEq T] (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ)
    : KH × (R → T) × S × (Fin Q → R) → Bool
  | ω => winEv H A Q ω && !badEv Q ω && !freshEv H A Q ω

/-- The joint distribution of Game 1 after eager sampling: coins, tape, hash key, function. -/
private noncomputable def jointPMF {KH R T S : Type*} [Fintype KH] [Nonempty KH]
    [Fintype R] [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] (coins : PMF S)
    (Q : ℕ) : PMF (KH × (R → T) × S × (Fin Q → R)) :=
  coins.bind fun s => (uniformOfFintype (Fin Q → R)).bind fun ρ =>
    (uniformOfFintype KH).bind fun k1 =>
      (uniformOfFintype (R → T)).map fun f => (k1, f, s, ρ)

/-- One branch of the joint distribution, at fixed forger coins and tape. -/
private noncomputable def branchPMF {KH R T S : Type*} [Fintype KH] [Nonempty KH]
    [Fintype R] [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] (Q : ℕ)
    (E : KH × (R → T) × S × (Fin Q → R) → Bool) (s : S) (ρ : Fin Q → R) : PMF Bool :=
  (uniformOfFintype KH).bind fun k1 =>
    (uniformOfFintype (R → T)).map fun f => E (k1, f, s, ρ)

/-- Pushing a joint event inside the binds exposes the branches. -/
private theorem map_jointPMF_eq_bind_branchPMF {KH R T S : Type*} [Fintype KH] [Nonempty KH]
    [Fintype R] [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] (coins : PMF S)
    (Q : ℕ)
    (E : KH × (R → T) × S × (Fin Q → R) → Bool) :
    (jointPMF coins Q).map E = coins.bind fun s =>
      (uniformOfFintype (Fin Q → R)).bind fun ρ => branchPMF Q E s ρ := by
  simp only [jointPMF, branchPMF, PMF.map_bind, PMF.map_comp]
  rfl

/-- Coin fixing for the joint distribution: some coins and tape do at least as well. -/
private theorem exists_winProb_le_branchPMF {KH R T S : Type*} [Fintype KH] [Nonempty KH]
    [Fintype R] [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] (coins : PMF S)
    (Q : ℕ)
    (E : KH × (R → T) × S × (Fin Q → R) → Bool) :
    ∃ s ρ, winProb ((jointPMF coins Q).map E) ≤ winProb (branchPMF Q E s ρ) := by
  rw [map_jointPMF_eq_bind_branchPMF]
  obtain ⟨s, _, hs⟩ := Cslib.Probability.PMF.exists_mem_support_bind_apply_le coins
    (fun s => (uniformOfFintype (Fin Q → R)).bind fun ρ => branchPMF Q E s ρ) true
  obtain ⟨ρ, _, hρ⟩ := Cslib.Probability.PMF.exists_mem_support_bind_apply_le
    (uniformOfFintype (Fin Q → R)) (fun ρ => branchPMF Q E s ρ) true
  exact ⟨s, ρ, ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hs.trans hρ)⟩

/-- A branch wins on the fraction of hash keys and functions at which its event holds. -/
private theorem winProb_branchPMF_eq {KH R T S : Type*} [Fintype KH] [Nonempty KH] [Fintype R]
    [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] (Q : ℕ)
    (E : KH × (R → T) × S × (Fin Q → R) → Bool) (s : S) (ρ : Fin Q → R) :
    winProb (branchPMF Q E s ρ) =
      ((Finset.univ.filter fun k : KH × (R → T) => E (k.1, k.2, s, ρ)).card : ℝ) /
        Fintype.card (KH × (R → T)) := by
  have hmap : branchPMF Q E s ρ =
      (uniformOfFintype (KH × (R → T))).map fun k => E (k.1, k.2, s, ρ) := by
    simp only [branchPMF, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind,
      PMF.map_comp]
    rfl
  rw [hmap, winProb_map_uniform]

/-- A property of the log and the unread tape that holds at the start of a `withLog` tape run and
that every answered query preserves holds for the final log. -/
private theorem runTape_withLog_invariant {M R T α : Type*} (e : M → R → R × T)
    (P : List (M × (R × T)) → (n : ℕ) → (Fin n → R) → Prop)
    (hstep : ∀ pre n (ρ : Fin (n + 1) → R) m, P pre (n + 1) ρ →
      P (pre ++ [(m, e m (ρ 0))]) n (Fin.tail ρ))
    (c : OracleComp M (R × T) α) (pre : List (M × (R × T))) (n : ℕ)
    (ρ : Fin n → R) (V : α × List (M × (R × T)))
    (hrun : OracleComp.runTape e none (fun a _ _ => some a)
      (OracleComp.withLog pre c) n ρ = some V) (hpre : P pre n ρ) :
    ∃ n' ρ', P V.2 n' ρ' := by
  induction c generalizing pre n ρ with
  | pure a =>
      simp only [OracleComp.withLog, OracleComp.runTape] at hrun
      cases hrun
      exact ⟨n, ρ, hpre⟩
  | liftBind m k ih =>
      cases n with
      | zero =>
          simp only [OracleComp.withLog, OracleComp.runTape] at hrun
          cases hrun
      | succ n =>
          simp only [OracleComp.withLog, OracleComp.runTape] at hrun
          exact ih _ _ _ _ hrun (hstep _ _ _ _ hpre)

/-- Entries of `pre` persist in the log of a `withLog` tape run. -/
private theorem pre_mem_log {M R T α : Type*} (e : M → R → R × T)
    (c : OracleComp M (R × T) α) (pre : List (M × (R × T))) (n : ℕ)
    (ρ : Fin n → R) (V : α × List (M × (R × T)))
    (hrun : OracleComp.runTape e none (fun a _ _ => some a)
      (OracleComp.withLog pre c) n ρ = some V) :
    ∀ x ∈ pre, x ∈ V.2 := by
  intro x hx
  obtain ⟨_, _, h⟩ := runTape_withLog_invariant e (fun l _ _ => x ∈ l)
    (fun _ _ _ _ h => List.mem_append_left _ h) c pre n ρ V hrun hx
  exact h

/-- A `withLog` tape run depends on the hash key and the function only through its logged
answers. -/
private theorem runTape_withLog_congr {KH M R T α : Type*} [Add T]
    (H : KH → M → T) (k1 k1' : KH) (f f' : R → T)
    (c : OracleComp M (R × T) α) (pre : List (M × (R × T))) (n : ℕ)
    (ρ : Fin n → R) (V : α × List (M × (R × T)))
    (hrun : OracleComp.runTape (fun m r => (r, H k1 m + f r)) none
      (fun a _ _ => some a) (OracleComp.withLog pre c) n ρ = some V)
    (hagree : ∀ x ∈ V.2, H k1 x.1 + f x.2.1 = H k1' x.1 + f' x.2.1) :
    OracleComp.runTape (fun m r => (r, H k1' m + f' r)) none
      (fun a _ _ => some a) (OracleComp.withLog pre c) n ρ = some V := by
  induction c generalizing pre n ρ with
  | pure a =>
      simp only [OracleComp.withLog, OracleComp.runTape] at hrun ⊢
      exact hrun
  | liftBind m k ih =>
      cases n with
      | zero =>
          simp only [OracleComp.withLog, OracleComp.runTape] at hrun
          cases hrun
      | succ n =>
          simp only [OracleComp.withLog, OracleComp.runTape] at hrun ⊢
          have hmem : (m, (ρ 0, H k1 m + f (ρ 0))) ∈ V.2 :=
            pre_mem_log _ _ _ _ _ _ hrun _
              (List.mem_append.mpr (Or.inr (by simp)))
          have hans : H k1 m + f (ρ 0) = H k1' m + f' (ρ 0) := hagree _ hmem
          rw [← hans]
          exact ih _ _ _ _ hrun

/-- Updating the function at an unlogged randomizer preserves the full run. -/
private theorem runFullOpt_update {KH M R T : Type*} [Add T]
    (H : KH → M → T) (c : OracleComp M (R × T) (M × (R × T))) (Q : ℕ)
    (k1 : KH) (f : R → T) (ρ : Fin Q → R)
    (V : (M × (R × T)) × List (M × (R × T)))
    (hrun : runFullOpt H c Q k1 f ρ = some V)
    (f' : R → T) (hagree : ∀ r ∈ logRands V.2, f r = f' r) :
    runFullOpt H c Q k1 f' ρ = some V := by
  simp only [runFullOpt] at hrun ⊢
  exact runTape_withLog_congr H k1 k1 f f' c [] Q ρ V hrun fun x hx => by
    rw [hagree _ (List.mem_map_of_mem hx)]

/-- Game 1 is the joint distribution mapped by the win event (eager sampling of the tapes). -/
private theorem macStrongGame_carterWegman_randomFunction_eq_map_winEv {KH M R T S : Type*}
    [Fintype KH] [Nonempty KH] [Fintype R] [Nonempty R] [DecidableEq R] [Fintype T]
    [AddCommGroup T] [DecidableEq T]
    [DecidableEq M] (H : KH → M → T) (Q : ℕ) (A : MACForger M (R × T) S)
    (hA : A.QueryBounded Q) :
    macStrongGame (carterWegman H fun f : R → T => f) A =
      (jointPMF A.coins Q).map (winEv H A Q) := by
  have htape : ∀ (k : KH × (R → T)) (s : S),
      PMF.map (fun p : (M × (R × T)) × List (M × (R × T)) =>
          decide (p.1.2.2 = H k.1 p.1.1 + k.2 p.1.2.1) && decide (p.1 ∉ p.2))
        (OracleComp.evalLog (fun m => PMF.map (fun r => (r, H k.1 m + k.2 r))
          (uniformOfFintype R)) (A.forge s)) =
      PMF.map (fun ρ : Fin Q → R => OracleComp.runTape (fun m r => (r, H k.1 m + k.2 r))
          false
          (fun a _ _ => decide (a.1.2.2 = H k.1 a.1.1 + k.2 a.1.2.1) && decide (a.1 ∉ a.2))
          (OracleComp.withLog [] (A.forge s)) Q ρ)
        (uniformOfFintype (Fin Q → R)) :=
    fun k s => OracleComp.map_evalLog_eq_runTape _ _ false (hA s)
  have hrun : ∀ (k1 : KH) (f : R → T) (s : S) (ρ : Fin Q → R),
      OracleComp.runTape (fun m r => (r, H k1 m + f r)) false
        (fun a _ _ => decide (a.1.2.2 = H k1 a.1.1 + f a.1.2.1) && decide (a.1 ∉ a.2))
        (OracleComp.withLog [] (A.forge s)) Q ρ = winEv H A Q (k1, f, s, ρ) := by
    intro k1 f s ρ
    have hcomp := OracleComp.comp_runTape (winPred H k1 f)
      (fun m r => (r, H k1 m + f r)) none (fun a _ _ => some a)
      (OracleComp.withLog [] (A.forge s)) Q ρ
    simp only [winPred, winEv, runFullOpt] at hcomp ⊢
    exact hcomp.symm
  simp only [macStrongGame, carterWegman, htape, map_jointPMF_eq_bind_branchPMF]
  rw [PMF.bind_comm _ A.coins _]
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  have hswap : ∀ (s : S),
      ((uniformOfFintype (KH × (R → T))).bind fun k =>
        (uniformOfFintype (Fin Q → R)).bind fun ρ => PMF.pure
          (OracleComp.runTape (fun m r => (r, H k.1 m + k.2 r)) false
            (fun a _ _ =>
              decide (a.1.2.2 = H k.1 a.1.1 + k.2 a.1.2.1) && decide (a.1 ∉ a.2))
            (OracleComp.withLog [] (A.forge s)) Q ρ)) =
      ((uniformOfFintype (Fin Q → R)).bind fun ρ =>
        (uniformOfFintype (KH × (R → T))).bind fun k => PMF.pure
          (OracleComp.runTape (fun m r => (r, H k.1 m + k.2 r)) false
            (fun a _ _ =>
              decide (a.1.2.2 = H k.1 a.1.1 + k.2 a.1.2.1) && decide (a.1 ∉ a.2))
            (OracleComp.withLog [] (A.forge s)) Q ρ)) :=
    fun s => PMF.bind_comm _ _ _
  simp only [hswap]
  have hconv : ∀ (g : (R → T) → Bool),
      (uniformOfFintype (R → T)).map g =
        (uniformOfFintype (R → T)).bind fun f => PMF.pure (g f) :=
    fun g => (PMF.bind_pure_comp g _).symm
  congr 1
  funext s
  congr 1
  funext ρ
  simp only [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind,
    PMF.bind_map, Function.comp_def, branchPMF, hconv]
  congr 1
  funext k1
  congr 1
  funext f
  exact congrArg PMF.pure (hrun k1 f s ρ)

/-- The win splits into fresh, reused and collision events. -/
private theorem split3 {KH M R T S : Type*} [Fintype KH] [Nonempty KH] [Fintype R]
    [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] [DecidableEq T]
    [DecidableEq M] (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ) :
    winProb ((jointPMF A.coins Q).map (winEv H A Q)) ≤
      winProb ((jointPMF A.coins Q).map (eFresh H A Q)) +
        winProb ((jointPMF A.coins Q).map (eReuse H A Q)) +
          winProb ((jointPMF (KH := KH) (R := R) (T := T) (S := S) A.coins Q).map
            (badEv Q)) := by
  have hcov : ∀ ω : KH × (R → T) × S × (Fin Q → R), winEv H A Q ω = true →
      ∃ j < 3, (if j = 0 then eFresh H A Q ω
        else if j = 1 then eReuse H A Q ω else badEv Q ω) = true := by
    intro ω hwin
    obtain ⟨k1, f, s, ρ⟩ := ω
    simp only [eFresh, eReuse] at hwin ⊢
    cases hb : badEv Q (k1, f, s, ρ) <;> cases hf : freshEv H A Q (k1, f, s, ρ)
    · exact ⟨1, by norm_num, by simp [hwin]⟩
    · exact ⟨0, by norm_num, by simp [hwin]⟩
    · exact ⟨2, by norm_num, by simp⟩
    · exact ⟨2, by norm_num, by simp⟩
  have hunion := Cslib.Crypto.EncryptThenMac.apply_true_map_le_sum
    (jointPMF A.coins Q) hcov
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hunion
  simp only [ite_true, (by decide : (1 : ℕ) ≠ 0), ite_false,
    (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1), ite_false] at hunion
  have hne : ∀ (G : PMF Bool), G true ≠ ⊤ := fun G => PMF.apply_ne_top _ _
  have hsum_ne : (((jointPMF A.coins Q).map (eFresh H A Q)) true +
      ((jointPMF A.coins Q).map (eReuse H A Q)) true +
      ((jointPMF (KH := KH) (R := R) (T := T) (S := S) A.coins Q).map
        (badEv Q)) true) ≠ ⊤ := by
    rw [ENNReal.add_ne_top, ENNReal.add_ne_top]
    exact ⟨⟨hne _, hne _⟩, hne _⟩
  have h12 : (((jointPMF A.coins Q).map (eFresh H A Q)) true +
      ((jointPMF A.coins Q).map (eReuse H A Q)) true) ≠ ⊤ := by
    rw [ENNReal.add_ne_top]
    exact ⟨hne _, hne _⟩
  have hle := ENNReal.toReal_mono hsum_ne hunion
  rw [ENNReal.toReal_add h12 (hne _), ENNReal.toReal_add (hne _) (hne _)] at hle
  simp only [winProb]
  exact hle

/-- Mapping a constant function gives a point mass. -/
private theorem map_const_bool {α : Type*} (p : PMF α) (b : Bool) :
    p.map (fun _ => b) = PMF.pure b := by
  have heq : (fun _ : α => b) = Function.const α b := rfl
  rw [heq, PMF.map_const]

/-- The collision event has at most the birthday probability. -/
private theorem winProb_map_badEv_le {KH R T S : Type*} [Fintype KH] [Nonempty KH] [Fintype R]
    [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] (coins : PMF S)
    (Q : ℕ) :
    winProb ((jointPMF (KH := KH) (R := R) (T := T) (S := S) coins Q).map
        (badEv Q)) ≤ (Q : ℝ) ^ 2 / (2 * Fintype.card R) := by
  have hconv : ∀ (g : (Fin Q → R) → Bool),
      (uniformOfFintype (Fin Q → R)).bind (fun ρ => PMF.pure (g ρ)) =
        (uniformOfFintype (Fin Q → R)).map g :=
    fun g => PMF.bind_pure_comp g _
  have hcollapse : (jointPMF (KH := KH) (R := R) (T := T) (S := S) coins Q).map
      (badEv Q) = Cslib.Crypto.Birthday.collisionGame R Q := by
    simp only [jointPMF, badEv, PMF.map_bind, PMF.map_comp, Function.comp_def,
      map_const_bool, PMF.bind_const, hconv,
      Cslib.Crypto.Birthday.collisionGame]
    congr 1
    funext ρ
    by_cases h : Function.Injective ρ <;> simp [h]
  rw [hcollapse]
  have hle := Cslib.Crypto.Birthday.collisionProb_le R Q
  have hcard : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  have hQQ : (Q : ℝ) * ((Q : ℝ) - 1) ≤ (Q : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h2 : (0 : ℝ) < 2 * Fintype.card R := by linarith
  calc winProb (Cslib.Crypto.Birthday.collisionGame R Q)
      = Cslib.Crypto.Birthday.collisionProb R Q := rfl
    _ ≤ (Q : ℝ) * ((Q : ℝ) - 1) / (2 * Fintype.card R) := hle
    _ ≤ (Q : ℝ) ^ 2 / (2 * Fintype.card R) := (div_le_div_iff_of_pos_right h2).mpr hQQ

/-- A win gives a run whose forgery verifies and is not among the logged pairs. -/
private theorem winEv_true {KH M R T S : Type*} [Add T] [DecidableEq M] [DecidableEq R]
    [DecidableEq T] (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ)
    (k1 : KH) (f : R → T) (s : S) (ρ : Fin Q → R)
    (h : winEv H A Q (k1, f, s, ρ) = true) :
    ∃ V, runFullOpt H (A.forge s) Q k1 f ρ = some V ∧
      V.1.2.2 = H k1 V.1.1 + f V.1.2.1 ∧ V.1 ∉ V.2 := by
  cases hrun : runFullOpt H (A.forge s) Q k1 f ρ with
  | none =>
      simp only [winEv, hrun, winPred] at h
      cases h
  | some V =>
      simp only [winEv, hrun, winPred, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨V, rfl, h⟩

/-- A fresh win gives a verifying fresh pair at an unlogged randomizer. -/
private theorem eFresh_true {KH M R T S : Type*} [Add T] [DecidableEq M] [DecidableEq R]
    [DecidableEq T] (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ)
    (k1 : KH) (f : R → T) (s : S) (ρ : Fin Q → R)
    (h : eFresh H A Q (k1, f, s, ρ) = true) :
    ∃ V, runFullOpt H (A.forge s) Q k1 f ρ = some V ∧
      V.1.2.2 = H k1 V.1.1 + f V.1.2.1 ∧ V.1 ∉ V.2 ∧ V.1.2.1 ∉ logRands V.2 := by
  simp only [eFresh, Bool.and_eq_true] at h
  obtain ⟨V, hrun, hver, hpair⟩ := winEv_true H A Q k1 f s ρ h.1.1
  exact ⟨V, hrun, hver, hpair, by simpa [freshEv, hrun, freshOf] using h.2⟩

/-- Retagging the function at the forgery randomizer of a run (the identity off wins). -/
private def retag {KH M R T S : Type*} [Add T] [DecidableEq R] (H : KH → M → T)
    (A : MACForger M (R × T) S) (Q : ℕ) (s : S) (ρ : Fin Q → R) (k : KH × (R → T))
    (t : T) : R → T :=
  match runFullOpt H (A.forge s) Q k.1 k.2 ρ with
  | none => k.2
  | some V => Function.update k.2 V.1.2.1 t

/-- Retagging at a fresh forgery randomizer preserves the run. -/
private theorem runFullOpt_update_fresh {KH M R T S : Type*} [Add T] [DecidableEq R]
    (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ)
    (k1 : KH) (f : R → T) (s : S) (ρ : Fin Q → R)
    (V : (M × (R × T)) × List (M × (R × T)))
    (hrun : runFullOpt H (A.forge s) Q k1 f ρ = some V)
    (hfresh : V.1.2.1 ∉ logRands V.2) (t : T) :
    runFullOpt H (A.forge s) Q k1 (Function.update f V.1.2.1 t) ρ = some V := by
  have hagree : ∀ r' ∈ logRands V.2, f r' = Function.update f V.1.2.1 t r' := by
    intro r' hr'
    have hne : r' ≠ V.1.2.1 := by
      intro h
      rw [h] at hr'
      exact hfresh hr'
    exact (Function.update_of_ne hne t f).symm
  exact runFullOpt_update H (A.forge s) Q k1 f ρ V hrun _ hagree

/-- Counting fresh wins: retagging the fresh forgery randomizer is injective. -/
private theorem card_eFresh_mul_le {KH M R T S : Type*} [Fintype KH] [Fintype R]
    [DecidableEq R] [Fintype T] [AddCommGroup T] [DecidableEq T] [DecidableEq M]
    (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ) (s : S) (ρ : Fin Q → R) :
    (Finset.univ.filter fun k : KH × (R → T) => eFresh H A Q (k.1, k.2, s, ρ)).card *
      Fintype.card T ≤ Fintype.card (KH × (R → T)) := by
  rw [← Finset.card_univ (α := T), ← Finset.card_product,
    ← Finset.card_univ (α := KH × (R → T))]
  refine Finset.card_le_card_of_injOn
    (fun p : (KH × (R → T)) × T => (p.1.1, retag H A Q s ρ p.1 p.2))
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
  have key : ∀ (k1 : KH) (f : R → T) (t : T), eFresh H A Q (k1, f, s, ρ) = true →
      ∃ V, runFullOpt H (A.forge s) Q k1 (retag H A Q s ρ (k1, f) t) ρ = some V ∧
        t = retag H A Q s ρ (k1, f) t V.1.2.1 ∧
        f = Function.update (retag H A Q s ρ (k1, f) t) V.1.2.1 (V.1.2.2 - H k1 V.1.1) := by
    intro k1 f t hf
    obtain ⟨V, hrun, hver, -, hfresh⟩ := eFresh_true H A Q k1 f s ρ hf
    have hretag : retag H A Q s ρ (k1, f) t = Function.update f V.1.2.1 t := by
      simp only [retag, hrun]
    have hfr : V.1.2.2 - H k1 V.1.1 = f V.1.2.1 := by rw [hver]; abel
    rw [hretag]
    refine ⟨V, runFullOpt_update_fresh H A Q k1 f s ρ V hrun hfresh t, ?_, ?_⟩
    · rw [Function.update_self]
    · rw [Function.update_idem, hfr, Function.update_eq_self]
  rintro ⟨⟨k1, f⟩, t⟩ hf ⟨⟨k1', f'⟩, t'⟩ hf' heq
  simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and,
    Finset.coe_univ, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true] at hf hf' heq
  obtain ⟨V, hrun, ht, hfV⟩ := key k1 f t hf
  obtain ⟨V', hrun', ht', hfV'⟩ := key k1' f' t' hf'
  obtain ⟨rfl, hret⟩ := Prod.mk.inj heq
  rw [← hret] at hrun' ht' hfV'
  obtain rfl : V = V' := Option.some_inj.mp (hrun.symm.trans hrun')
  rw [hfV.trans hfV'.symm, ht.trans ht'.symm]

/-- The fresh-randomizer branch wins with probability at most `1 / |T|`. -/
private theorem winProb_branchPMF_eFresh_le {KH M R T S : Type*} [Fintype KH] [Nonempty KH]
    [Fintype R]
    [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] [DecidableEq T]
    [DecidableEq M] (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ) (s : S)
    (ρ : Fin Q → R) :
    winProb (branchPMF Q (eFresh H A Q) s ρ) ≤ 1 / Fintype.card T := by
  rw [winProb_branchPMF_eq]
  have hcard := card_eFresh_mul_le H A Q s ρ
  have hT : (0 : ℝ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
  have hK : (0 : ℝ) < Fintype.card (KH × (R → T)) := Nat.cast_pos.mpr
    Fintype.card_pos
  have heq : (1 : ℝ) / Fintype.card T * Fintype.card (KH × (R → T)) =
      Fintype.card (KH × (R → T)) / Fintype.card T := by
    rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]
  rw [div_le_iff₀ hK, heq, le_div_iff₀ hT]
  exact_mod_cast hcard

/-- A reused win gives a verifying fresh pair at a logged randomizer. -/
private theorem eReuse_true {KH M R T S : Type*} [Add T] [DecidableEq M] [DecidableEq R]
    [DecidableEq T] (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ)
    (k1 : KH) (f : R → T) (s : S) (ρ : Fin Q → R)
    (h : eReuse H A Q (k1, f, s, ρ) = true) :
    ∃ V, runFullOpt H (A.forge s) Q k1 f ρ = some V ∧
      V.1.2.2 = H k1 V.1.1 + f V.1.2.1 ∧ V.1 ∉ V.2 ∧ V.1.2.1 ∈ logRands V.2 := by
  simp only [eReuse, Bool.and_eq_true] at h
  obtain ⟨V, hrun, hver, hpair⟩ := winEv_true H A Q k1 f s ρ h.1.1
  exact ⟨V, hrun, hver, hpair, by simpa [freshEv, hrun, freshOf] using h.2⟩

/-- On an injective tape, the logged randomizers of a run are distinct. -/
private theorem nodup_logRands {KH M R T α : Type*} [Add T]
    (H : KH → M → T) (k1 : KH) (f : R → T)
    (c : OracleComp M (R × T) α) (pre : List (M × (R × T))) (n : ℕ)
    (ρ : Fin n → R) (V : α × List (M × (R × T)))
    (hrun : OracleComp.runTape (fun m r => (r, H k1 m + f r)) none
      (fun a _ _ => some a) (OracleComp.withLog pre c) n ρ = some V)
    (hinj : Function.Injective ρ) (hnodup : List.Nodup (logRands pre))
    (hdisj : ∀ r ∈ logRands pre, ∀ i : Fin n, ρ i ≠ r) :
    List.Nodup (logRands V.2) := by
  have hinv := runTape_withLog_invariant (fun m r => (r, H k1 m + f r))
    (fun l n ρ => Function.Injective ρ ∧ List.Nodup (logRands l) ∧
      ∀ r ∈ logRands l, ∀ i : Fin n, ρ i ≠ r) ?_ c pre n ρ V hrun ⟨hinj, hnodup, hdisj⟩
  · obtain ⟨_, _, -, h, -⟩ := hinv
    exact h
  · rintro pre n ρ m ⟨hinj, hnodup, hdisj⟩
    have hpre' : logRands (pre ++ [(m, (ρ 0, H k1 m + f (ρ 0)))]) =
        logRands pre ++ [ρ 0] := by
      simp [logRands]
    rw [hpre']
    refine ⟨fun i j hij => Fin.succ_inj.mp (hinj hij), ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
      intro r hr b hb
      rw [List.mem_singleton.mp hb]
      exact (hdisj r hr 0).symm
    · intro r hr i
      simp only [List.mem_append, List.mem_singleton] at hr
      cases hr with
      | inl hr => exact hdisj r hr i.succ
      | inr hr =>
          rw [hr]
          exact fun hcon => Fin.succ_ne_zero i (hinj hcon)

/-- Every logged answer satisfies the Carter–Wegman equation. -/
private theorem logged_answer {KH M R T α : Type*} [Add T]
    (H : KH → M → T) (k1 : KH) (f : R → T)
    (c : OracleComp M (R × T) α) (pre : List (M × (R × T))) (n : ℕ)
    (ρ : Fin n → R) (V : α × List (M × (R × T)))
    (hrun : OracleComp.runTape (fun m r => (r, H k1 m + f r)) none
      (fun a _ _ => some a) (OracleComp.withLog pre c) n ρ = some V)
    (hpre : ∀ x ∈ pre, x.2.2 = H k1 x.1 + f x.2.1) :
    ∀ x ∈ V.2, x.2.2 = H k1 x.1 + f x.2.1 := by
  have hinv := runTape_withLog_invariant (fun m r => (r, H k1 m + f r))
    (fun l _ _ => ∀ x ∈ l, x.2.2 = H k1 x.1 + f x.2.1) ?_ c pre n ρ V hrun hpre
  · obtain ⟨_, _, h⟩ := hinv
    exact h
  · intro pre _ ρ m hpre x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    cases hx with
    | inl hx => exact hpre x hx
    | inr hx => rw [hx]

/-- Folding updates over logged pairs preserves values off their randomizers. -/
private theorem fold_update_preserves {M R T : Type*} [DecidableEq R]
    (l : List (M × (R × T))) (c : (M × (R × T)) → T) :
    ∀ (g : R → T) (r : R) (_ : r ∉ List.map (fun x : M × (R × T) => x.2.1) l),
      (l.foldl (fun g x => Function.update g x.2.1 (c x)) g) r = g r := by
  induction l with
  | nil =>
      intro g r _
      rfl
  | cons y l ih =>
      intro g r hr
      simp only [List.map_cons, List.mem_cons] at hr
      have hne : r ≠ y.2.1 := fun h => hr (Or.inl h)
      have hr' : r ∉ List.map (fun x : M × (R × T) => x.2.1) l :=
        fun h => hr (Or.inr h)
      simp only [List.foldl_cons]
      rw [ih _ _ hr']
      exact Function.update_of_ne hne _ _

/-- Folding forced values over logged pairs sets each randomizer (needs distinctness). -/
private theorem fold_update_mem {M R T : Type*} [DecidableEq R]
    (l : List (M × (R × T))) (c : (M × (R × T)) → T) :
    ∀ (g : R → T) (_ : List.Nodup (List.map (fun x : M × (R × T) => x.2.1) l))
      (x : M × (R × T)) (_ : x ∈ l),
      (l.foldl (fun g x => Function.update g x.2.1 (c x)) g) x.2.1 = c x := by
  induction l with
  | nil =>
      intro g _ x hx
      cases hx
  | cons y l ih =>
      intro g hnd x hx
      simp only [List.mem_cons] at hx
      simp only [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hnotin, hnd⟩ := hnd
      cases hx with
      | inl hxy =>
          rw [hxy]
          simp only [List.foldl_cons]
          have h1 := fold_update_preserves l c (Function.update g y.2.1 (c y)) y.2.1
            hnotin
          rw [h1, Function.update_self]
      | inr hx =>
          simp only [List.foldl_cons]
          exact ih _ hnd x hx

/-- Functions matching a run's logged answers for a hash key. -/
private def matchesLog {KH M R T : Type*} [Add T] (H : KH → M → T) (k1 : KH)
    (V : (M × (R × T)) × List (M × (R × T))) (f : R → T) : Prop :=
  ∀ x ∈ V.2, H k1 x.1 + f x.2.1 = x.2.2

/-- Decidability of matching (classical). -/
private noncomputable instance decMatchesLog {KH M R T : Type*} [Add T]
    (H : KH → M → T) (k1 : KH) (V : (M × (R × T)) × List (M × (R × T))) :
    DecidablePred (matchesLog H k1 V) :=
  fun _ => Classical.propDecidable _

/-- Runs with a given output are exactly the functions matching its answers. -/
private theorem runFullOpt_eq_some_iff_matches {KH M R T S : Type*} [Add T]
    (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ) (s : S) (ρ : Fin Q → R)
    (V : (M × (R × T)) × List (M × (R × T)))
    (k1₀ : KH) (f₀ : R → T)
    (href : runFullOpt H (A.forge s) Q k1₀ f₀ ρ = some V)
    (k1 : KH) (f' : R → T) :
    runFullOpt H (A.forge s) Q k1 f' ρ = some V ↔ matchesLog H k1 V f' := by
  simp only [runFullOpt] at href ⊢
  constructor
  · intro hrun x hx
    exact (logged_answer H k1 f' (A.forge s) [] Q ρ V hrun (by simp) x hx).symm
  · intro hmatch
    refine runTape_withLog_congr H k1₀ k1 f₀ f' (A.forge s) [] Q ρ V href fun x hx => ?_
    rw [hmatch x hx, logged_answer H k1₀ f₀ (A.forge s) [] Q ρ V href (by simp) x hx]

/-- Reset a function at the logged randomizers so that it answers the log under the key `k1` when
the logged randomizers are distinct. -/
private def retarget {KH M R T : Type*} [DecidableEq R] [AddCommGroup T] (H : KH → M → T)
    (V : (M × (R × T)) × List (M × (R × T))) (k1 : KH) (g : R → T) : R → T :=
  V.2.foldl (fun g x => Function.update g x.2.1 (x.2.2 - H k1 x.1)) g

/-- A retargeted function matches the log under its key when the logged randomizers are
distinct. -/
private theorem matchesLog_retarget {KH M R T : Type*} [DecidableEq R] [AddCommGroup T]
    (H : KH → M → T) (V : (M × (R × T)) × List (M × (R × T)))
    (hnodup : List.Nodup (logRands V.2)) (k1 : KH) (g : R → T) :
    matchesLog H k1 V (retarget H V k1 g) := by
  intro x hx
  rw [retarget, fold_update_mem V.2 (fun x => x.2.2 - H k1 x.1) g hnodup x hx]
  abel

/-- Retargeting a function that matches the log to another key and back recovers it. -/
private theorem retarget_retarget {KH M R T : Type*} [DecidableEq R] [AddCommGroup T]
    (H : KH → M → T) (V : (M × (R × T)) × List (M × (R × T)))
    (hnodup : List.Nodup (logRands V.2)) (k1 k1' : KH) (g : R → T)
    (hg : matchesLog H k1 V g) :
    retarget H V k1 (retarget H V k1' g) = g := by
  funext r
  by_cases hr : r ∈ logRands V.2
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact add_left_cancel ((matchesLog_retarget H V hnodup k1 _ x hx).trans (hg x hx).symm)
  · exact (fold_update_preserves V.2 (fun x => x.2.2 - H k1 x.1) _ r hr).trans
      (fold_update_preserves V.2 (fun x => x.2.2 - H k1' x.1) g r hr)

/-- Fibers over different hash keys have equal size (retargeting answers). -/
private theorem fiber_card_eq {KH M R T : Type*} [Fintype R] [DecidableEq R]
    [Fintype T] [AddCommGroup T]
    (H : KH → M → T) (V : (M × (R × T)) × List (M × (R × T)))
    (hnodup : List.Nodup (logRands V.2)) (k1 k1' : KH) :
    (Finset.univ.filter (matchesLog H k1 V)).card =
      (Finset.univ.filter (matchesLog H k1' V)).card := by
  classical
  have hmaps (k : KH) (g : R → T) :
      retarget H V k g ∈ Finset.univ.filter (matchesLog H k V) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, matchesLog_retarget H V hnodup k g⟩
  exact Finset.card_nbij' (retarget H V k1') (retarget H V k1)
    (fun g _ => hmaps k1' g) (fun g _ => hmaps k1 g)
    (fun g hg => retarget_retarget H V hnodup k1 k1' g (Finset.mem_filter.mp hg).2)
    (fun g hg => retarget_retarget H V hnodup k1' k1 g (Finset.mem_filter.mp hg).2)

/-- If every first coordinate has exactly `c` second coordinates satisfying `D`, then the number
of pairs satisfying `D` whose first coordinate satisfies `C` is `c` times the number of elements
satisfying `C`. -/
private theorem card_filter_and_fst {α β : Type*} [Fintype α] [Fintype β] (C : α → Prop)
    (D : α × β → Prop) [DecidablePred C] [DecidablePred D] (c : ℕ)
    (hc : ∀ a, (Finset.univ.filter fun b => D (a, b)).card = c) :
    (Finset.univ.filter fun k : α × β => D k ∧ C k.1).card =
      (Finset.univ.filter C).card * c := by
  simp only [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_mul] at hc ⊢
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : C a <;> simp [ha, hc]

/-- On a good run, reuse-winning is the hash-difference equation. -/
private theorem eReuse_iff_hdiff {KH M R T S : Type*} [DecidableEq R] [AddCommGroup T]
    [DecidableEq T] [DecidableEq M]
    (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ) (s : S) (ρ : Fin Q → R)
    (hinj : Function.Injective ρ)
    (V' : (M × (R × T)) × List (M × (R × T)))
    (hreuse : V'.1.2.1 ∈ logRands V'.2) (hfreshpair : V'.1 ∉ V'.2)
    (xj : M × (R × T)) (hxjmem : xj ∈ V'.2) (hxjrand : xj.2.1 = V'.1.2.1)
    (k1 : KH) (f : R → T)
    (hrunV : runFullOpt H (A.forge s) Q k1 f ρ = some V') :
    eReuse H A Q (k1, f, s, ρ) = true ↔
      H k1 V'.1.1 - H k1 xj.1 = V'.1.2.2 - xj.2.2 := by
  have hbad : badEv Q (k1, f, s, ρ) = false := by simp [badEv, hinj]
  have hfr : freshOf V' = false := by simp [freshOf, hreuse]
  have hlog : xj.2.2 = H k1 xj.1 + f V'.1.2.1 := by
    rw [← hxjrand]
    exact logged_answer H k1 f (A.forge s) [] Q ρ V' hrunV (by simp) xj hxjmem
  simp only [eReuse, winEv, hrunV, winPred, freshEv, Bool.and_eq_true,
    decide_eq_true_eq]
  rw [hbad, hfr]
  simp only [Bool.not_false, and_true]
  rw [and_iff_left hfreshpair]
  constructor
  · intro hver
    calc H k1 V'.1.1 - H k1 xj.1
        = (H k1 V'.1.1 + f V'.1.2.1) - (H k1 xj.1 + f V'.1.2.1) := by abel
      _ = V'.1.2.2 - xj.2.2 := by rw [hver, hlog]
  · intro hdiff
    calc V'.1.2.2 = (H k1 V'.1.1 - H k1 xj.1) + xj.2.2 := by rw [hdiff]; abel
      _ = H k1 V'.1.1 + f V'.1.2.1 := by rw [hlog]; abel

/-- Reused wins with a given run are at most an `ε`-fraction of that run's fiber. -/
private theorem card_reuseFiber_le {KH M R T S : Type*} [Fintype KH] [Nonempty KH]
    [Fintype R] [DecidableEq R] [Fintype T] [AddCommGroup T] [DecidableEq T]
    [DecidableEq M] (H : KH → M → T) {ε : ℝ} (h : IsDifferenceUnpredictable H ε)
    (A : MACForger M (R × T) S) (Q : ℕ) (s : S) (ρ : Fin Q → R)
    (hinj : Function.Injective ρ)
    (V : Option ((M × (R × T)) × List (M × (R × T)))) :
    ((Finset.univ.filter fun k : KH × (R → T) =>
        runFullOpt H (A.forge s) Q k.1 k.2 ρ = V ∧
          eReuse H A Q (k.1, k.2, s, ρ)).card : ℝ)
      ≤ ε * (Finset.univ.filter fun k : KH × (R → T) =>
        runFullOpt H (A.forge s) Q k.1 k.2 ρ = V).card := by
  by_cases hwin : ∃ k : KH × (R → T), runFullOpt H (A.forge s) Q k.1 k.2 ρ = V ∧
      eReuse H A Q (k.1, k.2, s, ρ) = true
  · obtain ⟨⟨k1₀, f₀⟩, hrefV, hwin₀⟩ := hwin
    obtain ⟨V', hrun₀, -, hfreshpair, hreuse⟩ := eReuse_true H A Q k1₀ f₀ s ρ hwin₀
    obtain rfl : V = some V' := hrefV.symm.trans hrun₀
    have hnodup : List.Nodup (logRands V'.2) :=
      nodup_logRands H k1₀ f₀ (A.forge s) [] Q ρ V' hrun₀ hinj
        (by simp [logRands]) (by simp [logRands])
    obtain ⟨xj, hxjmem, hxjrand⟩ := List.mem_map.mp hreuse
    have hiff := eReuse_iff_hdiff H A Q s ρ hinj V' hreuse hfreshpair xj hxjmem hxjrand
    have hne : xj.1 ≠ V'.1.1 := by
      -- With the same message, the forgery would be the logged pair.
      intro hmeq
      have hδ := (hiff k1₀ f₀ hrun₀).mp hwin₀
      rw [hmeq, sub_self] at hδ
      have hpair : xj = V'.1 :=
        Prod.ext_iff.mpr ⟨hmeq, Prod.ext_iff.mpr ⟨hxjrand, (sub_eq_zero.mp hδ.symm).symm⟩⟩
      rw [hpair] at hxjmem
      exact hfreshpair hxjmem
    -- Distinct messages: count via the DUF bound and fiber sizes.
    have hDUF := h.2.2 xj.1 V'.1.1 hne (V'.1.2.2 - xj.2.2)
    have hDeq : differenceProbability H xj.1 V'.1.1 (V'.1.2.2 - xj.2.2) =
        (((Finset.univ.filter (fun k1 : KH =>
          H k1 V'.1.1 - H k1 xj.1 = V'.1.2.2 - xj.2.2)).card : ℝ) /
          Fintype.card KH) := by
      simp only [differenceProbability]
      congr 3
      ext k1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hDeq] at hDUF
    have hfib : ∀ k1 : KH, (Finset.univ.filter fun f : R → T =>
        runFullOpt H (A.forge s) Q k1 f ρ = some V').card =
        (Finset.univ.filter (matchesLog H k1₀ V')).card := by
      intro k1
      have hcongr : Finset.univ.filter (fun f : R → T =>
          runFullOpt H (A.forge s) Q k1 f ρ = some V') =
          Finset.univ.filter (matchesLog H k1 V') := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact runFullOpt_eq_some_iff_matches H A Q s ρ V' k1₀ f₀ hrun₀ k1 f
      rw [hcongr]
      exact fiber_card_eq H V' hnodup k1 k1₀
    have hWsum : (Finset.univ.filter (fun k : KH × (R → T) =>
        runFullOpt H (A.forge s) Q k.1 k.2 ρ = some V' ∧
          eReuse H A Q (k.1, k.2, s, ρ))).card =
        (Finset.univ.filter (fun k1 : KH =>
          H k1 V'.1.1 - H k1 xj.1 = V'.1.2.2 - xj.2.2)).card *
        (Finset.univ.filter (matchesLog H k1₀ V')).card := by
      rw [← card_filter_and_fst _
        (fun k : KH × (R → T) => runFullOpt H (A.forge s) Q k.1 k.2 ρ = some V') _ hfib]
      exact congrArg Finset.card (Finset.filter_congr fun k _ =>
        and_congr_right (hiff k.1 k.2))
    have hTsum : (Finset.univ.filter (fun k : KH × (R → T) =>
        runFullOpt H (A.forge s) Q k.1 k.2 ρ = some V')).card =
        Fintype.card KH *
        (Finset.univ.filter (matchesLog H k1₀ V')).card := by
      simpa using card_filter_and_fst (fun _ : KH => True)
        (fun k : KH × (R → T) => runFullOpt H (A.forge s) Q k.1 k.2 ρ = some V') _ hfib
    have hKpos : (0 : ℝ) < Fintype.card KH :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hDle : ((Finset.univ.filter (fun k1 : KH =>
        H k1 V'.1.1 - H k1 xj.1 = V'.1.2.2 - xj.2.2)).card : ℝ) ≤
        ε * Fintype.card KH :=
      (div_le_iff₀ hKpos).mp hDUF
    rw [hWsum, hTsum]
    push_cast
    refine le_trans
      (mul_le_mul_of_nonneg_right hDle (Nat.cast_nonneg _)) (le_of_eq ?_)
    ring
  · -- No reused win with this run.
    rw [Finset.filter_false_of_mem fun k _ hk => hwin ⟨k, hk⟩, Finset.card_empty,
      Nat.cast_zero]
    exact mul_nonneg h.2.1 (Nat.cast_nonneg _)

/-- The reused-randomizer branch wins with probability at most `ε`. -/
private theorem winProb_branchPMF_eReuse_le {KH M R T S : Type*} [Fintype KH] [Nonempty KH]
    [Fintype R]
    [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] [DecidableEq T]
    [DecidableEq M] (H : KH → M → T) {ε : ℝ} (h : IsDifferenceUnpredictable H ε)
    (A : MACForger M (R × T) S) (Q : ℕ) (s : S) (ρ : Fin Q → R) :
    winProb (branchPMF Q (eReuse H A Q) s ρ) ≤ ε := by
  rw [winProb_branchPMF_eq]
  by_cases hinj : Function.Injective ρ
  · -- Injective: partition wins by run.
    have hpart (W : Finset (KH × (R → T))) : (W.card : ℝ) =
        ∑ V ∈ Finset.univ.image (fun k : KH × (R → T) =>
          runFullOpt H (A.forge s) Q k.1 k.2 ρ),
        (({a ∈ W | runFullOpt H (A.forge s) Q a.1 a.2 ρ = V}).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise fun k _ => Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have hTpos : (0 : ℝ) < Fintype.card (KH × (R → T)) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_iff₀ hTpos, ← Finset.card_univ, hpart, hpart Finset.univ, Finset.mul_sum]
    refine Finset.sum_le_sum fun V _ => ?_
    simp only [Finset.filter_filter, and_comm (a := eReuse H A Q _ = true)]
    exact card_reuseFiber_le H h A Q s ρ hinj V
  · have hempty : Finset.univ.filter (fun k : KH × (R → T) =>
        eReuse H A Q (k.1, k.2, s, ρ)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro k _ hcon
      have hbad : badEv Q (k.1, k.2, s, ρ) = true := by simp [badEv, hinj]
      simp [eReuse, hbad] at hcon
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact h.2.1

/-- **Games 1 and 2 of the proof of Theorem 7.9** (Boneh and Shoup, Section 7.4, equations
(7.27)–(7.30), for an `ε`-DUF). Let `H` be an `ε`-DUF with digests in a finite abelian group `T`
and let `R` be a finite nonempty randomizer type. Against the Carter–Wegman MAC built from a
truly random function `f : R → T`, which is uniform and serves as its own key, every forger that
makes at most `Q` tagging queries, with any coins, outputs a strong forgery (Attack Game 6.1)
with probability at most `ε + Q² / (2 |R|) + 1 / |T|`. -/
theorem IsDifferenceUnpredictable.winProb_macStrongGame_carterWegman_randomFunction_le
    {KH M R T S : Type*} [Fintype KH] [Nonempty KH] [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype T] [AddCommGroup T] [DecidableEq T] [DecidableEq M] {H : KH → M → T} {ε : ℝ}
    (h : IsDifferenceUnpredictable H ε) (Q : ℕ) (A : MACForger M (R × T) S)
    (hA : A.QueryBounded Q) :
    winProb (macStrongGame (carterWegman H fun f : R → T => f) A) ≤
      ε + (Q : ℝ) ^ 2 / (2 * Fintype.card R) + 1 / Fintype.card T := by
  rw [macStrongGame_carterWegman_randomFunction_eq_map_winEv H Q A hA]
  have hsplit := split3 H A Q
  obtain ⟨sf, ρf, hfresh⟩ := exists_winProb_le_branchPMF A.coins Q (eFresh H A Q)
  obtain ⟨sr, ρr, hreuse⟩ := exists_winProb_le_branchPMF A.coins Q (eReuse H A Q)
  linarith [hsplit, hfresh.trans (winProb_branchPMF_eFresh_le H A Q sf ρf),
    hreuse.trans (winProb_branchPMF_eReuse_le H h A Q sr ρr),
    winProb_map_badEv_le (KH := KH) (R := R) (T := T) A.coins Q]

/-- **Security of the Carter–Wegman MAC** (Boneh and Shoup, Theorem 7.9, bound (7.24), with `ε`
in place of `DUFadv[B_H, H]`). Let `H` be an `ε`-DUF with digests in a finite abelian group `T`,
let `F` be a keyed function with a finite nonempty key type, from a finite nonempty
randomizer type `R` to `T`, and let `A` be a forger with uniform coins on a finite nonempty
type that makes at most `Q` tagging queries. Then
`A` outputs a strong forgery against the Carter–Wegman MAC built from `H` and `F` (Attack
Game 6.1) with probability at most `PRFadv[B_F, F] + ε + Q² / (2 |R|) + 1 / |T|`, where
`B_F = prfReduction H Q A.forge` is the PRF adversary of the proof. -/
theorem IsDifferenceUnpredictable.winProb_macStrongGame_carterWegman_le {KH KF M R T S : Type*}
    [Fintype KH] [Nonempty KH] [Fintype KF] [Nonempty KF] [Fintype R] [Nonempty R]
    [DecidableEq R] [Fintype T] [AddCommGroup T] [DecidableEq T] [DecidableEq M] [Fintype S]
    [Nonempty S] {H : KH → M → T} {ε : ℝ} (h : IsDifferenceUnpredictable H ε)
    (F : KF → R → T) (Q : ℕ) (A : MACForger M (R × T) S)
    (hcoins : A.coins = uniformOfFintype S) (hA : A.QueryBounded Q) :
    winProb (macStrongGame (carterWegman H F) A) ≤
      Cslib.Crypto.PRF.prfAdvantage F (prfReduction H Q A.forge) + ε +
        (Q : ℝ) ^ 2 / (2 * Fintype.card R) + 1 / Fintype.card T := by
  have hAdv := advantage_macStrongGame_carterWegman_eq_prfAdvantage H F Q A hcoins hA
  have h1 := IsDifferenceUnpredictable.winProb_macStrongGame_carterWegman_randomFunction_le h Q A hA
  simp only [advantage] at hAdv
  linarith [(abs_le.mp (le_of_eq hAdv)).2]

end Cslib.Crypto.CarterWegman
