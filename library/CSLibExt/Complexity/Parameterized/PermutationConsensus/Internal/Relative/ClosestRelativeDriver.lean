/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestRelativePrep
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestSizeLoop
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestLazyRelative

@[expose] public section

/-! # A single finite relative-search program -/

namespace Cslib.Complexity.ClosestRelativeDriver

open Equiv Equiv.Perm Function _root_.Turing Computability
open MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PermutationConsensus.ClosestSearch

/- A completed size trial returns the truth of this pure specification. The actual trial is
implemented by bounded lazy enumeration, not by materializing `permTables`. -/
def sizeAnswer {n : ℕ} (block : Bool) (r : ℕ) (qs : List (Perm (Fin n))) (k : ℕ) : Bool :=
  (permTables k).any (goodPattern block r qs)

lemma sizes_test_correct {n : ℕ} (b : Bool) (r : ℕ) (qs : List (Perm (Fin n))) :
    (if PermutationTwoRadiusFilter.passes qs r then
      (List.range' 0 (min n (2*r)+1)).any (sizeAnswer b r qs) else false) = solveRelative b r qs
        := by
  have hsize (k : ℕ) : sizeAnswer b r qs k = true ↔ ∃ a : Perm (Fin k), goodPattern b r qs a =
    true := by
    simp only [sizeAnswer,List.any_eq_true]
    exact ⟨fun ⟨a,_,ha⟩ => ⟨a,ha⟩,fun ⟨a,ha⟩ => ⟨a,mem_permTables a,ha⟩⟩
  have hpre : PermutationTwoRadiusFilter.passes qs r =
      (qs.all fun q => decide (executableMoveCount q ≤ 2*r)) := by
    simp [PermutationTwoRadiusFilter.passes,executableMoveCount_eq]
  rw [hpre]
  by_cases hp : (qs.all fun q => decide (executableMoveCount q ≤ 2*r)) = true
  · rw [ite_eq_left hp,solveRelative,hp,Bool.true_and]
    have hRange : ((List.range' 0 (min n (2*r)+1)).any (sizeAnswer b r qs)) = true ↔
        ∃ k ≤ min n (2*r), ∃ a : Perm (Fin k), goodPattern b r qs a = true := by
      rw [List.any_eq_true]
      simp only [List.mem_range'_1,Nat.zero_le,true_and,Nat.zero_add,Nat.lt_succ_iff,hsize]
    apply Bool.eq_iff_iff.mpr
    rw [hRange,List.any_eq_true]
    change (∃ k ≤ min n (2*r), ∃ a : Perm (Fin k), goodPattern b r qs a = true) ↔
      ∃ x ∈ slotPatterns n (2*r), goodPattern b r qs x.2 = true
    constructor
    · rintro ⟨k,hk,a,ha⟩
      exact ⟨⟨k,a⟩,(mem_slotPatterns_iff a).mpr ⟨hk.trans (min_le_left _ _),
        hk.trans (min_le_right _ _)⟩,ha⟩
    · rintro ⟨⟨k,a⟩,ha,h⟩
      have hh := (mem_slotPatterns_iff a).mp ha
      exact ⟨k,le_min hh.1 hh.2,a,h⟩
  · have h : (qs.all fun q => decide (executableMoveCount q ≤ 2*r)) = false :=
      Bool.eq_false_of_not_eq_true hp
    simp only [solveRelative,h,Bool.false_eq_true,ite_false,Bool.false_and]

/- Ready-to-run concrete size solver. The finite tape program is fixed; only the clock and the
proof that it finishes depend on trial data. -/
structure SizeSolver (block : Bool) (J A : Type) [DecidableEq J] where
  trial : ClosestSizeLoop.Trial J A
  cost : ℕ → ℕ → ℕ → ℕ
  run : ∀ {n : ℕ} (qs : List (Perm (Fin n))) (rad k : ℕ),
    (∀ q ∈ qs, moveCount q ≤ 2*rad) → k ≤ min n (2*rad) →
    let ctx := ClosestRelativePrep.sharedCtx (PermutationTwoRadiusFilter.family qs) n rad
    RunLe trial.prog (cost ctx.length rad k) ⟨some trial.entry,trial.initial,trial.input ctx k⟩
      ⟨some (trial.exit (sizeAnswer block rad qs k)),false,trial.input ctx k⟩

inductive K (J : Type) | prep (k : ClosestRelativePrep.K) | loop (k : ClosestSizeLoop.K J) |
  degree | output
  deriving DecidableEq, Fintype

inductive Lab (A : Type) | prep (l : ClosestRelativePrep.Lab) | loop (l : ClosestSizeLoop.Lab A)
  | emit (b : Bool) | done
  deriving DecidableEq, Fintype

section Run

variable {b : Bool} {J A : Type} [DecidableEq J] [DecidableEq A] (P : SizeSolver b J A)

def prepKey (k : ClosestRelativePrep.K) : K J :=
  if k = .context then .loop (.trial P.trial.context)
  else if k = ClosestRelativePrep.trialCount then .loop .fuel else .prep k

def prepEmb : SEmb (fun _ : ClosestRelativePrep.K => Bool) (fun _ : K J => Bool) where
  e := prepKey P
  inj u v he := by
    by_cases hu : u = .context <;> by_cases hv : v = .context <;>
      by_cases hu' : u = ClosestRelativePrep.trialCount <;>
      by_cases hv' : v = ClosestRelativePrep.trialCount <;> simp_all [prepKey]
  ι _ := Equiv.refl Bool

def loopEmb : SEmb (fun _ : ClosestSizeLoop.K J => Bool) (fun _ : K J => Bool) :=
  ⟨.loop,fun _ _ h => K.loop.inj h,fun _ => Equiv.refl Bool⟩

def prepLab : ClosestRelativePrep.Lab → Lab A
  | .ready => .loop .next
  | .reject => .emit false
  | l => .prep l

def loopLab : ClosestSizeLoop.Lab A → Lab A
  | .done b => .emit b
  | l => .loop l

def prog : Lab A → TM2.Stmt (fun _ : K J => Bool) (Lab A) Bool
  | .prep l => mapS (prepEmb P) prepLab (ClosestRelativePrep.prog b l)
  | .loop l => mapS loopEmb loopLab (ClosestSizeLoop.prog P.trial l)
  | .emit b => .push .output (fun _ => b) (.goto fun _ => .done)
  | .done => .halt

private lemma prep_embeds : Embeds (prepEmb P) prepLab (ClosestRelativePrep.prog b) (prog P) := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma loop_embeds : Embeds loopEmb loopLab (ClosestSizeLoop.prog P.trial) (prog P) := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

/- The two live inputs come directly from the raw decoder. The additional degree tape supplied by
validation is framed, since the relative-family reader derives its anchored degree. -/
def initial (bits : List Bool) (d n : ℕ) : K J → List Bool
  | .prep j => ClosestRelativePrep.initial bits d j
  | .degree => List.replicate n true
  | _ => []

/- The exact machine run: preprocess once, run only permitted sizes, and emit the pinned bit. -/
theorem run {n : ℕ} (p : Perm (Fin n)) (qs : List (Perm (Fin n))) (d t : ℕ)
    (ht : ∀ k ≤ min (n + 1) (2 * ClosestRelativePrep.rad b d),
      P.cost (ClosestRelativePrep.sharedCtx (PermutationRelativeFamily.resultBits b p qs) (n + 1)
        (ClosestRelativePrep.rad b d)).length (ClosestRelativePrep.rad b d) k ≤ t) :
    let input := PermutationRelativeFamily.familyBits (p::qs)
    let rs := ClosestRelativePrep.filterFamily b p qs
    let R := PermutationTwoRadiusFilter.family rs
    let r := ClosestRelativePrep.rad b d
    let k := min (n+1) (2*r)+1
    ∃ v S, RunLe (prog P) (ClosestRelativePrep.time b (n+1) input.length qs.length R.length d +
      ClosestSizeLoop.time k t + 1) ⟨some (.prep (.family .copy)),false,initial input d n⟩
      ⟨some .done,v,S⟩ ∧ S .output = [solveRelative b r rs] := by
  intro input rs R r k
  let pass := PermutationTwoRadiusFilter.passes rs r
  let I : K J → List Bool := initial input d n
  have hI : Agree (prepEmb P) (ClosestRelativePrep.initial input d) I := by
    intro j
    change I (prepKey P j) = ((ClosestRelativePrep.initial input d) j).map id
    rw [List.map_id]
    by_cases h : j=.context
    · subst j; rfl
    · by_cases hk : j=ClosestRelativePrep.trialCount
      · subst j; rfl
      · simp [prepKey,I,initial,h,hk]
  obtain ⟨w,S,hs,hReady⟩ := ClosestRelativePrep.run b p qs d false
  obtain ⟨T,hT,ha,hf⟩ := runLe_embed prepLab (prep_embeds P) hs hI
  have hOut : T .output = [] := by
    have hn (j : ClosestRelativePrep.K) : (prepEmb P).e j ≠ .output := by
      change prepKey P j ≠ .output
      by_cases h : j = .context <;> by_cases hk : j = ClosestRelativePrep.trialCount <;>
        simp [prepKey, h, hk]
    exact (hf .output hn).trans rfl
  have scope : (if pass then ((List.range' 0 k).any (sizeAnswer b r rs)) else false) =
    solveRelative b r rs :=
    sizes_test_correct b r rs
  change RunLe (prog P) _ _ ⟨some (prepLab (if pass then .ready else .reject)),w,T⟩ at hT
  cases hp : pass with
  | false =>
    rw [hp] at hT scope
    have hn : Run (prog P) 1 ⟨some (.emit false),w,T⟩
        ⟨some .done,w,update T .output [false]⟩ := by
      apply Run.single
      simp [prog,TM2.stepAux,hOut]
    refine ⟨w,update T .output [false],(hT.trans (hn.le le_rfl)).mono ?_,?_⟩
    · dsimp only [input,R,rs,r,k]; omega
    · simp [← scope]
  | true =>
    rw [hp] at hT scope
    obtain ⟨hctx,hfuel⟩ := hReady (show PermutationTwoRadiusFilter.passes rs r = true from hp)
    let ctx := ClosestRelativePrep.sharedCtx R (n+1) r
    have hTC : T (.loop (.trial P.trial.context)) = ctx := by
      have h0 := ha .context
      change T (.loop (.trial P.trial.context)) = (S .context).map id at h0
      simpa only [hctx,List.map_id] using h0
    have hTF : T (.loop .fuel) = List.replicate k true := by
      have h0 := ha ClosestRelativePrep.trialCount
      change T (.loop .fuel) = (S ClosestRelativePrep.trialCount).map id at h0
      simpa only [hfuel,List.map_id] using h0
    have hA : Agree loopEmb (ClosestSizeLoop.initial P.trial ctx k) T := by
      intro j
      change T (.loop j) = ((ClosestSizeLoop.initial P.trial ctx k) j).map id
      rw [List.map_id]
      cases j with
      | fuel => exact hTF
      | scratch =>
        rw [hf _ (by intro l; by_cases h : l=.context <;> by_cases hh :
          l=ClosestRelativePrep.trialCount <;>
          simp [prepEmb,prepKey,h,hh])]
        rfl
      | trial a =>
        by_cases h : a=P.trial.context
        · subst a
          simpa only [ClosestSizeLoop.initial,ClosestSizeLoop.st,ite_true] using hTC
        · rw [hf _ (by intro l; by_cases h' : l=.context <;> by_cases hh :
          l=ClosestRelativePrep.trialCount <;>
            simp [prepEmb,prepKey,h',hh,Ne.symm h])]
          simp [I,initial,ClosestSizeLoop.initial,ClosestSizeLoop.st,h,show encodeNat 0=[] from rfl]
    have hBound : ∀ q ∈ rs, moveCount q ≤ 2*r := by
      have h := hp
      simp only [pass,PermutationTwoRadiusFilter.passes,List.all_eq_true,decide_eq_true_eq] at h
      exact h
    have hTrials (i : ℕ) (hi : i < k) : RunLe P.trial.prog t
        ⟨some P.trial.entry,P.trial.initial,P.trial.input ctx i⟩
        ⟨some (P.trial.exit (sizeAnswer b r rs i)),false,P.trial.input ctx i⟩ := by
      have hi' : i ≤ min (n+1) (2*r) := Nat.lt_succ_iff.mp hi
      have hh := ht i hi'
      rw [ClosestRelativePrep.targetBits_eq] at hh
      exact (P.run rs r i hBound hi').mono hh
    have hLoop := ClosestSizeLoop.run P.trial ctx (sizeAnswer b r rs) k t w hTrials
    obtain ⟨U,hU,_,hUF⟩ := runLe_embed loopLab (loop_embeds P) hLoop hA
    have hO : U .output = [] := (hUF .output (by intro j h; cases h)).trans hOut
    have hn : Run (prog P) 1 ⟨some (.emit ((List.range' 0 k).any (sizeAnswer b r rs))),false,U⟩
        ⟨some .done,false,update U .output [(List.range' 0 k).any (sizeAnswer b r rs)]⟩ := by
      apply Run.single
      simp [prog,TM2.stepAux,hO]
    refine ⟨false,_,(hT.trans hU).trans (hn.le le_rfl),?_⟩
    rw [update_self]
    exact congrArg (fun q => [q]) (show (List.range' 0 k).any (sizeAnswer b r rs) = _ from scope)

end Run

end Cslib.Complexity.ClosestRelativeDriver
