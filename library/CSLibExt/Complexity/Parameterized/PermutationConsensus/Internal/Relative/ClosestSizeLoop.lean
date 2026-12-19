/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Sequentially test the permitted pattern sizes -/

namespace Cslib.Complexity.ClosestSizeLoop

open Function _root_.Turing Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding

/- A size-specific search consumes the description logically, and returns with the three input
words restored. Keeping this as an interface permits one finite outer loop in both metrics. -/
structure Trial (J A : Type) [DecidableEq J] where
  context : J
  binary : J
  unary : J
  cb : context ≠ binary
  cu : context ≠ unary
  bu : binary ≠ unary
  entry : A
  exit : Bool → A
  initial : Bool
  exits : exit true ≠ exit false
  prog : A → TM2.Stmt (fun _ : J => Bool) A Bool
  halt_exit : ∀ b, prog (exit b) = .halt

/- All other trial stacks are initially empty. -/
def Trial.input {J A : Type} [DecidableEq J] (P : Trial J A) (ctx : List Bool) (i : ℕ) :
    J → List Bool := fun j =>
  if j=P.context then ctx else if j=P.binary then encodeNat i else
    if j=P.unary then List.replicate i true else []

inductive K (J : Type) | fuel | scratch | trial (j : J)
  deriving DecidableEq, Fintype

inductive Lab (A : Type) | next | call (a : A) | advance | inc | back | clean (b : Bool) | done (b
  : Bool)
  deriving DecidableEq, Fintype

section Loop

variable {J A : Type} [DecidableEq J] (P : Trial J A)

def emb : SEmb (fun _ : J => Bool) (fun _ : K J => Bool) :=
  ⟨.trial,fun _ _ h => K.trial.inj h,fun _ => Equiv.refl Bool⟩

variable [DecidableEq A]

-- We only need different exit labels when their verdict is different.
def redirect (a : A) : Lab A :=
  if a=P.exit true then .clean true else if a=P.exit false then .advance else .call a

def prog : Lab A → TM2.Stmt (fun _ : K J => Bool) (Lab A) Bool
  | .next => .peek .fuel (fun _ z => z.isSome) <| .branch id
      (.pop .fuel (fun v _ => v) <| .load (fun _ => P.initial) <| .goto fun _ => redirect P P.entry)
      (.goto fun _ => .clean false)
  | .call a => mapS emb (redirect P) (P.prog a)
  | .advance => .push (.trial P.unary) (fun _ => true) <| .goto fun _ => .inc
  | .inc => ClosestBinarySucc.carry (.trial P.binary) .scratch .inc .back
  | .back => moveB .scratch (.trial P.binary) some id .back .next
  | .clean b => cleanS [.fuel,.trial P.binary,.trial P.unary] (.clean b) (.done b)
  | .done _ => .halt

private lemma embeds_trial : Embeds (emb (J := J)) (redirect P) P.prog (prog P) := by
  intro a
  by_cases hp : a=P.exit true
  · exact Or.inr (hp.symm ▸ P.halt_exit true)
  · by_cases hn : a=P.exit false
    · exact Or.inr (hn.symm ▸ P.halt_exit false)
    · left
      simp only [redirect,ite_eq_right hp,ite_eq_right hn,prog]

/- Shared input and current loop position, with the private increment scratch empty. -/
def st (ctx : List Bool) (i j f : ℕ) : K J → List Bool
  | .fuel => List.replicate f true
  | .scratch => []
  | .trial k => if k=P.context then ctx else if k=P.binary then encodeNat i else
    if k=P.unary then List.replicate j true else []

def initial (ctx : List Bool) (count : ℕ) : K J → List Bool := st P ctx 0 0 count

def result (ctx : List Bool) : K J → List Bool := st P ctx 0 0 0

private lemma trial_run (ctx : List Bool) (i f : ℕ) (X : ℕ) (b : Bool)
    (hr : RunLe P.prog X ⟨some P.entry, P.initial, P.input ctx i⟩
      ⟨some (P.exit b), false, P.input ctx i⟩) :
    RunLe (prog P) X ⟨some (redirect P P.entry),P.initial,st P ctx i i f⟩
      ⟨some (redirect P (P.exit b)),false,st P ctx i i f⟩ := by
  have hS : Agree emb (P.input ctx i) (st P ctx i i f) := by
    intro j
    exact (List.map_id _).symm
  exact ClosestValidityTools.embed_to (embeds_trial P) hr hS hS (fun _ _ => rfl)

private lemma finish_run (ctx : List Bool) (i f B : ℕ) (b v : Bool) (hi : i ≤ B) (hf : f ≤ B) :
    RunLe (prog P) (B+1) ⟨some (.clean b),v,st P ctx i i f⟩
      ⟨some (.done b),false,result P ctx⟩ := by
  let S := st P ctx i i f
  let ks := [K.fuel,K.trial P.binary,K.trial P.unary]
  have hKeys : ks.Nodup := by simp [ks,P.bu]
  have hLen (k : K J) (hk : k∈ks) : (S k).length ≤ B := by
    simp only [ks,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl
    · simpa only [S,st,List.length_replicate] using hf
    · simp only [S,st,ite_eq_right P.cb.symm,ite_true,
      MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hi
    · simpa only [S,st,ite_eq_right P.cu.symm,ite_eq_right P.bu.symm,ite_true,
      List.length_replicate] using hi
  have hr := MetaMathlibExt.TM2Program.clean_run (M := prog P) (self := .clean b) (next := .done b)
    (ks := ks) rfl hKeys B v S hLen
  have he : (fun k => if k∈ks then [] else S k) = result P ctx := by
    funext k
    cases k with
    | fuel | scratch => simp [result,st,ks,S]
    | trial j =>
      by_cases hc : j=P.context
      · subst j
        simp [ks,S,st,result,P.cb,P.cu]
      · by_cases hb : j=P.binary
        · subst j
          simp [ks,S,st,result,P.cb.symm,show encodeNat 0=[] from rfl]
        · by_cases hu : j=P.unary
          · subst j
            simp [ks,S,st,result,P.cu.symm,P.bu.symm]
          · simp [ks,S,st,result,hc,hb,hu]
  rwa [he] at hr

private lemma advance_run (ctx : List Bool) (i f : ℕ) (v : Bool) :
    ∃ w, RunLe (prog P) (2*i.size+3) ⟨some .advance,v,st P ctx i i f⟩
      ⟨some .next,w,st P ctx (i+1) (i+1) f⟩ := by
  let S := st P ctx i i f
  let T := st P ctx i (i+1) f
  have hd : Run (prog P) 1 ⟨some .advance,v,S⟩ ⟨some .inc,v,T⟩ := by
    apply Run.single
    change (⟨some .inc,v,update S (.trial P.unary) (true::S (.trial P.unary))⟩ :
      TM2.Cfg (fun _ : K J => Bool) (Lab A) Bool) = ⟨some .inc,v,T⟩
    congr 1
    funext k
    cases k with
    | fuel | scratch => rfl
    | trial j =>
      by_cases hu : j=P.unary
      · subst j
        simp [S,T,st,P.cu.symm,P.bu.symm,List.replicate_succ]
      · simp [S,T,st,hu]
  obtain ⟨w,hr⟩ := ClosestBinarySucc.run_encodeNat (M := prog P) (a := K.trial P.binary) (t :=
    K.scratch)
    (self := .inc) (back := .back) (next := .next) rfl rfl (by intro h; cases h) T v rfl i
    (by simp [T,st,P.cb.symm])
  have he : update T (.trial P.binary) (encodeNat (i+1)) = st P ctx (i+1) (i+1) f := by
    funext k
    cases k with
    | fuel | scratch => rfl
    | trial j =>
      by_cases hb : j=P.binary
      · subst j; simp [st,P.cb.symm]
      · simp [T,st,hb]
  rw [he] at hr
  exact ⟨w,((hd.le le_rfl).trans hr).mono (by omega)⟩

private lemma open_trial (ctx : List Bool) (i f : ℕ) (v : Bool) :
    Run (prog P) 1 ⟨some .next,v,st P ctx i i (f+1)⟩
      ⟨some (redirect P P.entry),P.initial,st P ctx i i f⟩ := by
  apply Run.single
  change (⟨some (redirect P P.entry),P.initial,
      update (st P ctx i i (f+1)) .fuel (List.replicate f true)⟩ :
    TM2.Cfg (fun _ : K J => Bool) (Lab A) Bool) =
      ⟨some (redirect P P.entry),P.initial,st P ctx i i f⟩
  congr 1
  funext k
  cases k <;> rfl

private lemma scan_run (ctx : List Bool) (test : ℕ → Bool) (B t : ℕ)
    (hTrial : ∀ i < B, RunLe P.prog t ⟨some P.entry, P.initial, P.input ctx i⟩
      ⟨some (P.exit (test i)), false, P.input ctx i⟩) :
    ∀ (f i : ℕ) (v : Bool), i+f≤B →
    RunLe (prog P) (f*(t+2*B+5)+B+2)
      ⟨some .next,v,st P ctx i i f⟩
      ⟨some (.done ((List.range' i f).any test)),false,result P ctx⟩ := by
  intro f
  induction f with
  | zero =>
    intro i v h
    have h0 : Run (prog P) 1 ⟨some .next,v,st P ctx i i 0⟩
        ⟨some (.clean false),false,st P ctx i i 0⟩ := Run.single rfl
    have h1 := finish_run P ctx i 0 B false false (by omega) (Nat.zero_le _)
    exact ((h0.le le_rfl).trans h1).mono (by omega)
  | succ f ih =>
    intro i v hb
    have h0 := open_trial P ctx i f v
    have h1 := trial_run P ctx i f t (test i) (hTrial i (by omega))
    rw [List.range'_succ,List.any_cons]
    by_cases hy : test i = true
    · rw [hy] at h1 ⊢
      have hE : redirect P (P.exit true) = .clean true := by simp [redirect]
      rw [hE] at h1
      have h2 := finish_run P ctx i f B true false (by omega) (by omega)
      exact (((h0.le le_rfl).trans h1).trans h2).mono (by
        simp only [Nat.add_mul,Nat.one_mul]
        omega)
    · have hN : test i = false := Bool.eq_false_of_not_eq_true hy
      rw [hN] at h1 ⊢
      have hE : redirect P (P.exit false) = .advance := by simp [redirect,P.exits.symm]
      rw [hE] at h1
      obtain ⟨u,h2⟩ := advance_run P ctx i f false
      have h3 := ih (i+1) u (by omega)
      have hsize : i.size ≤ B := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
      exact ((((h0.le le_rfl).trans h1).trans h2).trans h3).mono (by
        simp only [Nat.add_mul,Nat.one_mul]
        omega)

/- Uniform outer loop bound, given a uniform bound for an individual size trial. -/
def time (count trialTime : ℕ) : ℕ := count*(trialTime+2*count+5)+count+2

/- Test sizes `0,…,count-1` in order, stopping immediately on success. The context is preserved
and every private stack is empty at either exit. -/
theorem run (ctx : List Bool) (test : ℕ → Bool) (count t : ℕ) (v : Bool)
    (hTrial : ∀ i < count, RunLe P.prog t ⟨some P.entry, P.initial, P.input ctx i⟩
      ⟨some (P.exit (test i)), false, P.input ctx i⟩) :
    RunLe (prog P) (time count t) ⟨some .next,v,initial P ctx count⟩
      ⟨some (.done ((List.range' 0 count).any test)),false,result P ctx⟩ :=
  scan_run P ctx test count t hTrial count 0 v (by omega)

end Loop

end Cslib.Complexity.ClosestSizeLoop
