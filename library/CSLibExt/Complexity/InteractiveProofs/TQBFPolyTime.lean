/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.InteractiveProofs.TQBFPolyTimeMsg
public import CSLibExt.Complexity.InteractiveProofs.TQBFPolyTimeRun

/-!
# Shamir's verifier for TQBF runs in polynomial time, and TQBF is in IP

* `isPolyTime_tqbfVdec`: the decision function `tqbfVdec` is polynomial-time. On an input that
  decodes to `(Q, φ)` it computes the well-formedness test (`wellFormedB_eq`) and folds
  `runStep` over the zipped unary operator codes, challenges and reply residues
  (`runFinal_foldl_runStep`); the reduced challenges, reply coefficients and claims are below the
  prime $p$, which is polynomial in the input length in value, so unary arithmetic suffices.
* `tqbfDec_mem_IP`: TQBF has interactive proofs (Shamir; Lund, Fortnow, Karloff and Nisan), from
  `tqbfDec_mem_IP_of_isPolyTime`, `isPolyTime_tqbfVmsg`, `isPolyTime_tqbfVdec` and the unary
  forms of the numbers of rounds and coins and of the cap (`isPolyTime_tqbfRounds`,
  `isPolyTime_tqbfCoins`, `isPolyTime_tqbfCap`).

Sources: A. Shamir, "IP = PSPACE", J. ACM 39 (1992), 869-877; S. Arora and B. Barak,
Computational Complexity: A Modern Approach, Cambridge University Press, 2009, Section 8.3.
-/

@[expose] public section

namespace Cslib.Complexity.TQBFProtocol

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory Cslib.Complexity.QBFArithmetization Cslib.Logic.LegacyPL
open Cslib.Complexity.Classes MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete

/-! ### Well-formedness -/

theorem count_le_of_drop (u : List Unit) (l : List (List Unit)) (j : ℕ) :
    (l.drop j).foldr (fun y n => n + if y.length = u.length then 1 else 0) 0 ≤ l.length := by
  rw [← count_eq_foldr]
  exact (List.count_le_length).trans (by simp)

theorem upoly_count {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]
    {l : α → List (List Unit)} {u : α → List Unit} (hl : IsPolyTime l) (hu : IsPolyTime u) :
    UPoly fun a => (l a).count (u a) := by
  have hite : UPoly fun q : α × List Unit × List Unit =>
      if q.2.2.length = (u q.1).length then 1 else 0 :=
    (UPoly.ite (isPolyTime_ueq (upoly_of_unit (isPolyTime_prod_snd.comp isPolyTime_prod_snd))
      (upoly_of_unit (isPolyTime_prod_fst.comp hu))) (upoly_const 1) (upoly_const 0)).congr
      (fun q => by simp)
  have hf : UPoly fun q : α × List Unit × List Unit =>
      q.2.1.length + if q.2.2.length = (u q.1).length then 1 else 0 :=
    (upoly_of_unit (isPolyTime_prod_snd.comp isPolyTime_prod_fst)).add hite
  exact (upoly_foldr_drop (f := fun a (y : List Unit) n =>
      n + if y.length = (u a).length then 1 else 0) (init := fun _ => 0)
    (b := fun a => (l a).length) hl hf (upoly_const 0) (upoly_length hl)
    (fun a j => count_le_of_drop (u a) (l a) j)).congr (fun a => (count_eq_foldr _ _).symm)

theorem isPolyTime_wellFormed : IsPolyTime fun i : TQBFInst => wellFormed i.1 i.2 := by
  have hm : UPoly fun i : TQBFInst => i.1.length := upoly_length isPolyTime_prod_fst
  have hcs : IsPolyTime fun i : TQBFInst =>
      i.1.map fun e => List.replicate (min e.2 i.1.length) () :=
    isPolyTime_map (l := fun i : TQBFInst => i.1)
      (g := fun i e => List.replicate (min e.2 i.1.length) ()) isPolyTime_prod_fst
      (upoly_min_nat (isPolyTime_prod_snd.comp isPolyTime_prod_snd)
        (UPoly.comp (f := fun i : TQBFInst => i.1.length) isPolyTime_prod_fst hm))
  have h1 := isPolyTime_all (p := fun (i : TQBFInst) (u : List Unit) =>
      decide (u.length < i.1.length)) hcs
    (isPolyTime_ult (upoly_of_unit isPolyTime_prod_snd)
      (UPoly.comp (f := fun i : TQBFInst => i.1.length) isPolyTime_prod_fst hm))
  have h2 := isPolyTime_all (p := fun (i : TQBFInst) (u : List Unit) =>
      decide ((i.1.map fun e => List.replicate (min e.2 i.1.length) ()).count u ≤ 1)) hcs
    (isPolyTime_ule (upoly_count (isPolyTime_prod_fst.comp hcs) isPolyTime_prod_snd)
      (upoly_const 1))
  have hin : IsPolyTime fun q : TQBFInst × CNFClause =>
      q.2.all fun l => decide (min l.1 q.1.1.length < q.1.1.length) :=
    isPolyTime_all (p := fun (q : TQBFInst × CNFClause) (l : ℕ × Bool) =>
        decide (min l.1 q.1.1.length < q.1.1.length)) isPolyTime_prod_snd
      (isPolyTime_ult (upoly_min_nat (isPolyTime_prod_snd.comp isPolyTime_prod_fst)
        (UPoly.comp (f := fun i : TQBFInst => i.1.length) (isPolyTime_prod_fst.comp
          isPolyTime_prod_fst)
          hm))
        (UPoly.comp (f := fun i : TQBFInst => i.1.length) (isPolyTime_prod_fst.comp
          isPolyTime_prod_fst)
          hm))
  have h3 := isPolyTime_all (l := fun i : TQBFInst => i.2) (p := fun (i : TQBFInst)
    (C : CNFClause) => C.all fun l => decide (min l.1 i.1.length < i.1.length)) isPolyTime_prod_snd
      hin
  exact isPolyTime_congr (isPolyTime_fun_and (isPolyTime_fun_and h1 h2) h3)
    (fun i => wellFormedB_eq i.1 i.2)

/-! ### The run -/

/-- **The verifier's context.** `TQBFInst × List Bool × List (List Bool)`: a decoded instance,
the coins and the transcript. -/
abbrev VCtx := TQBFInst × List Bool × List (List Bool)

/-- **States of the run.** `List (List Unit) × List Unit × Bool`: coordinates, claim and flag,
in unary. -/
abbrev RunState := List (List Unit) × List Unit × Bool

/-- **Rounds of the run.** `(Bool × Bool × List Unit) × List Unit × List (List Unit)`: operator
code, challenge and reply residues, in unary. -/
abbrev RunRound := (Bool × Bool × List Unit) × List Unit × List (List Unit)

/-- **The rounds of the run.** For the context $((Q, \varphi), c, t)$ with
$p$ = `tqbfPrime Q φ`, $L = |\mathrm{shamirOps}\ Q|$ and $d = \max(2, \mathrm{numLits}\ \varphi)$:
the zip of the operator codes of `shamirOps Q`, the challenges of $c$ and, for each round $i$,
the residues of the reply `t.getD (2 i + 1) []`, all in unary. -/
def runRounds (a : VCtx) : List RunRound :=
  List.zip ((shamirOps a.1.1).map (opCode a.1.1.length))
    (List.zip ((challenges (tqbfPrime a.1.1 a.1.2) (shamirOps a.1.1).length a.2.1).map
      fun r => List.replicate r ())
    (((List.range (shamirOps a.1.1).length).map fun i => a.2.2.getD (2 * i + 1) []).map
      fun w => (challenges (tqbfPrime a.1.1 a.1.2) (max 2 (numLits a.1.2) + 1) w).map
        fun r => List.replicate r ()))

/-- **The start of the run.** All coordinates `0`, the claim `1` and the flag `true`, in unary. -/
private def runStart (a : VCtx) : RunState := (List.replicate a.1.1.length [], [()], true)

private theorem hornerNat_le (p : ℕ) (hp : 0 < p) (cs : List ℕ) (t : ℕ) : hornerNat p cs t ≤ p := by
  cases cs with
  | nil => exact Nat.zero_le _
  | cons c cs => exact (Nat.mod_lt _ hp).le

/-- **Invariant of the run.** `m` coordinates and every number at most `p`. -/
private def RunInv (p m : ℕ) (st : RunState) : Prop :=
  st.1.length = m ∧ (∀ u ∈ st.1, u.length ≤ p) ∧ st.2.1.length ≤ p

private theorem runInv_runStep {p m : ℕ} (hp : 0 < p) {st : RunState} (h : RunInv p m st)
    (x : RunRound) (hx : x.2.1.length ≤ p) : RunInv p m (runStep p st x) := by
  obtain ⟨h1, h2, -⟩ := h
  refine ⟨by simp [runStep, h1], fun u hu => ?_, ?_⟩
  · rcases List.mem_or_eq_of_mem_set hu with hu | rfl
    · exact h2 u hu
    · exact hx
  · simp only [runStep, List.length_replicate]
    exact hornerNat_le p hp _ _

private theorem runInv_foldl {p m : ℕ} (hp : 0 < p) : ∀ (r : List RunRound) (st : RunState),
    RunInv p m st → (∀ x ∈ r, x.2.1.length ≤ p) → RunInv p m (r.foldl (runStep p) st)
  | [], _, h, _ => h
  | x :: r, st, h, hr => runInv_foldl hp r _ (runInv_runStep hp h x (hr x (by simp)))
      (fun y hy => hr y (by simp [hy]))

private theorem length_encode_runState_le {p m : ℕ} {st : RunState} (h : RunInv p m st) :
    (bitEncode st).length ≤ 2 * (m * (2 * p + 1)) + 2 * p + 3 := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases st with ⟨xs, c, ok⟩
  have h4 := length_encode_list_le xs p (fun u hu => by
    rw [length_encode_unit_list]; exact h2 u hu)
  simp only at h1 h3
  rw [h1] at h4
  simp only [encode_prod, encode_bool, List.length_append, length_delimit,
    length_encode_unit_list, List.length_singleton]
  omega

theorem challenge_le_of_mem_runRounds {a : VCtx} {x : RunRound} (hx : x ∈ runRounds a) :
    x.2.1.length ≤ tqbfPrime a.1.1 a.1.2 := by
  obtain ⟨-, hx⟩ := List.of_mem_zip hx
  obtain ⟨hr, -⟩ := List.of_mem_zip hx
  obtain ⟨r, hr, he⟩ := List.mem_map.1 hr
  rw [← he, List.length_replicate]
  have : NeZero (tqbfPrime a.1.1 a.1.2) := ⟨(tqbfPrime_pos _ _).ne'⟩
  exact (lt_of_mem_challenges hr).le

section run

theorem isPolyTime_runRounds : IsPolyTime runRounds := by
  have hQ : IsPolyTime fun a : VCtx => a.1.1 := isPolyTime_prod_fst.comp isPolyTime_prod_fst
  have hi : IsPolyTime fun a : VCtx => a.1 := isPolyTime_prod_fst
  have hp : UPoly fun a : VCtx => tqbfPrime a.1.1 a.1.2 :=
    UPoly.comp (f := fun i : TQBFInst => tqbfPrime i.1 i.2) hi upoly_tqbfPrime
  have hL : UPoly fun a : VCtx => (shamirOps a.1.1).length :=
    UPoly.comp (f := fun i : TQBFInst => (shamirOps i.1).length) hi upoly_rounds
  have hd : UPoly fun a : VCtx => max 2 (numLits a.1.2) :=
    UPoly.comp (f := fun i : TQBFInst => max 2 (numLits i.2)) hi upoly_degree
  have hops := isPolyTime_shamirOpsCode hQ (upoly_length hQ)
  have hrs := isPolyTime_challenges hp (fun a => tqbfPrime_pos _ _) hL
    (isPolyTime_prod_snd.comp isPolyTime_prod_fst)
  have hgs := isPolyTime_replyResidues hp (fun a => tqbfPrime_pos _ _) hd hL
    (isPolyTime_prod_snd.comp isPolyTime_prod_snd)
  exact isPolyTime_zip hops (isPolyTime_zip hrs hgs)

theorem isPolyTime_runStep {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]
    {p : α → ℕ} (hp : UPoly p) (hpos : ∀ a, 0 < p a) :
    IsPolyTime fun q : α × RunState × RunRound => runStep (p q.1) q.2.1 q.2.2 := by
  have hst : IsPolyTime fun q : α × RunState × RunRound => q.2.1 :=
    isPolyTime_prod_snd.comp isPolyTime_prod_fst
  have hx : IsPolyTime fun q : α × RunState × RunRound => q.2.2 :=
    isPolyTime_prod_snd.comp isPolyTime_prod_snd
  have hxs : IsPolyTime fun q : α × RunState × RunRound => q.2.1.1 := hst.comp isPolyTime_prod_fst
  have hc : IsPolyTime fun q : α × RunState × RunRound => q.2.1.2.1 :=
    (hst.comp isPolyTime_prod_snd).comp isPolyTime_prod_fst
  have hok : IsPolyTime fun q : α × RunState × RunRound => q.2.1.2.2 :=
    (hst.comp isPolyTime_prod_snd).comp isPolyTime_prod_snd
  have hop : IsPolyTime fun q : α × RunState × RunRound => q.2.2.1 := hx.comp isPolyTime_prod_fst
  have hv : IsPolyTime fun q : α × RunState × RunRound => q.2.2.1.2.2 :=
    (hop.comp isPolyTime_prod_snd).comp isPolyTime_prod_snd
  have hr : IsPolyTime fun q : α × RunState × RunRound => q.2.2.2.1 :=
    (hx.comp isPolyTime_prod_snd).comp isPolyTime_prod_fst
  have hg : IsPolyTime fun q : α × RunState × RunRound => q.2.2.2.2 :=
    (hx.comp isPolyTime_prod_snd).comp isPolyTime_prod_snd
  have hp' : UPoly fun q : α × RunState × RunRound => p q.1 := UPoly.comp isPolyTime_prod_fst hp
  have hpos' : ∀ q : α × RunState × RunRound, 0 < p q.1 := fun q => hpos q.1
  have hh : ∀ {t : α × RunState × RunRound → ℕ}, UPoly t →
      UPoly fun q : α × RunState × RunRound =>
        hornerNat (p q.1) (q.2.2.2.2.map List.length) (t q) :=
    fun ht => upoly_hornerNat hp' hpos' ht hg
  have hred := upoly_reduceU hp' (hop.comp isPolyTime_prod_fst)
    ((hop.comp isPolyTime_prod_snd).comp isPolyTime_prod_fst)
    (upoly_of_unit (isPolyTime_getD hxs hv (isPolyTime_fun_const [])))
    (hh (upoly_const 1)) (hh (upoly_const 0))
  exact isPolyTime_fun_pair (isPolyTime_set hxs hv hr) (isPolyTime_fun_pair
    (hh (upoly_of_unit hr)) (isPolyTime_fun_and hok (isPolyTime_ueq ((upoly_of_unit hc).mod hp')
      (hred.mod hp'))))

/-- **The run is polynomial-time.** The map sending a context $((Q, \varphi), c, t)$ to the final
test `runFinal` of folding `runStep` with $p$ = `tqbfPrime Q φ` over `runRounds` from `runStart`
is polynomial-time. -/
private theorem isPolyTime_runFinal_runRounds :
    IsPolyTime fun a : VCtx =>
      runFinal (tqbfPrime a.1.1 a.1.2) a.1.2 ((runRounds a).foldl
        (runStep (tqbfPrime a.1.1 a.1.2)) (runStart a)) := by
  have hi : IsPolyTime fun a : VCtx => a.1 := isPolyTime_prod_fst
  have hp : UPoly fun a : VCtx => tqbfPrime a.1.1 a.1.2 :=
    UPoly.comp (f := fun i : TQBFInst => tqbfPrime i.1 i.2) hi upoly_tqbfPrime
  have hpos : ∀ a : VCtx, 0 < tqbfPrime a.1.1 a.1.2 := fun a => tqbfPrime_pos _ _
  have hm : UPoly fun a : VCtx => a.1.1.length :=
    upoly_length (isPolyTime_prod_fst.comp isPolyTime_prod_fst)
  obtain ⟨qp, hqp⟩ := hp.length_bound
  obtain ⟨qm, hqm⟩ := hm.length_bound
  have hstart : IsPolyTime runStart :=
    isPolyTime_fun_pair (isPolyTime_congr (isPolyTime_map (g := fun _ (_ : Unit) =>
      ([] : List Unit)) hm (isPolyTime_fun_const [])) (fun a => by simp))
      (isPolyTime_fun_const ([()], true))
  have hfold := isPolyTime_foldl (l := runRounds) (init := runStart)
    (step := fun a st x => runStep (tqbfPrime a.1.1 a.1.2) st x) isPolyTime_runRounds hstart
    (isPolyTime_runStep hp hpos)
    (Polynomial.C 2 * (qm * (Polynomial.C 2 * qp + Polynomial.C 1)) + Polynomial.C 2 * qp +
      Polynomial.C 3) (fun a k => by
        have hinv := runInv_foldl (m := a.1.1.length) (hpos a) ((runRounds a).take k)
          (runStart a) ⟨by simp [runStart], fun u hu => by
            simp only [runStart, List.mem_replicate] at hu
            rw [hu.2]
            exact Nat.zero_le _, hpos a⟩
          (fun x hx => challenge_le_of_mem_runRounds (List.mem_of_mem_take hx))
        refine (length_encode_runState_le hinv).trans ?_
        have e1 := Nat.mul_le_mul (hqm a) (show 2 * tqbfPrime a.1.1 a.1.2 + 1 ≤
          2 * qp.eval (bitEncode a).length + 1 by have := hqp a; omega)
        have e2 := hqp a
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega)
  have hfin : IsPolyTime fun q : VCtx × RunState =>
      runFinal (tqbfPrime q.1.1.1 q.1.1.2) q.1.1.2 q.2 :=
    isPolyTime_fun_and (isPolyTime_prod_snd.comp (isPolyTime_prod_snd.comp isPolyTime_prod_snd))
      (isPolyTime_ueq ((upoly_of_unit ((isPolyTime_prod_snd.comp isPolyTime_prod_snd).comp
        isPolyTime_prod_fst)).mod (UPoly.comp isPolyTime_prod_fst hp))
        ((upoly_cnfNat (UPoly.comp isPolyTime_prod_fst hp) (fun q => hpos q.1)
          (isPolyTime_prod_snd.comp isPolyTime_prod_fst) ((isPolyTime_prod_fst.comp
            isPolyTime_prod_fst).comp
            isPolyTime_prod_snd)).mod (UPoly.comp isPolyTime_prod_fst hp)))
  exact (isPolyTime_fun_pair isPolyTime_fun_id hfold).comp hfin

private theorem runFinal_runRounds (a : VCtx) :
    runFinal (tqbfPrime a.1.1 a.1.2) a.1.2 ((runRounds a).foldl
      (runStep (tqbfPrime a.1.1 a.1.2)) (runStart a)) =
    runNat (tqbfPrime a.1.1 a.1.2) a.1.2 (shamirOps a.1.1) (List.replicate a.1.1.length 0) 1
      (challenges (tqbfPrime a.1.1 a.1.2) (shamirOps a.1.1).length a.2.1)
      (replies (tqbfPrime a.1.1 a.1.2) (max 2 (numLits a.1.2)) (shamirOps a.1.1).length a.2.2) := by
  have h := runFinal_foldl_runStep (tqbfPrime a.1.1 a.1.2) a.1.2 (shamirOps a.1.1)
    (List.replicate a.1.1.length 0) 1 true
    (challenges (tqbfPrime a.1.1 a.1.2) (shamirOps a.1.1).length a.2.1)
    (replies (tqbfPrime a.1.1 a.1.2) (max 2 (numLits a.1.2)) (shamirOps a.1.1).length a.2.2)
    (length_challenges _ _ _) (by simp [replies])
  rw [Bool.true_and] at h
  have hr : runRounds a = List.zip ((shamirOps a.1.1).map
      (opCode (List.replicate a.1.1.length 0).length)) (List.zip
      ((challenges (tqbfPrime a.1.1 a.1.2) (shamirOps a.1.1).length a.2.1).map
        fun r => List.replicate r ())
      ((replies (tqbfPrime a.1.1 a.1.2) (max 2 (numLits a.1.2)) (shamirOps a.1.1).length
        a.2.2).map fun g => (g.map (· % tqbfPrime a.1.1 a.1.2)).map
          fun r => List.replicate r ())) := by
    simp [runRounds, replies, challenges, List.map_map, Function.comp_def]
  have hs : runStart a = ((List.replicate a.1.1.length 0).map fun r => List.replicate r (),
      List.replicate 1 (), true) := by
    simp [runStart]
  rw [hr, hs]
  exact h

end run

/-! ### The decision -/

private theorem tqbfVdec_eq_ite (inp : List Bool × List Bool × List (List Bool)) :
    tqbfVdec inp = if (bitDecode (α := TQBFInst) inp.1).isSome then
      (wellFormed (decodeD (α := TQBFInst) inp.1).1 (decodeD (α := TQBFInst) inp.1).2 &&
        runFinal (tqbfPrime (decodeD (α := TQBFInst) inp.1).1 (decodeD (α := TQBFInst) inp.1).2)
          (decodeD (α := TQBFInst) inp.1).2
          ((runRounds (decodeD (α := TQBFInst) inp.1, inp.2.1, inp.2.2)).foldl
            (runStep (tqbfPrime (decodeD (α := TQBFInst) inp.1).1
              (decodeD (α := TQBFInst) inp.1).2))
            (runStart (decodeD (α := TQBFInst) inp.1, inp.2.1, inp.2.2))))
      else false := by
  rcases inp with ⟨x, coins, t⟩
  rcases h : bitDecode (α := TQBFInst) x with _ | ⟨Q, φ⟩
  · simp [tqbfVdec, vdecCore, h]
  · simp only [h, Option.isSome_some, ↓reduceIte, decodeD, Option.getD_some]
    have hrun := runFinal_runRounds ((Q, φ), coins, t)
    simp only at hrun
    rw [hrun]
    simp [tqbfVdec, vdecCore, h]

/-- **The verifier's decision function is polynomial-time.** -/
theorem isPolyTime_tqbfVdec : IsPolyTime tqbfVdec := by
  have hD : IsPolyTime fun inp : List Bool × List Bool × List (List Bool) =>
      decodeD (α := TQBFInst) inp.1 := isPolyTime_prod_fst.comp PolyDecode.isPolyTime_decodeD
  have hv : IsPolyTime fun inp : List Bool × List Bool × List (List Bool) =>
      (bitDecode (α := TQBFInst) inp.1).isSome :=
    isPolyTime_prod_fst.comp PolyDecode.isPolyTime_isSome
  have hctx : IsPolyTime fun inp : List Bool × List Bool × List (List Bool) =>
      ((decodeD (α := TQBFInst) inp.1, inp.2.1, inp.2.2) : VCtx) :=
    isPolyTime_fun_pair hD isPolyTime_prod_snd
  exact isPolyTime_congr (isPolyTime_fun_ite hv (isPolyTime_fun_and
    (hD.comp isPolyTime_wellFormed) (hctx.comp isPolyTime_runFinal_runRounds))
    (isPolyTime_fun_const false)) (fun inp => (tqbfVdec_eq_ite inp).symm)

/-! ### TQBF is in IP -/

/-- **TQBF has interactive proofs** (Shamir; Lund, Fortnow, Karloff and Nisan): the decision
problem TQBF is in IP. -/
theorem tqbfDec_mem_IP : tqbfDec ∈ IP :=
  tqbfDec_mem_IP_of_isPolyTime isPolyTime_tqbfVmsg isPolyTime_tqbfVdec isPolyTime_tqbfRounds
    isPolyTime_tqbfCoins isPolyTime_tqbfCap

end Cslib.Complexity.TQBFProtocol
