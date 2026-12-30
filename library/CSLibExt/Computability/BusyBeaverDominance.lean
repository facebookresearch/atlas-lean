/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.TuringMachine.PostTuringMachine
import MathlibExt.Computability.BinaryNatEncoding
import MathlibExt.Computability.TuringMachine.Recursive.ToTM2
import MathlibExt.Computability.TuringMachine.Translation.TM0Restrict

/-!
# Busy Beaver dominance

Run a fixed machine computing `2 ^ f n` on a binary description of `n`. The main stack
then has more than `f n` symbols. In the single-tape simulation, each occupies a nonblank
cell, hence contributes at least one `true` bit after binary encoding. The finite control
is independent of `n`; only the states used to write the input depend on it.
-/

@[expose] public section

namespace Cslib.BusyBeaver

open Turing

/-! ### A blank-tape simulator for binary Post machines -/

private def digit (b : Bool) : Fin 2 := if b then 1 else 0

-- Mathlib keeps its tape centred on the head, rather than using absolute addresses.
private def Visits {n : ℕ} (M : Machine n) (q : Option (Fin n)) (T : Tape Bool) : Prop :=
  ∃ t, (run M t).state = q ∧ ∀ i : ℤ, (run M t).tape ((run M t).head + i) = digit (T.nth i)

private def table {n : ℕ} {Q : Type} (e : Q ≃ Fin n)
    (δ : Q → Bool → Bool × Dir × Option Q) : Machine n := fun q a ↦
  let (b, d, r) := δ (e.symm q) (decide (a = 1))
  (digit b, match d with | .left => .left | .right => .right, r.map e)

private theorem visits_step {n : ℕ} {Q : Type} {e : Q ≃ Fin n}
    {δ : Q → Bool → Bool × Dir × Option Q} {q : Q} {T : Tape Bool}
    (h : Visits (table e δ) (some (e q)) T) {b : Bool} {d : Dir} {r : Option Q}
    (hs : δ q T.head = (b, d, r)) :
    Visits (table e δ) (r.map e) ((T.write b).move d) := by
  obtain ⟨t, ht, hT⟩ := h
  have read := hT 0
  rw [add_zero, Tape.nth_zero] at read
  have hd : decide (digit T.head = 1) = T.head := by cases T.head <;> simp [digit]
  refine ⟨t + 1, ?_⟩
  rw [run_succ, step_of_state_some _ ht, read]
  simp only [table, Equiv.symm_apply_apply, hd, hs]
  refine ⟨trivial, fun i ↦ ?_⟩
  cases d <;> simp only [Move.shift, add_assoc, Function.update_apply, add_eq_left,
    Tape.move_left_nth, Tape.move_right_nth, Tape.write_nth, sub_eq_add_neg,
    add_comm (-1 : ℤ) i, add_comm (1 : ℤ) i, hT, apply_ite digit]

private theorem count_le_card (l : List Bool) (p : ℤ) (s : Finset ℤ)
    (h : ∀ i : ℕ, l.getI i = true → p + i ∈ s) : l.count true ≤ s.card := by
  induction l generalizing p s with
  | nil => simp
  | cons b l ih =>
    have ht : l.count true ≤ (s.erase p).card := by
      apply ih (p + 1)
      intro i hi
      apply Finset.mem_erase.mpr
      exact ⟨by omega, by convert h (i + 1) (by simpa using hi) using 1; omega⟩
    cases b
    · simpa using ht.trans Finset.card_erase_le
    · have hp : p ∈ s := by simpa using h 0 rfl
      simpa [Finset.card_erase_add_one hp] using Nat.add_le_add_right ht 1

private theorem visits_halt {n : ℕ} {M : Machine n} {T : Tape Bool} {out : List Bool}
    (h : Visits M none (T.move Dir.right)) (hout : T.right₀ = ListBlank.mk out) :
    out.count true ≤ busyBeaverOnes n := by
  obtain ⟨t, ht, hT⟩ := h
  have stops : Halts M := ⟨t, ht⟩
  have eq : run M t = run M (haltTime M stops) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (haltTime_le M stops ht)
    rw [hk, add_comm, run, Function.iterate_add_apply]
    exact Function.iterate_fixed (step_of_state_none M (haltsWithin_haltTime M stops)) k
  rw [eq] at hT
  apply le_trans _ (scoreOf_le_busyBeaverOnes M)
  rw [scoreOf, dite_eq_left stops, onesAt]
  apply count_le_card out ((run M (haltTime M stops)).head - 1)
  intro i hi
  have hbit := hT (i - 1)
  rw [Tape.move_right_nth, sub_add_cancel, ← Tape.right₀_nth, hout, ListBlank.nth_mk, hi,
    show (run M (haltTime M stops)).head + ((i : ℤ) - 1) =
      (run M (haltTime M stops)).head - 1 + i by omega] at hbit
  exact Finset.mem_filter.mpr ⟨mem_window_of_tape_eq_one M _ hbit, hbit⟩

section Simulation

variable {Λ : Type} [Inhabited Λ] (M : TM0.Machine Bool Λ) (input : List Bool)

-- The left summand counts down while writing `input` from right to left. The right
-- summand has one extra return state per label, to implement writes without a net move.
private abbrev Control (Λ : Type) (input : List Bool) := Fin (input.length + 1) ⊕ Bool × Λ

private def transition : Control Λ input → Bool → Bool × Dir × Option (Control Λ input)
  | .inl ⟨0, _⟩, a => (a, .right, some (.inr (false, default)))
  | .inl ⟨i + 1, h⟩, _ => (input[i]'(by omega), .left, some (.inl ⟨i, by omega⟩))
  | .inr (true, q), a => (a, .left, some (.inr (false, q)))
  | .inr (false, q), a =>
    match M q a with
    | none => (a, .right, none)
    | some (r, .move d) => (a, d, some (.inr (false, r)))
    | some (r, .write b) => (b, .right, some (.inr (true, r)))

variable {n : ℕ}

private theorem load_input (e : Control Λ input ≃ Fin n)
    (hstart : initialState n = some (e (.inl (Fin.last input.length)))) :
    Visits (table e (transition M input)) (some (e (.inr (false, default)))) (Tape.mk₁ input) := by
  have load (k : ℕ) (hk : k ≤ input.length) :
      Visits (table e (transition M input)) (some (e (.inl ⟨k, Nat.lt_succ_of_le hk⟩)))
        ((Tape.mk₁ (input.drop k)).move Dir.left) := by
    induction hk using Nat.decreasingInduction with
    | self =>
      refine ⟨0, hstart, ?_⟩
      intro i
      rw [List.drop_length, Tape.move_left_nth]
      cases i - 1 with
      | ofNat j => cases j <;> rfl
      | negSucc j => rfl
    | of_succ k hk ih =>
      have step := visits_step ih (b := input[k]) (d := .left) (r := some (.inl ⟨k, by omega⟩)) rfl
      rw [List.drop_eq_getElem_cons hk]
      simpa only [Option.map_some, Tape.mk₁, Tape.mk₂, Tape.move_left_mk', Tape.write_mk',
        ListBlank.tail_mk, List.tail_nil, List.tail_cons, ListBlank.cons_mk] using step
  have step := visits_step (load 0 (Nat.zero_le _)) (d := .right)
    (r := some (.inr (false, default))) rfl
  simpa only [Option.map_some, Tape.write_self, Tape.move_left_right, List.drop_zero] using step

private theorem follow_step (e : Control Λ input ≃ Fin n) {c c' : TM0.Cfg Bool Λ}
    (h : Visits (table e (transition M input)) (some (e (.inr (false, c.q)))) c.Tape)
    (hs : c' ∈ TM0.step M c) :
    Visits (table e (transition M input)) (some (e (.inr (false, c'.q)))) c'.Tape := by
  obtain ⟨q, T⟩ := c
  obtain ⟨⟨r, a⟩, ha, rfl⟩ := Option.map_eq_some_iff.mp hs
  cases a with
  | move d =>
    have step := visits_step h (b := T.head) (d := d) (r := some (.inr (false, r)))
      (by simp [transition, ha])
    rw [Tape.write_self] at step
    exact step
  | write b =>
    have step := visits_step h (b := b) (d := .right) (r := some (.inr (true, r)))
      (by simp [transition, ha])
    have back := visits_step step (d := .left) (r := some (.inr (false, r))) rfl
    rw [Tape.write_self, Tape.move_right_left] at back
    exact back

/-- **A score bound for binary Post machines.** Consider a deterministic machine with
$m$ states on a two-way infinite binary tape. Each transition moves one cell left or right
or writes a bit without moving; a missing transition halts it. Start in the designated
initial state with a word of length $k$ extending rightwards from the head and zeros
elsewhere. If the machine halts, the number of ones from the final head position to the
right, including the scanned cell, is at most the Busy Beaver score for $k+1+2m$ working
states on a blank tape. -/
theorem count_true_le_busyBeaverOnes [Fintype Λ] {out : List Bool}
    (h : ListBlank.mk out ∈ TM0.eval M input) :
    out.count true ≤ busyBeaverOnes (input.length + 1 + 2 * Fintype.card Λ) := by
  classical
  let n := input.length + 1 + 2 * Fintype.card Λ
  let start : Control Λ input := .inl (Fin.last input.length)
  let f : Control Λ input ≃ Fin n := Fintype.equivFinOfCardEq (by simp [Control, n])
  have hn : 0 < n := by unfold n; omega
  let e := f.trans (Equiv.swap (f start) (⟨0, hn⟩ : Fin n))
  have hstart : initialState n = some (e start) := by simp [initialState, hn, e]
  obtain ⟨c, hc, hout⟩ := (Part.mem_map_iff _).mp h
  obtain ⟨reach, halt⟩ := StateTransition.mem_eval.mp hc
  have visits : Visits (table e (transition M input)) (some (e (.inr (false, c.q)))) c.Tape := by
    clear hc hout halt
    induction reach with
    | refl => exact load_input M input e hstart
    | tail _ step ih => exact follow_step M input e ih step
  obtain ⟨q, T⟩ := c
  have hstop : M q T.head = none := by simpa [TM0.step] using halt
  have stop := visits_step visits (b := T.head) (d := .right) (r := none)
    (by simp [transition, hstop])
  rw [Tape.write_self] at stop
  exact visits_halt stop hout

end Simulation

/-! ### Counting nonblank cells through Mathlib's machine translations -/

private theorem supported_bound {Λ : Type} [Inhabited Λ] {M : TM0.Machine Bool Λ}
    {S : Finset Λ} (hS : TM0.Supports M ↑S) :
    ∃ c : ℕ, ∀ input out, ListBlank.mk out ∈ TM0.eval M input →
      out.count true ≤ busyBeaverOnes (input.length + c) := by
  classical
  let : Inhabited (↑S : Set Λ) := ⟨⟨default, hS.1⟩⟩
  refine ⟨1 + 2 * Fintype.card (↑S : Set Λ), fun input out h ↦ ?_⟩
  rw [← add_assoc]
  apply count_true_le_busyBeaverOnes (MetaMathlibExt.TM0Restrict.restrict hS)
  rwa [MetaMathlibExt.TM0Restrict.eval_restrict hS rfl]

section Encoding

variable {Γ Λ σ : Type} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]
    {w : ℕ} {enc : Γ → List.Vector Bool w} {dec : List.Vector Bool w → Γ}
    (hblank : enc default = List.Vector.replicate w false) (hinv : ∀ a, dec (enc a) = a)

include hblank hinv in
private theorem binary_eval (M : Λ → TM1.Stmt Γ Λ σ) {input out : List Γ}
    (h : ListBlank.mk out ∈ TM1.eval M input) :
    ListBlank.mk (out.flatMap fun a ↦ (enc a).toList) ∈
      TM1.eval (TM1to1.tr enc dec M) (input.flatMap fun a ↦ (enc a).toList) := by
  obtain ⟨⟨q, v, T⟩, hc, ht⟩ := (Part.mem_map_iff _).mp h
  have eq := StateTransition.tr_eval' _ _ _ (TM1to1.tr_respects dec M (enc0 := hblank) hinv)
    (TM1.init input)
  have hinit : TM1to1.trCfg enc hblank (TM1.init input : TM1.Cfg Γ Λ σ) =
      TM1.init (input.flatMap fun a ↦ (enc a).toList) := by
    simp only [TM1.init, TM1to1.trCfg, Tape.mk₁, Tape.mk₂, TM1to1.trTape_mk',
      TM1to1.trTape', ListBlank.flatMap_mk]
    rfl
  rw [hinit] at eq
  rw [TM1.eval, eq]
  refine (Part.mem_map_iff _).mpr ⟨_, Part.mem_map _ hc, ?_⟩
  change T.right₀ = ListBlank.mk out at ht
  simp only [TM1to1.trCfg, TM1to1.trTape, TM1to1.trTape', Tape.mk'_right₀, ht,
    ListBlank.flatMap_mk]

include hblank hinv in
private theorem count_encoded (l : List Γ) (k : ℕ) (h : ∀ i < k, l.getI i ≠ default) :
    k ≤ (l.flatMap fun a ↦ (enc a).toList).count true := by
  induction k generalizing l with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    cases l with
    | nil => exact (h 0 (Nat.succ_pos _) rfl).elim
    | cons a l =>
      have hpos : 0 < (enc a).toList.count true := by
        rw [List.count_pos_iff]
        by_contra hn
        have eq : enc a = enc default := by
          rw [hblank]
          apply Subtype.ext
          apply List.eq_replicate_iff.mpr
          refine ⟨(enc a).2, fun b hb ↦ ?_⟩
          cases b with
          | false => rfl
          | true => exact (hn hb).elim
        exact h 0 (Nat.succ_pos _) ((Function.LeftInverse.injective hinv) eq)
      have ht := ih l fun i hi ↦ by simpa using h (i + 1) (Nat.succ_lt_succ hi)
      rw [List.flatMap_cons, List.count_append]
      omega

private theorem nonblank_bound [Finite Γ] [Finite σ]
    {M : Λ → TM1.Stmt Γ Λ σ} {S : Finset Λ} (hS : TM1.Supports M S) :
    ∃ w c : ℕ, ∀ input out, out ∈ TM1.eval M input →
      ∀ k : ℕ, (∀ i < k, out.nth i ≠ default) → k ≤ busyBeaverOnes (input.length * w + c) := by
  let : Fintype Γ := Fintype.ofFinite Γ
  let : Fintype σ := Fintype.ofFinite σ
  obtain ⟨w, enc, dec, hblank, hinv⟩ := TM1to1.exists_enc_dec (Γ := Γ)
  have hs := TM1to1.tr_supports enc dec M hS
  obtain ⟨c, hc⟩ := supported_bound (TM1to0.tr_supports _ hs)
  refine ⟨w, c, fun input out ↦ ?_⟩
  induction out using ListBlank.induction_on with
  | h l =>
    intro h k hn
    have hb := binary_eval hblank hinv M h
    rw [← TM1to0.tr_eval] at hb
    have len : (input.flatMap fun a ↦ (enc a).toList).length = input.length * w := by
      clear h hb
      induction input with
      | nil => simp
      | cons a l ih => simp [ih, Nat.succ_mul, add_comm]
    rw [← len]
    exact (count_encoded hblank hinv l k hn).trans (hc _ _ hb)

end Encoding

private theorem stack_bound {K Λ σ : Type} [DecidableEq K] [Finite K]
    {Γ : K → Type} [∀ k, Finite (Γ k)] [Inhabited Λ] [Inhabited σ] [Finite σ]
    {M : Λ → TM2.Stmt Γ Λ σ} {S : Finset Λ} (hS : TM2.Supports M S) (k : K) :
    ∃ w c : ℕ, ∀ input out, out ∈ TM2.eval M k input →
      out.length ≤ busyBeaverOnes ((input.length + 1) * w + c) := by
  let : Finite (TM2to1.Γ' K Γ) := inferInstanceAs (Finite (Bool × ∀ j, Option (Γ j)))
  obtain ⟨w, c, hc⟩ := nonblank_bound (TM2to1.tr_supports M hS)
  refine ⟨w, c, fun input out h ↦ ?_⟩
  obtain ⟨t, ht⟩ := Part.dom_iff_mem.mp ((TM2to1.tr_eval_dom M k input).mpr
    (Part.dom_iff_mem.mpr ⟨out, h⟩))
  obtain ⟨stk, L, rfl, hL, rfl⟩ := TM2to1.tr_eval M k input ht h
  have len : (TM2to1.trInit k input).length ≤ input.length + 1 := by
    unfold TM2to1.trInit
    dsimp only
    erw [List.length_cons, List.length_tail, List.length_map, List.length_reverse]
    omega
  apply le_trans _ (monotone_nat_of_le_succ busyBeaverOnes_mono
    (Nat.add_le_add_right (Nat.mul_le_mul_right w len) c))
  apply hc _ _ ht
  intro i hi heq
  have hn := TM2to1.stk_nth_val i (hL k)
  rw [List.getElem?_eq_getElem (by simpa using hi), ← TM2to1.addBottom_nth_snd, heq] at hn
  change none = some _ at hn
  contradiction

/-! ### The recursive evaluator on singletons -/

open PartrecToTM2

private theorem singleton_length (n : ℕ) : (trList [n]).length = n.size + 1 := by
  rw [MetaMathlibExt.TM2Recursive.trList_singleton]
  simp

private theorem size_bound {f : ℕ → ℕ} (hf : Computable f) :
    ∃ w c : ℕ, ∀ n, (f n).size + 1 ≤ busyBeaverOnes ((n.size + 2) * w + c) := by
  have hp : Nat.Partrec' fun v : List.Vector ℕ 1 ↦ (f v.head : Part ℕ) :=
    Nat.Partrec'.part_iff₁.mpr hf.partrec
  obtain ⟨code, hc⟩ := ToPartrec.Code.exists_code hp
  let : Inhabited Λ' := ⟨trNormal code Cont'.halt⟩
  let : Fintype K' := MetaMathlibExt.TM2Recursive.fintypeK'
  obtain ⟨w, c, h⟩ := stack_bound (tr_supports code Cont'.halt) K'.main
  refine ⟨w, c, fun n ↦ ?_⟩
  have hinit : (TM2.init K'.main (trList [n]) : Cfg') = init code [n] := by
    simp only [TM2.init, init]
    congr 1
    funext k
    cases k <;> rfl
  have hcode : code.eval [n] = Part.some [f n] := hc ⟨[n], rfl⟩
  have heval : trList [f n] ∈ TM2.eval tr K'.main (trList [n]) := by
    have hh : halt [f n] ∈ StateTransition.eval (TM2.step tr) (init code [n]) := by
      rw [tr_eval, hcode]
      exact Part.mem_map halt (Part.mem_some _)
    rw [← hinit] at hh
    exact Part.mem_map (fun x : Cfg' ↦ x.stk K'.main) hh
  simpa only [singleton_length, Nat.add_assoc] using h _ _ heval

-- With `n.size = m + 1`, even the smallest possible input `2 ^ m` eventually
-- covers the state count. Start the induction where the square of `t` already suffices.
private theorem fits (w c : ℕ) : ∃ N : ℕ, ∀ n ≥ N, (n.size + 2) * w + c ≤ n := by
  let t := 4 * w + c + 3
  have bound (m : ℕ) (hm : 2 * t ≤ m) : (m + 3) * w + c ≤ 2 ^ m := by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [mul_comm 2 t, pow_mul]
      apply le_trans _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le 2)
      unfold t
      nlinarith
    | succ m _ ih => rw [pow_succ]; nlinarith
  refine ⟨2 ^ (2 * t), fun n hn ↦ ?_⟩
  have hs := Nat.lt_size.mpr hn
  cases h : n.size with
  | zero => omega
  | succ m => exact (bound m (by omega)).trans (Nat.lt_size.mp (by omega))

/-- **Eventual dominance of the Busy Beaver score and shift functions.** Among the halting
$n$-state binary Turing machines started on a blank tape, let $\Sigma(n)$ be the greatest
number of ones left at halt and $S(n)$ the greatest number of steps taken. For every total
computable function $f$ on the natural numbers there is a threshold $N$ such that both
$\Sigma(n)>f(n)$ and $S(n)>f(n)$ for every $n\ge N$. Neither function is computable.

Source: P. Michel, *The Busy Beaver Competition: a historical survey*, version 7 (2022),
[arXiv:0906.3749v7](https://arxiv.org/abs/0906.3749v7), §§1.1–1.2, p. 2 (not read; unverified)
(both functions); S. Aaronson,
[*The Busy Beaver Frontier*](https://www.scottaaronson.com/papers/bb.pdf), ACM SIGACT News
51(3) (2020), §1, Proposition 2 (not read; unverified) (the shift function). -/
theorem busyBeaver_dominates_computable :
    (∀ f : ℕ → ℕ, Computable f → ∃ N : ℕ, ∀ n ≥ N, f n < busyBeaverOnes n ∧
      f n < busyBeaverSteps n) ∧ ¬ Computable busyBeaverOnes ∧ ¬ Computable busyBeaverSteps := by
  have dominates (f : ℕ → ℕ) (hf : Computable f) :
      ∃ N : ℕ, ∀ n ≥ N, f n < busyBeaverOnes n ∧ f n < busyBeaverSteps n := by
    have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
    obtain ⟨w, c, h⟩ := size_bound (hp.to_comp.comp (Computable.const 2) hf)
    obtain ⟨N, hN⟩ := fits w c
    refine ⟨N, fun n hn ↦ ?_⟩
    have he := (h n).trans (monotone_nat_of_le_succ busyBeaverOnes_mono (hN n hn))
    rw [Nat.size_pow] at he
    have hlt : f n < busyBeaverOnes n := by omega
    exact ⟨hlt, hlt.trans_le (busyBeaverOnes_le_steps n)⟩
  refine ⟨dominates, fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨N, hN⟩ := dominates _ h
    exact (lt_irrefl _) (hN N le_rfl).1
  · obtain ⟨N, hN⟩ := dominates _ h
    exact (lt_irrefl _) (hN N le_rfl).2

end Cslib.BusyBeaver
