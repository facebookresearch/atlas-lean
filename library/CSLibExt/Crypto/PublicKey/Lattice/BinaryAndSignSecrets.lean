/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.LWEWithSecretDistribution
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.ZMod.Basic
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
import MathlibExt.Computability.TuringMachine.BitOps
import MathlibExt.Computability.TuringMachine.Cleanup
import MathlibExt.Computability.TuringMachine.Program
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Data.List.TakeWhile

/-!
# Binary and sign secrets give equivalent LWE problems for odd moduli

For an odd modulus `q`, the number `2` is invertible modulo `q`, and the maps
`binaryToSign (A, b) = (2⁻¹ A, b - (2⁻¹ A) u)` and `signToBinary (A, b) = (2 A, b + A u)`, with
`u` the all-ones vector, are mutually inverse bijections of LWE samples `(A, b)`. They send a
sample `(A, A s + e)` to a sample with the same error `e` and the secret `2 s - u`, respectively
`2⁻¹ (s + u)`. So they exchange binary-secret and sign-secret LWE, with the same modulus,
dimension, number of samples and error law, preserve the uniform law, and preserve every
distinguisher's advantage exactly. Both maps are computed in polynomial time on the binary
encodings of `(q, n, m, A, b)`.

## Main results

* `binaryAndSignSecretsEquivalent_of_odd`: the equivalence for every odd modulus and all
  dimensions and sample counts.
* `binaryAndSignSecretsEquivalent`: the same, restricted to odd moduli `q ≥ 3` and positive
  dimensions and sample counts.

## Implementation notes

The polynomial-time claim is proved with one multi-stack Turing machine (`TM2`) on bit stacks
for each direction, assembled from small program fragments whose runs and step counts compose.
The machine copies `q`, `n` and `m`, then reads the entries of `A` and `b` one at a time and works
on their binary representatives with bit-serial addition and one conditional subtraction of `q`:
halving modulo `q` adds `q` to an odd entry and drops the last bit, doubling adds an entry to
itself, and each row sum is reduced modulo `q` as it is formed. On the encoding of any tuple
`(q, n, m, A, b)`, of `N` bits, it halts within `5000 (N + 1)² + 1` steps. On tuples that are not
the data of a sample (entries not below `q`, or lengths that do not match `n` and `m`) the
statement does not constrain its output.

The fragment framework (`Code`, `Code.Runs`, `Code.atom` and `Code.bind`) and the fragments
`push`, `move` and `frameOut` are adapted from the module-private ones of
`MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat.Machine` in
`CSLibExt/Computability/Complexity/Karp/MonotoneThreeSat.lean`, made total: fragments cannot
fail, a run gives the exact final stacks, and a loop carries a finite state. As there, `move` and
`frameOut` run the shared loops `moveB` and `emitFrame`; `drain` runs `cleanS`.

## References

* [D. Micciancio, *On the Hardness of Learning With Errors with Binary Secrets*
  (Definitions 2.10 and 2.11, Lemmas 2.12 and 2.13, p. 9)][micciancio2018binary]
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret

open scoped Matrix

abbrev BinarySignSample (q n m : ℕ) :=
  Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q)

def binaryToSign {q n m : ℕ} (p : BinarySignSample q n m) : BinarySignSample q n m :=
  let halfA := (2 : ZMod q)⁻¹ • p.1
  (halfA, p.2 - halfA *ᵥ (fun _ => 1))

def signToBinary {q n m : ℕ} (p : BinarySignSample q n m) : BinarySignSample q n m :=
  ((2 : ZMod q) • p.1, p.2 + p.1 *ᵥ (fun _ => 1))

def binarySignSampleData {q n m : ℕ} (p : BinarySignSample q n m) :
    ℕ × ℕ × ℕ × List (List ℕ) × List ℕ :=
  (q, n, m, List.ofFn (fun i => List.ofFn (fun j => (p.1 i j).val)),
    List.ofFn (fun i => (p.2 i).val))

end Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret

end

/-- Compare stack assignments built by `Function.update` pointwise, closing the cases that
`simp_all` settles. -/
local macro "store_ext" : tactic =>
  `(tactic| (funext k; simp only [Function.update_apply]; split_ifs <;> simp_all))

/-- Compare assignments of the sample machines' stacks constructor by constructor. -/
local macro "stk_ext" : tactic =>
  `(tactic| (funext k; cases k <;> simp [Function.update_apply]))

namespace Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret.SampleTM

open _root_.Turing MetaMathlibExt.TM2Program Function MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat encodeNat_eq_cons)
open Cslib.Complexity.Karp.EmitSS (bitsVal_cons bitsVal_append bitsVal_eq_zero encodeNat_bitsVal)
open Cslib.Complexity.Karp.SSVerify (addB addB_encodeNat length_addB tail_encodeNat)
open Cslib.Complexity.PolynomialEncoding (emitFrame emitFrame_run)

/-- A program fragment on bit stacks indexed by `K`, with Boolean scratch state and a result of
type `α`. A host with labels `L` runs it through `prog pc ret`: `pc` places its labels and `ret`
gives the label to continue at for each result. -/
private structure Code (K : Type) (α : Type) where
  Lab : Type
  [fin : Fintype Lab]
  start : Lab
  prog {L : Type} : (Lab → L) → (α → L) → Lab → TM2.Stmt (fun _ : K => Bool) L Bool

attribute [instance] Code.fin

/-- In every host, `p` runs from stacks `S` within `B` steps and continues with result `a` and
stacks `T`. -/
private def Code.Runs {K : Type} [DecidableEq K] {α : Type}
    (p : Code K α) (B : ℕ) (S : K → List Bool) (a : α)
    (T : K → List Bool) : Prop :=
  ∀ (L : Type) (M : L → TM2.Stmt (fun _ : K => Bool) L Bool) (pc : p.Lab → L) (ret : α → L),
    (∀ l, M (pc l) = p.prog pc ret l) → ∀ v : Bool,
      ∃ w, RunLe M B ⟨some (pc p.start), v, S⟩ ⟨some (ret a), w, T⟩

private theorem Code.Runs.mono {K : Type} [DecidableEq K] {α : Type}
    {p : Code K α} {B B' : ℕ} {S T : K → List Bool} {a : α}
    (h : p.Runs B S a T) (hB : B ≤ B') : p.Runs B' S a T := fun L M pc ret hM v => by
  obtain ⟨w, hw⟩ := h L M pc ret hM v
  exact ⟨w, hw.mono hB⟩

private theorem Code.Runs.store {K : Type} [DecidableEq K] {α : Type}
    {p : Code K α} {B : ℕ} {S T T' : K → List Bool} {a : α}
    (h : p.Runs B S a T) (e : T = T') : p.Runs B S a T' := e ▸ h

private theorem Code.Runs.of {K : Type} [DecidableEq K] {α : Type}
    {p : Code K α} {B B' : ℕ} {S T T' : K → List Bool} {a : α}
    (h : p.Runs B S a T) (hB : B ≤ B') (e : T = T') : p.Runs B' S a T' :=
  (h.mono hB).store e

/-- A fragment of one statement. -/
private def Code.atom {K : Type} {α : Type}
    (s : {L : Type} → (α → L) → TM2.Stmt (fun _ : K => Bool) L Bool) :
    Code K α where
  Lab := Unit
  start := ()
  prog _ ret _ := s ret

private theorem Code.atom_runs {K : Type} [DecidableEq K] {α : Type}
    {s : {L : Type} → (α → L) → TM2.Stmt (fun _ : K => Bool) L Bool}
    {S T : K → List Bool} {a : α}
    (h : ∀ (L : Type) (ret : α → L) (v : Bool),
      ∃ w, TM2.stepAux (s ret) v S = ⟨some (ret a), w, T⟩) :
    (Code.atom s).Runs 1 S a T := by
  intro L M pc ret hM v
  obtain ⟨w, hw⟩ := h L ret v
  exact ⟨w, (Run.single (by rw [hM]; exact hw)).le le_rfl⟩

/-- Run `p`, then `q` on its result. -/
private def Code.bind {K : Type} {α : Type} {β : Type}
    [Fintype α] (p : Code K α) (q : α → Code K β) : Code K β where
  Lab := p.Lab ⊕ Σ a, (q a).Lab
  start := .inl p.start
  prog pc ret
    | .inl l => p.prog (fun i => pc (.inl i)) (fun a => pc (.inr ⟨a, (q a).start⟩)) l
    | .inr ⟨a, l⟩ => (q a).prog (fun i => pc (.inr ⟨a, i⟩)) ret l

private theorem Code.bind_runs {K : Type} [DecidableEq K] {α : Type} {β : Type}
    [Fintype α] {p : Code K α} {q : α → Code K β} {B C : ℕ}
    {S T U : K → List Bool} {a : α} {b : β}
    (h₁ : p.Runs B S a T) (h₂ : (q a).Runs C T b U) : (p.bind q).Runs (B + C) S b U := by
  intro L M pc ret hM v
  obtain ⟨w, r₁⟩ := h₁ L M (fun i => pc (.inl i)) (fun a => pc (.inr ⟨a, (q a).start⟩))
    (fun l => hM (.inl l)) v
  obtain ⟨w', r₂⟩ := h₂ L M (fun i => pc (.inr ⟨a, i⟩)) ret (fun l => hM (.inr ⟨a, l⟩)) w
  exact ⟨w', r₁.trans r₂⟩

/-- Run `p`, then `q`. -/
private def Code.seq {K : Type} {β : Type}
    (p : Code K Unit) (q : Code K β) : Code K β := p.bind fun _ => q

private theorem Code.seq_runs {K : Type} [DecidableEq K] {β : Type}
    {p : Code K Unit} {q : Code K β} {B C : ℕ} {S T U : K → List Bool}
    {b : β} (h₁ : p.Runs B S () T) (h₂ : q.Runs C T b U) : (p.seq q).Runs (B + C) S b U :=
  Code.bind_runs h₁ h₂

/-- Repeat `body` from loop state `s`: a result `inl t` repeats from `t`, `inr b` exits with
`b`. -/
private def Code.loop {K : Type} {β : Type} {σ : Type}
    [Fintype σ] (body : σ → Code K (σ ⊕ β)) (s : σ) : Code K β where
  Lab := Σ t, (body t).Lab
  start := ⟨s, (body s).start⟩
  prog pc ret
    | ⟨t, l⟩ => (body t).prog (fun i => pc ⟨t, i⟩)
        (fun r => r.elim (fun t' => pc ⟨t', (body t').start⟩) ret) l

private theorem Code.loop_next {K : Type} [DecidableEq K] {β : Type} {σ : Type}
    [Fintype σ] {body : σ → Code K (σ ⊕ β)} {s s' : σ} {B C : ℕ}
    {S T U : K → List Bool} {b : β} (h₁ : (body s).Runs B S (.inl s') T)
    (h₂ : (Code.loop body s').Runs C T b U) : (Code.loop body s).Runs (B + C) S b U := by
  intro L M pc ret hM v
  obtain ⟨w, r₁⟩ := h₁ L M (fun i => pc ⟨s, i⟩)
    (fun r => r.elim (fun t' => pc ⟨t', (body t').start⟩) ret) (fun l => hM ⟨s, l⟩) v
  obtain ⟨w', r₂⟩ := h₂ L M pc ret hM w
  exact ⟨w', r₁.trans r₂⟩

private theorem Code.loop_exit {K : Type} [DecidableEq K] {β : Type} {σ : Type}
    [Fintype σ] {body : σ → Code K (σ ⊕ β)} {s : σ} {B : ℕ}
    {S T : K → List Bool} {b : β} (h : (body s).Runs B S (.inr b) T) :
    (Code.loop body s).Runs B S b T := by
  intro L M pc ret hM v
  exact h L M (fun i => pc ⟨s, i⟩)
    (fun r => r.elim (fun t' => pc ⟨t', (body t').start⟩) ret) (fun l => hM ⟨s, l⟩) v

/-! ### One-step fragments -/

/-- Return `a`. -/
private def ret {K : Type} {α : Type}
    (a : α) : Code K α := Code.atom fun r => .goto fun _ => r a

/-- Push the bit `b` onto stack `k`. -/
private def push {K : Type} (k : K) (b : Bool) : Code K Unit :=
  Code.atom fun r => .push k (fun _ => b) (.goto fun _ => r ())

/-- Pop the top bit of stack `k`, if any. -/
private def pop {K : Type} (k : K) : Code K (Option Bool) := Code.atom fun r =>
  .peek k (fun _ o => o.isSome) <| .branch id
    (.pop k (fun _ o => o.getD false) <| .branch id
      (.goto fun _ => r (some true)) (.goto fun _ => r (some false)))
    (.goto fun _ => r none)

/-- Read the top bit of stack `k`, if any, without popping it. -/
private def peek {K : Type} (k : K) : Code K (Option Bool) := Code.atom fun r =>
  .peek k (fun _ o => o.isSome) <| .branch id
    (.peek k (fun _ o => o.getD false) <| .branch id
      (.goto fun _ => r (some true)) (.goto fun _ => r (some false)))
    (.goto fun _ => r none)

private theorem ret_runs {K : Type} [DecidableEq K] {α : Type}
    (a : α) (S : K → List Bool) : (ret a).Runs 1 S a S :=
  Code.atom_runs fun _ _ v => ⟨v, rfl⟩

private theorem push_runs {K : Type} [DecidableEq K] (k : K) (b : Bool) (S : K → List Bool) :
    (push k b).Runs 1 S () (update S k (b :: S k)) :=
  Code.atom_runs fun _ _ v => ⟨v, rfl⟩

private theorem pop_runs_cons {K : Type} [DecidableEq K]
    {k : K} {x : Bool} {xs : List Bool} {S : K → List Bool}
    (h : S k = x :: xs) : (pop k).Runs 1 S (some x) (update S k xs) :=
  Code.atom_runs fun _ _ _ => ⟨x, by cases x <;> simp [TM2.stepAux, h]⟩

private theorem pop_runs_nil {K : Type} [DecidableEq K]
    {k : K} {S : K → List Bool} (h : S k = []) : (pop k).Runs 1 S none S :=
  Code.atom_runs fun _ _ _ => ⟨false, by simp [TM2.stepAux, h]⟩

private theorem peek_runs_cons {K : Type} [DecidableEq K]
    {k : K} {x : Bool} {xs : List Bool} {S : K → List Bool}
    (h : S k = x :: xs) : (peek k).Runs 1 S (some x) S :=
  Code.atom_runs fun _ _ _ => ⟨x, by cases x <;> simp [TM2.stepAux, h]⟩

private theorem peek_runs_nil {K : Type} [DecidableEq K]
    {k : K} {S : K → List Bool} (h : S k = []) :
    (peek k).Runs 1 S none S :=
  Code.atom_runs fun _ _ _ => ⟨false, by simp [TM2.stepAux, h]⟩

/-! ### Moving and draining stacks -/

/-- Pop every bit of `a` onto `b`, reversing them: the bit-moving loop `moveB`. -/
private def move {K : Type} (a b : K) : Code K Unit where
  Lab := Unit
  start := ()
  prog pc ret _ := moveB a b some id (pc ()) (ret ())

private theorem move_runs {K : Type} [DecidableEq K]
    {a b : K} (hab : a ≠ b) (xs : List Bool) (S : K → List Bool) (h : S a = xs) :
    (move a b).Runs (3 * xs.length + 2) S () (update (update S a []) b (xs.reverse ++ S b)) := by
  intro L M pc ret hM v
  obtain ⟨w, T, hr, ha, hb, hk⟩ := moveB_run (a := a) (b := b) (d := some) (g := id)
    (self := pc ()) (next := ret ()) (hM ()) hab xs xs [] v S (by simp [h])
    (by simp [IsBitBlock]) rfl
  have hT : T = update (update S a []) b (xs.reverse ++ S b) := by
    funext k
    by_cases hkb : k = b
    · rw [hkb, update_self, hb, List.map_id]
    · by_cases hka : k = a
      · rw [hka, update_of_ne hab, update_self, ha]
      · rw [update_of_ne hkb, update_of_ne hka, hk k hka hkb]
  refine ⟨w, ?_⟩
  rw [← hT]
  exact hr.le (by omega)

/-- Pop every bit of `a`: the cleanup loop `cleanS` on `a` alone. -/
private def drain {K : Type} (a : K) : Code K Unit where
  Lab := Unit
  start := ()
  prog pc ret _ := cleanS [a] (pc ()) (ret ())

private theorem drain_runs {K : Type} [DecidableEq K]
    (a : K) (xs : List Bool) (S : K → List Bool) (h : S a = xs) :
    (drain a).Runs (2 * xs.length + 2) S () (update S a []) := by
  intro L M pc ret hM v
  have hr := clean_run (ks := [a]) (self := pc ()) (next := ret ()) (hM ())
    (List.nodup_singleton a) xs.length v S (by simp [h])
  have hT : (fun k => if k ∈ [a] then [] else S k) = update S a [] := by
    funext k
    by_cases hk : k = a <;> simp [hk]
  refine ⟨Flag.tag false, ?_⟩
  rw [← hT]
  exact hr.mono (by omega)

/-- Discard the top bit of `k`, if any. -/
private def drop {K : Type} (k : K) : Code K Unit := (pop k).bind fun _ => ret ()

private theorem drop_runs {K : Type} [DecidableEq K] (k : K) (S : K → List Bool) :
    (drop k).Runs 2 S () (update S k (S k).tail) := by
  cases h : S k with
  | nil =>
    refine Code.Runs.of (Code.bind_runs (pop_runs_nil h) (ret_runs _ _)) le_rfl ?_
    rw [List.tail_nil, ← h, update_eq_self]
  | cons x xs =>
    exact Code.Runs.of (Code.bind_runs (pop_runs_cons h) (ret_runs _ _)) le_rfl (by simp)

/-- Pop every bit of `t`, pushing it onto both `a` and `u`. -/
private def split {K : Type} (t a u : K) : Code K Unit :=
  Code.loop (fun _ : Unit => (pop t).bind fun o => match o with
    | some x => (push a x).seq ((push u x).seq (ret (Sum.inl ())))
    | none => ret (Sum.inr ())) ()

private theorem split_runs {K : Type} [DecidableEq K]
    {t a u : K} (hta : t ≠ a) (htu : t ≠ u) (hau : a ≠ u) :
    ∀ (xs : List Bool) (S : K → List Bool), S t = xs →
    (split t a u).Runs (4 * xs.length + 2) S ()
      (update (update (update S t []) a (xs.reverse ++ S a)) u (xs.reverse ++ S u))
  | [], S, h => by
    refine Code.Runs.of (Code.loop_exit (Code.bind_runs (pop_runs_nil h) (ret_runs _ _)))
      (by simp) ?_
    funext k
    by_cases hk : k = u
    · subst hk; simp
    · by_cases hk' : k = a
      · subst hk'; simp [hk]
      · by_cases hk'' : k = t
        · subst hk''; simp [hk, hk', h]
        · simp [hk, hk', hk'']
  | x :: xs, S, h => by
    refine Code.Runs.of (Code.loop_next (Code.bind_runs (pop_runs_cons h)
      (Code.seq_runs (push_runs a x _) (Code.seq_runs (push_runs u x _)
        (ret_runs (Sum.inl ()) _))))
      (split_runs hta htu hau xs _ (by simp [hta, htu]))) (by simp; omega) ?_
    funext k
    by_cases hk : k = u
    · subst hk; simp [htu.symm, hau.symm]
    · by_cases hk' : k = a
      · subst hk'; simp [hk, hta.symm]
      · by_cases hk'' : k = t
        · subst hk''; simp [hk, hk']
        · simp [hk, hk', hk'']

/-- Copy `a` onto `u` through the empty scratch stack `t`, keeping `a`. -/
private def copy {K : Type}
    (a u t : K) : Code K Unit := (move a t).seq (split t a u)

private theorem copy_runs {K : Type} [DecidableEq K]
    {a u t : K} (hau : a ≠ u) (hat : a ≠ t) (hut : u ≠ t) {xs : List Bool}
    {S : K → List Bool} (ha : S a = xs) (ht : S t = []) :
    (copy a u t).Runs (7 * xs.length + 4) S () (update S u (xs ++ S u)) := by
  refine Code.Runs.of (Code.seq_runs (move_runs hat xs S ha)
    (split_runs hat.symm hut.symm hau xs.reverse _ (by simp [ht]))) (by simp; omega) ?_
  funext k
  by_cases hk : k = u
  · subst hk; simp [hut, hau.symm]
  · by_cases hk' : k = a
    · subst hk'; simp [hk, hat, ha]
    · by_cases hk'' : k = t
      · subst hk''; simp [hk, hk', ht]
      · simp [hk, hk', hk'']

/-- Pop one self-delimited block from `src`, pushing its payload onto `t` in reverse. -/
private def unpack {K : Type} (src t : K) : Code K Unit :=
  Code.loop (fun _ : Unit => (pop src).bind fun o => match o with
    | some true => (pop src).bind fun o' => match o' with
      | some x => (push t x).seq (ret (Sum.inl ()))
      | none => ret (Sum.inr ())
    | _ => ret (Sum.inr ())) ()

private theorem unpack_runs {K : Type} [DecidableEq K]
    {src t : K} (hst : src ≠ t) (rest : List Bool) :
    ∀ (p : List Bool) (S : K → List Bool), S src = delimit p ++ rest →
    (unpack src t).Runs (4 * p.length + 2) S ()
      (update (update S src rest) t (p.reverse ++ S t))
  | [], S, h => by
    refine Code.Runs.of (Code.loop_exit (Code.bind_runs (pop_runs_cons h) (ret_runs _ _)))
      (by simp) ?_
    simp [update_of_ne hst.symm]
  | x :: p, S, h => by
    have h₁ : S src = true :: x :: (delimit p ++ rest) := by simpa [delimit] using h
    refine Code.Runs.of (Code.loop_next (Code.bind_runs (pop_runs_cons h₁)
      (Code.bind_runs (pop_runs_cons (xs := delimit p ++ rest) (by simp))
        (Code.seq_runs (push_runs t x _) (ret_runs (Sum.inl ()) _))))
      (unpack_runs hst rest p _ (by simp [hst]))) (by simp; omega) ?_
    funext k
    by_cases hk : k = t
    · subst hk; simp [hst.symm]
    · by_cases hk' : k = src
      · subst hk'; simp [hk]
      · simp [hk, hk']

/-- Read one self-delimited block of `src` onto `dst` in order, through the empty stack `t`. -/
private def readFrame {K : Type}
    (src dst t : K) : Code K Unit := (unpack src t).seq (move t dst)

private theorem readFrame_runs {K : Type} [DecidableEq K]
    {src dst t : K} (hsd : src ≠ dst) (hst : src ≠ t) (hdt : dst ≠ t)
    {p rest : List Bool} {S : K → List Bool} (h : S src = delimit p ++ rest) (ht : S t = []) :
    (readFrame src dst t).Runs (7 * p.length + 4) S ()
      (update (update S src rest) dst (p ++ S dst)) := by
  refine Code.Runs.of (Code.seq_runs (unpack_runs hst rest p S h)
    (move_runs hdt.symm p.reverse _ (by simp [ht]))) (by simp; omega) ?_
  funext k
  by_cases hk : k = dst
  · subst hk; simp [hdt, hsd.symm]
  · by_cases hk' : k = t
    · subst hk'; simp [hk, ht, hst.symm]
    · by_cases hk'' : k = src
      · subst hk''; simp [hk, hk']
      · simp [hk, hk', hk'']

/-- Pop every bit of `src`, pushing its self-delimited block onto `dst`, last symbol on top: the
frame-emitting loop `emitFrame`. -/
private def frameOut {K : Type} (src dst : K) : Code K Unit where
  Lab := Unit
  start := ()
  prog pc ret _ := emitFrame src dst some id (pc ()) (ret ())

private theorem frameOut_runs {K : Type} [DecidableEq K] {src dst : K} (hsd : src ≠ dst)
    (xs : List Bool) (S : K → List Bool) (h : S src = xs) :
    (frameOut src dst).Runs (4 * xs.length + 3) S ()
      (update (update S src []) dst ((delimit xs).reverse ++ S dst)) := by
  intro L M pc ret hM v
  obtain ⟨T, hr, ha, hb, hk⟩ := emitFrame_run (a := src) (b := dst) (d := some) (g := id)
    (self := pc ()) (next := ret ()) (hM ()) hsd id (fun _ => rfl) xs [] v S rfl (by simp [h])
  have hT : T = update (update S src []) dst ((delimit xs).reverse ++ S dst) := by
    funext k
    by_cases hkd : k = dst
    · rw [hkd, update_self, hb, List.map_id]
    · by_cases hks : k = src
      · rw [hks, update_of_ne hsd, update_self, ha]
      · rw [update_of_ne hkd, update_of_ne hks, hk k hks hkd]
  refine ⟨false, ?_⟩
  rw [← hT]
  exact hr.le (by omega)

/-- Pop the `false` bits on top of `r`. -/
private def stripZ {K : Type} (r : K) : Code K Unit :=
  Code.loop (fun _ : Unit => (peek r).bind fun o => match o with
    | some false => (drop r).seq (ret (Sum.inl ()))
    | _ => ret (Sum.inr ())) ()

private theorem stripZ_runs {K : Type} [DecidableEq K]
    (r : K) : ∀ (xs : List Bool) (S : K → List Bool), S r = xs →
    (stripZ r).Runs (4 * xs.length + 2) S () (update S r (xs.dropWhile (fun b => !b)))
  | [], S, h => by
    refine Code.Runs.of (Code.loop_exit (Code.bind_runs (peek_runs_nil h) (ret_runs _ _)))
      (by simp) ?_
    rw [List.dropWhile_nil, ← h, update_eq_self]
  | true :: xs, S, h => by
    refine Code.Runs.of (Code.loop_exit (Code.bind_runs (peek_runs_cons h) (ret_runs _ _)))
      (by simp) ?_
    rw [List.dropWhile_cons_of_neg (by simp), ← h, update_eq_self]
  | false :: xs, S, h => by
    refine Code.Runs.of (Code.loop_next (Code.bind_runs (peek_runs_cons h)
      (Code.seq_runs (drop_runs r S) (ret_runs (Sum.inl ()) _)))
      (stripZ_runs r xs _ (by simp [h]))) (by simp; omega) ?_
    simp [List.dropWhile_cons_of_pos]

/-! ### Bit-serial arithmetic on little-endian bit lists

Sums are the ripple-carry sums `addB`; the four equations below unfold `addB` as `addLoop`
computes it, one pair of bits at a time. -/

private theorem addB_nil_nil (c : Bool) : addB c [] [] = if c then [true] else [] := rfl

private theorem addB_cons_nil (c a : Bool) (xs : List Bool) :
    addB c (a :: xs) [] = (a ^^ c) :: addB (a && c) xs [] := rfl

private theorem addB_nil_cons (c b : Bool) (ys : List Bool) :
    addB c [] (b :: ys) = (b ^^ c) :: addB (b && c) [] ys := by
  cases b <;> cases c <;> rfl

private theorem addB_cons_cons (c a b : Bool) (xs ys : List Bool) :
    addB c (a :: xs) (b :: ys) = (a ^^ b ^^ c) :: addB (a && b || (a ^^ b) && c) xs ys := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The little-endian bits of a difference of two bit lists with a borrow, modulo a power of
two. -/
private def subL : Bool → List Bool → List Bool → List Bool
  | _, [], [] => []
  | b, x :: xs, [] => (x ^^ b) :: subL (!x && b) xs []
  | b, [], y :: ys => (y ^^ b) :: subL (y || b) [] ys
  | b, x :: xs, y :: ys => (x ^^ y ^^ b) :: subL (!x && (y || b) || x && y && b) xs ys

/-- The final borrow of `subL`. -/
private def subOut : Bool → List Bool → List Bool → Bool
  | b, [], [] => b
  | b, x :: xs, [] => subOut (!x && b) xs []
  | b, [], y :: ys => subOut (y || b) [] ys
  | b, x :: xs, y :: ys => subOut (!x && (y || b) || x && y && b) xs ys

/-- Add `x` and `y` bit by bit from carry `c`, pushing the sum onto `r`. -/
private def addLoop {K : Type} (x y r : K) : Bool → Code K Unit :=
  Code.loop fun c => (pop x).bind fun ox => (pop y).bind fun oy => match ox, oy with
    | none, none => if c then (push r true).seq (ret (Sum.inr ())) else ret (Sum.inr ())
    | some a, none => (push r (a ^^ c)).seq (ret (Sum.inl (a && c)))
    | none, some b => (push r (b ^^ c)).seq (ret (Sum.inl (b && c)))
    | some a, some b => (push r (a ^^ b ^^ c)).seq (ret (Sum.inl (a && b || (a ^^ b) && c)))

/-- Subtract `y` from `x` bit by bit from borrow `b`, pushing the difference onto `r` and
returning the final borrow. -/
private def subLoop {K : Type} (x y r : K) : Bool → Code K Bool :=
  Code.loop fun b => (pop x).bind fun ox => (pop y).bind fun oy => match ox, oy with
    | none, none => ret (Sum.inr b)
    | some a, none => (push r (a ^^ b)).seq (ret (Sum.inl (!a && b)))
    | none, some c => (push r (c ^^ b)).seq (ret (Sum.inl (c || b)))
    | some a, some c => (push r (a ^^ c ^^ b)).seq (ret (Sum.inl (!a && (c || b) || a && c && b)))

private theorem addLoop_runs {K : Type} [DecidableEq K] {x y r : K}
    (hxy : x ≠ y) (hxr : x ≠ r) (hyr : y ≠ r) :
    ∀ (c : Bool) (xs ys : List Bool) (S : K → List Bool), S x = xs → S y = ys →
    (addLoop x y r c).Runs (4 * (xs.length + ys.length) + 4) S ()
      (update (update (update S x []) y []) r ((addB c xs ys).reverse ++ S r))
  | c, [], [], S, hx, hy => by
    cases c
    · refine Code.Runs.of (Code.loop_exit (Code.bind_runs (pop_runs_nil hx)
        (Code.bind_runs (pop_runs_nil hy) (ret_runs _ _)))) (by simp) ?_
      simp only [addB_nil_nil]
      store_ext
    · refine Code.Runs.of (Code.loop_exit (Code.bind_runs (pop_runs_nil hx)
        (Code.bind_runs (pop_runs_nil hy) (Code.seq_runs (push_runs r true _)
          (ret_runs _ _))))) (by simp) ?_
      simp only [addB_nil_nil]
      store_ext
  | c, a :: xs, [], S, hx, hy => by
    refine Code.Runs.of (Code.loop_next (Code.bind_runs (pop_runs_cons hx)
      (Code.bind_runs (pop_runs_nil (by simp [hxy.symm, hy]))
        (Code.seq_runs (push_runs r (a ^^ c) _) (ret_runs (Sum.inl (a && c)) _))))
      (addLoop_runs hxy hxr hyr (a && c) xs [] _ (by simp [hxr]) (by simp [hyr, hxy.symm, hy])))
      (by simp; omega) ?_
    funext k
    by_cases hk : k = r
    · subst hk; simp [addB_cons_nil, hxr.symm]
    · by_cases hk' : k = y
      · subst hk'; simp [hk]
      · by_cases hk'' : k = x
        · subst hk''; simp [hk, hk']
        · simp [hk, hk', hk'']
  | c, [], b :: ys, S, hx, hy => by
    refine Code.Runs.of (Code.loop_next (Code.bind_runs (pop_runs_nil hx)
      (Code.bind_runs (pop_runs_cons hy)
        (Code.seq_runs (push_runs r (b ^^ c) _) (ret_runs (Sum.inl (b && c)) _))))
      (addLoop_runs hxy hxr hyr (b && c) [] ys _ (by simp [hxr, hxy, hx]) (by simp [hyr])))
      (by simp; omega) ?_
    funext k
    by_cases hk : k = r
    · subst hk; simp [addB_nil_cons, hyr.symm]
    · by_cases hk' : k = y
      · subst hk'; simp [hk]
      · by_cases hk'' : k = x
        · subst hk''; simp [hk, hk']
        · simp [hk, hk', hk'']
  | c, a :: xs, b :: ys, S, hx, hy => by
    refine Code.Runs.of (Code.loop_next (Code.bind_runs (pop_runs_cons hx)
      (Code.bind_runs (pop_runs_cons (x := b) (xs := ys) (by simp [hxy.symm, hy]))
        (Code.seq_runs (push_runs r (a ^^ b ^^ c) _)
          (ret_runs (Sum.inl (a && b || (a ^^ b) && c)) _))))
      (addLoop_runs hxy hxr hyr (a && b || (a ^^ b) && c) xs ys _ (by simp [hxr, hxy])
        (by simp [hyr]))) (by simp; omega) ?_
    funext k
    by_cases hk : k = r
    · subst hk; simp [addB_cons_cons, hxr.symm, hyr.symm]
    · by_cases hk' : k = y
      · subst hk'; simp [hk]
      · by_cases hk'' : k = x
        · subst hk''; simp [hk, hk']
        · simp [hk, hk', hk'']

private theorem subLoop_runs {K : Type} [DecidableEq K] {x y r : K}
    (hxy : x ≠ y) (hxr : x ≠ r) (hyr : y ≠ r) :
    ∀ (b : Bool) (xs ys : List Bool) (S : K → List Bool), S x = xs → S y = ys →
    (subLoop x y r b).Runs (4 * (xs.length + ys.length) + 4) S (subOut b xs ys)
      (update (update (update S x []) y []) r ((subL b xs ys).reverse ++ S r))
  | b, [], [], S, hx, hy => by
    rw [show subOut b [] [] = b by simp [subOut]]
    refine Code.Runs.of (Code.loop_exit (Code.bind_runs (pop_runs_nil hx)
      (Code.bind_runs (pop_runs_nil hy) (ret_runs _ _)))) (by simp) ?_
    simp only [subL]
    store_ext
  | b, a :: xs, [], S, hx, hy => by
    rw [show subOut b (a :: xs) [] = subOut (!a && b) xs [] by simp [subOut]]
    refine Code.Runs.of (Code.loop_next (Code.bind_runs (pop_runs_cons hx)
      (Code.bind_runs (pop_runs_nil (by simp [hxy.symm, hy]))
        (Code.seq_runs (push_runs r (a ^^ b) _) (ret_runs (Sum.inl (!a && b)) _))))
      (subLoop_runs hxy hxr hyr (!a && b) xs [] _ (by simp [hxr]) (by simp [hyr, hxy.symm, hy])))
      (by simp; omega) ?_
    funext k
    by_cases hk : k = r
    · subst hk; simp [subL, hxr.symm]
    · by_cases hk' : k = y
      · subst hk'; simp [hk]
      · by_cases hk'' : k = x
        · subst hk''; simp [hk, hk']
        · simp [hk, hk', hk'']
  | b, [], c :: ys, S, hx, hy => by
    rw [show subOut b [] (c :: ys) = subOut (c || b) [] ys by simp [subOut]]
    refine Code.Runs.of (Code.loop_next (Code.bind_runs (pop_runs_nil hx)
      (Code.bind_runs (pop_runs_cons hy)
        (Code.seq_runs (push_runs r (c ^^ b) _) (ret_runs (Sum.inl (c || b)) _))))
      (subLoop_runs hxy hxr hyr (c || b) [] ys _ (by simp [hxr, hxy, hx]) (by simp [hyr])))
      (by simp; omega) ?_
    funext k
    by_cases hk : k = r
    · subst hk; simp [subL, hyr.symm]
    · by_cases hk' : k = y
      · subst hk'; simp [hk]
      · by_cases hk'' : k = x
        · subst hk''; simp [hk, hk']
        · simp [hk, hk', hk'']
  | b, a :: xs, c :: ys, S, hx, hy => by
    rw [show subOut b (a :: xs) (c :: ys) = subOut (!a && (c || b) || a && c && b) xs ys by
      simp [subOut]]
    refine Code.Runs.of (Code.loop_next (Code.bind_runs (pop_runs_cons hx)
      (Code.bind_runs (pop_runs_cons (x := c) (xs := ys) (by simp [hxy.symm, hy]))
        (Code.seq_runs (push_runs r (a ^^ c ^^ b) _)
          (ret_runs (Sum.inl (!a && (c || b) || a && c && b)) _))))
      (subLoop_runs hxy hxr hyr (!a && (c || b) || a && c && b) xs ys _ (by simp [hxr, hxy])
        (by simp [hyr]))) (by simp; omega) ?_
    funext k
    by_cases hk : k = r
    · subst hk; simp [subL, hxr.symm, hyr.symm]
    · by_cases hk' : k = y
      · subst hk'; simp [hk]
      · by_cases hk'' : k = x
        · subst hk''; simp [hk, hk']
        · simp [hk, hk', hk'']

/-! ### Values of little-endian bit lists

Values are `bitsVal`, read least significant bit first; a list not ending in `false` is the
binary code `encodeNat` of its value. -/

/-- Remove the trailing `false` bits. -/
private def trimBits (l : List Bool) : List Bool := (l.reverse.dropWhile fun b => !b).reverse

private theorem bitsVal_trimBits (l : List Bool) : bitsVal (trimBits l) = bitsVal l := by
  have e := List.takeWhile_append_dropWhile (p := fun b : Bool => !b) (l := l.reverse)
  have hz : ∀ z ∈ (l.reverse.takeWhile fun b => !b).reverse, z = false := by
    intro z hz
    have := List.mem_takeWhile_imp (List.mem_reverse.mp hz)
    simpa using this
  conv_rhs => rw [← List.reverse_reverse l, ← e, List.reverse_append]
  rw [bitsVal_append, bitsVal_eq_zero hz, mul_zero, add_zero]
  rfl

private theorem getLast?_trimBits (l : List Bool) : (trimBits l).getLast? ≠ some false := by
  have h := List.head?_dropWhile_not (fun b : Bool => !b) l.reverse
  unfold trimBits
  rw [List.getLast?_reverse]
  intro he
  rw [he] at h
  simp at h

private theorem trimBits_eq (l : List Bool) : trimBits l = encodeNat (bitsVal l) := by
  rw [← bitsVal_trimBits l, encodeNat_bitsVal _ (getLast?_trimBits l)]

private theorem bitsVal_lt (l : List Bool) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp [pow_succ] <;> omega

/-! ### Values of the bit-serial difference -/

private theorem length_subL : ∀ (b : Bool) (xs ys : List Bool),
    (subL b xs ys).length = max xs.length ys.length
  | b, [], [] => by simp [subL]
  | b, x :: xs, [] => by
    have := length_subL (!x && b) xs []; simp [subL] at *; omega
  | b, [], y :: ys => by
    have := length_subL (y || b) [] ys; simp [subL] at *; omega
  | b, x :: xs, y :: ys => by
    have := length_subL (!x && (y || b) || x && y && b) xs ys; simp [subL] at *; omega

private theorem bitsVal_subL : ∀ (b : Bool) (xs ys : List Bool),
    bitsVal (subL b xs ys) + bitsVal ys + b.toNat =
      bitsVal xs + 2 ^ (subL b xs ys).length * (subOut b xs ys).toNat
  | b, [], [] => by simp [subL, subOut]
  | b, x :: xs, [] => by
    have := bitsVal_subL (!x && b) xs []
    simp only [subL, subOut, bitsVal_cons, List.length_cons, pow_succ] at *
    cases x <;> cases b <;> simp at * <;> nlinarith
  | b, [], y :: ys => by
    have := bitsVal_subL (y || b) [] ys
    simp only [subL, subOut, bitsVal_cons, List.length_cons, pow_succ] at *
    cases y <;> cases b <;> simp at * <;> nlinarith
  | b, x :: xs, y :: ys => by
    have := bitsVal_subL (!x && (y || b) || x && y && b) xs ys
    simp only [subL, subOut, bitsVal_cons, List.length_cons, pow_succ] at *
    cases x <;> cases y <;> cases b <;> simp at * <;> nlinarith

private theorem subOut_iff (b : Bool) (xs ys : List Bool) :
    subOut b xs ys = true ↔ bitsVal xs < bitsVal ys + b.toNat := by
  have h := bitsVal_subL b xs ys
  have h₁ := bitsVal_lt (subL b xs ys)
  have h₂ := bitsVal_lt xs
  have h₃ : 2 ^ xs.length ≤ 2 ^ (subL b xs ys).length :=
    Nat.pow_le_pow_right (by norm_num) (by rw [length_subL]; omega)
  cases hb : subOut b xs ys
  · simp [hb] at h ⊢; omega
  · simp [hb] at h ⊢; omega

private theorem subOut_encodeNat (x y : ℕ) :
    subOut false (encodeNat x) (encodeNat y) = decide (x < y) := by
  have := subOut_iff false (encodeNat x) (encodeNat y)
  rw [bitsVal_encodeNat, bitsVal_encodeNat] at this
  cases h : subOut false (encodeNat x) (encodeNat y) <;> simp_all

private theorem trimBits_subL {x y : ℕ} (h : y ≤ x) :
    trimBits (subL false (encodeNat x) (encodeNat y)) = encodeNat (x - y) := by
  have e := bitsVal_subL false (encodeNat x) (encodeNat y)
  rw [subOut_encodeNat, decide_eq_false (by omega), bitsVal_encodeNat, bitsVal_encodeNat] at e
  rw [trimBits_eq]
  congr 1
  simp at e
  omega

/-! ### Arithmetic modulo `Q` on all naturals -/

/-- Subtract `Q` once if possible. -/
private def condSub (Q s : ℕ) : ℕ := if Q ≤ s then s - Q else s

/-- Addition followed by one conditional subtraction of `Q`: addition modulo `Q` on residues
below `Q`. -/
private def modAdd (Q a b : ℕ) : ℕ := condSub Q (a + b)

/-- Halving modulo an odd `Q`, on representatives. -/
private def halfMod (Q a : ℕ) : ℕ := if a % 2 = 1 then (a + Q) / 2 else a / 2

private theorem len_le {n k : ℕ} : (encodeNat n).length ≤ k ↔ n < 2 ^ k := by
  rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat, Nat.size_le]

private theorem len_mono {m n : ℕ} (h : m ≤ n) : (encodeNat m).length ≤ (encodeNat n).length := by
  simp only [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
  exact Nat.size_le_size h

private theorem len_add (a b : ℕ) :
    (encodeNat (a + b)).length ≤ max (encodeNat a).length (encodeNat b).length + 1 := by
  rw [len_le]
  have ha := (len_le (n := a) (k := max (encodeNat a).length (encodeNat b).length)).mp
    (le_max_left _ _)
  have hb := (len_le (n := b) (k := max (encodeNat a).length (encodeNat b).length)).mp
    (le_max_right _ _)
  rw [pow_succ]
  omega

private theorem condSub_le (Q s : ℕ) : condSub Q s ≤ s := by
  unfold condSub; split_ifs <;> omega

/-! ### The stacks -/

/-- The stacks of the sample machines: `inp` the input and `res` the output; `oacc` the output
prefix in reverse; `q` the modulus; `rows` the rows still to read and `row` the entries of the
current row; `ent` the current entry and `acc` the row sum; `orow`, `orows` and `obs` the
transformed row, rows and right-hand side in reverse; the other stacks are scratch space. -/
private inductive Stk
  | inp | res | oacc | q | q1 | tmp | nb | rows | row | ent | ent2 | half | sum | acc | sc | dif
  | t1 | bb | orow | orow2 | orows | orows2 | obs | obs2
  deriving DecidableEq

open Stk

private instance instFintypeStk : Fintype Stk where
  elems := ⟨↑[inp, res, oacc, q, q1, tmp, nb, rows, row, ent, ent2, half, sum, acc, sc, dif,
    t1, bb, orow, orow2, orows, orows2, obs, obs2], by decide⟩
  complete := fun x => by cases x <;> decide

/-! ### Arithmetic fragments -/

/-- Replace `x` by the sum of `x` and `y`, consuming `y`. -/
private def addInto (x y : Stk) : Code Stk Unit :=
  (addLoop x y sum false).seq (move sum x)

private theorem addInto_runs {x y : Stk} (hxy : x ≠ y) (hx : x ≠ sum) (hy : y ≠ sum) {a b : ℕ}
    {S : Stk → List Bool} (ha : S x = encodeNat a) (hb : S y = encodeNat b) (hs : S sum = []) :
    (addInto x y).Runs (12 * ((encodeNat a).length + (encodeNat b).length) + 20) S ()
      (update (update S x (encodeNat (a + b))) y []) := by
  have hL := length_addB false (encodeNat a) (encodeNat b)
  have he : addB false (encodeNat a) (encodeNat b) = encodeNat (a + b) := by
    simpa using addB_encodeNat false a b
  refine Code.Runs.of (Code.seq_runs (addLoop_runs hxy hx hy false _ _ S ha hb)
    (move_runs hx.symm _ _ rfl)) ?_ ?_
  · simp only [update_self, hs, List.append_nil, List.length_reverse]
    omega
  · rw [he]
    store_ext

/-- Subtract the modulus held on `q` from `s` if the result is a natural number. -/
private def condSubQ (s : Stk) : Code Stk Unit :=
  (copy q q1 tmp).seq ((copy s sc tmp).seq ((subLoop sc q1 dif false).bind fun o =>
    if o then drain dif else (drain s).seq ((stripZ dif).seq (move dif s))))

private theorem condSubQ_runs {s : Stk} (hsq1 : s ≠ q1) (hst : s ≠ tmp) (hssc : s ≠ sc)
    (hsd : s ≠ dif) {v Q : ℕ} {S : Stk → List Bool} (hv : S s = encodeNat v)
    (hQ : S q = encodeNat Q) (h₁ : S q1 = []) (h₂ : S tmp = []) (h₃ : S sc = [])
    (h₄ : S dif = []) :
    (condSubQ s).Runs (25 * ((encodeNat v).length + (encodeNat Q).length) + 25) S ()
      (update S s (encodeNat (condSub Q v))) := by
  have r₁ : (copy q q1 tmp).Runs (7 * (encodeNat Q).length + 4) S ()
      (update S q1 (encodeNat Q)) :=
    Code.Runs.of (copy_runs (by decide) (by decide) (by decide) hQ h₂) le_rfl
      (by rw [h₁, List.append_nil])
  have r₂ : (copy s sc tmp).Runs (7 * (encodeNat v).length + 4) (update S q1 (encodeNat Q)) ()
      (update (update S q1 (encodeNat Q)) sc (encodeNat v)) :=
    Code.Runs.of (copy_runs hssc hst (by decide) (by simp [hsq1, hv]) (by simp [h₂])) le_rfl
      (by simp [h₃])
  have r₃ := subLoop_runs (x := sc) (y := q1) (r := dif) (by decide) (by decide) (by decide)
    false (encodeNat v) (encodeNat Q) (update (update S q1 (encodeNat Q)) sc (encodeNat v))
    (by simp) (by simp)
  rw [subOut_encodeNat] at r₃
  have hl := length_subL false (encodeNat v) (encodeNat Q)
  by_cases hvq : v < Q
  · rw [show decide (v < Q) = true from decide_eq_true hvq] at r₃
    refine Code.Runs.of (Code.seq_runs r₁ (Code.seq_runs r₂ (Code.bind_runs r₃
      (drain_runs dif _ _ rfl)))) ?_ ?_
    · simp [h₄] at hl ⊢
      omega
    · have : condSub Q v = v := by simp [condSub]; omega
      rw [this, ← hv, update_eq_self]
      store_ext
  · rw [show decide (v < Q) = false from decide_eq_false hvq] at r₃
    have hD := List.length_dropWhile_le (fun b : Bool => !b)
      (subL false (encodeNat v) (encodeNat Q)).reverse
    refine Code.Runs.of (Code.seq_runs r₁ (Code.seq_runs r₂ (Code.bind_runs r₃
      (Code.seq_runs (drain_runs s _ _ rfl) (Code.seq_runs (stripZ_runs dif _ _ rfl)
        (move_runs (Ne.symm hsd) _ _ rfl)))))) ?_ ?_
    · simp [h₄, hv, hsd, hssc, hsq1, Ne.symm hsd] at hl hD ⊢
      omega
    · have : condSub Q v = v - Q := by simp [condSub]; omega
      rw [this, ← trimBits_subL (by omega)]
      store_ext
      · rfl

/-- Put the modulus held on `q` minus `acc` on the empty stack `t1`, consuming `acc`; a
negative difference gives zero. -/
private def truncSubQ : Code Stk Unit :=
  (copy q q1 tmp).seq ((subLoop q1 acc dif false).bind fun o =>
    if o then drain dif else (stripZ dif).seq (move dif t1))

private theorem truncSubQ_runs {c Q : ℕ} {S : Stk → List Bool} (hc : S acc = encodeNat c)
    (hQ : S q = encodeNat Q) (h₁ : S q1 = []) (h₂ : S tmp = []) (h₃ : S dif = [])
    (h₄ : S t1 = []) :
    truncSubQ.Runs (25 * ((encodeNat c).length + (encodeNat Q).length) + 25) S ()
      (update (update S acc []) t1 (encodeNat (Q - c))) := by
  have r₁ : (copy q q1 tmp).Runs (7 * (encodeNat Q).length + 4) S ()
      (update S q1 (encodeNat Q)) :=
    Code.Runs.of (copy_runs (by decide) (by decide) (by decide) hQ h₂) le_rfl
      (by rw [h₁, List.append_nil])
  have r₂ := subLoop_runs (x := q1) (y := acc) (r := dif) (by decide) (by decide) (by decide)
    false (encodeNat Q) (encodeNat c) (update S q1 (encodeNat Q)) (by simp) (by simp [hc])
  rw [subOut_encodeNat] at r₂
  have hl := length_subL false (encodeNat Q) (encodeNat c)
  by_cases hcq : Q < c
  · rw [show decide (Q < c) = true from decide_eq_true hcq] at r₂
    refine Code.Runs.of (Code.seq_runs r₁ (Code.bind_runs r₂ (drain_runs dif _ _ rfl))) ?_ ?_
    · simp [h₃] at hl ⊢
      omega
    · rw [show Q - c = 0 by omega]
      store_ext
      · rfl
  · rw [show decide (Q < c) = false from decide_eq_false hcq] at r₂
    have hD := List.length_dropWhile_le (fun b : Bool => !b)
      (subL false (encodeNat Q) (encodeNat c)).reverse
    refine Code.Runs.of (Code.seq_runs r₁ (Code.bind_runs r₂
      (Code.seq_runs (stripZ_runs dif _ _ rfl) (move_runs (by decide) _ _ rfl)))) ?_ ?_
    · simp [h₃] at hl hD ⊢
      omega
    · rw [← trimBits_subL (by omega)]
      store_ext
      · rfl

/-- Replace `x` by `modAdd Q x y`, with the modulus `Q` held on `q`, consuming `y`. -/
private def modAddInto (x y : Stk) : Code Stk Unit := (addInto x y).seq (condSubQ x)

private theorem modAddInto_runs {x y : Stk} (hxy : x ≠ y) (hx : x ≠ sum) (hy : y ≠ sum)
    (hxq : x ≠ q) (hxq1 : x ≠ q1) (hxt : x ≠ tmp) (hxsc : x ≠ sc) (hxd : x ≠ dif)
    (hyq : y ≠ q) {a b Q : ℕ} {S : Stk → List Bool} (ha : S x = encodeNat a)
    (hb : S y = encodeNat b) (hQ : S q = encodeNat Q) (h₀ : S sum = []) (h₁ : S q1 = [])
    (h₂ : S tmp = []) (h₃ : S sc = []) (h₄ : S dif = []) :
    (modAddInto x y).Runs (40 * ((encodeNat a).length + (encodeNat b).length +
        (encodeNat Q).length) + 70) S () (update (update S x (encodeNat (modAdd Q a b))) y []) := by
  have hab := len_add a b
  have hT : ∀ k, k ≠ x → S k = [] → update (update S x (encodeNat (a + b))) y [] k = [] := by
    intro k hk h
    by_cases hky : k = y
    · subst hky; simp
    · simp [hk, hky, h]
  refine Code.Runs.of (Code.seq_runs (addInto_runs hxy hx hy ha hb h₀)
    (condSubQ_runs hxq1 hxt hxsc hxd (v := a + b) (Q := Q)
      (by simp [hxy]) (by simp [Ne.symm hxq, Ne.symm hyq, hQ])
      (hT _ (Ne.symm hxq1) h₁) (hT _ (Ne.symm hxt) h₂) (hT _ (Ne.symm hxsc) h₃)
      (hT _ (Ne.symm hxd) h₄))) ?_ ?_
  · simp at hab ⊢
    omega
  · simp only [modAdd]
    store_ext

/-- Replace the residue on `ent` by its half modulo the odd modulus held on `q`. -/
private def halfInto : Code Stk Unit :=
  (peek ent).bind fun o => match o with
    | some true => (copy q q1 tmp).seq ((addInto ent q1).seq (drop ent))
    | _ => drop ent

private theorem halfInto_runs {a Q : ℕ} {S : Stk → List Bool} (ha : S ent = encodeNat a)
    (hQ : S q = encodeNat Q) (h₀ : S sum = []) (h₁ : S q1 = []) (h₂ : S tmp = []) :
    halfInto.Runs (20 * ((encodeNat a).length + (encodeNat Q).length) + 30) S ()
      (update S ent (encodeNat (halfMod Q a))) := by
  by_cases ha0 : a = 0
  · subst ha0
    refine Code.Runs.of (Code.bind_runs (peek_runs_nil (ha.trans rfl))
      (drop_runs ent S)) (by simp) ?_
    simp [halfMod, ha]
    rfl
  · have hS := ha.trans (encodeNat_eq_cons ha0)
    by_cases hodd : a % 2 = 1
    · rw [decide_eq_true hodd] at hS
      have r₁ : (copy q q1 tmp).Runs (7 * (encodeNat Q).length + 4) S ()
          (update S q1 (encodeNat Q)) :=
        Code.Runs.of (copy_runs (by decide) (by decide) (by decide) hQ h₂) le_rfl
          (by rw [h₁, List.append_nil])
      have hl := len_add a Q
      refine Code.Runs.of (Code.bind_runs (peek_runs_cons hS) (Code.seq_runs r₁ (Code.seq_runs
        (addInto_runs (x := ent) (y := q1) (by decide) (by decide) (by decide) (a := a) (b := Q)
          ?_ ?_ ?_) (drop_runs ent _)))) ?_ ?_
      · simp [ha]
      · simp
      · simp [h₀]
      · simp at hl ⊢
        omega
      · simp only [halfMod, hodd, ite_true]
        store_ext
        exact tail_encodeNat _
    · rw [decide_eq_false hodd] at hS
      refine Code.Runs.of (Code.bind_runs (peek_runs_cons hS) (drop_runs ent S)) (by simp) ?_
      simp [halfMod, hodd, ha, tail_encodeNat]

/-- Repeat `body` while stack `k` is nonempty. -/
private def whileSome {K : Type} (k : K) (body : Code K Unit) : Code K Unit :=
  Code.loop (fun _ : Unit => (peek k).bind fun o => match o with
    | some _ => body.seq (ret (Sum.inl ()))
    | none => ret (Sum.inr ())) ()

private theorem whileSome_stop {K : Type} [DecidableEq K] {k : K} {body : Code K Unit}
    {S : K → List Bool} (h : S k = []) : (whileSome k body).Runs 2 S () S :=
  Code.Runs.of (Code.loop_exit (Code.bind_runs (peek_runs_nil h) (ret_runs _ _))) le_rfl rfl

private theorem whileSome_step {K : Type} [DecidableEq K] {k : K} {body : Code K Unit}
    {S T U : K → List Bool} {x : Bool} {xs : List Bool} {B C : ℕ} (h : S k = x :: xs)
    (h₁ : body.Runs B S () T) (h₂ : (whileSome k body).Runs C T () U) :
    (whileSome k body).Runs (B + C + 2) S () U :=
  Code.Runs.of (Code.loop_next (Code.bind_runs (peek_runs_cons h)
    (Code.seq_runs h₁ (ret_runs (Sum.inl ()) _))) h₂) (by omega) rfl

/-- The encoding of a list of naturals: its self-delimited binary entries, in order. -/
private def encList (l : List ℕ) : List Bool := (l.map fun a => delimit (encodeNat a)).flatten

private theorem bitEncode_listNat (l : List ℕ) : bitEncode l = encList l := by
  change ((l.map bitEncode).map delimit).flatten = _
  simp [encList, Function.comp_def]

/-- The value written for an entry `a`: its half, or its double, modulo `Q`. -/
private def outVal (md : Bool) (Q a : ℕ) : ℕ := if md then halfMod Q a else modAdd Q a a

/-- The value added to the row sum for an entry `a`. -/
private def accVal (md : Bool) (Q a : ℕ) : ℕ := if md then halfMod Q a else a

/-- The scratch stacks, all empty between two entries and between two rows. -/
private def Clean (S : Stk → List Bool) : Prop :=
  S ent = [] ∧ S ent2 = [] ∧ S half = [] ∧ S tmp = [] ∧ S q1 = [] ∧ S sum = [] ∧ S sc = [] ∧
    S dif = [] ∧ S t1 = [] ∧ S bb = [] ∧ S nb = [] ∧ S orow2 = [] ∧ S orows2 = [] ∧ S obs2 = []

private theorem clean_update {S : Stk → List Bool} (h : Clean S) {k : Stk}
    (hk : k ∈ [inp, res, oacc, q, rows, row, acc, orow, orows, obs]) (v : List Bool) :
    Clean (update S k v) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [Clean]

private theorem len_halfMod {Q a W : ℕ} (ha : (encodeNat a).length ≤ W)
    (hQ : (encodeNat Q).length ≤ W) :
    (encodeNat (halfMod Q a)).length ≤ W := by
  rw [len_le] at *
  unfold halfMod
  split_ifs <;> omega

private theorem len_modAdd (Q a b : ℕ) :
    (encodeNat (modAdd Q a b)).length ≤ max (encodeNat a).length (encodeNat b).length + 1 :=
  (len_mono (condSub_le Q (a + b))).trans (len_add a b)

/-- One entry `a`: read it from `row`, write `outVal md Q a` onto `orow` and add
`accVal md Q a` to the row sum on `acc`, with the modulus `Q` held on `q`. -/
private def entry (md : Bool) : Code Stk Unit :=
  if md then
    (readFrame row ent tmp).seq (halfInto.seq ((copy ent half tmp).seq
      ((frameOut ent orow).seq (modAddInto acc half))))
  else
    (readFrame row ent tmp).seq ((copy ent half tmp).seq ((copy ent ent2 tmp).seq
      ((addInto ent ent2).seq ((condSubQ ent).seq ((frameOut ent orow).seq
        (modAddInto acc half))))))

private theorem entry_runs (md : Bool) {a c Q : ℕ} {rest : List Bool} {S : Stk → List Bool}
    (hrow : S row = delimit (encodeNat a) ++ rest) (hacc : S acc = encodeNat c)
    (hQ : S q = encodeNat Q) (hC : Clean S) :
    (entry md).Runs (300 * ((encodeNat a).length + (encodeNat Q).length +
        (encodeNat c).length) + 300) S ()
      (update (update (update S row rest) orow
        ((delimit (encodeNat (outVal md Q a))).reverse ++ S orow)) acc
        (encodeNat (modAdd Q c (accVal md Q a)))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, -, -, -, -⟩ := hC
  have r₁ := readFrame_runs (src := row) (dst := ent) (t := tmp) (by decide) (by decide)
    (by decide) hrow h4
  rw [h1, List.append_nil] at r₁
  cases md
  · -- doubling
    have r₂ := copy_runs (a := ent) (u := half) (t := tmp) (by decide) (by decide) (by decide)
      (xs := encodeNat a) (S := update (update S row rest) ent (encodeNat a)) (by simp)
      (by simp [h4])
    have r₃ := copy_runs (a := ent) (u := ent2) (t := tmp) (by decide) (by decide) (by decide)
      (xs := encodeNat a)
      (S := update (update (update S row rest) ent (encodeNat a)) half
        (encodeNat a ++ update (update S row rest) ent (encodeNat a) half)) (by simp) (by simp [h4])
    have r₄ := addInto_runs (x := ent) (y := ent2) (by decide) (by decide) (by decide) (a := a)
      (b := a) (S := update (update (update (update S row rest) ent (encodeNat a)) half
        (encodeNat a ++ update (update S row rest) ent (encodeNat a) half)) ent2
        (encodeNat a ++ update (update (update S row rest) ent (encodeNat a)) half
          (encodeNat a ++ update (update S row rest) ent (encodeNat a) half) ent2))
      (by simp) (by simp [h2]) (by simp [h6])
    have hl := len_add a a
    have hl' := len_modAdd Q a a
    have hl'' := len_modAdd Q c a
    refine Code.Runs.of (Code.seq_runs r₁ (Code.seq_runs r₂ (Code.seq_runs r₃ (Code.seq_runs r₄
      (Code.seq_runs (condSubQ_runs (s := ent) (by decide) (by decide) (by decide) (by decide)
        (v := a + a) (Q := Q) (by simp) (by simp [hQ]) (by simp [h5])
        (by simp [h4]) (by simp [h7]) (by simp [h8]))
      (Code.seq_runs (frameOut_runs (src := ent) (dst := orow) (by decide) _ _ rfl)
        (modAddInto_runs (x := acc) (y := half) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (a := c) (b := a) (Q := Q)
          (by simp [hacc]) (by simp [h3]) (by simp [hQ]) (by simp [h6]) (by simp [h5])
          (by simp [h4]) (by simp [h7]) (by simp [h8])))))))) ?_ ?_
    · simp [h3, modAdd] at hl hl' hl'' ⊢
      omega
    · simp only [outVal, accVal, Bool.false_eq_true, ite_false, modAdd]
      store_ext
  · -- halving
    have hh := len_halfMod (Q := Q) (a := a) (W := max (encodeNat a).length (encodeNat Q).length)
      (le_max_left _ _) (le_max_right _ _)
    have hl'' := len_modAdd Q c (halfMod Q a)
    refine Code.Runs.of (Code.seq_runs r₁ (Code.seq_runs
      (halfInto_runs (a := a) (Q := Q) (by simp) (by simp [hQ]) (by simp [h6]) (by simp [h5])
        (by simp [h4]))
      (Code.seq_runs (copy_runs (a := ent) (u := half) (t := tmp) (by decide) (by decide)
        (by decide) (xs := encodeNat (halfMod Q a)) (by simp) (by simp [h4]))
      (Code.seq_runs (frameOut_runs (src := ent) (dst := orow) (by decide) _ _ rfl)
        (modAddInto_runs (x := acc) (y := half) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (a := c)
          (b := halfMod Q a) (Q := Q) (by simp [hacc]) (by simp [h3]) (by simp [hQ])
          (by simp [h6]) (by simp [h5]) (by simp [h4]) (by simp [h7]) (by simp [h8])))))) ?_ ?_
    · simp [h3] at hh hl'' ⊢
      omega
    · simp only [outVal, accVal, ite_true]
      store_ext

@[simp] private theorem encList_nil : encList [] = [] := rfl

private theorem encList_cons (a : ℕ) (l : List ℕ) :
    encList (a :: l) = delimit (encodeNat a) ++ encList l := rfl

private theorem delimit_append_eq_cons (l r : List Bool) : ∃ x xs, delimit l ++ r = x :: xs := by
  cases l <;> exact ⟨_, _, rfl⟩

private theorem len_accVal (md : Bool) {Q a W : ℕ} (ha : (encodeNat a).length ≤ W)
    (hQ : (encodeNat Q).length ≤ W) : (encodeNat (accVal md Q a)).length ≤ W := by
  cases md
  · exact ha
  · exact len_halfMod ha hQ

private theorem len_outVal (md : Bool) {Q a W : ℕ} (ha : (encodeNat a).length ≤ W)
    (hQ : (encodeNat Q).length ≤ W) : (encodeNat (outVal md Q a)).length ≤ W + 1 := by
  cases md
  · have := len_modAdd Q a a
    rw [max_self] at this
    change (encodeNat (modAdd Q a a)).length ≤ W + 1
    omega
  · have := len_halfMod ha hQ
    change (encodeNat (halfMod Q a)).length ≤ W + 1
    omega

private theorem entries_runs (md : Bool) {Q W K : ℕ} (hQW : (encodeNat Q).length ≤ W) :
    ∀ (as : List ℕ) (c : ℕ) (S : Stk → List Bool),
    S row = encList as → S acc = encodeNat c → S q = encodeNat Q → Clean S →
    (∀ a ∈ as, (encodeNat a).length ≤ W) → as.length ≤ K →
    (encodeNat c).length + as.length ≤ W + K →
    (whileSome row (entry md)).Runs (as.length * (300 * (3 * W + K) + 302) + 2) S ()
      (update (update (update S row []) orow
        ((encList (as.map (outVal md Q))).reverse ++ S orow)) acc
        (encodeNat (as.foldl (fun c a => modAdd Q c (accVal md Q a)) c)))
  | [], c, S, hrow, hacc, _, _, _, _, _ => by
    refine Code.Runs.of (whileSome_stop hrow) (by simp) ?_
    have h0 : S row = [] := hrow
    simp only [List.map_nil, encList_nil, List.reverse_nil, List.nil_append, List.foldl_nil]
    rw [← hacc]
    store_ext
  | a :: as, c, S, hrow, hacc, hQ, hC, hW, hK, hc => by
    have hrow' : S row = delimit (encodeNat a) ++ encList as := hrow
    obtain ⟨x, xs, hx⟩ := delimit_append_eq_cons (encodeNat a) (encList as)
    have haW := hW a (by simp)
    have hv := len_accVal md haW hQW
    have hc' := len_modAdd Q c (accVal md Q a)
    simp only [List.length_cons] at hK hc
    have r := entries_runs md (K := K) hQW as (modAdd Q c (accVal md Q a))
      (update (update (update S row (encList as)) orow
        ((delimit (encodeNat (outVal md Q a))).reverse ++ S orow)) acc
        (encodeNat (modAdd Q c (accVal md Q a))))
      (by simp) (by simp) (by simp [hQ])
      (clean_update (clean_update (clean_update hC (by simp) _) (by simp) _) (by simp) _)
      (fun b hb => hW b (by simp [hb])) (by omega) (by omega)
    refine Code.Runs.of (whileSome_step (hrow'.trans hx) (entry_runs md hrow' hacc hQ hC) r) ?_ ?_
    · simp only [List.length_cons]
      have : (encodeNat c).length ≤ W + K := by omega
      nlinarith
    · simp only [List.map_cons, encList_cons, List.reverse_append, List.append_assoc,
        List.foldl_cons]
      store_ext

/-- The row-end step: combine the residue on `bb` with the row sum on `acc`. -/
private def finish (md : Bool) : Code Stk Unit :=
  if md then truncSubQ.seq (modAddInto bb t1) else modAddInto bb acc

/-- The new right-hand side entry from `b` and the row sum `c`. -/
private def bOut (md : Bool) (Q b c : ℕ) : ℕ := if md then modAdd Q b (Q - c) else modAdd Q b c

private theorem finish_runs (md : Bool) {b c Q : ℕ} {S : Stk → List Bool} (hb : S bb = encodeNat b)
    (hc : S acc = encodeNat c) (hQ : S q = encodeNat Q) (h₀ : S sum = []) (h₁ : S q1 = [])
    (h₂ : S tmp = []) (h₃ : S sc = []) (h₄ : S dif = []) (h₅ : S t1 = []) :
    (finish md).Runs (120 * ((encodeNat b).length + (encodeNat c).length +
        (encodeNat Q).length) + 120) S ()
      (update (update S bb (encodeNat (bOut md Q b c))) acc []) := by
  cases md
  · refine Code.Runs.of (modAddInto_runs (x := bb) (y := acc) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hb hc hQ h₀ h₁ h₂ h₃ h₄) (by omega) (by simp [bOut])
  · have hl : (encodeNat (Q - c)).length ≤ (encodeNat Q).length := len_mono (by omega)
    refine Code.Runs.of (Code.seq_runs (truncSubQ_runs hc hQ h₁ h₂ h₄ h₅)
      (modAddInto_runs (x := bb) (y := t1) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (a := b) (b := Q - c)
        (Q := Q) (by simp [hb]) (by simp) (by simp [hQ]) (by simp [h₀]) (by simp [h₁])
        (by simp [h₂]) (by simp [h₃]) (by simp [h₄]))) ?_ ?_
    · simp at hl ⊢
      omega
    · simp only [bOut, ite_true]
      store_ext

private theorem length_encList_le_mul {W : ℕ} (l : List ℕ)
    (h : ∀ a ∈ l, (encodeNat a).length ≤ W) : (encList l).length ≤ l.length * (2 * W + 1) := by
  rw [← bitEncode_listNat]
  exact Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le l W fun a ha => by
    simpa only [MetaMathlibExt.BinaryNatEncoding.length_encodeNat] using h a ha

private theorem len_fold (md : Bool) {Q W K : ℕ} (hQW : (encodeNat Q).length ≤ W) :
    ∀ (as : List ℕ) (c : ℕ), (∀ a ∈ as, (encodeNat a).length ≤ W) → as.length ≤ K →
    (encodeNat c).length + as.length ≤ W + K →
    (encodeNat (as.foldl (fun c a => modAdd Q c (accVal md Q a)) c)).length ≤ W + K
  | [], c, _, _, hc => by simpa using hc
  | a :: as, c, hW, hK, hc => by
    have hv := len_accVal md (hW a (by simp)) hQW
    have hc' := len_modAdd Q c (accVal md Q a)
    simp only [List.length_cons] at hK hc
    exact len_fold md hQW as (modAdd Q c (accVal md Q a)) (fun b hb => hW b (by simp [hb]))
      (by omega) (by omega)

/-- The row sum of the values added for the entries of `r`. -/
private def rowAcc (md : Bool) (Q : ℕ) (r : List ℕ) : ℕ :=
  r.foldl (fun c a => modAdd Q c (accVal md Q a)) 0

/-- The encoding of a list of rows. -/
private def encRows (rs : List (List ℕ)) : List Bool :=
  (rs.map fun r => delimit (encList r)).flatten

@[simp] private theorem encRows_nil : encRows [] = [] := rfl

private theorem encRows_cons (r : List ℕ) (rs : List (List ℕ)) :
    encRows (r :: rs) = delimit (encList r) ++ encRows rs := rfl

private theorem len_bOut (md : Bool) {Q b c W K : ℕ} (hb : (encodeNat b).length ≤ W)
    (hc : (encodeNat c).length ≤ W + K) (hQ : (encodeNat Q).length ≤ W) :
    (encodeNat (bOut md Q b c)).length ≤ W + K + 1 := by
  cases md
  · have := len_modAdd Q b c
    change (encodeNat (modAdd Q b c)).length ≤ W + K + 1
    omega
  · have := len_modAdd Q b (Q - c)
    have h' : (encodeNat (Q - c)).length ≤ (encodeNat Q).length := len_mono (by omega)
    change (encodeNat (modAdd Q b (Q - c))).length ≤ W + K + 1
    omega

/-- One row: transform its entries, then the matching right-hand side entry if any. -/
private def rowCode (md : Bool) : Code Stk Unit :=
  (readFrame rows row tmp).seq ((whileSome row (entry md)).seq ((move orow orow2).seq
    ((frameOut orow2 orows).seq ((peek inp).bind fun o => match o with
      | some _ => (readFrame inp bb tmp).seq ((finish md).seq (frameOut bb obs))
      | none => drain acc))))

private theorem row_runs (md : Bool) {Q W K : ℕ} (hQW : (encodeNat Q).length ≤ W) {r bs : List ℕ}
    {restRows : List Bool} {S : Stk → List Bool}
    (hrows : S rows = delimit (encList r) ++ restRows) (hinp : S inp = encList bs)
    (hrow : S row = []) (hacc : S acc = []) (horow : S orow = []) (hQ : S q = encodeNat Q)
    (hC : Clean S) (hrW : ∀ a ∈ r, (encodeNat a).length ≤ W)
    (hbW : ∀ b ∈ bs, (encodeNat b).length ≤ W) (hrK : r.length ≤ K) :
    (rowCode md).Runs ((r.length + 1) * (1000 * (W + K + 1))) S ()
      (update (update (update (update S rows restRows) orows
        ((delimit (encList (r.map (outVal md Q)))).reverse ++ S orows)) inp
        (encList bs.tail)) obs
        ((encList ((bs.take 1).map fun b => bOut md Q b (rowAcc md Q r))).reverse ++ S obs)) := by
  have hC' := hC
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hC'
  set out := encList (r.map (outVal md Q)) with hout
  set c := rowAcc md Q r with hcdef
  have r₁ : (readFrame rows row tmp).Runs (7 * (encList r).length + 4) S ()
      (update (update S rows restRows) row (encList r)) := by
    have := readFrame_runs (src := rows) (dst := row) (t := tmp) (by decide) (by decide)
      (by decide) hrows h4
    rwa [hrow, List.append_nil] at this
  have r₂ : (whileSome row (entry md)).Runs (r.length * (300 * (3 * W + K) + 302) + 2)
      (update (update S rows restRows) row (encList r)) ()
      (update (update (update S rows restRows) orow out.reverse) acc (encodeNat c)) := by
    refine Code.Runs.of (entries_runs md (K := K) hQW r 0
      (update (update S rows restRows) row (encList r))
      (by simp) (by simp [hacc]; rfl) (by simp [hQ])
      (clean_update (clean_update hC (by simp) _) (by simp) _) hrW hrK (by simp; omega))
      le_rfl ?_
    rw [show c = r.foldl (fun c a => modAdd Q c (accVal md Q a)) 0 from rfl]
    store_ext
  have r₃ : (move orow orow2).Runs (3 * out.length + 2)
      (update (update (update S rows restRows) orow out.reverse) acc (encodeNat c)) ()
      (update (update (update S rows restRows) orow2 out) acc (encodeNat c)) := by
    refine Code.Runs.of (move_runs (a := orow) (b := orow2) (by decide) out.reverse _
      (by simp)) (by simp) ?_
    store_ext
  have r₄ : (frameOut orow2 orows).Runs (4 * out.length + 3)
      (update (update (update S rows restRows) orow2 out) acc (encodeNat c)) ()
      (update (update (update S rows restRows) orows ((delimit out).reverse ++ S orows)) acc
        (encodeNat c)) := by
    refine Code.Runs.of (frameOut_runs (src := orow2) (dst := orows) (by decide) out _
      (by simp)) le_rfl ?_
    store_ext
  have hlr := length_encList_le_mul r hrW
  have hlo : out.length ≤ r.length * (2 * (W + 1) + 1) := by
    have := length_encList_le_mul (W := W + 1) (r.map (outVal md Q))
      (fun b hb => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        exact len_outVal md (hrW a ha) hQW)
    simpa using this
  have hc : (encodeNat c).length ≤ W + K := len_fold md hQW r 0 hrW hrK (by simp; omega)
  cases bs with
  | nil =>
    refine Code.Runs.of (Code.seq_runs r₁ (Code.seq_runs r₂ (Code.seq_runs r₃ (Code.seq_runs r₄
      (Code.bind_runs (peek_runs_nil (by simp [hinp])) (drain_runs acc _ _ rfl)))))) ?_ ?_
    · simp only [update_self]
      nlinarith
    · clear r₁ r₂ r₃ r₄
      have h0 : S inp = [] := hinp
      simp only [List.tail_nil, List.take_nil, List.map_nil, encList_nil, List.reverse_nil,
        List.nil_append]
      store_ext
  | cons b bs =>
    rw [encList_cons] at hinp
    obtain ⟨x, xs, hx⟩ := delimit_append_eq_cons (encodeNat b) (encList bs)
    have hbW' := hbW b (by simp)
    have hbo := len_bOut md hbW' hc hQW
    set S₄ := update (update (update S rows restRows) orows ((delimit out).reverse ++ S orows))
      acc (encodeNat c) with hS₄
    have r₅ : (readFrame inp bb tmp).Runs (7 * (encodeNat b).length + 4) S₄ ()
        (update (update S₄ inp (encList bs)) bb (encodeNat b)) := by
      refine Code.Runs.of (readFrame_runs (src := inp) (dst := bb) (t := tmp) (by decide)
        (by decide) (by decide) (p := encodeNat b) (rest := encList bs) (by simp [hS₄, hinp])
        (by simp [hS₄, h4])) le_rfl ?_
      simp [hS₄, h10]
    have r₆ := finish_runs md (b := b) (c := c) (Q := Q)
      (S := update (update S₄ inp (encList bs)) bb (encodeNat b))
      (by simp) (by simp [hS₄]) (by simp [hS₄, hQ]) (by simp [hS₄, h6]) (by simp [hS₄, h5])
      (by simp [hS₄, h4]) (by simp [hS₄, h7]) (by simp [hS₄, h8]) (by simp [hS₄, h9])
    have r₇ := frameOut_runs (src := bb) (dst := obs) (by decide) (encodeNat (bOut md Q b c))
      (update (update (update (update S₄ inp (encList bs)) bb (encodeNat b)) bb
        (encodeNat (bOut md Q b c))) acc []) (by simp)
    refine Code.Runs.of (Code.seq_runs r₁ (Code.seq_runs r₂ (Code.seq_runs r₃ (Code.seq_runs r₄
      (Code.bind_runs (peek_runs_cons (x := x) (xs := xs) (by simp [hS₄, hinp, hx]))
        (Code.seq_runs r₅ (Code.seq_runs r₆ r₇))))))) ?_ ?_
    · nlinarith
    · clear r₁ r₂ r₃ r₄ r₅ r₆ r₇
      simp only [List.tail_cons, List.take_succ_cons, List.take_zero, List.map_cons,
        List.map_nil, encList_cons, encList_nil, List.append_nil]
      rw [hS₄]
      store_ext

private theorem zipWith_cons_left {α β γ : Type} (g : α → β → γ) (r : α) (rs : List α)
    (bs : List β) :
    List.zipWith g (r :: rs) bs = (bs.take 1).map (g r) ++ List.zipWith g rs bs.tail := by
  cases bs <;> simp

private theorem encList_append (l l' : List ℕ) : encList (l ++ l') = encList l ++ encList l' := by
  simp [encList]

private theorem rows_runs (md : Bool) {Q W K : ℕ} (hQW : (encodeNat Q).length ≤ W) :
    ∀ (rs : List (List ℕ)) (bs : List ℕ) (S : Stk → List Bool),
    S rows = encRows rs → S inp = encList bs → S row = [] → S acc = [] → S orow = [] →
    S q = encodeNat Q → Clean S →
    (∀ r ∈ rs, ∀ a ∈ r, (encodeNat a).length ≤ W) → (∀ b ∈ bs, (encodeNat b).length ≤ W) →
    (∀ r ∈ rs, r.length ≤ K) →
    (whileSome rows (rowCode md)).Runs
      ((rs.map fun r => r.length + 1).sum * (1000 * (W + K + 1)) + 2 * rs.length + 2) S ()
      (update (update (update (update S rows []) orows
        ((encRows (rs.map fun r => r.map (outVal md Q))).reverse ++ S orows)) inp
        (encList (bs.drop rs.length))) obs
        ((encList (List.zipWith (fun r b => bOut md Q b (rowAcc md Q r)) rs bs)).reverse ++
          S obs))
  | [], bs, S, hrows, hinp, _, _, _, _, _, _, _, _ => by
    refine Code.Runs.of (whileSome_stop hrows) (by simp) ?_
    have h0 : S rows = [] := hrows
    simp only [List.map_nil, encRows_nil, List.reverse_nil, List.nil_append, List.length_nil,
      List.drop_zero, List.zipWith_nil_left, encList_nil]
    rw [← hinp]
    store_ext
  | r :: rs, bs, S, hrows, hinp, hrow, hacc, horow, hQ, hC, hrW, hbW, hrK => by
    have hrows' : S rows = delimit (encList r) ++ encRows rs := hrows
    obtain ⟨x, xs, hx⟩ := delimit_append_eq_cons (encList r) (encRows rs)
    have r₁ := row_runs md hQW hrows' hinp hrow hacc horow hQ hC (hrW r (by simp)) hbW
      (hrK r (by simp))
    have r₂ := rows_runs md hQW rs bs.tail
      (update (update (update (update S rows (encRows rs)) orows
        ((delimit (encList (r.map (outVal md Q)))).reverse ++ S orows)) inp
        (encList bs.tail)) obs
        ((encList ((bs.take 1).map fun b => bOut md Q b (rowAcc md Q r))).reverse ++ S obs))
      (by simp) (by simp) (by simp [hrow]) (by simp [hacc]) (by simp [horow]) (by simp [hQ])
      (clean_update (clean_update (clean_update (clean_update hC (by simp) _) (by simp) _)
        (by simp) _) (by simp) _)
      (fun r' hr' => hrW r' (by simp [hr'])) (fun b hb => hbW b (List.mem_of_mem_tail hb))
      (fun r' hr' => hrK r' (by simp [hr']))
    refine Code.Runs.of (whileSome_step (hrows'.trans hx) r₁ r₂) ?_ ?_
    · simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith
    · clear r₁ r₂
      simp only [List.map_cons, encRows_cons, List.reverse_append, List.append_assoc,
        List.length_cons, List.drop_tail, zipWith_cons_left, encList_append]
      store_ext

/-- Copy the modulus, dimension and sample count onto `oacc`, keep the modulus on `q` and
read the rows onto `rows`. -/
private def headerCode : Code Stk Unit :=
  (readFrame inp q tmp).seq ((copy q q1 tmp).seq ((frameOut q1 oacc).seq
  ((readFrame inp nb tmp).seq ((frameOut nb oacc).seq
  ((readFrame inp nb tmp).seq ((frameOut nb oacc).seq (readFrame inp rows tmp)))))))

/-- Move the output from `oacc`, `orows` and `obs` onto `res`, emptying `inp` and `q`. -/
private def assembleCode : Code Stk Unit :=
  (drain inp).seq ((move orows orows2).seq ((frameOut orows2 oacc).seq
  ((move obs obs2).seq ((move obs2 oacc).seq ((drain q).seq (move oacc res))))))

/-- The whole machine: copy the header, transform the rows and the right-hand side, and
assemble the output on `res`. -/
private def mainCode (md : Bool) : Code Stk Unit :=
  headerCode.seq ((whileSome rows (rowCode md)).seq assembleCode)

/-- The map computed by the machine for mode `md`, on every input. -/
private def sampleMap (md : Bool) (x : ℕ × ℕ × ℕ × List (List ℕ) × List ℕ) :
    ℕ × ℕ × ℕ × List (List ℕ) × List ℕ :=
  (x.1, x.2.1, x.2.2.1, x.2.2.2.1.map (fun r => r.map (outVal md x.1)),
    List.zipWith (fun r b => bOut md x.1 b (rowAcc md x.1 r)) x.2.2.2.1 x.2.2.2.2)

private theorem bitEncode_rows (rs : List (List ℕ)) : bitEncode rs = encRows rs := by
  change ((rs.map bitEncode).map delimit).flatten = _
  simp [encRows, Function.comp_def, bitEncode_listNat]

private theorem bitEncode_sample (Q n m : ℕ) (rs : List (List ℕ)) (bs : List ℕ) :
    bitEncode (Q, n, m, rs, bs) = delimit (encodeNat Q) ++ (delimit (encodeNat n) ++
      (delimit (encodeNat m) ++ (delimit (encRows rs) ++ encList bs))) := by
  change delimit (bitEncode Q) ++ (delimit (bitEncode n) ++ (delimit (bitEncode m) ++
    (delimit (bitEncode rs) ++ bitEncode bs))) = _
  rw [bitEncode_rows, bitEncode_listNat]
  rfl

private theorem length_encList_ge (l : List ℕ) : l.length ≤ (encList l).length := by
  simp [encList, Function.comp_def]

private theorem length_encodeNat_le_encList :
    ∀ (l : List ℕ), ∀ a ∈ l, (encodeNat a).length ≤ (encList l).length
  | [], _, h => by simp at h
  | b :: l, a, h => by
    rw [encList_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := length_encodeNat_le_encList l a h; omega

private theorem length_encList_le_encRows : ∀ (rs : List (List ℕ)), ∀ r ∈ rs,
    (encList r).length ≤ (encRows rs).length
  | [], _, h => by simp at h
  | r' :: rs, r, h => by
    rw [encRows_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := length_encList_le_encRows rs r h; omega

private theorem rowsSum_le : ∀ rs : List (List ℕ),
    (rs.map fun r => r.length + 1).sum ≤ (encRows rs).length
  | [] => by simp
  | r :: rs => by
    have := rowsSum_le rs
    have := length_encList_ge r
    rw [encRows_cons, List.length_append, length_delimit, List.map_cons, List.sum_cons]
    omega

private theorem length_encRows_le_mul {W : ℕ} : ∀ rs : List (List ℕ),
    (∀ r ∈ rs, ∀ a ∈ r, (encodeNat a).length ≤ W) →
    (encRows rs).length ≤ (rs.map fun r => r.length + 1).sum * (4 * W + 3)
  | [], _ => by simp
  | r :: rs, h => by
    have h₁ := length_encRows_le_mul rs (fun r' hr' => h r' (by simp [hr']))
    have h₂ := length_encList_le_mul r (h r (by simp))
    rw [encRows_cons, List.length_append, length_delimit, List.map_cons, List.sum_cons]
    nlinarith

private theorem length_zipWith_le {α β γ : Type} (g : α → β → γ) (l : List α) (l' : List β) :
    (List.zipWith g l l').length ≤ l'.length := by
  simp

private theorem bOut_mem_bound (md : Bool) {Q W K : ℕ} (hQW : (encodeNat Q).length ≤ W)
    {rs : List (List ℕ)} {bs : List ℕ} (hrW : ∀ r ∈ rs, ∀ a ∈ r, (encodeNat a).length ≤ W)
    (hbW : ∀ b ∈ bs, (encodeNat b).length ≤ W) (hrK : ∀ r ∈ rs, r.length ≤ K) :
    ∀ v ∈ List.zipWith (fun r b => bOut md Q b (rowAcc md Q r)) rs bs,
      (encodeNat v).length ≤ W + K + 1 := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  rw [List.getElem_zipWith]
  have hi' : i < rs.length ∧ i < bs.length := by simpa using hi
  apply len_bOut md (hbW _ (List.getElem_mem hi'.2)) _ hQW
  exact len_fold md hQW _ 0 (hrW _ (List.getElem_mem hi'.1)) (hrK _ (List.getElem_mem hi'.1))
    (by simp; have := hrK _ (List.getElem_mem hi'.1); omega)

private theorem clean_empty : Clean (fun _ => []) := by simp [Clean]

private theorem header_runs (eQ en em R B : List Bool) :
    headerCode.Runs (18 * eQ.length + 11 * en.length + 11 * em.length + 7 * R.length + 29)
      (update (fun _ => []) inp (delimit eQ ++ (delimit en ++ (delimit em ++ (delimit R ++ B)))))
      () (update (update (update (update (fun _ => []) inp B) q eQ) oacc
        ((delimit em).reverse ++ ((delimit en).reverse ++ (delimit eQ).reverse))) rows R) := by
  have s₁ := readFrame_runs (src := inp) (dst := q) (t := tmp) (by decide) (by decide)
    (by decide) (p := eQ) (rest := delimit en ++ (delimit em ++ (delimit R ++ B)))
    (S := update (fun _ => []) inp (delimit eQ ++ (delimit en ++ (delimit em ++
      (delimit R ++ B))))) (by simp) (by simp)
  have s₂ := copy_runs (a := q) (u := q1) (t := tmp) (by decide) (by decide) (by decide)
    (xs := eQ) (S := update (update (fun _ => []) inp (delimit en ++ (delimit em ++
      (delimit R ++ B)))) q eQ) (by simp) (by simp)
  have s₃ := frameOut_runs (src := q1) (dst := oacc) (by decide) eQ
    (update (update (update (fun _ => []) inp (delimit en ++ (delimit em ++
      (delimit R ++ B)))) q eQ) q1 eQ) (by simp)
  have s₄ := readFrame_runs (src := inp) (dst := nb) (t := tmp) (by decide) (by decide)
    (by decide) (p := en) (rest := delimit em ++ (delimit R ++ B))
    (S := update (update (update (fun _ => []) inp (delimit en ++ (delimit em ++
      (delimit R ++ B)))) q eQ) oacc (delimit eQ).reverse) (by simp) (by simp)
  have s₅ := frameOut_runs (src := nb) (dst := oacc) (by decide) en
    (update (update (update (update (fun _ => []) inp (delimit em ++ (delimit R ++ B))) q eQ)
      oacc (delimit eQ).reverse) nb en) (by simp)
  have s₆ := readFrame_runs (src := inp) (dst := nb) (t := tmp) (by decide) (by decide)
    (by decide) (p := em) (rest := delimit R ++ B)
    (S := update (update (update (fun _ => []) inp (delimit em ++ (delimit R ++ B))) q eQ) oacc
      ((delimit en).reverse ++ (delimit eQ).reverse)) (by simp) (by simp)
  have s₇ := frameOut_runs (src := nb) (dst := oacc) (by decide) em
    (update (update (update (update (fun _ => []) inp (delimit R ++ B)) q eQ) oacc
      ((delimit en).reverse ++ (delimit eQ).reverse)) nb em) (by simp)
  have s₈ := readFrame_runs (src := inp) (dst := rows) (t := tmp) (by decide) (by decide)
    (by decide) (p := R) (rest := B)
    (S := update (update (update (fun _ => []) inp (delimit R ++ B)) q eQ) oacc
      ((delimit em).reverse ++ ((delimit en).reverse ++ (delimit eQ).reverse))) (by simp)
      (by simp)
  refine Code.Runs.of (Code.seq_runs (Code.Runs.store s₁ (by stk_ext))
    (Code.seq_runs (Code.Runs.store s₂ (by stk_ext))
    (Code.seq_runs (Code.Runs.store s₃ (by stk_ext))
    (Code.seq_runs (Code.Runs.store s₄ (by stk_ext))
    (Code.seq_runs (Code.Runs.store s₅ (by stk_ext))
    (Code.seq_runs (Code.Runs.store s₆ (by stk_ext))
    (Code.seq_runs (Code.Runs.store s₇ (by stk_ext)) s₈))))))) (by omega) (by stk_ext)

private theorem assemble_runs (D eQ H R' B' : List Bool) :
    assembleCode.Runs (2 * D.length + 13 * R'.length + 9 * B'.length + 2 * eQ.length +
        3 * H.length + 20)
      (update (update (update (update (update (fun _ => []) inp D) q eQ) oacc H) orows
        R'.reverse) obs B'.reverse) ()
      (update (fun _ => []) res (H.reverse ++ (delimit R' ++ B'))) := by
  refine Code.Runs.of (Code.seq_runs (drain_runs inp _ _ rfl)
    (Code.seq_runs (move_runs (a := orows) (b := orows2) (by decide) _ _ rfl)
    (Code.seq_runs (frameOut_runs (src := orows2) (dst := oacc) (by decide) _ _ rfl)
    (Code.seq_runs (move_runs (a := obs) (b := obs2) (by decide) _ _ rfl)
    (Code.seq_runs (move_runs (a := obs2) (b := oacc) (by decide) _ _ rfl)
    (Code.seq_runs (drain_runs q _ _ rfl)
      (move_runs (a := oacc) (b := res) (by decide) _ _ rfl))))))) ?_ ?_
  · simp
    omega
  · stk_ext

private theorem main_runs (md : Bool) (Q n m : ℕ) (rs : List (List ℕ)) (bs : List ℕ) :
    (mainCode md).Runs (5000 * ((bitEncode (Q, n, m, rs, bs)).length + 1) ^ 2)
      (update (fun _ => []) inp (bitEncode (Q, n, m, rs, bs))) ()
      (update (fun _ => []) res (bitEncode (sampleMap md (Q, n, m, rs, bs)))) := by
  have hlen := congrArg List.length (bitEncode_sample Q n m rs bs)
  simp only [List.length_append, length_delimit] at hlen
  generalize hN : (bitEncode (Q, n, m, rs, bs)).length = N at hlen ⊢
  rw [bitEncode_sample, show sampleMap md (Q, n, m, rs, bs) = (Q, n, m,
    rs.map (fun r => r.map (outVal md Q)),
    List.zipWith (fun r b => bOut md Q b (rowAcc md Q r)) rs bs) from rfl, bitEncode_sample]
  have hQW : (encodeNat Q).length ≤ N := by omega
  have hrW : ∀ r ∈ rs, ∀ a ∈ r, (encodeNat a).length ≤ N := fun r hr a ha =>
    (length_encodeNat_le_encList r a ha).trans
      ((length_encList_le_encRows rs r hr).trans (by omega))
  have hbW : ∀ b ∈ bs, (encodeNat b).length ≤ N := fun b hb =>
    (length_encodeNat_le_encList bs b hb).trans (by omega)
  have hrK : ∀ r ∈ rs, r.length ≤ N := fun r hr =>
    (length_encList_ge r).trans ((length_encList_le_encRows rs r hr).trans (by omega))
  have hP := rowsSum_le rs
  have hF : rs.length ≤ (rs.map fun r => r.length + 1).sum := by
    clear hlen hN hrW hrK hP
    induction rs with
    | nil => simp
    | cons r rs ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have hR' := length_encRows_le_mul (W := N + 1) (rs.map fun r => r.map (outVal md Q))
    (fun r hr a ha => by
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact len_outVal md (hrW r₀ hr₀ a₀ ha₀) hQW)
  have hsum' : ((rs.map fun r => r.map (outVal md Q)).map fun r => r.length + 1).sum =
      (rs.map fun r => r.length + 1).sum := by simp [Function.comp_def]
  rw [hsum'] at hR'
  have hB' := length_encList_le_mul (W := N + N + 1)
    (List.zipWith (fun r b => bOut md Q b (rowAcc md Q r)) rs bs)
    (bOut_mem_bound md hQW hrW hbW hrK)
  have hZ : (List.zipWith (fun r b => bOut md Q b (rowAcc md Q r)) rs bs).length ≤ N :=
    (length_zipWith_le _ _ _).trans ((length_encList_ge bs).trans (by omega))
  have hdrop : (encList (bs.drop rs.length)).length ≤ (encList bs).length := by
    conv_rhs => rw [← List.take_append_drop rs.length bs, encList_append, List.length_append]
    omega
  have s₂ := rows_runs md (W := N) (K := N) hQW rs bs
    (update (update (update (update (fun _ => []) inp (encList bs)) q (encodeNat Q)) oacc
      ((delimit (encodeNat m)).reverse ++ ((delimit (encodeNat n)).reverse ++
        (delimit (encodeNat Q)).reverse))) rows (encRows rs))
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (clean_update (clean_update (clean_update (clean_update clean_empty (by simp) _)
      (by simp) _) (by simp) _) (by simp) _) hrW hbW hrK
  have s₃ := assemble_runs (encList (bs.drop rs.length)) (encodeNat Q)
    ((delimit (encodeNat m)).reverse ++ ((delimit (encodeNat n)).reverse ++
      (delimit (encodeNat Q)).reverse))
    (encRows (rs.map fun r => r.map (outVal md Q)))
    (encList (List.zipWith (fun r b => bOut md Q b (rowAcc md Q r)) rs bs))
  refine Code.Runs.of (Code.seq_runs (header_runs _ _ _ _ _) (Code.seq_runs
    (Code.Runs.store s₂ (by stk_ext)) s₃)) ?_ (by simp)
  simp only [List.length_append, List.length_reverse, length_delimit]
  have h₁ : (rs.map fun r => r.length + 1).sum * (1000 * (N + N + 1)) ≤
      N * (1000 * (N + N + 1)) := Nat.mul_le_mul_right _ (by omega)
  have h₂ : (rs.map fun r => r.length + 1).sum * (4 * (N + 1) + 3) ≤ N * (4 * (N + 1) + 3) :=
    Nat.mul_le_mul_right _ (by omega)
  have h₃ : (List.zipWith (fun r b => bOut md Q b (rowAcc md Q r)) rs bs).length *
      (2 * (N + N + 1) + 1) ≤ N * (2 * (N + N + 1) + 1) := Nat.mul_le_mul_right _ hZ
  nlinarith

/-- The sample machine for mode `md`: `mainCode`, then a halting step resetting the state. -/
private def machine (md : Bool) : FinTM2 where
  K := Stk
  k₀ := inp
  k₁ := res
  Γ := fun _ => Bool
  Λ := (mainCode md).Lab ⊕ Unit
  main := Sum.inl (mainCode md).start
  σ := Bool
  initialState := false
  Γk₀Fin := (inferInstance : Fintype Bool)
  m
    | .inl l => (mainCode md).prog Sum.inl (fun _ => Sum.inr ()) l
    | .inr () => .load (fun _ => false) .halt

private theorem machine_run (md : Bool) (x : ℕ × ℕ × ℕ × List (List ℕ) × List ℕ) :
    ∃ n, n ≤ 5000 * ((bitEncode x).length + 1) ^ 2 + 1 ∧
      (flip bind (machine md).step)^[n] (initList (machine md) (bitEncode x)) =
        some (haltList (machine md) (bitEncode (sampleMap md x))) := by
  obtain ⟨Q, n, m, rs, bs⟩ := x
  obtain ⟨w, k, hk, hrun⟩ := main_runs md Q n m rs bs ((mainCode md).Lab ⊕ Unit)
    (machine md).m Sum.inl (fun _ => Sum.inr ()) (fun _ => rfl) false
  have hhalt : Run (machine md).m 1
      ⟨some (Sum.inr ()), w, update (fun _ => []) res
        (bitEncode (sampleMap md (Q, n, m, rs, bs)))⟩
      ⟨none, false, update (fun _ => []) res (bitEncode (sampleMap md (Q, n, m, rs, bs)))⟩ :=
    Run.single rfl
  refine ⟨k + 1, by omega, ?_⟩
  have e₁ : initList (machine md) (bitEncode (Q, n, m, rs, bs)) =
      ⟨some (Sum.inl (mainCode md).start), false,
        update (fun _ => []) inp (bitEncode (Q, n, m, rs, bs))⟩ := by
    simp only [initList]
    congr 1
    funext j
    by_cases hj : j = inp
    · subst hj; rfl
    · rw [dite_eq_right (show ¬j = (machine md).k₀ from hj)]
      exact (update_of_ne (f := fun _ : Stk => ([] : List Bool)) hj _).symm
  have e₂ : haltList (machine md) (bitEncode (sampleMap md (Q, n, m, rs, bs))) =
      ⟨none, false, update (fun _ => []) res (bitEncode (sampleMap md (Q, n, m, rs, bs)))⟩ := by
    simp only [haltList]
    congr 1
    funext j
    by_cases hj : j = res
    · subst hj; rfl
    · rw [dite_eq_right (show ¬j = (machine md).k₁ from hj)]
      exact (update_of_ne (f := fun _ : Stk => ([] : List Bool)) hj _).symm
  rw [e₁, e₂]
  exact hrun.trans hhalt

private theorem machine_outputs (md : Bool) (x : ℕ × ℕ × ℕ × List (List ℕ) × List ℕ) :
    Nonempty (TM2OutputsInTime (machine md) ((bitEncode x).map (Equiv.refl Bool).invFun)
      (some ((bitEncode (sampleMap md x)).map (Equiv.refl Bool).invFun))
      ((5000 * (Polynomial.X + 1) ^ 2 + 1 : Polynomial ℕ).eval (bitEncode x).length)) := by
  obtain ⟨n, hn, h⟩ := machine_run md x
  refine ⟨⟨⟨n, ?_⟩, ?_⟩⟩
  · erw [List.map_id, List.map_id]
    exact h
  · simpa using hn

private theorem isPolyTime_sampleMap (md : Bool) :
    MetaMathlibExt.ComplexityTheory.IsPolyTime (sampleMap md) :=
  ⟨{ tm := machine md
     inputAlphabet := Equiv.refl Bool
     outputAlphabet := Equiv.refl Bool
     time := 5000 * (Polynomial.X + 1) ^ 2 + 1
     outputsFun := fun x => Classical.choice (machine_outputs md x) }⟩

/-! ### The machines on samples -/

private theorem modAdd_val {q : ℕ} [NeZero q]
    (x y : ZMod q) : modAdd q x.val y.val = (x + y).val := by
  rw [ZMod.val_add]
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  unfold modAdd condSub
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

private theorem modAdd_sub_val {q : ℕ} [NeZero q]
    (x y : ZMod q) : modAdd q x.val (q - y.val) = (x - y).val := by
  by_cases hy : y = 0
  · subst hy
    have hx := ZMod.val_lt x
    simp only [ZMod.val_zero, Nat.sub_zero, sub_zero, modAdd, condSub]
    rw [ite_eq_left (by omega)]
    omega
  · rw [show q - y.val = (-y).val by rw [ZMod.neg_val, ite_eq_right hy], modAdd_val,
      sub_eq_add_neg]

/-- For odd `q`, `2` is a unit modulo `q`. -/
private theorem isUnit_two {q : ℕ} (hq : Odd q) : IsUnit (2 : ZMod q) := by
  simpa using (ZMod.isUnit_iff_coprime 2 q).mpr (Odd.coprime_two_left hq)

private theorem halfMod_val {q : ℕ} [NeZero q] (hq : Odd q) (x : ZMod q) :
    halfMod q x.val = ((2 : ZMod q)⁻¹ * x).val := by
  have hv := ZMod.val_lt x
  obtain ⟨k, hk⟩ := hq
  have hlt : halfMod q x.val < q := by unfold halfMod; split_ifs <;> omega
  have h2 : (2 : ZMod q) * ((halfMod q x.val : ℕ) : ZMod q) = x := by
    have e : 2 * halfMod q x.val = x.val + if x.val % 2 = 1 then q else 0 := by
      unfold halfMod; split_ifs <;> omega
    have e' := congrArg (fun t : ℕ => (t : ZMod q)) e
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, ZMod.natCast_zmod_val] at e'
    rw [e']
    split_ifs <;> simp
  have hinv : (2 : ZMod q)⁻¹ * 2 = 1 := ZMod.inv_mul_of_unit _ (isUnit_two ⟨k, hk⟩)
  conv_rhs => rw [← h2, ← mul_assoc, hinv, one_mul]
  rw [ZMod.val_cast_of_lt hlt]

private theorem foldl_modAdd {q : ℕ} [NeZero q] (g : ℕ → ℕ) (φ : ZMod q → ZMod q)
    (hg : ∀ x : ZMod q, g x.val = (φ x).val) :
    ∀ (l : List (ZMod q)) (c : ZMod q),
      (l.map ZMod.val).foldl (fun c a => modAdd q c (g a)) c.val = (c + (l.map φ).sum).val
  | [], c => by simp
  | x :: l, c => by
    rw [List.map_cons, List.foldl_cons, hg, modAdd_val, foldl_modAdd g φ hg l, List.map_cons,
      List.sum_cons, add_assoc]

private theorem zipWith_ofFn {α β γ : Type} {m : ℕ} (g : α → β → γ) (a : Fin m → α)
    (b : Fin m → β) :
    List.zipWith g (List.ofFn a) (List.ofFn b) = List.ofFn fun i => g (a i) (b i) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

private theorem rowAcc_val {q : ℕ} [NeZero q]
    (md : Bool) (hq : Odd q) {n : ℕ} (r : Fin n → ZMod q) :
    rowAcc md q (List.ofFn fun j => (r j).val) =
      (∑ j, (if md then (2 : ZMod q)⁻¹ * r j else r j)).val := by
  have h := foldl_modAdd (accVal md q) (fun x => if md then (2 : ZMod q)⁻¹ * x else x)
    (fun x => by cases md <;> simp [accVal, halfMod_val hq]) (List.ofFn r) 0
  simp only [ZMod.val_zero, zero_add, List.map_ofFn, List.sum_ofFn, Function.comp_def] at h
  exact h

private theorem sampleMap_binaryToSign {q : ℕ} [NeZero q]
    (hq : Odd q) {n m : ℕ} (p : BinarySignSample q n m) :
    sampleMap true (binarySignSampleData p) = binarySignSampleData (binaryToSign p) := by
  obtain ⟨A, b⟩ := p
  simp only [sampleMap, binarySignSampleData, binaryToSign, Prod.mk.injEq, true_and]
  constructor
  · simp only [List.map_ofFn, Function.comp_def]
    congr 1
    funext i
    congr 1
    funext j
    simp [outVal, halfMod_val hq]
  · rw [zipWith_ofFn]
    congr 1
    funext i
    simp only [bOut, ite_true, rowAcc_val true hq, Pi.sub_apply, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, smul_eq_mul, mul_one]
    exact modAdd_sub_val _ _

private theorem sampleMap_signToBinary {q : ℕ} [NeZero q]
    (hq : Odd q) {n m : ℕ} (p : BinarySignSample q n m) :
    sampleMap false (binarySignSampleData p) = binarySignSampleData (signToBinary p) := by
  obtain ⟨A, b⟩ := p
  simp only [sampleMap, binarySignSampleData, signToBinary, Prod.mk.injEq, true_and]
  constructor
  · simp only [List.map_ofFn, Function.comp_def]
    congr 1
    funext i
    congr 1
    funext j
    simp [outVal, modAdd_val, two_mul]
  · rw [zipWith_ofFn]
    congr 1
    funext i
    simp only [bOut, Bool.false_eq_true, ite_false, rowAcc_val false hq, Pi.add_apply,
      Matrix.mulVec, dotProduct, mul_one]
    exact modAdd_val _ _

end Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret.SampleTM

namespace Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret

open Cslib.Probability.PMF (uniformOfFintype uniformOfFinset)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open scoped Matrix

/-- Coordinatewise maps commute with independent sampling. -/
private theorem integerIID_map (g : ℤ → ℤ) :
    ∀ (n : ℕ) (χ : PMF ℤ), (integerIID n χ).map (fun s => g ∘ s) = integerIID n (χ.map g)
  | 0, χ => by
    simp only [integerIID, PMF.pure_map]
    congr 1
    funext i
    exact i.elim0
  | n + 1, χ => by
    simp only [integerIID, PMF.map_bind, PMF.bind_map]
    congr 1
    funext z
    rw [Function.comp_apply, ← integerIID_map g n χ, PMF.map_comp, PMF.map_comp]
    congr 1
    funext t
    exact Fin.comp_cons g z t

/-- An injective map sends a uniform law on a finite set to the uniform law on its image. -/
private theorem uniformOfFinset_map {α β : Type} [DecidableEq β] (s : Finset α)
    (hs : s.Nonempty) (g : α → β) (hg : Function.Injective g) :
    (uniformOfFinset s hs).map g = uniformOfFinset (s.image g) (hs.image g) := by
  classical
  ext b
  rw [PMF.map_apply, Cslib.Probability.PMF.uniformOfFinset_apply]
  by_cases hb : b ∈ s.image g
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [tsum_eq_single a]
    · simp [ha, Finset.card_image_of_injective s hg, Finset.mem_image_of_mem g ha]
    · intro a' ha'
      simp [hg.ne ha'.symm]
  · rw [ite_eq_right hb]
    refine (tsum_congr fun a => ?_).trans tsum_zero
    split_ifs with h
    · subst h
      simp only [Cslib.Probability.PMF.uniformOfFinset_apply]
      exact ite_eq_right fun ha => hb (Finset.mem_image_of_mem g ha)
    · rfl

/-- Reindexing a uniform draw by a bijection does not change a bind over it. -/
private theorem bind_uniform_equiv {α β : Type} [Fintype α] [Nonempty α] (e : α ≃ α)
    (F : α → PMF β) :
    (uniformOfFintype α).bind (fun a => F (e a)) = (uniformOfFintype α).bind F := by
  conv_rhs => rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv e]
  rw [PMF.bind_map]
  rfl

/-- Reindexing a uniform draw by a bijection does not change its image law. -/
private theorem map_uniform_equiv {α β : Type} [Fintype α] [Nonempty α] (e : α ≃ α)
    (F : α → β) :
    (uniformOfFintype α).map (fun a => F (e a)) = (uniformOfFintype α).map F := by
  conv_rhs => rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv e]
  rw [PMF.map_comp]
  rfl

/-- **Binary and sign secrets give equivalent LWE problems for every odd modulus.**
Let `q` be odd (`q = 1` included), let the dimension `n` and the sample count `m` be any natural
numbers (zero included), and let `χ` be any law on residues modulo `q`, from which each of the
`m` errors of an LWE sample is drawn independently. Let `u` be the all-ones vector,
`σ(s) = 2s - u` and `τ(s) = 2⁻¹(s + u)`, and let `φ(A,b) = (2⁻¹ A, b - (2⁻¹ A)u)` and
`ψ(A,b) = (2A, b + Au)` be `binaryToSign` and `signToBinary`. Then:

* `σ` sends the uniform binary secret, reduced modulo `q`, to the uniform sign secret, reduced
  modulo `q`, and `τ` sends the latter back to the former;
* applying `φ` to the LWE sample and `σ` to its secret sends the joint law of a binary-secret
  LWE sample and its secret to the sign-secret joint law, and `ψ` with `τ` sends it back;
* `φ` sends the binary-secret LWE sample law to the sign-secret one, and `ψ` sends it back;
* `φ` and `ψ` preserve the uniform law on pairs `(A, b)`;
* `φ(A, As + e) = (2⁻¹ A, (2⁻¹ A)σ(s) + e)` and `ψ(A, As + e) = (2A, (2A)τ(s) + e)` for every
  matrix `A`, secret `s` and error vector `e`;
* for every finite nonempty type of independent uniform coins and every distinguisher `D`, the
  advantage of `D` after `φ` against binary-secret LWE equals that of `D` against sign-secret
  LWE, and the advantage of `D` after `ψ` against sign-secret LWE equals that of `D` against
  binary-secret LWE;
* one pair of polynomial-time algorithms computes `φ` and `ψ` uniformly over all odd `q'` and
  all `n'` and `m'`. Their inputs and outputs are `(q',n',m',A,b)`, with residues represented by
  their least nonnegative representatives, matrices by lists of rows and vectors by lists, using
  the binary natural-number and self-delimiting product and list encodings, and time is
  polynomial in the total encoded input length.

Source: [D. Micciancio, *On the Hardness of Learning With Errors with Binary Secrets*
(Lemmas 2.12 and 2.13 and the remark before them, p. 9)][micciancio2018binary], for odd moduli and
positive dimensions and sample counts; zero dimensions and sample counts are derived here. -/
public theorem binaryAndSignSecretsEquivalent_of_odd {q n m : ℕ} [NeZero q]
    (hqodd : Odd q) (χ : PMF (ZMod q)) :
    let u : Fin n → ZMod q := fun _ => 1
    let σ : (Fin n → ZMod q) → (Fin n → ZMod q) := fun s => (2 : ZMod q) • s - u
    let τ : (Fin n → ZMod q) → (Fin n → ZMod q) := fun s => (2 : ZMod q)⁻¹ • (s + u)
    let μ₀₁ := modularSecrets q (binarySecrets n)
    let μsign := modularSecrets q (signSecrets n)
    let U := uniformOfFintype (BinarySignSample q n m)
    μ₀₁.map σ = μsign ∧
    μsign.map τ = μ₀₁ ∧
    (secretJoint (m := m) μ₀₁ χ).map (fun ω => (binaryToSign ω.1, σ ω.2)) =
      secretJoint (m := m) μsign χ ∧
    (secretJoint (m := m) μsign χ).map (fun ω => (signToBinary ω.1, τ ω.2)) =
      secretJoint (m := m) μ₀₁ χ ∧
    (secretLaw (m := m) μ₀₁ χ).map binaryToSign = secretLaw (m := m) μsign χ ∧
    (secretLaw (m := m) μsign χ).map signToBinary = secretLaw (m := m) μ₀₁ χ ∧
    U.map binaryToSign = U ∧
    U.map signToBinary = U ∧
    (∀ (A : Matrix (Fin m) (Fin n) (ZMod q)) (s : Fin n → ZMod q)
      (e : Fin m → ZMod q),
      binaryToSign (A, A *ᵥ s + e) =
        ((2 : ZMod q)⁻¹ • A, ((2 : ZMod q)⁻¹ • A) *ᵥ σ s + e) ∧
      signToBinary (A, A *ᵥ s + e) =
        ((2 : ZMod q) • A, ((2 : ZMod q) • A) *ᵥ τ s + e)) ∧
    (∀ (S : Type) [Fintype S] [Nonempty S]
      (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Bool),
      secretAdvantage μ₀₁ χ
          (fun A b c => D (binaryToSign (A, b)).1 (binaryToSign (A, b)).2 c) =
        secretAdvantage μsign χ D ∧
      secretAdvantage μsign χ
          (fun A b c => D (signToBinary (A, b)).1 (signToBinary (A, b)).2 c) =
        secretAdvantage μ₀₁ χ D) ∧
    (∃ f g : (ℕ × ℕ × ℕ × List (List ℕ) × List ℕ) →
        (ℕ × ℕ × ℕ × List (List ℕ) × List ℕ),
      IsPolyTime f ∧ IsPolyTime g ∧
      ∀ (q' n' m' : ℕ) [NeZero q'], Odd q' →
        ∀ p : BinarySignSample q' n' m',
          f (binarySignSampleData p) = binarySignSampleData (binaryToSign p) ∧
          g (binarySignSampleData p) = binarySignSampleData (signToBinary p)) := by
  intro u σ τ μ₀₁ μsign U
  have h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (SampleTM.isUnit_two hqodd)
  have h2' : (2 : ZMod q)⁻¹ * (2 : ZMod q) = 1 :=
    ZMod.inv_mul_of_unit _ (SampleTM.isUnit_two hqodd)
  -- `τ` undoes `σ`
  have hτσ : ∀ s, τ (σ s) = s := by
    intro s
    simp only [τ, σ, sub_add_cancel, smul_smul, h2', one_smul]
  -- integer-level form of the secret map `σ`
  have hσ : σ ∘ reduceSecret q = reduceSecret q ∘ fun s => (fun z : ℤ => 2 * z - 1) ∘ s := by
    funext s
    funext i
    simp [σ, u, reduceSecret]
  have himage : ({0, 1} : Finset ℤ).image (fun z : ℤ => 2 * z - 1) = {-1, 1} := by decide
  have hinj : Function.Injective (fun z : ℤ => 2 * z - 1) := by
    intro a b h
    simp only at h
    omega
  have h1 : μ₀₁.map σ = μsign := by
    simp only [μ₀₁, μsign, modularSecrets, binarySecrets, signSecrets, PMF.map_comp, hσ]
    rw [← PMF.map_comp, integerIID_map, uniformOfFinset_map _ _ _ hinj]
    congr 2
  have h1' : μsign.map τ = μ₀₁ := by
    rw [← h1, PMF.map_comp]
    have : τ ∘ σ = id := funext hτσ
    rw [this, PMF.map_id]
  -- coupling identities
  have hc₁ : ∀ (A : Matrix (Fin m) (Fin n) (ZMod q)) (s : Fin n → ZMod q) (e : Fin m → ZMod q),
      binaryToSign (A, A *ᵥ s + e) =
        ((2 : ZMod q)⁻¹ • A, ((2 : ZMod q)⁻¹ • A) *ᵥ σ s + e) := by
    intro A s e
    have key : ((2 : ZMod q)⁻¹ • A) *ᵥ ((2 : ZMod q) • s) = A *ᵥ s := by
      rw [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, h2, one_smul]
    simp only [binaryToSign, σ, u, Matrix.mulVec_sub, key, Prod.mk.injEq, true_and]
    abel
  have hc₂ : ∀ (A : Matrix (Fin m) (Fin n) (ZMod q)) (s : Fin n → ZMod q) (e : Fin m → ZMod q),
      signToBinary (A, A *ᵥ s + e) =
        ((2 : ZMod q) • A, ((2 : ZMod q) • A) *ᵥ τ s + e) := by
    intro A s e
    have key : ((2 : ZMod q) • A) *ᵥ ((2 : ZMod q)⁻¹ • (s + u)) = A *ᵥ s + A *ᵥ u := by
      rw [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, h2', one_smul, Matrix.mulVec_add]
    simp only [signToBinary, τ, key, Prod.mk.injEq, true_and, u]
    abel
  -- the sample maps are mutually inverse bijections
  have hst : ∀ p : BinarySignSample q n m, signToBinary (binaryToSign p) = p := by
    rintro ⟨A, b⟩
    simp only [binaryToSign, signToBinary, smul_smul, h2, one_smul, sub_add_cancel]
  have hts : ∀ p : BinarySignSample q n m, binaryToSign (signToBinary p) = p := by
    rintro ⟨A, b⟩
    simp only [binaryToSign, signToBinary, smul_smul, h2', one_smul, add_sub_cancel_right]
  let eB : BinarySignSample q n m ≃ BinarySignSample q n m :=
    ⟨binaryToSign, signToBinary, hst, hts⟩
  let eHalf : Matrix (Fin m) (Fin n) (ZMod q) ≃ Matrix (Fin m) (Fin n) (ZMod q) :=
    ⟨fun A => (2 : ZMod q)⁻¹ • A, fun A => (2 : ZMod q) • A,
      fun A => by simp only [smul_smul, h2, one_smul],
      fun A => by simp only [smul_smul, h2', one_smul]⟩
  -- the joint laws
  have hj₁ : (secretJoint (m := m) μ₀₁ χ).map (fun ω => (binaryToSign ω.1, σ ω.2)) =
      secretJoint (m := m) μsign χ := by
    simp only [secretJoint, PMF.map_bind, PMF.map_comp, Function.comp_def, hc₁]
    rw [← h1]
    simp only [PMF.bind_map, Function.comp_def]
    exact bind_uniform_equiv eHalf (fun A => μ₀₁.bind fun s =>
      (lweErrors χ m).map fun e => ((A, A *ᵥ σ s + e), σ s))
  have hj₂ : (secretJoint (m := m) μsign χ).map (fun ω => (signToBinary ω.1, τ ω.2)) =
      secretJoint (m := m) μ₀₁ χ := by
    simp only [secretJoint, PMF.map_bind, PMF.map_comp, Function.comp_def, hc₂]
    rw [← h1']
    simp only [PMF.bind_map, Function.comp_def]
    exact bind_uniform_equiv eHalf.symm (fun A => μsign.bind fun s =>
      (lweErrors χ m).map fun e => ((A, A *ᵥ τ s + e), τ s))
  have hl₁ : (secretLaw (m := m) μ₀₁ χ).map binaryToSign = secretLaw (m := m) μsign χ := by
    simp only [secretLaw, ← hj₁, PMF.map_comp]
    rfl
  have hl₂ : (secretLaw (m := m) μsign χ).map signToBinary = secretLaw (m := m) μ₀₁ χ := by
    simp only [secretLaw, ← hj₂, PMF.map_comp]
    rfl
  have hU₁ : U.map binaryToSign = U := Cslib.Probability.PMF.uniformOfFintype_map_equiv eB
  have hU₂ : U.map signToBinary = U := Cslib.Probability.PMF.uniformOfFintype_map_equiv eB.symm
  -- advantages
  have hadv : ∀ (S : Type) [Fintype S] [Nonempty S]
      (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Bool)
      (φ : BinarySignSample q n m ≃ BinarySignSample q n m)
      (μ μ' : PMF (Fin n → ZMod q)),
      (secretLaw (m := m) μ χ).map φ = secretLaw (m := m) μ' χ →
      secretAdvantage μ χ (fun A b c => D (φ (A, b)).1 (φ (A, b)).2 c) =
        secretAdvantage μ' χ D := by
    intro S _ _ D φ μ μ' hφ
    have hreal : secretReal μ χ (fun A b c => D (φ (A, b)).1 (φ (A, b)).2 c) =
        secretReal μ' χ D := by
      simp only [secretReal, ← hφ, PMF.map_comp]
      rfl
    let ψ : BinarySignSample q n m × S ≃ BinarySignSample q n m × S :=
      Equiv.prodCongr φ (Equiv.refl S)
    let ι : (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q) × S) ≃
        (BinarySignSample q n m × S) := (Equiv.prodAssoc _ _ _).symm
    let χ' := (ι.trans ψ).trans ι.symm
    have hrand : Cslib.Crypto.PublicKey.Assumptions.lweRand
        (fun A b c => D (φ (A, b)).1 (φ (A, b)).2 c) =
        Cslib.Crypto.PublicKey.Assumptions.lweRand D := by
      simp only [Cslib.Crypto.PublicKey.Assumptions.lweRand]
      exact map_uniform_equiv χ' (fun ω => D ω.1 ω.2.1 ω.2.2)
    simp only [secretAdvantage, hreal, hrand]
  refine ⟨h1, h1', hj₁, hj₂, hl₁, hl₂, hU₁, hU₂, fun A s e => ⟨hc₁ A s e, hc₂ A s e⟩,
    fun S _ _ D => ⟨hadv S D eB μ₀₁ μsign hl₁, hadv S D eB.symm μsign μ₀₁ hl₂⟩,
    ⟨SampleTM.sampleMap true, SampleTM.sampleMap false, SampleTM.isPolyTime_sampleMap true,
      SampleTM.isPolyTime_sampleMap false, fun _ _ _ _ hodd p =>
        ⟨SampleTM.sampleMap_binaryToSign hodd p, SampleTM.sampleMap_signToBinary hodd p⟩⟩⟩

-- The proof needs none of the wanted statement's hypotheses `hq`, `hn` and `hm`.
set_option linter.unusedVariables false in
/-- **Binary and sign secrets give equivalent LWE problems for odd moduli.**
For odd `q ≥ 3`, positive dimension `n` and sample count `m`, and any residue error law `χ`,
the maps `φ(A,b) = (2⁻¹ A, b - (2⁻¹ A)u)` and `ψ(A,b) = (2A, b + Au)`, where `u` is
the all-ones vector, send binary-secret LWE to sign-secret LWE and back, and preserve the
uniform public-sample law. The secrets become `2s - u` and `2⁻¹(s + u)`, respectively.
The coupling identities retain the same error vector, and composing any distinguisher with
the appropriate map preserves its advantage exactly, with independent uniform coins in any
finite nonempty coin type.

Both maps are computed by one pair of polynomial-time algorithms uniformly over all allowed
`q`, `n` and `m`. Their inputs and outputs are `(q,n,m,A,b)`, with residues represented by their
least nonnegative representatives, matrices by lists of rows and vectors by lists, using the
existing binary natural-number and self-delimiting product/list encodings. Time is polynomial
in the total encoded input length. Modulus, dimension, sample count and error law are unchanged;
no primality assumption is imposed.

Source: D. Micciancio, “On the Hardness of Learning With Errors with Binary Secrets”,
Theory of Computing 14(13):1–17, 2018, Lemmas 2.12–2.13 and the preceding remark,
https://doi.org/10.4086/toc.2018.v014a013. -/
@[nolint unusedArguments]
public theorem binaryAndSignSecretsEquivalent {q n m : ℕ} [NeZero q]
    (hq : 3 ≤ q) (hqodd : Odd q) (hn : 1 ≤ n) (hm : 1 ≤ m) (χ : PMF (ZMod q)) :
    let u : Fin n → ZMod q := fun _ => 1
    let σ : (Fin n → ZMod q) → (Fin n → ZMod q) := fun s => (2 : ZMod q) • s - u
    let τ : (Fin n → ZMod q) → (Fin n → ZMod q) := fun s => (2 : ZMod q)⁻¹ • (s + u)
    let μ₀₁ := modularSecrets q (binarySecrets n)
    let μsign := modularSecrets q (signSecrets n)
    let U := uniformOfFintype (BinarySignSample q n m)
    μ₀₁.map σ = μsign ∧
    μsign.map τ = μ₀₁ ∧
    (secretJoint (m := m) μ₀₁ χ).map (fun ω => (binaryToSign ω.1, σ ω.2)) =
      secretJoint (m := m) μsign χ ∧
    (secretJoint (m := m) μsign χ).map (fun ω => (signToBinary ω.1, τ ω.2)) =
      secretJoint (m := m) μ₀₁ χ ∧
    (secretLaw (m := m) μ₀₁ χ).map binaryToSign = secretLaw (m := m) μsign χ ∧
    (secretLaw (m := m) μsign χ).map signToBinary = secretLaw (m := m) μ₀₁ χ ∧
    U.map binaryToSign = U ∧
    U.map signToBinary = U ∧
    (∀ (A : Matrix (Fin m) (Fin n) (ZMod q)) (s : Fin n → ZMod q)
      (e : Fin m → ZMod q),
      binaryToSign (A, A *ᵥ s + e) =
        ((2 : ZMod q)⁻¹ • A, ((2 : ZMod q)⁻¹ • A) *ᵥ σ s + e) ∧
      signToBinary (A, A *ᵥ s + e) =
        ((2 : ZMod q) • A, ((2 : ZMod q) • A) *ᵥ τ s + e)) ∧
    (∀ (S : Type) [Fintype S] [Nonempty S]
      (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Bool),
      secretAdvantage μ₀₁ χ
          (fun A b c => D (binaryToSign (A, b)).1 (binaryToSign (A, b)).2 c) =
        secretAdvantage μsign χ D ∧
      secretAdvantage μsign χ
          (fun A b c => D (signToBinary (A, b)).1 (signToBinary (A, b)).2 c) =
        secretAdvantage μ₀₁ χ D) ∧
    (∃ f g : (ℕ × ℕ × ℕ × List (List ℕ) × List ℕ) →
        (ℕ × ℕ × ℕ × List (List ℕ) × List ℕ),
      IsPolyTime f ∧ IsPolyTime g ∧
      ∀ (q' n' m' : ℕ) [NeZero q'], 3 ≤ q' → Odd q' → 1 ≤ n' → 1 ≤ m' →
        ∀ p : BinarySignSample q' n' m',
          f (binarySignSampleData p) = binarySignSampleData (binaryToSign p) ∧
          g (binarySignSampleData p) = binarySignSampleData (signToBinary p)) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, f, g, hf, hg, hfg⟩ :=
    binaryAndSignSecretsEquivalent_of_odd (n := n) (m := m) hqodd χ
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, f, g, hf, hg,
    fun q' n' m' _ _ hodd _ _ p => hfg q' n' m' hodd p⟩

end Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret
