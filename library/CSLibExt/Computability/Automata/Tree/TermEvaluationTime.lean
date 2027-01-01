/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Tree.RuleList
public import CSLibExt.Computability.Decidability.RAMStructured

/-!
# Evaluating a ground term with a stack on the random-access machine

A ground term in prefix notation can be evaluated bottom-up by reading its words from right to
left with a stack: at the words of an occurrence of an `n`-ary symbol, the values of its `n`
arguments are the top `n` entries of the stack, with the first argument on top, and are replaced
by the value of the occurrence. This file proves the correctness and the running time of this
scheme for a loop on the random-access machine whose body treats one occurrence.

## Main results

* `spec_evalTerm`: if the loop body treats each occurrence of an `n`-ary symbol correctly within
  `γ + β * n` steps, the loop evaluates a ground term with `w` words within
  `(γ + β + 3) * w + 2` steps.
* `initFinals`, `eval_initFinals`: a short program that goes from the evaluated term to the listed
  final states of an automaton, and its effect.

## References

The formulation is introduced here.
-/

@[expose] public section

namespace Cslib.Automata

open Unification.FirstOrderTerms (Symbol)
open Cslib.Decidability
open Cslib.Decidability.RAMCmd

universe v

/-- There are registers `t` with the property `Q` and a number `n ≤ b` such that every run of the
loop with operand `a` and body `p` from `t` gives a run from `s` to the same end with `n` more
steps. This holds when the loop gets from `s` to the start of an iteration in `t` in `n` steps. -/
private def Reach (a : RAMAddr) (p : RAMCmd) (s : ℕ → ℕ) (b : ℕ) (Q : (ℕ → ℕ) → Prop) : Prop :=
  ∃ t n, n ≤ b ∧ Q t ∧ ∀ u k, Runs (.loop a p) t u k → Runs (.loop a p) s u (n + k)

private theorem Reach.trans {a : RAMAddr} {p : RAMCmd} {s : ℕ → ℕ} {b b' : ℕ}
    {Q R : (ℕ → ℕ) → Prop} (h : Reach a p s b Q) (h' : ∀ t, Q t → Reach a p t b' R) :
    Reach a p s (b + b') R := by
  obtain ⟨t, n, hn, ht, hr⟩ := h
  obtain ⟨t', n', hn', ht', hr'⟩ := h' t ht
  exact ⟨t', n + n', by omega, ht', fun u k hk ↦ add_assoc n n' k ▸ hr u _ (hr' u k hk)⟩

private theorem Reach.mono {a : RAMAddr} {p : RAMCmd} {s : ℕ → ℕ} {b b' : ℕ}
    {Q : (ℕ → ℕ) → Prop} (h : Reach a p s b Q) (hb : b ≤ b') : Reach a p s b' Q := by
  obtain ⟨t, n, hn, ht, hr⟩ := h
  exact ⟨t, n, hn.trans hb, ht, hr⟩

private theorem Reach.of_spec {a : RAMAddr} {p : RAMCmd} {s : ℕ → ℕ} {b : ℕ}
    {Q : (ℕ → ℕ) → Prop} (hs : res s a ≠ 0) (h : Spec p s b Q) : Reach a p s (b + 3) Q := by
  obtain ⟨t, n, hr, hn, ht⟩ := h
  exact ⟨t, n + 3, by omega, ht, fun u k hk ↦ by
    rw [show n + 3 + k = n + k + 3 by omega]
    exact .loop_ne hs hr hk⟩

/-- **Evaluating a ground term with a stack.** Let `e` number the symbols of a ranked alphabet, let
the loop with operand register `2` and body `body` be given, and let `I s a l` be a property of
registers `s`, an address `a` and a list `l` of ground terms, meant to say that the words from
address `a` on are read and the stack holds the values of the terms in `l`, the first one on top.
Suppose that `I s a l` implies that register `2` holds `a - T₀`. Suppose further that for each
occurrence of an `n`-ary symbol `f` whose two words stand at addresses `a ≥ T₀` and `a + 1` of `u`,
the body, started in registers `s` with `I s (a + 2) (t₁, …, tₙ, l)`, ends within `γ + β * n` steps
in registers `s'` with `I s' a (f(t₁, …, tₙ), l)`. Let the words of the ground term `t` stand in
`u` from address `T₀` on. Then from registers `s` with `I s (T₀ + w) ()`, where `w` is the number
of words of `t`, the loop ends within `(γ + β + 3) * w + 2` steps in registers `s'` with
`I s' T₀ (t)`. -/
theorem spec_evalTerm {L : FirstOrder.Language.{0, v}} {k : ℕ} (e : Symbol L ≃ Fin k)
    {I : (ℕ → ℕ) → ℕ → List (L.Term Empty) → Prop} {body : RAMCmd} {u : ℕ → ℕ} {T₀ γ β : ℕ}
    (hcount : ∀ s a l, I s a l → s 2 = a - T₀)
    (hnode : ∀ s a {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term Empty) l, T₀ ≤ a →
      u a = e ⟨n, f⟩ → u (a + 1) = n → I s (a + 2) (List.ofFn ts ++ l) →
        Spec body s (γ + β * n) fun s' ↦ I s' a (.func f ts :: l))
    (t : L.Term Empty) (hu : ∀ i < (termWords e t).length, u (T₀ + i) = (termWords e t).getD i 0)
    {s : ℕ → ℕ} (hs : I s (T₀ + (termWords e t).length) []) :
    Spec (.loop (.dir 2) body) s ((γ + β + 3) * (termWords e t).length + 2) fun s' ↦
      I s' T₀ [t] := by
  have key : ∀ (t : L.Term Empty) (a : ℕ) (l : List (L.Term Empty)) (s : ℕ → ℕ), T₀ ≤ a →
      (∀ i < (termWords e t).length, u (a + i) = (termWords e t).getD i 0) →
      I s (a + (termWords e t).length) l →
      Reach (.dir 2) body s ((γ + β + 3) * (termWords e t).length - β) fun s' ↦
        I s' a (t :: l) := by
    intro t
    induction t with
    | var x => exact x.elim
    | @func n f ts ih =>
      intro a l s ha hu hs
      have forest : ∀ (fs : List (L.Term Empty)), (∀ t ∈ fs, ∃ i, ts i = t) →
          ∀ (a : ℕ) (s : ℕ → ℕ), T₀ ≤ a →
          (∀ i < (fs.flatMap (termWords e)).length,
            u (a + i) = (fs.flatMap (termWords e)).getD i 0) →
          I s (a + (fs.flatMap (termWords e)).length) l →
          β * fs.length ≤ (γ + β + 3) * (fs.flatMap (termWords e)).length ∧
            Reach (.dir 2) body s ((γ + β + 3) * (fs.flatMap (termWords e)).length -
              β * fs.length) fun s' ↦ I s' a (fs ++ l) := by
        intro fs
        induction fs with
        | nil =>
          intro _ a s _ _ hs
          exact ⟨by simp, s, 0, Nat.zero_le _, by simpa using hs, fun u k hk ↦ by simpa using hk⟩
        | cons t fs ihf =>
          intro hfs a s ha hu hs
          obtain ⟨i, rfl⟩ := hfs t (by simp)
          simp only [List.flatMap_cons, List.length_append, List.length_cons] at hu hs ⊢
          obtain ⟨hle, hr⟩ := ihf (fun t ht ↦ hfs t (by simp [ht]))
            (a + (termWords e (ts i)).length) s (by omega) (fun j hj ↦ by
              rw [add_assoc, hu _ (by omega), List.getD_append_right _ _ _ _ (by omega),
                Nat.add_sub_cancel_left]) (by rwa [add_assoc])
          have hpos : 1 ≤ (termWords e (ts i)).length := by
            rcases ts i with x | ⟨f, us⟩
            · exact x.elim
            · simp [termWords]
          have hβ : β ≤ (γ + β + 3) * (termWords e (ts i)).length :=
            (by omega : β ≤ γ + β + 3).trans (Nat.le_mul_of_pos_right _ hpos)
          rw [mul_add, mul_add]
          refine ⟨by omega, (hr.trans fun s' hs' ↦ ih i a (fs ++ l) s' ha (fun j hj ↦ by
            rw [hu j (by omega), List.getD_append _ _ _ _ hj]) hs').mono (by omega)⟩
      have hwords : termWords e (.func f ts) =
          (e ⟨n, f⟩).val :: n :: (List.ofFn ts).flatMap (termWords e) := by
        simp [termWords, List.flatMap, List.map_ofFn, Function.comp_def]
      rw [hwords] at hu hs ⊢
      simp only [List.length_cons] at hu hs ⊢
      obtain ⟨hle, hr⟩ := forest (List.ofFn ts) (fun t ht ↦ by simpa using ht) (a + 2) s (by omega)
        (fun i hi ↦ by rw [show a + 2 + i = a + (i + 1 + 1) by omega, hu _ (by omega)]; rfl)
        (by rwa [show a + 2 + ((List.ofFn ts).flatMap (termWords e)).length =
          a + (((List.ofFn ts).flatMap (termWords e)).length + 1 + 1) by omega])
      rw [List.length_ofFn] at hle hr
      refine (hr.trans fun s' hs' ↦ Reach.of_spec ?_ (hnode s' a f ts l ha (hu 0 (by omega))
        (hu 1 (by omega)) hs')).mono ?_
      · change s' 2 ≠ 0
        rw [hcount s' _ _ hs']
        omega
      · rw [mul_add, mul_add]
        omega
  obtain ⟨s', n, hn, hs', hr⟩ := key t T₀ [] s le_rfl hu hs
  refine ⟨s', n + 2, hr s' 2 (.loop_zero ?_), by omega, hs'⟩
  change s' 2 = 0
  rw [hcount s' _ _ hs', Nat.sub_self]

/-- **From the term to the final states.** The program that takes the top entry of the stack, whose
first free register is in register `3`, to register `13`, reads the number of listed final states,
which stands two registers after the one that register `0` points to, to register `2`, sets register
`1` to the register of the first listed final state, and sets register `15` to `0`. -/
def initFinals : RAMCmd := block
  [set (.dir 3) (.dir 3) [(false, .imm 1)], set (.dir 13) (.ind 3) [],
    set (.dir 1) (.dir 0) [(true, .imm 2)], set (.dir 2) (.ind 1) [],
    set (.dir 1) (.dir 1) [(true, .imm 1)], set (.dir 15) (.imm 0) []]

/-- **Registers after `initFinals`.** Suppose that register `0` holds `B > 16` and register `3`
holds `p + 1` with `p > 16`. Then after `initFinals`, register `1` holds `B + 3`, register `2` holds
what register `B + 2` held, register `13` holds what register `p` held, register `15` holds `0`, and
all registers after register `16` are unchanged. -/
theorem eval_initFinals {s : ℕ → ℕ} {B p : ℕ} (h₀ : s 0 = B) (hB : 16 < B)
    (h₃ : s 3 = p + 1) (hp : 16 < p) :
    initFinals.eval s 1 = B + 3 ∧ initFinals.eval s 2 = s (B + 2) ∧ initFinals.eval s 13 = s p ∧
      initFinals.eval s 15 = 0 ∧ ∀ x, 16 < x → initFinals.eval s x = s x := by
  have hne : ∀ b ≤ 16, ¬ B = b := by omega
  have hne' : ∀ b ≤ 16, ¬ p = b := by omega
  have hv : ∀ x, initFinals.eval s x = if x = 15 then 0 else if x = 1 then B + 3 else
      if x = 2 then s (B + 2) else if x = 13 then s p else if x = 3 then p else s x := by
    intro x
    simp [initFinals, block, eval, dest, res, bump, Function.update_apply, h₀, h₃, hne, hne']
    split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  iterate 4 simp [hv]
  have : ∀ b ≤ 16, ¬ x = b := by omega
  simp [hv, this]

end Cslib.Automata
