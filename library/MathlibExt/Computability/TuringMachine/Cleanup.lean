/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.TuringMachine.Program

/-!
# Emptying work stacks at the end of a `TM2` run

`FinTM2` outputs (`haltList`) require every stack except the output stack to be empty at the
halt. `cleanS ks self next` empties the stacks `ks` in rounds: each round pops every stack of
`ks` once and records in the state's flag bit (`TM2Program.Flag`) whether some pop found a
symbol; a round that found nothing goes to `next`. Stacks outside `ks` are untouched.

* `stepAux_popAll`: one round as a single `stepAux`.
* `clean_run`: if every stack of `ks` has at most `m` symbols, `next` is reached within `m + 1`
  steps, with flag `false`, the stacks of `ks` empty and the others unchanged.
-/

@[expose] public section

namespace MetaMathlibExt.TM2Program

open Turing Function

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} [Flag σ]

/-- **Popping a list of stacks.** For a list $ks$ of stacks and a statement $q$, this is the
statement that pops the stacks listed in $ks$ in order, once per entry (an empty stack stays
empty), after each pop replacing the state by the one storing the old flag or-ed with whether
that pop found a symbol, and then continues with $q$. -/
def popAll : List K → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | k :: ks, q => .pop k (fun s o => Flag.tag (Flag.untag s || o.isSome)) (popAll ks q)

/-- **Cleanup round.** For a list $ks$ of stacks and labels $\mathit{self}$ and $\mathit{next}$,
the cleanup round is the statement that sets the state to the one storing the flag value false,
pops the stacks listed in $ks$ in order, once per entry (an empty stack stays empty), while
recording in the flag whether some pop found a symbol, and then goes to $\mathit{self}$ if one
did and to $\mathit{next}$ otherwise. -/
def cleanS (ks : List K) (self next : Λ) : TM2.Stmt Γ Λ σ :=
  .load (fun _ => Flag.tag false) <| popAll ks <|
    .branch Flag.untag (.goto fun _ => self) (.goto fun _ => next)

theorem stepAux_popAll (q : TM2.Stmt Γ Λ σ) :
    ∀ (ks : List K), ks.Nodup → ∀ (b : Bool) (S : ∀ k, List (Γ k)),
      TM2.stepAux (popAll ks q) (Flag.tag b) S =
        TM2.stepAux q (Flag.tag (b || ks.any fun k => !(S k).isEmpty))
          (fun k => if k ∈ ks then (S k).tail else S k) := by
  intro ks
  induction ks with
  | nil => intro _ b S; simp [popAll]
  | cons k ks ih =>
      intro hnd v S
      have hk : k ∉ ks := (List.nodup_cons.1 hnd).1
      simp only [popAll, TM2.stepAux, Flag.untag_tag]
      rw [ih (List.nodup_cons.1 hnd).2]
      have hne : ∀ k', k' ∈ ks → k' ≠ k := fun k' hk' he => hk (he ▸ hk')
      have hany : (ks.any fun k' => !(update S k (S k).tail k').isEmpty) =
          ks.any fun k' => !(S k').isEmpty := by
        apply Bool.eq_iff_iff.2
        simp only [List.any_eq_true]
        exact ⟨fun ⟨k', hk', h⟩ => ⟨k', hk', by rwa [update_of_ne (hne k' hk')] at h⟩,
          fun ⟨k', hk', h⟩ => ⟨k', hk', by rwa [update_of_ne (hne k' hk')]⟩⟩
      congr 1
      · rw [hany]
        cases hS : S k <;> simp [hS]
      · funext k'
        by_cases h : k' = k
        · subst h; simp [hk]
        · by_cases h' : k' ∈ ks
          · simp [h, h']
          · simp [h, h']

/-- **A cleanup round on empty stacks exits.** If $M$ runs at $\mathit{self}$ the cleanup round
for a list $ks$ of pairwise distinct stacks, exiting to $\mathit{next}$, and every stack of $ks$ is
empty in $S$, then from label $\mathit{self}$, any state $v$ and stacks $S$, $M$ reaches in one
step label $\mathit{next}$ with flag false and the stacks of $ks$ emptied, the others unchanged. -/
private theorem clean_run_of_empty {M : Λ → TM2.Stmt Γ Λ σ} {ks : List K} {self next : Λ}
    (hM : M self = cleanS ks self next) (hks : ks.Nodup) (v : σ) (S : ∀ k, List (Γ k))
    (he : ∀ k ∈ ks, S k = []) :
    Run M 1 ⟨some self, v, S⟩
      ⟨some next, Flag.tag false, fun k => if k ∈ ks then [] else S k⟩ := by
  refine Run.single ?_
  simp only [hM, cleanS, TM2.stepAux]
  rw [stepAux_popAll _ _ hks]
  have hany : (ks.any fun k => !(S k).isEmpty) = false :=
    List.any_eq_false.2 fun k hk => by simp [he k hk]
  simp only [TM2.stepAux, hany, Bool.false_or, Flag.untag_tag, Bool.cond_false]
  congr 2 with k
  by_cases hk : k ∈ ks <;> simp [hk, he]

/-- **Cleanup empties its stacks.** Let $ks$ be a list of pairwise distinct stacks of a program
$M$ whose state carries a flag bit, and $\mathit{self}$, $\mathit{next}$ labels such that $M$
runs at $\mathit{self}$ the cleanup round for $ks$, looping at $\mathit{self}$ and exiting to
$\mathit{next}$. Let $m$ be a natural number and $S$ stack contents in which every stack of $ks$
holds at most $m$ symbols. Then for every state $v$, $M$ runs in at most $m + 1$ steps from label
$\mathit{self}$, state $v$ and stacks $S$ to label $\mathit{next}$, the state storing the flag
value false, and the stacks $S'$ with $S'(k)$ empty for every $k$ in $ks$ and $S'(k) = S(k)$ for
every other stack $k$. -/
theorem clean_run {M : Λ → TM2.Stmt Γ Λ σ} {ks : List K} {self next : Λ}
    (hM : M self = cleanS ks self next) (hks : ks.Nodup) :
    ∀ (m : ℕ) (v : σ) (S : ∀ k, List (Γ k)), (∀ k ∈ ks, (S k).length ≤ m) →
      RunLe M (m + 1) ⟨some self, v, S⟩
        ⟨some next, Flag.tag false, fun k => if k ∈ ks then [] else S k⟩ := by
  intro m
  induction m with
  | zero =>
      intro v S hl
      have he : ∀ k ∈ ks, S k = [] := fun k hk =>
        List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (hl k hk))
      exact Run.le (clean_run_of_empty hM hks v S he) le_rfl
  | succ m ih =>
      intro v S hl
      set S' : ∀ k, List (Γ k) := fun k => if k ∈ ks then (S k).tail else S k with hS'
      have hl' : ∀ k ∈ ks, (S' k).length ≤ m := by
        intro k hk
        simp only [hS', hk, ite_true, List.length_tail]
        have := hl k hk; omega
      by_cases hany : (ks.any fun k => !(S k).isEmpty) = true
      · have r := ih (Flag.tag true) S' hl'
        have hfin : (fun k => if k ∈ ks then [] else S' k) = fun k => if k ∈ ks then [] else S k :=
          by funext k; by_cases hk : k ∈ ks <;> simp [hS', hk]
        rw [hfin] at r
        refine (Run.head ?_ (Run.zero _) |>.le le_rfl).trans r |>.mono (by omega)
        simp only [TM2.step, hM, cleanS, TM2.stepAux, Option.some.injEq]
        rw [stepAux_popAll _ _ hks]
        simp [TM2.stepAux, hany, hS']
      · have he : ∀ k ∈ ks, S k = [] := by simpa using hany
        exact Run.le (clean_run_of_empty hM hks v S he) (by omega)

end MetaMathlibExt.TM2Program
