/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.UntimedAutomaton
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
import Mathlib.Order.KonigLemma
import Mathlib.Data.List.ReduceOption

/-!
# Backward simulations of untimed automata

A backward simulation from an untimed automaton `A` to an untimed automaton `B` is a total
relation `b` between the states of `A` and those of `B` that relates start states of `A` only to
start states of `B`, and such that every step of `A` into a state `s` can be matched backwards:
for every state `u` related to `s` there is a state related to the source of the step with a move
of `B` to `u` along the step's visible action. Backward simulations are sound for finite-trace
inclusion, and image-finite ones are sound for trace inclusion.

## Main results

* `UntimedAutomaton.traceLE_of_backwardSimulation`: the theorem.

## Implementation notes

The finite part is Lynch and Vaandrager's Lemma 3.15, proved by induction on a finite fragment
from its end. For an infinite trace of `A`, the infinite execution is cut after each external
action into finite fragments, each with exactly one external action. The states of `B` related
to the cut points form finite nonempty levels, and by Lemma 3.15 every state of a level has a
predecessor in the previous level with a move of `B` along the fragment's action. Kőnig's lemma
(`exists_seq_forall_proj_of_forall_finite`, applied to the finite chains through the levels)
gives an infinite path, whose moves are concatenated with `Cslib.LTS.OmegaExecution.flatten_mTr`
into an infinite execution of `B` with the same trace.

## References

* [N. Lynch and F. Vaandrager, *Forward and backward simulations, Part I: Untimed systems*
  (§3.3, the definition of backward simulations, Lemma 3.15 and Theorem 3.17 with its proof,
  pp. 13–14; Appendix A.2, p. 39, and Lemma A.1, p. 40)][lynch1994forward]
* [N. Lynch and F. Vaandrager, *Forward and backward simulations, Part I: Untimed systems*,
  Information and Computation 121 (1995), 214–233 (not read; unverified)][lynch1995forwardIC]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.LTS.UntimedAutomaton

variable {State State' Action : Type*}

section

variable {A : UntimedAutomaton State Action} {B : UntimedAutomaton State' Action}
  {b : State → State' → Prop}

-- Lynch and Vaandrager, Lemma 3.15, for finite fragments: for a fragment of `A` from `s` to `t`
-- and a state `u` related to `t`, some state related to `s` has a move of `B` to `u` along the
-- fragment's visible word.
private theorem exists_move_of_mTr_back
    (hstep : ∀ s' a s, A.Tr s' a s → ∀ u, b s u → ∃ u', b s' u' ∧ B.Move u' a.toList u)
    {s t : State} {labels : List (Option Action)} (h : A.toLTS.MTr s labels t) {u : State'}
    (hu : b t u) : ∃ u₀, b s u₀ ∧ B.Move u₀ labels.reduceOption u := by
  induction h generalizing u with
  | refl => exact ⟨u, hu, B.move_iff_exists_mTr.2 ⟨[], rfl, .refl⟩⟩
  | @stepL s₁ a s₂ μs s₃ htr _ ih =>
    obtain ⟨u₂, hu₂, hm₂⟩ := ih hu
    obtain ⟨u₁, hu₁, hm₁⟩ := hstep s₁ a s₂ htr u₂ hu₂
    refine ⟨u₁, hu₁, ?_⟩
    have hred : (a :: μs).reduceOption = a.toList ++ μs.reduceOption := by
      cases a <;> simp [List.reduceOption_cons_of_some, List.reduceOption_cons_of_none]
    rw [hred]
    -- Moves compose: `Move` is CSLib's saturated multistep relation along `β.map some`.
    have h := LTS.SMTr.comp hm₁ hm₂
    rw [← List.map_append] at h
    exact h

-- Finite-trace inclusion under a backward simulation.
private theorem finiteTraces_le (htotal : ∀ s, ∃ u, b s u)
    (hstart : ∀ s ∈ A.start, ∀ u, b s u → u ∈ B.start)
    (hstep : ∀ s' a s, A.Tr s' a s → ∀ u, b s u → ∃ u', b s' u' ∧ B.Move u' a.toList u) :
    A.finiteTraces ≤ B.finiteTraces := by
  intro β hβ
  obtain ⟨s, hs, t, labels, rfl, hm⟩ := A.mem_finiteTraces_iff.1 hβ
  obtain ⟨u, hu⟩ := htotal t
  obtain ⟨u₀, hu₀, hmu⟩ := exists_move_of_mTr_back hstep hm hu
  obtain ⟨labels', h', hm'⟩ := B.move_iff_exists_mTr.1 hmu
  exact B.mem_finiteTraces_iff.2 ⟨u₀, hstart s hs u₀ hu₀, u, labels', h', hm'⟩

end

-- Kőnig's lemma for levels: if every level `F k` is finite and nonempty and every element of
-- level `k + 1` has an `R k`-predecessor in level `k`, there is an infinite `R`-path through the
-- levels.
private theorem exists_path {β : Type*} {F : ℕ → β → Prop} {R : ℕ → β → β → Prop}
    (hfin : ∀ k, {u | F k u}.Finite) (hne : ∀ k, ∃ u, F k u)
    (hback : ∀ k v, F (k + 1) v → ∃ u, F k u ∧ R k u v) :
    ∃ w : ℕ → β, (∀ k, F k (w k)) ∧ ∀ k, R k (w k) (w (k + 1)) := by
  -- The chains of length `i + 1` through the first `i + 1` levels.
  let α : ℕ → Type _ := fun i =>
    {c : Fin (i + 1) → β // (∀ t : Fin (i + 1), F t (c t)) ∧
      ∀ t : Fin i, R t (c t.castSucc) (c t.succ)}
  -- Every element of a level ends a chain.
  have hend : ∀ i v, F i v → ∃ c : α i, c.1 (Fin.last i) = v := by
    intro i
    induction i with
    | zero =>
      intro v hv
      exact ⟨⟨fun _ => v, fun t => by rw [Fin.fin_one_eq_zero t]; exact hv,
        fun t => t.elim0⟩, rfl⟩
    | succ i ih =>
      intro v hv
      obtain ⟨u, hu, huv⟩ := hback i v hv
      obtain ⟨c, hc⟩ := ih u hu
      refine ⟨⟨Fin.snoc (α := fun _ => β) c.1 v, fun t => ?_, fun t => ?_⟩, by simp⟩
      · induction t using Fin.lastCases with
        | last => simpa using hv
        | cast t => simpa using c.2.1 t
      · induction t using Fin.lastCases with
        | last =>
          have h1 : (Fin.snoc (α := fun _ => β) c.1 v) (Fin.last i).castSucc = u := by
            rw [Fin.snoc_castSucc, hc]
          have h2 : (Fin.snoc (α := fun _ => β) c.1 v) (Fin.last i).succ = v := by
            rw [Fin.succ_last, Fin.snoc_last]
          rw [h1, h2, Fin.val_last]
          exact huv
        | cast t =>
          have h1 : (Fin.snoc (α := fun _ => β) c.1 v) t.castSucc.castSucc = c.1 t.castSucc :=
            Fin.snoc_castSucc ..
          have h2 : (Fin.snoc (α := fun _ => β) c.1 v) t.castSucc.succ = c.1 t.succ := by
            rw [Fin.succ_castSucc, Fin.snoc_castSucc]
          rw [h1, h2, Fin.val_castSucc]
          exact c.2.2 t
  -- Restriction of a chain to its first entries.
  let π : {i j : ℕ} → i ≤ j → α j → α i := fun {i j} hij c =>
    ⟨fun t => c.1 (Fin.castLE (Nat.succ_le_succ hij) t), fun t => by
      have h := c.2.1 (Fin.castLE (Nat.succ_le_succ hij) t)
      rwa [Fin.val_castLE] at h, fun t => by
      have h := c.2.2 (Fin.castLE hij t)
      have e1 : (Fin.castLE hij t).castSucc = Fin.castLE (Nat.succ_le_succ hij) t.castSucc :=
        Fin.ext rfl
      have e2 : (Fin.castLE hij t).succ = Fin.castLE (Nat.succ_le_succ hij) t.succ :=
        Fin.ext rfl
      rw [e1, e2, Fin.val_castLE] at h
      exact h⟩
  have hπrefl : ∀ ⦃i⦄ (a : α i), π rfl.le a = a := fun i a => Subtype.ext rfl
  have hπtrans : ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k) a,
      π hij (π hjk a) = π (hij.trans hjk) a := fun i j k hij hjk a => Subtype.ext rfl
  -- Only finitely many chains of length `i + 2` restrict to a given chain of length `i + 1`.
  have hfib : ∀ i (a : α i), {c : α (i + 1) | π (Nat.le_add_right i 1) c = a}.Finite := by
    intro i a
    refine Set.Finite.of_finite_image (f := fun c : α (i + 1) => c.1 (Fin.last (i + 1)))
      ((hfin (i + 1)).subset ?_) ?_
    · rintro _ ⟨c, -, rfl⟩
      exact c.2.1 (Fin.last (i + 1))
    · intro c₁ h₁ c₂ h₂ hlast
      apply Subtype.ext
      funext t
      induction t using Fin.lastCases with
      | last => exact hlast
      | cast t =>
        have e₁ := congrArg (fun c : α i => c.1 t) h₁
        have e₂ := congrArg (fun c : α i => c.1 t) h₂
        exact e₁.trans e₂.symm
  have : Finite (α 0) := by
    have := (hfin 0).to_subtype
    refine Finite.of_injective (fun c : α 0 => (⟨c.1 0, c.2.1 0⟩ : {u | F 0 u})) ?_
    intro c₁ c₂ h
    apply Subtype.ext
    funext t
    rw [Fin.fin_one_eq_zero t]
    exact congrArg Subtype.val h
  have : ∀ i, Nonempty (α i) := fun i =>
    let ⟨v, hv⟩ := hne i
    let ⟨c, _⟩ := hend i v hv
    ⟨c⟩
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := α) π hπrefl hπtrans hfib
  refine ⟨fun k => (f k).1 (Fin.last k), fun k => (f k).2.1 (Fin.last k), fun k => ?_⟩
  have h1 := (f (k + 1)).2.2 (Fin.last k)
  have h2 := congrArg (fun c : α k => c.1 (Fin.last k)) (hf (Nat.le_add_right k 1))
  have e : (Fin.last k).castSucc = Fin.castLE (Nat.succ_le_succ (Nat.le_add_right k 1))
      (Fin.last k) := Fin.ext rfl
  change (f (k + 1)).1 (Fin.castLE _ (Fin.last k)) = (f k).1 (Fin.last k) at h2
  rw [Fin.succ_last, Fin.val_last, e, h2] at h1
  exact h1

section

variable {A : UntimedAutomaton State Action} {B : UntimedAutomaton State' Action}
  {b : State → State' → Prop}

-- Infinite-trace inclusion under an image-finite backward simulation. The cutting of the execution
-- of `A` and the concatenation of the moves of `B` are adapted (largely verbatim) from the private
-- `omegaTrace_mem` of the forward-simulation module (`UntimedForwardSimulation.lean`); the choice
-- of the path of `B` by Kőnig's lemma and Lemma 3.15 are new here.
private theorem omegaTrace_mem (htotal : ∀ s, ∃ u, b s u)
    (hstart : ∀ s ∈ A.start, ∀ u, b s u → u ∈ B.start)
    (hstep : ∀ s' a s, A.Tr s' a s → ∀ u, b s u → ∃ u', b s' u' ∧ B.Move u' a.toList u)
    (hfin : ∀ s, {u | b s u}.Finite)
    {ss : ωSequence State} {labels : ωSequence (Option Action)} (run : A.toNA.Run labels ss)
    {β : ωSequence Action} (htrace : OmegaTrace labels (.inr β)) : .inr β ∈ B.traces := by
  obtain ⟨index, hmono, hidx, hcov⟩ := htrace
  -- The cut points: `0`, then the position after each external action.
  let c : ℕ → ℕ := fun k ↦ Nat.casesOn k 0 fun k ↦ index k + 1
  have hc0 : c 0 = 0 := rfl
  have hcs (k : ℕ) : c (k + 1) = index k + 1 := rfl
  have hc_le (k : ℕ) : c k ≤ index k := by
    cases k with
    | zero => exact Nat.zero_le _
    | succ k => exact hmono (Nat.lt_succ_self k)
  -- Between consecutive cut points, the only external action is the one at `index k`.
  have hnone (k j : ℕ) (hj₁ : c k ≤ j) (hj₂ : j < index k) : labels j = none := by
    by_contra hne
    obtain ⟨i, rfl⟩ := hcov j hne
    have hik : i < k := hmono.lt_iff_lt.1 hj₂
    cases k with
    | zero => omega
    | succ k =>
      have : k < i := hmono.lt_iff_lt.1 (by rw [hcs] at hj₁; omega)
      omega
  have hred (k : ℕ) : (labels.extract (c k) (c (k + 1))).reduceOption = [β k] := by
    rw [hcs, ωSequence.extract_succ_right (hc_le k), List.reduceOption_append, hidx k,
      List.reduceOption_singleton, Option.toList_some, List.append_left_eq_self,
      List.reduceOption_eq_nil_iff]
    refine ⟨_, List.eq_replicate_of_mem fun x hx ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < index k - c k := by simpa [ωSequence.length_extract] using hi
    rw [ωSequence.get_extract hi']
    exact hnone k _ (Nat.le_add_right _ _) (by omega)
  -- By Lemma 3.15, every state of `B` related to a cut point has a predecessor related to the
  -- previous cut point, with a move along the fragment's external action.
  have hback (k : ℕ) (v : State') (hv : b (ss (c (k + 1))) v) :
      ∃ u, b (ss (c k)) u ∧ B.Move u [β k] v := by
    have hle : c k ≤ c (k + 1) := by
      rw [hcs]
      exact (hc_le k).trans (Nat.le_succ _)
    obtain ⟨u, hu, hm⟩ := exists_move_of_mTr_back hstep (run.trans.extract_mTr hle) hv
    exact ⟨u, hu, hred k ▸ hm⟩
  obtain ⟨w, hwb, hw⟩ := exists_path (F := fun k u => b (ss (c k)) u)
    (R := fun k u v => B.Move u [β k] v) (fun k => hfin _) (fun k => htotal _) hback
  have hu₀ : w 0 ∈ B.start := hstart (ss 0) run.start (w 0) (by simpa [hc0] using hwb 0)
  choose L hL using fun k ↦ B.move_iff_exists_mTr.1 (hw k)
  have hpos (k : ℕ) : 0 < (L k).length := by
    refine List.length_pos_iff_ne_nil.2 fun h ↦ ?_
    simpa [h] using (hL k).1
  let Ls : ωSequence (List (Option Action)) := ⟨L⟩
  obtain ⟨ss', hexec, hss'⟩ :=
    LTS.OmegaExecution.flatten_mTr (lts := B.toLTS) (ts := ⟨w⟩) (μls := Ls)
      (fun k ↦ (hL k).2) hpos
  refine ⟨ss', Ls.flatten, ⟨⟨?_, hexec⟩⟩, ?_⟩
  · have := hss' 0
    rw [ωSequence.cumLen_zero] at this
    rw [this]
    exact hu₀
  -- The external positions of the concatenation: one in each fragment of `B`.
  choose m n hmn using fun k ↦ (List.reduceOption_eq_singleton_iff (L k) (β k)).1 (hL k).1
  have hlen (k : ℕ) : (L k).length = m k + 1 + n k := by
    rw [hmn k]; simp; omega
  have hval (k : ℕ) (h : m k < (L k).length) : (L k)[m k] = some (β k) := by
    have : (L k)[m k]? = some (some (β k)) := by rw [hmn k]; simp
    rw [List.getElem?_eq_getElem h] at this
    exact Option.some_inj.1 this
  -- Adapted (largely verbatim) from the private `eq_of_getElem_ne_none` of the forward-simulation
  -- module (`UntimedForwardSimulation.lean`): in a fragment of `B` the only external action is at
  -- position `m k`.
  have hother {k r : ℕ} (hr : r < (L k).length) (hne : (L k)[r] ≠ none) : r = m k := by
    by_contra hrm
    apply hne
    have hL' := hmn k
    rcases Nat.lt_or_gt_of_ne hrm with h | h
    · simp only [hL'] at hr ⊢
      rw [List.getElem_append_left (by simpa using h)]
      simp
    · simp only [hL'] at hr ⊢
      rw [List.getElem_append_right (by simp; omega)]
      obtain ⟨j, hj⟩ : ∃ j, r - (List.replicate (m k) (none : Option Action)).length = j + 1 :=
        ⟨r - m k - 1, by simp; omega⟩
      simp only [hj, List.getElem_cons_succ, List.getElem_replicate]
  refine ⟨fun k ↦ Ls.cumLen k + m k, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ ?_,
    fun j hj ↦ ?_⟩
  · have := hlen k
    rw [ωSequence.cumLen_succ]
    change Ls.cumLen k + m k < Ls.cumLen k + (L k).length + m (k + 1)
    omega
  · have h : m k < (Ls k).length := by change m k < (L k).length; rw [hlen]; omega
    rw [ωSequence.flatten_get_add Ls h hpos]
    exact hval k h
  · have hmono' := ωSequence.cumLen_strictMono (ls := Ls) hpos
    have hl := Nat.segment_lower_bound hmono' ωSequence.cumLen_zero j
    have hu := Nat.segment_upper_bound hmono' ωSequence.cumLen_zero j
    generalize Nat.segment Ls.cumLen j = k at hl hu
    rw [ωSequence.cumLen_succ] at hu
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hl
    have hr : r < (Ls k).length := by omega
    rw [ωSequence.flatten_get_add Ls hr hpos] at hj
    exact ⟨k, by rw [hother hr hj]⟩

end

/-- **Backward simulations are sound for trace inclusion.** Let $A$ and $B$ be untimed automata
with the same external actions: each has a set of states, a nonempty set of start states, and
steps $s' \xrightarrow{a} s$ labelled by an external action or by the internal action. A move
$u' \overset{\gamma}{\Longrightarrow}_B u$ is a finite sequence of steps of $B$ from $u'$ to $u$
whose external actions, in order, form the word $\gamma$. A finite trace of an automaton is the
word of external actions of a finite sequence of steps from a start state, and an infinite trace is
the sequence of external actions of an infinite sequence of steps from a start state that has
infinitely many of them. Let $b$ be a backward simulation from $A$ to $B$: a relation between the
states of $A$ and the states of $B$ such that

* $b$ is total: every state $s$ of $A$ has a nonempty image $b[s]$;
* for every start state $s$ of $A$, every state of $b[s]$ is a start state of $B$;
* for every step $s' \xrightarrow{a}_A s$ of $A$ and every $u \in b[s]$, there is
  $u' \in b[s']$ with a move $u' \overset{\hat a}{\Longrightarrow}_B u$, where $\hat a$ is the
  word $a$ when the action $a$ is external and the empty word when it is internal.

Then

1. every finite trace of $A$ is a finite trace of $B$: $A \le_{\ast T} B$;
2. if $b$ is image-finite, that is, every $b[s]$ is finite, then every finite or infinite trace of
   $A$ is a trace of $B$: $A \le_T B$.

Writing $A \le_B B$ when there is a backward simulation from $A$ to $B$ and $A \le_{iB} B$ when
there is an image-finite one, these say that $A \le_B B$ implies $A \le_{\ast T} B$ and
$A \le_{iB} B$ implies $A \le_T B$.

Source: [N. Lynch and F. Vaandrager, *Forward and backward simulations, Part I: Untimed systems*
(§3.3, the definition of backward simulations, Lemma 3.15 and Theorem 3.17,
pp. 13–14)][lynch1994forward]. -/
theorem traceLE_of_backwardSimulation (A : UntimedAutomaton State Action)
    (B : UntimedAutomaton State' Action) (b : State → State' → Prop)
    (htotal : ∀ s, ∃ u, b s u) (hstart : ∀ s ∈ A.start, ∀ u, b s u → u ∈ B.start)
    (hstep : ∀ s' a s, A.Tr s' a s → ∀ u, b s u → ∃ u', b s' u' ∧ B.Move u' a.toList u) :
    A.FiniteTraceLE B ∧ ((∀ s, {u | b s u}.Finite) → A.TraceLE B) := by
  refine ⟨finiteTraces_le htotal hstart hstep, fun hfin => ?_⟩
  rintro (xs | β) hβ
  · exact finiteTraces_le htotal hstart hstep hβ
  · obtain ⟨ss, labels, ⟨run⟩, htrace⟩ := hβ
    exact omegaTrace_mem htotal hstart hstep hfin run htrace

end Cslib.LTS.UntimedAutomaton
