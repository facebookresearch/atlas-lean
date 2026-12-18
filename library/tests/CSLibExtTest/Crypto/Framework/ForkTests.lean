/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Fork
public import CSLibExt.Crypto.Framework.Rewinding

/-!
# Tests for forking an oracle algorithm at a fresh query

* **The forking bound at one position.** For every adversary and position, the rewinding lemma
  `sq_sub_div_card_le_winProb_rewind` applies to the two probabilities that
  `winProb_namesFreshAt_eq` and `winProb_fork_eq` put in its form.
* **One fresh query** (`oneQuery`, one position, answers in `Bool`): every run names position `0`
  at a fresh query, and the fork succeeds with probability `1 / 2 = 1 ^ 2 - 1 / 2`, so the bound
  is attained, and the bound without its term `acc / |α|` fails.
* **A repeated query is no fork point** (`repeatQuery`): the run names the position of a repeated
  query, which the memo table answers. Forking there would change nothing, so the fork never
  succeeds.
* **Two distinct queries** (`twoQueries`): the second query is fresh at position `1`; the state of
  the run there depends only on the first answer; the rerun forked there keeps the first answer and
  gets the fresh answer `t' 1`, so its output changes when `t 1 ≠ t' 1`; and every successful
  fork has equal first answers and different second answers.
* **Marginals**: the rerun's tape is uniform, the rerun has the output distribution of the original
  run, and for a query-bounded algorithm it is the run against the lazy random oracle.
* **One possible answer** (`|α| = 1`): the fork never succeeds.
-/

@[expose] public section

namespace Cslib.Crypto.FrameworkTests.Fork

open Cslib.Crypto.Framework LazySampling OracleComp Cslib.Probability.PMF

/-- Ask the only point `()` and name position `0`, with the answer as output. -/
def oneQuery (_ : Unit) : OracleComp Unit Bool (Option (Fin 1 × Bool)) :=
  .liftBind () fun b => .pure (some (0, b))

/-- Ask the only point `()` twice and name position `1`, the repeated query, with the second answer
as output. -/
def repeatQuery (_ : Unit) : OracleComp Unit Bool (Option (Fin 2 × Bool)) :=
  .liftBind () fun _ => .liftBind () fun b => .pure (some (1, b))

/-- Ask `false`, then `true`, and name position `1`, with both answers as output. -/
def twoQueries (_ : Unit) : OracleComp Bool Bool (Option (Fin 2 × (Bool × Bool))) :=
  .liftBind false fun a => .liftBind true fun b => .pure (some (1, (a, b)))

/-- **The forking bound at one position, from the rewinding lemma.** For every adversary `A`, coin
distribution `X` and position `p`, `acc ^ 2 - acc / |α| ≤ frk`, where `acc` is the probability that
a run names `p` at a fresh query and `frk` the probability that the fork succeeds at `p`: rewrite
both with `winProb_namesFreshAt_eq` and `winProb_fork_eq` and apply
`sq_sub_div_card_le_winProb_rewind`. -/
theorem sq_sub_div_card_le_winProb_fork {S P α β : Type*} [DecidableEq P] [Fintype α]
    [Nonempty α] [DecidableEq α] {Q : ℕ} (X : PMF S)
    (A : S → OracleComp P α (Option (Fin Q × β))) (p : Fin Q) :
    winProb (X.bind fun s => (uniformOfFintype (Fin Q → α)).map fun t =>
        namesFreshAt A s t p) ^ 2 -
      winProb (X.bind fun s => (uniformOfFintype (Fin Q → α)).map fun t =>
        namesFreshAt A s t p) / Fintype.card α ≤
      winProb ((fork X A).map fun r => decide (r.map Prod.fst = some p)) := by
  rw [winProb_namesFreshAt_eq, winProb_fork_eq]
  exact sq_sub_div_card_le_winProb_rewind _ _

/-- Every run of `oneQuery` names position `0` at a fresh query. -/
theorem namesFreshAt_oneQuery (t : Fin 1 → Bool) : namesFreshAt oneQuery () t 0 = true := by
  rfl

/-- A run of `oneQuery` names position `0` at a fresh query with probability `1`. -/
theorem winProb_namesFreshAt_oneQuery :
    winProb ((PMF.pure ()).bind fun s => (uniformOfFintype (Fin 1 → Bool)).map fun t =>
      namesFreshAt oneQuery s t 0) = 1 := by
  have h : (fun t : Fin 1 → Bool => namesFreshAt oneQuery () t 0) =
      Function.const _ true :=
    funext fun t => namesFreshAt_oneQuery t
  simp [h, PMF.map_const]

/-- **The fork of `oneQuery` succeeds with probability `1 / 2`.** The rerun asks the same fresh
query and gets an independent answer, which differs from the first with probability `1 / 2`. This
is `1 ^ 2 - 1 / |Bool|`, so the bound `sq_sub_div_card_le_winProb_fork` is attained. -/
theorem winProb_fork_oneQuery :
    winProb ((fork (PMF.pure ()) oneQuery).map fun r => decide (r.map Prod.fst = some 0)) =
      1 / 2 := by
  have hreplay : ∀ x v, replayBit oneQuery 0 x v = true :=
    fun x v => namesFreshAt_oneQuery _
  rw [winProb_fork_eq]
  simp only [hreplay, Bool.true_and]
  rw [PMF.bind_const]
  rw [← uniformOfFintype_map_prod (fun p : Bool × Bool => decide (p.1 ≠ p.2))]
  rw [winProb_map_uniform]
  have hcard : (Finset.univ.filter
      (fun p : Bool × Bool => decide (p.1 ≠ p.2) = true)).card = 2 := by decide
  have htotal : Fintype.card (Bool × Bool) = 4 := by decide
  rw [hcard, htotal]
  norm_num

/-- **The term `acc / |α|` is needed.** For `oneQuery`, `acc = 1`, but the fork succeeds with
probability `1 / 2 < 1 = acc ^ 2`: the forked query gets its old answer again with probability
`1 / 2`. -/
theorem not_sq_le_winProb_fork_oneQuery :
    ¬ winProb ((PMF.pure ()).bind fun s => (uniformOfFintype (Fin 1 → Bool)).map fun t =>
        namesFreshAt oneQuery s t 0) ^ 2 ≤
      winProb ((fork (PMF.pure ()) oneQuery).map fun r => decide (r.map Prod.fst = some 0)) := by
  rw [winProb_namesFreshAt_oneQuery, winProb_fork_oneQuery]
  norm_num

/-- The query of `repeatQuery` at counter `1` repeats the first, so it is not fresh. -/
theorem freshQueryAt_repeatQuery (t : Fin 2 → Bool) :
    freshQueryAt t 1 0 Table.empty (repeatQuery ()) = none := by
  rfl

/-- Forking `repeatQuery` at the position of its repeated query changes nothing: the memo table
answers that query in the rerun as in the original run. -/
theorem runLazy_forkTape_repeatQuery (t t' : Fin 2 → Bool) :
    runLazy (forkTape 1 t t') none 0 Table.empty (repeatQuery ()) =
      runLazy t none 0 Table.empty (repeatQuery ()) := by
  rfl

/-- **A repeated query is no fork point**: the fork of `repeatQuery` never succeeds. -/
theorem fork_repeatQuery : fork (PMF.pure ()) repeatQuery = PMF.pure none := by
  have hnone : ∀ (s : Unit) (t : Fin 2 → Bool),
      forkWith repeatQuery s t = Function.const _ none :=
    fun s t => funext fun t' => rfl
  simp [fork, hnone, PMF.map_const, PMF.bind_const]

/-- The state of the run of `twoQueries` at counter `1`: the table records the first answer, and
the second query is pending. -/
theorem runLazyUntil_twoQueries (t : Fin 2 → Bool) :
    runLazyUntil t ((1 : Fin 2) : ℕ) 0 Table.empty (twoQueries ()) =
      some (fun x => if x = false then some (t 0) else none,
        .liftBind true fun b => .pure (some (1, (t 0, b)))) := by
  rfl

/-- The query of `twoQueries` at counter `1` is the fresh query `true`. -/
theorem freshQueryAt_twoQueries (t : Fin 2 → Bool) :
    freshQueryAt t 1 0 Table.empty (twoQueries ()) = some true := by
  rfl

/-- The rerun of `twoQueries` forked at position `1` asks the same fresh query `true` there
(`freshQueryAt_forkTape`). -/
theorem freshQueryAt_forkTape_twoQueries (t t' : Fin 2 → Bool) :
    freshQueryAt (forkTape 1 t t') 1 0 Table.empty (twoQueries ()) = some true := by
  exact (OracleComp.freshQueryAt_forkTape 1 t t' (by simp) _ _).trans
    (freshQueryAt_twoQueries t)

/-- Two tapes with the same first answer bring `twoQueries` to the same state at counter `1`
(`runLazyUntil_congr`). -/
theorem runLazyUntil_twoQueries_congr {t t' : Fin 2 → Bool} (h : t 0 = t' 0) :
    runLazyUntil t ((1 : Fin 2) : ℕ) 0 Table.empty (twoQueries ()) =
      runLazyUntil t' ((1 : Fin 2) : ℕ) 0 Table.empty (twoQueries ()) := by
  refine OracleComp.runLazyUntil_congr (fun i hi => ?_) _ _ _ (by simp)
  have h1 : (i : ℕ) < 1 := hi
  have hv : (i : ℕ) = 0 := by omega
  have hi0 : i = 0 := Fin.ext hv
  rw [hi0]
  exact h

/-- The run of `twoQueries` resumes from its state at counter `1`
(`runLazy_eq_of_runLazyUntil`). -/
theorem runLazy_twoQueries_eq_resume (t : Fin 2 → Bool) :
    runLazy t none 0 Table.empty (twoQueries ()) =
      runLazy t none 1 (fun x => if x = false then some (t 0) else none)
        (.liftBind true fun b => .pure (some (1, (t 0, b)))) := by
  exact OracleComp.runLazy_eq_of_runLazyUntil t none (runLazyUntil_twoQueries t)

/-- **The query-index lemma for two distinct queries.** Forked at position `1`, the rerun of
`twoQueries` keeps the answer `t 0` to its first query, which the memo table records, and gets the
fresh answer `t' 1` at the forked query (`runLazy_forkTape_of_runLazyUntil_of_lookup_eq_none`). -/
theorem runLazy_forkTape_twoQueries (t t' : Fin 2 → Bool) :
    runLazy (forkTape 1 t t') none 0 Table.empty (twoQueries ()) = some (1, (t 0, t' 1)) := by
  have hx : (fun x : Bool => if x = false then some (t 0) else none) true = none := rfl
  exact (OracleComp.runLazy_forkTape_of_runLazyUntil_of_lookup_eq_none t' none
    (runLazyUntil_twoQueries t)
    hx).2

/-- **The rerun changes the forked answer.** When `t 1 ≠ t' 1`, the rerun of `twoQueries` forked
at position `1` has another output than the original run. -/
theorem runLazy_forkTape_twoQueries_ne {t t' : Fin 2 → Bool} (h : t 1 ≠ t' 1) :
    runLazy (forkTape 1 t t') none 0 Table.empty (twoQueries ()) ≠
      runLazy t none 0 Table.empty (twoQueries ()) := by
  have hr : runLazy t none 0 Table.empty (twoQueries ()) = some (1, (t 0, t 1)) := rfl
  rw [runLazy_forkTape_twoQueries, hr]
  intro hcon
  injection hcon with h2
  injection h2 with _ h3
  injection h3 with _ h4
  exact h h4.symm

/-- **A successful fork of `twoQueries` shares the first answer and splits at the second.** If the
fork returns `some (1, y, y')`, the two runs got the same answer to the first query and different
answers to the forked one (`exists_of_mem_support_fork`). -/
theorem fst_eq_and_snd_ne_of_mem_support_fork_twoQueries {y y' : Bool × Bool}
    (h : some (1, y, y') ∈ (fork (PMF.pure ()) twoQueries).support) :
    y.1 = y'.1 ∧ y.2 ≠ y'.2 := by
  obtain ⟨s, hs, t, t', x, hne, hr1, hr2, _, _⟩ := exists_of_mem_support_fork h
  have hr1' : runLazy t none 0 Table.empty (twoQueries ()) = some (1, (t 0, t 1)) := rfl
  rw [hr1'] at hr1
  rw [runLazy_forkTape_twoQueries] at hr2
  have hy : (t 0, t 1) = y := by
    cases hr1
    rfl
  have hy' : (t 0, t' 1) = y' := by
    cases hr2
    rfl
  have hy2 : y.2 = t 1 := by rw [← hy]
  have hy2' : y'.2 = t' 1 := by rw [← hy']
  refine ⟨?_, ?_⟩
  · rw [← hy, ← hy']
  · intro hcon
    rw [hy2, hy2'] at hcon
    exact hne hcon

/-- The rerun's tape over two positions, forked at position `1`, is uniform
(`uniformOfFintype_bind_map_forkTape`). -/
theorem uniformOfFintype_bind_map_forkTape_two :
    ((uniformOfFintype (Fin 2 → Bool)).bind fun t =>
        (uniformOfFintype (Fin 2 → Bool)).map (forkTape 1 t)) =
      uniformOfFintype (Fin 2 → Bool) := by
  exact uniformOfFintype_bind_map_forkTape 1

/-- The rerun of `oneQuery` has the output distribution of its original run
(`map_runLazy_forkTape`). -/
theorem map_runLazy_forkTape_oneQuery :
    ((uniformOfFintype (Fin 1 → Bool)).bind fun t =>
        (uniformOfFintype (Fin 1 → Bool)).map fun t' =>
          runLazy (forkTape 0 t t') none 0 Table.empty (oneQuery ())) =
      (uniformOfFintype (Fin 1 → Bool)).map fun t =>
        runLazy t none 0 Table.empty (oneQuery ()) := by
  exact OracleComp.map_runLazy_forkTape 0 none 0 Table.empty _

/-- The rerun of `twoQueries` forked at position `1` is its run against the lazy random oracle:
it makes two queries and the tape has two entries
(`map_runLazy_forkTape_eq_lazyRF_of_isQueryBounded_of_add_le`). -/
theorem map_runLazy_forkTape_twoQueries :
    ((uniformOfFintype (Fin 2 → Bool)).bind fun t =>
        (uniformOfFintype (Fin 2 → Bool)).map fun t' =>
          runLazy (forkTape 1 t t') none 0 Table.empty (twoQueries ())) =
      (lazyRF (twoQueries ()) Table.empty).map Prod.fst := by
  have hq : FreeM.IsQueryBounded 2 (twoQueries ()) :=
    FreeM.isQueryBounded_liftBind (q := 1) fun _ =>
      FreeM.isQueryBounded_liftBind (q := 0) fun _ => FreeM.isQueryBounded_pure _ _
  exact OracleComp.map_runLazy_forkTape_eq_lazyRF_of_isQueryBounded_of_add_le 1 none 0
    Table.empty hq (by omega)

/-- **With one possible answer the fork never succeeds** (`|α| = 1`): the forked query cannot get
a new answer. -/
theorem winProb_fork_unit {S P β : Type*} [DecidableEq P] {Q : ℕ} (X : PMF S)
    (A : S → OracleComp P Unit (Option (Fin Q × β))) :
    winProb ((fork X A).map Option.isSome) = 0 := by
  have hnone : ∀ (s : S) (t : Fin Q → Unit),
      forkWith A s t = Function.const _ none := by
    intro s t
    funext t'
    cases h1 : OracleComp.runLazy t none 0 Table.empty (A s) with
    | none => simp [forkWith, h1]
    | some v =>
      obtain ⟨p, y⟩ := v
      cases h2 : OracleComp.runLazy (forkTape p t t') none 0 Table.empty (A s) with
      | none => simp [forkWith, h1, h2]
      | some v' =>
        obtain ⟨p', y'⟩ := v'
        have hsub : t p = t' p := Subsingleton.elim _ _
        simp [forkWith, h1, h2, hsub]
  have hfork : fork X A = PMF.pure none := by
    simp only [fork, hnone, PMF.map_const, PMF.bind_const]
  rw [hfork, PMF.pure_map, winProb_pure]
  rfl

end Cslib.Crypto.FrameworkTests.Fork
