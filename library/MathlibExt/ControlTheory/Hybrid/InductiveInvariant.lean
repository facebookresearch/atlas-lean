/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.Hybrid.Reachability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Inductive invariants of a hybrid automaton

A set of hybrid states that contains the initial states, is closed under continuous evolution
inside the domains and is closed under discrete transitions contains the state of every
execution at every time, hence every reachable state.

## Main results

* `ControlTheory.Hybrid.Automaton.inductive_invariant_contains_reachable`: let `M` be a set of
  pairs of a mode and a continuous state that contains the initial states (initiation), contains
  `(q, φ t)` for `t ∈ [0, T]` whenever `(q, φ 0) ∈ M` and `φ` solves the ODE of mode `q` on
  `[0, T]` while staying in the domain of `q` on `[0, T)` (flow closure), and contains every reset
  `(q', y)` of a pair `(q, x) ∈ M` whose state lies in the guard of an edge `(q, q')` (jump
  closure). Then every execution stays in `M` at every time of every interval, every reachable
  state lies in `M`, and every set of safe states containing `M` is never left.

## References

* John Lygeros, *Lecture Notes on Hybrid Systems*, ENSIETA, 2004, Proposition 5.1,
  Definition 5.1 and Proposition 5.2, pp. 39–40.
  <https://people.eecs.berkeley.edu/~sastry/ee291e/lygeros.pdf>
-/

public section

namespace ControlTheory.Hybrid

open Set

variable {Q : Type*} {n : ℕ} {N : WithTop ℕ}

-- Flow closure keeps a segment of an execution in `M` once its starting pair is in `M`.
private lemma segment_mem {H : Automaton Q n} {M : Set (Q × EuclideanSpace ℝ (Fin n))}
    (hflow : ∀ (q : Q) (x : EuclideanSpace ℝ (Fin n)), (q, x) ∈ M → ∀ T : ℝ, 0 ≤ T →
      ∀ φ : ℝ → EuclideanSpace ℝ (Fin n), φ 0 = x →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (H.field q (φ t)) (Icc 0 T) t) →
      (∀ t ∈ Ico 0 T, φ t ∈ H.domain q) → ∀ t ∈ Icc 0 T, (q, φ t) ∈ M)
    {tr : Trajectory Q n N} (hex : H.IsExecution tr) (i : {i : ℕ // (i : WithTop ℕ) ≤ N})
    (hstart : (tr.mode i (tr.time.interval i).start,
      tr.state i (tr.time.interval i).start) ∈ M)
    {t : ℝ} (ht : t ∈ (tr.time.interval i).times) : (tr.mode i t, tr.state i t) ∈ M := by
  let I := tr.time.interval i
  let a := I.start
  obtain ⟨hat, hend⟩ := (I.mem_times_iff t).mp ht
  have hT : 0 ≤ t - a := sub_nonneg.mpr hat
  have hstop : (t : WithTop ℝ) ≤ I.stop := hend.elim le_of_lt fun h => h.2.le
  -- Only the endpoint of the shifted segment can reach the stop.
  have hbefore : ∀ s ∈ Ico 0 (t - a), a ≤ a + s ∧ ↑(a + s) < I.stop := fun _ hs =>
    ⟨le_add_of_nonneg_right hs.1,
      (WithTop.coe_strictMono (lt_sub_iff_add_lt'.mp hs.2)).trans_le hstop⟩
  have hmaps : MapsTo (fun s : ℝ => a + s) (Icc 0 (t - a)) I.times := by
    rw [← insert_right_Ico hT]
    rintro s (rfl | hs)
    · simpa using ht
    · obtain ⟨hle, hlt⟩ := hbefore s hs
      exact (I.mem_times_iff _).mpr ⟨hle, Or.inl hlt⟩
  let φ := fun s : ℝ => tr.state i (a + s)
  rw [hex.mode_eq i t ht]
  suffices (tr.mode i a, φ (t - a)) ∈ M by simpa [φ] using this
  refine hflow _ (tr.state i a) hstart _ hT φ (by simp [φ]) ?_ ?_ _ (right_mem_Icc.mpr hT)
  · intro s hs
    have h := hex.flow i (a + s) (hmaps hs)
    rw [hex.mode_eq i _ (hmaps hs)] at h
    simpa [φ, Function.comp_def] using
      h.scomp s ((hasDerivAt_id s).const_add a).hasDerivWithinAt hmaps
  · intro s hs
    obtain ⟨hle, hlt⟩ := hbefore s hs
    rw [← hex.mode_eq i _ (hmaps (Ico_subset_Icc_self hs))]
    exact hex.domain_mem i _ hle hlt

-- The theorem of the page.

/-- **Inductive invariants contain the reachable states.** Let $H$ be a hybrid automaton with
modes in $Q$, continuous states in $\mathbb{R}^n$, vector fields $f(q, \cdot)$, set of initial
states $\mathrm{Init}$, domains $\mathrm{Dom}(q)$, set of edges $E$, guards $G(e)$ and resets
$R(e, x)$, and let $M \subseteq Q \times \mathbb{R}^n$. Suppose that

1. (initiation) $\mathrm{Init} \subseteq M$;
2. (flow closure) whenever $(q, x) \in M$, $T \ge 0$, and $\varphi : \mathbb{R} \to \mathbb{R}^n$
   satisfies $\varphi(0) = x$, has derivative $f(q, \varphi(t))$ within $[0, T]$ at every
   $t \in [0, T]$, and satisfies $\varphi(t) \in \mathrm{Dom}(q)$ for $t \in [0, T)$, then
   $(q, \varphi(t)) \in M$ for all $t \in [0, T]$;
3. (jump closure) whenever $(q, x) \in M$, $e = (q, q') \in E$ and $x \in G(e)$, then
   $(q', y) \in M$ for every $y \in R(e, x)$.

Then every execution $(\tau, q, x)$ of $H$, with hybrid time set $\tau$ made of intervals $I_i$
and with mode $q_i$ and continuous state $x_i$ on $I_i$, satisfies $(q_i(t), x_i(t)) \in M$ for
every interval $I_i$ of $\tau$ and every $t \in I_i$. In particular every reachable state lies
in $M$, and if $M \subseteq F$ for a set $F$ of safe states, then $H$ never leaves $F$: every
execution satisfies $(q_i(t), x_i(t)) \in F$ for every interval $I_i$ and every $t \in I_i$, and
every reachable state lies in $F$.

Source: as stated on the repository page [Inductive invariants of a hybrid automaton contain its
reachable
states](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/hybrid-systems/executions-with-half-open-domains/inductive-invariants-of-a-hybrid-automaton-contain-its-reachable-states.md),
which credits [J. Lygeros, *Lecture Notes on Hybrid Systems* (Proposition 5.1, Definition 5.1
and Proposition 5.2, and the inductive procedure checking initial states, continuous evolution in
the domain and discrete transitions, pp. 39–40)][lygeros2004hybrid] (not read; unverified). -/
theorem Automaton.inductive_invariant_contains_reachable {H : Automaton Q n}
    {M : Set (Q × EuclideanSpace ℝ (Fin n))} (hinit : H.init ⊆ M)
    (hflow : ∀ (q : Q) (x : EuclideanSpace ℝ (Fin n)), (q, x) ∈ M → ∀ T : ℝ, 0 ≤ T →
      ∀ φ : ℝ → EuclideanSpace ℝ (Fin n), φ 0 = x →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (H.field q (φ t)) (Icc 0 T) t) →
      (∀ t ∈ Ico 0 T, φ t ∈ H.domain q) → ∀ t ∈ Icc 0 T, (q, φ t) ∈ M)
    (hjump : ∀ (q q' : Q) (x : EuclideanSpace ℝ (Fin n)) (he : (q, q') ∈ H.edges),
      (q, x) ∈ M → x ∈ H.guard ⟨(q, q'), he⟩ → ∀ y ∈ H.reset ⟨(q, q'), he⟩ x, (q', y) ∈ M) :
    (∀ (N : WithTop ℕ) (tr : Trajectory Q n N), H.IsExecution tr →
      ∀ (i : {i : ℕ // (i : WithTop ℕ) ≤ N}) (t : ℝ), t ∈ (tr.time.interval i).times →
        (tr.mode i t, tr.state i t) ∈ M) ∧
    H.reachable ⊆ M ∧
    ∀ F : Set (Q × EuclideanSpace ℝ (Fin n)), M ⊆ F →
      (∀ (N : WithTop ℕ) (tr : Trajectory Q n N), H.IsExecution tr →
        ∀ (i : {i : ℕ // (i : WithTop ℕ) ≤ N}) (t : ℝ), t ∈ (tr.time.interval i).times →
          (tr.mode i t, tr.state i t) ∈ F) ∧
      H.reachable ⊆ F := by
  have stop_mem {I : TimeInterval} {t : ℝ} (hc : I.rightClosed) (hs : I.stop = ↑t) :
      t ∈ I.times := by
    rw [I.times_eq_Icc hc hs, right_mem_Icc]
    exact WithTop.coe_le_coe.mp (I.start_le_stop.trans_eq hs)
  have hexec : ∀ (N : WithTop ℕ) (tr : Trajectory Q n N), H.IsExecution tr →
      ∀ (i : {i : ℕ // (i : WithTop ℕ) ≤ N}) (t : ℝ), t ∈ (tr.time.interval i).times →
        (tr.mode i t, tr.state i t) ∈ M := by
    rintro N tr hex ⟨k, hk⟩ t ht
    refine segment_mem hflow hex _ ?_ ht
    -- Every segment starts in `M`, by induction on its index.
    clear ht
    induction k with
    | zero => exact hinit hex.initial
    | succ k ih =>
      have hk' := (WithTop.coe_mono (Nat.le_succ k)).trans hk
      let i : {i : ℕ // (i : WithTop ℕ) ≤ N} := ⟨k, hk'⟩
      obtain ⟨hc, hs⟩ := tr.time.joins i hk
      have hmem := segment_mem hflow hex i (ih hk') (stop_mem hc hs)
      obtain ⟨he, hguard, hreset⟩ := hex.jump i hk
      exact hjump _ _ _ he hmem hguard _ hreset
  have hreach : H.reachable ⊆ M := by
    intro s hs
    obtain ⟨N, tr, hfs⟩ := Automaton.exists_finalState_of_mem_reachable hs
    obtain ⟨k, hk, t, hclosed, hstop, rfl⟩ := hfs.endsAt
    exact hexec N tr hfs.execution ⟨k, hk.le⟩ t (stop_mem hclosed hstop.symm)
  exact ⟨hexec, hreach, fun F hF =>
    ⟨fun N tr hex i t ht => hF (hexec N tr hex i t ht), hreach.trans hF⟩⟩

end ControlTheory.Hybrid
