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

-- Proof-only lemmas.

-- The times of an interval from its start up to one of its times are times of the interval.
private lemma mem_times_of_le {I : TimeInterval} {s t : ℝ} (ht : t ∈ I.times)
    (hs : I.start ≤ s) (hst : s ≤ t) : s ∈ I.times := by
  rw [TimeInterval.mem_times_iff] at ht ⊢
  refine ⟨hs, ?_⟩
  rcases hst.lt_or_eq with hlt | rfl
  · left
    rcases ht.2 with h | ⟨-, h⟩
    · exact (WithTop.coe_lt_coe.2 hlt).trans h
    · rw [← h]
      exact WithTop.coe_lt_coe.2 hlt
  · exact ht.2

-- A time before one of the times of an interval lies before its stop.
private lemma lt_stop_of_lt {I : TimeInterval} {s t : ℝ} (ht : t ∈ I.times) (hst : s < t) :
    (s : WithTop ℝ) < I.stop := by
  rw [TimeInterval.mem_times_iff] at ht
  rcases ht.2 with h | ⟨-, h⟩
  · exact (WithTop.coe_lt_coe.2 hst).trans h
  · rw [← h]
    exact WithTop.coe_lt_coe.2 hst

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
  set I := tr.time.interval i with hI
  set a := I.start with ha
  set q := tr.mode i a with hq
  have hat : a ≤ t := ((TimeInterval.mem_times_iff _ _).1 ht).1
  have hmem : ∀ s ∈ Icc a t, s ∈ I.times := fun s hs => mem_times_of_le ht hs.1 hs.2
  have hmode : ∀ s ∈ I.times, tr.mode i s = q := fun s hs => hex.mode_eq i s hs
  -- the segment, shifted to start at time `0`
  set φ : ℝ → EuclideanSpace ℝ (Fin n) := fun s => tr.state i (a + s) with hφ
  have hmaps : MapsTo (fun s : ℝ => a + s) (Icc 0 (t - a)) (Icc a t) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hderiv : ∀ s ∈ Icc 0 (t - a), HasDerivWithinAt φ (H.field q (φ s)) (Icc 0 (t - a)) s := by
    intro s hs
    have hs' := hmaps hs
    have h := HasDerivWithinAt.mono (hex.flow i (a + s) (hmem _ hs')) (fun u hu => hmem u hu)
    rw [hmode _ (hmem _ hs')] at h
    have hshift : HasDerivWithinAt (fun s : ℝ => a + s) 1 (Icc 0 (t - a)) s :=
      HasDerivAt.hasDerivWithinAt (HasDerivAt.const_add a (hasDerivAt_id s))
    simpa [φ, Function.comp_def] using HasDerivWithinAt.scomp s h hshift hmaps
  have hdom : ∀ s ∈ Ico 0 (t - a), φ s ∈ H.domain q := by
    intro s hs
    have hlt : a + s < t := by linarith [hs.2]
    have h := hex.domain_mem i (a + s) (by linarith [hs.1]) (lt_stop_of_lt ht hlt)
    rwa [hmode _ (hmem _ ⟨by linarith [hs.1], hlt.le⟩)] at h
  have h := hflow q (tr.state i a) hstart (t - a) (by linarith) φ (by simp [φ]) hderiv hdom
    (t - a) ⟨by linarith, le_rfl⟩
  rw [hmode t ht]
  simpa [φ] using h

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
  -- every segment starts in `M`, by induction on its index
  have hstarts : ∀ (N : WithTop ℕ) (tr : Trajectory Q n N), H.IsExecution tr →
      ∀ (k : ℕ) (hk : (k : WithTop ℕ) ≤ N),
        (tr.mode ⟨k, hk⟩ (tr.time.interval ⟨k, hk⟩).start,
          tr.state ⟨k, hk⟩ (tr.time.interval ⟨k, hk⟩).start) ∈ M := by
    intro N tr hex k
    induction k with
    | zero => exact fun _ => hinit hex.initial
    | succ k ih =>
      intro hk
      have hk' : (k : WithTop ℕ) ≤ N := le_trans (WithTop.coe_le_coe.2 (Nat.le_succ k)) hk
      set i : {i : ℕ // (i : WithTop ℕ) ≤ N} := ⟨k, hk'⟩ with hi
      set j : {i : ℕ // (i : WithTop ℕ) ≤ N} := ⟨k + 1, hk⟩ with hj
      set t := (tr.time.interval j).start with htdef
      -- the junction time is the included right endpoint of segment `i`
      obtain ⟨hclosed, hstop⟩ := tr.time.joins i hk
      have ht : t ∈ (tr.time.interval i).times := by
        rw [TimeInterval.mem_times_iff]
        refine ⟨?_, Or.inr ⟨hclosed, hstop.symm⟩⟩
        have h := (tr.time.interval i).start_le_stop
        rw [hstop] at h
        exact WithTop.coe_le_coe.1 h
      have hmem := segment_mem hflow hex i (ih hk') ht
      obtain ⟨he, hguard, hreset⟩ := hex.jump i hk
      exact hjump _ _ _ he hmem hguard _ hreset
  have hexec : ∀ (N : WithTop ℕ) (tr : Trajectory Q n N), H.IsExecution tr →
      ∀ (i : {i : ℕ // (i : WithTop ℕ) ≤ N}) (t : ℝ), t ∈ (tr.time.interval i).times →
        (tr.mode i t, tr.state i t) ∈ M :=
    fun N tr hex i t ht => segment_mem hflow hex i (hstarts N tr hex i.1 i.2) ht
  have hreach : H.reachable ⊆ M := by
    intro s hs
    obtain ⟨N, tr, hfs⟩ := Automaton.exists_finalState_of_mem_reachable hs
    obtain ⟨k, hk, t, hclosed, hstop, hst⟩ := hfs.endsAt
    have ht : t ∈ (tr.time.interval ⟨k, hk.le⟩).times := by
      rw [TimeInterval.mem_times_iff]
      refine ⟨?_, Or.inr ⟨hclosed, hstop⟩⟩
      have h := (tr.time.interval ⟨k, hk.le⟩).start_le_stop
      rw [← hstop] at h
      exact WithTop.coe_le_coe.1 h
    rw [← hst]
    exact hexec N tr hfs.execution _ t ht
  exact ⟨hexec, hreach, fun F hF =>
    ⟨fun N tr hex i t ht => hF (hexec N tr hex i t ht), hreach.trans hF⟩⟩

end ControlTheory.Hybrid
