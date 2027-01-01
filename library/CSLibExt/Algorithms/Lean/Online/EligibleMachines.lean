/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Jobs that may run only on some machines: every online rule can be forced to log₂ m + 1

**Question.** Unit jobs arrive one at a time, each with the set of machines it may run on, and
each must be placed at once on one of them. How unbalanced can an online rule be forced to be,
when the jobs could have been placed one per machine?

**Model.** A deterministic rule sees, for each earlier job, its set of eligible machines and the
machine it was given, then the set of the new job, and returns a machine; it is valid when it
returns an eligible machine whenever the set is nonempty. The load of a machine is the number of
jobs placed on it.

* `Rule`, `Rule.IsValid`, `history`, `load`: the model.
* `exists_le_load`: for every valid deterministic rule and every $k \ge 0$, some $2^k$ unit jobs
  on $m = 2^k$ machines can be placed one per machine, while the rule puts at least $k + 1$ of them
  on one machine.

**Reading.** Against an assignment with one job per machine, every deterministic rule can be
forced to a largest load $\log_2 m + 1$; the rule that sends each job to an eligible machine of
least load is within $\lceil \log_2 m \rceil + 1$ times the best largest load (not formalized).

## References

* Y. Azar, J. Naor and R. Rom, *The competitiveness of on-line assignments*, Journal of Algorithms
  18 (1995), 221–237.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.EligibleMachines

/-! ### The model -/

/-- **Deterministic rule for jobs with eligible machines.** A rule receives, for each earlier job,
its set of eligible machines and the machine it was given, then the set of eligible machines of
the new job, and returns the machine of the new job. When the set is empty the rule may return
any machine; no job of the results has an empty set.

Source: introduced here. -/
abbrev Rule (α : Type*) := List (Finset α × α) → Finset α → α

/-- **Valid rule.** A rule is valid when it returns an eligible machine whenever the new job has
one; this is asked on every input.

Source: introduced here. -/
def Rule.IsValid {α : Type*} (ρ : Rule α) : Prop :=
  ∀ h s, s.Nonempty → ρ h s ∈ s

/-- **Run of a rule.** For a rule $\rho$ and a list $J$ of eligible sets, the list of pairs formed
by the eligible set of each job and the machine that $\rho$ gives it, the jobs arriving in the
order of $J$.

Source: introduced here. -/
def history {α : Type*} (ρ : Rule α) (J : List (Finset α)) : List (Finset α × α) :=
  J.foldl (fun h s => h ++ [(s, ρ h s)]) []

/-- **Load of a machine.** For a rule $\rho$, a list $J$ of eligible sets and a machine $a$, the
number of jobs of $J$ that $\rho$ places on $a$.

Source: introduced here. -/
def load {α : Type*} [DecidableEq α] (ρ : Rule α) (J : List (Finset α)) (a : α) : ℕ :=
  ((history ρ J).map Prod.snd).count a

variable {α : Type*}

/-! ### Runs -/

-- One more job adds one pair at the end of the run.
private theorem history_append_singleton (ρ : Rule α) (J : List (Finset α)) (s : Finset α) :
    history ρ (J ++ [s]) = history ρ J ++ [(s, ρ (history ρ J) s)] := by
  simp [history, List.foldl_append]

-- The run of a longer list extends the run of a shorter one.
private theorem history_append (ρ : Rule α) (J E : List (Finset α)) :
    ∃ t, history ρ (J ++ E) = history ρ J ++ t := by
  induction E using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton E s ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [(s, ρ (history ρ (J ++ E)) s)], ?_⟩
    rw [← List.append_assoc, history_append_singleton, ht, List.append_assoc]

variable [DecidableEq α]

/-! ### The adversary -/

-- After the jobs `J₀`, on the machines `M`, `2 ^ k` of them: the jobs for the first half, then
-- for the second half, then one job eligible on the two machines kept by the halves; the machine
-- kept is the one the rule chooses for that job.
private def adv [Inhabited α] (ρ : Rule α) :
    ℕ → List (Finset α) → List α → List (Finset α) × α
  | 0, _, M => ([], M.headD default)
  | k + 1, J₀, M =>
    let p := adv ρ k J₀ (M.take (2 ^ k))
    let q := adv ρ k (J₀ ++ p.1) (M.drop (2 ^ k))
    (p.1 ++ q.1 ++ [{p.2, q.2}], ρ (history ρ (J₀ ++ p.1 ++ q.1)) {p.2, q.2})

-- The invariant of the adversary: the new jobs are eligible on machines of `M` only, the machine
-- kept lies in `M` and has received at least `k` of the new jobs, and the new jobs can be placed
-- one per machine of `M` other than the machine kept.
private theorem adv_spec [Inhabited α] (ρ : Rule α) (hρ : ρ.IsValid) :
    ∀ (k : ℕ) (J₀ : List (Finset α)) (M : List α), M.length = 2 ^ k → M.Nodup →
      (∀ s ∈ (adv ρ k J₀ M).1, s.Nonempty ∧ ∀ a ∈ s, a ∈ M) ∧ (adv ρ k J₀ M).2 ∈ M ∧
      (∃ t, (history ρ (J₀ ++ (adv ρ k J₀ M).1)).map Prod.snd =
        (history ρ J₀).map Prod.snd ++ t ∧ k ≤ t.count (adv ρ k J₀ M).2) ∧
      ∃ F : List α, F.Nodup ∧ List.Forall₂ (fun a s => a ∈ s) F (adv ρ k J₀ M).1 ∧
        (∀ a ∈ F, a ∈ M ∧ a ≠ (adv ρ k J₀ M).2)
  | 0, J₀, M, hM, _ => by
    obtain ⟨x, rfl⟩ : ∃ x, M = [x] := List.length_eq_one_iff.1 (by simpa using hM)
    refine ⟨by simp [adv], by simp [adv], ⟨[], by simp [adv], by simp⟩, [], by simp [adv]⟩
  | k + 1, J₀, M, hM, hnd => by
    have hlen : (M.take (2 ^ k)).length = 2 ^ k := by
      rw [List.length_take, hM, pow_succ]; omega
    have hlen' : (M.drop (2 ^ k)).length = 2 ^ k := by
      rw [List.length_drop, hM, pow_succ]; omega
    have hsplit : M = M.take (2 ^ k) ++ M.drop (2 ^ k) := (List.take_append_drop _ _).symm
    have hnd' : (M.take (2 ^ k) ++ M.drop (2 ^ k)).Nodup := by rwa [← hsplit]
    have hdisj := (List.nodup_append.1 hnd').2.2
    obtain ⟨p1, p2, ⟨tp, htp, hcp⟩, Fp, hFnd, hFp, hFm⟩ :=
      adv_spec ρ hρ k J₀ _ hlen (List.Nodup.sublist (List.take_sublist _ _) hnd)
    set P := adv ρ k J₀ (M.take (2 ^ k))
    obtain ⟨q1, q2, ⟨tq, htq, hcq⟩, Fq, hGnd, hFq, hGm⟩ :=
      adv_spec ρ hρ k (J₀ ++ P.1) _ hlen' (List.Nodup.sublist (List.drop_sublist _ _) hnd)
    set Q := adv ρ k (J₀ ++ P.1) (M.drop (2 ^ k))
    have hxy : P.2 ≠ Q.2 := fun h => hdisj _ p2 _ q2 h
    set z := ρ (history ρ (J₀ ++ P.1 ++ Q.1)) {P.2, Q.2}
    have hz : z ∈ ({P.2, Q.2} : Finset α) := hρ _ _ ⟨P.2, by simp⟩
    have hmemM : ∀ a, a ∈ M.take (2 ^ k) ∨ a ∈ M.drop (2 ^ k) → a ∈ M := fun a ha => by
      rw [hsplit]; exact List.mem_append.2 ha
    have hadv : adv ρ (k + 1) J₀ M = (P.1 ++ Q.1 ++ [{P.2, Q.2}], z) := rfl
    rw [hadv]
    refine ⟨fun s hs => ?_, ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hs with hs | hs
      · rcases List.mem_append.1 hs with hs | hs
        · exact ⟨(p1 s hs).1, fun a ha => hmemM a (Or.inl ((p1 s hs).2 a ha))⟩
        · exact ⟨(q1 s hs).1, fun a ha => hmemM a (Or.inr ((q1 s hs).2 a ha))⟩
      · rw [List.mem_singleton] at hs
        subst hs
        refine ⟨⟨P.2, by simp⟩, fun a ha => ?_⟩
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact hmemM _ (Or.inl p2)
        · rw [Finset.mem_singleton] at ha; subst ha; exact hmemM _ (Or.inr q2)
    · rcases Finset.mem_insert.1 hz with h | h
      · rw [h]; exact hmemM _ (Or.inl p2)
      · rw [Finset.mem_singleton] at h; rw [h]; exact hmemM _ (Or.inr q2)
    · -- The kept machine received the jobs of its half and the last job.
      obtain ⟨tq', htq'⟩ : ∃ t, (history ρ (J₀ ++ P.1 ++ Q.1)).map Prod.snd =
          (history ρ J₀).map Prod.snd ++ tp ++ t ∧ t = tq := ⟨tq, by rw [htq, htp], rfl⟩
      refine ⟨tp ++ tq ++ [z], ?_, ?_⟩
      · have he : J₀ ++ (P.1 ++ Q.1 ++ [{P.2, Q.2}]) = J₀ ++ P.1 ++ Q.1 ++ [{P.2, Q.2}] := by
          simp only [List.append_assoc]
        rw [he, history_append_singleton, List.map_append, htq'.1, htq'.2]
        simp [z]
      · dsimp only
        rcases Finset.mem_insert.1 hz with h | h
        · rw [h, List.count_append, List.count_append, List.count_singleton_self]
          omega
        · rw [Finset.mem_singleton] at h
          rw [h, List.count_append, List.count_append, List.count_singleton_self]
          omega
    · -- Each pair's job goes to the machine the rule did not keep.
      let w := if z = P.2 then Q.2 else P.2
      have hw : w ∈ ({P.2, Q.2} : Finset α) := by
        simp only [w]; split_ifs <;> simp
      have hwz : w ≠ z := by
        simp only [w]; split_ifs with h
        · rw [h]; exact hxy.symm
        · exact Ne.symm h
      refine ⟨Fp ++ Fq ++ [w], ?_, List.rel_append (List.rel_append hFp hFq)
        (List.Forall₂.cons hw .nil), ?_⟩
      · have hlo : ∀ a ∈ Fp, a ∈ M.take (2 ^ k) := fun a ha => (hFm a ha).1
        have hhi : ∀ a ∈ Fq, a ∈ M.drop (2 ^ k) := fun a ha => (hGm a ha).1
        refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨hFnd, hGnd, fun a ha b hb =>
          hdisj _ (hlo a ha) _ (hhi b hb)⟩, List.nodup_singleton w, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb
        subst hb
        simp only [w] at *
        rcases List.mem_append.1 ha with ha | ha
        · split_ifs
          · exact hdisj _ (hlo a ha) _ q2
          · exact (hFm a ha).2
        · split_ifs
          · exact (hGm a ha).2
          · exact fun h => hdisj _ p2 _ (hhi a ha) h.symm
      · intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · rcases List.mem_append.1 ha with ha | ha
          · refine ⟨hmemM a (Or.inl (hFm a ha).1), fun h => ?_⟩
            rcases Finset.mem_insert.1 hz with hz' | hz'
            · exact (hFm a ha).2 (h.trans hz')
            · rw [Finset.mem_singleton] at hz'
              exact hdisj _ (hFm a ha).1 _ q2 (h.trans hz')
          · refine ⟨hmemM a (Or.inr (hGm a ha).1), fun h => ?_⟩
            rcases Finset.mem_insert.1 hz with hz' | hz'
            · exact hdisj _ p2 _ (hGm a ha).1 (h.trans hz').symm
            · rw [Finset.mem_singleton] at hz'
              exact (hGm a ha).2 (h.trans hz')
        · rw [List.mem_singleton] at ha
          subst ha
          refine ⟨?_, hwz⟩
          rcases Finset.mem_insert.1 hw with h | h
          · rw [h]; exact hmemM _ (Or.inl p2)
          · rw [Finset.mem_singleton] at h; rw [h]; exact hmemM _ (Or.inr q2)

-- The adversary adds `2 ^ k - 1` jobs.
private theorem length_adv [Inhabited α] (ρ : Rule α) :
    ∀ (k : ℕ) (J₀ : List (Finset α)) (M : List α), (adv ρ k J₀ M).1.length + 1 = 2 ^ k
  | 0, _, _ => by simp [adv]
  | k + 1, J₀, M => by
    have h1 := length_adv ρ k J₀ (M.take (2 ^ k))
    have h2 := length_adv ρ k (J₀ ++ (adv ρ k J₀ (M.take (2 ^ k))).1) (M.drop (2 ^ k))
    simp only [adv, List.length_append, List.length_singleton]
    rw [pow_succ]
    omega

/-- **For every deterministic rule and every k ≥ 0, some 2^k unit jobs on m = 2^k machines can be
placed one per machine, while the rule puts k + 1 of them on one machine.** Let $k \ge 0$ and let
$\rho$ be a valid deterministic rule on the machines $0, \dots, 2^k - 1$. Then there are $2^k$ unit
jobs, each with a nonempty set of eligible machines, that can be placed one per machine on
eligible machines, while the rule places at least $k + 1$ of them on one machine.

Source: Y. Azar, J. Naor and R. Rom, *The competitiveness of on-line assignments*, Journal of
Algorithms 18 (1995), in substance. -/
theorem exists_le_load (k : ℕ) (ρ : Rule (Fin (2 ^ k))) (hρ : ρ.IsValid) :
    ∃ J : List (Finset (Fin (2 ^ k))), J.length = 2 ^ k ∧ (∀ s ∈ J, s.Nonempty) ∧
      (∃ F : List (Fin (2 ^ k)), F.Nodup ∧ List.Forall₂ (fun a s => a ∈ s) F J) ∧
      ∃ a, k + 1 ≤ load ρ J a := by
  let _inst : Inhabited (Fin (2 ^ k)) := ⟨⟨0, Nat.two_pow_pos k⟩⟩
  set A := adv ρ k [] (List.finRange (2 ^ k))
  obtain ⟨h1, h2, ⟨t, ht, hc⟩, F, hFnd, hF, hFm⟩ :=
    adv_spec ρ hρ k [] (List.finRange (2 ^ k)) (List.length_finRange) (List.nodup_finRange _)
  have hlast : ρ (history ρ A.1) {A.2} = A.2 := Finset.mem_singleton.1 (hρ _ _ ⟨A.2, by simp⟩)
  refine ⟨A.1 ++ [{A.2}], ?_, fun s hs => ?_,
    ⟨F ++ [A.2], ?_, List.rel_append hF (.cons (by simp) .nil)⟩, A.2, ?_⟩
  · rw [List.length_append, List.length_singleton, length_adv]
  · rcases List.mem_append.1 hs with hs | hs
    · exact (h1 s hs).1
    · rw [List.mem_singleton] at hs; subst hs; exact ⟨A.2, by simp⟩
  · exact List.nodup_append.2 ⟨hFnd, List.nodup_singleton _, fun a ha b hb => by
      rw [List.mem_singleton] at hb; subst hb; exact (hFm a ha).2⟩
  · have h0 : history ρ ([] : List (Finset (Fin (2 ^ k)))) = [] := rfl
    simp only [List.nil_append, h0, List.map_nil] at ht
    unfold load
    rw [history_append_singleton, List.map_append, ht, hlast, List.map_cons, List.map_nil,
      List.count_append, List.count_singleton_self]
    exact Nat.succ_le_succ hc

end Cslib.Algorithms.Lean.Online.EligibleMachines
