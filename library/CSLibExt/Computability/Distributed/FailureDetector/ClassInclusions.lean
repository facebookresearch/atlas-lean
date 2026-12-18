/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.FailureDetector
public import Mathlib.Data.Fintype.Fin

/-!
# Inclusions of failure detector classes

Weakening completeness, weakening accuracy from all targets to one, or weakening accuracy
from perpetual to eventual gives an inclusion of sets of detectors. Two small populations
admit further implications. With at most two processes, weak completeness implies strong
completeness (`Detector.weakComp_strong_of_le_two`). Thus
`DetectorClass.detectors_subset_of_requirements`, stated for $n \ge 1$ processes (`Fin n`),
compares completeness only when $n \ge 3$.
With one process, every target is the correct target.

These deductions concern the properties of all histories allowed by each abstract detector,
not reductions between detectors. The underlying classes are those of T. D. Chandra and
S. Toueg, *Unreliable failure detectors for reliable distributed systems*, Technical Report
TR95-1535, Department of Computer Science, Cornell University, August 1995 (hdl:1813/7192),
§§2.1–2.4 and Figure 1 (not read; unverified); the paper appeared in the Journal of the ACM
43(2):225–267, 1996.
-/

@[expose] public section

namespace Cslib.Distributed.FailureDetector

namespace DetectorClass

/-- **Failure detector classes that require strong completeness.** Among the eight Chandra–Toueg
failure detector classes, this indicator holds exactly for $\mathcal P$, $\mathcal S$,
$\Diamond\mathcal P$ and $\Diamond\mathcal S$, the classes defined with strong completeness: from
some time on, every correct process permanently suspects every process that crashes. The other four,
$\mathcal Q$, $\mathcal W$, $\Diamond\mathcal Q$ and $\Diamond\mathcal W$, are defined with weak
completeness: from some time on, some correct process, which may depend on the crashed process,
permanently suspects each process that crashes.

Source: T. D. Chandra and S. Toueg, *Unreliable failure detectors for reliable distributed systems*,
Technical Report TR95-1535, Department of Computer Science, Cornell University, August 1995,
§2.3.1, §2.4 and Figure 1 (not read; unverified); the paper appeared in the Journal of the ACM
43(2):225–267, 1996. -/
def allObservers : DetectorClass → Bool
  | .perfect | .strong | .eventuallyPerfect | .eventuallyStrong => true
  | _ => false

/-- **Failure detector classes that require strong or eventual strong accuracy.** Among the eight
Chandra–Toueg failure detector classes, this indicator holds exactly for $\mathcal P$, $\mathcal Q$,
$\Diamond\mathcal P$ and $\Diamond\mathcal Q$, the classes defined with strong or eventual strong
accuracy, which protect every correct process rather than one.
Strong accuracy ($\mathcal P$, $\mathcal Q$):
at no time is a process that has not crashed suspected by a process that has not crashed. Eventual
strong accuracy ($\Diamond\mathcal P$, $\Diamond\mathcal Q$): from some time on, no correct process
is suspected by a correct process. The other four classes are defined with weak or eventual weak
accuracy, which protect only some fixed correct process.

Source: T. D. Chandra and S. Toueg, *Unreliable failure detectors for reliable distributed systems*,
Technical Report TR95-1535, Department of Computer Science, Cornell University, August 1995,
§2.3.2, §2.4 and Figure 1 (not read; unverified); the paper appeared in the Journal of the ACM
43(2):225–267, 1996. -/
def allTargets : DetectorClass → Bool
  | .perfect | .q | .eventuallyPerfect | .eventuallyQ => true
  | _ => false

/-- **Failure detector classes that require accuracy at all times.** Among the eight Chandra–Toueg
failure detector classes, this indicator holds exactly for $\mathcal P$, $\mathcal Q$, $\mathcal S$
and $\mathcal W$, the classes defined with strong or weak accuracy, which constrain at every time
the suspicions of every process that has not crashed by then. The four classes $\Diamond\mathcal P$,
$\Diamond\mathcal Q$, $\Diamond\mathcal S$ and $\Diamond\mathcal W$ are defined with eventual strong
or eventual weak accuracy, which constrain only the suspicions of correct processes, and only from
some time on.

Source: T. D. Chandra and S. Toueg, *Unreliable failure detectors for reliable distributed systems*,
Technical Report TR95-1535, Department of Computer Science, Cornell University, August 1995,
§2.3.2, §2.4 and Figure 1 (not read; unverified); the paper appeared in the Journal of the ACM
43(2):225–267, 1996. -/
def perpetual : DetectorClass → Bool
  | .perfect | .q | .strong | .weak => true
  | _ => false

end DetectorClass

namespace Detector

variable {Proc : Type*} [Finite Proc] {D : Detector Proc}

private theorem strongComp_weak (h : D.StrongCompleteness) : D.WeakCompleteness := by
  intro F H hH
  obtain ⟨T, hT⟩ := h F H hH
  obtain ⟨q, hq⟩ := F.exists_correct
  exact ⟨T, fun p hp => ⟨q, hq, hT p hp q hq⟩⟩

private theorem strongAcc_weak (h : D.StrongAccuracy) : D.WeakAccuracy := by
  intro F H hH
  obtain ⟨p, hp⟩ := F.exists_correct
  exact ⟨p, hp, fun t q => h F H hH t p q (hp t)⟩

private theorem strongAcc_eventual (h : D.StrongAccuracy) : D.EventualStrongAccuracy := by
  intro F H hH
  exact ⟨0, fun t _ p hp q hq => h F H hH t p q (hp t) (hq t)⟩

private theorem weakAcc_eventual (h : D.WeakAccuracy) : D.EventualWeakAccuracy := by
  intro F H hH
  obtain ⟨p, hp, hnever⟩ := h F H hH
  exact ⟨0, p, hp, fun t _ q hq => hnever t q (hq t)⟩

private theorem eventualStrongAcc_weak (h : D.EventualStrongAccuracy) : D.EventualWeakAccuracy := by
  intro F H hH
  obtain ⟨T, hT⟩ := h F H hH
  obtain ⟨p, hp⟩ := F.exists_correct
  exact ⟨T, p, hp, fun t ht => hT t ht p hp⟩

private theorem weakComp_strong_of_le_two {n : ℕ} (hn : n ≤ 2) {D : Detector (Fin n)}
    (h : D.WeakCompleteness) : D.StrongCompleteness := by
  intro F H hH
  obtain ⟨T, hT⟩ := h F H hH
  refine ⟨T, fun p hp q hq => ?_⟩
  obtain ⟨r, hr, hperm⟩ := hT p hp
  obtain ⟨t, ht⟩ := hp
  have hqp : q ≠ p := fun he => hq t (he ▸ ht)
  have hrp : r ≠ p := fun he => hr t (he ▸ ht)
  have he : q = r := by omega
  exact he ▸ hperm

private theorem weakAcc_strong_of_subsingleton [Subsingleton Proc] (h : D.WeakAccuracy) :
    D.StrongAccuracy := by
  intro F H hH t p q _ hq
  obtain ⟨r, _, hnever⟩ := h F H hH
  exact Subsingleton.elim r p ▸ hnever t q hq

private theorem eventualWeakAcc_strong_of_subsingleton [Subsingleton Proc]
    (h : D.EventualWeakAccuracy) : D.EventualStrongAccuracy := by
  intro F H hH
  obtain ⟨T, r, _, hnever⟩ := h F H hH
  exact ⟨T, fun t ht p _ q hq => Subsingleton.elim r p ▸ hnever t ht q hq⟩

end Detector

namespace DetectorClass

-- List also the weaker properties implied by each defining pair. This lets the three
-- requirements be compared separately, without case-splitting on pairs of class names.
private theorem mem_iff_requirements {Proc : Type*} [Finite Proc] {D : Detector Proc}
    (k : DetectorClass) : D ∈ k.detectors ↔
      D.WeakCompleteness ∧ (k.allObservers → D.StrongCompleteness) ∧
      D.EventualWeakAccuracy ∧ (k.allTargets → D.EventualStrongAccuracy) ∧
      (k.perpetual → D.WeakAccuracy) ∧ (k.allTargets → k.perpetual → D.StrongAccuracy) := by
  have hc := @Detector.strongComp_weak Proc _ D
  have hw := @Detector.strongAcc_weak Proc _ D
  have he := @Detector.strongAcc_eventual Proc _ D
  have hwe := @Detector.weakAcc_eventual Proc _ D
  have hew := @Detector.eventualStrongAcc_weak Proc _ D
  cases k <;> simp [detectors, allObservers, allTargets, perpetual] <;> tauto

/-- **A sufficient condition for inclusion between failure detector classes.** Fix $n \ge 1$
processes, crash patterns (growing sets of crashed processes over discrete time) in which at least
one process never crashes, and detectors, each assigning to every crash pattern a set of permitted
suspicion histories. Let $a$ and $b$ be two of the eight Chandra–Toueg classes. Every detector of
class $a$ is of class $b$ provided that: when $n \ge 3$, $a$ requires strong completeness whenever
$b$ does; when $n \ge 2$, $a$ requires strong or eventual strong accuracy whenever $b$ requires one
of them; and $a$ requires accuracy at all times whenever $b$ does.

Source: derived here from the definitions of T. D. Chandra and S. Toueg, *Unreliable failure
detectors for reliable distributed systems*, Technical Report TR95-1535, Department of Computer
Science, Cornell University, August 1995,
§§2.1–2.4 and Figure 1 (not read; unverified); the paper appeared in the Journal of the ACM
43(2):225–267, 1996. -/
theorem detectors_subset_of_requirements {n : ℕ} (hn : 0 < n) {a b : DetectorClass}
    (hc : 3 ≤ n → b.allObservers → a.allObservers) (ha : 2 ≤ n → b.allTargets → a.allTargets)
    (ht : b.perpetual → a.perpetual) : a.detectors (Proc := Fin n) ⊆ b.detectors := by
  intro D hD
  obtain ⟨hw, hs, hew, hes, hpw, hps⟩ := (mem_iff_requirements a).mp hD
  apply (mem_iff_requirements b).mpr
  refine ⟨hw, fun hb => ?_, hew, fun hb => ?_, fun hb => hpw (ht hb), fun hb htime => ?_⟩
  · by_cases h : 3 ≤ n
    · exact hs (hc h hb)
    · exact Detector.weakComp_strong_of_le_two (by omega) hw
  · by_cases h : 2 ≤ n
    · exact hes (ha h hb)
    · obtain rfl : n = 1 := by omega
      exact Detector.eventualWeakAcc_strong_of_subsingleton hew
  · by_cases h : 2 ≤ n
    · exact hps (ha h hb) (ht htime)
    · obtain rfl : n = 1 := by omega
      exact Detector.weakAcc_strong_of_subsingleton (hpw (ht htime))

end DetectorClass

end Cslib.Distributed.FailureDetector
