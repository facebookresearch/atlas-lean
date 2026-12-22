/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Semantics.LTS.WSTS
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Cslib.Foundations.Semantics.LTS.Simulation

/-!
# Monotonicity of firing sequences

Adding a marking `L` placewise to the markings of a weighted place/transition net preserves its
firing sequences: a finite firing sequence from `M` to `M'` leads from `M + L` to `M' + L`, and an
infinite sequence of transitions enabled at `M` is enabled at `M + L`, along the markings shifted by
`L`. Enabling asks for at least the input weight at each place, and firing subtracts the input
weight and adds the output weight at every place, so the added tokens are carried along unchanged.

## Main results

* `Cslib.PlaceTransitionNet.firing_monotonicity`: both parts, for finite firing sequences in the
  labelled multistep form `LTS.MTr` of the net's `toLTS` and for infinite sequences of transitions
  enabled at a marking, in the form of CSLib's `LTS.OmegaExecution`.

## Implementation notes

The statement holds for every weighted net, ordinary nets (`PlaceTransitionNet.IsOrdinary`, every
arc of weight one) included. Firing one transition from `M + L` ends exactly at `M' + L`
(`toLTS_Tr_add`, the exact form of `toLTS_Tr_mono`), so `fun M => M + L` is a simulation map of
the firing relation into itself (CSLib's `LTS.IsSimulationMap`), whose `sim_trace` gives the
finite form `toLTS_MTr_add`; `run?_add` is the same statement for the evaluator `run?`, and
`toLTS_omegaExecution_add` maps an infinite execution state by state.

## References

* J. Esparza, *Petri Nets*, lecture notes, Technical University of Munich, version of
  18 June 2019, Lemma 1.3.7, p. 16 (not read; unverified).
-/

public section

namespace Cslib.PlaceTransitionNet

variable {P T : Type*} [Fintype P] [Fintype T] (N : PlaceTransitionNet P T)

-- Firing one transition from `M + L` ends exactly at `M' + L`.
theorem toLTS_Tr_add {M M' : Marking P} {t : T} (L : Marking P) (h : N.toLTS.Tr M t M') :
    N.toLTS.Tr (M + L) t (M' + L) := by
  refine ⟨Enabled.mono N (fun p => Nat.le_add_right (M p) (L p)) h.1, fun p => ?_⟩
  have hin := h.1 p
  have hout := h.2 p
  simp only [Pi.add_apply]
  omega

-- The finite form, through CSLib's transport of multistep transitions along simulation maps.
theorem toLTS_MTr_add {M M' : Marking P} {σ : List T} (L : Marking P) (h : N.toLTS.MTr M σ M') :
    N.toLTS.MTr (M + L) σ (M' + L) :=
  LTS.IsSimulationMap.sim_trace (f := (· + L)) (fun _ _ _ hs => N.toLTS_Tr_add L hs) h

-- The finite form for the evaluator `run?`.
theorem run?_add {M M' : Marking P} {σ : List T} (L : Marking P) (h : N.run? M σ = some M') :
    N.run? (M + L) σ = some (M' + L) :=
  (N.run?_eq_some_iff _ _ _).mpr (N.toLTS_MTr_add L ((N.run?_eq_some_iff _ _ _).mp h))

-- The infinite form: the markings of an infinite execution, shifted by `L`, form an infinite
-- execution with the same transitions.
theorem toLTS_omegaExecution_add {ss : ωSequence (Marking P)} {σ : ωSequence T} (L : Marking P)
    (h : N.toLTS.OmegaExecution ss σ) : N.toLTS.OmegaExecution (ss.map (· + L)) σ :=
  fun i => N.toLTS_Tr_add L (h i)

/-- **Adding tokens preserves finite and infinite firing sequences.**

Let $N$ be a weighted place/transition net with a finite set $P$ of places and a finite set $T$ of
transitions, not both empty, where $W(p, t) \in \mathbb{N}$ is the weight of the arc from a place
$p$ to a transition $t$ and $W(t, p) \in \mathbb{N}$ the weight of the arc from $t$ to $p$, a
weight $0$ meaning that there is no such arc. A marking $M : P \to \mathbb{N}$ gives the number of
tokens at each place, with no upper bound, and markings are added placewise:
$(M + L)(p) = M(p) + L(p)$. A transition $t$ is enabled at a marking $M$ when
$W(p, t) \le M(p)$ for every place $p$; firing it then leads to the marking $M'$ with
$M'(p) = M(p) - W(p, t) + W(t, p)$ for every place $p$, written $M [t\rangle M'$. For a finite
sequence of transitions $\sigma = t_1 \cdots t_n$, $M [\sigma\rangle M'$ means that there are
markings $M_0, M_1, \dots, M_n$ with $M_0 = M$, $M_n = M'$ and $M_{i-1} [t_i\rangle M_i$ for
$1 \le i \le n$; for the empty sequence it means $M' = M$. An infinite sequence of transitions
$\sigma = t_1 t_2 \cdots$ is enabled at $M$ when there are markings $M_1, M_2, \dots$ with
$M_{i-1} [t_i\rangle M_i$ for every $i \ge 1$, where $M_0 = M$. Let $M$ and $L$ be markings.

1. If $M [\sigma\rangle M'$ for a finite sequence of transitions $\sigma$ and a marking $M'$, then
   $M + L [\sigma\rangle M' + L$.
2. If an infinite sequence of transitions is enabled at $M$, then it is enabled at $M + L$.

Source: J. Esparza, *Petri Nets*, lecture notes, Technical University of Munich, version of
18 June 2019, Lemma 1.3.7, p. 16 (not read; unverified), for nets whose arcs all have weight one;
the weighted case is derived here. -/
theorem firing_monotonicity (M L : Marking P) :
    (∀ (σ : List T) (M' : Marking P), N.toLTS.MTr M σ M' → N.toLTS.MTr (M + L) σ (M' + L)) ∧
      ∀ σ : ωSequence T,
        (∃ ss : ωSequence (Marking P), ss 0 = M ∧ N.toLTS.OmegaExecution ss σ) →
          ∃ ss : ωSequence (Marking P), ss 0 = M + L ∧ N.toLTS.OmegaExecution ss σ :=
  ⟨fun _ _ h => N.toLTS_MTr_add L h, fun _ ⟨ss, hss, h⟩ =>
    ⟨ss.map (· + L), by rw [ωSequence.get_map, hss], N.toLTS_omegaExecution_add L h⟩⟩

end Cslib.PlaceTransitionNet
