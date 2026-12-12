/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Games.Parity
public import Cslib.Computability.Automata.NA.Basic
import Mathlib.Order.Filter.Finite

/-!
# Separating automata for parity games

A parity graph labels directed edges by priorities in $\{1, \ldots, d\}$, represented by
`Fin d` with a one-based interpretation. It satisfies even max-parity from a vertex if all
infinite paths from that vertex satisfy the winning condition of the even player. In a finite
graph this is equivalent to requiring an even largest priority on every reachable nonempty
closed walk. There is no requirement that every vertex have a successor.

An $(n,d)$-separating automaton accepts every priority word read in an $n$-vertex graph from
a start satisfying parity, and accepts only words satisfying even max-parity. The definition
applies to any infinite-word acceptor. A safety automaton is one such acceptor: some infinite
run must avoid the rejecting states, including at time zero.

## References

* J. Fearnley and N. Fijalkow, *Parity games*, in *Games on Graphs: From Logic and Automata to
  Algorithms*, Cambridge University Press, 2026, §2.4 and Definition 2.1
  (<https://arxiv.org/abs/2305.10546v2>).
* W. Czerwiński et al., *Universal trees grow inside separating automata: quasi-polynomial
  lower bounds for parity games*, SODA 2019, §§3.2–3.3 (<https://arxiv.org/abs/1807.10546v2>).
-/

@[expose] public section

namespace Cslib.Automata

open Filter ωSequence

/-- A directed graph with edge priorities in `Fin d`, interpreted as priorities `1` through `d`.
The vertices are assumed finite in the cycle characterization and the separator definition. -/
abbrev ParityGraph (Vertex : Type*) (d : ℕ) := LTS Vertex (Fin d)

namespace ParityGraph

variable {Vertex : Type*} {d : ℕ}

/-- Interpret a priority letter as its one-based natural-number priority. -/
def priority (a : Fin d) : ℕ := a.val + 1

/-- The infinite words read along paths starting at `v`. -/
def pathLanguage (G : ParityGraph Vertex d) (v : Vertex) : ωLanguage (Fin d) :=
  {w | ∃ ss : ωSequence Vertex, ss 0 = v ∧ G.OmegaExecution ss w}

/-- Even wins the priority word: the largest priority appearing infinitely often is even. -/
def IsEvenWord (w : ωSequence (Fin d)) : Prop := Games.Player.even.Wins (w.map priority)

/-- Every infinite path from `v` satisfies even max-parity. This holds vacuously if there is no
infinite path from `v`. -/
def SatisfiesParityFrom (G : ParityGraph Vertex d) (v : Vertex) : Prop :=
  ∀ w ∈ G.pathLanguage v, IsEvenWord w

/-- Every nonempty closed walk reachable from `v` has even maximum priority. The finite prefix
witnesses reachability and is not counted when taking the maximum. -/
def AllReachableClosedWalksEven (G : ParityGraph Vertex d) (v : Vertex) : Prop :=
  ∀ u (stem block : List (Fin d)), G.MTr v stem u → G.MTr u block u →
    ∀ p ∈ block, (∀ q ∈ block, q ≤ p) → Even (priority p)

private theorem priority_le {a b : Fin d} (h : a ≤ b) : priority a ≤ priority b :=
  Nat.succ_le_succ h

private def repeatBlock {A : Type*} (block : List A) (h : 0 < block.length) : ωSequence A :=
  ⟨fun i => block[i % block.length]'(Nat.mod_lt i h)⟩

private theorem repeatBlock_execution (G : ParityGraph Vertex d) {u : Vertex}
    {block : List (Fin d)} (hpos : 0 < block.length) (h : G.MTr u block u) :
    ∃ ss : ωSequence Vertex, ss 0 = u ∧ G.OmegaExecution ss (repeatBlock block hpos) := by
  obtain ⟨vs, hex⟩ := LTS.Execution.of_mTr h
  have hlen := hex.length
  let ss : ωSequence Vertex := ⟨fun i => vs[i % block.length]'(by have := Nat.mod_lt i hpos; omega)⟩
  refine ⟨ss, ?_, ?_⟩
  · simpa only [ss, get_fun, Nat.zero_mod] using hex.start
  · intro i
    have hi := Nat.mod_lt i hpos
    have hmod : (i + 1) % block.length = (i % block.length + 1) % block.length := by
      simp only [Nat.add_mod i 1 block.length, Nat.add_mod (i % block.length) 1 block.length,
        Nat.mod_mod]
    have ht := hex.trans (i % block.length) hi
    by_cases hnext : i % block.length + 1 < block.length
    · have heq : (i + 1) % block.length = i % block.length + 1 :=
        hmod.trans (Nat.mod_eq_of_lt hnext)
      simpa only [ss, repeatBlock, get_fun, heq] using ht
    · have heq : i % block.length + 1 = block.length := by omega
      have hzero : (i + 1) % block.length = 0 := by rw [hmod, heq, Nat.mod_self]
      have hlast : vs[i % block.length + 1]'(by omega) = u :=
        (congrArg vs.get (Fin.ext heq)).trans hex.last'
      simpa only [ss, repeatBlock, get_fun, hzero, hex.start, hlast] using ht

private theorem repeatBlock_maxInfOcc {block : List (Fin d)} (hpos : 0 < block.length)
    {p : Fin d} (hp : p ∈ block) (hmax : ∀ q ∈ block, q ≤ p) :
    IsMaxInfOcc ((repeatBlock block hpos).map priority) (priority p) := by
  constructor
  · obtain ⟨i, hi, ha⟩ := List.getElem_of_mem hp
    rw [frequently_atTop]
    intro n
    have hn : n ≤ block.length * n := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right n (show 1 ≤ block.length by omega)
    have hmod : (block.length * n + i) % block.length = i := by
      simp [Nat.add_comm, Nat.mod_eq_of_lt hi]
    refine ⟨block.length * n + i, by omega, ?_⟩
    simp only [get_map, repeatBlock, get_fun, hmod, ha]
  · intro m hm
    obtain ⟨i, hi⟩ := hm.exists
    rw [← hi, get_map]
    exact priority_le (hmax _ (List.getElem_mem _))

/-- In a finite parity graph, all infinite paths from `v` win for even if and only if every
reachable nonempty closed walk has even largest priority. -/
theorem satisfiesParityFrom_iff_allReachableClosedWalksEven [Finite Vertex]
    (G : ParityGraph Vertex d) (v : Vertex) :
    G.SatisfiesParityFrom v ↔ G.AllReachableClosedWalksEven v := by
  constructor
  · intro hv u stem block hs hb p hp hmax
    have hpos : 0 < block.length := List.length_pos_iff.mpr (by rintro rfl; simp at hp)
    obtain ⟨ss, hstart, hrun⟩ := repeatBlock_execution G hpos hb
    obtain ⟨ss', hrun', hstart', _, _⟩ := hrun.append hs hstart
    have hh : ParityEven ((stem ++ω repeatBlock block hpos).map priority) :=
      hv _ ⟨ss', hstart', hrun'⟩
    have hh' := (parityEven_drop_iff stem.length).2 hh
    rw [drop_map, drop_append_ωSequence] at hh'
    obtain ⟨m, hm, hocc⟩ := hh'
    exact hocc.unique (repeatBlock_maxInfOcc hpos hp hmax) ▸ hm
  · intro hcycles w hw
    obtain ⟨ss, hv, hrun⟩ := hw
    have hbound (i : ℕ) : w.map priority i ≤ d := Nat.succ_le_of_lt (w i).isLt
    obtain ⟨m, _, hm⟩ := exists_isMaxInfOcc hbound
    change ParityEven (w.map priority)
    refine ⟨m, ?_, hm⟩
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hm.eventually_le hbound)
    have hf : ∃ᶠ i in atTop, ∃ u : Vertex, ss i = u ∧ w.map priority i = m :=
      hm.1.mono fun i h => ⟨ss i, rfl, h⟩
    obtain ⟨u, hu⟩ := frequently_exists.1 hf
    obtain ⟨i, hki, hi, hmi⟩ := frequently_atTop.1 hu k
    obtain ⟨j, hij, hj, _⟩ := frequently_atTop.1 hu (i + 1)
    have hlt : i < j := by omega
    have hstem : G.MTr v (w.extract 0 i) u := by
      simpa only [hv, hi] using hrun.extract_mTr (n := 0) (m := i) (Nat.zero_le i)
    have hblock : G.MTr u (w.extract i j) u := by
      simpa only [hi, hj] using hrun.extract_mTr (n := i) (m := j) hlt.le
    have hmem : w i ∈ w.extract i j := by
      have h0 : 0 < j - i := by omega
      have hmem0 : (w.extract i j)[0]'(by simpa using h0) ∈ w.extract i j := List.getElem_mem _
      simpa only [get_extract h0, Nat.add_zero] using hmem0
    rw [get_map] at hmi
    rw [← hmi]
    apply hcycles u _ _ hstem hblock (w i) hmem
    intro q hq
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hq
    have hl' : l < j - i := by simpa using hl
    have hle := hk (i + l) (by omega)
    rw [get_map] at hle
    rw [get_extract hl']
    exact Nat.le_of_succ_le_succ (hle.trans_eq hmi.symm)

end ParityGraph

/-- An infinite-word acceptor is $(n,d)$-separating when it accepts every priority word from
any start satisfying parity in an $n$-vertex parity graph, and every word it accepts satisfies
even max-parity. `Fin n` names the vertices; no graph is assumed serial. -/
def IsParitySeparator {A : Type*} {d : ℕ} [ωAcceptor A (Fin d)] (a : A) (n : ℕ) : Prop :=
  (∀ (G : ParityGraph (Fin n) d) v, G.SatisfiesParityFrom v →
    G.pathLanguage v ⊆ ωAcceptor.language a) ∧
  ∀ w ∈ ωAcceptor.language a, ParityGraph.IsEvenWord w

/-- A finite nondeterministic safety automaton, with a set of states to avoid. -/
structure NA.Safety (State Symbol : Type*) [Finite State] extends NA State Symbol where
  /-- The rejecting states, which an accepting run must never visit. -/
  reject : Set State

namespace NA.Safety

variable {State Symbol : Type*} [Finite State]

/-- A safety automaton accepts if some infinite run visits no rejecting state, including its
initial state. -/
instance : ωAcceptor (Safety State Symbol) Symbol where
  Accepts a w := ∃ ss, a.toNA.Run w ss ∧ ∀ i, ss i ∉ a.reject

/-- Acceptance is existence of an infinite run that avoids the rejecting set at all positions. -/
theorem accepts_iff (a : Safety State Symbol) (w : ωSequence Symbol) :
    ωAcceptor.Accepts a w ↔ ∃ ss, a.toNA.Run w ss ∧ ∀ i, ss i ∉ a.reject := Iff.rfl

end NA.Safety
end Cslib.Automata
