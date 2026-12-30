/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.ComponentWalk
public import CSLibExt.Computability.Complexity.USTCON.Graph
import Mathlib.Tactic

/-! # A walk driven by uniform edge-list indices

For each valid listed edge, its port exchanges its endpoints and fixes every other vertex.
Unused ports are the identity. Each port is an involution, even with loops or duplicate edges.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON

open Finset SimpleGraph MathlibExt.Probability.EulerianHitting

/-- **One port in an edge list.** Port $j$ transposes the endpoints of the $j$-th listed edge
if both endpoints are below $n$. An out-of-range port or an invalid edge acts as the identity. -/
def edgePort (n : ℕ) (E : List (ℕ × ℕ)) (j : ℕ) : Equiv.Perm ℕ :=
  if hj : j < E.length then
    let e := E[j]
    if e.1 < n ∧ e.2 < n then Equiv.swap e.1 e.2 else Equiv.refl _
  else Equiv.refl _

private theorem edgePort_inv (n : ℕ) (E : List (ℕ × ℕ)) (j : ℕ) :
    Function.Involutive (edgePort n E j) := by
  intro u
  by_cases hj : j < E.length
  · by_cases he : E[j].1 < n ∧ E[j].2 < n <;> simp [edgePort, hj, he]
  · simp [edgePort, hj]

private theorem adj_iff_port {n u v : ℕ} {E : List (ℕ × ℕ)} (hne : u ≠ v) :
    (inputGraph n E).Adj u v ↔ ∃ j < E.length, edgePort n E j u = v := by
  constructor
  · rintro ⟨-, hu, hv, h | h⟩
    all_goals obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp h
    all_goals exact ⟨j, hj, by simp [edgePort, hj, he, hu, hv]⟩
  · rintro ⟨j, hj, he⟩
    have hm := List.getElem_mem hj
    simp only [edgePort, hj, dite_true] at he
    split at he
    · rename_i h
      rw [Equiv.swap_apply_def] at he
      split at he <;> (try split at he) <;> grind [inputGraph]
    · exact (hne he).elim

/-- **Binary port number.** A word of $k$ bits names an index below $2^k$ by its base-two
expansion, least significant bit first. -/
def binaryPort (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  (Equiv.piCongrRight fun _ => finTwoEquiv.symm).trans finFunctionFinEquiv

/-- **One walk step from random bits.** Interpret the bits as an edge-list port and apply its
transposition, leaving the current label unchanged when the port is unused. -/
def stepEdge (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) (v : ℕ) (r : Fin k → Bool) : ℕ :=
  edgePort n E (binaryPort k r) v

/-- **Support of the binary-port walk.** When the port range contains every listed edge,
the possible moves between distinct labels are exactly the adjacencies of the input graph. -/
theorem weakSupport_stepEdge {n k : ℕ} {E : List (ℕ × ℕ)} (hk : E.length ≤ 2 ^ k) :
    weakSupport (portMult (stepEdge n E k)) = inputGraph n E := by
  have fwd {u v : ℕ} (hne : u ≠ v) (h : 0 < portMult (stepEdge n E k) u v) :
      (inputGraph n E).Adj u v := by
    obtain ⟨r, hr⟩ := Finset.card_pos.mp h
    have hr' : edgePort n E (binaryPort k r) u = v := (Finset.mem_filter.mp hr).2
    have hj : (binaryPort k r).val < E.length := by
      by_contra hj
      exact hne (by simpa [edgePort, hj] using hr')
    exact (adj_iff_port hne).mpr ⟨_, hj, hr'⟩
  ext u v
  constructor
  · rintro ⟨hne, h | h⟩
    · exact fwd hne h
    · exact (fwd hne.symm h).symm
  · intro h
    obtain ⟨j, hj, he⟩ := (adj_iff_port h.ne).mp h
    let a : Fin (2 ^ k) := ⟨j, lt_of_lt_of_le hj hk⟩
    refine ⟨h.ne, Or.inl (Finset.card_pos.mpr ⟨(binaryPort k).symm a, ?_⟩)⟩
    apply Finset.mem_filter.mpr
    exact ⟨mem_univ _, by simpa only [stepEdge, Equiv.apply_symm_apply, a] using he⟩

private def labels (s : ℕ) (E : List (ℕ × ℕ)) : Finset ℕ :=
  insert s ((E.map Prod.fst ++ E.map Prod.snd).toFinset)

private theorem mem_labels {s v n : ℕ} {E : List (ℕ × ℕ)}
    (h : (inputGraph n E).Reachable s v) : v ∈ labels s E := by
  induction (reachable_iff_reflTransGen _ _).mp h with
  | refl => simp [labels]
  | @tail a b _ e _ =>
    rcases e.2.2.2 with he | he
    · exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_append_right _
        (List.mem_map.mpr ⟨(a, b), he, rfl⟩)))
    · exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_append_left _
        (List.mem_map.mpr ⟨(b, a), he, rfl⟩)))

/-- **Edge-list walk horizon.** For an input of length $N$, the walk takes at most
$3(2N+1)^2(2N+2)$ steps. This bound counts port choices, not Turing-machine transitions. -/
def walkHorizon (N : ℕ) : ℕ := 3 * ((2*N+1) * ((2*N+1) * (2*N+2)))

private theorem ports_le (N : ℕ) : 2 ^ N.size ≤ 2*N+2 := by
  cases h : N.size with
  | zero => simp
  | succ k => have hk := (Nat.lt_size (m := k) (n := N)).mp (by omega)
              rw [pow_succ]; omega

/-- **Visit count for the edge-list walk.** Suppose the list has at most $N$ edges and joins
the designated labels in the bounded graph. At least two thirds of sequences of binary port
choices visit the target within $3(2N+1)^2(2N+2)$ steps. -/
theorem count_edge_hits {s t n N : ℕ} {E : List (ℕ × ℕ)} (he : E.length ≤ N)
    (h : (inputGraph n E).Reachable s t) :
    2 * (2 ^ N.size) ^ walkHorizon N ≤
      3 * #{r : Fin (walkHorizon N) → Fin N.size → Bool |
        walkHits (stepEdge n E N.size) t s _ r} := by
  classical
  have hg := weakSupport_stepEdge (n := n) (he.trans (Nat.lt_size_self N).le)
  have hl : (labels s E).card ≤ 2*N+1 := by
    have h₁ := card_insert_le s ((E.map Prod.fst ++ E.map Prod.snd).toFinset)
    have h₂ := (E.map Prod.fst ++ E.map Prod.snd).toFinset_card_le
    simp only [List.length_append, List.length_map] at h₂
    unfold labels; omega
  have hsub : (labels s E).card - 1 ≤ 2*N+1 := by omega
  have hcard : Fintype.card (Fin N.size → Bool) = 2 ^ N.size := by simp
  rw [← hcard]
  apply count_hits_in_component _ (fun r => edgePort_inv n E _) _ _ (hg ▸ h) (labels s E)
  · intro u hu
    exact mem_labels (hg ▸ hu)
  · rw [hcard]
    unfold walkHorizon
    gcongr
    exact ports_le N

end Cslib.Complexity.USTCON
