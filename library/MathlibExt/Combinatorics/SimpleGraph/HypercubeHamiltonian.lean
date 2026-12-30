/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.HypercubeExtremal
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Chain

/-!
# Hamilton cycles of binary hypercubes

Prefix the previous ordering by `false`, then traverse it backwards with prefix `true`.
The join and the closing edge change just the new coordinate.
-/

@[expose] public section

namespace SimpleGraph

private abbrev prefixBit {n : ℕ} (b : Bool) (w : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cons b w

/-- The reflected ordering of all binary words of length `n`. At length zero it consists of the
empty word. At length `n + 1`, prefix `false` to each word of the previous list, then prefix
`true` to each word in its reverse.

Sources: F. Gray, *Pulse Code Communication*, US 2632058 (1953), reflected binary code. -/
def reflectedGrayWords : (n : ℕ) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (reflectedGrayWords n).map (Fin.cons (α := fun _ => Bool) false) ++
      (reflectedGrayWords n).reverse.map (Fin.cons (α := fun _ => Bool) true)

private lemma prefix_adj {n : ℕ} {x y : Fin n → Bool} (b : Bool)
    (h : (hypercubeGraph n).Adj x y) :
    (hypercubeGraph (n + 1)).Adj (prefixBit b x) (prefixBit b y) := by
  obtain ⟨i, hi, hu⟩ := (hypercubeGraph_adj _ _ _).mp h
  apply (hypercubeGraph_adj _ _ _).mpr
  refine ⟨i.succ, by simpa [prefixBit] using hi, ?_⟩
  intro j
  cases j using Fin.cases with
  | zero => simp [prefixBit]
  | succ j => simpa [prefixBit] using hu j

private lemma prefix_cross {n : ℕ} (x : Fin n → Bool) :
    (hypercubeGraph (n + 1)).Adj (prefixBit false x) (prefixBit true x) := by
  apply (hypercubeGraph_adj _ _ _).mpr
  refine ⟨0, by simp [prefixBit], ?_⟩
  intro j
  cases j using Fin.cases <;> simp [prefixBit]

private lemma gray_length (n : ℕ) : (reflectedGrayWords n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [reflectedGrayWords, ih, pow_succ, Nat.mul_two]

private lemma gray_ne_nil (n : ℕ) : reflectedGrayWords n ≠ [] := by
  intro he
  have h := gray_length n
  rw [he] at h
  exact (Nat.ne_of_gt (Nat.two_pow_pos n)) h.symm

private lemma gray_nodup (n : ℕ) : (reflectedGrayWords n).Nodup := by
  induction n with
  | zero => simp [reflectedGrayWords]
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨List.Nodup.map (Fin.cons_right_injective _) ih,
      List.Nodup.map (Fin.cons_right_injective _) (List.nodup_reverse.mpr ih), ?_⟩
    intro a ha b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    simp

private lemma mem_gray (n : ℕ) (w : Fin n → Bool) : w ∈ reflectedGrayWords n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (Subsingleton.elim _ _)
  | succ n ih =>
    have he : prefixBit (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
    cases hb : w 0 with
    | false =>
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ih (Fin.tail w), hb ▸ he⟩)
    | true =>
      exact List.mem_append_right _ (List.mem_map.mpr
        ⟨_, List.mem_reverse.mpr (ih (Fin.tail w)), hb ▸ he⟩)

private lemma gray_chain (n : ℕ) : (reflectedGrayWords n).IsChain (hypercubeGraph n).Adj := by
  induction n with
  | zero => exact .singleton _
  | succ n ih =>
    have hr := List.isChain_reverse.mpr (ih.imp fun _ _ h => h.symm)
    apply (List.isChain_map_of_isChain _ (fun _ _ h => prefix_adj false h) ih).append
      (List.isChain_map_of_isChain _ (fun _ _ h => prefix_adj true h) hr)
    simp only [List.getLast?_map, List.head?_map, List.head?_reverse,
      List.getLast?_eq_some_getLast (gray_ne_nil n), Option.map_some, Option.mem_some_iff]
    rintro _ rfl _ rfl
    exact prefix_cross _

private lemma gray_closes (n : ℕ) :
    (hypercubeGraph (n + 1)).Adj ((reflectedGrayWords (n + 1)).head (gray_ne_nil _))
      ((reflectedGrayWords (n + 1)).getLast (gray_ne_nil _)) := by
  simpa [reflectedGrayWords, gray_ne_nil] using
    prefix_cross ((reflectedGrayWords n).head (gray_ne_nil n))

/-- In dimension `n ≥ 2` the binary hypercube has a Hamilton cycle: its vertices can be visited
exactly once in cyclic order by changing one bit at each step, including the closing step.

Sources: J. Döcker, S. Linz and C. Semple, *Hypercubes and Hamilton cycles of display sets of
rooted phylogenetic networks*, arXiv:2211.06549, §2 (cyclic Gray codes and Theorem 2.2). -/
theorem hypercubeGraph_isHamiltonian {n : ℕ} (hn : 2 ≤ n) : (hypercubeGraph n).IsHamiltonian := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let p := Walk.ofSupport _ (gray_ne_nil (k + 1)) (gray_chain (k + 1))
  have hp : p.IsHamiltonian := by
    rw [Walk.isHamiltonian_iff_isPath_and_forall_mem_support]
    simpa [p, Walk.isPath_def, Walk.support_ofSupport] using
      And.intro (gray_nodup (k + 1)) (mem_gray (k + 1))
  apply hp.isHamiltonian_of_adj (gray_closes k)
  have hl : 4 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  simp only [p, Walk.length_ofSupport, gray_length]
  omega

/-- The binary hypercube on all `n`-bit words is connected for every `n`, including `n = 0`.
A walk through the reflected Gray ordering visits all vertices.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §2 (Gray codes and hypercubes). -/
theorem hypercubeGraph_connected (n : ℕ) : (hypercubeGraph n).Connected := by
  let p := Walk.ofSupport _ (gray_ne_nil n) (gray_chain n)
  have hall (x : Fin n → Bool) : x ∈ p.support := by
    simpa only [p, Walk.support_ofSupport] using mem_gray n x
  exact ⟨fun x y => p.reachable_of_mem_support (hall x) (hall y)⟩

end SimpleGraph
