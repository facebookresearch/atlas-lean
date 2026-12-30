/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Splice
public import MathlibExt.Combinatorics.UniversalCycles.Cover
public import Mathlib.Logic.Embedding.Basic

/-!
# Inserting a finite family of cycles

The induction transports whole ordered windows, so it preserves the tuple needed for each
later insertion. It works with different cycle lengths and does not require a predetermined
insertion site for any but the next cycle.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private abbrev Word (α : Type*) := ℕ × (ℕ → α)

private def transports {α : Type*} (k : ℕ) (a b : Word α) : Prop :=
  ∀ i < a.1, ∃ s < b.1, ∀ j < k, b.2 ((s + j) % b.1) = a.2 ((i + j) % a.1)

private theorem transports_trans {α : Type*} {a b c : Word α} {k : ℕ}
    (hab : transports k a b) (hbc : transports k b c) : transports k a c := by
  intro i hi
  obtain ⟨s, hs, ha⟩ := hab i hi
  obtain ⟨t, ht, hb⟩ := hbc s hs
  exact ⟨t, ht, fun j hj ↦ (hb j hj).trans (ha j hj)⟩

private def spans {α : Type*} (k : ℕ) (a : Word α) : Prop :=
  ∀ t : Fin (k - 1) ↪ α, ∃ r < a.1, ∀ j, a.2 ((r + j.val) % a.1) = t j

private theorem spans_transports {α : Type*} {k : ℕ} {a b : Word α} (hs : spans k a)
    (h : transports k a b) : spans k b := by
  intro t
  obtain ⟨r, hr, ht⟩ := hs t
  obtain ⟨s, hs, he⟩ := h r hr
  exact ⟨s, hs, fun j ↦ (he j.val (by have hj := j.isLt; omega)).trans (ht j)⟩

private def startsDistinct {α : Type*} (k : ℕ) (a : Word α) : Prop :=
  k - 1 ≤ a.1 ∧ Function.Injective fun j : Fin (k - 1) ↦ a.2 j.val

private theorem join {α : Type*} {k : ℕ} {a b : Word α} (ha : k - 1 ≤ a.1)
    (hs : spans k a) (hb : startsDistinct k b) : ∃ z : ℕ → α,
    transports k a (a.1 + b.1, z) ∧ transports k b (a.1 + b.1, z) := by
  obtain ⟨r, hr, hmatch⟩ := hs ⟨_, hb.2⟩
  obtain ⟨z, h₁, h₂⟩ := splice_windows a.2 b.2 a.1 b.1 k r ha hb.1
    (fun j hj ↦ hmatch ⟨j, hj⟩)
  refine ⟨z, ?_, ?_⟩
  · intro i hi
    by_cases h : r ≤ i
    · refine ⟨i - r, by dsimp; omega, fun j hj ↦ ?_⟩
      simpa only [Nat.add_sub_of_le h] using h₁ (i - r) (by omega) j hj
    · let s := a.1 + i - r
      have hlt : s < a.1 := by dsimp [s]; omega
      refine ⟨s, by dsimp; omega, fun j hj ↦ ?_⟩
      have heq : r + s + j = i + j + a.1 := by dsimp [s]; omega
      simpa only [heq, Nat.add_mod_right] using h₁ s hlt j hj
  · intro i hi
    exact ⟨a.1 + i, by dsimp; omega, h₂ i hi⟩

private theorem assemble {α : Type*} {k : ℕ} (cs : List (Word α)) (a : Word α)
    (ha : k - 1 ≤ a.1) (hs : spans k a) (hc : ∀ b ∈ cs, startsDistinct k b) :
    ∃ z : ℕ → α, ∀ b ∈ a :: cs, transports k b (a.1 + (cs.map Prod.fst).sum, z) := by
  induction cs generalizing a with
  | nil =>
    refine ⟨a.2, ?_⟩
    intro b hb
    have hba : b = a := by simpa using hb
    subst b
    intro i hi
    exact ⟨i, by simpa using hi, fun _ _ ↦ by simp⟩
  | cons c cs ih =>
    obtain ⟨v, h₁, h₂⟩ := join ha hs (hc c List.mem_cons_self)
    let a' : Word α := (a.1 + c.1, v)
    have hle : k - 1 ≤ a'.1 := Nat.le_trans ha (Nat.le_add_right _ _)
    obtain ⟨z, hz⟩ := ih a' hle (spans_transports hs h₁) (fun b hb ↦ hc b (.tail _ hb))
    refine ⟨z, ?_⟩
    have hh := hz a' List.mem_cons_self
    intro b hb
    have he : transports k b (a'.1 + (cs.map Prod.fst).sum, z) := by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact transports_trans h₁ hh
      rcases List.mem_cons.mp hb with rfl | hb
      · exact transports_trans h₂ hh
      · exact hz b (.tail _ hb)
    simpa [a', Nat.add_assoc] using he

/- **Splicing a family of arbitrary lengths.** Let $k$ be a natural number. A cyclic word
$u$ of length $p\ge k-1$ contains every ordered tuple of $k-1$ distinct letters. Let $C$ be
a finite list of cyclic words; each has length at least $k-1$ and begins with $k-1$ distinct
letters. Then there is a cyclic word of length $p$ plus the sum of the lengths in $C$ in which
every ordered $k$-window of $u$ and of every word in $C$ occurs. Here $k-1$ is truncated at
$0$. No restriction on the relative lengths or edge sets of these words is needed.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(splicing a cycle decomposition into a spanning walk)][glockJoosKuhnOsthus2020]. -/
private theorem exists_splice_family {α : Type*} (k p : ℕ) (u : ℕ → α)
    (cs : List (ℕ × (ℕ → α))) (hp : k - 1 ≤ p)
    (hs : ∀ t : Fin (k - 1) ↪ α, ∃ r < p, ∀ j, u ((r + j.val) % p) = t j)
    (hc : ∀ b ∈ cs, k - 1 ≤ b.1 ∧ Function.Injective fun j : Fin (k - 1) ↦ b.2 j.val) :
    let L := p + (cs.map Prod.fst).sum
    ∃ z : ℕ → α, ∀ b ∈ (p, u) :: cs, ∀ i < b.1, ∃ s < L,
      ∀ j < k, z ((s + j) % L) = b.2 ((i + j) % b.1) :=
  assemble cs (p, u) hp hs hc

/-- **Universal cycle from a spanning word and a cover.** Let $u$ be a cyclic word of length
$p\ge k-1$ on $n$ letters containing every ordered tuple of $k-1$ distinct letters. Suppose
$C$ is a finite list of cyclic words on the same alphabet, each of length at least $k-1$
and beginning with $k-1$ distinct letters. If their total length together with $p$ equals
$\binom nk$ and every $k$-subset occurs as a window of $u$ or of a word in $C$, then there
is a universal cycle for the $k$-subsets. Subtraction is truncated at $0$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: assembly from a spanning
walk and a cycle decomposition)][glockJoosKuhnOsthus2020]. -/
public theorem exists_cycle_of_spanning_cover (n k p : ℕ) (u : ℕ → Fin n)
    (cs : List (ℕ × (ℕ → Fin n))) (hp : k - 1 ≤ p)
    (hs : ∀ t : Fin (k - 1) ↪ Fin n, ∃ r < p, ∀ j, u ((r + j.val) % p) = t j)
    (hc : ∀ b ∈ cs, k - 1 ≤ b.1 ∧ Function.Injective fun j : Fin (k - 1) ↦ b.2 j.val)
    (hlen : p + (cs.map Prod.fst).sum = n.choose k)
    (hcov : ∀ S : Finset (Fin n), S.card = k → ∃ b ∈ (p, u) :: cs, ∃ i < b.1,
      (Finset.univ.image fun j : Fin k ↦ b.2 ((i + j.val) % b.1)) = S) :
    ∃ c : Fin (n.choose k) → Fin n, ∀ hpos : 0 < n.choose k,
      let W := fun i : Fin (n.choose k) ↦ Finset.univ.image fun j : Fin k ↦
        c ⟨(i.val + j.val) % n.choose k, Nat.mod_lt _ hpos⟩
      (∀ i, (W i).card = k) ∧ ∀ S : Finset (Fin n), S.card = k → ∃! i, W i = S := by
  obtain ⟨z, hz⟩ := exists_splice_family k p u cs hp hs hc
  rw [hlen] at hz
  refine ⟨fun i ↦ z i.val, fun hpos ↦ exact_enumeration_of_cover _ ?_⟩
  intro S hS
  obtain ⟨b, hb, i, hi, h⟩ := hcov S hS
  obtain ⟨s, hs, he⟩ := hz b hb i hi
  refine ⟨⟨s, hs⟩, Eq.trans ?_ h⟩
  exact Finset.image_congr fun j _ ↦ he j.val j.isLt

end MathlibExt.Combinatorics.UniversalCycles
