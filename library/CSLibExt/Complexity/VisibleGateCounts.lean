/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# A simultaneous counting protocol for symmetric gates above conjunctions

Each input block is hidden from its own player and visible to every other player. A bottom gate
with fewer literals than players misses some block, so one player can evaluate that gate. The
referee needs counts, not parities: the symmetric top gate can distinguish any two totals.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 joint
draft, §13.5.1 and Figure 13.4, pp. 248–249, <https://theory.cs.princeton.edu/complexity/book.pdf>,
whose account is followed here; it credits the construction to A. Razborov and A. Wigderson, 1993
(not read; unverified). This is the simultaneous protocol for a given circuit, not a lower bound for
a circuit class. The model of conjunctions as lists of signed literals and the fixed-width message
bound, which covers every count from zero to the number of assigned gates, are formalised here.
-/

public section

namespace ComplexityTheory.VisibleCounts

open Finset

private abbrev Term (k m : ℕ) := List (Fin k × Fin m × Bool)

private def missing {k m : ℕ} (t : Term k m) : Finset (Fin k) :=
  univ \ (t.map Prod.fst).toFinset

private theorem missed {k m : ℕ} (t : Term k m) (h : t.length < k) : (missing t).Nonempty := by
  by_contra! he
  have hh : (univ : Finset (Fin k)) ⊆ (t.map Prod.fst).toFinset := by
    simpa only [missing, sdiff_eq_empty_iff_subset] using he
  have := card_le_card hh
  have hc := (t.map Prod.fst).toFinset_card_le
  simp at this hc; omega

/-- **Assign a conjunction to its first fully informed player.**
With $k$ numbered players and fewer than $k$ input literals, choose the least player whose block
does not occur. Each literal records a block, a coordinate and a required Boolean value. Blocks
and literals may repeat. An empty conjunction belongs to the first player when $k>0$.

Source: Arora and Barak, 8 January 2007 draft, §13.5.1, p. 248,
<https://theory.cs.princeton.edu/complexity/book.pdf>, which credits the construction to
A. Razborov and A. Wigderson, 1993 (not read; unverified). The source assigns each bottom AND
gate to the lowest-index player who sees all its inputs; the list model of signed literals is
formalised here. -/
def owner {k m : ℕ} (t : List (Fin k × Fin m × Bool)) (h : t.length < k) : Fin k :=
  (missing t).min' (missed t h)

private theorem omitted {k m : ℕ} (t : Term k m) (h : t.length < k) {l} (hl : l ∈ t) :
    l.1 ≠ owner t h := by
  intro he
  have hd := (mem_sdiff.mp ((missing t).min'_mem (missed t h))).2
  apply hd; change owner t h ∈ _; rw [← he]
  exact List.mem_toFinset.mpr (List.mem_map_of_mem hl)

private def fires {k m : ℕ} (t : Term k m) (x : Fin k → Fin m → Bool) :=
  t.all (fun l ↦ x l.1 l.2.1 == l.2.2)

private def fill {k m : ℕ} (j : Fin k) (view : {i : Fin k // i ≠ j} → Fin m → Bool)
    (i : Fin k) : Fin m → Bool := if h : i = j then fun _ ↦ false else view ⟨i, h⟩

private def share {k m N : ℕ} (gate : Fin N → Term k m) (small : ∀ a, (gate a).length < k)
    (j : Fin k) := univ.filter (fun a ↦ owner (gate a) (small a) = j)

/-- **Transmit an exact count using only the other input blocks.**
Player $j$ receives no data from block $j$. It sends the number of its assigned conjunctions
that fire, in a binary word of width $\lceil\log_2(m_j+1)\rceil$, where $m_j$ is the publicly
known number assigned to it. If it owns no gates, it sends a zero-width word. Distinct gate
indices still count separately when their literal lists coincide.

Source: Arora and Barak, 8 January 2007 draft, §13.5.1 and Figure 13.4, pp. 248–249,
<https://theory.cs.princeton.edu/complexity/book.pdf>, which credits the construction to A. Razborov
and A. Wigderson, 1993 (not read; unverified). The source broadcasts counts. The width here allows
all counts from zero through the local number of gates, inclusively; this fixed-width bound is
formalised here. -/
def message {k m N : ℕ} (gate : Fin N → List (Fin k × Fin m × Bool))
    (small : ∀ a, (gate a).length < k) (j : Fin k)
    (view : {i : Fin k // i ≠ j} → Fin m → Bool) :
    BitVec (Nat.clog 2 ((univ.filter (fun a ↦ owner (gate a) (small a) = j)).card + 1)) :=
  BitVec.ofNat _ (((share gate small j).filter (fun a ↦ fires (gate a) (fill j view))).card)

/-- **Simultaneous gate counts compute every symmetric top gate.**
Let $N$ conjunctions each read fewer than $k$ literals. For any Boolean function of the number
of true conjunctions, applying it to the sum of the decoded messages gives the circuit output.
The total number of bits is at most $k\lceil\log_2(N+1)\rceil$. Empty gates evaluate to true;
when $N=0$ the output is the top gate at zero and no bits are needed.

Source: Arora and Barak, 8 January 2007 draft, §13.5.1 and Figure 13.4, pp. 248–249,
<https://theory.cs.princeton.edu/complexity/book.pdf>, which credits the construction to A. Razborov
and A. Wigderson, 1993 (not read; unverified). This proves the depth-two count protocol for
conjunctions given as lists of signed literals, with an inclusive integer range in place of the
source's informal logarithmic cost. -/
theorem protocol {k m N : ℕ} (gate : Fin N → List (Fin k × Fin m × Bool))
    (small : ∀ a, (gate a).length < k) (x : Fin k → Fin m → Bool) (top : ℕ → Bool) :
    top (∑ j, (message gate small j (fun i ↦ x i.val)).toNat) =
      top ((univ.filter (fun a ↦ (gate a).all (fun l ↦ x l.1 l.2.1 == l.2.2))).card) ∧
    (∑ j, Nat.clog 2 ((univ.filter (fun a ↦ owner (gate a) (small a) = j)).card + 1)) ≤
      k * Nat.clog 2 (N + 1) := by
  let active := univ.filter (fun a ↦ fires (gate a) x)
  have decode (j : Fin k) : (message gate small j (fun i ↦ x i.val)).toNat =
      (active.filter (fun a ↦ owner (gate a) (small a) = j)).card := by
    let G := share gate small j
    let T := G.filter (fun a ↦ fires (gate a) (fill j (fun i ↦ x i.val)))
    have size : T.card < 2 ^ Nat.clog 2 (G.card + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_of_le (card_filter_le ..)) (Nat.le_pow_clog (by decide) _)
    change (BitVec.ofNat (Nat.clog 2 (G.card + 1)) T.card).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt size]
    congr 1; ext a
    by_cases ha : owner (gate a) (small a) = j
    · have he : fires (gate a) (fill j (fun i ↦ x i.val)) = fires (gate a) x := by
        apply Bool.eq_iff_iff.mpr
        simp only [fires, List.all_eq_true, beq_iff_eq]
        constructor <;> intro h l hl <;>
          have hn : l.1 ≠ j := ha ▸ omitted (gate a) (small a) hl <;>
          simpa only [fill, dite_eq_right hn] using h l hl
      simp [T, G, share, active, ha, he]
    · simp [T, G, share, active, ha]
  constructor
  · simp_rw [decode]; congr 1
    exact (card_eq_sum_card_fiberwise (s := active) (t := univ) (fun _ _ ↦ mem_univ _)).symm
  · calc
      _ ≤ ∑ _j : Fin k, Nat.clog 2 (N + 1) := by
        apply sum_le_sum; intro j _
        apply Nat.clog_mono_right; gcongr
        exact (card_filter_le ..).trans_eq (by simp)
      _ = _ := by simp

end ComplexityTheory.VisibleCounts
