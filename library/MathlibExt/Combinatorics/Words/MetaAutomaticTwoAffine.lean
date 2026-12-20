/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.CobhamUniformMorphism
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwoDFAO
import Mathlib.Data.List.GetD

/-!
# Affine transitions for the second meta-automatic sequence

The pair consisting of the sequence value and its nested term satisfies four affine
recurrences over the two-element field. The sequence is $4$-automatic and admits a
four-state automaton reading the most significant digit first.
-/

namespace MetaMathlibExt

private def entry (q d : ℕ) : ℕ :=
  ([[0, 1, 3, 2], [2, 3, 1, 0], [3, 2, 0, 1], [1, 0, 2, 3]].getD q []).getD d 0

private def transition (q d : Fin 4) : Fin 4 :=
  ⟨entry q d, (by decide : ∀ i j : Fin 4, entry i j < 4) q d⟩

private def output (q : Fin 4) : Bool := decide (q.val % 2 = 1)

-- Transport the existing natural-number DFAO to `Fin 4` on the digits it actually reads.
private theorem transition_digits (n : ℕ) :
    metaAutomaticTwo n = output ((Nat.digits 4 n).reverse.foldl
      (fun q d => transition q (Fin.ofNat 4 d)) 0) := by
  let ds := (Nat.digits 4 n).reverse
  have h : ds.foldl entry 0 = (ds.foldl (fun q d => transition q (Fin.ofNat 4 d)) 0).val := by
    rw [← List.foldl_attach, ← List.foldl_attach (l := ds)]
    apply List.foldl_hom Fin.val (init := (0 : Fin 4))
    intro q d
    have hd : d.val < 4 := Nat.digits_lt_base (by decide) (List.mem_reverse.mp d.property)
    change entry q d.val = entry q (Fin.ofNat 4 d.val).val
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt hd]
  rw [metaAutomaticTwo_dfao]
  change decide (ds.foldl entry 0 % 2 = 1) = _
  rw [h]
  rfl

/-- **Pair recurrence and $4$-automaticity of $\mathcal{M}_2$.** Read the meta-automatic
sequence $\mathcal{M}_2$ as taking values in $\{0, 1\}$, write $\oplus$ for addition modulo $2$,
and let $s(n) = (\mathcal{M}_2(n), \mathcal{M}_2(2n + \mathcal{M}_2(n)))$. For every $n \ge 0$,
writing $s(n) = (x, y)$, we have $s(4n) = (y, x \oplus y)$, $s(4n+1) = (y \oplus 1, x \oplus y)$,
$s(4n+2) = (y \oplus 1, x \oplus y \oplus 1)$ and $s(4n+3) = (y, x \oplus y \oplus 1)$.
Moreover, $\mathcal{M}_2$ is $4$-automatic: a finite automaton with output computes it on every
base-$4$ representation read least significant digit first, including those padded with high
zeros. There is also a four-state automaton: there are maps
$\delta : \{0, 1, 2, 3\} \times \{0, 1, 2, 3\} \to \{0, 1, 2, 3\}$ and
$\tau : \{0, 1, 2, 3\} \to \{0, 1\}$ such that for every $n$, $\mathcal{M}_2(n) = \tau(q)$, where
$q$ is the state reached from the state $0$ by reading the base-$4$ digits of $n$ with $\delta$,
most significant digit first (for $n = 0$ no digit is read, so $q = 0$).

Source: [John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences* (Journal of Integer
Sequences 29 (2026), Article 26.4.1, Theorem 20)][campbell2026metaautomatic]
(`jis-2026-26.4.1-thm-20`) (not read; unverified). -/
public theorem metaAutomaticTwo_affine (s : ℕ → Bool × Bool)
    (hs : ∀ m, s m = (metaAutomaticTwo m,
      metaAutomaticTwo (2 * m + (metaAutomaticTwo m).toNat))) :
    (∀ n, s (4 * n) = ((s n).2, xor (s n).1 (s n).2) ∧
      s (4 * n + 1) = (!(s n).2, xor (s n).1 (s n).2) ∧
      s (4 * n + 2) = (!(s n).2, !xor (s n).1 (s n).2) ∧
      s (4 * n + 3) = ((s n).2, !xor (s n).1 (s n).2)) ∧
    IsKAutomaticSequence 4 metaAutomaticTwo ∧
    ∃ δ : Fin 4 → Fin 4 → Fin 4, ∃ τ : Fin 4 → Bool, ∀ n,
      metaAutomaticTwo n =
        τ ((Nat.digits 4 n).reverse.foldl (fun q d => δ q (Fin.ofNat 4 d)) 0) := by
  obtain ⟨w, hw₀, hw, hout⟩ := metaAutomaticTwo_morphism_coding
  have hlt (n : ℕ) : w n < 4 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hw₀]
      have hd := Nat.mod_lt n (by decide : 0 < 4)
      rw [← Nat.div_add_mod n 4, hw _ _ hd]
      exact (transition ⟨w (n / 4), ih _ (Nat.div_lt_self hn (by decide))⟩ ⟨n % 4, hd⟩).isLt
  let u (n : ℕ) : Fin 4 := ⟨w n, hlt n⟩
  have hu₀ : u 0 = 0 := Fin.ext hw₀
  have hu (n d : ℕ) (hd : d < 4) : u (4 * n + d) = transition (u n) ⟨d, hd⟩ :=
    Fin.ext (hw n d hd)
  have houtput (n : ℕ) : metaAutomaticTwo n = output (u n) := hout n
  refine ⟨?_, ?_, transition, output, transition_digits⟩
  · have hu_zero (m : ℕ) : u (4 * m) = transition (u m) 0 := hu m 0 (by decide)
    have hpair (m : ℕ) : s m = (output (u m), output (transition (u m) 0)) := by
      have h : metaAutomaticTwo (4 * m) =
          metaAutomaticTwo (2 * m + (metaAutomaticTwo m).toNat) := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [metaAutomaticTwo]
        exact (metaAutomaticTwo_rec m).1 hm
      rw [hs m, ← h, houtput, houtput, hu_zero]
    intro n
    simp only [hpair]
    rw [hu_zero n, hu n 1 (by decide), hu n 2 (by decide), hu n 3 (by decide)]
    generalize u n = q
    revert q
    decide
  · apply (cobham_automatic_iff_uniform_morphic metaAutomaticTwo (by decide : 2 ≤ 4)).2
    refine ⟨by decide, 4, by decide, fun q => List.ofFn (transition q), fun _ => List.length_ofFn,
      0, [1, 3, 2], by decide, by decide, u, hu₀, ?_, output, houtput⟩
    intro n d hd
    have hd' : d < (List.ofFn (transition (u n))).length := by simpa using hd
    rw [List.getD_eq_getElem _ _ hd', List.getElem_ofFn]
    exact (hu n d hd).symm

end MetaMathlibExt
