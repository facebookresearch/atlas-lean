/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SpragueGrundy

/-!
# Positions of a given Sprague–Grundy value

For an impartial game `G`, the mex rule `spragueGrundyValue_eq_mex_options` says that if `G` is
equivalent to the Nim heap `*n`, then no option of `G` is equivalent to `*n`, and for each `m < n`
some option of `G` is equivalent to `*m`. From the Sprague–Grundy theorem `sprague_grundy` and the
mex rule follow the uniqueness of the Nim heap equivalent to a game, and a characterization of the
positions of a given value by induction along moves.

## Main results

* `MetaMathlibExt.equiv_nimHeap_iff_eq_of_equiv_nimHeap`: if `G` is equivalent to `*m`, then `G`
  is equivalent to `*n` if and only if `n = m`.
* `MetaMathlibExt.equiv_nimHeap_iff_mem_of_forall_mem_iff`: let `S` be a set of positions closed
  under moves and `B` a set of positions such that a position `p ∈ S` lies in `B` exactly when `G`
  started at `p` is equivalent to no `*m` with `m < k` and no move from `p` leads into `B`. Then for
  every `p ∈ S`, `G` started at `p` is equivalent to `*k` if and only if `p ∈ B`.

## References

* Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*, INTEGERS 26 (2026),
  Article G4, Section 1.5 (Theorem 3, Corollary 4 and the remarks after it).
  <https://math.colgate.edu/~integers/aag4/aag4.pdf>
-/

namespace MetaMathlibExt

open SpragueGrundy

/-- **Uniqueness of the Sprague–Grundy value.** Let $G$ be an impartial game that is equivalent to
the Nim heap $*m$. Then for every natural number $n$, $G$ is equivalent to the Nim heap $*n$ if and
only if $n = m$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Section 1.5, p. 4, which notes that two games are equivalent if
and only if they have the same Sprague–Grundy value, the size of the Nim heap of Theorem 3. -/
public theorem equiv_nimHeap_iff_eq_of_equiv_nimHeap {G : ImpartialGame} {m : ℕ}
    (hG : Equiv G (nimHeap m)) (n : ℕ) : Equiv G (nimHeap n) ↔ n = m := by
  -- Two different values would contradict the mex rule.
  refine ⟨fun hn => ?_, fun h => h ▸ hG⟩
  obtain ⟨hmAvoid, hmReach⟩ := spragueGrundyValue_eq_mex_options G m hG
  obtain ⟨hnAvoid, hnReach⟩ := spragueGrundyValue_eq_mex_options G n hn
  rcases lt_trichotomy n m with h | h | h
  · obtain ⟨q, hq, hqn⟩ := hmReach n h
    exact (hnAvoid q hq hqn).elim
  · exact h
  · obtain ⟨q, hq, hqm⟩ := hnReach m h
    exact (hmAvoid q hq hqm).elim

-- The value of `G` is `k` exactly when it is none of the values below `k` and no option has
-- value `k`: a larger value would give an option of value `k` by the mex rule.
private theorem equiv_nimHeap_iff_forall_lt_not_equiv (G : ImpartialGame) (k : ℕ) :
    Equiv G (nimHeap k) ↔
      (∀ m < k, ¬ Equiv G (nimHeap m)) ∧
        ∀ q ∈ G.moves G.start, ¬ Equiv { G with start := q } (nimHeap k) := by
  constructor
  · intro hk
    refine ⟨fun m hm hGm => ?_, (spragueGrundyValue_eq_mex_options G k hk).1⟩
    exact (Nat.ne_of_lt hm) ((equiv_nimHeap_iff_eq_of_equiv_nimHeap hk m).mp hGm)
  · rintro ⟨hbelow, havoid⟩
    obtain ⟨v, hv⟩ := sprague_grundy G
    rcases lt_trichotomy v k with h | h | h
    · exact (hbelow v h hv).elim
    · exact h ▸ hv
    · obtain ⟨q, hq, hqk⟩ := (spragueGrundyValue_eq_mex_options G v hv).2 k h
      exact (havoid q hq hqk).elim

/-- **Positions of a given Sprague–Grundy value.** Let $G$ be an impartial game, $k$ a natural
number, $S$ a set of positions of $G$ such that every move from a position in $S$ leads to a
position in $S$, and $B$ a set of positions of $G$. Suppose that every position $p \in S$ lies in
$B$ if and only if $G$ started at $p$ is equivalent to no Nim heap $*m$ with $m < k$ and no move
from $p$ leads to a position in $B$. Then for every $p \in S$, the game $G$ started at $p$ is
equivalent to the Nim heap $*k$ if and only if $p \in B$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Theorem 3 and Corollary 4 (p. 3), and the remark after
Corollary 4 that it determines Sprague–Grundy values recursively (p. 4). This formulation is not
stated in the cited source. -/
public theorem equiv_nimHeap_iff_mem_of_forall_mem_iff (G : ImpartialGame) (k : ℕ)
    (S B : Set G.Pos) (hS : ∀ p ∈ S, ∀ q ∈ G.moves p, q ∈ S)
    (hB : ∀ p ∈ S, (p ∈ B ↔ (∀ m < k, ¬ Equiv { G with start := p } (nimHeap m)) ∧
      ∀ q ∈ G.moves p, q ∉ B))
    {p : G.Pos} (hp : p ∈ S) :
    Equiv { G with start := p } (nimHeap k) ↔ p ∈ B := by
  induction p using (wfRel G).induction with
  | h p ih =>
    rw [equiv_nimHeap_iff_forall_lt_not_equiv, hB p hp]
    refine and_congr Iff.rfl (forall₂_congr fun q hq => ?_)
    exact not_congr (ih q hq (hS p hp q hq))

end MetaMathlibExt
