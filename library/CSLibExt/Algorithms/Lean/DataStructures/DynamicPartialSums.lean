/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Function.Basic

/-!
# The dynamic partial sums problem over a group

The dynamic partial sums problem over a finite group `G` keeps an array of `n` elements of
`G`, starting from the all-zero array, under point assignments and prefix-sum queries. The
group need not be commutative: a prefix sum adds the entries from left to right. Each element
of `G` is encoded in `Nat.clog 2 (Fintype.card G)` bits, the least `δ` with `|G| ≤ 2 ^ δ`.

## References

* [M. Pătraşcu and E. D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe Model*
  (§2.1, p. 3; §5.2, p. 10; §6.1–6.2, pp. 14–16)][patrascu2005logarithmic]
* [M. L. Fredman and M. E. Saks, *The Cell Probe Complexity of Dynamic Data Structures*
  (STOC 1989, pp. 345–354)][fredman1989cellprobe] (not read; unverified)
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.CellProbe

universe u

/-- **Dynamic partial sums problem over a group.** Let `G` be a finite additive group, not
necessarily commutative, and `n` a natural number. The problem is the quadruple
`(δ, initial, update, sum)`:

- `δ = Nat.clog 2 (Fintype.card G)`, the least natural number with `Fintype.card G ≤ 2 ^ δ`,
  that is `⌈log₂ |G|⌉`, the number of bits in which each element of `G` is encoded;
- the logical state is an array `A : Fin n → G`, whose entry `j` is the source's `A[j + 1]`,
  and `initial` is the all-zero array;
- `update A (i, g)` is `Function.update A i g`, the array with entry `i` set to `g` and every
  other entry unchanged;
- `sum A i` is `((List.ofFn A).take (i + 1)).sum`, which is `A 0 + A 1 + ⋯ + A i` added in
  this order from left to right (the source's `sum(i + 1)`).

Source: [M. Pătraşcu and E. D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe Model*
(§2.1, p. 3; §5.2, p. 10; §6.1–6.2, pp. 14–16)][patrascu2005logarithmic], for the array
`A[1..n]` with assignment updates and prefix-sum queries, and `δ` as the number of bits needed
to represent an update argument (§2.1); for the problem over an arbitrary group (§5.2); and
for a non-abelian group, the symmetric group, whose partial sums compose the entries in index
order (§6.1–6.2). The source does not state the initial contents of the array; the all-zero
start is a convention of this definition. Also: [M. L. Fredman and M. E. Saks, *The Cell Probe
Complexity of Dynamic Data Structures* (STOC 1989, pp. 345–354)][fredman1989cellprobe]
(not read; unverified), for the partial-sums problem over a group, in the cell-probe and
group models. -/
def dynamicPartialSums (G : Type u) [AddGroup G] [Fintype G] (n : ℕ) :
    ℕ × (Fin n → G) × ((Fin n → G) → Fin n × G → Fin n → G) × ((Fin n → G) → Fin n → G) :=
  (Nat.clog 2 (Fintype.card G), 0, fun A u => Function.update A u.1 u.2,
    fun A i => ((List.ofFn A).take (i.val + 1)).sum)

end Cslib.Algorithms.Lean.CellProbe
