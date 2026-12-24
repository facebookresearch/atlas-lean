/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMap
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# The Impagliazzo–Nisan–Wigderson generator

The generator doubles its output at each level of a recursion by taking one step in a regular
multigraph, given here by its rotation map: a seed `(x, y)` at level `j + 1` is a vertex `x` of the
level's graph together with an edge label `y`, and the output is the level-`j` output on `x`
followed by the level-`j` output on the endpoint of the edge labelled `y` at `x`.

## Main definitions

* `seedLength`: the seed lengths `s_0 = b` and `s_{j+1} = s_j + d_j`.
* `generator`: the generator `INW_k : {0,1}^{s_k} → ({0,1}^b)^{2^k}`.

## Main results

* `seedLength_eq_add_sum`: `s_k = b + ∑ j, d_j`.
* `generator_zero`, `generator_succ`: the defining recursion on a split seed.

## References

* R. Impagliazzo, N. Nisan and A. Wigderson, *Pseudorandomness for network algorithms*,
  Proceedings of the 26th Annual ACM Symposium on Theory of Computing (STOC), 1994, pp. 356–364,
  Sections 2–3, <https://doi.org/10.1145/195058.195190>.
-/

@[expose] public section

namespace Cslib.Complexity.INW

open MathlibExt.Combinatorics

/-- **Seed length of the INW generator.** For a block length `b` and label lengths
`d : Fin k → ℕ`, where `d j` is the bit length of the edge labels at recursion level `j + 1`,
`seedLength b k d` is $s_k$, where $s_0 = b$ and $s_{j+1} = s_j + d_j$: each level adds the bits of
one edge label.

Source: R. Impagliazzo, N. Nisan and A. Wigderson, *Pseudorandomness for network algorithms*,
STOC 1994, Sections 2–3, <https://doi.org/10.1145/195058.195190>. -/
def seedLength (b : ℕ) : (k : ℕ) → (Fin k → ℕ) → ℕ
  | 0, _ => b
  | k + 1, d => seedLength b k (Fin.init d) + d (Fin.last k)

/-- **Impagliazzo–Nisan–Wigderson generator.** Fix a block length `b ≥ 1`, a recursion depth `k`,
label lengths `d : Fin k → ℕ`, and for each `j : Fin k` a rotation map `H j` of a $2^{d_j}$-regular
multigraph on the vertex set $\{0,1\}^{s_j}$ with edge labels $\{0,1\}^{d_j}$, where
$s_j$ = `seedLength b j` of the first `j` label lengths. Indices start at `0`: `H j` and `d j` are
the graph and label length used at recursion level `j + 1`. Then
`generator b _hb k d H : {0,1}^{s_k} → ({0,1}^b)^{2^k}` is defined by recursion on `k`:

* at level `0`, the output is the single block `x` for a seed `x ∈ {0,1}^b`;
* at level `j + 1`, a seed is split into its first $s_j$ bits `x` and its last $d_j$ bits `y`, and
  the output is the level-`j` output on `x` followed by the level-`j` output on
  $\Gamma(x, y)$, the endpoint `((H j).rot (x, y)).1` of the edge labelled `y` at `x`.

Seeds and blocks are Boolean vectors `Fin n → Bool`, and an output is a function from
`Fin (2 ^ k)` to blocks. The bound `_hb : 1 ≤ b` is the page's; the recursion would still compute
at `b = 0`, so it does not inspect that proof. The source uses expanders, but the recursion is
defined for any rotation maps and imposes no spectral condition such as
`RotationMap.IsNDLambdaGraph`.

Source: R. Impagliazzo, N. Nisan and A. Wigderson, *Pseudorandomness for network algorithms*,
STOC 1994, Section 2 (the generator that outputs both endpoints of a named edge of a regular
expander) and Section 3 (its recursive composition $G_S = G_L(g_{\mathrm{left}}) \circ
G_R(g_{\mathrm{right}})$ along a partition tree, here a complete binary tree of depth `k`),
<https://doi.org/10.1145/195058.195190>. -/
def generator (b : ℕ) (_hb : 1 ≤ b) : (k : ℕ) → (d : Fin k → ℕ) →
    ((j : Fin k) → RotationMap (Fin (seedLength b j (fun i => d (Fin.castLE j.isLt.le i))) → Bool)
      (Fin (d j) → Bool)) →
    (Fin (seedLength b k d) → Bool) → Fin (2 ^ k) → Fin b → Bool
  | 0, _, _, x => fun _ => x
  | k + 1, d, H, z =>
    let x : Fin (seedLength b k (Fin.init d)) → Bool := fun i => z (Fin.castAdd _ i)
    let y : Fin (d (Fin.last k)) → Bool := fun i => z (Fin.natAdd _ i)
    let next : Fin (seedLength b k (Fin.init d)) → Bool := ((H (Fin.last k)).rot (x, y)).1
    fun i => Fin.append (generator b _hb k (Fin.init d) (fun j => H j.castSucc) x)
      (generator b _hb k (Fin.init d) (fun j => H j.castSucc) next)
      (Fin.cast (Nat.two_pow_succ k) i)

/-- **Total seed length.** $s_k = b + \sum_j d_j$ (derived here from $s_0 = b$ and
$s_{j+1} = s_j + d_j$). -/
theorem seedLength_eq_add_sum (b : ℕ) : ∀ (k : ℕ) (d : Fin k → ℕ), seedLength b k d = b + ∑ j, d j
  | 0, d => by simp [seedLength]
  | k + 1, d => by
    rw [seedLength, seedLength_eq_add_sum b k, Fin.sum_univ_castSucc]
    simp [Fin.init, add_assoc]

/-- **Base of the recursion.** For block length `b ≥ 1`, at depth `0` the generator outputs its
seed as a single block.

Source: R. Impagliazzo, N. Nisan and A. Wigderson, *Pseudorandomness for network algorithms*,
STOC 1994, Section 3, <https://doi.org/10.1145/195058.195190>. -/
theorem generator_zero (b : ℕ) (hb : 1 ≤ b) (d : Fin 0 → ℕ)
    (H : (j : Fin 0) → RotationMap (Fin (seedLength b j (fun i => d (Fin.castLE j.isLt.le i))) →
      Bool) (Fin (d j) → Bool)) (x : Fin b → Bool) :
    generator b hb 0 d H x = fun _ => x :=
  rfl

/-- **Recursion step.** For block length `b ≥ 1`, a vertex `x ∈ {0,1}^{s_k}` of the last graph
and a label `y ∈ {0,1}^{d_k}`, the generator at depth `k + 1` on the seed `(x, y)` outputs the
depth-`k` output on `x` (with the first `k` graphs) followed by the depth-`k` output on the
endpoint `((H (Fin.last k)).rot (x, y)).1` of the edge labelled `y` at `x`.

Source: R. Impagliazzo, N. Nisan and A. Wigderson, *Pseudorandomness for network algorithms*,
STOC 1994, Sections 2–3, <https://doi.org/10.1145/195058.195190>. -/
theorem generator_succ (b : ℕ) (hb : 1 ≤ b) (k : ℕ) (d : Fin (k + 1) → ℕ)
    (H : (j : Fin (k + 1)) →
      RotationMap (Fin (seedLength b j (fun i => d (Fin.castLE j.isLt.le i))) → Bool)
        (Fin (d j) → Bool))
    (x : Fin (seedLength b k (Fin.init d)) → Bool) (y : Fin (d (Fin.last k)) → Bool) :
    generator b hb (k + 1) d H (Fin.append x y) = fun i =>
      Fin.append (generator b hb k (Fin.init d) (fun j => H j.castSucc) x)
        (generator b hb k (Fin.init d) (fun j => H j.castSucc) ((H (Fin.last k)).rot (x, y)).1)
        (Fin.cast (Nat.two_pow_succ k) i) := by
  simp only [generator, Fin.append_left, Fin.append_right]

end Cslib.Complexity.INW
