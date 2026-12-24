/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import Mathlib.Data.List.Cycle
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Words consistent with a de Bruijn multigraph

Hutchinson and Wilf, *On Eulerian circuits and words with prescribed adjacency patterns*,
J. Combin. Theory Ser. A 18 (1975), 80–87, equation (1), count words with prescribed
multiplicities of ordered adjacent pairs. Kingsford, Schatz and Pop, *Assembly complexity of
prokaryotic genomes using short reads*, BMC Bioinformatics 11 (2010), 21, Theorem 1 and the
discussion following it, apply this to the walk of overlapping windows of a word. Parallel
copies of an edge are indistinguishable. A circular word is taken up to rotation, not reversal.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.DeBruijn

/-- The adjacency matrix in vertex labels `v`: entry `(i,j)` counts the occurrences of the
edge from `v i` to `v j` in the de Bruijn edge list of `s` for window length `k`. -/
def kmerAdjacency {α ι : Type*} [DecidableEq α] (k : ℕ) (s : List α) (v : ι → List α) :
    Matrix ι ι ℕ :=
  Matrix.of fun i j => (deBruijnEdges k s).count (v i, v j)

/-- The number of visits to `u` on an Eulerian trail ending at `t` in the multigraph with
edge-multiplicity matrix `A`: the sum of row `u` of `A`, plus one when `u = t`. -/
def terminalVisits {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℕ) (t u : ι) : ℕ :=
  (∑ v, A u v) + if u = t then 1 else 0

/-- The Hutchinson–Wilf matrix has diagonal entry `terminalVisits A t u - A u u` at `u`,
and off-diagonal entry `-A u v` at `(u,v)`. The subtraction takes place in the integers. -/
def terminalLaplacian {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℕ) (t : ι) :
    Matrix ι ι ℤ :=
  Matrix.diagonal (fun u => (terminalVisits A t u : ℤ)) - A.map (fun a => (a : ℤ))

/-- The distinct linear words with the same multiset of `k`-mers as `s` and final
`(k-1)`-mer `t`. The order of equal edge occurrences is not part of a word. -/
def wordsEndingAt {α : Type*} (k : ℕ) (s t : List α) : Set (List α) :=
  {w | (kmers k w).Perm (kmers k s) ∧ (kmers (k - 1) w).getLast? = some t}

/-- **Hutchinson–Wilf count of words consistent with a de Bruijn graph.** Let `2 ≤ k ≤ |s|`.
Index the adjacency matrix `A` by the distinct `(k-1)`-mers of `s`, and choose an end vertex `t`
of an Eulerian trail. This allows every vertex of a balanced graph and just the terminal vertex
of an open trail. Every indexed vertex is incident to an edge. Put `rᵤ = d⁺(u) + [u = t]`;
all these visit counts are positive. If `W` is the set of consistent words ending at `t`, then
`|W| ∏ᵤᵥ Aᵤᵥ! = det(diag(r) - A) ∏ᵤ (rᵤ - 1)!`, including loops in the product over ordered
pairs. The denominator follows Hutchinson–Wilf (1975), Eq. (1): each ordered pair contributes
$a_{uv}!$. Kingsford–Schatz–Pop (2010), Theorem 1, p. 5, Eq. (1), prints $a_{uu}!$ instead of
$a_{uv}!$ under the product over $(u,v)$.

In the balanced case, take one lap (one letter per edge) of each rooted word. If no such lap
is fixed by a nonidentity rotation, the set `C` of these laps up to rotation satisfies
`|W| = |C| d⁺(t)`. Thus there is exactly one circular reconstruction iff `|W| = d⁺(t)`
(Kingsford–Schatz–Pop, discussion after Theorem 1). -/
theorem_wanted hutchinsonWilf_wordCount {α : Type*} [DecidableEq α] (k : ℕ) (s : List α)
    (hk : 2 ≤ k) (hs : k ≤ s.length) (t : (kmers (k - 1) s).toFinset)
    (htrail : ∃ p : List (List α), p.getLast? = some t.val ∧
      (p.zip p.tail).Perm (deBruijnEdges k s)) :
    let A := kmerAdjacency k s (fun u : (kmers (k - 1) s).toFinset => u.val)
    let W := wordsEndingAt k s t.val
    let m := (deBruijnEdges k s).length
    let d := ∑ v, A t v
    W.Finite ∧
      (W.ncard : ℤ) * ((∏ u, ∏ v, (A u v).factorial : ℕ) : ℤ) =
        (terminalLaplacian A t).det * ((∏ u, (terminalVisits A t u - 1).factorial : ℕ) : ℤ) ∧
      ((∀ u, (∑ v, A u v) = ∑ v, A v u) →
        (∀ w ∈ W, ∀ i, 0 < i → i < m → (w.take m).rotate i ≠ w.take m) →
        let C := (fun w : List α => (w.take m : Cycle α)) '' W
        W.ncard = C.ncard * d ∧ ((∃! c, c ∈ C) ↔ W.ncard = d))

section

-- A loop and a doubled directed edge. The two words are distinguished by the position of the loop.
local notation "sample" => ([false, false, true, false, true] : List Bool)
local notation "other" => ([false, true, false, false, true] : List Bool)

private theorem sample_words : wordsEndingAt 2 sample [true] = {sample, other} := by
  ext w
  change ((kmers 2 w).Perm (kmers 2 sample) ∧ (kmers 1 w).getLast? = some [true]) ↔
    w = sample ∨ w = other
  constructor
  · intro hw
    have hl := hw.1.length_eq
    simp only [kmers, List.length_map, List.length_range] at hl
    have h : w.length = 5 := by change w.length + 1 - 2 = 4 at hl; omega
    obtain ⟨a, l₁, rfl, h₁⟩ := List.length_eq_succ_iff.mp h
    obtain ⟨b, l₂, rfl, h₂⟩ := List.length_eq_succ_iff.mp h₁
    obtain ⟨c, l₃, rfl, h₃⟩ := List.length_eq_succ_iff.mp h₂
    obtain ⟨d, l₄, rfl, h₄⟩ := List.length_eq_succ_iff.mp h₃
    obtain ⟨e, l₅, rfl, h₅⟩ := List.length_eq_succ_iff.mp h₄
    have : l₅ = [] := by simpa using h₅
    subst l₅
    revert hw
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  · rintro (rfl | rfl) <;> decide

-- The rows correspond to [false], [true]; the open trail ends at [true].
private theorem sample_formula :
    let A := kmerAdjacency 2 sample (fun i : Fin 2 => [i == 1])
    let L := terminalLaplacian A 1
    (wordsEndingAt 2 sample [true]).ncard = 2 ∧
      L 0 1 = -2 ∧ L 1 0 = -1 ∧ L.det = 2 ∧
      (∏ u, (terminalVisits A 1 u - 1).factorial) = 2 ∧ (∏ u, ∏ v, (A u v).factorial) = 2 := by
  refine ⟨?_, by decide, by decide, ?_, by decide, by decide⟩
  · rw [sample_words, Set.ncard_pair (by decide : sample ≠ other)]
  · rw [Matrix.det_fin_two]; decide

end

end Cslib.Bioinformatics.Assembly.DeBruijn
