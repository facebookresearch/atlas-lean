/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.StaticAnalysis.DifferenceBoundMatrixClosure

/-!
# A path weight bounds the difference between its endpoints

For a difference-bound matrix `m` over `ℚ ∪ {+∞}` or `ℝ ∪ {+∞}` and a point `s` of its domain
(`Cslib.StaticAnalysis.dbmDomain`: `s j - s i ≤ m i j` for every finite entry), the weight of a
path `i₀, …, i_ℓ` in the potential graph (`Cslib.StaticAnalysis.rationalDBMPathWeight`,
`Cslib.StaticAnalysis.realDBMPathWeight`) bounds `s i_ℓ - s i₀`. Summing the constraints along
the path proves it.
-/

public section

namespace Cslib.StaticAnalysis

/- Summing the potential constraints along a nonempty list of indices bounds the difference of
its endpoints by the sum of the consecutive entries. -/
private theorem sub_le_chainSum {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n : ℕ} (m : Matrix (Fin n) (Fin n) (WithTop R)) (s : Fin n → R)
    (hs : s ∈ dbmDomain m) (a : Fin n) (rest : List (Fin n)) :
    ((s ((a :: rest).getLast (List.cons_ne_nil a rest)) - s a : R) : WithTop R) ≤
      ((a :: rest).zipWith m (a :: rest).tail).sum := by
  induction rest generalizing a with
  | nil =>
    change ((s a - s a : R) : WithTop R) ≤ ([] : List (WithTop R)).sum
    simp
  | cons b rest ih =>
    rw [List.getLast_cons (List.cons_ne_nil b rest), List.tail_cons,
      show List.zipWith m (a :: b :: rest) (b :: rest) = m a b :: List.zipWith m (b :: rest) rest
        from rfl, List.sum_cons]
    have key : (s ((b :: rest).getLast (List.cons_ne_nil b rest)) - s a : R) =
        (s b - s a) + (s ((b :: rest).getLast (List.cons_ne_nil b rest)) - s b) := by
      rw [add_comm, sub_add_sub_cancel]
    rw [key, WithTop.coe_add]
    exact add_le_add (mem_dbmDomain.mp hs a b) (ih b)

/-- **A path weight bounds the difference between its endpoints.** Let $K$ be $\mathbb{Q}$ or
$\mathbb{R}$, let $n \ge 1$, and let $m$ be an $n \times n$ difference-bound matrix over
$K \cup \{+\infty\}$ (`WithTop K`); a finite entry $m_{ij}$ is an edge $i \to j$ of the
potential graph. Let $s \in K^n$ satisfy $s_j - s_i \le m_{ij}$ for every finite entry, that is
$s \in D(m)$ (`dbmDomain m`; `mem_dbmDomain_iff`). For every
sequence $i_0, \dots, i_\ell$ of indices (a list `p`, repetitions allowed) with $\ell \ge 1$ and an
edge $i_r \to i_{r+1}$ for each $0 \le r < \ell$,

$$s_{i_\ell} - s_{i_0} \le \sum_{r=0}^{\ell-1} m_{i_r i_{r+1}},$$

where the sum is the weight `rationalDBMPathWeight m p` for $K = \mathbb{Q}$ and
`realDBMPathWeight m p` for $K = \mathbb{R}$.

The hypotheses $n \ge 1$, $\ell \ge 1$ and finiteness of the consecutive entries are stated as on
the page; the bound holds without them, since a path of one index has weight $0$ and an infinite
consecutive entry makes the weight $+\infty$.

Source: as stated on the repository page `dbm-path-implies-difference-bound.md` in
`graph/roadmap/ComputerScience/programming-language-semantics/static-analysis/` (subfolder
`sound-optimal-and-complete-abstractions/`), which credits
[A. Miné, *The Octagon Abstract Domain* (Section V.B, p. 5)][mine2001octagon]
(not read; unverified). -/
theorem dbm_path_weight_bounds_endpoint_difference :
    (∀ (n : ℕ), 1 ≤ n → ∀ (m : Matrix (Fin n) (Fin n) (WithTop ℚ)) (s : Fin n → ℚ),
      s ∈ dbmDomain m →
      ∀ (p : List (Fin n)) (hp : p ≠ []), 2 ≤ p.length →
        (∀ r (hr : r + 1 < p.length), m p[r] p[r + 1] ≠ ⊤) →
        ((s (p.getLast hp) - s (p.head hp) : ℚ) : WithTop ℚ) ≤ rationalDBMPathWeight m p) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (m : Matrix (Fin n) (Fin n) (WithTop ℝ)) (s : Fin n → ℝ),
      s ∈ dbmDomain m →
      ∀ (p : List (Fin n)) (hp : p ≠ []), 2 ≤ p.length →
        (∀ r (hr : r + 1 < p.length), m p[r] p[r + 1] ≠ ⊤) →
        ((s (p.getLast hp) - s (p.head hp) : ℝ) : WithTop ℝ) ≤ realDBMPathWeight m p) := by
  refine ⟨fun n _ m s hs p hp _ _ => ?_, fun n _ m s hs p hp _ _ => ?_⟩
  · obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hp
    exact sub_le_chainSum m s hs a rest
  · obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hp
    exact sub_le_chainSum m s hs a rest

end Cslib.StaticAnalysis
