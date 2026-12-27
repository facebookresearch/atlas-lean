/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith

/-!
# Generalized Dyck paths

A generalized Dyck path takes its steps from a finite set $S \subset \mathbb Z^2$ and never goes
below the horizontal axis. For a step set whose steps all have positive first coordinate, the
endpoint generating function $F_S(x, y)$ counts these paths by their endpoints.

## Conventions

* A path is a list of steps in `ℤ × ℤ`; its partial sums are the sums `(l.take i).sum` of its
  prefixes, and its endpoint is `l.sum`.
* $F_S$ lies in `MvPowerSeries (Fin 2) ℤ`, with the variable `0` for $x$ and `1` for $y$.

Related declarations: `DyckWord`, `MetaMathlibExt.firstQuadrantPaths`,
`MetaMathlibExt.LatticePath` and `MetaMathlibExt.SoutheastPath`.

## References

* [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several
  Variables*][pemantle2024acsv] (not read; unverified)
-/

@[expose] public section

namespace MetaMathlibExt

/-- **Generalized Dyck paths.** Let $S \subset \mathbb Z^2$ be a finite set of steps. A
generalized Dyck path with steps in $S$ is a finite sequence $(\sigma_1, \dots, \sigma_\ell)$ of
elements of $S$, of any length $\ell \ge 0$ (the empty sequence included), such that every
partial sum $\sigma_1 + \cdots + \sigma_i$ with $1 \le i \le \ell$ has nonnegative second
coordinate. Its endpoint is $\sigma_1 + \cdots + \sigma_\ell$, the empty path having endpoint
$(0, 0)$. The definition does not need $S$ to be nonempty, every step $(r, s)$ of $S$ to have
$r > 0$, or the second coordinates of the steps to take both signs.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§2.3, paragraph on Dyck, Motzkin, Schröder and generalized Dyck paths, printed p. 54) (not read;
unverified)][pemantle2024acsv]. -/
def IsGeneralizedDyckPath (S : Finset (ℤ × ℤ)) (l : List (ℤ × ℤ)) : Prop :=
  (∀ σ ∈ l, σ ∈ S) ∧ (∀ i, 1 ≤ i → i ≤ l.length → 0 ≤ (l.take i).sum.2)

/-- **The endpoint generating function of generalized Dyck paths.** Let $S \subset \mathbb Z^2$
be a finite set of steps $(r, s)$ with $r > 0$. The endpoint generating function of the
generalized Dyck paths with steps in $S$ is the formal power series

$$
F_S(x, y) = \sum_{(\sigma_1, \dots, \sigma_\ell)} x^{e_1} y^{e_2} \in \mathbb Z[[x, y]],
$$

summed over all generalized Dyck paths $(\sigma_1, \dots, \sigma_\ell)$ with steps in $S$, where
$(e_1, e_2)$ is the endpoint. Its coefficient at $x^{e_1} y^{e_2}$ is the number of generalized
Dyck paths with steps in $S$ and endpoint $(e_1, e_2)$. The definition does not need $S$ to be
nonempty or the second coordinates of the steps to take both signs.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§2.3, paragraph on Dyck, Motzkin, Schröder and generalized Dyck paths, printed p. 54) (not read;
unverified)][pemantle2024acsv]. -/
noncomputable def generalizedDyckEndpointGenFun (S : Finset (ℤ × ℤ)) (hS : ∀ s ∈ S, 0 < s.1) :
    MvPowerSeries (Fin 2) ℤ :=
  fun e => ((((List.finite_length_le S (e 0)).image (List.map Subtype.val)).subset
    (t := {l | IsGeneralizedDyckPath S l ∧ l.sum = ((e 0 : ℤ), (e 1 : ℤ))}) (by
      rintro l ⟨hl, he⟩
      refine ⟨l.attachWith (· ∈ S) hl.1, ?_, List.attachWith_map_subtype_val hl.1⟩
      have hlen : ∀ l : List (ℤ × ℤ), (∀ σ ∈ l, σ ∈ S) → (l.length : ℤ) ≤ l.sum.1 := by
        intro l hl
        induction l with
        | nil => simp
        | cons σ t ih =>
          have h1 := hS σ (hl σ List.mem_cons_self)
          have h2 := ih fun τ hτ => hl τ (List.mem_cons_of_mem _ hτ)
          simp only [List.length_cons, List.sum_cons, Prod.fst_add]
          push_cast
          linarith
      have h := hlen l hl.1
      rw [he] at h
      simp only [Set.mem_ofPred_eq, List.length_attachWith]
      omega)).toFinset.card : ℤ)

end MetaMathlibExt
