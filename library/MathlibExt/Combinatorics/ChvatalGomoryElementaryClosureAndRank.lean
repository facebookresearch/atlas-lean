/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import MathlibExt.Combinatorics.HPolyhedronRecessionCone

/-!
# Chvátal–Gomory elementary closure, iterated closures and rank

For a set `P ⊆ ℝⁿ`, a Chvátal–Gomory cut is an integer vector `c` with a real bound `δ` such
that `cᵀy ≤ δ` for every `y ∈ P`. The elementary closure `P'` of a nonempty set `P` is the set
of points `x` with `cᵀx ≤ ⌊δ⌋` for every such cut, and the closure of the empty set is empty.
The iterated closures are `P⁽⁰⁾ = P` and `P⁽ᵏ⁺¹⁾ = (P⁽ᵏ⁾)'`, and the rank of `P` is the least
`t` with `P⁽ᵗ⁾ = conv(P ∩ ℤⁿ)`, when such a `t` exists.

## Main definitions

* `chvatalGomoryRank`: the rank of an arbitrary set `P ⊆ ℝⁿ`, as an `Option ℕ`.
* `chvatalGomoryElementaryClosureAndRank`: the elementary closure, the iterated closures and
  the rank of a rational H-polyhedron, with their characterizing properties.

## Implementation notes

The cut predicate is `IsChvatalGomoryCut` and the elementary closure is `elementaryClosure`;
the iterated closures are the iterates `elementaryClosure^[k] P`. None of them, nor the rank,
needs rationality: `chvatalGomoryRank_eq_some_iff` and `chvatalGomoryRank_eq_none_iff`
characterize the rank of every set. The construction for rational H-polyhedra applies them to
`hPolyhedron A b` and does not use its rationality hypothesis.

Schrijver defines the elementary closure of a polyhedron as the intersection of the integer
hulls `{x | cᵀx ≤ ⌊δ⌋}` of the rational affine half-spaces `{x | cᵀx ≤ δ}` that contain it, each
written with a nonzero vector `c` of relatively prime integers (§23.1, (1)–(2), p. 339), and
iterates it to `P⁽ᵗ⁾` (§23.1, p. 340). For a nonempty set the two intersections agree. A cut
`(0, δ)` has `δ ≥ 0`, so its rounded inequality holds at every point. For a cut `(c, δ)` with
`c = g • c₀`, where `g` is a positive integer and `c₀` has relatively prime integer entries, pick
a rational `q` with `δ / g ≤ q < ⌊δ / g⌋ + 1`: the half-space `{x | c₀ᵀx ≤ q}` contains the set,
and its integer hull `{x | c₀ᵀx ≤ ⌊δ / g⌋}` lies in `{x | cᵀx ≤ ⌊δ⌋}`, since
`g * ⌊δ / g⌋ ≤ ⌊δ⌋`. Conversely, each such half-space, with its rational bound, is a cut whose
rounded inequality cuts out its integer hull. Schrijver's Chvátal rank (§23.4) is defined for a
rational matrix `A`, as the least `t` with `{x | Ax ≤ b}⁽ᵗ⁾ = {x | Ax ≤ b}_I` for every integral
vector `b`.

## References

* [A. Schrijver, *Theory of Linear and Integer Programming* (§23.1, §23.4)][schrijver1986theory]
-/

@[expose] public section

namespace MathlibExt.Combinatorics.ChvatalGomoryElementaryClosureAndRankWanted

open MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted

-- A Chvátal–Gomory cut of `P`: an integer vector `c` and a real bound `δ` with `cᵀy ≤ δ` for
-- every `y ∈ P`.
@[nolint docBlame]
def IsChvatalGomoryCut {n : ℕ} (P : Set (Fin n → ℝ))
    (c : Fin n → ℤ) (δ : ℝ) : Prop :=
  ∀ y ∈ P, dotProduct (fun i => (c i : ℝ)) y ≤ δ

-- The Chvátal–Gomory elementary closure `P'` of `P`: empty when `P` is empty, and otherwise
-- the points `x` with `cᵀx ≤ ⌊δ⌋` for every cut `(c, δ)` of `P`.
@[nolint docBlame]
def elementaryClosure {n : ℕ} (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | P.Nonempty ∧ ∀ (c : Fin n → ℤ) (δ : ℝ), IsChvatalGomoryCut P c δ →
    dotProduct (fun i => (c i : ℝ)) x ≤ (Int.floor δ : ℝ)}

-- A point of `P` with integer coordinates lies in the elementary closure of `P`.
theorem intCast_mem_elementaryClosure {n : ℕ} {P : Set (Fin n → ℝ)} {z : Fin n → ℤ}
    (hz : (fun i => (z i : ℝ)) ∈ P) : (fun i => (z i : ℝ)) ∈ elementaryClosure P := by
  refine ⟨⟨_, hz⟩, fun c δ hcut => ?_⟩
  have hint : dotProduct (fun i => (c i : ℝ)) (fun i => (z i : ℝ)) =
      ((dotProduct c z : ℤ) : ℝ) := by
    simp [dotProduct]
  have h := hcut _ hz
  rw [hint] at h ⊢
  exact_mod_cast Int.le_floor.2 h

-- The elementary closure of every set is convex.
theorem convex_elementaryClosure {n : ℕ} (P : Set (Fin n → ℝ)) :
    Convex ℝ (elementaryClosure P) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hx.1, fun c δ hcut => ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc a * dotProduct (fun i => (c i : ℝ)) x + b * dotProduct (fun i => (c i : ℝ)) y
      ≤ a * ⌊δ⌋ + b * ⌊δ⌋ :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 c δ hcut) ha)
          (mul_le_mul_of_nonneg_left (hy.2 c δ hcut) hb)
    _ = ⌊δ⌋ := by rw [← add_mul, hab, one_mul]

-- The convex hull of the points of `P` with integer coordinates lies in the elementary closure.
theorem convexHull_subset_elementaryClosure {n : ℕ} (P : Set (Fin n → ℝ)) :
    convexHull ℝ (P ∩ Set.range (fun z : Fin n → ℤ => fun i => (z i : ℝ))) ⊆
      elementaryClosure P := by
  refine convexHull_min ?_ (convex_elementaryClosure P)
  rintro _ ⟨hx, z, rfl⟩
  exact intCast_mem_elementaryClosure hx

open scoped Classical in
/-- **Chvátal–Gomory rank of a set of real vectors.** Let $P \subseteq \mathbb{R}^n$. Its
Chvátal–Gomory elementary closure $P'$ is empty when $P$ is empty; otherwise it is the set of
$x \in \mathbb{R}^n$ with $c^\top x \le \lfloor \delta \rfloor$ for every
$c \in \mathbb{Z}^n$ and every $\delta \in \mathbb{R}$ such that $c^\top y \le \delta$ for
all $y \in P$. Let $P^{(0)} = P$ and $P^{(k+1)} = (P^{(k)})'$ for $k \in \mathbb{N}$, and let
$P_I$ be the convex hull of the points of $P$ with integer coordinates. The rank of $P$ is the
least $t \in \mathbb{N}$ with $P^{(t)} = P_I$, given as `some t`; it is `none` when
$P^{(k)} \ne P_I$ for every $k \in \mathbb{N}$.

Source: introduced here, after the iterated closures $P^{(t)}$ of
[A. Schrijver, *Theory of Linear and Integer Programming* (§23.1, p. 340)][schrijver1986theory],
which are defined there for polyhedra $P$. -/
noncomputable def chvatalGomoryRank {n : ℕ} (P : Set (Fin n → ℝ)) : Option ℕ :=
  if h : ∃ t : ℕ, elementaryClosure^[t] P =
      convexHull ℝ (P ∩ Set.range (fun z : Fin n → ℤ => fun i => (z i : ℝ))) then
    some (Nat.find h)
  else none

-- The rank is `some t` exactly for the least `t` whose iterated closure is the integer hull.
theorem chvatalGomoryRank_eq_some_iff {n : ℕ} (P : Set (Fin n → ℝ)) (t : ℕ) :
    chvatalGomoryRank P = some t ↔
      elementaryClosure^[t] P =
          convexHull ℝ (P ∩ Set.range (fun z : Fin n → ℤ => fun i => (z i : ℝ))) ∧
        ∀ k : ℕ, elementaryClosure^[k] P =
          convexHull ℝ (P ∩ Set.range (fun z : Fin n → ℤ => fun i => (z i : ℝ))) → t ≤ k := by
  unfold chvatalGomoryRank
  split_ifs with h
  · rw [Option.some_inj, Nat.find_eq_iff]
    refine and_congr_right fun _ => ⟨fun hmin k hk => ?_, fun hmin k hlt hk => ?_⟩
    · exact not_lt.1 fun hlt => hmin k hlt hk
    · exact absurd (hmin k hk) (not_le.2 hlt)
  · simp only [false_iff, not_and]
    exact fun ht _ => h ⟨t, ht⟩

-- The rank is `none` exactly when no iterated closure is the integer hull.
theorem chvatalGomoryRank_eq_none_iff {n : ℕ} (P : Set (Fin n → ℝ)) :
    chvatalGomoryRank P = none ↔
      ¬ ∃ k : ℕ, elementaryClosure^[k] P =
        convexHull ℝ (P ∩ Set.range (fun z : Fin n → ℤ => fun i => (z i : ℝ))) := by
  unfold chvatalGomoryRank
  split_ifs with h
  · simpa using h
  · simpa using h

-- The rationality hypothesis `hrat` keeps the setting of the linked page, and the construction
-- does not use it: `chvatalGomoryRank` and the iterates of `elementaryClosure` apply to every set.
set_option linter.unusedVariables false in
/-- **Chvátal–Gomory elementary closure and rank.** For rational data `(A, b)`, let
`P = hPolyhedron A b`. A cut with integer normal `c` and real bound `δ` is
`cᵀx ≤ ⌊δ⌋`, where `cᵀy ≤ δ` for every `y ∈ P`. The elementary closure is the
intersection of these rounded halfspaces, with empty input giving empty output.
The returned data consists of this closure, the sequence `P⁽⁰⁾ = P`,
`P⁽ᵏ⁺¹⁾ = elementaryClosure P⁽ᵏ⁾`, and an optional rank. The rank is `some t`
exactly when `t` is the least natural number with
`P⁽ᵗ⁾ = convexHull ℝ (P ∩ ℤⁿ)`, where integer vectors are cast coordinatewise
into real space; it is `none` exactly when no such iteration exists.

Sources: V. Chvátal, "Edmonds polytopes and a hierarchy of combinatorial problems",
Discrete Mathematics 4(4) (1973), 305–337,
https://doi.org/10.1016/0012-365X(73)90167-2;
A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, §23.1;
M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer, 2014,
Ch. 5, https://doi.org/10.1007/978-3-319-11008-0. -/
@[nolint unusedArguments]
public noncomputable def chvatalGomoryElementaryClosureAndRank {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hrat : IsRationalPolyhedron A b) :
    let P := hPolyhedron A b
    let hull := convexHull ℝ
      (P ∩ Set.range (fun z : Fin n → ℤ => fun i => (z i : ℝ)))
    {data : Set (Fin n → ℝ) × (ℕ → Set (Fin n → ℝ)) × Option ℕ //
      let closure := data.1
      let iterates := data.2.1
      let rank := data.2.2
      closure = elementaryClosure P ∧
        iterates 0 = P ∧
        (∀ k : ℕ, iterates (k + 1) = elementaryClosure (iterates k)) ∧
        (∀ t : ℕ, rank = some t ↔
          iterates t = hull ∧ ∀ k : ℕ, iterates k = hull → t ≤ k) ∧
        (rank = none ↔ ¬ ∃ k : ℕ, iterates k = hull)} :=
  ⟨(elementaryClosure (hPolyhedron A b), fun k => elementaryClosure^[k] (hPolyhedron A b),
      chvatalGomoryRank (hPolyhedron A b)),
    rfl, rfl, fun k => Function.iterate_succ_apply' elementaryClosure k (hPolyhedron A b),
    fun t => chvatalGomoryRank_eq_some_iff (hPolyhedron A b) t,
    chvatalGomoryRank_eq_none_iff (hPolyhedron A b)⟩

end MathlibExt.Combinatorics.ChvatalGomoryElementaryClosureAndRankWanted
