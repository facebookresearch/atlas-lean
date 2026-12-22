/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith

/-!
# Number of ℓ-gram profile vectors via restricted de Bruijn graphs

Kiah, Puleo and Milenkovic count the profile vectors that words over a finite alphabet can have
when every `ℓ`-gram of the word lies in a prescribed set `S` of allowed `ℓ`-grams. The words are
functions `Fin (N + k) → α` over a finite alphabet `α` (the source's alphabet `{0, …, q - 1}` is
`α = Fin q`). The gram length is `ℓ = k + 1`, so a word of length `n = N + k` has its `ℓ`-grams
at the `N = n - ℓ + 1` positions `0, …, N - 1`.

The restricted de Bruijn graph `D(S)` has as nodes the `k`-grams occurring in words of `S` (their
prefixes `Fin.init s` and suffixes `Fin.tail s`), and one arc from `Fin.init s` to `Fin.tail s`
for each `s ∈ S`. The sets `nonnegSolutions S N` and `posSolutions S N` are the source's integer
point sets `𝓕(n;S)` and `𝓔(n;S)` of the system `A(S) u = (n - ℓ + 1) b`.

## Main results

* `sum_profile`: the entries of the profile vector of a word of length `N + k` sum to `N`.
* `sum_restrictedProfile`: the entries of the restricted profile of a word whose `ℓ`-grams
  lie in `S` sum to `N`.
* `card_profileClass`: the classes of words with all `ℓ`-grams in `S` under equality of
  restricted profiles are as many as the attainable restricted profiles.
* `closedProfiles_subset_nonnegSolutions`: the restricted profile of a closed word whose
  `ℓ`-grams lie in `S` satisfies flow conservation and lies in `𝓕(n;S)`.
* `posSolutions_subset_closedProfiles` (**Eulerian realization**, Lemma 3.2): if `D(S)` is
  strongly connected and `n ≥ ℓ`, every vector of `𝓔(n;S)` is the restricted profile of a closed
  word whose `ℓ`-grams lie in `S`.
* `IsCycleLength.le_card_nodes`: a cycle of `D(S)` has at most `|V(S)|` nodes.
* `isStronglyConnected_univ`: for the set `S` of all `ℓ`-grams over a finite alphabet, `D(S)` is
  strongly connected.
* `card_univ_sub_card_nodes_univ`: for the set `S` of all `ℓ`-grams over a nonempty finite
  alphabet of `q` letters, `|S| - |V(S)| = q ^ ℓ - q ^ (ℓ - 1)`.

The quasipolynomial counts and their order of growth (Theorem 3.3 and Corollary 3.4) are stated
in `WantedExt.Biology.ComputationalBiology.ProfileVectorsDeBruijnWanted` with two exceptions:
`card_closedProfiles_isThetaPrime` is proved in
`Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijnCardClosedProfilesIsThetaPrime` and
`card_profiles_univ_isThetaPrime` in
`Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijnCardProfilesUnivIsThetaPrime`.

The Eulerian realization is proved directly: a closed walk of arcs with prescribed positive
multiplicities is built by repeatedly splicing a returning trail into a maximal one
(Hierholzer's argument), and the closed walk spells the word letter by letter.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 2 (profile vectors) and Section 3 (restricted de Bruijn graphs,
Lemma 3.2, Theorem 3.3 and Corollary 3.4).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijn

open Finset

variable {α : Type*} {k : ℕ}

/-- **ℓ-gram of a word at a position.** For a word `x = x_0 x_1 ⋯ x_{N+k-1}` of length `N + k`
and a position `i < N`, the `(k + 1)`-gram of `x` at `i` is the substring `x_i x_{i+1} ⋯ x_{i+k}`,
as a function `Fin (k + 1) → α`. The gram length is `ℓ = k + 1`, and a word of length
`n = N + k` has its `ℓ`-grams at the `N = n - ℓ + 1` positions `0, …, N - 1`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 2. -/
def gram (k N : ℕ) (x : Fin (N + k) → α) (i : Fin N) : Fin (k + 1) → α :=
  fun j => x ⟨i + j, by have := i.isLt; have := j.isLt; omega⟩

/-- **First node of a word.** The first `k`-gram `x_0 x_1 ⋯ x_{k-1}` of a word `x` of length
`N + k`, that is, its first `(ℓ - 1)`-gram for `ℓ = k + 1`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3.A. -/
def firstNode (k N : ℕ) (x : Fin (N + k) → α) : Fin k → α :=
  fun j => x ⟨j, by have := j.isLt; omega⟩

/-- **Last node of a word.** The last `k`-gram `x_N x_{N+1} ⋯ x_{N+k-1}` of a word `x` of length
`N + k`, that is, its last `(ℓ - 1)`-gram for `ℓ = k + 1`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3.A. -/
def lastNode (k N : ℕ) (x : Fin (N + k) → α) : Fin k → α :=
  fun j => x ⟨N + j, by have := j.isLt; omega⟩

/-- **Closed word.** A word of length `N + k` is closed when its first and last `k`-grams
(its first and last `(ℓ - 1)`-grams, `ℓ = k + 1`) are equal.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3.A. -/
def IsClosedWord (k N : ℕ) (x : Fin (N + k) → α) : Prop :=
  firstNode k N x = lastNode k N x

section Profiles

variable [DecidableEq α]

/-- **ℓ-gram profile vector.** The entry of the profile vector `p(x;q,ℓ)` of a word `x` of
length `N + k` at a `(k + 1)`-gram `w` is the number of positions `i < N` at which `w` occurs as
the `ℓ`-gram of `x`, `ℓ = k + 1`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 2. -/
def profile (k N : ℕ) (x : Fin (N + k) → α) (w : Fin (k + 1) → α) : ℕ :=
  (univ.filter fun i : Fin N => gram k N x i = w).card

/-- **Words with all ℓ-grams allowed.** A word `x` of length `N + k` has all its
`(k + 1)`-grams in `S` when the `ℓ`-gram of `x` at every position `i < N` belongs to `S`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 2. -/
def AllGramsIn (S : Finset (Fin (k + 1) → α)) (N : ℕ) (x : Fin (N + k) → α) : Prop :=
  ∀ i, gram k N x i ∈ S

/-- **Restricted profile vector.** The profile `p(x;S)` of a word `x` of length `N + k`
restricted to a set `S` of `(k + 1)`-grams: the integer vector indexed by `S` whose entry at
`s ∈ S` is the number of positions `i < N` at which `s` is the `ℓ`-gram of `x`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 2. -/
def restrictedProfile (S : Finset (Fin (k + 1) → α)) (N : ℕ) (x : Fin (N + k) → α) : S → ℤ :=
  fun s => profile k N x s

/-- **Attainable restricted profiles.** The set `p𝓠(n;S)` of restricted profiles `p(x;S)` of
the words `x` of length `n = N + k` all of whose `(k + 1)`-grams lie in `S`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 2. -/
def profiles (S : Finset (Fin (k + 1) → α)) (N : ℕ) : Set (S → ℤ) :=
  {p | ∃ x : Fin (N + k) → α, AllGramsIn S N x ∧ restrictedProfile S N x = p}

/-- **Attainable restricted profiles of closed words.** The set `p𝓠̄(n;S)` of restricted
profiles `p(x;S)` of the closed words `x` of length `n = N + k` all of whose `(k + 1)`-grams lie
in `S`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3.A. -/
def closedProfiles (S : Finset (Fin (k + 1) → α)) (N : ℕ) : Set (S → ℤ) :=
  {p | ∃ x : Fin (N + k) → α, AllGramsIn S N x ∧ IsClosedWord k N x ∧
    restrictedProfile S N x = p}

/-- **Restricted profiles of words with a prescribed first node.** The set `p𝓠(n;S,z → *)` of
restricted profiles of the words `x` of length `n = N + k` all of whose `(k + 1)`-grams lie in
`S` and whose first `k`-gram is `z`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Corollary 3.4. -/
def profilesFrom (S : Finset (Fin (k + 1) → α)) (N : ℕ) (z : Fin k → α) : Set (S → ℤ) :=
  {p | ∃ x : Fin (N + k) → α, AllGramsIn S N x ∧ firstNode k N x = z ∧
    restrictedProfile S N x = p}

/-- **Restricted profiles of words with a prescribed last node.** The set `p𝓠(n;S,* → z')` of
restricted profiles of the words `x` of length `n = N + k` all of whose `(k + 1)`-grams lie in
`S` and whose last `k`-gram is `z'`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Corollary 3.4. -/
def profilesTo (S : Finset (Fin (k + 1) → α)) (N : ℕ) (z' : Fin k → α) : Set (S → ℤ) :=
  {p | ∃ x : Fin (N + k) → α, AllGramsIn S N x ∧ lastNode k N x = z' ∧
    restrictedProfile S N x = p}

/-- **Restricted profiles of words with prescribed first and last nodes.** The set
`p𝓠(n;S,z → z')` of restricted profiles of the words `x` of length `n = N + k` all of whose
`(k + 1)`-grams lie in `S`, whose first `k`-gram is `z` and whose last `k`-gram is `z'`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Corollary 3.4. -/
def profilesFromTo (S : Finset (Fin (k + 1) → α)) (N : ℕ) (z z' : Fin k → α) : Set (S → ℤ) :=
  {p | ∃ x : Fin (N + k) → α, AllGramsIn S N x ∧ firstNode k N x = z ∧
    lastNode k N x = z' ∧ restrictedProfile S N x = p}

/-- **Classes of words with equal profiles.** The set `𝓠(n;S)`: the words of length
`n = N + k` all of whose `(k + 1)`-grams lie in `S`, modulo the relation of having equal
restricted profiles.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 2. -/
def ProfileClass (S : Finset (Fin (k + 1) → α)) (N : ℕ) : Type _ :=
  Quotient (Setoid.ker fun x : {x : Fin (N + k) → α // AllGramsIn S N x} =>
    restrictedProfile S N x.1)

/-- **Nodes of the restricted de Bruijn graph.** The node set `V(S)` of `D(S)`: the set of the
prefixes `Fin.init s` and the suffixes `Fin.tail s` of the elements `s ∈ S`, which are `k`-grams,
that is, `(ℓ - 1)`-grams for `ℓ = k + 1`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3. -/
def nodes (S : Finset (Fin (k + 1) → α)) : Finset (Fin k → α) :=
  S.image (fun s => Fin.init s) ∪ S.image (fun s => Fin.tail s)

/-- **Arcs of the restricted de Bruijn graph.** `Arc S z z'` holds when some `s ∈ S` has
prefix `Fin.init s = z` and suffix `Fin.tail s = z'`: each `s ∈ S` is an arc of `D(S)` from
`Fin.init s` to `Fin.tail s`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3. -/
def Arc (S : Finset (Fin (k + 1) → α)) (z z' : Fin k → α) : Prop :=
  ∃ s ∈ S, Fin.init s = z ∧ Fin.tail s = z'

/-- **Strongly connected restricted de Bruijn graph.** `D(S)` is strongly connected when for
all nodes `z, z' ∈ V(S)` there is a walk from `z` to `z'` along arcs of `D(S)` (a walk of
length `0` when `z = z'`).

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3. -/
def IsStronglyConnected (S : Finset (Fin (k + 1) → α)) : Prop :=
  ∀ z ∈ nodes S, ∀ z' ∈ nodes S, Relation.ReflTransGen (Arc S) z z'

/-- **Incidence matrix of the restricted de Bruijn graph.** The node–arc matrix `B` of `D(S)`
with rows indexed by `V(S)` and columns by `S`:
`B_{v,s} = [Fin.tail s = v] - [Fin.init s = v]`, where `[P]` is `1` if `P` holds and `0`
otherwise.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3. -/
def incidence (S : Finset (Fin (k + 1) → α)) : Matrix (nodes S) S ℤ :=
  Matrix.of fun v s =>
    (if Fin.tail (s : Fin (k + 1) → α) = v then 1 else 0) -
      (if Fin.init (s : Fin (k + 1) → α) = v then 1 else 0)

/-- **Constraint matrix `A(S)`.** The incidence matrix `B` of `D(S)` with an all-ones row on
top, the top row indexed by `Sum.inl ()`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3.A. -/
def constraintMatrix (S : Finset (Fin (k + 1) → α)) : Matrix (Unit ⊕ nodes S) S ℤ :=
  Matrix.fromRows (Matrix.of fun _ _ => 1) (incidence S)

/-- **Right-hand side `b`.** The vector indexed like the rows of `A(S)` with entry `1` at the
top row and `0` at every node.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3.A. -/
def rhs (S : Finset (Fin (k + 1) → α)) : Unit ⊕ nodes S → ℤ :=
  Sum.elim (fun _ => 1) 0

/-- **The integer point set `𝓕(n;S)`.** The integer vectors `u` indexed by `S` with
`A(S) u = (n - ℓ + 1) b` and `u ≥ 0`, where `n - ℓ + 1 = N`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3.A. -/
def nonnegSolutions (S : Finset (Fin (k + 1) → α)) (N : ℕ) : Set (S → ℤ) :=
  {u | (constraintMatrix S).mulVec u = (N : ℤ) • rhs S ∧ 0 ≤ u}

/-- **The integer point set `𝓔(n;S)`.** The integer vectors `u` indexed by `S` with
`A(S) u = (n - ℓ + 1) b` and every entry positive, where `n - ℓ + 1 = N`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3.A. -/
def posSolutions (S : Finset (Fin (k + 1) → α)) (N : ℕ) : Set (S → ℤ) :=
  {u | (constraintMatrix S).mulVec u = (N : ℤ) • rhs S ∧ ∀ s, 0 < u s}

/-- **Cycle lengths of the restricted de Bruijn graph.** `D(S)` has a cycle of length `m` when
`m ≥ 1` and there are pairwise distinct `k`-grams `c_0, …, c_{m-1}` with an arc from `c_i` to
`c_{i+1}` for every `i`, indices modulo `m`. A loop is a cycle of length `1`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3. -/
def IsCycleLength (S : Finset (Fin (k + 1) → α)) (m : ℕ) : Prop :=
  0 < m ∧ ∃ c : Fin m → Fin k → α, Function.Injective c ∧
    ∀ i, Arc S (c i) (c (finRotate m i))

/-- **Least common multiple of the cycle lengths.** The number `λ`: the least common multiple
of the integers `m ≤ |V(S)|` such that `D(S)` has a cycle of length `m`, and `1` when there is
none (the least common multiple of the empty set).

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Theorem 3.3. -/
noncomputable def cycleLcm (S : Finset (Fin (k + 1) → α)) : ℕ := by
  classical
  exact ((range ((nodes S).card + 1)).filter (IsCycleLength S)).lcm id

end Profiles

/-- **Quasipolynomial of given degree and period.** A function `f : ℕ → ℚ` agrees, for all
`n ≥ n₀`, with a quasipolynomial of degree `d` and period `p`: there are polynomials
`P_0, …, P_{p-1}` over `ℚ`, each of degree at most `d` and at least one of degree exactly `d`,
with `f n = P_{n mod p}(n)` for every `n ≥ n₀`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3.A, following M. Beck and S. Robins, "Computing the Continuous
Discretely", Springer (2007). -/
def IsQuasiPolynomial (f : ℕ → ℚ) (d p n₀ : ℕ) : Prop :=
  ∃ P : ℕ → Polynomial ℚ, (∀ r < p, Polynomial.degree (P r) ≤ d) ∧
    (∃ r < p, Polynomial.degree (P r) = d) ∧
    ∀ n, n₀ ≤ n → f n = Polynomial.eval (n : ℚ) (P (n % p))

/-- **The order symbol `Θ'`.** For a fixed gram length `ℓ`, `f(n) = Θ'(g(n))` when
`f(n) = O(g(n))` as `n → ∞` and there are a positive integer `λ` and a constant `c > 0` with
`f(n) ≥ c g(n)` for all sufficiently large `n` such that `λ` divides `n - ℓ + 1`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3.A. -/
def IsThetaPrime (ℓ : ℕ) (f g : ℕ → ℝ) : Prop :=
  Asymptotics.IsBigO Filter.atTop f g ∧
    ∃ L : ℕ, 0 < L ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, L ∣ n - ℓ + 1 → c * g n ≤ f n

/-! ### Walks of arcs in a finite multidigraph -/

section Walks

variable {E V : Type*}

private def IsWalk (src tgt : E → V) : V → V → List E → Prop
  | a, b, [] => a = b
  | a, b, e :: l => src e = a ∧ IsWalk src tgt (tgt e) b l

private theorem isWalk_nil {src tgt : E → V} {a b : V} :
    IsWalk src tgt a b [] ↔ a = b := Iff.rfl

private theorem isWalk_cons {src tgt : E → V} {a b : V} {e : E} {l : List E} :
    IsWalk src tgt a b (e :: l) ↔ src e = a ∧ IsWalk src tgt (tgt e) b l := Iff.rfl

private theorem isWalk_append {src tgt : E → V} :
    ∀ {a b : V} {l₁ l₂ : List E},
      IsWalk src tgt a b (l₁ ++ l₂) ↔ ∃ m, IsWalk src tgt a m l₁ ∧ IsWalk src tgt m b l₂
  | a, b, [], l₂ => by
    rw [List.nil_append]
    exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨m, hm, h⟩ => (isWalk_nil.1 hm) ▸ h⟩
  | a, b, e :: l₁, l₂ => by
    rw [List.cons_append, isWalk_cons, isWalk_append]
    exact ⟨fun ⟨h, m, h1, h2⟩ => ⟨m, ⟨h, h1⟩, h2⟩, fun ⟨m, ⟨h, h1⟩, h2⟩ => ⟨h, m, h1, h2⟩⟩

private theorem isWalk_balance [DecidableEq V] {src tgt : E → V} :
    ∀ {a b : V} {l : List E}, IsWalk src tgt a b l → ∀ v : V,
      l.countP (fun e => decide (src e = v)) + (if v = b then 1 else 0) =
        l.countP (fun e => decide (tgt e = v)) + (if v = a then 1 else 0)
  | a, b, [], h, v => by
    rw [isWalk_nil] at h
    subst h
    simp
  | a, b, e :: l, h, v => by
    rw [isWalk_cons] at h
    have ih := isWalk_balance h.2 v
    rw [List.countP_cons, List.countP_cons]
    obtain ⟨rfl, -⟩ := h
    split_ifs at ih ⊢ <;> simp_all

private theorem countP_eq_sum_count [Fintype E] [DecidableEq E] (P : E → Prop)
    [DecidablePred P] (l : List E) :
    l.countP (fun e => decide (P e)) = ∑ e ∈ univ.filter P, l.count e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, ih]
    simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq]
    simp

private theorem length_eq_sum_count [Fintype E] [DecidableEq E] (l : List E) :
    l.length = ∑ e, l.count e := by
  have := countP_eq_sum_count (fun _ : E => True) l
  simpa using this

private theorem exists_out_arc [Fintype E] [DecidableEq E] [DecidableEq V] {src tgt : E → V}
    (u : E → ℕ)
    (hbal : ∀ v, ∑ e ∈ univ.filter (fun e => src e = v), u e =
      ∑ e ∈ univ.filter (fun e => tgt e = v), u e)
    {a b : V} {l : List E} (hl : IsWalk src tgt a b l) (hab : a ≠ b)
    (hle : ∀ e, l.count e ≤ u e) : ∃ e, src e = b ∧ l.count e < u e := by
  by_contra h
  simp only [not_exists, not_and, not_lt] at h
  have h1 : ∑ e ∈ univ.filter (fun e => src e = b), u e ≤
      ∑ e ∈ univ.filter (fun e => src e = b), l.count e :=
    sum_le_sum fun e he => h e (mem_filter.1 he).2
  have h2 : ∑ e ∈ univ.filter (fun e => tgt e = b), l.count e ≤
      ∑ e ∈ univ.filter (fun e => tgt e = b), u e :=
    sum_le_sum fun e _ => hle e
  have hb := isWalk_balance hl b
  rw [countP_eq_sum_count (fun e => src e = b), countP_eq_sum_count (fun e => tgt e = b)] at hb
  simp only [ite_true, Ne.symm hab, ite_false] at hb
  have := hbal b
  omega

private theorem extend_to_closed [Fintype E] [DecidableEq E] [DecidableEq V] {src tgt : E → V}
    (u : E → ℕ)
    (hbal : ∀ v, ∑ e ∈ univ.filter (fun e => src e = v), u e =
      ∑ e ∈ univ.filter (fun e => tgt e = v), u e) (a : V) :
    ∀ (m : ℕ) (b : V) (l : List E), ∑ e, (u e - l.count e) = m → IsWalk src tgt a b l →
      (∀ e, l.count e ≤ u e) → a ≠ b →
      ∃ Q : List E, IsWalk src tgt a a (l ++ Q) ∧ ∀ e, (l ++ Q).count e ≤ u e := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro b l hm hl hle hab
  obtain ⟨e, he, hlt⟩ := exists_out_arc u hbal hl hab hle
  have hl' : IsWalk src tgt a (tgt e) (l ++ [e]) := isWalk_append.2 ⟨b, hl, he, rfl⟩
  have hc : ∀ e', (l ++ [e]).count e' = l.count e' + if e = e' then 1 else 0 := by
    intro e'
    simp [List.count_append, List.count_cons]
  have hle' : ∀ e', (l ++ [e]).count e' ≤ u e' := by
    intro e'
    rw [hc]
    split_ifs with h
    · subst h; omega
    · simpa using hle e'
  have hlt' : ∑ e', (u e' - (l ++ [e]).count e') < m := by
    rw [← hm]
    apply Finset.sum_lt_sum
    · intro e' _
      rw [hc]
      omega
    · exact ⟨e, mem_univ _, by rw [hc]; simp only [ite_true]; omega⟩
  by_cases hta : tgt e = a
  · exact ⟨[e], by rwa [hta] at hl', hle'⟩
  · obtain ⟨Q, hQ, hQle⟩ := ih _ hlt' (tgt e) (l ++ [e]) rfl hl' hle' (Ne.symm hta)
    exact ⟨e :: Q, by simpa [List.append_assoc] using hQ,
      by simpa [List.append_assoc] using hQle⟩

private theorem exists_extendable [DecidableEq E] {src tgt : E → V} (u : E → ℕ)
    (hpos : ∀ e, 0 < u e) {a : V} {T : List E} (hT : IsWalk src tgt a a T) {x : V}
    (hx : Relation.ReflTransGen (fun y x => ∃ f, src f = y ∧ tgt f = x) a x) :
    (∃ l₁ l₂, T = l₁ ++ l₂ ∧ IsWalk src tgt a x l₁ ∧ IsWalk src tgt x a l₂) ∨
      ∃ e, T.count e < u e ∧ ∃ l₁ l₂, T = l₁ ++ l₂ ∧ IsWalk src tgt a (src e) l₁ ∧
        IsWalk src tgt (src e) a l₂ := by
  induction hx with
  | refl => exact Or.inl ⟨[], T, rfl, rfl, hT⟩
  | tail _ hyx ih =>
    obtain ⟨f, rfl, rfl⟩ := hyx
    rcases ih with ⟨l₁, l₂, hT', h1, h2⟩ | h
    · by_cases hf : T.count f < u f
      · exact Or.inr ⟨f, hf, l₁, l₂, hT', h1, h2⟩
      · left
        have hmem : f ∈ T := List.count_pos_iff.1 (by have := hpos f; omega)
        obtain ⟨s, t, rfl⟩ := List.mem_iff_append.1 hmem
        obtain ⟨m, hs, h'⟩ := isWalk_append.1 hT
        rw [isWalk_cons] at h'
        exact ⟨s ++ [f], t, by simp, isWalk_append.2 ⟨m, hs, h'.1, rfl⟩, h'.2⟩
    · exact Or.inr h

private theorem exists_euler [Fintype E] [DecidableEq E] [DecidableEq V] {src tgt : E → V}
    (u : E → ℕ) (hpos : ∀ e, 0 < u e)
    (hbal : ∀ v, ∑ e ∈ univ.filter (fun e => src e = v), u e =
      ∑ e ∈ univ.filter (fun e => tgt e = v), u e)
    (hconn : ∀ e e' : E,
      Relation.ReflTransGen (fun y x => ∃ f, src f = y ∧ tgt f = x) (src e) (src e')) :
    ∀ (m : ℕ) (a : V) (T : List E), ∑ e, (u e - T.count e) = m → IsWalk src tgt a a T →
      (∀ e, T.count e ≤ u e) → (∃ e₀, src e₀ = a) →
      ∃ b T', IsWalk src tgt b b T' ∧ ∀ e, T'.count e = u e := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a T hm hT hle ⟨e₁, he₁⟩
  by_cases hall : ∀ e, T.count e = u e
  · exact ⟨a, T, hT, hall⟩
  simp only [not_forall] at hall
  obtain ⟨e₀, he₀⟩ := hall
  have hlt₀ : T.count e₀ < u e₀ := lt_of_le_of_ne (hle e₀) he₀
  have hreach := hconn e₁ e₀
  rw [he₁] at hreach
  obtain ⟨e, hlt, l₁, l₂, rfl, h1, h2⟩ : ∃ e, T.count e < u e ∧ ∃ l₁ l₂, T = l₁ ++ l₂ ∧
      IsWalk src tgt a (src e) l₁ ∧ IsWalk src tgt (src e) a l₂ := by
    rcases exists_extendable u hpos hT hreach with h | h
    · exact ⟨e₀, hlt₀, h⟩
    · exact h
  have hR : IsWalk src tgt (src e) (tgt e) (l₂ ++ l₁ ++ [e]) :=
    isWalk_append.2 ⟨src e, isWalk_append.2 ⟨a, h2, h1⟩, rfl, rfl⟩
  have hc : ∀ e', (l₂ ++ l₁ ++ [e]).count e' = (l₁ ++ l₂).count e' + if e = e' then 1 else 0 := by
    intro e'
    simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  have hle' : ∀ e', (l₂ ++ l₁ ++ [e]).count e' ≤ u e' := by
    intro e'
    rw [hc]
    split_ifs with h
    · subst h; omega
    · simpa using hle e'
  have hmeas : ∑ e', (u e' - (l₂ ++ l₁ ++ [e]).count e') < m := by
    rw [← hm]
    apply Finset.sum_lt_sum
    · intro e' _
      rw [hc]
      omega
    · exact ⟨e, mem_univ _, by rw [hc]; simp only [ite_true]; omega⟩
  by_cases hte : tgt e = src e
  · exact ih _ hmeas (src e) _ rfl (by rwa [hte] at hR) hle' ⟨e, rfl⟩
  · obtain ⟨Q, hQ, hQle⟩ := extend_to_closed u hbal (src e) _ (tgt e) (l₂ ++ l₁ ++ [e]) rfl hR
      hle' (Ne.symm hte)
    have hmeas2 : ∑ e', (u e' - (l₂ ++ l₁ ++ [e] ++ Q).count e') < m :=
      lt_of_le_of_lt (sum_le_sum fun e' _ => by rw [List.count_append]; omega) hmeas
    exact ih _ hmeas2 (src e) _ rfl hQ hQle ⟨e, rfl⟩

private theorem isWalk_getElem {src tgt : E → V} :
    ∀ {a b : V} {l : List E}, IsWalk src tgt a b l →
      ∀ i (h : i + 1 < l.length), tgt l[i] = src l[i + 1]
  | _, _, [], _, i, h => by simp at h
  | a, b, e :: l, hl, i, h => by
    rw [isWalk_cons] at hl
    cases i with
    | zero =>
      cases l with
      | nil => simp at h
      | cons f l =>
        rw [isWalk_cons] at hl
        exact hl.2.1.symm
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact isWalk_getElem hl.2 i (by simp at h; omega)

private theorem isWalk_head {src tgt : E → V} {a b : V} {l : List E}
    (hl : IsWalk src tgt a b l) (h : 0 < l.length) : src l[0] = a := by
  cases l with
  | nil => simp at h
  | cons e l => exact hl.1

private theorem isWalk_last {src tgt : E → V} :
    ∀ {a b : V} {l : List E}, IsWalk src tgt a b l → ∀ h : 0 < l.length,
      tgt l[l.length - 1] = b
  | _, _, [], _, h => by simp at h
  | a, b, e :: l, hl, _ => by
    rw [isWalk_cons] at hl
    cases l with
    | nil => exact isWalk_nil.1 hl.2
    | cons f l =>
      have := isWalk_last hl.2 (by simp)
      simpa using this

end Walks

/-! ### Profiles and the integer point sets -/

section Results

variable [DecidableEq α]

private theorem card_filter_get {β : Type*} [DecidableEq β] (l : List β) (b : β) :
    (univ.filter fun i : Fin l.length => l[i] = b).card = l.count b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.count_cons, ← ih]
    simp only [List.length_cons]
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    simp only [beq_iff_eq]
    rw [add_comm]
    exact congrArg₂ _ rfl (if_congr Iff.rfl rfl rfl)

/-- **The entries of a profile vector sum to `n - ℓ + 1`.** For a word `x` of length `N + k`
over a finite alphabet `α` with decidable equality, the entries of its `(k + 1)`-gram profile vector
sum to `N = n - ℓ + 1`, the number of `ℓ`-gram positions, where `n = N + k` and `ℓ = k + 1`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 2. -/
theorem sum_profile [Fintype α] (N : ℕ) (x : Fin (N + k) → α) :
    ∑ w, profile k N x w = N := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N)))
    (f := gram k N x) (t := univ) (fun _ _ => mem_univ _)
  simpa [profile] using h.symm

/-- **Profile classes are counted by profile vectors.** For a set `S` of `(k + 1)`-grams over an
alphabet `α` with decidable equality and every `N`, the number of classes `𝓠(n;S)` of words of
length `n = N + k` with all `ℓ`-grams in `S` under equality of restricted profiles equals the
number `|p𝓠(n;S)|` of attainable restricted profiles.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 2. -/
theorem card_profileClass (S : Finset (Fin (k + 1) → α)) (N : ℕ) :
    Nat.card (ProfileClass S N) = (profiles S N).ncard := by
  unfold ProfileClass
  rw [Nat.card_congr (Setoid.quotientKerEquivRange _), Nat.card_coe_set_eq]
  congr 1
  ext p
  simp only [Set.mem_range, Subtype.exists, profiles, Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩⟩

private theorem sum_ite_profile (S : Finset (Fin (k + 1) → α)) {N : ℕ} {x : Fin (N + k) → α}
    (hx : AllGramsIn S N x) (P : (Fin (k + 1) → α) → Prop) [DecidablePred P] :
    ∑ s : S, (if P s then (profile k N x s : ℤ) else 0) =
      ((univ.filter fun i : Fin N => P (gram k N x i)).card : ℤ) := by
  rw [Finset.sum_coe_sort S (fun s => if P s then (profile k N x s : ℤ) else 0)]
  rw [← Finset.sum_filter]
  rw [Finset.card_eq_sum_card_fiberwise (f := gram k N x) (t := S.filter P)
    (fun i hi => mem_filter.2 ⟨hx i, (mem_filter.1 hi).2⟩)]
  push_cast
  refine Finset.sum_congr rfl fun s hs => ?_
  unfold profile
  congr 2
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ (mem_filter.1 hs).2, h⟩, And.right⟩

/-- **The entries of a restricted profile sum to `n - ℓ + 1`.** For a set `S` of
`(k + 1)`-grams over an alphabet `α` with decidable equality and a word `x` of length `N + k` all
of whose `ℓ`-grams lie in `S`, the entries of the restricted profile `p(x;S)` sum to
`N = n - ℓ + 1`, where `n = N + k` and `ℓ = k + 1`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 2. -/
theorem sum_restrictedProfile (S : Finset (Fin (k + 1) → α)) {N : ℕ} {x : Fin (N + k) → α}
    (hx : AllGramsIn S N x) : ∑ s : S, restrictedProfile S N x s = N := by
  have h := sum_ite_profile S hx (fun _ => True)
  simp only [ite_true, Finset.filter_true, card_univ, Fintype.card_fin] at h
  simpa [restrictedProfile] using h

omit [DecidableEq α] in
private theorem closed_periodic {N : ℕ} (hN : 0 < N) {x : Fin (N + k) → α}
    (hx : IsClosedWord k N x) :
    ∀ i (hi : i < N + k), x ⟨i, hi⟩ = x ⟨i % N, by have := Nat.mod_lt i hN; omega⟩ := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  by_cases h : i < N
  · simp [Nat.mod_eq_of_lt h]
  · obtain ⟨j, rfl⟩ : ∃ j, i = N + j := ⟨i - N, by omega⟩
    have hj : j < k := by omega
    have := congrFun hx ⟨j, hj⟩
    simp only [firstNode, lastNode] at this
    rw [← this, ih j (by omega) (by omega)]
    simp [Nat.add_mod_left]

/-- **Profiles of closed words satisfy flow conservation.** Let `S` be a set of `(k + 1)`-grams
over an alphabet `α` with decidable equality and let `N` be a natural number. The restricted
profile of every closed word of length `n = N + k` all of whose `ℓ`-grams lie in `S` belongs to
`𝓕(n;S)`: it is nonnegative, its entries sum to `n - ℓ + 1 = N`, and it satisfies the flow
conservation equations `B u = 0`, that is, `p𝓠̄(n;S) ⊆ 𝓕(n;S)`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3.A. -/
theorem closedProfiles_subset_nonnegSolutions (S : Finset (Fin (k + 1) → α)) (N : ℕ) :
    closedProfiles S N ⊆ nonnegSolutions S N := by
  rintro _ ⟨x, hx, hcl, rfl⟩
  refine ⟨?_, fun s => by simp [restrictedProfile]⟩
  rw [constraintMatrix, Matrix.fromRows_mulVec]
  funext r
  rcases r with ⟨⟩ | v
  · have h := sum_ite_profile S hx (fun _ => True)
    simp only [ite_true, Finset.filter_true, card_univ, Fintype.card_fin] at h
    simpa [Matrix.mulVec, dotProduct, rhs, restrictedProfile] using h
  · have ht := sum_ite_profile S hx (fun s => Fin.tail s = v.1)
    have hi := sum_ite_profile S hx (fun s => Fin.init s = v.1)
    have hmv : (incidence S).mulVec (restrictedProfile S N x) v =
        ∑ s : S, (if Fin.tail (s : Fin (k + 1) → α) = v.1 then (profile k N x s : ℤ) else 0) -
          ∑ s : S, (if Fin.init (s : Fin (k + 1) → α) = v.1 then (profile k N x s : ℤ) else 0) := by
      simp only [Matrix.mulVec, dotProduct, incidence, Matrix.of_apply, sub_mul, ite_mul,
        one_mul, zero_mul, Finset.sum_sub_distrib, restrictedProfile]
    simp only [Sum.elim_inr, rhs, Pi.smul_apply, Pi.zero_apply, smul_zero]
    rw [hmv, ht, hi, sub_eq_zero]
    congr 1
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · let g : ℕ → Fin k → α := fun i j => x ⟨(i + j) % N, by
        have := Nat.mod_lt (i + j) hN; omega⟩
      have hgi : ∀ i : Fin N, Fin.init (gram k N x i) = g i := by
        intro i; funext j
        simp only [Fin.init, gram, g, Fin.val_castSucc]
        exact closed_periodic hN hcl _ _
      have hgt : ∀ i : Fin N, Fin.tail (gram k N x i) = g (i + 1) := by
        intro i; funext j
        simp only [Fin.tail, gram, g, Fin.val_succ]
        rw [closed_periodic hN hcl _ _]
        simp only [show (i : ℕ) + ((j : ℕ) + 1) = i + 1 + j by omega]
      simp only [hgi, hgt, Finset.card_filter]
      rw [Fin.sum_univ_eq_sum_range (fun i => if g (i + 1) = v.1 then 1 else 0),
        Fin.sum_univ_eq_sum_range (fun i => if g i = v.1 then 1 else 0)]
      have hgN : g N = g 0 := by funext j; simp [g]
      have h1 := Finset.sum_range_succ (fun i => if g i = v.1 then 1 else 0) N
      have h2 := Finset.sum_range_succ' (fun i => if g i = v.1 then 1 else 0) N
      rw [hgN] at h1
      omega

/-- **Eulerian realization.** Let `S` be a set of `(k + 1)`-grams over an alphabet `α` with
decidable equality whose restricted de Bruijn graph `D(S)` is strongly connected, and let
`N > 0`, so that the word length `n = N + k` satisfies `n ≥ ℓ = k + 1`. Then every integer vector
`u ∈ 𝓔(n;S)` (positive entries, `A(S) u = (n - ℓ + 1) b`) is the restricted profile of a closed
word of length `n` all of whose `ℓ`-grams lie in `S`, that is, `𝓔(n;S) ⊆ p𝓠̄(n;S)`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Lemma 3.2. -/
theorem posSolutions_subset_closedProfiles (S : Finset (Fin (k + 1) → α))
    (hS : IsStronglyConnected S) {N : ℕ} (hN : 0 < N) :
    posSolutions S N ⊆ closedProfiles S N := by
  rintro u ⟨hAu, hpos⟩
  rw [constraintMatrix, Matrix.fromRows_mulVec] at hAu
  have htot : ∑ s : S, u s = N := by
    have := congrFun hAu (Sum.inl ())
    simpa [rhs, Matrix.mulVec, dotProduct] using this
  have hflow : ∀ v ∈ nodes S,
      ∑ s : S, (if Fin.tail (s : Fin (k + 1) → α) = v then u s else 0) =
        ∑ s : S, (if Fin.init (s : Fin (k + 1) → α) = v then u s else 0) := by
    intro v hv
    have := congrFun hAu (Sum.inr ⟨v, hv⟩)
    simp only [Sum.elim_inr, rhs, Pi.smul_apply,
      Pi.zero_apply, smul_zero, Matrix.mulVec, dotProduct, incidence, Matrix.of_apply, sub_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib] at this
    linarith
  let src : S → Fin k → α := fun s => Fin.init (s : Fin (k + 1) → α)
  let tgt : S → Fin k → α := fun s => Fin.tail (s : Fin (k + 1) → α)
  let u' : S → ℕ := fun s => (u s).toNat
  have hu' : ∀ s, (u' s : ℤ) = u s := fun s => Int.toNat_of_nonneg (hpos s).le
  have hpos' : ∀ s, 0 < u' s := fun s => by have := hpos s; simp only [u']; omega
  have hbal : ∀ v, ∑ e ∈ univ.filter (fun e => src e = v), u' e =
      ∑ e ∈ univ.filter (fun e => tgt e = v), u' e := by
    intro v
    by_cases hv : v ∈ nodes S
    · have := hflow v hv
      rw [← Finset.sum_filter, ← Finset.sum_filter] at this
      have h : ((∑ e ∈ univ.filter (fun e => src e = v), u' e : ℕ) : ℤ) =
          ((∑ e ∈ univ.filter (fun e => tgt e = v), u' e : ℕ) : ℤ) := by
        push_cast
        simp only [hu']
        exact this.symm
      exact_mod_cast h
    · have h1 : univ.filter (fun e : S => src e = v) = ∅ := by
        ext s
        simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        exact hv (h ▸ mem_union_left _ (mem_image_of_mem _ s.2))
      have h2 : univ.filter (fun e : S => tgt e = v) = ∅ := by
        ext s
        simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        exact hv (h ▸ mem_union_right _ (mem_image_of_mem _ s.2))
      rw [h1, h2]
  obtain ⟨e₁⟩ : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Finset.univ_eq_empty] at htot
    omega
  have hconn : ∀ e e' : S,
      Relation.ReflTransGen (fun y x => ∃ f, src f = y ∧ tgt f = x) (src e) (src e') := by
    intro e e'
    have key : ∀ y z, Relation.ReflTransGen (Arc S) y z →
        Relation.ReflTransGen (fun y x => ∃ f, src f = y ∧ tgt f = x) y z := by
      intro y z h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih =>
        obtain ⟨s, hs, h1, h2⟩ := hab
        exact ih.tail ⟨⟨s, hs⟩, h1, h2⟩
    exact key _ _ (hS _ (mem_union_left _ (mem_image_of_mem _ e.2)) _
      (mem_union_left _ (mem_image_of_mem _ e'.2)))
  obtain ⟨b, T, hT, hcount⟩ := exists_euler u' hpos' hbal hconn _ (src e₁) [] rfl rfl
    (by simp) ⟨e₁, rfl⟩
  have hlen : T.length = N := by
    have h1 := length_eq_sum_count T
    simp only [hcount] at h1
    have : ((∑ e, u' e : ℕ) : ℤ) = N := by
      push_cast
      simp only [hu']
      exact htot
    rw [h1]
    exact_mod_cast this
  subst hlen
  have hT0 : 0 < T.length := hN
  let w : ℕ → Fin (k + 1) → α := fun i => (T[i % T.length]'(Nat.mod_lt _ hT0)).1
  have hw_mod : ∀ i, w (i % T.length) = w i := fun i => by simp [w]
  have hw_succ : ∀ i, Fin.tail (w i) = Fin.init (w (i + 1)) := by
    intro i
    have hr := Nat.mod_lt i hT0
    by_cases h : i % T.length + 1 < T.length
    · have he : (i + 1) % T.length = i % T.length + 1 := by
        rw [← Nat.mod_add_mod]
        exact Nat.mod_eq_of_lt h
      have := isWalk_getElem hT (i % T.length) h
      simp only [w, he]
      exact this
    · have he : (i + 1) % T.length = 0 := by
        have h1 : i % T.length + 1 = T.length := by omega
        rw [← Nat.mod_add_mod, h1, Nat.mod_self]
      have hl := isWalk_last hT hT0
      have hh := isWalk_head hT hT0
      have hi : i % T.length = T.length - 1 := by omega
      simp only [w, he, hi]
      exact hl.trans hh.symm
  have hw_letter : ∀ j (hj : j < k + 1) i, w (i + j) 0 = w i ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro _ i; rfl
    | succ j ih =>
      intro hj i
      have h1 := congrFun (hw_succ i) ⟨j, by omega⟩
      simp only [Fin.tail, Fin.init] at h1
      have h2 := ih (by omega) (i + 1)
      rw [show i + (j + 1) = i + 1 + j by omega, h2]
      have e1 : (Fin.succ ⟨j, (by omega : j < k)⟩ : Fin (k + 1)) = ⟨j + 1, hj⟩ := rfl
      have e2 : (Fin.castSucc ⟨j, (by omega : j < k)⟩ : Fin (k + 1)) = ⟨j, by omega⟩ := rfl
      rw [e1, e2] at h1
      exact h1.symm
  have hgram : ∀ i : Fin T.length, gram k T.length (fun i => w i 0) i = w i := by
    intro i
    funext j
    exact hw_letter j j.isLt i
  refine ⟨fun i => w i 0, fun i => ?_, ?_, ?_⟩
  · rw [hgram]
    exact (T[i % T.length]'(Nat.mod_lt _ hT0)).2
  · funext j
    simp only [firstNode, lastNode]
    rw [← hw_mod (T.length + j), Nat.add_mod_left, hw_mod]
  · funext s
    simp only [restrictedProfile, profile, hgram]
    have hfilt : (univ.filter fun i : Fin T.length => w i = s) =
        univ.filter fun i : Fin T.length => T[i] = s := by
      ext i
      simp only [mem_filter, mem_univ, true_and, w, Nat.mod_eq_of_lt i.isLt]
      exact Subtype.ext_iff.symm
    rw [hfilt, card_filter_get, hcount, hu']

/-- **Cycles have at most `|V(S)|` nodes.** For a set `S` of `(k + 1)`-grams over an alphabet
`α` with decidable equality, if `D(S)` has a cycle of length `m`, then `m ≤ |V(S)|`; so
`cycleLcm S` is the least common multiple of all cycle lengths of `D(S)`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3. -/
theorem IsCycleLength.le_card_nodes {S : Finset (Fin (k + 1) → α)} {m : ℕ}
    (h : IsCycleLength S m) : m ≤ (nodes S).card := by
  obtain ⟨-, c, hc, harc⟩ := h
  have hmem : ∀ i, c i ∈ nodes S := by
    intro i
    obtain ⟨s, hs, h1, -⟩ := harc i
    exact h1 ▸ mem_union_left _ (mem_image_of_mem _ hs)
  calc m = (univ.image c).card := by
        rw [card_image_of_injective _ hc, card_univ, Fintype.card_fin]
    _ ≤ (nodes S).card := card_le_card fun z hz => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 hz
        exact hmem i

/-- **The de Bruijn graph is strongly connected.** For the set `S` of all `(k + 1)`-grams over a
finite alphabet `α` with decidable equality, any two `k`-grams `z` and `z'` are joined by a walk
in `D(S)` (shifting in the letters of `z'` one at a time), so `D(S)` is strongly connected.

Source: N. G. de Bruijn, "A combinatorial problem", Proc. Koninklijke Nederlandse Akademie van
Wetenschappen 49 (1946) 758–764; H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA
Sequence Profiles", arXiv:1502.00517 (2015), Proposition 3.1. -/
theorem isStronglyConnected_univ [Fintype α] :
    IsStronglyConnected (univ : Finset (Fin (k + 1) → α)) := by
  intro z _ z' _
  let v : ℕ → Fin k → α := fun t j =>
    if h : j + t < k then z ⟨j + t, h⟩ else
      z' ⟨(j + t - k) % k, Nat.mod_lt _ (by have := j.isLt; omega)⟩
  have hstep : ∀ t, t < k → Arc univ (v t) (v (t + 1)) := by
    intro t ht
    refine ⟨fun i => if h : i + t < k then z ⟨i + t, h⟩ else
      z' ⟨i + t - k, by have := i.isLt; omega⟩, mem_univ _, ?_, ?_⟩
    · funext j
      simp only [Fin.init, v, Fin.val_castSucc]
      split_ifs with h
      · rfl
      · congr 1
        simp only [Fin.mk.injEq]
        rw [Nat.mod_eq_of_lt (by omega)]
    · funext j
      simp only [Fin.tail, v, Fin.val_succ]
      split_ifs with h1 h2 h2
      · congr 1
        simp only [Fin.mk.injEq]
        omega
      · omega
      · omega
      · congr 1
        simp only [Fin.mk.injEq]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
  have hpath : ∀ t, t ≤ k → Relation.ReflTransGen (Arc univ) (v 0) (v t) := by
    intro t
    induction t with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ t ih => intro ht; exact (ih (by omega)).tail (hstep t (by omega))
  have h0 : v 0 = z := by funext j; simp [v]
  have hk : v k = z' := by funext j; simp [v, Nat.mod_eq_of_lt j.isLt]
  simpa [h0, hk] using hpath k le_rfl

/-- **Arcs minus nodes of the de Bruijn graph.** For the set `S` of all `(k + 1)`-grams over a
nonempty finite alphabet `α` with decidable equality and `q = |α|` letters, the node set of
`D(S)` is the set of all `k`-grams, so `|S| - |V(S)| = q ^ (k + 1) - q ^ k`, that is,
`q ^ ℓ - q ^ (ℓ - 1)` for `ℓ = k + 1`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Section 3.A. -/
theorem card_univ_sub_card_nodes_univ [Fintype α] [Nonempty α] :
    (univ : Finset (Fin (k + 1) → α)).card - (nodes (univ : Finset (Fin (k + 1) → α))).card =
      Fintype.card α ^ (k + 1) - Fintype.card α ^ k := by
  have h : nodes (univ : Finset (Fin (k + 1) → α)) = univ := by
    refine eq_univ_of_forall fun z => mem_union_left _ (mem_image.2 ?_)
    obtain ⟨a⟩ := ‹Nonempty α›
    exact ⟨Fin.snoc z a, mem_univ _, by simp⟩
  rw [h, card_univ, card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

end Results

end Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijn
