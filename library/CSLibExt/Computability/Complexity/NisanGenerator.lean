/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn

/-!
# Nisan's generator for read-once branching programs

Nisan's generator with `k` levels maps a seed `(x, h₁, …, hₖ)`, a block `x` of `b` bits and `k`
functions from a pairwise-independent family `H`, to `2 ^ k` blocks of `b` bits. The block at
binary index `β₁…βₖ` applies `h₁, …, hₖ` in turn to `x`, each `hᵢ` exactly when `βᵢ` is `true`.
`nisanBlock` is this recursion for arbitrary functions on any type; `nisanGenerator` packages
it with the family `H` and proves its recursive and closed forms.

## Main definitions

* `nisanBlock k x h β`: the block at index `β` of the recursion with functions `h 0, …, h (k-1)`.
* `nisanGenerator`: Nisan's generator over a nonempty pairwise-independent family `H`.

## References

* N. Nisan, "Pseudorandom Generators for Space-Bounded Computation", Combinatorica 12(4)
  (1992), §3.3 (pp. 454–455).
* S. P. Vadhan, "Pseudorandomness", Foundations and Trends in Theoretical Computer Science
  7(1–3) (2012), §8.2.1 (pp. 291–292).
-/

@[expose] public section

namespace Cslib.NisanGeneratorWanted

abbrev Block (b : ℕ) := Fin b → Bool

abbrev Seed (b : ℕ) (H : Finset (Block b → Block b)) (k : ℕ) :=
  Block b × (Fin k → {h // h ∈ H})

noncomputable def seedInformationLength (b : ℕ) (H : Finset (Block b → Block b))
    (k : ℕ) : ℝ :=
  (b : ℝ) + (k : ℝ) * Real.logb 2 (H.card : ℝ)

/-- **Nisan's recursion.** For functions h₀, …, hₖ₋₁ from a type to itself, a start point x
and a binary index β₀β₁…βₖ₋₁, the block at that index is x when k = 0. With k + 1 functions
h₀, …, hₖ it is the block at index β₁…βₖ of the recursion on h₁, …, hₖ, started at h₀(x) when
β₀ is `true` and at x when β₀ is `false`.

Source: N. Nisan, "Pseudorandom Generators for Space-Bounded Computation", Combinatorica
12(4) (1992), §3.3 (pp. 454–455), defines the generator by this recursion with the hash
functions in reverse order: it splits on the last one, hₖ, which is applied first. The
recursion for arbitrary functions on any type is introduced here. -/
def nisanBlock {α : Type*} : (k : ℕ) → α → (Fin k → α → α) → (Fin k → Bool) → α
  | 0, x, _, _ => x
  | k + 1, x, h, β => nisanBlock k (if β 0 then h 0 x else x) (Fin.tail h) (Fin.tail β)

@[simp]
theorem nisanBlock_zero {α : Type*} (x : α) (h : Fin 0 → α → α) (β : Fin 0 → Bool) :
    nisanBlock 0 x h β = x :=
  rfl

theorem nisanBlock_succ {α : Type*} (k : ℕ) (x : α) (h : Fin (k + 1) → α → α)
    (β : Fin (k + 1) → Bool) :
    nisanBlock (k + 1) x h β =
      nisanBlock k (if β 0 then h 0 x else x) (Fin.tail h) (Fin.tail β) :=
  rfl

/-- **Closed form of Nisan's recursion.** For functions h₀, …, hₖ₋₁ from a type to itself, a
start point x and a binary index β₀β₁…βₖ₋₁, the block of Nisan's recursion at that index is
$h_{k-1}^{\beta_{k-1}}(\cdots h_1^{\beta_1}(h_0^{\beta_0}(x)))$, where each exponent selects the
identity when the bit is `false` and one application when it is `true`: the functions are
applied in turn, each exactly when its bit is `true`.

Source: derived here from the recursion of N. Nisan, "Pseudorandom Generators for
Space-Bounded Computation", Combinatorica 12(4) (1992), §3.3 (pp. 454–455). -/
theorem nisanBlock_eq_foldl {α : Type*} (k : ℕ) (x : α) (h : Fin k → α → α)
    (β : Fin k → Bool) :
    nisanBlock k x h β =
      (List.ofFn fun i : Fin k => (β i, h i)).foldl (fun y p => if p.1 then p.2 y else y) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [nisanBlock_succ, ih, List.ofFn_succ, List.foldl_cons]
    rfl

/-- **Nisan's generator.** Let `X = {0,1}^b` and let `H` be a nonempty finite family of
functions `X → X`. Pairwise independence means that for distinct `x,y` and every `u,v`,
exactly a `1 / |X|²` fraction of the hashes send `(x,y)` to `(u,v)`, as stated by `hpair`.
The generator is the family of maps from seeds `(x,h₁,…,hₖ)` to blocks indexed by
`β₁…βₖ`, with `false` preceding `true` and the first bit selecting the first split.
It is defined by `G₀(x) = x` and
`Gⱼ(x;h₁,…,hⱼ) = Gⱼ₋₁(x;h₂,…,hⱼ) ‖ Gⱼ₋₁(h₁(x);h₂,…,hⱼ)`;
the two halves reuse the same remaining hashes. Equivalently, its block at `β₁…βₖ`
is `hₖ^βₖ(…h₂^β₂(h₁^β₁(x)))`, where each exponent selects identity or one application.
There are `2^k` blocks of `b` bits. The seed's information length is
`seedInformationLength b H k = b + k log₂ |H|`; this convention does not specify a
fixed-width binary encoding when `|H|` is not a power of two. The construction uses
neither the nonemptiness `hH` nor the pairwise independence `hpair`: they record the
source's setting, which its pseudorandomness guarantee needs.

Sources: N. Nisan, "Pseudorandom Generators for Space-Bounded Computation",
Combinatorica 12(4) (1992); S. P. Vadhan, "Pseudorandomness", Foundations and Trends in
Theoretical Computer Science 7(1–3) (2012). -/
def nisanGenerator (b : ℕ) (H : Finset (Block b → Block b))
    (hH : H.Nonempty)
    (hpair : ∀ x y : Block b, x ≠ y → ∀ u v : Block b,
      (H.filter fun h => h x = u ∧ h y = v).card * (2 ^ b) ^ 2 = H.card) :
    {G : (k : ℕ) → Seed b H k → (Fin k → Bool) → Block b //
      (∀ (s : Seed b H 0) (β : Fin 0 → Bool), G 0 s β = s.1) ∧
      (∀ (k : ℕ) (x : Block b) (h : Fin (k + 1) → {f // f ∈ H})
          (bit : Bool) (β : Fin k → Bool),
        G (k + 1) (x, h) (Fin.cons bit β) =
          G k ((if bit then (h 0).val x else x), Fin.tail h) β) ∧
      (∀ (k : ℕ) (x : Block b) (h : Fin k → {f // f ∈ H}) (β : Fin k → Bool),
        G k (x, h) β =
          (List.ofFn fun i : Fin k => (β i, (h i).val)).foldl
            (fun y p => if p.1 then p.2 y else y) x)} := by
  clear hH hpair
  exact ⟨fun k s β => nisanBlock k s.1 (fun i => (s.2 i).val) β,
    fun _ _ => rfl,
    fun k x h bit β => by
      change nisanBlock (k + 1) x (fun i => (h i).val) (Fin.cons bit β) =
        nisanBlock k (if bit then (h 0).val x else x) (fun i => (Fin.tail h i).val) β
      rw [nisanBlock_succ, Fin.cons_zero, Fin.tail_cons]
      rfl,
    fun k x h β => nisanBlock_eq_foldl k x _ β⟩

end Cslib.NisanGeneratorWanted
