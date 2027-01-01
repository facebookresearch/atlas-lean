/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.ModelTheory.Basic

/-!
# Truncated addition and power-of-p divisibility

The first-order structure $I_N$ on $\{0, 1, \dots, N - 1\} \cup \{\infty\}$ with the constants
$0$, $1$ and $\infty$, truncated addition and the relation of being a power-of-$p$ multiple inside
$[1, N/3)$, which is interpreted in truncated polynomial rings over $\mathbb F_p$ in the proof
that the asymptotic theory of the $p$-adic fields is undecidable.

## References

* [K. Kartas, *An undecidability result for the asymptotic theory of $p$-adic
  fields*][kartas2022undecidability]
-/

public section

namespace MathlibExt.ModelTheory.TruncatedPDivisibility

/-- **The operations of $I_N$.** On the set $\{0, 1, \dots, N - 1\} \cup \{\infty\}$, where
$\infty$ is a new element, here `Option (Fin N)` with $k$ as `some k` and $\infty$ as `none`, the
first component of `truncatedPDivisibility p N` is the truncated sum $x \oplus y$: for finite inputs
$x, y$ it equals $x + y$ when $x + y < N$ and $\infty$ when $x + y \ge N$, and it is $\infty$ if
either input is $\infty$. The second component is the relation $x \mid_p y$, which holds exactly
when both inputs are integers in $[1, N/3)$ and $y = p^s x$ for some integer $s \ge 0$; in
particular it is false if either input is $0$ or $\infty$. The definition is stated for all natural
numbers $p$ and $N$; the structure $I_N$ is `truncatedPDivisibilityStructure`.

Source: [K. Kartas, *An undecidability result for the asymptotic theory of $p$-adic fields*
(§3.2.5, pp. 9–10)][kartas2022undecidability], published in Ann. Pure Appl. Logic 174(2) (2023),
article 103203 (not read; unverified). -/
def truncatedPDivisibility (p N : ℕ) :
    (Option (Fin N) → Option (Fin N) → Option (Fin N)) ×
      (Option (Fin N) → Option (Fin N) → Prop) :=
  (fun x y => match x, y with
    | some a, some b => if h : a.val + b.val < N then some ⟨a.val + b.val, h⟩ else none
    | _, _ => none,
   fun x y => ∃ a b : Fin N, x = some a ∧ y = some b ∧ 1 ≤ a.val ∧ 3 * a.val < N ∧
      1 ≤ b.val ∧ 3 * b.val < N ∧ ∃ s : ℕ, b.val = p ^ s * a.val)

/-- **Unfolding the truncated sum.** In $I_N$, for finite $x$ and $y$, $x \oplus y = x + y$ when
$x + y < N$ and $x \oplus y = \infty$ when $x + y \ge N$; if $x$ or $y$ is $\infty$, then
$x \oplus y = \infty$.

Source: derived here. -/
theorem truncatedPDivisibility_fst (p N : ℕ) (x y : Option (Fin N)) :
    (truncatedPDivisibility p N).1 x y =
      match x, y with
      | some a, some b => if h : a.val + b.val < N then some ⟨a.val + b.val, h⟩ else none
      | _, _ => none := by
  unfold truncatedPDivisibility
  rfl

/-- **Unfolding the power-of-$p$ divisibility relation.** In $I_N$, $x \mid_p y$ holds if and only
if $x$ and $y$ are finite, $1 \le x < N/3$, $1 \le y < N/3$ and $y = p^s x$ for some integer
$s \ge 0$.

Source: derived here. -/
theorem truncatedPDivisibility_snd (p N : ℕ) (x y : Option (Fin N)) :
    (truncatedPDivisibility p N).2 x y ↔
      ∃ a b : Fin N, x = some a ∧ y = some b ∧ 1 ≤ a.val ∧ 3 * a.val < N ∧
        1 ≤ b.val ∧ 3 * b.val < N ∧ ∃ s : ℕ, b.val = p ^ s * a.val := by
  unfold truncatedPDivisibility
  exact Iff.rfl

/-- **The language of truncated addition and power-of-$p$ divisibility.** The first-order language
$L_{p\text{-div}} \cup \{\infty\}$ of $I_N$ has three constant symbols, for $0$, $1$ and $\infty$
(the function symbols of arity $0$, indexed in this order by `Fin 3`), one binary function symbol,
for the truncated sum $\oplus$ (the function symbol of arity $2$, indexed by `Unit`), and one
binary relation symbol, for $\mid_p$ (the relation symbol of arity $2$, indexed by `Unit`), and no
other symbols.

Source: [K. Kartas, *An undecidability result for the asymptotic theory of $p$-adic fields*
(§3.2.5, p. 9)][kartas2022undecidability], published in Ann. Pure Appl. Logic 174(2) (2023),
article 103203 (not read; unverified). -/
abbrev truncatedPDivisibilityLanguage : FirstOrder.Language where
  Functions := fun n => match n with
    | 0 => Fin 3
    | 2 => Unit
    | _ => Empty
  Relations := fun n => match n with
    | 2 => Unit
    | _ => Empty

/-- **Truncated addition and power-of-$p$ divisibility.** For a prime $p$ and an integer
$N \ge 2$, $I_N$ is the $L_{p\text{-div}} \cup \{\infty\}$-structure whose underlying set is
$\{0, 1, \dots, N - 1\} \cup \{\infty\}$, where $\infty$ is a new element, here `Option (Fin N)`
with $k$ as `some k` and $\infty$ as `none`. Its named constants are $0$, $1$ and $\infty$
(`some 0`, `some 1` and `none`). For finite inputs $x, y$, the truncated sum $x \oplus y$
equals $x + y$ when $x + y < N$ and $\infty$ when $x + y \ge N$; if either input is $\infty$,
the sum is $\infty$. Define $x \mid_p y$ to hold exactly when both inputs are integers in
$[1, N/3)$ and $y = p^s x$ for some integer $s \ge 0$; in particular, the relation is false if
either input is $0$ or $\infty$. The binary function symbol denotes $\oplus$, the first component of
`truncatedPDivisibility p N`, and the binary relation symbol denotes $\mid_p$, its second
component. The hypothesis $N \ge 2$ makes $1$ an element; primality of $p$ is not used by the
definition.

Source: [K. Kartas, *An undecidability result for the asymptotic theory of $p$-adic fields*
(§3.2.5, pp. 9–10)][kartas2022undecidability], published in Ann. Pure Appl. Logic 174(2) (2023),
article 103203 (not read; unverified). -/
@[instance_reducible]
def truncatedPDivisibilityStructure (p N : ℕ) (hN : 2 ≤ N) :
    truncatedPDivisibilityLanguage.Structure (Option (Fin N)) where
  funMap {n} f xs := match n, f with
    | 0, c => ![some ⟨0, by omega⟩, some ⟨1, by omega⟩, none] (show Fin 3 from c)
    | 1, f => (show Empty from f).elim
    | 2, _ => (truncatedPDivisibility p N).1 (xs 0) (xs 1)
    | _ + 3, f => (show Empty from f).elim
  RelMap {n} r xs := match n, r with
    | 0, r => (show Empty from r).elim
    | 1, r => (show Empty from r).elim
    | 2, _ => (truncatedPDivisibility p N).2 (xs 0) (xs 1)
    | _ + 3, r => (show Empty from r).elim

/-- **Interpreting the symbols in $I_N$.** In $I_N$, the three constant symbols denote $0$, $1$
and $\infty$, the binary function symbol denotes the truncated sum $\oplus$ and the binary
relation symbol denotes $\mid_p$.

Source: derived here. -/
theorem truncatedPDivisibilityStructure_interp (p N : ℕ) (hN : 2 ≤ N) :
    (∀ xs : Fin 0 → Option (Fin N),
      (truncatedPDivisibilityStructure p N hN).funMap
          (show truncatedPDivisibilityLanguage.Functions 0 from (0 : Fin 3)) xs =
        some ⟨0, by omega⟩ ∧
      (truncatedPDivisibilityStructure p N hN).funMap
          (show truncatedPDivisibilityLanguage.Functions 0 from (1 : Fin 3)) xs =
        some ⟨1, by omega⟩ ∧
      (truncatedPDivisibilityStructure p N hN).funMap
          (show truncatedPDivisibilityLanguage.Functions 0 from (2 : Fin 3)) xs = none) ∧
    (∀ xs : Fin 2 → Option (Fin N),
      (truncatedPDivisibilityStructure p N hN).funMap
          (show truncatedPDivisibilityLanguage.Functions 2 from ()) xs =
        (truncatedPDivisibility p N).1 (xs 0) (xs 1)) ∧
    (∀ xs : Fin 2 → Option (Fin N),
      (truncatedPDivisibilityStructure p N hN).RelMap
          (show truncatedPDivisibilityLanguage.Relations 2 from ()) xs ↔
        (truncatedPDivisibility p N).2 (xs 0) (xs 1)) := by
  unfold truncatedPDivisibilityStructure
  exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, fun _ => Iff.rfl⟩

end MathlibExt.ModelTheory.TruncatedPDivisibility
