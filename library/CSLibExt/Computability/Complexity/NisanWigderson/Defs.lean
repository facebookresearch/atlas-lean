/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.NisanWigdersonDesign

/-!
# Shared definitions for the Nisan–Wigderson derandomization

Truth tables of Boolean functions on bitstrings, functions read from a truth table, circuits that
compute a function, agreement and acceptance counts of flat circuits, and the Nisan–Wigderson
generator built from a family of index maps, together with the list of all its outputs computed
from a truth table and a greedy design. These are the common vocabulary of the hardness
versus randomness modules; apart from two small lemmas several of them use (`all_congr_mem` and
`output_eq_of_computes`), the results about them live in the modules that import this file.

## References

* [S. Vadhan, *Pseudorandomness* (§7.4.2, Definition 7.21 and
  Construction 7.23)][vadhan2012pseudorandomness]
* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§16.2,
  Definitions 16.16 and 16.17)][arora2007complexity]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson

open Cslib.Complexity.Classes

set_option autoImplicit false

/-- **Low bits of a number.** For natural numbers $\ell$ and $i$, the list of the $\ell$ lowest
binary digits of $i$, least significant first: entry $j$ is the digit of $i$ at position $j$. -/
def natBits (ℓ i : ℕ) : List Bool :=
  List.ofFn fun j : Fin ℓ => i.testBit j.val

/-- **Number of a bit list.** The number whose binary digits, least significant first, are the
entries of the list: $\sum_j b_j 2^j$ for the list $(b_0, b_1, \dots)$. -/
def bitsToNat (l : List Bool) : ℕ :=
  l.foldr (fun b n => (if b then 1 else 0) + 2 * n) 0

/-- **Truth table.** For a function $f$ on bitstrings and a length $\ell$, the list of the $2^\ell$
values of $f$ on the strings of length $\ell$: entry $i$ is $f$ applied to the $\ell$ lowest
binary digits of $i$, least significant first. -/
def truthTable (f : List Bool → Bool) (ℓ : ℕ) : List Bool :=
  List.ofFn fun i : Fin (2 ^ ℓ) => f (natBits ℓ i.val)

/-- **Function read from a table.** For a length $\ell$ and a list $t$ of booleans, the function on
assignments $a$ of the $\ell$ inputs whose value at $a$ is entry $\sum_j a_j 2^j$ of $t$, and
false when $t$ has no such entry. -/
def ofTable (ℓ : ℕ) (t : List Bool) : (Fin ℓ → Bool) → Bool :=
  fun a => t.getD (bitsToNat (List.ofFn a)) false

/-- **Mod-free well-formed circuits.** A flat circuit on $n$ inputs is admissible when it is
well-formed (every gate reads only earlier gates) and has no mod gates. -/
def IsCircuit {n : ℕ} (C : List (ACGate n)) : Prop :=
  WellFormedCircuit C ∧ IsModFree C

/-- **Output of a circuit.** The value of the last gate of a flat circuit $C$ on the assignment
$a$, or false when $C$ has no gates. -/
def output {n : ℕ} (C : List (ACGate n)) (a : Fin n → Bool) : Bool :=
  ((circuitEval C a).getLast?).getD false

/-- **Circuits computing a function.** A flat circuit $C$ on $n$ inputs computes $h$ when, on every
assignment $a$ of its inputs, its last gate exists and has the value $h(a)$. -/
def Computes {n : ℕ} (C : List (ACGate n)) (h : (Fin n → Bool) → Bool) : Prop :=
  ∀ a, (circuitEval C a).getLast? = some (h a)

/-- **Congruence of `List.all` on members.** If $p$ and $q$ agree on every member of $l$, then
`l.all p = l.all q`. -/
theorem all_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.all_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- **Output of a computing circuit.** If $C$ computes $h$, its output on $a$ is $h(a)$. -/
theorem output_eq_of_computes {n : ℕ} {C : List (ACGate n)} {h : (Fin n → Bool) → Bool}
    (hC : Computes C h) (a : Fin n → Bool) : output C a = h a := by
  simp [output, hC a]

/-- **Agreement count.** For a flat circuit $C$ on $n$ inputs and a function $h$ on assignments,
the number of assignments $a$ on which the last gate of $C$ exists and has the value $h(a)$. -/
def agreeCount {n : ℕ} (C : List (ACGate n)) (h : (Fin n → Bool) → Bool) : ℕ :=
  (Finset.univ.filter fun a : Fin n → Bool => (circuitEval C a).getLast? = some (h a)).card

/-- **Acceptance count under a map.** For a flat circuit $D$ on $m$ inputs and a map $G$ from
assignments of $d$ bits to assignments of $m$ bits, the number of $z \in \{0,1\}^d$ for which the
last gate of $D$ on $G(z)$ exists and is true. With $G$ the identity this counts the assignments
that $D$ accepts. -/
def acceptCount {d m : ℕ} (D : List (ACGate m)) (G : (Fin d → Bool) → Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun z : Fin d → Bool => (circuitEval D (G z)).getLast? = some true).card

/-- **The Nisan–Wigderson generator.** For index maps $S_0, \dots, S_{m-1}$ from $\{0, \dots,
\ell-1\}$ to $\{0, \dots, d-1\}$ and a function $g$ on $\ell$ bits, the generator maps a seed
$z \in \{0,1\}^d$ to the $m$ bits $g(z \circ S_0), \dots, g(z \circ S_{m-1})$: output bit $i$ is
$g$ evaluated on the restriction of the seed to the positions listed by $S_i$. -/
def nwGen {ℓ d m : ℕ} (S : Fin m → Fin ℓ → Fin d) (g : (Fin ℓ → Bool) → Bool)
    (z : Fin d → Bool) : Fin m → Bool :=
  fun i => g (z ∘ S i)

/-- **The seed list of the derandomized algorithm.** For constants $\alpha$, $D$, a polynomial
$p$, an input $x$ of length $n$ and a table $t$, let $\ell = \lfloor \log_2 |t| \rfloor$,
$a = \alpha (\lfloor \log_2 n \rfloor + 1)$,
$d = \min(\lfloor 10 \ell^2 / a \rfloor + 1, D (\lfloor \log_2 n \rfloor + 1))$, and let
$S_0, S_1, \dots$ be the first $p(n)$ blocks of the greedy $(d, \ell, a)$-design. The list has one
entry for each seed $z < 2^d$, in increasing order: the bits obtained, for each block $S_i$ in
order, by reading the binary digits of $z$ at the positions of $S_i$ in increasing order as the
index (least significant first) of an entry of $t$, an index outside $t$ reading as false. -/
def seedList (α D : ℕ) (p : Polynomial ℕ) (x t : List Bool) : List (List Bool) :=
  let n := x.length
  let ℓ := Nat.log 2 t.length
  let a := α * (Nat.log 2 n + 1)
  let d := min (10 * ℓ ^ 2 / a + 1) (D * (Nat.log 2 n + 1))
  let S := (Cslib.NisanWigdersonDesign.greedyDesign d ℓ a).take (p.eval n)
  (List.range (2 ^ d)).map fun z =>
    S.map fun T =>
      t.getD (bitsToNat ((T.sort (· ≤ ·)).map fun k : Fin d => z.testBit k.val)) false

end Cslib.Complexity.NisanWigderson
