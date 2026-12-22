/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Systematic recursive decoding from error reducers

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §§18.3–18.4, Algorithm 18.4.1 and Lemma 18.4.1, pp. 375–378.
-/

public section

namespace Cslib.CodingTheory.RecursiveReduction

open Finset

local notation "Word" => (fun n : ℕ ↦ Fin n → Bool)

private abbrev left {a b : ℕ} (w : Word (a + b)) : Word a := fun i ↦ w (i.castAdd b)
private abbrev right {a b : ℕ} (w : Word (a + b)) : Word b := fun i ↦ w (i.natAdd a)

private lemma dist_count {n : ℕ} (u v : Word n) :
    hammingDist u v = ∑ i, if u i ≠ v i then 1 else 0 := by
  rw [sum_boole]; rfl

private lemma split_dist {a b : ℕ} (z : Word (a + b)) (x : Word a) (y : Word b) :
    hammingDist z (Fin.append x y) = hammingDist (left z) x + hammingDist (right z) y := by
  simp only [dist_count, Fin.sum_univ_add, Fin.append_left, Fin.append_right, left, right]

/-- **Systematic binary codec.**
For message length $k$ and check length $c$, `check` generates only redundancy. The decoder
reads a full received word of $k+c$ bits and returns a $k$-bit message, not a codeword.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §§18.3–18.4, Algorithm 18.4.1, pp. 375–377. -/
structure Codec (k c : ℕ) where
  check : Word k → Word c
  decode : Word (k + c) → Word k

/-- **Systematic transmission.**
For any binary codec with $k$ message and $c$ check bits, transmit the $k$-bit message $x$
unchanged followed by the computed $c$-bit check word.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §18.3, p. 375. -/
@[expose] def Codec.encode {k c : ℕ} (C : Codec k c) (x : Word k) : Word (k + c) :=
  Fin.append x (C.check x)

/-- **Bounded-distance correctness.**
For a binary codec with $k$ message and $c$ check bits, radius $B$ means that every word
within $B$ bit flips of a transmission decodes to its original message.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §18.4, Lemma 18.4.1, p. 377. -/
@[expose] def Codec.Correct {k c : ℕ} (C : Codec k c) (B : ℕ) : Prop :=
  ∀ x z, hammingDist z (C.encode x) ≤ B → C.decode z = x

/-- **Local parity reducer.**
For binary payload length $k$ and parity length $s$, a reducer computes a parity word from
a payload and estimates the payload from separately received data and parity words.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §§18.3–18.4, pp. 375–377 (interface to local reduction). -/
structure Reducer (k s : ℕ) where
  parity : Word k → Word s
  reduce : Word k → Word s → Word k

/-- **Half-parity-error contract.**
For a reducer on $k$ data and $s$ parity bits, assume that each received part is within its
own budget $A$ or $B$. Twice the residual data error count must then be bounded by the
number of actual parity errors. Neither the true payload nor the true parity is a decoder input.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §§18.2–18.4, proof of Lemma 18.4.1, pp. 375–377. The book uses
GEN-FLIP’s half-parity-error estimate at its graph-dependent budgets. The contract here allows
separate integer payload and parity budgets for any supplied reducer. -/
@[expose] def Reducer.Good {k s : ℕ} (R : Reducer k s) (A B : ℕ) : Prop :=
  ∀ x u v, hammingDist u x ≤ A → hammingDist v (R.parity x) ≤ B →
    2 * hammingDist (R.reduce u v) x ≤ hammingDist v (R.parity x)

/-- **Smallest-block decoder.**
For a binary check map $g$ on $k$ message bits with $c$ check bits, choose a message whose
systematic encoding minimizes Hamming distance to the received word over all $2^k$ messages.
A tie may be broken arbitrarily.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §§18.3–18.4, Algorithm 18.4.1, pp. 375–377 (minimum-distance base
case). -/
noncomputable def base {k c : ℕ} (g : Word k → Word c) : Codec k c where
  check := g
  decode z := (univ.exists_min_image (fun x ↦ hammingDist z (Fin.append x (g x)))
    univ_nonempty).choose

/-- **Base-case correctness from separation.**
For a binary check map $g$ on $k$ data bits with $c$ check bits, if distinct systematic
transmissions have distance greater than $2b$, the smallest-block decoder corrects $b$ flips.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §18.4, Algorithm and Lemma 18.4.1, p. 377; Exercise 18.9, p. 378,
asks for the base case. Here nearest-message decoding is proved correct for any systematic base
with pairwise distance greater than 2b. -/
theorem base_correct {k c b : ℕ} (g : Word k → Word c)
    (sep : ∀ x y, x ≠ y → 2 * b < hammingDist (Fin.append x (g x)) (Fin.append y (g y))) :
    (base g).Correct b := by
  intro x z hz
  let f (v : Word k) := hammingDist z (Fin.append v (g v))
  let h := univ.exists_min_image f univ_nonempty
  change h.choose = x
  by_contra hn
  have hd := sep h.choose x hn
  have ht := hammingDist_triangle (Fin.append h.choose (g h.choose)) z (Fin.append x (g x))
  rw [hammingDist_comm _ z] at ht
  have hmin := h.choose_spec.2 x (mem_univ x)
  change hammingDist z (Fin.append h.choose (g h.choose)) ≤
    hammingDist z (Fin.append x (g x)) at hmin
  change hammingDist z (Fin.append x (g x)) ≤ b at hz
  omega

/-- **One recursive encoding and decoding step.**
Given a child codec $C$ of sizes $h,c$, a reducer $R$ from $k$ to $h$ bits, and a reducer $Q$
from $h+c$ to $s$ bits, compute $y_1=R(x)$, the middle word $(y_1,C.check(y_1))$, and the
last parity $Q$ of that middle word. Decode by reducing the received middle using the last
parity, decoding the child, and using its recovered $y_1$ as parity for the received $x$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §18.3 and Algorithm 18.4.1, pp. 375–377. -/
@[expose] def grow {k h c s : ℕ} (C : Codec h c) (R : Reducer k h) (Q : Reducer (h + c) s) :
    Codec k ((h + c) + s) where
  check x := let mid := C.encode (R.parity x); Fin.append mid (Q.parity mid)
  decode z :=
    let tail := fun i ↦ z (Fin.natAdd k i)
    let mid := Q.reduce (fun i ↦ tail (i.castAdd s)) (fun i ↦ tail (i.natAdd (h + c)))
    R.reduce (fun i ↦ z (i.castAdd ((h + c) + s))) (C.decode mid)

/-- **Radius transfer for a recursive step.**
Take a binary child code with $h$ message and $c$ check bits correcting $b$ errors. Use a
reducer from $k$ data bits to $h$ parity bits and another protecting the entire $h+c$ child
word with $s$ parity bits. Each reduction must leave at most half the actual parity error
count: for the first reducer require this with at most $B$ payload errors and clean parity,
and for the second with up to $B$ errors in each part. If $B\le2b+1$, the composed systematic
decoder corrects any $B$ bit flips in the full transmission.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §18.4, Lemma 18.4.1, pp. 377–378. The printed induction transfers
βk/2 errors at the child to βk at the parent. The finite integer criterion B≤2b+1 for supplied
child and reducer contracts is proved here. -/
theorem grow_correct {k h c s b B : ℕ} (C : Codec h c) (R : Reducer k h) (Q : Reducer (h + c) s)
    (child : C.Correct b) (hR : R.Good B 0) (hQ : Q.Good B B) (budget : B ≤ 2 * b + 1) :
    (grow C R Q).Correct B := by
  intro x z hz
  let mid := C.encode (R.parity x)
  let tail := right (a := k) z
  have H := split_dist z x (Fin.append mid (Q.parity mid))
  change hammingDist z (Fin.append x (Fin.append mid (Q.parity mid))) ≤ B at hz
  rw [H, split_dist] at hz
  let corrected := Q.reduce (left tail) (right tail)
  have reduced : 2 * hammingDist corrected mid ≤ hammingDist (right tail) (Q.parity mid) :=
    hQ mid (left tail) (right tail) (by dsimp [tail]; omega) (by dsimp [tail]; omega)
  have hr : hammingDist corrected mid ≤ b := by dsimp [tail] at reduced; omega
  have hc := child (R.parity x) corrected hr
  have hf := hR x (left z) (C.decode corrected) (by omega) (by rw [hc, hammingDist_self])
  have hp : hammingDist (C.decode corrected) (R.parity x) = 0 := hammingDist_eq_zero.mpr hc
  rw [hp] at hf
  apply hammingDist_eq_zero.mp
  change hammingDist (R.reduce (left z) (C.decode corrected)) x = 0
  omega

/-- **Message length at a dyadic level.**
Starting at $u$ binary message positions, double the length at each successive level $t$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §18.3, p. 375 (message schedule). -/
@[expose] def dataLen (u : ℕ) : ℕ → ℕ
  | 0 => u
  | t + 1 => 2 * dataLen u t

/-- **Check length at a dyadic level.**
With $u$ base data bits, take $3u$ base check bits. At each next level keep the whole child
codeword plus one last parity block as long as the new message.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §18.3, p. 375 (redundancy schedule). -/
@[expose] def checkLen (u : ℕ) : ℕ → ℕ
  | 0 => 3 * u
  | t + 1 => (dataLen u t + checkLen u t) + dataLen u (t + 1)

/-- **Exact dyadic block lengths.**
At level $t$ of the construction with base message length $u$, there are $u2^t$ data bits
and three times as many check bits. Thus the transmitted word has length $4u2^t$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §18.3, p. 375. The book uses powers-of-two message sizes k with 3k
check bits. Here the recursion is verified from an arbitrary base size u, giving u·2^t data
bits and three times as many checks. -/
theorem lengths (u t : ℕ) : dataLen u t = u * 2 ^ t ∧ checkLen u t = 3 * dataLen u t := by
  induction t with
  | zero => simp [dataLen, checkLen]
  | succ t ih => simp only [checkLen, dataLen, ih.1, ih.2, pow_succ]; constructor <;> ring

/-- **Recursive systematic codec.**
Given base lengths $u,3u$, a base codec $C$, and two families of reducers $R_t,Q_t$, build
level $t+1$ from level $t$. The new message supplies the data to $R_t$; $Q_t$ protects the
entire child codeword whose payload is the output of $R_t$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §§18.3–18.4, Algorithm 18.4.1, pp. 375–377. -/
@[expose] def tower {u : ℕ} (C : Codec u (3 * u))
    (R : (t : ℕ) → Reducer (dataLen u (t + 1)) (dataLen u t))
    (Q : (t : ℕ) → Reducer (dataLen u t + checkLen u t) (dataLen u (t + 1))) :
    (t : ℕ) → Codec (dataLen u t) (checkLen u t)
  | 0 => C
  | t + 1 => grow (tower C R Q t) (R t) (Q t)

/-- **Dyadic adversarial correction guarantee.**
Start with $u$ binary data bits and $3u$ check bits, with distance strictly above $2b$ between
any two different base transmissions. At each level $i<t$, both supplied local procedures must
leave at most half the actual number of parity errors in the estimated payload whenever each
input part has at most $b2^{i+1}$ errors. Then the depth-$t$ recursive decoder returns the
original data after at most $b2^t$ bit flips anywhere among the $4u2^t$ transmitted bits.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §§18.3–18.4, Algorithm and Lemma 18.4.1, pp. 375–378. The source
proves βk corrections for its expander-based family. Here the integer guarantee b·2^t follows
from stated reducer contracts and base separation; neither graph construction nor runtime is
established. -/
theorem tower_correct {u b : ℕ} (g : Word u → Word (3 * u))
    (R : (t : ℕ) → Reducer (dataLen u (t + 1)) (dataLen u t))
    (Q : (t : ℕ) → Reducer (dataLen u t + checkLen u t) (dataLen u (t + 1)))
    (sep : ∀ x y, x ≠ y → 2 * b < hammingDist (Fin.append x (g x)) (Fin.append y (g y))) (t : ℕ)
    (localR : ∀ i < t, (R i).Good (b * 2 ^ (i + 1)) (b * 2 ^ (i + 1)))
    (localQ : ∀ i < t, (Q i).Good (b * 2 ^ (i + 1)) (b * 2 ^ (i + 1))) :
    (tower (base g) R Q t).Correct (b * 2 ^ t) := by
  induction t with
  | zero => simpa [tower, dataLen, checkLen] using base_correct g sep
  | succ t ih =>
    apply grow_correct _ _ _ (ih (fun i hi ↦ localR i (by omega)) (fun i hi ↦ localQ i (by omega)))
    · intro x u v hu hv
      exact localR t (by omega) x u v hu (by omega)
    · exact localQ t (by omega)
    · rw [pow_succ]; nlinarith only [Nat.zero_le (b * 2 ^ t)]

end Cslib.CodingTheory.RecursiveReduction
