/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.DominantAndWeightResolution
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# McCulloch–Pitts networks with maximal period (wanted statement)

A McCulloch–Pitts network on `n` neurons without external input updates all neurons at once,
each by a linear threshold function of the current state, so it is a map from `Fin n → Bool` to
itself. Its states can all lie on one cycle only if that cycle has length `2 ^ n`. An explicit map
`Φ n`, which sets every bit of the longest alternating prefix of a state to the complement of the
last bit of that prefix, runs through all `2 ^ n` states in one cycle, and each of its coordinates
is a linear threshold function with integer weights given by a recursion in `n`. For two, three
and four neurons the networks with this maximal period, and their classes under renaming neurons
and complementing bits, have been counted.

The statement takes `Φ`, the weights, full-period networks and their isomorphism as given by their
defining equations, and uses Mathlib's `Function.minimalPeriod`. A linear threshold function is
one of the form `ltu v t` for real weights `v` and a real threshold `t`, with `main`'s `ltu` of
`Domains/Biology/Neuroscience/DominantAndWeightResolution.lean`: the inputs count as `1` when
true and `0` when false, and the threshold is reached with equality, as in the source.
-/

@[expose] public section

set_option autoImplicit false

open Domains.Biology.Neuroscience.DominantAndWeightResolution (ltu)

namespace WantedExt.Biology.McCullochPittsMaximalPeriodWanted

/-- **McCulloch–Pitts networks with maximal period $2^n$.** Write a state of $n$ neurons as
$x = (x_1, \dots, x_n) \in \{0, 1\}^n$ and $\overline{b} = 1 - b$. A function
$f : \{0, 1\}^n \to \{0, 1\}$ is a *linear threshold function* if there are real numbers
$w_1, \dots, w_n$ and $\theta$ such that $f(x) = 1$ exactly when $\sum_j w_j x_j \ge \theta$, that
is, $f(x) = H(\sum_j w_j x_j - \theta)$ with $H(d) = 1$ for $d \ge 0$ and $H(d) = 0$ for $d < 0$.
A *full-period McCulloch–Pitts network* on $n$ neurons is a map
$F : \{0, 1\}^n \to \{0, 1\}^n$ whose $n$ coordinates are linear threshold functions and under
whose iteration every state has least period $2^n$, that is, the $2^n$ states form one cycle. Two
such networks $F$ and $G$ are *isomorphic* if $G \circ g = g \circ F$ for a map $g$ that permutes
the coordinates and then complements some of them.

Let $\Phi_n : \{0, 1\}^n \to \{0, 1\}^n$ be given, for $n \ge 1$, by
$\Phi_n(x)_i = \overline{x_m}$ for $1 \le i \le m$ and $\Phi_n(x)_i = x_i$ for $m < i \le n$, where
$m$ is the largest index such that $x_1, \dots, x_m$ alternate, that is, $x_k \ne x_{k+1}$ for
$1 \le k < m$. Let integers $w_{n,i,j}$ and $\theta_{n,i}$, for $1 \le i, j \le n$, be given by
$w_{1,1,1} = -1$, $\theta_{1,1} = 0$ and, for $n \ge 2$: $w_{n,n,j} = 1$ if
$j \not\equiv n \pmod 2$, $w_{n,n,j} = -1$ if $j \equiv n \pmod 2$ and $j < n$, $w_{n,n,n} = n - 2$,
$\theta_{n,n} = \lfloor n/2 \rfloor$; $w_{n,n-1,j} = w_{n-1,n-1,j}$ for $j \le n - 2$,
$w_{n,n-1,n-1} = w_{n-1,n-1,n-1} + 1$, $w_{n,n-1,n} = -1$, $\theta_{n,n-1} = \theta_{n-1,n-1}$; and,
for $i \le n - 2$, $w_{n,i,j} = w_{n-1,i,j} + w_{n-2,i,j}$ for $j \le n - 2$,
$w_{n,i,n-1} = w_{n-1,i,n-1}$, $w_{n,i,n} = -1$ and
$\theta_{n,i} = \theta_{n-1,i} + \theta_{n-2,i} - 1$. Then:

1. $\Phi_n(\overline{x}) = \overline{\Phi_n(x)}$ for every $n$ (trivially for $n = 0$, where
   $\Phi_0$ is the unique map of the one-point space $\{0, 1\}^0$) and every $x$, where
   $\overline{x}$ complements every bit; $\Phi_1(0) = 1$; and, for $n \ge 2$,
   $\Phi_n(x_1, \dots, x_{n-1}, 0) = (1, \dots, 1)$ if $(x_1, \dots, x_{n-1}, 0)$ equals
   $(\dots, 1, 0, 1, 0)$, the alternating vector ending in $0$, and
   $(\Phi_{n-1}(x_1, \dots, x_{n-1}), 0)$ otherwise;
2. for $n \ge 1$, every state has least period $2^n$ under $\Phi_n$; writing $0$ for the all-zero
   state $(0, \dots, 0)$, the states $\Phi_n^t(0)$ for $0 \le t < 2^n$ are pairwise distinct; and
   $\Phi_n^{2^n - 1}(0)$ equals $(\dots, 0, 1, 0, 1)$, the alternating vector ending in $1$;
3. for $n \ge 1$ and $1 \le i \le n$, $\Phi_n(x)_i = H(\sum_j w_{n,i,j} x_j - \theta_{n,i})$ for
   every $x$; each coordinate of $\Phi_n$ is a linear threshold function; and $\Phi_n$ is a
   full-period McCulloch–Pitts network on $n$ neurons;
4. there are exactly $2$ full-period McCulloch–Pitts networks on two neurons; exactly $48$ on
   three neurons, in $2$ isomorphism classes of $24$ networks each; and exactly $9984$ on four
   neurons, in $56$ isomorphism classes (the counts for three and four neurons were found by
   computer search in the source).

Source: [V. Chvátal and M. Goldsmith, *Can brains generate random numbers?* (§1 and §2, the
networks and their period; §3, the definition of $\Phi_n$, its properties (2)–(4), Theorems 1
and 2 and the construction of the weights; and §4)][chvatal2012brains]. The networks go back to
[W. S. McCulloch and W. Pitts, *A logical calculus of the ideas immanent in nervous
activity*][mcculloch1943logical] (not read; unverified); the statement takes them in the form the
source gives them in §1, with linear threshold functions and no peripheral afferents. -/
theorem_wanted mcculloch_pitts_maximal_period
    (Φ : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool))
    (hΦ : ∀ (n : ℕ) (x : Fin n → Bool) (k : Fin n),
      (∀ a b : Fin n, (b : ℕ) = a + 1 → b ≤ k → x a ≠ x b) →
      (∀ b : Fin n, (b : ℕ) = k + 1 → x k = x b) →
      ∀ i : Fin n, Φ n x i = if i ≤ k then !x k else x i)
    (w : ℕ → ℕ → ℕ → ℤ) (θ : ℕ → ℕ → ℤ)
    (hw₁ : w 1 1 1 = -1) (hθ₁ : θ 1 1 = 0)
    (hwn : ∀ n j : ℕ, 2 ≤ n → 1 ≤ j → j ≤ n →
      w n n j = if j = n then (n : ℤ) - 2 else if j % 2 = n % 2 then -1 else 1)
    (hθn : ∀ n : ℕ, 2 ≤ n → θ n n = ((n / 2 : ℕ) : ℤ))
    (hwn₁ : ∀ n j : ℕ, 2 ≤ n → 1 ≤ j → j ≤ n →
      w n (n - 1) j = if j ≤ n - 2 then w (n - 1) (n - 1) j
        else if j = n - 1 then w (n - 1) (n - 1) (n - 1) + 1 else -1)
    (hθn₁ : ∀ n : ℕ, 2 ≤ n → θ n (n - 1) = θ (n - 1) (n - 1))
    (hwi : ∀ n i j : ℕ, 2 ≤ n → 1 ≤ i → i ≤ n - 2 → 1 ≤ j → j ≤ n →
      w n i j = if j ≤ n - 2 then w (n - 1) i j + w (n - 2) i j
        else if j = n - 1 then w (n - 1) i (n - 1) else -1)
    (hθi : ∀ n i : ℕ, 2 ≤ n → 1 ≤ i → i ≤ n - 2 → θ n i = θ (n - 1) i + θ (n - 2) i - 1)
    (IsLTF : (n : ℕ) → ((Fin n → Bool) → Bool) → Prop)
    (hLTF : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), IsLTF n f ↔
      ∃ (v : Fin n → ℝ) (t : ℝ), f = ltu v t)
    (IsNet : (n : ℕ) → ((Fin n → Bool) → (Fin n → Bool)) → Prop)
    (hNet : ∀ (n : ℕ) (F : (Fin n → Bool) → (Fin n → Bool)), IsNet n F ↔
      (∀ i, IsLTF n (fun x => F x i)) ∧ ∀ x, Function.minimalPeriod F x = 2 ^ n)
    (Iso : (n : ℕ) → ((Fin n → Bool) → (Fin n → Bool)) → ((Fin n → Bool) → (Fin n → Bool)) → Prop)
    (hIso : ∀ (n : ℕ) (F G : (Fin n → Bool) → (Fin n → Bool)), Iso n F G ↔
      ∃ (σ : Equiv.Perm (Fin n)) (c : Fin n → Bool),
        ∀ x, G (fun i => xor (x (σ i)) (c i)) = fun i => xor (F x (σ i)) (c i)) :
    (∀ (n : ℕ) (x : Fin n → Bool), Φ n (fun i => !x i) = fun i => !Φ n x i) ∧
    Φ 1 (fun _ => false) = (fun _ => true) ∧
    (∀ (n : ℕ) (x : Fin n → Bool), 1 ≤ n →
      Φ (n + 1) (Fin.snoc (α := fun _ => Bool) x false) =
        if ∀ i : Fin n, x i = decide ((n - (i : ℕ)) % 2 = 1) then (fun _ => true)
        else Fin.snoc (α := fun _ => Bool) (Φ n x) false) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x, Function.minimalPeriod (Φ n) x = 2 ^ n) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ s t : ℕ, s < 2 ^ n → t < 2 ^ n →
      (Φ n)^[s] (fun _ => false) = (Φ n)^[t] (fun _ => false) → s = t) ∧
    (∀ n : ℕ, 1 ≤ n →
      (Φ n)^[2 ^ n - 1] (fun _ => false) = fun i : Fin n => decide ((n - 1 - (i : ℕ)) % 2 = 0)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ (i : Fin n) (x : Fin n → Bool),
      Φ n x i = decide (θ n ((i : ℕ) + 1) ≤
        ∑ j : Fin n, w n ((i : ℕ) + 1) ((j : ℕ) + 1) * if x j then 1 else 0)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ i : Fin n, IsLTF n (fun x => Φ n x i)) ∧
    (∀ n : ℕ, 1 ≤ n → IsNet n (Φ n)) ∧
    Nat.card {F // IsNet 2 F} = 2 ∧
    Nat.card {F // IsNet 3 F} = 48 ∧
    Nat.card (Quot (fun F G : {F // IsNet 3 F} => Iso 3 F.1 G.1)) = 2 ∧
    (∀ F : {F // IsNet 3 F}, Nat.card {G : {F // IsNet 3 F} // Iso 3 F.1 G.1} = 24) ∧
    Nat.card {F // IsNet 4 F} = 9984 ∧
    Nat.card (Quot (fun F G : {F // IsNet 4 F} => Iso 4 F.1 G.1)) = 56

end WantedExt.Biology.McCullochPittsMaximalPeriodWanted
