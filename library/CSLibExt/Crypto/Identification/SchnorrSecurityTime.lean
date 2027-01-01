/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Identification.SchnorrSecurity
public import Cslib.Algorithms.Lean.Query.FreeM

/-!
# Schnorr identification against direct attacks, with the running time of the reduction

`CSLibExt.Crypto.Identification.SchnorrSecurity` bounds the discrete-logarithm advantage of the
algorithm `rewindSolver C A` made from an impersonation adversary `A`, and proves security against
direct and eavesdropping attacks. This file counts the running time of `rewindSolver C A` against
that of `A`, on a CSLib `FreeM` program that computes it and calls `A`.

* `RewindOp G q S`: the steps of the program that are charged, as its queries: a run of the
  impersonator with a public key `y`, coins `s` and a challenge `c`, which returns its answer to
  `c`, and a subtraction, an inversion and a multiplication in `ZMod q`. `RewindOp.answer A`
  answers them with the impersonator `A` and the arithmetic of `ZMod q`;
  `RewindOp.weight tA tSub tInv tMul` charges `tA y s c` for a run of the impersonator with `y`,
  `s` and `c`, and `tSub`, `tInv` and `tMul` for a subtraction, an inversion and a multiplication.
* `rewindProgram C h (s, c, c')` runs the impersonator with the public key `h` and the coins `s`
  on the challenge `c`, and again on the challenge `c'`, and returns `(z - z') * (c - c')⁻¹` for
  the two answers `z` and `z'`. With the answers of `A` it returns `rewindSolver C A h (s, c, c')`
  (`eval_rewindProgram`). Whatever the answers, it costs
  `tA h s c + tA h s c' + (2 * tSub + tInv + tMul)` (`cost_rewindProgram`), so at most
  `2 * T + (2 * tSub + tInv + tMul)` when every run of the impersonator costs at most `T`
  (`cost_rewindProgram_le`).
* `secure_against_direct_attacks_with_time`: the statement of `secure_against_direct_attacks`,
  with these facts about `rewindProgram` for every impersonation adversary.

**Cost model.** Only the steps of `RewindOp` are charged (`Cslib.FreeM.cost`): choosing the steps
and passing values between them are free, and so are the coins `(s, c, c')`, which are the input
of the algorithm, drawn uniformly by the discrete-logarithm experiment. A run of the impersonator
with `y`, `s` and `c` stands for both of its moves, its commitment with the public key `y` and the
coins `s` and its answer to `c`, and `tA` is any cost given to such runs.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.4
  (Theorem 19.1)][boneh2017graduate] (not read; unverified)
-/

@[expose] public section

namespace Cslib.Crypto.Identification.Schnorr

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey Cslib.Crypto.PublicKey.Assumptions
open Cslib.Probability.PMF (uniformOfFintype)

universe u v

/-! ### The rewinding algorithm as a program that calls the impersonator -/

section Program

-- The steps of the rewinding algorithm that are charged, as queries of a CSLib `FreeM` program: a
-- run of the impersonator with a public key `y`, coins `s` and a challenge `c`, which returns its
-- answer to `c`, and a subtraction, an inversion and a multiplication in `ZMod q`.
inductive RewindOp (G : Type u) (q : ℕ) (S : Type v) : Type → Type (max u v)
  | run (y : G) (s : S) (c : ZMod q) : RewindOp G q S (ZMod q)
  | sub (a b : ZMod q) : RewindOp G q S (ZMod q)
  | inv (a : ZMod q) : RewindOp G q S (ZMod q)
  | mul (a b : ZMod q) : RewindOp G q S (ZMod q)

variable {G : Type u} {q : ℕ} {S : Type v}

namespace RewindOp

-- The answers with the impersonator `A`: a run with `y`, `s` and `c` returns `A.respond y s c`,
-- and the arithmetic steps compute in `ZMod q`.
def answer (A : Impersonator G q S) : {ι : Type} → RewindOp G q S ι → ι
  | _, run y s c => A.respond y s c
  | _, sub a b => a - b
  | _, inv a => a⁻¹
  | _, mul a b => a * b

-- The charges: `tA y s c` for a run of the impersonator with `y`, `s` and `c`, and `tSub`, `tInv`
-- and `tMul` for a subtraction, an inversion and a multiplication in `ZMod q`.
def weight (tA : G → S → ZMod q → ℕ) (tSub tInv tMul : ℕ) : {ι : Type} → RewindOp G q S ι → ℕ
  | _, run y s c => tA y s c
  | _, sub _ _ => tSub
  | _, inv _ => tInv
  | _, mul _ _ => tMul

end RewindOp

-- The rewinding algorithm `rewindSolver C` as a program that calls the impersonator: on `h` with
-- coins `(s, c, c')` it runs the impersonator with the public key `h` and the coins `s` on the
-- challenge `c`, and again on the challenge `c'`, and returns `(z - z') * (c - c')⁻¹` for the two
-- answers `z` and `z'`.
def rewindProgram (C : Finset (ZMod q)) (h : G) (ω : S × C × C) :
    Cslib.FreeM (RewindOp G q S) (ZMod q) := do
  let z ← Cslib.FreeM.lift (RewindOp.run h ω.1 ω.2.1)
  let z' ← Cslib.FreeM.lift (RewindOp.run h ω.1 ω.2.2)
  let d ← Cslib.FreeM.lift (RewindOp.sub z z')
  let e ← Cslib.FreeM.lift (RewindOp.sub ω.2.1 ω.2.2)
  let i ← Cslib.FreeM.lift (RewindOp.inv e)
  Cslib.FreeM.lift (RewindOp.mul d i)

-- With the answers of `A`, the program returns `rewindSolver C A h ω`.
theorem eval_rewindProgram (C : Finset (ZMod q)) (A : Impersonator G q S) (h : G)
    (ω : S × C × C) : (rewindProgram C h ω).eval (RewindOp.answer A) = rewindSolver C A h ω :=
  rfl

-- Whatever the answers, the program costs the runs of the impersonator with `(h, s, c)` and
-- `(h, s, c')`, two subtractions, an inversion and a multiplication.
theorem cost_rewindProgram (C : Finset (ZMod q)) (oracle : {ι : Type} → RewindOp G q S ι → ι)
    (tA : G → S → ZMod q → ℕ) (tSub tInv tMul : ℕ) (h : G) (ω : S × C × C) :
    (rewindProgram C h ω).cost oracle (RewindOp.weight tA tSub tInv tMul) =
      tA h ω.1 ω.2.1 + tA h ω.1 ω.2.2 + (2 * tSub + tInv + tMul) := by
  simp only [rewindProgram, Cslib.FreeM.cost_bind, Cslib.FreeM.cost_lift, RewindOp.weight]
  omega

-- If every run of the impersonator costs at most `T`, the program costs at most
-- `2 * T + (2 * tSub + tInv + tMul)`.
theorem cost_rewindProgram_le (C : Finset (ZMod q)) (oracle : {ι : Type} → RewindOp G q S ι → ι)
    {tA : G → S → ZMod q → ℕ} {T : ℕ} (hT : ∀ y s c, tA y s c ≤ T) (tSub tInv tMul : ℕ) (h : G)
    (ω : S × C × C) :
    (rewindProgram C h ω).cost oracle (RewindOp.weight tA tSub tInv tMul) ≤
      2 * T + (2 * tSub + tInv + tMul) := by
  rw [cost_rewindProgram]
  have h₁ := hT h ω.1 ω.2.1
  have h₂ := hT h ω.1 ω.2.2
  omega

end Program

/-! ### Security against direct attacks, with the running time of the reduction -/

section Asymptotic

variable {G : ℕ → Type*} [∀ n, CommGroup (G n)] [∀ n, DecidableEq (G n)] {q : ℕ → ℕ}
  [∀ n, Fact (q n).Prime] {g : (n : ℕ) → G n} (hg : ∀ n, g n ^ q n = 1)
  (C : (n : ℕ) → Finset (ZMod (q n))) [∀ n, Nonempty (C n)] {S : ℕ → Type*}
  [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]

variable (S) in
/-- **Schnorr identification is secure against direct attacks.** For each $n \in \mathbb{N}$ let
$G_n$ be a commutative group, $q_n$ a prime, $g_n \in G_n$ with $g_n^{q_n} = 1$ (for instance a
generator of a cyclic group $G_n$ of order $q_n$), $C_n \subseteq \mathbb{Z}/q_n$ a nonempty set of
$N_n = |C_n|$ challenges, $S_n$ a finite nonempty set of coins and $Q_n \in \mathbb{N}$; for
$h \in G_n$ and $a \in \mathbb{Z}/q_n$ write $h^a$ for $h^{\bar a}$, where $\bar a$ is the
representative of $a$ in $\{0, \dots, q_n - 1\}$, and for $u \in \mathbb{Z}/q_n$ write $u^{-1}$ for
its inverse in $\mathbb{Z}/q_n$, with $0^{-1} = 0$. In Schnorr's identification protocol, as a Sigma
protocol, the secret key is $x \in \mathbb{Z}/q_n$, the public key is $y = g_n^x$, and the verifier
accepts a conversation $(I, c, z)$ when $g_n^z (y^c)^{-1} = I$. An impersonation adversary $A$ maps
$y \in G_n$ and coins $s \in S_n$ to a commitment $A_1(y, s) \in G_n$, and a challenge $c$ to an
answer $A_2(y, s, c) \in \mathbb{Z}/q_n$. In the direct-attack game $x$, $s$ and $c \in C_n$ are
uniform and independent, and the advantage $\varepsilon$ of $A$ is the probability that the verifier
accepts $(A_1(y, s), c, A_2(y, s, c))$. The discrete-logarithm algorithm $B$ made from $A$ maps
$h \in G_n$ and coins $(s, c, c') \in S_n \times C_n \times C_n$ to
$(A_2(h, s, c) - A_2(h, s, c'))(c - c')^{-1}$; its advantage $\varepsilon'$ in the
discrete-logarithm experiment is the probability that $g_n^{B(g_n^x, \omega)} = g_n^x$ for
$x \in \mathbb{Z}/q_n$ and coins $\omega$ uniform and independent.

The running time of $B$ is counted on a program $P$ that calls $A$. On $h$ and $(s, c, c')$, $P$
runs $A$ with the public key $h$ and the coins $s$ on the challenge $c$, and again with the same key
and coins on the challenge $c'$, which gives the answers $z$ and $z'$; it then computes $z - z'$,
$c - c'$, $(c - c')^{-1}$ and $(z - z')(c - c')^{-1}$ in $\mathbb{Z}/q_n$. Each run of $A$ with a
key $y$ and coins $s$ on a challenge $c$, which stands for both moves of $A$ (its commitment and its
answer to $c$), is charged a cost $t_A(y, s, c) \in \mathbb{N}$, given arbitrarily, and each
subtraction, inversion and multiplication in $\mathbb{Z}/q_n$ is charged $t_-$, $t_{\mathrm{inv}}$
and $t_\times$ respectively; nothing else is charged, and the coins are the input of $B$. A
function of $n$ is negligible when for every $k$ it is at most $1/n^k$ for all large $n$. Then:

1. for all $n$ and $A$: with the answers of $A$, $P$ outputs $B(h, (s, c, c'))$ on every input; its
   cost is $t_A(h, s, c) + t_A(h, s, c') + 2 t_- + t_{\mathrm{inv}} + t_\times$, and at most
   $2T + 2 t_- + t_{\mathrm{inv}} + t_\times$ when every run of $A$ costs at most $T$; and
   $\varepsilon' \ge \varepsilon^2 - \varepsilon / N_n$ and
   $\varepsilon \le 1/N_n + \sqrt{\varepsilon'}$;
2. take any class of admissible families $(A_n)_n$ of impersonation adversaries and any class of
   admissible families of discrete-logarithm algorithms with coins in $S_n \times C_n \times C_n$,
   such that the algorithms $B$ made from an admissible family form an admissible family. If every
   admissible family of discrete-logarithm algorithms has negligible advantage (the
   discrete-logarithm assumption) and $1/N_n$ is negligible, then every admissible family of
   impersonation adversaries has negligible advantage: the protocol is secure against direct
   attacks;
3. for all $n$ and $x$, the honest conversation $(g_n^k, c, cx + k)$, for $(k, c)$ uniform on
   $\mathbb{Z}/q_n \times C_n$, has the distribution of the simulated conversation
   $(g_n^s (y^c)^{-1}, c, s)$, for $(c, s)$ uniform on $C_n \times \mathbb{Z}/q_n$: the protocol is
   honest-verifier zero knowledge;
4. an eavesdropping adversary is an impersonation adversary whose two moves also take $Q_n$
   conversations; in the eavesdropping game they are honest conversations
   $(g_n^{k_i}, c_i, c_i x + k_i)$, with all $k_i \in \mathbb{Z}/q_n$ and $c_i \in C_n$ uniform and
   independent of each other and of $x$, $s$ and $c$, and the advantage is again the probability
   that the verifier accepts. From an eavesdropping adversary $A$ let $A'$ be the impersonation
   adversary with coins in $S_n \times (C_n \times \mathbb{Z}/q_n)^{Q_n}$ that runs $A$ on the
   simulated conversations $(g_n^{s_i} (y^{c_i})^{-1}, c_i, s_i)$ given by its coins, and $B'$ the
   discrete-logarithm algorithm made from $A'$ as $B$ is made from $A$. Take any class of admissible
   families of eavesdropping adversaries and any class of admissible families of discrete-logarithm
   algorithms with coins in $S_n \times (C_n \times \mathbb{Z}/q_n)^{Q_n} \times C_n \times C_n$,
   such that the algorithms $B'$ made from an admissible family form an admissible family. If every
   admissible family of these discrete-logarithm algorithms has negligible advantage and $1/N_n$ is
   negligible, then every admissible family of eavesdropping adversaries has negligible advantage:
   the protocol is secure against eavesdropping attacks.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.4
(Theorem 19.1; Section 19.1.1, Theorems 19.3 to 19.5)][boneh2017graduate] (not read; unverified).
-/
theorem secure_against_direct_attacks_with_time (Q : ℕ → ℕ) :
    (∀ n (A : Impersonator (G n) (q n) (S n)),
      (∀ (h : G n) (ω : S n × C n × C n),
        (rewindProgram (C n) h ω).eval (RewindOp.answer A) = rewindSolver (C n) A h ω) ∧
      (∀ (tA : G n → S n → ZMod (q n) → ℕ) (tSub tInv tMul : ℕ) (h : G n)
          (ω : S n × C n × C n),
        (rewindProgram (C n) h ω).cost (RewindOp.answer A) (RewindOp.weight tA tSub tInv tMul) =
          tA h ω.1 ω.2.1 + tA h ω.1 ω.2.2 + (2 * tSub + tInv + tMul)) ∧
      (∀ (tA : G n → S n → ZMod (q n) → ℕ) (T : ℕ), (∀ y s c, tA y s c ≤ T) →
        ∀ (tSub tInv tMul : ℕ) (h : G n) (ω : S n × C n × C n),
          (rewindProgram (C n) h ω).cost (RewindOp.answer A)
              (RewindOp.weight tA tSub tInv tMul) ≤
            2 * T + (2 * tSub + tInv + tMul)) ∧
      winProb (directAttackGame (hg n) (C n) A) ^ 2 -
          winProb (directAttackGame (hg n) (C n) A) / (C n).card ≤
        dlogAdvantage (q n) (g n) (rewindSolver (C n) A) ∧
      winProb (directAttackGame (hg n) (C n) A) ≤
        1 / (C n).card + √(dlogAdvantage (q n) (g n) (rewindSolver (C n) A))) ∧
    (∀ (AdmA : ((n : ℕ) → Impersonator (G n) (q n) (S n)) → Prop)
        (AdmB : ((n : ℕ) → G n → S n × C n × C n → ZMod (q n)) → Prop),
      (∀ A, AdmA A → AdmB fun n => rewindSolver (C n) (A n)) →
      AsymptoticallySecure
        (fun n (B : G n → S n × C n × C n → ZMod (q n)) => dlogAdvantage (q n) (g n) B) AdmB →
      NegligibleAdv (fun n => 1 / ((C n).card : ℝ)) →
      AsymptoticallySecure
        (fun n (A : Impersonator (G n) (q n) (S n)) => winProb (directAttackGame (hg n) (C n) A))
        AdmA) ∧
    (∀ n (x : ZMod (q n)),
      (uniformOfFintype (ZMod (q n) × C n)).map
          (fun kc => honestTranscript (g n) x (kc.1, kc.2)) =
        (uniformOfFintype (C n × ZMod (q n))).map fun cs =>
          simTranscript (g n) (gpow (g n) x) (cs.1, cs.2)) ∧
    (∀ (AdmE : ((n : ℕ) → Eavesdropper (G n) (q n) (Q n) (S n)) → Prop)
        (AdmB : ((n : ℕ) → G n → (S n × (Fin (Q n) → C n × ZMod (q n))) × C n × C n →
          ZMod (q n)) → Prop),
      (∀ A, AdmE A → AdmB fun n => rewindSolver (C n) ((A n).toImpersonator (g n) (C n))) →
      AsymptoticallySecure
        (fun n (B : G n → (S n × (Fin (Q n) → C n × ZMod (q n))) × C n × C n → ZMod (q n)) =>
          dlogAdvantage (q n) (g n) B) AdmB →
      NegligibleAdv (fun n => 1 / ((C n).card : ℝ)) →
      AsymptoticallySecure
        (fun n (A : Eavesdropper (G n) (q n) (Q n) (S n)) =>
          winProb (eavesdropGame (hg n) (C n) A)) AdmE) := by
  obtain ⟨hbound, hdirect, hzk, heav⟩ := secure_against_direct_attacks hg C S Q
  exact ⟨fun n A => ⟨eval_rewindProgram (C n) A,
      fun tA tSub tInv tMul h ω =>
        cost_rewindProgram (C n) (RewindOp.answer A) tA tSub tInv tMul h ω,
      fun _ _ hT tSub tInv tMul h ω =>
        cost_rewindProgram_le (C n) (RewindOp.answer A) hT tSub tInv tMul h ω,
      (hbound n A).1, (hbound n A).2⟩, hdirect, hzk, heav⟩

end Asymptotic

end Cslib.Crypto.Identification.Schnorr
