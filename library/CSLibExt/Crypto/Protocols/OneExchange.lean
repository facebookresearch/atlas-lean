/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Negligible
public import Mathlib.Tactic.DeriveFintype

/-!
# Emulation with one exchange of bits

An environment, an intermediary and a single protocol party exchange bits in a fixed order.
Each is given by one finite program for all security parameters. The environment alone can scan
an auxiliary bit string. The observable result is the environment's final bit.

Source: R. Canetti,
[*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf),
UC/EasyUC Summer School, Boston University (2025), slides 17, 20–24 (output, interfaces, time and
emulation), 26–27 (ideal protocol and realization), and 50–53 (the dummy criterion and its proof).
The finite programs, gate costs and one-bit schedule are the model used here, not the tutorial's
machine semantics.
-/

@[expose] public section

namespace Cslib.Crypto.OneExchange

open Cslib.Crypto.Framework
open scoped Cslib.Probability.PMF

/-- **Uniform finite-register programs.**
An open or closed program with given input and output types is built from the following
instructions: a table between finite sets; a coin with no input and one bit of output; two
programs run in sequence; a program that returns its input alongside its result; or a loop
that repeats a program on one state type $q(k)$ times. Here $k$ is a natural security parameter
and $q$ is a fixed polynomial with natural coefficients. An open program can also scan $q(k)$
cells of an auxiliary bit string, updating a finite state with a bit or an end marker, or run a
closed program. The syntax does not depend on $k$. -/
inductive Program : Bool → Type → Type → Type 1 where
  | table {v α β} [Fintype α] [Fintype β] (f : α → β) : Program v α β
  | coin {v} : Program v Unit Bool
  | seq {v α β γ} (first : Program v α β) (next : Program v β γ) : Program v α γ
  | keep {v α β} (body : Program v α β) : Program v α (α × β)
  | loop {v α} (count : Polynomial ℕ) (body : Program v α α) : Program v α α
  | scan {α} [Fintype α] (count : Polynomial ℕ) (step : α → Option Bool → α) : Program true α α
  | embed {α β} (body : Program false α β) : Program true α β

/-- **Polynomial gate clock.**
The clock of an open or closed program is a polynomial with natural coefficients. A table or a
coin has clock $1$; sequencing adds clocks; keeping the input or embedding a closed program
leaves its clock unchanged. A loop with count polynomial $q$ and body clock $c$ has clock $qc$;
a scan with count polynomial $q$ has clock $q$. -/
noncomputable def Program.clock {v α β} : Program v α β → Polynomial ℕ
  | @Program.table _ _ _ _ _ _ | .coin => 1
  | .seq f g => f.clock + g.clock
  | .keep f | .embed f => f.clock
  | .loop p f => p * f.clock
  | @Program.scan _ _ p _ => p

/-- **Bounded scan of the auxiliary tape.**
Given a state update, an initial state $a$, a finite bit string $z$ and a natural number $n$,
the scan returns the state after $n$ updates, starting at $a$. Each update takes the next bit
of $z$ in order, or an end marker if no bit remains. When $n=0$ the result is $a$. -/
def scanPrefix {α : Type} (step : α → Option Bool → α) : ℕ → List Bool → α → α
  | 0, _, a => a
  | k + 1, z, a => scanPrefix step k z.tail (step a z.head?)

/-- **Output law of a finite-register program.**
For a natural security parameter $k$, a finite auxiliary bit string $z$ and an input $a$,
a program gives a probability distribution on outputs. A table returns its value at $a$;
a coin returns a fair bit. Sequencing samples the first output and runs the second program on it;
keeping the input pairs $a$ with the sampled output. A loop with count polynomial $q$ starts
at $a$ and runs its body $q(k)$ times, sampling at each step. A scan with count polynomial $q$
returns the state after $q(k)$ updates from $a$ along $z$, using end markers after the last bit.
Sequential stages and loop iterations use the same auxiliary string.
Every scan starts at its first cell, even after an earlier scan.
An embedded closed program runs on $a$ with empty auxiliary string. -/
noncomputable def Program.eval {v α β} (k : ℕ) (z : List Bool) : Program v α β → α → PMF β
  | @Program.table _ _ _ _ _ f, a => PMF.pure (f a)
  | .coin, _ => fairCoin
  | .seq f g, a => (f.eval k z a).bind (g.eval k z)
  | .keep f, a => (f.eval k z a).map (a, ·)
  | .loop p f, a => (fun μ : PMF _ => μ.bind (f.eval k z))^[p.eval k] (PMF.pure a)
  | @Program.scan _ _ p step, a => PMF.pure (scanPrefix step (p.eval k) z a)
  | .embed f, a => f.eval k [] a
termination_by structural c => c

/-- **Environment inputs and output table.**
An environment plan consists of a bit to send to the main party, a command bit for the
intermediary, and a table that takes the party's reply bit and the intermediary's report bit,
in that order, to the environment's output bit. -/
structure Plan where
  input : Bool
  command : Bool
  observe : Bool → Bool → Bool
  deriving Fintype

abbrev Environment := Program true Unit Plan
abbrev Intermediary := Program false Bool (Bool × (Bool → Bool))
abbrev Protocol := Program false (Bool × Bool) (Bool × Bool)

/-- **One-exchange execution law.**
At natural security parameter $k$ and finite auxiliary bit string $z$, sample an input bit $x$,
a command bit $m$ and an observation table $o$ from the environment $E$ on $z$. Run the
intermediary $A$ on $m$ to obtain a backdoor bit $u$ and a return table $r$. Run the protocol
$\pi$ on $(x,u)$ to obtain a reply bit $y$ and a backdoor reply bit $v$. Both $A$ and $\pi$
run at $k$ with empty auxiliary string. The execution law is the distribution of $o(y,r(v))$.

Source: R. Canetti,
[*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf),
UC/EasyUC Summer School, Boston University (2025), slides 17 and 20–21. The tutorial gives the
binary output and the environment, adversary and protocol interfaces; the fixed exchange of bits
and its two return tables are defined here. -/
noncomputable def exec (π : Protocol) (E : Environment) (A : Intermediary) (k : ℕ)
    (z : List Bool) : PMF Bool :=
  (E.eval k z ()).bind fun e => (A.eval k [] e.command).bind fun a =>
    (π.eval k [] (e.input, a.1)).map fun r => e.observe r.1 (a.2 r.2)

/-- **Closeness of final-bit ensembles.**
Let $X(k,z)$ and $Y(k,z)$ be distributions on bits, indexed by a natural security parameter $k$
and a finite auxiliary bit string $z$. They are close if there is a negligible rational-valued
function of $k$ bounding, for every $k$, the supremum over all $z$ of
$|\Pr[X(k,z)=1]-\Pr[Y(k,z)=1]|$. -/
def Close (X Y : ℕ → List Bool → PMF Bool) : Prop :=
  NegligibleAdv (fun k => ⨆ z, advantage (X k z) (Y k z))

/-- **Uniform threshold criterion for bit ensembles.**
For two families $X(k,z)$ and $Y(k,z)$ of bit distributions, let $k$ range over natural security
parameters and $z$ over finite auxiliary bit strings. The families are close if and only if for
every natural exponent $c$ there is a natural threshold $K$ such that, for all $k\ge K$ and
all $z$, the absolute difference of their probabilities of $1$ is at most $1/k^c$. Division by
zero has value zero.

Source: Derived here. -/
theorem close_iff {X Y : ℕ → List Bool → PMF Bool} : Close X Y ↔
    ∀ c : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ z, advantage (X k z) (Y k z) ≤ 1 / (k : ℝ) ^ c := by
  rw [Close, negligibleAdv_iff_eventually_le]
  constructor
  · intro h c
    obtain ⟨K, hK⟩ := h c
    refine ⟨K, fun k hk z => (le_ciSup (f := fun w => advantage (X k w) (Y k w)) ?_ z).trans
      (hK k hk)⟩
    exact ⟨1, by rintro _ ⟨w, rfl⟩; exact advantage_le_one _ _⟩
  · intro h c
    obtain ⟨K, hK⟩ := h c
    exact ⟨K, fun k hk => ciSup_le (hK k hk)⟩

/-- **Qualitative one-exchange emulation.**
A one-exchange protocol $\pi$ emulates a one-exchange protocol $\phi$ if for each intermediary
$A$ there is one simulator $S$ such that the following holds for every environment $E$: the
final-bit law of $\pi$ with $E,A$ is close to that of $\phi$ with $E,S$. For each $E$, closeness
bounds the absolute difference in probabilities of $1$ by a negligible function of the security
parameter, uniformly over the common auxiliary input.

Source: R. Canetti,
[*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf),
UC/EasyUC Summer School, Boston University (2025), slides 22–23, for the order of the simulator and
environment quantifiers in polynomial-time static-system emulation. Here they range over
finite-register programs for one exchange of bits. -/
def Emulates (π φ : Protocol) : Prop :=
  ∀ A : Intermediary, ∃ S : Intermediary, ∀ E : Environment, Close (exec π E A) (exec φ E S)

/-- **Quantitative one-exchange emulation.**
Let $\delta:\mathbb N\to\mathbb N$ be the overhead and $\varepsilon:\mathbb N\to\mathbb R$ the
slack. Write $c_P(k)$ for the gate clock of a program $P$ at natural security parameter $k$.
Protocol $\pi$ emulates protocol $\phi$ within these bounds if for every intermediary $A$ and
every $t_A:\mathbb N\to\mathbb N$ with $c_A(k)+1\le t_A(k)$ for all $k$, there exists one
simulator $S$ satisfying both conditions:

- For every $k$, $c_S(k)+1\le\delta(t_A(k))$.
- For every environment $E$, every $k$, every natural $t_E\ge c_E(k)+1$ and every finite
  auxiliary bit string $z$, the total variation distance between the final-bit laws of $\pi$
  with $E,A$ and $\phi$ with $E,S$, both at $(k,z)$, is strictly less than $\varepsilon(t_E)$.

Source: R. Canetti,
[*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf),
UC/EasyUC Summer School, Boston University (2025), slide 24, for simulator time and the strict total
variation bound in terms of environment time. The gate clocks and the extra unit
for each return lookup belong to this one-exchange model. -/
def EmulatesWithin (δ : ℕ → ℕ) (ε : ℕ → ℝ) (π φ : Protocol) : Prop :=
  ∀ (A : Intermediary) (tA : ℕ → ℕ), (∀ k, A.clock.eval k + 1 ≤ tA k) →
    ∃ S : Intermediary, (∀ k, S.clock.eval k + 1 ≤ δ (tA k)) ∧
      ∀ (E : Environment) (k tE : ℕ), E.clock.eval k + 1 ≤ tE → ∀ z,
        dist (exec π E A k z) (exec φ E S k z) < ε tE

/-- **One-exchange quantitative transitivity.**
Let $\pi$, $\phi$ and $\psi$ be one-exchange protocols, with overhead functions
$\delta_1,\delta_2:\mathbb N\to\mathbb N$ and slack functions
$\varepsilon_1,\varepsilon_2:\mathbb N\to\mathbb R$. If $\pi$ emulates $\phi$ with overhead
$\delta_1$ and slack $\varepsilon_1$, and $\phi$ emulates $\psi$ with overhead $\delta_2$ and
slack $\varepsilon_2$, then $\pi$ emulates $\psi$ with overhead $\delta_2\circ\delta_1$ and
pointwise slack $\varepsilon_1+\varepsilon_2$.

Source: Derived here. -/
theorem EmulatesWithin.trans {δ₁ δ₂ : ℕ → ℕ} {ε₁ ε₂ : ℕ → ℝ} {π φ ψ : Protocol}
    (h₁ : EmulatesWithin δ₁ ε₁ π φ) (h₂ : EmulatesWithin δ₂ ε₂ φ ψ) :
    EmulatesWithin (δ₂ ∘ δ₁) (ε₁ + ε₂) π ψ := by
  intro A tA hA
  obtain ⟨S, hS, hπ⟩ := h₁ A tA hA
  obtain ⟨T, hT, hφ⟩ := h₂ S (δ₁ ∘ tA) hS
  exact ⟨T, hT, fun E k tE hE z => (dist_triangle _ (exec φ E S k z) _).trans_lt
    (add_lt_add (hπ E k tE hE z) (hφ E k tE hE z))⟩

/-- **One-exchange ideal protocol.**
For a closed box $B$ from pairs of bits to pairs of bits, the ideal protocol $I_B$ applies an
identity table to the input pair, runs $B$ on that pair, then applies an identity table to the
output pair.

Source: R. Canetti,
[*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf),
UC/EasyUC Summer School, Boston University (2025), slide 26, for forwarding between the parties and
the ideal functionality. The pair of identity tables is the one-party, one-exchange construction
used here. -/
def idealProtocol (box : Program false (Bool × Bool) (Bool × Bool)) : Protocol :=
  ((Program.table id).seq box).seq (.table id)

/-- **Identity relays preserve the execution law.**
For every one-exchange box $B$, environment $E$, intermediary $S$, natural security parameter
$k$ and finite auxiliary bit string $z$, the final-bit law of the ideal protocol for $B$ with
$E,S$ at $(k,z)$ equals that of $B$ run directly as the protocol with the same $E,S,k,z$.

Source: Derived here. -/
theorem exec_idealProtocol (box : Protocol) (E : Environment) (S : Intermediary) (k : ℕ)
    (z : List Bool) : exec (idealProtocol box) E S k z = exec box E S k z := by
  simp [exec, idealProtocol, Program.eval, PMF.bind_pure]

/-- **One-exchange realization.**
A one-exchange protocol $\pi$ realizes a closed box $B$ from pairs of bits to pairs of bits when
$\pi$ qualitatively emulates the ideal protocol $I_B$. In $I_B$ the API input and reply are
relayed unchanged between the environment and $B$, and the backdoor input and reply pass
unchanged between the simulator and $B$.

Source: R. Canetti,
[*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf),
UC/EasyUC Summer School, Boston University (2025), slides 26–27, for the ideal forwarding parties,
the simulator's backdoor to the functionality and realization by emulation. Here there is one
party and one exchange of bits. -/
def Realizes (π : Protocol) (box : Program false (Bool × Bool) (Bool × Bool)) : Prop :=
  Emulates π (idealProtocol box)

/-- **Two-way forwarding intermediary.**
On command bit $m$ the dummy intermediary returns $m$ as the backdoor input and the identity
function on bits as its return table: a backdoor reply bit is reported unchanged.

Source: R. Canetti,
[*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf),
UC/EasyUC Summer School, Boston University (2025), slide 50, for the adversary that forwards in both
directions. The one-exchange model has a single party and forwards bits without addresses. -/
def dummy : Intermediary := .table fun m => (m, id)

-- Put A in the environment. Its return table becomes part of the environment's observation.
private def absorb (E : Environment) (A : Intermediary) : Environment :=
  E.seq <| (Program.keep ((Program.table Plan.command).seq (.embed A))).seq <|
    .table fun (e, a) => ⟨e.input, a.1, fun y v => e.observe y (a.2 v)⟩

-- Put A outside the dummy's simulator. The two return tables compose in reverse order.
private def wrap (A D : Intermediary) : Intermediary :=
  A.seq <| (Program.keep ((Program.table Prod.fst).seq D)).seq <|
    .table fun (a, s) => (s.1, a.2 ∘ s.2)

private theorem exec_absorb (π : Protocol) (E : Environment) (A D : Intermediary)
    (k : ℕ) (z : List Bool) : exec π (absorb E A) D k z = exec π E (wrap A D) k z := by
  simp [exec, absorb, wrap, Program.eval, PMF.bind_bind, PMF.bind_map, Function.comp_def]

private theorem exec_absorb_dummy (π : Protocol) (E : Environment) (A : Intermediary)
    (k : ℕ) (z : List Bool) : exec π (absorb E A) dummy k z = exec π E A k z := by
  simp [exec, absorb, dummy, Program.eval, PMF.bind_bind, PMF.bind_map]

/-- **Dummy sufficiency for one exchange.**
A one-exchange protocol $\pi$ emulates $\phi$ if and only if there is one intermediary $D$ such
that for every environment $E$, the final-bit law of $\pi$ with $E$ and the forwarding dummy is
close to that of $\phi$ with $E$ and $D$. For each $E$ the comparison is uniform over the common
auxiliary input as the security parameter grows; $D$ is chosen before $E$.

Source: R. Canetti,
[*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf),
UC/EasyUC Summer School, Boston University (2025), slide 50, for the qualitative dummy-adversary
criterion in static systems. The equivalence here is for one exchange of bits. -/
theorem emulates_iff_dummy (π φ : Protocol) : Emulates π φ ↔
    ∃ D : Intermediary, ∀ E : Environment, Close (exec π E dummy) (exec φ E D) := by
  refine ⟨fun h => h dummy, ?_⟩
  rintro ⟨D, hD⟩ A
  refine ⟨wrap A D, fun E => ?_⟩
  have h := hD (absorb E A)
  simpa only [close_iff, exec_absorb_dummy, exec_absorb (D := D)] using h

end Cslib.Crypto.OneExchange
