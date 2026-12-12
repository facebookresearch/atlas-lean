# Hart–Mansour: uncoupled Nash equilibrium procedures need exponential communication

Players who each know only their own payoff function and communicate only through publicly observed actions need, in the worst case over a family of n-player binary-action games, a number of transmitted bits exponential in n to reach a pure Nash equilibrium, or an exact mixed Nash equilibrium.

**Theorem (Hart and Mansour, 2010).** Fix $n \ge 2$ players with finite action sets $A_i$, $|A_i| \ge 2$. A *Nash equilibrium procedure* for a family $\mathcal G$ of games is an uncoupled protocol: the input is a game $G = (u_1, \dots, u_n) \in \mathcal G$, each player $i$ initially knows only $n$, the action sets, the family $\mathcal G$ and its own payoff function $u_i : A \to \mathbb R$; in each round $t$ every player chooses an action $a_{i,t} \in A_i$ as a function of $u_i$ and the history, and all players observe the joint action. When the procedure terminates, each player outputs a pure action (or, in a pure procedure, the declaration that no pure Nash equilibrium exists), respectively a mixed action, and the outputs must form a pure, respectively mixed, Nash equilibrium of $G$. The communication complexity $\mathrm{CC}(\Pi, \mathcal G)$ of a procedure $\Pi$ is the worst case over $G \in \mathcal G$ of the number of bits transmitted until termination, and $\mathrm{CC}(\mathrm{PURE}, \mathcal G)$, $\mathrm{CC}(\mathrm{MIXED}, \mathcal G)$ are the minima over pure, respectively mixed, procedures. Thus every lower bound below says: for every procedure there is a game in the family on which it transmits that many bits. Let $\Gamma^n_s$ be the family of all $n$-player games with at most $s$ actions per player.

1. $\mathrm{CC}(\mathrm{PURE}, \Gamma^n_s) \ge \mathrm{CC}(\mathrm{PURE}, \Gamma^n_2) = \Omega(2^n)$ for every $s \ge 2$; measured in rounds, every pure procedure on $\Gamma^n_2$ needs $\Omega(2^n / n)$ rounds in the worst case.
2. Restricted to the class $\mathrm{FIP}^n_s$ of $s$-action games with the finite improvement property (which always have pure Nash equilibria), $\mathrm{CC}(\mathrm{PURE}, \mathrm{FIP}^n_s) = \Omega(2^{n/2})$ for every $s \ge 4$.
3. For every $n \ge 2$ there is a family $\mathcal U^n$ of binary-action games whose payoff entries take two possible values each (encoding $1$ bit) and are rationals of $O(n)$ bits, such that $\mathrm{CC}(\mathrm{MIXED}, \mathcal U^n) = \Omega(2^n)$.
4. These bounds are tight up to a factor $n$: an enumeration procedure gives $\mathrm{CC}(\mathrm{PURE}, \Gamma^n_2) \le n 2^n$, and broadcasting all payoffs gives $\mathrm{CC}(\mathrm{MIXED}, \mathcal U) \le r n 2^n$ for every family $\mathcal U$ of binary-action games whose payoff entries take at most $2^r$ values each.

The lower bounds in 1 and 3 also hold for randomized procedures, with communication measured in expectation. They concern exact equilibria; for approximate Nash equilibria the source leaves the question open.

## Expansion

For 1, a deterministic procedure is a multiparty protocol in which each round broadcasts at most $\log_2 |A|$ bits and at least one, so rounds and bits differ by at most this factor. The bound comes from the matching-pennies reduction from set disjointness over the universe $S = \{0,1\}^n$ of joint actions. The players are split into two halves $T_1, T_2$; given $S_1, S_2 \subseteq S$, every player of $T_\ell$ receives payoff $2$ on joint actions in $S_\ell$, and outside $S_\ell$ two distinguished players of $T_\ell$ play matching pennies. Then the pure Nash equilibria of the game are exactly the joint actions in $S_1 \cap S_2$, and two agents simulating $T_1$ and $T_2$ turn any pure procedure into a two-party protocol for disjointness on $S$, whose communication complexity is $|S| = 2^n$. Item 2 uses a more complex construction that keeps the finite improvement property while still encoding disjointness.

For 3, the family consists of modified Jordan games $J_n(f)$: every player $i \ne 2$ wants to match player $i-1$ (cyclically) and player $2$ wants to mismatch player $1$, with an extra payoff $f(a_3, \dots, a_n) \in [0, 1)$ to player $2$ when $a_1 = a_2 = 1$. Each $J_n(f)$ has a unique Nash equilibrium, in which every player other than player $1$ mixes uniformly and player $1$ plays action $1$ with probability $1/(2 - \mu(f))$, where $\mu(f)$ is the average of $f$. The family $\mathcal U^n$ is built from $2^{2^{n-2}}$ functions $f$ whose games have pairwise distinct equilibria, so a correct procedure needs distinct transcripts for them, which forces $\Omega(2^n)$ bits. For randomized procedures the disjointness lower bound remains linear in the universe size and the counting argument applies unchanged.

Key unstated prerequisites needed before this node is ready for formalization:

- A formal model of uncoupled procedures as multiparty protocols communicating by broadcast actions, with the relation between rounds and bits.
- The communication complexity of set disjointness, deterministic and randomized, on a universe of size $2^{\Theta(n)}$.
- Uniqueness of the Nash equilibrium of the modified Jordan games and the counting argument over the family of functions $f$.
- The construction of finite-improvement games encoding disjointness, for item 2.

## Depends on

- [Mixed Nash equilibrium](../nash-s-theorem/is-mixed-nash.md)
- [Uncoupled dynamics do not lead to Nash equilibrium](../adaptive-heuristics/not-exists-uncoupled-stable-dynamic.md)

## Proof depends on

- [Mixed Nash equilibrium](../nash-s-theorem/is-mixed-nash.md)
- [Uncoupled dynamics do not lead to Nash equilibrium](../adaptive-heuristics/not-exists-uncoupled-stable-dynamic.md)
- [Deterministic communication complexity](../../../TheoryOfComputation/communication-complexity/deterministic-communication-protocols/comm-complexity.md)
- [Randomized communication complexity of disjointness](../../../TheoryOfComputation/communication-complexity/randomized-communication-protocols/rand-complexity-disj-fn-ge.md)

## Sources

- Sergiu Hart and Yishay Mansour, "How long to equilibrium? The communication complexity of uncoupled equilibrium procedures", *Games and Economic Behavior* 69(1), 2010, 107–126, [https://doi.org/10.1016/j.geb.2007.12.002](https://doi.org/10.1016/j.geb.2007.12.002) (Section 2.3 for the model; Proposition 2; Theorems 3, 4 and 10, with Claim 6 and Lemma 11; Propositions 15 and 16; Section 8.1 for randomized procedures and Section 8.3 for approximate equilibria).
