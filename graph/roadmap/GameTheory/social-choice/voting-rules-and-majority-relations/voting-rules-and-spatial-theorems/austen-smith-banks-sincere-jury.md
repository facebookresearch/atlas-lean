# Austen-Smith-Banks insincerity in Condorcet juries

In the Condorcet jury model with private signals and common interests, voting according to one's own signal is an equilibrium of majority rule only under a sharp inequality conditioning on being pivotal, which generally fails.

**Setting.** An odd number $n=2k+1\ge 3$ of jurors choose between alternatives $A$ and $B$ by simple majority. The state is $\omega\in\{A,B\}$ with prior $\pi=P(\omega=A)\in(0,1)$. Conditionally on $\omega$, each juror independently observes a signal $s\in\{a,b\}$ with

$$
P(a\mid A)=q_A,\qquad P(b\mid B)=q_B,\qquad q_A,q_B\in\left(\tfrac12,1\right).
$$

Every juror receives payoff $1$ if the outcome equals the state and $0$ otherwise. Informative voting means voting $A$ after $a$ and $B$ after $b$; sincere voting means voting for the state that is more likely given one's own signal alone.

**Theorem (Austen-Smith and Banks 1996).** Informative voting by all jurors is a Bayesian Nash equilibrium of majority rule if and only if

$$
\pi\, q_A^{k+1}(1-q_A)^{k}\ \ge\ (1-\pi)\, q_B^{k}(1-q_B)^{k+1}\quad\text{and}\quad \pi\, q_A^{k}(1-q_A)^{k+1}\ \le\ (1-\pi)\, q_B^{k+1}(1-q_B)^{k}.
$$

In particular there are parameters for which sincere voting coincides with informative voting but is not an equilibrium, so sincere voting is in general not rational.

**Conventions.** A juror's vote matters only when the other $2k$ votes split $k$ to $k$; the inequalities compare posterior probabilities of $A$ and $B$ given that pivotal event and one's own signal. Equality means indifference and still allows a best response. If $q_A\neq q_B$, the inequalities fail for all large $k$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Austen-Smith, D., Banks, J. S. (1996). Information aggregation, rationality, and the Condorcet jury theorem. American Political Science Review 90, 34-45 (original source; no verified link available).
- Related record on strategic information aggregation in the same model: [Consequences of the Condorcet Jury Theorem for Beneficial Information Aggregation by Rational Agents (McLennan, APSR 1998)](https://doi.org/10.2307/2585673).
