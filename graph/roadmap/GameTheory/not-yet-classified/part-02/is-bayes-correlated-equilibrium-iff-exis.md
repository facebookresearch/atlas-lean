# Bayes correlated equilibria are the Bayes Nash behavior of expanded information structures

Let $G$ be a basic game, with finitely many players $i$, finite action sets $A_i$,
the action profiles $a \in A = \prod_i A_i$, utilities $u_i(a, \theta)$ for the payoff states
$\theta$ of a finite set $\Theta$, and a prior $\psi$ on $\Theta$ with full support, and let
$S = (T, \pi)$ be an information structure, with finite signal sets $T_i$, the signal profiles
$t \in T = \prod_i T_i$ and, for each state $\theta$, a distribution $\pi(\cdot \mid \theta)$ on
$T$. A decision rule $\sigma$ of $(G, S)$ gives a distribution $\sigma(\cdot \mid t, \theta)$ on $A$
for each signal profile $t$ and state $\theta$; it is a Bayes correlated equilibrium of $(G, S)$
if it is obedient: for every player $i$, every signal $t_i \in T_i$ and all actions
$a_i, a_i' \in A_i$,

$$
\sum_{a_{-i}, t_{-i}, \theta} \psi(\theta)\, \pi((t_i, t_{-i}) \mid \theta)\,
  \sigma((a_i, a_{-i}) \mid (t_i, t_{-i}), \theta)\,
  \bigl[u_i((a_i, a_{-i}), \theta) - u_i((a_i', a_{-i}), \theta)\bigr] \ge 0 .
$$

Here and below, $t_{-i} = (t_j)_{j \ne i}$ and $a_{-i} = (a_j)_{j \ne i}$ range over the signals
and actions of the players other than $i$, $(t_i, t_{-i})$ and $(a_i, a_{-i})$ are the profiles
they form with $t_i$ and $a_i$, and $(a_i', a_{-i})$ replaces $a_i$ by $a_i'$.

An information structure $S^* = (T^*, \pi^*)$ is a combination of $S^1 = (T^1, \pi^1)$ and
$S^2 = (T^2, \pi^2)$ if $T_i^* = T_i^1 \times T_i^2$ for every player $i$, writing a signal
profile of $S^*$ as a pair $(t^1, t^2)$ of signal profiles $t^1 = (t_j^1)_j$ of $S^1$ and
$t^2 = (t_j^2)_j$ of $S^2$ (player $j$'s signal being $(t_j^1, t_j^2)$), and $\pi^*$ has the
marginals $\pi^1$ and $\pi^2$: $\sum_{t^2 \in T^2} \pi^*(t^1, t^2 \mid \theta) =
\pi^1(t^1 \mid \theta)$ and $\sum_{t^1 \in T^1} \pi^*(t^1, t^2 \mid \theta) =
\pi^2(t^2 \mid \theta)$ for all $t^1 \in T^1$, $t^2 \in T^2$ and $\theta \in \Theta$; it is an
expansion of $S^1$ if it is a combination of $S^1$ and some information structure $S^2$. A
behavioral strategy profile of $(G, S^*)$ is $\beta = (\beta_i)_i$ with a distribution
$\beta_i(\cdot \mid t_i)$ on $A_i$ for each $t_i \in T_i^*$; it is a Bayes Nash equilibrium of
$(G, S^*)$ if, for every player $i$, every $t_i \in T_i^*$ and every $a_i \in A_i$ with
$\beta_i(a_i \mid t_i) > 0$, the action $a_i$ maximizes

$$
\sum_{a_{-i}, t_{-i}, \theta} \psi(\theta)\, \pi^*((t_i, t_{-i}) \mid \theta)
  \prod_{j \ne i} \beta_j(a_j \mid t_j)\, u_i((a_i', a_{-i}), \theta)
$$

over $a_i' \in A_i$. When $S^*$ is a combination of $S^1$ and $S^2$, a behavioral strategy
profile $\beta$ of $(G, S^*)$ induces the decision rule $\sigma$ of $(G, S^1)$ if

$$
\sigma(a \mid t^1, \theta) = \frac{\sum_{t^2 \in T^2} \pi^*(t^1, t^2 \mid \theta)
  \prod_j \beta_j(a_j \mid t_j^1, t_j^2)}{\pi^1(t^1 \mid \theta)}
$$

for every action profile $a = (a_j)_j$ whenever $\pi^1(t^1 \mid \theta) > 0$. Then a decision
rule $\sigma$ of $(G, S)$ is a Bayes correlated equilibrium of $(G, S)$ if and only if there are
an expansion $S^*$ of $S$ and a Bayes Nash equilibrium of $(G, S^*)$ that induces $\sigma$.

## Sources

- D. Bergemann and S. Morris, *Bayes correlated equilibrium and the comparison of information structures in games*, Theoretical Economics 11(2) (2016) 487–522, in the published version (the version read): Theorem 1 (p. 495), with Definitions 1 and 2 (p. 493), Definitions 3–5 (p. 494) and the induced decision rule (p. 495), which are stated there for players $1, \ldots, I$ with finite sets of actions, signals and states.
