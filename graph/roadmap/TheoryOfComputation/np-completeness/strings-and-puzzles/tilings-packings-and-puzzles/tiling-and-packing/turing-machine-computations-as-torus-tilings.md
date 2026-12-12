# Nondeterministic Turing machine computations as torus tilings with an initial condition

For every nondeterministic one-tape Turing machine of a simple normal form there is a fixed domino system, and a linear-time translation of inputs into initial rows of tiles, such that an input is accepted within time $t_0$ and space $s_0$ exactly when tori of width at least $s_0 + 2$ and height at least $t_0 + 2$ can be tiled from that initial row, and no torus at all can be tiled when the input is rejected.

A *domino system* is a triple $\mathcal{D} = (D, H, V)$ of a finite set $D$ of tiles and two relations $H, V \subseteq D \times D$. For integers $s, t \ge 1$ let $U(s, t) = \mathbb{Z}_s \times \mathbb{Z}_t$ be the torus, with coordinates taken modulo $s$ and $t$. For a word $w = w_0 \cdots w_{n-1} \in D^n$ with $n \le s$, $\mathcal{D}$ *tiles $U(s, t)$ with initial condition $w$* if there is a map $\tau : U(s, t) \to D$ such that for all $(x, y) \in U(s, t)$:

1. $(\tau(x, y), \tau(x + 1, y)) \in H$;
2. $(\tau(x, y), \tau(x, y + 1)) \in V$;
3. $\tau(i, 0) = w_i$ for $0 \le i < n$.

A nondeterministic one-tape Turing machine $M$ with input alphabet $\Sigma$ is *simple* if its tape alphabet contains $\Sigma$ and a blank symbol not in $\Sigma$; it works on a tape infinite to the right only and never tries to move left from the leftmost cell $0$; at every stage of every computation there is an $s$ such that cells $0, \dots, s$ hold non-blank symbols and all other cells hold blanks; and it has a unique accepting configuration, in which it is in its unique accepting state, the tape holds only blanks and the head is on cell $0$. $M$ *accepts $x$ in time $t_0$ with space $s_0$* if some computation of $M$ on input $x$ reaches the accepting configuration in $t_0$ steps and visits at most $s_0$ tape cells.

Then for every simple nondeterministic one-tape Turing machine $M$ with input alphabet $\Sigma$ there are a domino system $\mathcal{D} = (D, H, V)$ and a reduction computable in linear time that maps each $x \in \Sigma^*$ to a word $w \in D^*$ with $|w| = |x|$, such that:

- if $M$ accepts $x$ in time $t_0$ with space $s_0$, then $\mathcal{D}$ tiles $U(s, t)$ with initial condition $w$ for all $s \ge s_0 + 2$ and $t \ge t_0 + 2$;
- if $M$ does not accept $x$, then $\mathcal{D}$ tiles $U(s, t)$ with initial condition $w$ for no $s, t \ge 2$.

The domino system depends only on $M$, not on $x$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. "These conditions do not restrict computational power. Every language accepted in time $T(n)$ and space $S(n)$ by some one-tape nondeterministic Turing machine is accepted within the same time and space bounds by a simple Turing machine, as long as $S(n), T(n) \ge 2n$." (Section 6.1.1, before Theorem 6.1.2.)

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2): Section 6.1.1 ("Domino Problems Revisited"): Definition 6.1.1, the definition of simple Turing machines, and Theorem 6.1.2 with its proof, including the remark that the domino system depends only on $M$.
