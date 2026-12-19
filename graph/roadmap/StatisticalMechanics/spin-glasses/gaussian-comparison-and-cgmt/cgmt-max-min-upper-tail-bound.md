# Max–min upper-tail bound in the Convex Gaussian Min-Max Theorem

**Lemma (Thrampoulidis, proof of Theorem 3.3.1(ii), Eq. (3.15) and the following sign reversal).** Let $S_w\subseteq\mathbb{R}^n$ and $S_u\subseteq\mathbb{R}^m$ be nonempty compact convex sets. Let $\psi:S_w\times S_u\to\mathbb{R}$ be continuous, convex in $w$ for each fixed $u$, and concave in $u$ for each fixed $w$. Let $A\in\mathbb{R}^{m\times n}$ have independent standard normal entries, and let $g\in\mathbb{R}^m$ and $h\in\mathbb{R}^n$ be independent standard Gaussian vectors. With $\|\cdot\|_2$ denoting the Euclidean norm, define

$$
\begin{aligned}
\Phi(A)&=\min_{w\in S_w}\max_{u\in S_u}\bigl(u^\top Aw+\psi(w,u)\bigr),\\
\phi^D(g,h)&=\max_{u\in S_u}\min_{w\in S_w}\bigl(\|w\|_2g^\top u+\|u\|_2h^\top w+\psi(w,u)\bigr).
\end{aligned}
$$

Then for every $c\in\mathbb{R}$,

$$
\mathbb{P}\bigl(\Phi(A)>c\bigr)\le 2\,\mathbb{P}\bigl(\phi^D(g,h)\ge c\bigr).
$$

## Depends on

- [Primary and auxiliary Gaussian bilinear min-max problems](gaussian-bilinear-primary-and-auxiliary-optimization.md): the Gaussian objectives and their dimensions

## Proof depends on

- [Convex Gaussian Min-Max Theorem (CGMT)](convex-gaussian-min-max-theorem.md): the lower-tail comparison with the two variable roles exchanged

## Proof

Convex–concave minimax equality permits exchanging the optimization order in $\Phi$. Negating the objective then writes $-\Phi(A)$ as a minimization over $u$ followed by a maximization over $w$, with matrix $-A^\top$ and offset $-\psi(w,u)$. Apply the CGMT lower-tail comparison at threshold $-c$. As in Eq. (3.15), simultaneous sign reversal of the two Gaussian vectors preserves their law. After that reversal, the auxiliary min–max value for the swapped problem is $-\phi^D(g,h)$, giving the stated bound.

## Sources

- C. Thrampoulidis, *Recovering Structured Signals in High Dimensions via Non-Smooth Convex Optimization: Precise Performance Analysis*, Ph.D. thesis, California Institute of Technology, 2016, [doi:10.7907/Z998850V](https://doi.org/10.7907/Z998850V), <https://thesis.caltech.edu/9836/07/main.pdf>: proof of Theorem 3.3.1(ii), p. 38, Eq. (3.15) and the sign reversal immediately after it, before the weak minimax inequality is applied.
