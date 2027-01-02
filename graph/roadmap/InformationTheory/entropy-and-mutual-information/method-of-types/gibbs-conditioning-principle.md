# Gibbs' conditioning principle (finite alphabet)

Let $Q > 0$ be positive real weights on a finite alphabet (dropping $\sum Q = 1$, $P^* \in \overline{\Gamma}$, and $D(P^* \| Q) = r$ is derived here), with
product weights $Q^n(x) = \prod_{j < n} Q(x_j)$, and let $\Gamma$ be a set of distributions
satisfying (III.21) with rate $r$ defined using the original weights $Q$ as in
[Sanov's theorem for finite alphabets](sanov-theorem-for-finite-alphabets.md):
$r \le D(P\|Q)$ on $\Gamma$, and $n$-types $s_n$, in $\Gamma$ for all large $n$, with
$D(P_{s_n}\|Q) \to r$ (so $r = D(\Gamma \| Q)$). Suppose every point $P$ in the closure of
$\Gamma$ at level $D(P \| Q) = r$ equals $P^*$ (membership and attainment follow automatically
and are not separate premises). Then for every $k$ and every word $y$ of length $k$ (interpreting
the ratio via normalized weights $Q / \sum_a Q(a)$ gives the conditional probability for $n$
independent draws from the normalized distribution),

$$\frac{Q^n\{x : P_x \in \Gamma,\ x_0 \dots x_{k-1} = y\}}{Q^n\{x : P_x \in \Gamma\}} \longrightarrow \prod_{i<k} P^*(y_i),$$

that is, conditioned on the event $P_x \in \Gamma$, the first $k$ draws are asymptotically
i.i.d. with law $P^*$. It is weaker than the source in one respect: it assumes $Q > 0$, while Csiszár allows any $Q$.

## Background

- [I-projection: support and Pythagorean inequality](../../information-inequalities/i-projections/pythagorean-inequality-for-i-projections.md):
  when $\Gamma$ is convex, $P^*$ is the I-projection of $Q$ on the closure of $\Gamma$, and the
  Pythagorean inequality is the step of the classical proof that forces types near the minimum to
  concentrate near $P^*$.

## Sources

- I. Csiszár, "The method of types", *IEEE Trans. Inform. Theory* 44(6) (1998), 2505–2523, Corollary to Theorem III.3.
- I. Csiszár, "Sanov property, generalized I-projection and a conditional limit theorem",
  *Ann. Probab.* 12 (1984), 768–793: the general version; not consulted for this statement.
