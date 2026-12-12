# Stable commutator length of an element in the derived subgroup

For an element $g$ in the commutator subgroup $[G, G]$ of a group $G$, the stable commutator length is $\mathrm{scl}_G(g) = \lim_{n \to \infty} \mathrm{cl}_G(g^n) / n$, where $\mathrm{cl}_G(x)$ is the least number of commutators whose product equals $x$.

**Definition (Bavard, 1991; Calegari, 2009).** Let $G$ be a group with commutator subgroup $[G, G] = \langle [x, y] \mid x, y \in G \rangle$.

1. For $x \in [G, G]$, the **commutator length** $\mathrm{cl}_G(x) \in \mathbb{N}$ is the least nonnegative integer $k$ such that $x = [a_1, b_1] \cdots [a_k, b_k]$ for some $a_i, b_i \in G$ (with $\mathrm{cl}_G(1) = 0$).
2. For $g \in [G, G]$, the **stable commutator length** of $g$ in $G$ is the limit

    $$
    \mathrm{scl}_G(g) = \lim_{n \to \infty} \frac{\mathrm{cl}_G(g^n)}{n} = \inf_{n \ge 1} \frac{\mathrm{cl}_G(g^n)}{n} \in [0, \infty),
    $$

    which exists by Fekete's subadditivity lemma because $\mathrm{cl}_G(g^{m+n}) \le \mathrm{cl}_G(g^m) + \mathrm{cl}_G(g^n)$ for all $m, n \ge 1$.
3. More generally, if $g \in G$ has a nonzero power $g^m \in [G, G]$ ($m \ge 1$), one extends $\mathrm{scl}_G(g) = \mathrm{scl}_G(g^m) / m$; otherwise $\mathrm{scl}_G(g) = +\infty$.

## Depends on

- [Products of at most $n$ commutators (Kourovka 14.15)](../../../commutators-and-engel-conditions/commutator-width/is-product-of-commutators.md)
- [Commutator width of the derived subgroup](../../../commutators-and-engel-conditions/commutator-width/commutator-width.md)

## Proof depends on

None.

## Sources

- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Definitions 2.1 and 2.2.
- Christophe Bavard, *Longueur stable des commutateurs*, Enseign. Math. (2) 37 (1991), 109–150, [DOI 10.5169/seals-58734](https://doi.org/10.5169/seals-58734), Section 1.
