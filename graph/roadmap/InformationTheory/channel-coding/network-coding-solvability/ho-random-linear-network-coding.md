# Ho et al. random linear network coding

Choosing local network-coding coefficients uniformly at random from a finite field with more elements than receivers solves a feasible multicast problem with probability at least one minus the number of receivers over the field size, raised to the number of links carrying random coefficients.

**Theorem (Ho et al., 2006).** Consider a multicast problem on a finite directed acyclic graph with unit-capacity edges, a source with $h \ge 1$ message symbols over $\mathbb{F}_q$, and $d \ge 1$ receivers, and a linear network code in which the local coding coefficients on some links are fixed and all coefficients on the remaining $\eta$ links (the *randomized links*) are variables $\xi$. Assume that the fixed coefficients admit a valid solution over some extension field — equivalently, by the Koetter–Médard criterion, each receiver $j \in \{1, \dots, d\}$ has an $h \times m_j$ transfer matrix $M_j(\xi)$ of full row rank $h$ over $\mathbb{F}_q(\xi)$, so there exists an $h \times h$ minor $\Delta_j(\xi)$ of $M_j(\xi)$ that is a nonzero polynomial in $\xi$ (equivalently, with receiver decoding variables included as in Ho et al., the product of the $d$ receiver determinants is a nonzero polynomial). If $q > d$ and the variables $\xi$ are chosen independently and uniformly from $\mathbb{F}_q$, then the probability that every receiver can decode all $h$ symbols is at least

$$
\left(1 - \frac{d}{q}\right)^{\eta}.
$$

In particular, when all coefficients are randomized and every source-to-receiver min-cut is at least $h$, the success probability tends to $1$ as $q \to \infty$.

## Expansion

Fix one surviving nonzero $h \times h$ polynomial minor $\Delta_j(\xi)$ per receiver $j \in \{1, \dots, d\}$ (guaranteed to exist by feasibility over an extension field) and form the nonzero polynomial $P(\xi) = \prod_{j=1}^{d} \Delta_j(\xi)$. Nonvanishing of $P(\xi_0)$ is a sufficient event for every receiver to decode (a receiver with $m_j > h$ incoming edges may still decode even if a particular minor vanishes, as long as some $h \times h$ minor is nonzero). Grouping the variables by the link on which they appear, the multilinearity of the determinant in the transfer-matrix entries shows that $P$ has total degree at most $d$ in the variables of each randomized link jointly. Inducting over the $\eta$ randomized links in topological order and conditioning on previous link assignments that keep the remaining polynomial nonzero, the Schwartz–Zippel lemma shows that the next link's random coefficients preserve nonvanishing of the remaining polynomial with probability at least $1 - d/q$, yielding $\Pr[P(\xi_0) \ne 0] \ge (1 - d/q)^{\eta}$. The hypothesis that the fixed coefficients admit a solution is essential, since a fixed zero coefficient can disconnect a receiver and make every minor identically zero.

Key unstated prerequisites needed before this node is ready for formalization:

- Transfer-matrix criterion for decodability of a linear network code at each receiver.
- The per-link degree bound of the product of transfer determinants.
- Schwartz–Zippel-type bounds applied to groups of variables.

## Depends on

- [Koetter–Médard algebraic network coding](koetter-medard-algebraic-network-coding.md)

## Proof depends on

- [Koetter–Médard algebraic network coding](koetter-medard-algebraic-network-coding.md)

## Sources

- T. Ho, M. Médard, R. Koetter, D. R. Karger, M. Effros, J. Shi and B. Leong, "A random linear network coding approach to multicast", *IEEE Transactions on Information Theory* 52(10) (2006), 4413–4430, [doi:10.1109/TIT.2006.881746](https://doi.org/10.1109/TIT.2006.881746) (the theorem on the success probability of random coefficients, with its hypotheses on the fixed coefficients and on $q > d$).
