# Directed tile assembly systems have a unique terminal assembly

In the abstract tile assembly model, single-tile additions preserve stability exactly on the frontier, reachability partially orders assemblies and always extends to a terminal assembly, and directed systems are precisely those with a unique terminal assembly.

**Theorem (Lathrop, Lutz and Summers).** Let $T$ be a set of tile types and $\tau \in \mathbb{N}$ a temperature in the [abstract tile assembly model](abstract-tile-assembly-model.md).

1. For every $\alpha \in \mathcal{A}_T^\tau$, every $\vec m \in \mathbb{Z}^2 \setminus \mathrm{dom}\,\alpha$, and every $t \in T$, $\alpha + (\vec m \mapsto t) \in \mathcal{A}_T^\tau$ if and only if $\vec m \in \partial_t^\tau\alpha$; in particular, an assembly $\alpha \in \mathcal{A}_T^\tau$ is terminal if and only if $\partial^\tau\alpha = \emptyset$. Moreover, for every $\tau$-$T$-assembly sequence $\vec\alpha$, its result satisfies $\mathrm{res}(\vec\alpha) \in \mathcal{A}_T^\tau$.
2. The reachability relation $\to_{\tau,T}$ is a [partial order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md) on $\mathcal{A}_T^\tau$, and for every $\alpha \in \mathcal{A}_T^\tau$ there exists a terminal assembly $\alpha' \in \mathcal{A}_T^\tau$ such that $\alpha \to_{\tau,T} \alpha'$.
3. For any generalized tile assembly system $\mathcal{T} = (T, \sigma, \tau)$, $\mathcal{T}$ is directed if and only if $|\mathcal{A}_\square[\mathcal{T}]| = 1$, that is, $\mathcal{T}$ has a unique terminal assembly.

## Depends on

- [Abstract tile assembly model](abstract-tile-assembly-model.md)
- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)

## Proof depends on

None.

## Sources

- James I. Lathrop, Jack H. Lutz and Scott M. Summers, "Strict Self-Assembly of Discrete Sierpinski Triangles", *Theoretical Computer Science* 410(4-5) (2009), 384-405, doi:[10.1016/j.tcs.2008.09.062](https://doi.org/10.1016/j.tcs.2008.09.062); read in [arXiv:0903.1818v1](https://arxiv.org/abs/0903.1818v1): Section 2.2, Lemma 2.1 and the remark after Definition 8 (p. 4), Theorem 2.2, Lemma 2.3 and Theorem 2.4 (p. 5), noting that these basic facts appear with proofs in Paul W. K. Rothemund, *Theory and Experiments in Algorithmic Self-Assembly*, Ph.D. thesis, University of Southern California, 2001 (not read; unverified).
- James I. Lathrop, Jack H. Lutz, Matthew J. Patitz and Scott M. Summers, "Computability and Complexity in Self-Assembly", *Theory of Computing Systems* 48(3) (2011), 617-647, doi:[10.1007/s00224-010-9252-0](https://doi.org/10.1007/s00224-010-9252-0); read in the authors' manuscript copy (<http://www.self-assembly.net/mpatitz/papers/CCSA_journal.pdf>, 29 pp.): Section 2 (p. 3).
