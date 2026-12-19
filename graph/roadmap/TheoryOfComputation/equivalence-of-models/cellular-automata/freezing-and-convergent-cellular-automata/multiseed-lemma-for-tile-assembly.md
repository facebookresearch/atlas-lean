# Multiseed lemma for tile assembly systems

When a seed assembly embeds a sequence of non-interfering subseeds in a generalized tile assembly system, the terminal assemblies of the combined system are exactly the sums of the multiseed with independent terminal assemblies grown from each embedded subseed.

Let $T \subseteq T'$ be sets of tile types, let $\tau \in \mathbb{N}$, and let $\vec\sigma = (\sigma_i \mid 0 \le i < k)$ be a sequence of $\tau$-$T$-assemblies in the [abstract tile assembly model](abstract-tile-assembly-model.md), where $k \in \mathbb{Z}^+ \cup \{\infty\}$. A $\tau$-$T'$-assembly $\sigma^*$ is a *$\vec\sigma$-$T$-$T'$-multiseed* if, writing $\mathcal{T}^* = (T', \sigma^*, \tau)$ and $\mathcal{T}_i = (T, \sigma_i, \tau)$ for each $0 \le i < k$, the following five conditions hold:

1. for every $0 \le i < k$, $\sigma_i \sqsubseteq \sigma^*$;
2. for all distinct $i, j$ ($0 \le i, j < k$), all $\alpha \in \mathcal{A}[\mathcal{T}_i]$ and $\alpha' \in \mathcal{A}[\mathcal{T}_j]$, and all $\vec m \in \mathrm{dom}\,\alpha$ and $\vec m' \in \mathrm{dom}\,\alpha'$, if $\vec m - \vec m' \in U_2 \cup \{(0, 0)\}$ then $\vec m, \vec m' \in \mathrm{dom}\,\sigma^*$;
3. for every $0 \le i < k$ and every $\alpha \in \mathcal{A}[\mathcal{T}_i]$, there exists $\alpha^* \in \mathcal{A}[\mathcal{T}^*]$ such that $\alpha \sqsubseteq \alpha^*$;
4. for every $\alpha^* \in \mathcal{A}[\mathcal{T}^*]$, there exists a family $(\alpha_i)_{0 \le i < k}$ with $\alpha_i \in \mathcal{A}[\mathcal{T}_i]$ for each $0 \le i < k$ such that $\alpha^* \sqsubseteq \sigma^* + \sum_{0 \le i < k} \alpha_i$;
5. for every $\alpha \in \mathcal{A}[\mathcal{T}^*]$, $\alpha^{-1}(T' \setminus T) \subseteq \mathrm{dom}\,\sigma^*$.

**Lemma (Lathrop, Lutz, Patitz and Summers).** Let $T \subseteq T'$ be sets of tile types, $\tau \in \mathbb{N}$, and $\vec\sigma = (\sigma_i \mid 0 \le i < k)$ ($k \in \mathbb{Z}^+ \cup \{\infty\}$) a sequence of $\tau$-$T$-assemblies. If $\sigma^*$ is a $\vec\sigma$-$T$-$T'$-multiseed, with $\mathcal{T}^* = (T', \sigma^*, \tau)$ and $\mathcal{T}_i = (T, \sigma_i, \tau)$ for $0 \le i < k$, then

$$
\mathcal{A}_\square[\mathcal{T}^*] = \left\{\sigma^* + \sum_{0 \le i < k} \alpha_i \;\middle|\; \alpha_i \in \mathcal{A}_\square[\mathcal{T}_i] \text{ for every } 0 \le i < k\right\}.
$$

## Depends on

- [Abstract tile assembly model](abstract-tile-assembly-model.md)

## Proof depends on

- [Directed tile assembly systems have a unique terminal assembly](directed-tile-assembly-systems-have-unique-terminal-assembly.md)

## Sources

- James I. Lathrop, Jack H. Lutz, Matthew J. Patitz and Scott M. Summers, "Computability and Complexity in Self-Assembly", *Theory of Computing Systems* 48(3) (2011), 617-647, doi:[10.1007/s00224-010-9252-0](https://doi.org/10.1007/s00224-010-9252-0); read in the authors' manuscript copy (<http://www.self-assembly.net/mpatitz/papers/CCSA_journal.pdf>, 29 pp.): Section 3, definition of multiseed and Lemma 3.2 (pp. 4-5).
- Scott M. Summers, *Universality in Algorithmic Self-Assembly*, Ph.D. dissertation, Iowa State University, 2010 (<https://dr.lib.iastate.edu/server/api/core/bitstreams/4f8a8c59-2237-4d97-8a01-5bbd6b5c2301/content>): Chapter 3, Section 3.3, Lemma 5 (pp. 18-21).
