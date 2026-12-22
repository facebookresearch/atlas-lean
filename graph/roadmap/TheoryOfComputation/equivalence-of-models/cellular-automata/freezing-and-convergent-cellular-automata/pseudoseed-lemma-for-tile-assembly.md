# Pseudoseed lemma for tile assembly systems

Replacing the seed assembly of a generalized tile assembly system by a pseudoseed leaves the set of terminal assemblies unchanged, enabling modular staged reasoning even when the intermediate assembly is infinite.

Let $\mathcal{T} = (T, \sigma, \tau)$ be a generalized tile assembly system in the [abstract tile assembly model](abstract-tile-assembly-model.md). An assembly $\sigma^* \in \mathcal{A}[\mathcal{T}]$ is a *pseudoseed* of $\mathcal{T}$ if, writing $\mathcal{T}^* = (T, \sigma^*, \tau)$, for every $\alpha \in \mathcal{A}[\mathcal{T}]$ there exists $\alpha' \in \mathcal{A}[\mathcal{T}^*]$ such that $\alpha \sqsubseteq \alpha'$.

**Lemma (Lathrop, Lutz, Patitz and Summers).** If $\sigma^*$ is a pseudoseed of a generalized tile assembly system $\mathcal{T} = (T, \sigma, \tau)$ and $\mathcal{T}^* = (T, \sigma^*, \tau)$, then

$$
\mathcal{A}_\square[\mathcal{T}] = \mathcal{A}_\square[\mathcal{T}^*].
$$

## Depends on

- [Abstract tile assembly model](abstract-tile-assembly-model.md)

## Proof depends on

- [Directed tile assembly systems have a unique terminal assembly](directed-tile-assembly-systems-have-unique-terminal-assembly.md)

## Sources

- James I. Lathrop, Jack H. Lutz, Matthew J. Patitz and Scott M. Summers, "Computability and Complexity in Self-Assembly", *Theory of Computing Systems* 48(3) (2011), 617-647, doi:[10.1007/s00224-010-9252-0](https://doi.org/10.1007/s00224-010-9252-0); read in the authors' manuscript copy (<http://www.self-assembly.net/mpatitz/papers/CCSA_journal.pdf>, 29 pp.): Section 3, definition of pseudoseed and Lemma 3.1 (p. 4). The proof invokes Rothemund's lemma, cited there as Paul W. K. Rothemund, *Theory and Experiments in Algorithmic Self-Assembly*, Ph.D. thesis, University of Southern California, 2001, Lemma 2, p. 57 (not read; unverified).
- Scott M. Summers, *Universality in Algorithmic Self-Assembly*, Ph.D. dissertation, Iowa State University, 2010 (<https://dr.lib.iastate.edu/server/api/core/bitstreams/4f8a8c59-2237-4d97-8a01-5bbd6b5c2301/content>): Chapter 3, Section 3.3, Lemma 4 (p. 18).
