# Peano systems relative to a pairing function

Let $\pi$ be a [pairing function](pairing-function.md) and let $\mathcal N$, $\mathcal Z$ and $\mathcal S$ be sets of the von Neumann [cumulative hierarchy](../../../SetTheory/axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md). The quadruple $(\mathcal N, \mathcal Z, \mathcal S, \pi)$ is a *Peano system* if

- (P1) $\mathcal Z \in \mathcal N$;
- (P2) $\mathcal S \subseteq \mathcal N \times_\pi \mathcal N$ and $\mathcal S$ is a total function over $\mathcal N$: for every $n \in \mathcal N$ there is exactly one $m$ with $\pi(n, m) \in \mathcal S$, written $\mathcal S n$;
- (P3) $\mathcal S$ is injective: if $\pi(n, m) \in \mathcal S$ and $\pi(n', m) \in \mathcal S$, then $n = n'$;
- (P4) $\mathcal Z$ is not in the range of $\mathcal S$: there is no $n$ with $\pi(n, \mathcal Z) \in \mathcal S$;
- (P5) for every subset $X \subseteq \mathcal N$, if $\mathcal Z \in X$ and $\mathcal S n \in X$ for every $n \in X$, then $X = \mathcal N$.

Here $\mathcal N \times_\pi \mathcal N = \{\pi(u, v) : u, v \in \mathcal N\}$ is the Cartesian product relative to $\pi$.

## Remarks

The source defines: "Definition 2 (Peano systems). Let $\pi$ be a pairing-function and let $\mathcal N, \mathcal Z, \mathcal S$ be three sets in the von Neumann hierarchy of sets. The tuple $\mathbb S = (\mathcal N, \mathcal Z, \mathcal S, \pi)$ is said to be a Peano system if it satisfies the following conditions: (P1) $\mathcal N$ is a set to which $\mathcal Z$ belongs; (P2) $\mathcal S \subseteq \mathcal N \times_\pi \mathcal N$ is a total function over $\mathcal N$, i.e., a single-valued map with domain $\mathcal N$; (P3) $\mathcal S$ is injective; (P4) $\mathcal Z$ is not in the range of $\mathcal S$; (P5) for each $X \subseteq \mathcal N$ the following holds: $(\mathcal Z \in X \wedge (\forall n \in \mathcal N)(n \in X \longrightarrow \mathcal S n \in X)) \longrightarrow X = \mathcal N$." (p. 233), introduced with "we make use of the following set-theoretic variant of Peano systems (see, for instance, [14])" (p. 233), where [14] is Y. Moschovakis, *Notes on Set Theory*, second edition, Springer, 2005. The page writes single-valuedness, domain, injectivity and range of $\mathcal S$ through membership of the pairs $\pi(n, m)$, which is how the source reads maps (sets of ordered pairs, p. 224, footnote 2) and how its Table 1 writes single-valuedness and injectivity (p. 226).

The source's claims beyond the statement above. "The first Peano system was devised by G. Peano himself. It can be characterized as $\mathbb S_0 = (\mathcal N_0, \mathcal S_0, \emptyset, \pi_{\mathrm{Kur}})$, where $\mathcal N_0$ is the minimal set containing the empty set $\emptyset$ and satisfying $(\forall u \in \mathcal N_0)(\{u\} \in \mathcal N_0)$, and $\mathcal S_0$ is the relation over $\mathcal N_0$ such that $\pi_{\mathrm{Kur}}(u, v) \in \mathcal S_0$ if and only if $u \in v$." (p. 233), with the footnote "In the original definition the pairing function was not specified." (p. 233). The source writes the components of $\mathbb S_0$ in this order on p. 233 and as $(\mathcal N_0, \emptyset, \mathcal S_0, \pi_{\mathrm{Kur}})$ on p. 235. The page [The Zermelo numerals with Kuratowski pairs satisfy the Peano-system formula](zermelo-numerals-satisfy-the-peano-system-formula.md) states the conditions the source checks for $\mathbb S_0$.

## Depends on

- [Pairing functions on the von Neumann universe](pairing-function.md)
- [The cumulative hierarchy in ZF](../../../SetTheory/axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md)

## Proof depends on

None.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: §5, Definition 2, p. 233; Table 1, p. 226.
