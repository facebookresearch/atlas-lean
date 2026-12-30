# Moving-head local maps on the optional-head space

Fix positive integers $d,n,k$. Put $\Gamma=\mathbb Z^d$, $\Sigma=\{0,\ldots,n-1\}$ and
$Q=\{1,\ldots,k\}$. Let $X$ consist of pairs of tracks $c=(x,b)$ with $x:\Gamma\to\Sigma$
and $b:\Gamma\to Q\cup\{0\}$ such that at most one site $h\in\Gamma$ has $b(h)\ne 0$. A nonzero
entry $b(h)=q$ encodes the configuration $(x,q,h)$. If $b$ is identically zero the
configuration is *headless*. Give $X$ the subspace topology from the product of the discrete
cell alphabets $\Sigma\times(Q\cup\{0\})$. Write $(\tau_g c)(i)=c(i+g)$ for translation
on both tracks.

A [moving-head rule](reversible-turing-machine-group.md) reads the state and the tape on
$h+R$ for a fixed finite window $R\subseteq\Gamma$. Its table returns a pattern to write on
$h+W$ for a fixed finite window $W\subseteq\Gamma$, a new state and a displacement $v\in\Gamma$.
All other tape cells stay unchanged. The new head is at $h+v$. Both windows use the old
head position, and either may be empty.

A map $F:X\to X$ is the extension of such a rule by the identity on headless configurations
if and only if all of the following hold:

1. $F$ is continuous.
2. $F\circ\tau_g=\tau_g\circ F$ for every $g\in\Gamma$.
3. $F$ fixes each headless configuration.
4. $F$ sends every configuration with one head to a configuration with one head.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md), for the local rule, without assuming an inverse.
- [Configurations and translation shifts](../../../../TheoryOfComputation/equivalence-of-models/cellular-automata/group-foundations/group-configurations.md)
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Continuous map](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Finite patterns and cylinders](../../../../TheoryOfComputation/equivalence-of-models/cellular-automata/group-foundations/finite-patterns-and-cylinders.md)
- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md)
- [A closed subset of a compact space is compact](../../../../Topology/compactness/closed-subset-compact.md)

## Expansion

Separate the finite window determining a single output cell from the read and write windows
relative to the old head. The converse must give a rule on every input pattern and state.

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf): Definition 2.1, p. 6, and Lemma 2.3 and Proposition 2.4, pp. 7–9 (not read; unverified).

The finite-window characterization is derived here.
