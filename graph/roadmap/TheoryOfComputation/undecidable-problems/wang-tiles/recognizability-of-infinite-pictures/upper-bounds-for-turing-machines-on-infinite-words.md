# Upper bounds for decision problems about Turing machines on infinite words

Let $\Sigma=\{a,b\}$ and let $M_z$ and $L(M_z)\subseteq\Sigma^\omega$ be as on the page on [Turing machines accepting infinite words](turing-machines-on-infinite-words.md). Code pairs of natural numbers by natural numbers with a computable bijection. Then:

1. $\{z:L(M_z)\ne\emptyset\}$ and $\{z:L(M_z)\text{ is infinite}\}$ belong to $\Sigma^1_1$;
2. $\{z:L(M_z)=\Sigma^\omega\}$, $\{(y,z):L(M_y)\subseteq L(M_z)\}$ and $\{(y,z):L(M_y)=L(M_z)\}$ belong to $\Pi^1_2$.

For $z\in\mathbb N$, $\sigma\in\Sigma^\omega$ and $c:\mathbb N\to\mathbb N$, consider the relation that holds when the sequence $c$ of transitions gives an accepting run of $M_z$ on $\sigma$. This relation is arithmetical, which gives the bounds.

## Depends on

- [Nondeterministic Turing machines accepting infinite words](turing-machines-on-infinite-words.md)
- [The analytical class $\Sigma^1_n$](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-sigma.md)
- [The analytical class $\Pi^1_n$](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi.md)

## Proof depends on

- [Prenex oracle formulas](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-formula.md), for the quantifier prefixes
- [The pairing function is computable](../../../degrees-and-hierarchies/arithmetical-hierarchy/computable-pair.md), for sequences of functions coded by one function

## Expansion

Compare the statement with the paper of Castro and Cucker cited below.

## Sources

- J. Castro and F. Cucker, *Nondeterministic ω-Computations and the Analytical Hierarchy*, *Zeitschrift für mathematische Logik und Grundlagen der Mathematik* **35** (1989), 333–342 (not read; unverified): background, for the complexity of decision problems for these machines.
- The statement in this form and its proof are derived here.
