# Martin's theorem on maximal sets and high degrees

Every maximal computably enumerable set has high Turing degree, and conversely every high computably enumerable degree contains a maximal set.

**Theorem (Martin, 1966).** Fix an acceptable numbering $(\varphi_e)_{e \in \mathbb{N}}$ of the partial computable functions and let $W_e = \operatorname{dom} \varphi_e$; a set $A \subseteq \mathbb{N}$ is c.e. if $A = W_e$ for some $e$, and $\le_T$, $\equiv_T$ denote Turing reducibility and equivalence. A c.e. set $M$ is *maximal* if $\mathbb{N} \setminus M$ is infinite and for every c.e. set $W \supseteq M$ either $W \setminus M$ is finite or $\mathbb{N} \setminus W$ is finite. A set $A$ is *high* if $\emptyset'' \le_T A'$. Then (i) every maximal set is high, and (ii) every c.e. Turing degree containing a high set contains a maximal set.

## Expansion

For (i), the complement of a maximal set is cohesive, and Martin shows that maximal sets are dense simple: the principal function of the complement (listing it in increasing order) is computable from $M$ and dominates every total computable function; by Martin's domination characterization (the direction from a dominant function to highness) $M$ is high. For (ii), the direction from highness to a dominant function supplies the function used below. For (ii), given a high c.e. set $A$, take an $A$-computable dominant function and use it to run Friedberg's maximal set construction with $A$-permitting, so that the resulting maximal set is Turing equivalent to $A$.

The proof of (ii) combines the $e$-state construction of maximal sets with permitting by changes of $A$ and the dominant function to bound when markers can settle.

Key unstated prerequisites needed before this node is ready for formalization:

- Cohesive sets and the principal function of a set; Martin's lemma that the principal function of the complement of a maximal set dominates every total computable function (maximal sets are dense simple)
- Martin's characterization of high degrees by dominant functions
- Friedberg's $e$-state construction of maximal sets with permitting

## Depends on

- [Simple set](../productive-creative-simple-and-immune-sets/simple.md)
- [The Turing jump](../turing-degrees-and-the-turing-jump/jump.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)

## Proof depends on

- [Simple set](../productive-creative-simple-and-immune-sets/simple.md)
- [The Turing jump](../turing-degrees-and-the-turing-jump/jump.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Martin's domination characterization of high degrees](martin-high-degrees-dominant-functions.md)
- [Friedberg's existence theorem for maximal sets](friedberg-maximal-sets-exist.md)

## Sources

- D. A. Martin, "Classes of recursively enumerable sets and degrees of unsolvability", *Zeitschrift für mathematische Logik und Grundlagen der Mathematik* 12 (1966), 295–310, [https://doi.org/10.1002/malq.19660120125](https://doi.org/10.1002/malq.19660120125) (maximal sets are high and every high c.e. degree contains one).
