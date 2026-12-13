# Stable classes are dependent

For any class $\mathcal C$ of structures in a fixed signature, stability implies dependence. In fact, for each formula and each positive integer $n$, an independence pattern of size $n$ contains an order pattern of size $n$ for the same formula.

## Proof

Suppose $\varphi(\bar x;\bar y)$ realizes all subsets of $\{0,\ldots,n-1\}$ in one member of $\mathcal C$: $\varphi(\bar a_i;\bar b_J)$ holds exactly when $i\in J$. For $0\le j<n$, choose $J_j=\{i:0\le i<j\}$. Then $\varphi(\bar a_i;\bar b_{J_j})$ holds exactly when $i<j$. These initial segments form the required half-graph. If one fixed formula has independence patterns for every $n$, it therefore has the order property, contradicting stability.

## Depends on

- [Stability and dependence for classes of structures](../monadically-stable-and-monadically-dependent-classes.md)

## Sources

- H. Adler and I. Adler, “Interpreting nowhere dense graph classes as a classical notion of model theory”, *European Journal of Combinatorics* 36 (2014), 322–330, [doi:10.1016/j.ejc.2013.06.048](https://doi.org/10.1016/j.ejc.2013.06.048). [Accepted manuscript](https://eprints.whiterose.ac.uk/101104/1/Interpretations.pdf), §3, definition of the order property, and §5, opening paragraph before Lemma 8.
