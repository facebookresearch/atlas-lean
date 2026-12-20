# Composition law for random circuit restrictions

For $n$ Boolean input wires, choose independently at each wire whether it stays free or is
fixed to a fair bit. Wire $i$ stays free with probability $p_i$ in the first stage. In the
second, independently sampled stage, apply the same rule with probability $q_i$ only to
wires still free. For arbitrary real parameters $p_i,q_i$ in the unit interval, and any
real statistic on partial assignments, its mean after both stages equals its mean under a
single independent restriction with free probabilities $p_iq_i$. Assignments are represented
by a free symbol or one of two fixed bits. Earlier fixed values always take precedence.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, §4.5, proof of Lemma 4.28, pp. 104–105. The independent wire-dependent version also gives the uniform-parameter rule in the source.
