# SAT reduces to UPGRADING SPANNING TREE

There is a polynomial-time many-one reduction from SAT to the UPGRADING SPANNING TREE decision problem that preserves the decision on every bit string.

Krumke, Marathe, Noltemeier, Ravi, Ravi, Sundaram and Wirth prove NP-hardness in the proof of their Lemma 16 (pp. 109-110) by a reduction from MINIMUM DOMINATING SET. A proof along that route needs DOMINATING SET to be NP-complete first; composing a reduction from SAT to it with theirs then gives this reduction.

## Depends on

- [Polynomial-time many-one reduction](../../../cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [SAT as a decision problem](../../../cook-levin/binary-encoding-of-cnf-formulas/sat-dec.md)
- [UPGRADING SPANNING TREE as a decision problem](upgrading-spanning-tree-dec.md)

## Proof depends on

- [MINIMUM DOMINATING SET is NP-complete](../../../graph-covering-and-domination/domination-identifying-codes-and-metric-dimension/dominating-set/dominating-set-np-complete.md)

## Sources

- S. O. Krumke, M. V. Marathe, H. Noltemeier, R. Ravi, S. S. Ravi, R. Sundaram and H.-C. Wirth, "Improving minimum cost spanning trees by upgrading nodes", *Journal of Algorithms* 33 (1999), 92-111, the proof of Lemma 16, pp. 109-110 (a reduction from MINIMUM DOMINATING SET), doi:10.1006/jagm.1999.1021.
