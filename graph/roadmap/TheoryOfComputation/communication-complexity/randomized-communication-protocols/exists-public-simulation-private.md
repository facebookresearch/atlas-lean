# Public simulation of independent private coins

Suppose the parties choose private seeds
independently and uniformly from nonempty finite sets $A,B$. A public-coin protocol using a
uniform seed in $A\times B$ has the same communication cost and, for any Boolean function and
input, exactly the same error probability as the given private-coin protocol.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644) (not read; unverified). T. Roughgarden, [*Communication Complexity (for Algorithm Designers)*](https://arxiv.org/abs/1509.06257v1), September 2015, §2.2, p. 21, states that public random bits simulate independent private coins without loss. The finite seed-pair construction and exact inputwise error identity are proved here.
