# Degree bound for arithmetic circuits and formulas

Let $I$ be an integral domain and let $C$ be a division-free arithmetic circuit over $I$ on input variables $x_1, \dots, x_n$ with gate count $s \ge 1$ (counting all gates, input gates included, where internal gates are binary ordered gates labeled $+$, $-$, or $\times$, or unary constant-multiplication gates). Then the formal polynomial $p_C(x_1, \dots, x_n) \in I[x_1, \dots, x_n]$ computed by $C$ has total degree at most $2^s$. If $C$ is an arithmetic formula (every gate has fan-out at most $1$, counting repeated wires with multiplicity) with gate count $s \ge 1$, then $p_C(x_1, \dots, x_n)$ has total degree at most $s$. In particular, for circuits or formulas over $\mathbb{Z}$ under the bit-size convention $|C|$ (which is at least the gate count), the same bounds hold with $|C|$ in place of $s$.

## Depends on

- [Polynomial identity testing problems (ACIT, AFIT, SDIT, and hitting sets)](polynomial-identity-testing-problems.md)

## Proof depends on

None beyond induction on the gates of $C$.

## Sources

- V. Kabanets and R. Impagliazzo, "Derandomizing Polynomial Identity Tests Means Proving Circuit Lower Bounds", *Computational Complexity* 13(1–2) (2004), 1–46, <https://doi.org/10.1007/s00037-004-0182-6> (not read; unverified), read as the author's copy dated 12 December 2003 (<https://www2.cs.sfu.ca/~kabanets/papers/poly_derand.pdf>), whose page numbers are used: §2.3, Lemma 2.16 and its proof, p. 13 (where $s \ge 1$ is implicit because every circuit has an output gate).
