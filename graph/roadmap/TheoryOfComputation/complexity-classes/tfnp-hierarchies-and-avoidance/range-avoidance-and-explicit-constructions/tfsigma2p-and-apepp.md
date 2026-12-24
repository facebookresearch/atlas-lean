# The total function class TFΣ2P and the explicit-construction class APEPP

Let $R(x,y)$ be a relation on bitstrings. It belongs to [the total search class $\mathrm{TF}\Sigma_2\mathrm{P}$](../tfsigma2-p.md) if every input $x$ has a solution, a single polynomial $p$ with natural coefficients bounds **every** solution by $|y|\le p(|x|)$, and the language of canonically encoded pairs $(x,y)$ satisfying $R(x,y)$ belongs to $\mathrm{coNP}$. Malformed pair encodings are rejected.

**APEPP** consists of total bitstring relations $R$ with a polynomial-time reduction to [Avoid on encoded gate lists](../total-avoid.md) with one extra output bit. Specifically, there must be two polynomial-time maps $A$ and $g$ using the canonical encodings of bitstrings, pairs and gate lists. For each input $x$, $A(x)$ must describe a valid Boolean circuit $C_x$ with $n$ inputs and $n+1$ outputs for some $n\ge 0$. Gates are constants, negations, binary conjunctions or binary disjunctions. For every $(n+1)$-bit string $y$ different from $C_x(u)$ for all $n$-bit inputs $u$, the string $g(x,y)$ must satisfy $R(x,g(x,y))$. When $n=0$, the circuit has just the empty input.

## Remarks

The source's claims beyond the statement above.

For the reduction target itself, see [Avoid belongs to TFΣ₂P](../total-avoid-mem-tf-sigma2-p.md). Korten (§2, Observation 1, p. 8) states membership using the short-witness convention. The linked statement uses one extra output bit, polynomial balance and a fixed answer on invalid inputs.

Korten (§2, p. 8) relates the guarantee of a missing output to the dual weak pigeonhole principle. The contrasting PEPP problem omits the all-zero input from an $n$-bit domain while retaining the entire $n$-bit output space.

## Sources

- Oliver Korten, [*The Hardest Explicit Construction*](https://arxiv.org/abs/2106.00875v3), arXiv:2106.00875v3 (2022), §2, Definition 1, p. 7, Definition 3 and discussion after Observation 2, p. 8. Korten requires a short witness on each input and allows more general output lengths for the problem called Empty. The conventions here are polynomial balance for $\mathrm{TF}\Sigma_2\mathrm{P}$ and reduction of total relations to one-bit-stretch Avoid for APEPP.
