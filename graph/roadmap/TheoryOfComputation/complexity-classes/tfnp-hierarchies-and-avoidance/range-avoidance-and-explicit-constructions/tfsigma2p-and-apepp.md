# The total function class TFΣ2P and the explicit-construction class APEPP

Let $R(x,y)$ be a relation on bitstrings. It belongs to [the total search class $\mathrm{TF}\Sigma_2\mathrm{P}$](../tfsigma2-p.md) if there are a polynomial $p$ with natural coefficients and a polynomial-time Boolean test $V$ on triples $(x,(y,z))$ in the canonical encoding such that:

- For every $x$ there is some $y$ with $|y|\le p(|x|)$ and $R(x,y)$.
- For every $x,y$, even when $|y|>p(|x|)$, $R(x,y)$ holds exactly when $V(x,y,z)$ accepts for all $z$ of length $p(|x|)$. If this length is zero, the sole challenge is the empty string.

**APEPP** is the subclass of $\mathrm{TF}\Sigma_2\mathrm{P}$ admitting a [search reduction](../../total-search-problems/search-red.md) to [Avoid on encoded gate lists](total-avoid.md). Membership requires the two conditions above as well as the reduction; in particular $\mathrm{APEPP}\subseteq\mathrm{TF}\Sigma_2\mathrm{P}$ by definition.

Specifically, two polynomial-time maps $A,B$ must work for every $x$. Interpret $A(x)$ as a canonically encoded gate list describing a Boolean circuit $C$ with $n$ inputs and $m>n$ outputs, including the case $m=n+1$. Gates are constants, negations, binary conjunctions or binary disjunctions. For each $m$-bit $y$ different from $C(u)$ for every $n$-bit $u$, $B(x,y)$ must return a string $w$ with $R(x,w)$, not the no-answer marker. This includes $n=0$, when the circuit has just the empty input. A malformed code or a circuit with $m\le n$ stands for the zero-input circuit producing the single bit $0$, so the reduction must then work for $y=1$.

## Remarks

The source's claims beyond the statement above.

Korten (§2, p. 8) relates the guarantee of a missing output to the dual weak pigeonhole principle. The contrasting PEPP problem omits the all-zero input from an $n$-bit domain while retaining the entire $n$-bit output space.

## Sources

- Oliver Korten, [*The Hardest Explicit Construction*](https://arxiv.org/abs/2106.00875v3), arXiv:2106.00875v3 (2022), §1, p. 2 and §2, Definition 1, p. 7, Definition 3 and discussion after Observation 2, p. 8. Korten calls Avoid Empty. The encoding and invalid-input convention are fixed here.
