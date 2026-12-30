# Distinct syndromes below half the minimum weight

Let $F$ be a field, $\iota$ a finite index set, $H$ a matrix over $F$ with columns indexed by $\iota$, and $C$ the [code with parity-check matrix $H$](of-parity-check.md). The Hamming weight $\mathrm{wt}(x)$ of a word $x\in F^\iota$ is its number of nonzero coordinates. Let $t\in\mathbb N$ and suppose every nonzero codeword of $C$ has Hamming weight at least $2t+1$. If $e,e'\in F^\iota$ have Hamming weight at most $t$ and the same [syndrome](syndrome.md), $He=He'$, then $e=e'$. So $e\mapsto He$ is injective on the words of Hamming weight at most $t$.

## Depends on

- [Minimum weight](min-weight.md): the Hamming weight of a word, its number of nonzero coordinates.
- [Code with a given parity-check matrix](of-parity-check.md): the code $\{{c:Hc=0\}}$ of a parity-check matrix.
- [Syndrome](syndrome.md): the syndrome $Hy$ of a word.

## Proof depends on

- The syndrome map is additive: $H(e-e')=He-He'$ (Mathlib, `Matrix.mulVec_sub`).
- The weight of a difference is at most the sum of the weights, $\mathrm{wt}(e-e')\le\mathrm{wt}(e)+\mathrm{wt}(e')$ (main, `Cslib.CodingTheory.hammingNorm_sub_le`).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
