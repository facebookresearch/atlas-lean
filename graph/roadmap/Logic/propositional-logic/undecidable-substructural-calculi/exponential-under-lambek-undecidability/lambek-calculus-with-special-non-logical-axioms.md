# The Lambek calculus with special non-logical axioms

Let $\mathcal A$ be a set of *special non-logical axioms*, sequents of the forms $p, q \to r$ and $p / q \to r$ with $p, q, r$ primitive types. The calculus $\mathbf L + \mathcal A$ derives sequents $\Pi \to B$ of the product-free [Lambek calculus](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/lambek-calculus-derivability/derivable.md) $\mathbf L$, whose antecedents $\Pi$ are nonempty, by the axioms and rules of $\mathbf L$ together with one rule for each axiom in $\mathcal A$: for $p, q \to r$ in $\mathcal A$,

$$
\frac{\Pi_1 \to p \qquad \Pi_2 \to q}{\Pi_1, \Pi_2 \to r}\ (\mathrm{red}_1),
$$

and for $p / q \to r$ in $\mathcal A$,

$$
\frac{\Pi, q \to p}{\Pi \to r}\ (\mathrm{red}_2), \quad \text{where $\Pi$ is nonempty.}
$$

The calculus $\mathbf L_/ + \mathcal A$ is its fragment whose types are built from primitive types by the right division $/$ alone, without the rules for $\backslash$.

## Depends on

- [Derivability in the Lambek calculus](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/lambek-calculus-derivability/derivable.md)

## Proof depends on

None.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Reconciling Lambek's restriction, cut-elimination and substitution in the presence of exponential modalities", *Journal of Logic and Computation* 30(1):239–256, 2020, <https://doi.org/10.1093/logcom/exaa010>; numbers from arXiv:1608.02254v2, <https://arxiv.org/abs/1608.02254v2>: Section 1.3 (Lambek's restriction) and Section 8 (special non-logical axioms, the calculus $\mathbf L + \mathcal A$ and Buszkowski's rules).
