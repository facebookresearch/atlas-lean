# The full group of reversible Turing machines on at least two symbols is not finitely generated

Let $d,k\ge 1$ and $n\ge 2$ be integers. Take all tapes $x:\mathbb Z^d\to\{0,\ldots,n-1\}$, a head at any site in $\mathbb Z^d$ and a state in $\{1,\ldots,k\}$. A machine reads the state and a pattern in a fixed finite window relative to the head. These inputs determine the new state, the head displacement and the symbols written in a fixed finite window relative to the old head. All other cells retain their contents. A machine is reversible if it has a two-sided inverse of this form.

The group $\mathrm{RTM}(\mathbb Z^d,n,k)$ of all reversible machines under composition has no finite generating set. Thus no finite list of reversible machines and their inverses gives every reversible machine by composition.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)
- [Finitely generated group](../../finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)

## Proof depends on

- [Average movement is a homomorphism on reversible machines](average-movement-homomorphism.md)
- [The image of average movement for reversible machines](image-of-average-movement.md)

## Expansion

Check the hypotheses and the average movement image in Lemma 3.10 and Theorem 3.11 against the source. Separate the common-denominator bound for a finitely generated additive subgroup of $\mathbb Q^d$ from the unbounded denominators in the movement image.

## Sources

- S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176, doi:10.1017/fms.2025.10118, Theorem 3.11 and Lemma 3.10 (p. 18), Definitions 2.1–2.2 (pp. 6–7) and Lemma 2.23 (p. 15).
