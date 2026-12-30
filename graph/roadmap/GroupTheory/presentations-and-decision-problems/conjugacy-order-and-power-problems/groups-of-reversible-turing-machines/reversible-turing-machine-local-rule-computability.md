# Local rules of moving-head Turing machines can be composed, compared and inverted effectively

Fix positive integers $d,n,k$, with sites $\mathbb Z^d$, alphabet $\Sigma=\{0,\ldots,n-1\}$ and states $Q=\{1,\ldots,k\}$. A moving-head machine $T_f$ is given by finite windows $R,W\subseteq\mathbb Z^d$ and the full table of a rule $f:\Sigma^R\times Q\to\Sigma^W\times Q\times\mathbb Z^d$. It reads the pattern on $R$ relative to the head, overwrites $W$ relative to the same position, changes state and adds the displacement to the head position. Reversibility means that a local rule also implements a two-sided inverse.

**Theorem (Barbieri, Kari and Salo).** Given any two such rules $f,g$, possibly with different windows:

1. One can decide whether $T_f=T_g$ as maps on configurations.
2. One can compute a rule for $T_f\circ T_g$.
3. One can decide whether $T_f$ is injective and whether it is reversible.
4. If $T_f$ is reversible, one can compute a rule for $T_f^{-1}$.

The group $\mathrm{RTM}(\mathbb Z^d,n,k)$ has a recursive presentation with decidable word problem. The generators are indexed by the decidable set of rules giving reversible maps, not necessarily a finite set. The relators are the finite words in these generators and their inverses whose product is the identity; membership is decidable. The empty word represents the identity.

**Coding convention.** Use multi-stack Turing machines on natural-number codes in binary. Encode a list of natural numbers by the binary numeral starting with $1$ and appending $1^a0$ for each entry $a$. Encode an integer $z$ by $2z$ for $z\ge 0$ and by $-2z-1$ otherwise. A rule is one list: the sizes of $R,W$, then both windows in strictly increasing lexicographic order, then the table outputs in lexicographic order of input pattern and state. List each vector by its $d$ integer coordinates, each pattern in window order, and each output as pattern, state and displacement. Empty windows are allowed. Encode a pair by its two rule codes and a word by alternating sign bits ($0$ for a generator, $1$ for its inverse) and rule codes. Reject malformed inputs, including nonreversible letters in a word. A rule-producing computation returns $0$ on malformed input. On valid inputs, composition always returns a valid rule code, whether or not the machines are reversible. Only the inversion procedure returns $0$ for a valid rule whose machine has no inverse; otherwise it returns a valid code for the inverse.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)
- [Group given by generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Comp](../comp.md)
- [Is Local id](../is-local-id.md)
- [Bijective moving-head machines have finite local inverses](bijective-moving-head-machines-have-finite-local-inverses.md)
- [Centering the tape preserves and reflects injectivity and surjectivity](centering-preserves-injectivity-and-surjectivity.md)
- [Injectivity and reversibility for moving-tape machines](moving-tape-injectivity-criterion.md)
- [Injectivity and surjectivity coincide for moving-head machines](moving-head-injectivity-criterion.md)

## Expansion

Separate the finite-table algorithms of Lemma 4.1 from the enumeration of reversible rules and the word problem in Proposition 4.2. In the decision procedure, distinguish the search for a two-sided inverse from the search for a collision. The linked transfer of injectivity and surjectivity also covers one symbol; it does not require an isomorphism of the two machine groups.

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176 (Definition 2.1, p. 6; Corollary 2.5, p. 9; Proposition 2.14, p. 12; Theorem 2.19 and Remark 2.21, p. 14; Section 4.1, Lemma 4.1 and Proposition 4.2 with their proofs, pp. 29–30)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf). The binary coding and invalid-input conventions are local to this statement.
