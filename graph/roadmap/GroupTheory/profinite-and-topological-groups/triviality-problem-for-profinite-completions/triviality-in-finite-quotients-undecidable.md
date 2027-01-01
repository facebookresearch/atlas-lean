# A finitely presented group in which triviality in all finite quotients is undecidable

There is a finitely presented group $G = \langle A \mid R \rangle$ in which no algorithm decides whether a given word has trivial image in every finite quotient, that is, trivial image in the profinite completion; the set of words with non-trivial image is recursively enumerable but not recursive.

There exist a finite set $A$ and a finite set $R$ of words such that, for $G = \langle A \mid R \rangle$ with profinite completion $\widehat{G}$, the set of reduced words

$$
\{ w \in F(A) : w \ne 1 \text{ in } \widehat{G} \}
$$

is recursively enumerable but not recursive (Theorem 2.1 of the Bridson–Wilton source). Here $F(A)$ is the free group on $A$, identified with the set of freely reduced words, and $w \ne 1$ in $\widehat{G}$ means that the image of $w$ in some finite quotient of $G$ is non-trivial.

The theorem is contained in Slobodskoi's proof that the universal theory of finite groups is undecidable (Theorem 2.2 of the Bridson–Wilton source); it can be read as a profinite analogue of the Novikov–Boone theorem. The uniform version, that no algorithm decides from a finite presentation and a word whether the word has non-trivial image in some finite quotient of the presented group, is the undecidability of the uniform finite-quotient word problem; the presented groups need not be finite.

## Depends on


- [Profinite completion](../profinite-rigidity/profinite-completion.md)
- [Group](../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)

## Proof depends on


- [Two-counter machines are universal](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Recognizing words with nonidentity image in a finite quotient](finite-quotient-word-recognizability.md)
- [A universal group sentence detects survival in finite quotients](universal-sentence-finite-quotients.md)
- [Recursively Inseparable](../../../Logic/model-theory/undecidable-theories/recursively-inseparable.md): used with $S_1$ as the first set and $S_0$ as the second.
- [Recognizing profinitely trivial words yields a recursive separator](profinite-word-recursive-separator.md)

## Expansion

Slobodskoi’s construction encodes a two-tape Minsky machine $M$ computing a partial recursive function in a finite group presentation. The encoding requires a machine for which the following sets are recursively inseparable: $S_0$ consists of the natural numbers $k$ for which $M$ halts on input $2^k$, and $S_1$ consists of the natural numbers $k$ for which, on input $2^k$, at least one tape visits its leftmost square infinitely often. The construction also requires the total computable rule producing the two words $w_1^{(k)},w_2^{(k)}$ from $k$.

Slobodskoi’s Lemma 6 (cited as [36, Lemma 6] in Bridson–Wilton, Section 2, p. 6) establishes that for $k\in S_1$, every assignment in a periodic group that satisfies the relators sends both words to the identity. A periodic group is one in which every element has finite order, so this covers every finite quotient. Slobodskoi’s Lemma 7 (cited as [36, Lemma 7] in Bridson–Wilton, Section 2, p. 6) establishes that for $k\in S_0$, some assignment in a finite group satisfies the relators and gives at least one of the two words a nonidentity value.

## Sources

- M. R. Bridson and H. Wilton, "The triviality problem for profinite completions", Inventiones Mathematicae 202 (2015), no. 2, 839–874, https://doi.org/10.1007/s00222-015-0578-8; arXiv:1401.2273v3 (Theorem 2.1 and Theorem 2.2, Section 2 of arXiv:1401.2273v3).
