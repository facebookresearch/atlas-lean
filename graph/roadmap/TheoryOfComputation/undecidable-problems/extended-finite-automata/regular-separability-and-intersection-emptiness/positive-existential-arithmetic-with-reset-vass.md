# Positive existential arithmetic with reset VASS predicates is decidable

Let $B=\{\mathtt{0},\mathtt{1}\}$. The map $\nu:B^*\to\mathbb N$ takes a word to its binary value, allowing leading zeros and taking the empty word to $0$. For each reset VASS over $B$ with language $D$, allow a unary predicate symbol $P$ interpreted by $P(x)$ if and only if $x\in\nu(D)$. The finite description of the reset VASS accompanies every predicate used in an input sentence.

**Lemma.** Truth over $\mathbb N$ is decidable for sentences whose atoms are $P(x)$ for these unary predicates or $t_1\leq t_2$ for terms built from variables, the constant $1$, and addition, and whose only logical constructors are conjunction, disjunction, and existential quantification. Equality can be expressed as two opposite inequalities.

## Depends on

- [Reset vector addition systems with final-state acceptance](reset-vector-addition-systems.md)

## Proof depends on

- [Effective closure properties of reset VASS languages](reset-vass-language-closure.md): rational transductions for changes of word representation and track projection, union and intersection for the Boolean operations, and inclusion of regular languages for the arithmetic atoms.
- Decidability of reset VASS language emptiness (Lemma 4.2 of the source), using [Coverability is decidable for well-structured transition systems](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/coverability-is-decidable-for-well-structured.md).
- Finite-state recognition of binary addition by a carry, as used for the arithmetic atoms in Lemma 4.8 of the source.

## Proof

Introduce existential variables for intermediate terms, use $x=1$ for the constant, and express $x\leq z$ by $\exists y\;(x+y=z)$. It suffices to handle atoms $P(x)$, $x=1$, and $x+y=z$.

Encode a tuple of binary words by putting the words on separate tracks, aligning their least significant ends and padding the shorter words on the left with a fresh symbol $\square$. Read the columns from most significant to least significant. Each track has a possibly empty padding prefix followed by its binary word, with no column consisting entirely of padding. The tuple of empty words, including the tuple with no tracks, is encoded by the empty word. The valid encodings for a fixed number of tracks form a regular language. This is the convolution method with columns read in the order of the given unary predicates; it does not require reversing their languages.

For an atom $P(x)$ presented by $D$, first take the rational image of $D$ that strips all leading zeros, using the empty word for zero. Then take the rational image that adds arbitrarily many leading zeros. The result is a reset VASS language containing exactly all binary representations of numbers in $\nu(D)$. On tuple encodings, take its inverse image under extraction of the $x$ track with padding removed, restricted to valid encodings. The atom $x=1$ is regular. For $x+y=z$, treat padding as zero and check addition with a finite-state carry: start with outgoing carry zero at the most significant column, guess the incoming carry from the next column, and verify that the two summand digits plus the incoming carry equal the result digit plus twice the outgoing carry. Use each guessed carry as the next outgoing carry and require the final incoming carry to be zero. If an atom repeats a variable, use the same track for each occurrence.

By induction one can construct a reset VASS for all encodings of satisfying assignments to any ordered list of distinct variables containing the free variables of a formula. For conjunction and disjunction, use the same list of tracks for the subformulas and take intersection and union, respectively. For $\exists y$, take the rational image obtained by dropping the track for $y$ and removing the resulting all-padding columns. This is the encoding on the remaining tracks and includes exactly those assignments with some witness. For a sentence the resulting language contains the empty word precisely when the sentence is true.

To decide emptiness, for each final control state $q$ test coverability of the configuration with state $q$ and zero counters in the componentwise order at equal control states. Covering this configuration means reaching $q$ with any vector. Reset VASS transitions are monotone in this order, which is a well-quasi-order. Predecessor bounds are effective: for a required lower bound $h$ on the changed coordinate, an increment needs at least $\max(0,h-1)$, a decrement needs at least $h+1$, a neutral step needs at least $h$, and a reset has a predecessor exactly when $h=0$, in which case the least bound is $0$. The other coordinate bounds are unchanged. Thus the coverability decision applies, including the case of no final states, when the language is empty.

## Sources

- R. S. Thinniyam and G. Zetzsche, [Regular Separability and Intersection Emptiness are Independent Problems](https://arxiv.org/html/1908.04038v1), FSTTCS 2019, [published proceedings version](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51). ArXiv:1908.04038v1, Section 2 (binary evaluation), Section 3 (pseudo-predicates), Lemmas 4.2–4.3, Definition 4.7, and Lemma 4.8.
