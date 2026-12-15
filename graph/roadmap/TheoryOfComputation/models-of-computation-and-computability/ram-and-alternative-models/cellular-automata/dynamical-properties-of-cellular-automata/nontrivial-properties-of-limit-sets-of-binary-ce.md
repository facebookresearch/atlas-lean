# Nontrivial properties of limit sets of binary cellular automata are undecidable

For one-dimensional cellular automata on two states, every property of the limit set that holds for some but not all nonsurjective
automata is undecidable.

Let $F : \{0, 1\}^{\mathbb{Z}} \to \{0, 1\}^{\mathbb{Z}}$ be a one-dimensional [cellular automaton](../part-01/cellular-automata-on-z-d.md) on two states. Its *limit set* is

$$
\Omega_F = \bigcap_{j \ge 0} F^j(\{0, 1\}^{\mathbb{Z}}),
$$

the set of configurations reachable arbitrarily late; $F$ is surjective exactly when $\Omega_F = \{0, 1\}^{\mathbb{Z}}$. A *property of limit sets* is a set $\mathcal{P}$ of subsets of $\{0, 1\}^{\mathbb{Z}}$, and
$F$ satisfies it when $\Omega_F \in \mathcal{P}$.

**Theorem.** Let $\mathcal{P}$ be a property of limit sets satisfied by the limit set of at least one nonsurjective cellular automaton on $\{0, 1\}$, but not by the limit sets of all of them.
Then it is undecidable, given a cellular automaton $F$ on $\{0, 1\}$ by its radius and the finite table of its local rule, whether $\Omega_F \in \mathcal{P}$ (Theorem 4.3 of the source).

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](../part-01/cellular-automata-on-z-d.md)
- [Decidability by multi-stack machines](../../../computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Nilpotency of cellular automata is undecidable](../part-01/nilpotency-of-cellular-automata-is-undecidable.md)

## Remarks

The source's version.

Guillon and Richard, Section 4, after Theorem 4.3: "From the decidability of the surjectivity problem, established in [AP72], we can rephrase the previous theorem as follows: surjectivity is the only nontrivial property of the limit sets of cellular automata on alphabet $\mathbf{2}$ to be decidable. Of course, this can be translated to any other fixed alphabet (of at least two letters)." This statement holds only up to complement; see the description.

## Expansion

A good expansion links pages for the results that the source's proof of Theorem 4.3 combines: the undecidability of nilpotency for a cellular automaton "with some spreading state" (Theorem 2.2 of the source); Lemma 4.1, which gives, for a nontrivial property $\mathcal{P}$, "two cellular automata $G_0, G_1$ on alphabet $2$ sharing the same quiescent state $q \in 2$, and such that $\Omega_{G_0} \in \mathcal{P}, \Omega_{G_1} \notin \mathcal{P}$"; and Lemma 4.2, which builds from them and a cellular automaton $N$ with a spreading state two cellular automata $F_0, F_1$ with "$\Omega_{F_i} = \Omega_{G_i}$, $i \in \{0,1\}$, if $N$ is nilpotent; $\Omega_{F_0} = \Omega_{F_1}$ otherwise". The construction uses strongly freezing words (Definition 1.1), a Firing Squad solution (Proposition 2.1) and the binary simulation of Section 3.

## Sources

- P. Guillon and G. Richard, "Revisiting the Rice theorem of cellular automata", in *27th International Symposium on Theoretical Aspects of Computer Science (STACS 2010)*, LIPIcs 5, pp. 441–452, 2010, doi:10.4230/LIPIcs.STACS.2010.2474; read in arXiv:1001.0253v4: Theorem 4.3 of Section 4 (Rice Theorem) with Lemmas 4.1 and 4.2 and the remark after it, Definitions 1.1–1.3 of Section 1, Theorem 2.2 (nilpotency) of Section 2 and the binary simulation of Section 3, with the numbering of that version.
