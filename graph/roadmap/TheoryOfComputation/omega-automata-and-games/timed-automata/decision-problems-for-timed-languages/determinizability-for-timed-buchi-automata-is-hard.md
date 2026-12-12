# For timed Büchi automata, determinizability and complementability are Π¹₁-hard

Deciding whether a timed Büchi automaton is equivalent to a deterministic one, or whether the complement of its timed language is accepted by a timed Büchi automaton, is $\Pi^1_1$-hard, so both problems lie beyond the arithmetical hierarchy.

**Theorem.** The following problems are [$\Pi^1_1$](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)-hard. For a given [timed Büchi automaton](../timed-buchi-automata.md) $\mathcal{A}$, with diagonal-free clock constraints and no $\varepsilon$-transitions, determine whether

1. $L_\omega(\mathcal{A})$ is accepted by a [deterministic](../deterministic-timed-automata.md) timed Büchi automaton;
2. the complement of $L_\omega(\mathcal{A})$ is accepted by a timed Büchi automaton.

In particular both problems are undecidable. Following the source, an infinite timed word is a sequence $t_1 a_1 t_2 a_2 \cdots$ of positive delays and letters, with no condition that time diverges, and complements are taken in the set $(\mathbb{R}_{>0} \times \Sigma)^\omega$ of all such words; the [linked page](../timed-words/time-sequence.md) instead requires the time stamps to be unbounded, a convention the source does not use.

## Depends on

- [Timed Büchi automata and timed regular languages](../timed-buchi-automata.md)
- [Timed language](../timed-words/timed-language.md)
- [Deterministic timed automata](../deterministic-timed-automata.md)
- [Analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [$\Pi^1_n$-hardness under injective reductions](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi-hard.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of timed automata is undecidable](../universality-of-timed-automata-is-undecidable.md)
- [Deterministic timed Muller automata are closed under Boolean operations](../deterministic-timed-muller-automata-are-closed-under-boolean.md)
- [Timed Büchi and timed Muller automata accept the same timed languages](../timed-buchi-and-timed-muller-automata-are-equally-expressive.md)
- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)

## Expansion

The proof reduces the universality problem for timed Büchi automata, which is $\Pi^1_1$-hard. Write $\mathcal{R}$ for the set of positive real numbers. Let $L$ be a timed $\omega$-regular language over a nonempty alphabet $\Sigma$, fix a letter $a \in \Sigma$ and take a new letter $c$. Let $A$ be the language of the finite timed words over $\{a\}$ in which some two occurrences of $a$ are exactly one time unit apart. It is timed regular, but no timed automaton accepts its complement; this folder has no page for that fact yet. Let $\mathcal{L}$ be the union of

- $A . (\mathcal{R} \times \{c\}) . (\mathcal{R} \times \Sigma)^\omega$,
- the set of the infinite timed words over $\Sigma \cup \{c\}$ in which $c$ occurs either not at all or at least twice, and
- $(\mathcal{R} \times \Sigma)^\star . (\mathcal{R} \times \{c\}) . L$.

A timed Büchi automaton for $\mathcal{L}$ can be computed from one for $L$. An infinite timed word with exactly one $c$ has the form $u . t . c . v$, where $u$ is a finite timed word over $\Sigma$, $t > 0$ is the delay before $c$ and $v$ is an infinite timed word over $\Sigma$. It belongs to $\mathcal{L}$ if and only if $u \in A$ or $v \in L$. So, with $A^c = (\mathcal{R} \times \Sigma)^\star \setminus A$ and $L^c = (\mathcal{R} \times \Sigma)^\omega \setminus L$, the complement of $\mathcal{L}$ is

$$
\mathcal{L}^c = A^c . (\mathcal{R} \times \{c\}) . L^c .
$$

If $L$ is universal, then $\mathcal{L}$ is universal, and both $\mathcal{L}$ and its empty complement are accepted by deterministic timed Büchi automata without clocks. Otherwise some $v$ lies in $L^c$, and no timed Büchi automaton accepts $\mathcal{L}^c$, because it would have to check $A^c$ on the prefix. Indeed, suppose that $\mathcal{B}$ accepts $\mathcal{L}^c$, and let $t$ be larger than every constant in its clock constraints. After the delay $t$ every clock is above all these constants and stays there until it is reset, so whether $\mathcal{B}$ can read $t . c . v$ from a state and accept does not depend on the values of the clocks in that state. Take the states from which it can as final states. This turns $\mathcal{B}$ into a [timed automaton over finite timed words](timed-automata-over-finite-timed-words.md) that accepts exactly the words of $A^c$, and hence also gives one for the complement of $A$ over $\{a\}$, a contradiction.

Then $\mathcal{L}$ is not accepted by a deterministic timed Büchi automaton either: such an automaton is a deterministic timed Muller automaton, the languages of deterministic timed Muller automata are closed under complement, and timed Muller automata accept only timed $\omega$-regular languages, so $\mathcal{L}^c$ would be timed $\omega$-regular. The source attributes the closure of the languages of deterministic timed Muller automata under complement to Alur and Dill.

The prerequisites linked above are stated for timed words whose time stamps strictly increase without bound, while the source's words have positive delays and need not diverge. A good expansion adds pages stating universality of timed Büchi automata as $\Pi^1_1$-hard over all infinite timed words, divergent or not, and the closure of deterministic timed Muller automata and the equivalence of timed Büchi and timed Muller automata over those words. For universality, the convergent words are accepted by a timed Büchi automaton that guesses a position, resets a clock there and accepts while the clock stays below $1$; adding this automaton to a given one turns universality over divergent words into universality over all of the source's words, so $\Pi^1_1$-hardness transfers. The complement closure of deterministic timed Muller automata and the equal expressiveness of timed Büchi and timed Muller automata are proved by constructions on automata that do not use divergence, and carry over with the same constructions.

## Sources

- O. Finkel, "Undecidable problems about timed automata", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2006)*, Lecture Notes in Computer Science 4202, pp. 187–199, Springer, 2006, doi:[10.1007/11867340_14](https://doi.org/10.1007/11867340_14); read in arXiv:0712.1363v1 ([arXiv](https://arxiv.org/abs/0712.1363v1)), whose published numbering and text were not checked: Theorem 9 with its proof, and Section 2 for the timed words it uses.
