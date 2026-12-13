# Determinizability and complementability of timed automata are undecidable

No algorithm decides whether a given timed automaton is equivalent to a deterministic one, and none decides whether the complement of its timed language is timed regular.

**Theorem.** It is undecidable to determine, for a given [timed automaton](timed-automata-over-finite-timed-words.md) $\mathcal{A}$, whether

1. $L(\mathcal{A})$ is accepted by a deterministic timed automaton;
2. $L(\mathcal{A})^c$ is accepted by a timed automaton.

The reduction is from universality: from a timed automaton for $L$ over $\Sigma$ and a fresh letter $c$ it builds a timed language over $\Sigma \cup \{c\}$ that is everything when $L$ is universal, and otherwise has a complement that no timed automaton accepts, because a timed automaton for that complement would, after reading a fixed prefix $u.1.c$, have to accept exactly the complement of the language of two events one time unit apart. That in the second case the constructed language over $\Sigma \cup \{c\}$ is accepted by no deterministic timed automaton then follows from the closure of the deterministic timed languages under complement.

For timed Büchi automata on infinite timed words the analogous problems are [Π¹₁-hard](for-timed-buchi-automata-determinizability-and-c.md).

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of timed automata over finite timed words is undecidable](universality-over-finite-timed-words-is-undecidable.md)
- [The timed language of two events one time unit apart](timed-words-with-two-events-one-unit-apart.md)

## Expansion

A complete expansion states, for finite timed words with positive delays, the steps the reduction uses and that no page yet carries. It also needs universality over positive delays: the page this proof links states it for weakly monotonic time, which is the model its sources settle, and none of the cited sources settles the transfer to positive delays, because the strongly monotonic words of the nearest result still allow a first event at time $0$.

- That no timed automaton accepts the complement of [the language of two events one time unit apart](timed-words-with-two-events-one-unit-apart.md). Alur and Dill state the corresponding claim for infinite timed words in Example 5.7, with an intuitive unbounded-clocks reason rather than a proof; Ouaknine and Worrell state it for finite words under weakly monotonic time and attribute the formal proof to Herrmann. This is what the theorem most needs.
- Effective closure of the finite-word timed regular languages under union and concatenation, which builds the automaton for $L.c.(\mathcal{R} \times \Sigma)^\star$ together with the words carrying no $c$ or at least two, and $(\mathcal{R} \times \Sigma)^\star.c.A$. The folder's [definition page](timed-automata-over-finite-timed-words.md) records union and intersection as a remark, and the infinite-word forms are stated on [closure of timed regular languages under union and intersection](../timed-regular-languages-are-closed-under-union-and-intersection.md); concatenation is in neither.
- Closure under intersection, which cuts the complement down to $u.1.c.(\mathcal{R} \times \{a\})^\star$.
- That removing the fixed prefix $u.1.c$ preserves timed regularity, so that the residual language $\{w : u.1.c.w \in L'\}$ is timed regular whenever $L'$ is. It is the union, over the configurations the automaton can reach on $u.1.c$, of the languages accepted from each; shifting each guard constant $k$ by the clock value $v(x)$ of such a configuration gives constants $k - v(x)$, so this needs $u$ with rational delays, by a region argument, or another route.
- Closure of the deterministic finite-word timed languages under complement, which the second case uses to pass from "the complement is not timed regular" to "the language is not deterministic". The folder's definition page records it as a remark, and the infinite-word form is a theorem for deterministic timed Muller automata.

The source's bounded-resource versions, that for given $\mathcal{A}$ and integers $n, K \ge 0$ it is undecidable whether some automaton with $n$ clocks and constants at most $K$ has complement or language equal to $L(\mathcal{A})$, follow from the same construction, since the witnesses of the first case use no clocks at all; they too deserve a page, with the relation to Tripakis's problems that the source records.

## Sources

- O. Finkel, "Undecidable problems about timed automata", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2006)*, Lecture Notes in Computer Science 4202, pp. 187–199, Springer, 2006, doi:[10.1007/11867340_14](https://doi.org/10.1007/11867340_14); read in arXiv:0712.1363v1 ([arXiv](https://arxiv.org/abs/0712.1363v1)), whose published numbering and text were not checked: Theorem 1 with its proof, and the paragraph after it on the bounded-resource versions and on Tripakis's problems.
