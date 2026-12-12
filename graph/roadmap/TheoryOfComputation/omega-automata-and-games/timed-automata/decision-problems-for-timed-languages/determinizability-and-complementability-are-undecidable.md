# Determinizability and complementability of timed automata are undecidable

No algorithm decides whether a given timed automaton is equivalent to a deterministic one, and none decides whether the complement of its timed language is timed regular.

**Theorem.** It is undecidable to determine, for a given [timed automaton](timed-automata-over-finite-timed-words.md) $\mathcal{A}$, whether

1. $L(\mathcal{A})$ is accepted by a deterministic timed automaton;
2. $L(\mathcal{A})^c$ is accepted by a timed automaton.

The reduction is from universality: from a timed automaton for $L$ over $\Sigma$ and a fresh letter $c$ it builds a timed language over $\Sigma \cup \{c\}$ that is everything when $L$ is universal, and otherwise has a non-regular complement, because after reading a fixed prefix the automaton would have to accept exactly the complement of the language of two events one time unit apart. That the second case is not deterministic uses the closure of deterministic timed languages under complement.

For timed Büchi automata on infinite timed words the analogous problems are [Π¹₁-hard](for-timed-buchi-automata-determinizability-and-c.md).

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Deterministic timed automata](../deterministic-timed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of timed automata over finite timed words is undecidable](universality-over-finite-timed-words-is-undecidable.md)
- [The timed language of two events one time unit apart](timed-words-with-two-events-one-unit-apart.md)
- That no timed automaton accepts the complement of that language, which the second case needs. Finkel states it in the proof of his Theorem 1, citing Alur and Dill, who state the corresponding claim for infinite timed words in their Example 5.7, with an intuitive reason rather than a proof; no page states it for finite timed words with positive delays.
- That the languages of deterministic timed automata are closed under complementation, which the second case uses to pass from "the complement is not timed regular" to "the language is not deterministic". The folder's [definition page](timed-automata-over-finite-timed-words.md) records it as a remark; it has no page of its own.

## Expansion

Two steps of the proof are unstated here. That no timed automaton accepts the complement of the language of two events one time unit apart is settled in the graph for no setting: Alur and Dill state it for infinite timed words in Example 5.7, offering only the intuitive unbounded-clocks reason and not a proof, Ouaknine and Worrell state it for finite words under weakly monotonic time and defer the formal proof to Herrmann, which was not readable from here, and this folder's words have positive delays. A page for it in this setting is what the theorem most needs. The closure of deterministic timed languages under complement, which the second case also uses, appears in the graph only as a remark on the folder's definition page and as a theorem for deterministic timed Muller automata on infinite words; the finite-word form deserves a page of its own. The source's bounded-resource versions, that for given $\mathcal{A}$ and integers $n, K \ge 0$ it is undecidable whether some automaton with $n$ clocks and constants at most $K$ has complement or language equal to $L(\mathcal{A})$, follow from the same construction, since the witnesses of the first case use no clocks at all; they too deserve a page, with the relation to Tripakis's problems that the source records.

## Sources

- O. Finkel, "Undecidable problems about timed automata", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2006)*, Lecture Notes in Computer Science 4202, pp. 187–199, Springer, 2006, doi:[10.1007/11867340_14](https://doi.org/10.1007/11867340_14); read in arXiv:0712.1363v1 ([arXiv](https://arxiv.org/abs/0712.1363v1)), whose published numbering and text were not checked: Theorem 1 with its proof, and the paragraph after it on the bounded-resource versions and on Tripakis's problems.
