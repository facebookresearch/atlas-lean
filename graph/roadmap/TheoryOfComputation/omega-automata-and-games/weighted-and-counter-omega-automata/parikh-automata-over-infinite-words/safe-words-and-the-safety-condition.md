# Safe words of Parikh automata and the safety condition

Let $(\mathcal A,C)$ be a [Parikh automaton](parikh-automata-over-infinite-words.md) over the alphabet $\Sigma$ with initial state $q_I$ and accepting states $F$. It *accepts a finite word* $w\in\Sigma^*$ if there is a run of $\mathcal A$ from $q_I$ to a state in $F$ that processes $w$ and whose sum of vectors is in $C$. An infinite word over $\Sigma$ is *safe* for $(\mathcal A,C)$ if each of its finite prefixes, the empty one included, is accepted in this sense.

1. An infinite word that $(\mathcal A,C)$ accepts under the safety condition is safe.
2. If $\mathcal A$ is deterministic, then an infinite word is safe if and only if $(\mathcal A,C)$ accepts it under the safety condition.
3. For nondeterministic automata the converse of item 1 fails: there are a nondeterministic Parikh automaton and an infinite word that is safe for it, but that it does not accept under the safety condition.

## Depends on

- [Parikh automata over infinite words](parikh-automata-over-infinite-words.md)

## Proof depends on

None.

## Expansion

In the deterministic case there is only one run on each prefix, and the runs on longer prefixes extend it. A source check compares the notion of a safe word with the cited lemma.

## Sources

- S. Guha, I. Jecker, K. Lehtinen and M. Zimmermann, "Parikh Automata over Infinite Words", in *42nd IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2022)*, Leibniz International Proceedings in Informatics 250, 2022, article 40, doi:[10.4230/LIPIcs.FSTTCS.2022.40](https://doi.org/10.4230/LIPIcs.FSTTCS.2022.40), Section 2 and Lemma 3 (not read; unverified), for Parikh automata on finite words and safe words, as background.

The statement in this form and its proof are derived here.
