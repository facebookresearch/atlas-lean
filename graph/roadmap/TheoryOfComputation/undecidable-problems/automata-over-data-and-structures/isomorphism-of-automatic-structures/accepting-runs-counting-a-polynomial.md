# A polynomial as the number of accepting runs of an automaton

For every nonzero polynomial with natural-number coefficients there is a nondeterministic finite automaton, reading tuples of positive integers written in unary in parallel, whose number of accepting runs on each input is the value of the polynomial there.

**Theorem.** Let $\mathcal A = (S, \Delta, I, F)$ be a [nondeterministic finite automaton](../../../automata-and-formal-languages/regular-languages-and-finite-automata/nfa.md) over a finite alphabet $\Sigma$, with finite state set $S$, transitions $\Delta \subseteq S \times \Sigma \times S$, initial states $I$ and accepting states $F$. A *run* of $\mathcal A$ on a nonempty word $u = b_1 \cdots b_t$ ($b_j \in \Sigma$) is a word $(q_0, b_1, q_1)(q_1, b_2, q_2) \cdots (q_{t-1}, b_t, q_t)$ over the alphabet $\Delta$ with $q_0 \in I$, and it is *accepting* if $q_t \in F$. Write $\mathbb N_+ = \{1, 2, 3, \dots\}$, fix a letter $a$ and $k \ge 1$, let $\diamond$ be the padding symbol of [convolutions](automatic-structure.md), and let $\Sigma^k_a = \{a, \diamond\}^k \setminus \{(\diamond, \dots, \diamond)\}$. For $e = (e_1, \dots, e_k) \in \mathbb N_+^k$ let $a^e$ be the convolution $a^{e_1} \otimes \cdots \otimes a^{e_k}$, a word over $\Sigma^k_a$, and let $\otimes^k(a^+) = \{a^e : e \in \mathbb N_+^k\}$.

1. There is an algorithm that, given a nonzero polynomial $p \in \mathbb N[x_1, \dots, x_k]$, constructs a nondeterministic finite automaton $\mathcal A[p]$ over $\Sigma^k_a$ that accepts exactly the words of $\otimes^k(a^+)$ and has exactly $p(c)$ accepting runs on $a^c$ for every $c \in \mathbb N_+^k$.
2. For every nondeterministic finite automaton $\mathcal A = (S, \Delta, I, F)$ over $\Sigma$, the accepting runs of $\mathcal A$ on nonempty words form a [regular language](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md) over $\Delta$, accepted by a finite automaton computable from $\mathcal A$. Hence, if $\pi$ maps each word over $\Delta$ to the word over $\Sigma$ obtained by replacing each transition $(q, b, q')$ by its letter $b$, then for every nonempty word $w$ over $\Sigma$ the number of words $u$ in this language with $\pi(u) = w$ is the number of accepting runs of $\mathcal A$ on $w$.

## Depends on

- [Nondeterministic automata on words](../../../automata-and-formal-languages/regular-languages-and-finite-automata/nfa.md)
- [Regular languages](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)
- [Automatic structure](automatic-structure.md)

## Proof depends on

None.

## Sources

- D. Kuske, J. Liu and M. Lohrey, "The Isomorphism Problem on Classes of Automatic Structures", in *Proceedings of the 25th Annual IEEE Symposium on Logic in Computer Science (LICS 2010)*, IEEE Computer Society, 2010, pp. 160–169, doi:[10.1109/LICS.2010.10](https://doi.org/10.1109/LICS.2010.10); read as arXiv:1001.2086v1, whose numbering is used here: Section 2, pp. 2–3 (nondeterministic automata, runs on nonempty words, disjoint union and product of automata and how they add and multiply numbers of accepting runs), and Section 3, pp. 4–5 (the alphabet $\Sigma^k_a$, the words $a^e$, the language $\otimes^k(L)$, Lemma 2 with its proof by induction on the polynomial, the automaton $\mathrm{Run}_{\mathcal A}$, Lemma 3 and the remark after it on counting preimages under the projection).
