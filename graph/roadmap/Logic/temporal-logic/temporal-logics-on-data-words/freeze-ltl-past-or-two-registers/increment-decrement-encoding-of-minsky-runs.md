# Increment-decrement data-word encoding of Minsky counter automaton runs

**Lemma (Demri and Lazić, proof of Theorem 5.4).** Let $\mathcal C = \langle \Sigma, Q, q_I, n, \delta, F \rangle$ be a [Minsky counter automaton](minsky-counter-automata.md), let $L = \{\mathtt{inc}, \mathtt{dec}, \mathtt{ifz}\} \times \{1, \dots, n\}$, and let $\widehat{\Sigma} = Q \times (\Sigma \uplus \{\varepsilon\}) \times L \times Q$. For any finite or infinite [data word](data-words.md) $\sigma$ over $\widehat{\Sigma}$ with underlying word $\mathrm{str}(\sigma) = \langle q_0, w_0, l_0, q'_0 \rangle \langle q_1, w_1, l_1, q'_1 \rangle \cdots$, write $\overline{\sigma} = w_0 w_1 \cdots$ for the word over $\Sigma$ obtained by concatenating $w_0, w_1, \dots$ and deleting every $\varepsilon$.

Then $\mathcal C$ accepts a finite (resp., infinite) word $w$ over $\Sigma$ if and only if $w = \overline{\sigma}$ for some finite (resp., infinite) data word $\sigma$ over $\widehat{\Sigma}$ satisfying conditions (1)–(8) (resp., (1), (2), (3'), and (4)–(8)) below:

- (1) for every position $0 \le i < |\sigma|$, $\langle q_i, w_i, l_i, q'_i \rangle \in \delta$;
- (2) $q_0 = q_I$, and for every position $0 < i < |\sigma|$, $q'_{i-1} = q_i$;
- (3) for the maximum position $i = |\sigma| - 1$, $q'_i \in F$;
- (3') for infinitely many $i \in \mathbb N$, $q_i \in F$;
- (4) there are no $c \in \{1, \dots, n\}$ and $0 \le i < j < |\sigma|$ such that $l_i = l_j = \langle \mathtt{inc}, c \rangle$ and $i \sim^\sigma j$;
- (5) there are no $c \in \{1, \dots, n\}$ and $0 \le i < j < |\sigma|$ such that $l_i = l_j = \langle \mathtt{dec}, c \rangle$ and $i \sim^\sigma j$;
- (6) for all $c \in \{1, \dots, n\}$ and $0 \le i < |\sigma|$ with $l_i = \langle \mathtt{inc}, c \rangle$, it is not the case that there exists $j$ with $i < j < |\sigma|$ and $l_j = \langle \mathtt{ifz}, c \rangle$ while there is no $k$ with $i < k < |\sigma|$, $l_k = \langle \mathtt{dec}, c \rangle$, and $i \sim^\sigma k$;
- (7) there are no $c \in \{1, \dots, n\}$ and $0 \le i < j < k < |\sigma|$ such that $l_i = \langle \mathtt{inc}, c \rangle$, $l_j = \langle \mathtt{ifz}, c \rangle$, $l_k = \langle \mathtt{dec}, c \rangle$, and $i \sim^\sigma k$;
- (8) for all $c \in \{1, \dots, n\}$ and $0 \le i < |\sigma|$ with $l_i = \langle \mathtt{dec}, c \rangle$, there exists $0 \le j < i$ such that $l_j = \langle \mathtt{inc}, c \rangle$ and $i \sim^\sigma j$.

In the degenerate cases $n = 0$, $\Sigma = \emptyset$, or $F = \emptyset$, both sides hold for no word $w$ over $\Sigma$.

## Depends on

- [Data words](data-words.md)
- [Minsky counter automata](minsky-counter-automata.md)

## Proof depends on

None.

## Sources

- Stéphane Demri and Ranko Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:10.1145/1507244.1507246 (not read; unverified); arXiv:cs/0610027v3 (<https://arxiv.org/abs/cs/0610027v3>, dated 3 April 2008, 29 pp., accepted April 2008): Section 5, proof of Theorem 5.2 (conditions (1)–(7) on p. 23 and (3') on p. 24) and proof of Theorem 5.4 (condition (8) and the equivalence for Minsky counter automata on p. 25).
