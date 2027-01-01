# Five-state error-checking integer weighted automaton for an infinite PCP instance

Let $A$ and $B$ be finite alphabets with $|B| = s - 1$ (so $s = |B| + 1 \ge 1$), fix an indexing $B = \{b_1, \dots, b_{s-1}\}$ identifying each letter $b_c \in B$ with its index $c \in \{1, \dots, s - 1\}$, and let $g, h : A^* \to B^*$ be non-erasing morphisms of free monoids (an instance of the [proper-prefix infinite Post correspondence problem](proper-prefix-infinite-pcp.md), so $n_1 = |h(a)| \ge 1$ and $n_2 = |g(a)| \ge 1$ for every $a \in A$).

The *five-state error-checking integer weighted automaton* $\mathcal{A}_{(g, h)} = (Q, A, \sigma, q_0, F, \mathbb{Z})$ associated with $(g, h)$ is the [integer weighted automaton on infinite words](integer-weighted-automata-on-infinite-words.md) with:

- five distinct states $Q = \{q_0, q_1, q_2, q_3, q_4\}$,
- input alphabet $A$,
- initial state $q_0$,
- final state set $F = \{q_4\}$, and
- finite transition relation $\sigma \subseteq Q \times A \times Q \times \mathbb{Z}$ consisting, for each letter $a \in A$ with $h(a) = b_{j_1} b_{j_2} \cdots b_{j_{n_1}}$ ($n_1 = |h(a)|$) and $g(a) = b_{i_1} b_{i_2} \cdots b_{i_{n_2}}$ ($n_2 = |g(a)|$), of the following transitions:
    1. the seven transitions $(q_0, a, q_1, s(|h(a)| - |g(a)|))$, $(q_0, a, q_4, s(|h(a)| - |g(a)|))$, $(q_1, a, q_1, s(|h(a)| - |g(a)|))$, $(q_2, a, q_2, -s|g(a)|)$, $(q_3, a, q_3, s|h(a)|)$, $(q_1, a, q_4, 0)$, and $(q_4, a, q_4, 0)$;
    2. for each $k \in \{1, \dots, n_1\}$, the error-guessing transitions $(q_1, a, q_2, s(k - |g(a)|) + j_k)$ and $(q_0, a, q_2, s(k - |g(a)|) + j_k)$;
    3. for each $\ell \in \{1, \dots, n_2\}$ and each $c \in \{1, \dots, s - 1\}$ with $c \neq i_\ell$, the error-verifying transition $(q_2, a, q_4, -s\ell - c)$;
    4. for each $k \in \{1, \dots, n_2\}$, the symmetric error-guessing transitions $(q_1, a, q_3, s(-k + |h(a)|) - i_k)$ and $(q_0, a, q_3, s(-k + |h(a)|) - i_k)$;
    5. for each $\ell \in \{1, \dots, n_1\}$ and each $c \in \{1, \dots, s - 1\}$ with $c \neq j_\ell$, the symmetric error-verifying transition $(q_3, a, q_4, s\ell + c)$;
    6. for each $k \in \{1, \dots, n_1\}$, each $\ell \in \{1, \dots, n_2\}$, and each $c \in \{1, \dots, s - 1\}$ with $c \neq i_\ell$, the combined error-guessing-and-verifying transition $(q_1, a, q_4, (k - \ell)s + j_k - c)$;
    7. for each $k \in \{1, \dots, \min(n_1, n_2)\}$ and each $c \in \{1, \dots, s - 1\}$ with $c \neq i_k$, the first-letter combined transition $(q_0, a, q_4, j_k - c)$.

When $|B| \le 1$, clauses 3, 5, 6, and 7 have empty index sets and contribute no transitions.

## Depends on

- [Integer weighted automata on infinite words](integer-weighted-automata-on-infinite-words.md)
- [Proper-prefix infinite Post correspondence problem](proper-prefix-infinite-pcp.md)

## Proof depends on

None.

## Sources

- Vesa Halava, Tero Harju, Reino Niskanen and Igor Potapov, "Weighted Automata on Infinite Words in the Context of Attacker-Defender Games", *Information and Computation* 255, 2017, pp. 27–44, doi:[10.1016/j.ic.2017.05.001](https://doi.org/10.1016/j.ic.2017.05.001); read in the accepted author manuscript ([University of Liverpool Repository eprint 3007966](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), accepted 24 April 2017), whose numbering and pagination are used: Section 3, pp. 7–10, equations (2)–(7) and Figure 4 (equations (4), (5) and (7) as printed have $j_k$, $b_{i_\ell} \neq b_c$ and $b_{j_k} \neq b_c$; the page uses $i_k$, $b_{j_\ell} \neq b_c$ and $b_{i_k} \neq b_c$, the indexing the proof of Lemma 1 on pp. 10–12 needs, as in case (b) on p. 12 for (7)).
