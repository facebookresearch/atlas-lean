# Lee: fast context-free parsing yields fast Boolean matrix multiplication

Any context-free parser that beats cubic time on general grammars by a polynomial factor, even one that only reports constituents consistent with a parse of the whole input, yields a Boolean matrix multiplication algorithm that also beats cubic time.

**Theorem (Lee, 2002).** For a context-free grammar $G = (\Sigma, V, R, S)$ let $|G|$ be the sum of the lengths of its productions. For a word $w = w_1 \cdots w_n$ with $w_\ell \in \Sigma$ write $w_{ij} = w_i \cdots w_j$ for $1 \le i \le j \le n$. A nonterminal $A$ *c-derives* $w_{ij}$ if both $A \Rightarrow^{\ast} w_{ij}$ and $S \Rightarrow^{\ast} w_1 \cdots w_{i-1}\, A\, w_{j+1} \cdots w_n$. A *c-parser* is an algorithm that, given $G$ and $w$, produces an oracle $F_{G,w}$ answering each query $(A, i, j)$ in constant time such that $F_{G,w}(A, i, j) = \text{yes}$ whenever $A$ c-derives $w_{ij}$, and $F_{G,w}(A, i, j) = \text{no}$ whenever $A \not\Rightarrow^{\ast} w_{ij}$; when $A \Rightarrow^{\ast} w_{ij}$ but $A$ does not c-derive $w_{ij}$, either answer is allowed. (For instance, the CYK table, which records all substring derivations, is a c-parser.) Suppose a c-parser runs in time $O(T(g)\, t(n))$ on grammars of size $g$ and words of length $n$. Then two $m \times m$ Boolean matrices can be multiplied in time

$$
O\big(\max(m^2,\ T(m^2)\, t(m^{1/3}))\big).
$$

In particular, if there are $\varepsilon > 0$ and a c-parser running in time $O(g\, n^{3 - \varepsilon})$, then Boolean matrix multiplication of $m \times m$ matrices takes time $O(m^{3 - \varepsilon/3})$.

## Expansion

Let $A, B$ be Boolean $m \times m$ matrices with product $C$. Put $d = \lceil m^{1/3} \rceil$ and $\delta = d + 2$, and split each index $i \in \{1, \dots, m\}$ into a high part $i_1 = \lfloor i/d \rfloor$ and a low part $i_2 = (i \bmod d) + 2$, from which $i$ is recovered. The word is $w = w_1 w_2 \cdots w_{3\delta}$ with $3\delta$ distinct letters, viewed as three blocks of length $\delta$; it does not depend on $A$ or $B$. High parts are carried by nonterminals and low parts by positions in the blocks: the grammar has a nonterminal $W$ generating every nonempty word, a production $A_{i_1, k_1} \to w_{i_2} W w_{k_2 + \delta}$ for every entry $a_{ik} = 1$, a production $B_{k_1, j_1} \to w_{k_2 + 1 + \delta} W w_{j_2 + 2\delta}$ for every entry $b_{kj} = 1$, productions $C_{p,q} \to A_{p,r} B_{r,q}$ for all high parts $p, q, r$, and productions $S \to W C_{p,q} W$. Its size is $O(m^2)$. Lee proves that $c_{ij} = 1$ if and only if $C_{i_1, j_1}$ c-derives $w_{i_2,\, j_2 + 2\delta}$, and that for these nonterminals c-derivation and derivation coincide, so every query used falls in a case where the c-parser's answer is forced: matching high parts are checked by the shared index $r = k_1$ and matching low parts by the adjacency of the two derived substrings. The algorithm builds $G$ and $w$ in time $O(m^2)$, runs the c-parser on a grammar of size $O(m^2)$ and a word of length $O(m^{1/3})$, and asks the $m^2$ queries $(C_{i_1, j_1}, i_2, j_2 + 2\delta)$, each in constant time; with $T(g) = g$ and $t(n) = n^{3-\varepsilon}$ this gives $O(m^2 \cdot m^{(3-\varepsilon)/3}) = O(m^{3 - \varepsilon/3})$. A Chomsky normal form version of the grammar of size $O(m^2)$, with the same c-derivations for the nonterminals $C_{p,q}$, covers parsers that require that normal form.

Key unstated prerequisites needed before this node is ready for formalization:

- The high/low index encoding $i \mapsto (\lfloor i/d \rfloor, (i \bmod d) + 2)$ and the position offsets $0$, $\delta$ and $2\delta$ of the three blocks
- Lee's correctness lemma: $c_{ij} = 1$ iff $C_{i_1, j_1}$ c-derives (equivalently, derives) $w_{i_2,\, j_2 + 2\delta}$
- Linear-size conversion of the constructed grammar to Chomsky normal form preserving these c-derivations
- The running-time accounting for building the instance and asking $m^2$ constant-time queries

## Depends on

- [Correctness of the CYK recognizer](../cyk-algorithm/the-cocke-younger-kasami-recognizer/cyk-accepts-iff.md)

## Proof depends on

- [Chomsky normal form theorem](../chomsky-normal-form/exists-chomsky-normal-form.md)

## Sources

- L. Lee, "Fast context-free grammar parsing requires fast Boolean matrix multiplication", *Journal of the ACM* 49 (2002), 1–15, [https://doi.org/10.1145/505241.505242](https://doi.org/10.1145/505241.505242) (definitions of c-derivation and c-parser, the reduction of Boolean matrix multiplication to c-parsing, and the time-bound theorem; Definitions 1–2 and Theorems 1–2 in the author's preprint [https://arxiv.org/abs/cs/0112018](https://arxiv.org/abs/cs/0112018)).
